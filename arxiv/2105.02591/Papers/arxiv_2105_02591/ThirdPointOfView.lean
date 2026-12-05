module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.UniformSubset
public import Papers.arxiv_2105_02591.ThirdPointOfViewMatching

/-!
# Tight $r$-Twins in Random Permutations of Even Length

Asymptotic concentration and Theorem `6.1` (`\ref{r2Pi}`) of Dudek, Grytczuk, and Ruciński
(*Tight multiple twins in permutations*, `arXiv:2105.02591`), proving that for even lengths
$n = 2r$, a uniformly random permutation $\Pi_{2r} \in S_{2r}$ asymptotically almost surely has
maximum tight $2$-twin multiplicity $r_{tt}^{(2)}(\Pi_{2r}) = r$ and simultaneously contains tight
$r$-twins of length $2$ similar to $(0, 1)$ and to $(1, 0)$.

## Main declarations

- `hasTightRTwins_two_both_orientations_aas`
- `maxTightTwinMult_two_even_aas` (Theorem `6.1` / `\ref{r2Pi}`)

## Source correspondence & errata

- `main.tex` (`arXiv:2105.02591`): Section 6 (``) and
  Theorem `6.1` (`\ref{r2Pi}`). Source discrepancies: None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermThird (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### Concentration Bounds and Theorem `\ref{r2Pi}` (`maxTightTwinMult_two_even_aas`) -/

section Asymptotics

/-- Hypergeometric concentration for `#(A.filter (fun x ↦ π x ∈ B))` under
`Equiv.Perm.uniformMeasure (Fin n)` via `Equiv.Perm.map_finset_uniformMeasure` and
`ProbabilityTheory.powersetCard_card_inter_tail`. -/
private lemma perm_inter_card_tail {n : ℕ} (A B : Finset (Fin n)) (hA : 0 < #A)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
      {π : Equiv.Perm (Fin n) |
        t ≤ |(#(A.filter fun x ↦ π x ∈ B) : ℝ) - (#A : ℝ) * (#B : ℝ) / (n : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 / (#A : ℝ)) := by
  let Ω := (Finset.univ : Finset (Fin n)).powersetCard (#A)
  let badQ : Finset (Finset (Fin n)) := Ω.filter fun Q ↦
    t ≤ |(#(Q ∩ B) : ℝ) - (#A : ℝ) * (#B : ℝ) / (n : ℝ)|
  have hmap := Equiv.Perm.map_finset_uniformMeasure (α := Fin n) A
  have hpre : {π : Equiv.Perm (Fin n) |
      t ≤ |(#(A.filter fun x ↦ π x ∈ B) : ℝ) - (#A : ℝ) * (#B : ℝ) / (n : ℝ)|} =
      (fun π : Equiv.Perm (Fin n) ↦ A.map π.toEmbedding) ⁻¹' (badQ : Set (Finset (Fin n))) := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, badQ, Ω, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, Finset.card_map, true_and]
    have hcard_eq : #(A.filter fun x ↦ π x ∈ B) = #(A.map π.toEmbedding ∩ B) := by
      refine Finset.card_bij (fun x _ ↦ π x)
        (fun x hx ↦ Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun y hy ↦ ?_)
      rcases Finset.mem_inter.mp hy with ⟨hymap, hyB⟩
      rcases Finset.mem_map.mp hymap with ⟨x, hxA, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hyB⟩, rfl⟩
    rw [hcard_eq]
  have hmeas_map : Measurable (fun π : Equiv.Perm (Fin n) ↦ A.map π.toEmbedding) :=
    measurable_of_finite _
  rw [hpre, measureReal_def, ← Measure.map_apply hmeas_map (Finset.measurableSet badQ),
    hmap, ← measureReal_def]
  have hpow_coe : (_root_.Set.powersetCard (Fin n) (#A)) = (Ω : Set (Finset (Fin n))) := by
    ext Q; simp [Ω]
  rw [hpow_coe, measureReal_def, ProbabilityTheory.uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have htail := ProbabilityTheory.powersetCard_card_inter_tail (Finset.subset_univ B) hA
    (by simpa using Finset.card_le_univ A) ht
  simpa [Ω, badQ, Finset.card_univ, Fintype.card_fin] using htail

/-- Upper tail union bound on `#(A.filter (fun x ↦ π x ∈ B)) ≥ k` for `k ≤ #A` and `k ≤ #B`. -/
private lemma perm_inter_card_ge_le {n : ℕ} (A B : Finset (Fin n)) {k : ℕ}
    (_hkA : k ≤ #A) (_hkB : k ≤ #B) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
      {π : Equiv.Perm (Fin n) | k ≤ #(A.filter fun x ↦ π x ∈ B)} ≤
      ((#A).choose k : ℝ) * ((#B).descFactorial k : ℝ) / ((n.descFactorial k : ℕ) : ℝ) := by
  classical
  have hsub : {π : Equiv.Perm (Fin n) | k ≤ #(A.filter fun x ↦ π x ∈ B)} ⊆
      ⋃ S ∈ A.powersetCard k, {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x ∈ B} := by
    intro π hπ
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hπ
    exact Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr
      ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩,
      fun x hx ↦ (Finset.mem_filter.mp (hSsub hx)).2⟩
  have hsingle : ∀ S ∈ A.powersetCard k,
      (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x ∈ B} =
        ((#B).descFactorial k : ℝ) / ((n.descFactorial k : ℕ) : ℝ) := by
    intro S hS
    have hScard : #S = k := (Finset.mem_powersetCard.mp hS).2
    let isoS : Fin k ≃ S := (S.orderIsoOfFin hScard).toEquiv
    let extFn (g : Fin k ↪ B) (x : Fin n) : Fin n :=
      if hx : x ∈ S then (g (isoS.symm ⟨x, hx⟩)).1 else x
    have hset_eq : {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x ∈ B} =
        ⋃ g ∈ (Finset.univ : Finset (Fin k ↪ B)),
          {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x = extFn g x} := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      refine ⟨fun hπ ↦ ?_, ?_⟩
      · let g : Fin k ↪ B :=
          ⟨fun i ↦ ⟨π (isoS i), hπ _ (isoS i).2⟩,
            fun i j h ↦ isoS.injective (Subtype.ext (π.injective (Subtype.mk.inj h)))⟩
        refine ⟨g, fun x hx ↦ ?_⟩
        dsimp only [extFn, g, Function.Embedding.coeFn_mk]; rw [dite_eq_left hx]
        exact (congrArg (fun u : S ↦ (π u.1 : Fin n)) (isoS.apply_symm_apply ⟨x, hx⟩)).symm
      · rintro ⟨g, hπg⟩ x hx
        rw [hπg x hx]; simp only [extFn, hx, ↓reduceDIte]; exact (g (isoS.symm ⟨x, hx⟩)).2
    have hdisj_g :
        ((Finset.univ : Finset (Fin k ↪ B)) : Set (Fin k ↪ B)).PairwiseDisjoint fun g ↦
          {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x = extFn g x} := by
      intro g₁ _ g₂ _ hgne; change Disjoint _ _; rw [Set.disjoint_left]
      intro π h1 h2; apply hgne; ext i
      have hval := (h1 (isoS i) (isoS i).2).symm.trans (h2 (isoS i) (isoS i).2)
      simp only [extFn, (isoS i).2, ↓reduceDIte, isoS.symm_apply_apply] at hval
      exact Fin.mk.inj hval
    have hfib_prob : ∀ g ∈ (Finset.univ : Finset (Fin k ↪ B)),
        (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x = extFn g x} =
          ((n.descFactorial k : ℕ) : ℝ)⁻¹ := by
      intro g _
      have hinj : Set.InjOn (extFn g) S := fun x hx y hy hxy ↦ by
        simp only [extFn, Finset.mem_coe.mp hx, Finset.mem_coe.mp hy, ↓reduceDIte] at hxy
        exact Subtype.mk.inj (isoS.symm.injective (g.injective (Subtype.ext hxy)))
      rw [Equiv.Perm.uniformMeasure_real_eqOn_finset_eq_inv_descFactorial S (extFn g) hinj,
        Fintype.card_fin, hScard]
    rw [hset_eq, measureReal_biUnion_finset hdisj_g (fun _ _ ↦ MeasurableSpace.measurableSet_top)
        (fun _ _ ↦ measure_ne_top _ _),
      Finset.sum_congr rfl hfib_prob, Finset.sum_const, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  calc (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) | k ≤ #(A.filter fun x ↦ π x ∈ B)}
      ≤ (Equiv.Perm.uniformMeasure (Fin n)).real
          (⋃ S ∈ A.powersetCard k, {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x ∈ B}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ A.powersetCard k,
          (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | ∀ x ∈ S, π x ∈ B} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _S ∈ A.powersetCard k,
          ((#B).descFactorial k : ℝ) / ((n.descFactorial k : ℕ) : ℝ) :=
        Finset.sum_congr rfl hsingle
    _ = ((#A).choose k : ℝ) * ((#B).descFactorial k : ℝ) / ((n.descFactorial k : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_div_assoc]

private lemma descFactorial_div_le_pow {b n k : ℕ} (hkn : k ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ i : ℕ, i < k → ((b - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) ≤ p) :
    ((b.descFactorial k : ℕ) : ℝ) / ((n.descFactorial k : ℕ) : ℝ) ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ']
    have hih := ih (Nat.le_of_succ_le hkn) (fun i hi ↦ hp i (Nat.lt_succ_of_lt hi))
    have hstep : ((b - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ≤ p := hp k (Nat.lt_succ_self k)
    have hnonneg1 : 0 ≤ ((b.descFactorial k : ℕ) : ℝ) / ((n.descFactorial k : ℕ) : ℝ) := by
      positivity
    calc (((b - k : ℕ) : ℝ) * ((b.descFactorial k : ℕ) : ℝ)) /
            (((n - k : ℕ) : ℝ) * ((n.descFactorial k : ℕ) : ℝ))
        = (((b - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
            (((b.descFactorial k : ℕ) : ℝ) / ((n.descFactorial k : ℕ) : ℝ)) := by ring
      _ ≤ p * p ^ k := mul_le_mul hstep hih hnonneg1 hp0

private lemma small_t_tail_bound {r P k : ℕ} (A B : Finset (Fin (2 * r)))
    (hA : #A = P) (hkA : k ≤ #A) (hkB : k ≤ #B) (hB_le : #B ≤ (2 * r + 5) / 6)
    (hP2k : P ≤ 2 * k) (h4c : 4 * natCbrt r ≤ P / 2) (hr : 8000000000 ≤ r) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | k ≤ #(A.filter fun x ↦ π x ∈ B)} ≤
      (8 / 9 : ℝ) ^ (4 * natCbrt r) := by
  have h1 := perm_inter_card_ge_le A B hkA hkB; rw [hA] at h1
  have hk_le_2r : k ≤ 2 * r := hkA.trans (by simpa using Finset.card_le_univ A)
  have hchoose_le : (P.choose k : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast Nat.choose_le_two_pow P k
  have hdesc_le : ((#B).descFactorial k : ℝ) / (((2 * r).descFactorial k : ℕ) : ℝ) ≤
      (2 / 9 : ℝ) ^ k := by
    refine descFactorial_div_le_pow hk_le_2r (by norm_num) fun i hi ↦ ?_
    have hnum : ((#B - i : ℕ) : ℝ) ≤ (#B : ℝ) := by exact_mod_cast Nat.sub_le #B i
    have hden : ((2 * r - k : ℕ) : ℝ) ≤ ((2 * r - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left (by omega : i ≤ k) (2 * r)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2 * r - i))]
    have h9_r : (9 : ℝ) * (#B : ℝ) ≤ (2 : ℝ) * ((2 * r - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 9 * #B ≤ 2 * (2 * r - k))
    linarith
  have hpow1 : (2 : ℝ) ^ P ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) hP2k
  have hpow2 : (2 : ℝ) ^ (2 * k) * (2 / 9 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
    rw [pow_mul, ← mul_pow]; norm_num
  have hpow3 : (8 / 9 : ℝ) ^ k ≤ (8 / 9 : ℝ) ^ (4 * natCbrt r) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hprod : (P.choose k : ℝ) * ((#B).descFactorial k : ℝ) /
      (((2 * r).descFactorial k : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ (4 * natCbrt r) := by
    rw [mul_div_assoc]; have hm := mul_le_mul hchoose_le hdesc_le (by positivity) (by positivity)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 / 9 by norm_num) k]
  exact h1.trans hprod

private lemma large_t_tail_bound {r P k : ℕ} (A B : Finset (Fin (2 * r)))
    (hA : #A = P) (hP_pos : 0 < P) (hB4 : 4 * #B ≤ 2 * r) (hP2k : P ≤ 2 * k)
    (hcP : 32 * natCbrt r ≤ P) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | k ≤ #(A.filter fun x ↦ π x ∈ B)} ≤
      2 * Real.exp (-(natCbrt r : ℝ)) := by
  have htail := perm_inter_card_tail A B (by omega) (show (0 : ℝ) ≤ (P : ℝ) / 8 by positivity)
  have hsub : {π : Equiv.Perm (Fin (2 * r)) | k ≤ #(A.filter fun x ↦ π x ∈ B)} ⊆
      {π : Equiv.Perm (Fin (2 * r)) |
        (P : ℝ) / 8 ≤ |(#(A.filter fun x ↦ π x ∈ B) : ℝ) -
          (#A : ℝ) * (#B : ℝ) / ((2 * r : ℕ) : ℝ)|} := by
    intro π hπ
    have hge_r : (k : ℝ) ≤ (#(A.filter fun x ↦ π x ∈ B) : ℝ) := by exact_mod_cast hπ
    have hmean_le : (#A : ℝ) * (#B : ℝ) / ((2 * r : ℕ) : ℝ) ≤ (P : ℝ) / 4 := by
      have hA_le : #A ≤ 2 * r := by simpa using Finset.card_le_univ A
      have hr_pos : 0 < r := by omega
      have hden_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hA, div_le_div_iff₀ hden_pos (by norm_num)]
      have hB4_r : (4 : ℝ) * (#B : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hB4
      nlinarith [Nat.cast_nonneg (α := ℝ) P]
    have hhalf : (P : ℝ) / 2 ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : P ≤ k * 2 := by omega
      exact_mod_cast this
    simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg (by linarith)]; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [hA]; have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hcP_r : (32 : ℝ) * (natCbrt r : ℝ) ≤ (P : ℝ) := by exact_mod_cast hcP
  rw [div_le_iff₀ hP_r]; nlinarith

private lemma prob_E_extreme_le {r : ℕ} (hc : 2000 ≤ natCbrt r)
    (A B : Finset (Fin (2 * r))) (hA : #A = 8 * natCbrt r) (hB : #B = 8 * natCbrt r) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | 1 ≤ #(A.filter fun x ↦ π x ∈ B)} ≤
      32 * (natCbrt r : ℝ) ^ 2 / (r : ℝ) := by
  set c := natCbrt r
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r; have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have h1 := perm_inter_card_ge_le A B (k := 1) (by omega) (by omega)
  rw [hA, hB] at h1
  simp only [Nat.choose_one_right, Nat.descFactorial_one] at h1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hc8 : ((8 * c : ℕ) : ℝ) = 8 * (c : ℝ) := by push_cast; ring
  have h2r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  rw [hc8, h2r] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

private lemma prob_E_head_le {r : ℕ} (hc : 2000 ≤ natCbrt r)
    (A B : Finset (Fin (2 * r))) (hA : #A = 8 * natCbrt r) (hB : #B ≤ (2 * r + 5) / 6) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ #(A.filter fun x ↦ π x ∈ B) ≤ 2 * natCbrt r} ≤
      2 * Real.exp (-(natCbrt r : ℝ) / 16) := by
  set c := natCbrt r
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r; have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have htail := perm_inter_card_tail A B (by omega) (show (0 : ℝ) ≤ (c : ℝ) / 2 by positivity)
  have hsub : {π : Equiv.Perm (Fin (2 * r)) | ¬ #(A.filter fun x ↦ π x ∈ B) ≤ 2 * c} ⊆
      {π : Equiv.Perm (Fin (2 * r)) |
        (c : ℝ) / 2 ≤ |(#(A.filter fun x ↦ π x ∈ B) : ℝ) -
          (#A : ℝ) * (#B : ℝ) / ((2 * r : ℕ) : ℝ)|} := by
    intro π hπ
    simp only [Set.mem_ofPred_eq, not_le] at hπ ⊢
    have hgt : 2 * (c : ℝ) ≤ (#(A.filter fun x ↦ π x ∈ B) : ℝ) := by
      exact_mod_cast (by omega : 2 * c ≤ #(A.filter fun x ↦ π x ∈ B))
    have hmean : (#A : ℝ) * (#B : ℝ) / ((2 * r : ℕ) : ℝ) ≤ 3 * (c : ℝ) / 2 := by
      have hden : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hden (by norm_num)]
      have hA_r : (#A : ℝ) = 8 * (c : ℝ) := by exact_mod_cast hA
      have hB_r : 6 * (#B : ℝ) ≤ 2 * (r : ℝ) + 5 := by
        exact_mod_cast (by omega : 6 * #B ≤ 2 * r + 5)
      have h2r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hr_r : (8000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
      rw [hA_r, h2r]; nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hA_r : (#A : ℝ) = 8 * (c : ℝ) := by exact_mod_cast hA
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  rw [hA_r]; field_simp; linarith

private lemma prob_E_catch_le {r : ℕ} (hc : 2000 ≤ natCbrt r)
    (M B : Finset (Fin (2 * r))) (hB : #B = 8 * natCbrt r) (hM : 7 * r ≤ 6 * #M) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ 2 * natCbrt r ≤ #(M.filter fun z ↦ π z ∈ B)} ≤
      2 * Real.exp (-(natCbrt r : ℝ)) := by
  set c := natCbrt r
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r; have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hinv_eq : {π : Equiv.Perm (Fin (2 * r)) | ¬ 2 * c ≤ #(M.filter fun z ↦ π z ∈ B)} =
      (fun π : Equiv.Perm (Fin (2 * r)) ↦ π⁻¹) ⁻¹'
        {π : Equiv.Perm (Fin (2 * r)) | ¬ 2 * c ≤ #(B.filter fun y ↦ π y ∈ M)} := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hcard : #(M.filter fun z ↦ π z ∈ B) = #(B.filter fun y ↦ π⁻¹ y ∈ M) :=
      Finset.card_bij (fun z _ ↦ π z)
        (fun z hz ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).2, by simpa using (Finset.mem_filter.mp hz).1⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun y hy ↦ ⟨π⁻¹ y, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).2, by simpa using (Finset.mem_filter.mp hy).1⟩, by simp⟩)
    rw [hcard]
  have hmeas : Measurable (fun π : Equiv.Perm (Fin (2 * r)) ↦ π⁻¹) := measurable_of_finite _
  rw [hinv_eq, measureReal_def, ← Measure.map_apply hmeas MeasurableSpace.measurableSet_top,
    Equiv.Perm.map_inv_uniformMeasure, ← measureReal_def]
  have htail := perm_inter_card_tail B M (by omega) (show (0 : ℝ) ≤ 2 * (c : ℝ) by positivity)
  have hsub : {π : Equiv.Perm (Fin (2 * r)) | ¬ 2 * c ≤ #(B.filter fun y ↦ π y ∈ M)} ⊆
      {π : Equiv.Perm (Fin (2 * r)) |
        2 * (c : ℝ) ≤ |(#(B.filter fun y ↦ π y ∈ M) : ℝ) -
          (#B : ℝ) * (#M : ℝ) / ((2 * r : ℕ) : ℝ)|} := by
    intro π hπ
    simp only [Set.mem_ofPred_eq, not_le] at hπ ⊢
    have hlt : (#(B.filter fun y ↦ π y ∈ M) : ℝ) ≤ 2 * (c : ℝ) := by
      exact_mod_cast (by omega : #(B.filter fun y ↦ π y ∈ M) ≤ 2 * c)
    have hmean : 4 * (c : ℝ) ≤ (#B : ℝ) * (#M : ℝ) / ((2 * r : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hden]
      have hB_r : (#B : ℝ) = 8 * (c : ℝ) := by exact_mod_cast hB
      have hM_r : 7 * (r : ℝ) ≤ 6 * (#M : ℝ) := by exact_mod_cast hM
      have h2r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      rw [hB_r, h2r]; nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hB_r : (#B : ℝ) = 8 * (c : ℝ) := by exact_mod_cast hB
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  rw [hB_r]; field_simp; linarith

private lemma prob_E_cells_le {r : ℕ} (hc : 2000 ≤ natCbrt r) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ i j : Fin 6,
        ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - natCbrt r ^ 2 ≤ #(gridCell r π i j) ∧
          #(gridCell r π i j) ≤
            ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) + natCbrt r ^ 2 + 1} ≤
      72 * Real.exp (-(natCbrt r : ℝ)) := by
  set c := natCbrt r; set s := c ^ 2
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r
  have hr_lt : r < (c + 1) ^ 3 := lt_succ_natCbrt_cube r
  have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  let pairs := (Finset.univ : Finset (Fin 6 × Fin 6))
  have hsub : {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ i j : Fin 6,
      ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - s ≤ #(gridCell r π i j) ∧
        #(gridCell r π i j) ≤ ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) + s + 1} ⊆
      ⋃ p ∈ pairs, {π : Equiv.Perm (Fin (2 * r)) |
        (s : ℝ) ≤ |(#(gridCell r π p.1 p.2) : ℝ) -
          (#(gridBand r p.1) : ℝ) * (#(gridBand r p.2) : ℝ) / (2 * (r : ℝ))|} := by
    intro π hπ; simp only [Set.mem_ofPred_eq, not_forall, not_and, not_le] at hπ
    rcases hπ with ⟨i, j, hij⟩; refine Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have h1 : (((#(gridBand r i) * #(gridBand r j)) / (2 * r) : ℕ) : ℝ) ≤
        (#(gridBand r i) : ℝ) * (#(gridBand r j) : ℝ) / (2 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (#(gridBand r i) * #(gridBand r j)) (2 * r)
    have h2 : (#(gridBand r i) : ℝ) * (#(gridBand r j) : ℝ) / (2 * (r : ℝ)) ≤
        (((#(gridBand r i) * #(gridBand r j)) / (2 * r) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hlt :=
        Nat.lt_div_mul_add (a := #(gridBand r i) * #(gridBand r j)) (b := 2 * r) (by omega)
      have hcast : ((#(gridBand r i) * #(gridBand r j) : ℕ) : ℝ) ≤
          ((((#(gridBand r i) * #(gridBand r j)) / (2 * r) * (2 * r) + 2 * r : ℕ) : ℝ)) := by
        exact_mod_cast hlt.le
      push_cast at hcast ⊢; linarith
    by_cases hlow : #(gridCell r π i j) < ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - s
    · have hcast : (#(gridCell r π i j) : ℝ) + (s : ℝ) ≤
          (((#(gridBand r i) * #(gridBand r j)) / (2 * r) : ℕ) : ℝ) := by
        exact_mod_cast
          (by omega : #(gridCell r π i j) + s ≤ (#(gridBand r i) * #(gridBand r j)) / (2 * r))
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hhigh := hij (Nat.not_lt.mp hlow)
      have hcast : (((#(gridBand r i) * #(gridBand r j)) / (2 * r) : ℕ) : ℝ) + (s : ℝ) + 1 ≤
          (#(gridCell r π i j) : ℝ) := by
        exact_mod_cast (by omega : (#(gridBand r i) * #(gridBand r j)) / (2 * r) + s + 1 ≤
          #(gridCell r π i j))
      rw [abs_of_nonneg (by linarith)]; linarith
  have hterm : ∀ p ∈ pairs,
      (Equiv.Perm.uniformMeasure (Fin (2 * r))).real {π : Equiv.Perm (Fin (2 * r)) |
        (s : ℝ) ≤ |(#(gridCell r π p.1 p.2) : ℝ) -
          (#(gridBand r p.1) : ℝ) * (#(gridBand r p.2) : ℝ) / (2 * (r : ℝ))|} ≤
        2 * Real.exp (-(c : ℝ)) := by
    intro p _; have hi := card_gridBand_bounds r p.1; have hpos : 0 < #(gridBand r p.1) := by omega
    have htail := perm_inter_card_tail (gridBand r p.1) (gridBand r p.2) hpos (Nat.cast_nonneg s)
    have hnorm : {π : Equiv.Perm (Fin (2 * r)) |
        (s : ℝ) ≤ |(#(gridCell r π p.1 p.2) : ℝ) -
          (#(gridBand r p.1) : ℝ) * (#(gridBand r p.2) : ℝ) / (2 * (r : ℝ))|} =
        {π : Equiv.Perm (Fin (2 * r)) |
          (s : ℝ) ≤ |(#((gridBand r p.1).filter fun x ↦ π x ∈ gridBand r p.2) : ℝ) -
            (#(gridBand r p.1) : ℝ) * (#(gridBand r p.2) : ℝ) / ((2 * r : ℕ) : ℝ)|} := by
      ext π
      have hcard : #(gridCell r π p.1 p.2) =
          #((gridBand r p.1).filter fun x ↦ π x ∈ gridBand r p.2) := by
        congr 1
      simp only [Set.mem_ofPred_eq, hcard, Nat.cast_mul, Nat.cast_ofNat]
    rw [hnorm]; refine htail.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hband_le : (#(gridBand r p.1) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (by omega : #(gridBand r p.1) ≤ r)
    have hband_pos : (0 : ℝ) < (#(gridBand r p.1) : ℝ) := Nat.cast_pos.mpr hpos
    have hexp_le : (c : ℝ) * (r : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by
      have hs2 : s ^ 2 = c ^ 4 := by dsimp [s]; ring
      have hnat : c * r ≤ 2 * s ^ 2 := by
        have : c * (c + 1) ^ 3 ≤ 2 * c ^ 4 := by nlinarith
        nlinarith
      exact_mod_cast hnat
    rw [div_le_iff₀ hband_pos]; nlinarith
  have hcards : #pairs = 36 := by decide
  calc (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
        {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ i j : Fin 6,
          ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - s ≤ #(gridCell r π i j) ∧
            #(gridCell r π i j) ≤ ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) + s + 1}
      ≤ ∑ p ∈ pairs, _ :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ pairs, (2 * Real.exp (-(c : ℝ))) := Finset.sum_le_sum hterm
    _ = 72 * Real.exp (-(c : ℝ)) := by rw [Finset.sum_const, hcards, nsmul_eq_mul]; ring

private lemma prob_forall_Ico_le {r a b c : ℕ} (hab : b - a ≤ r / 2)
    (P : ℕ → Equiv.Perm (Fin (2 * r)) → Prop)
    (hterm : ∀ t ∈ Finset.Ico a b,
      (Equiv.Perm.uniformMeasure (Fin (2 * r))).real {π | ¬ P t π} ≤
        2 * Real.exp (-(c : ℝ)) + (8 / 9 : ℝ) ^ (4 * c)) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, a ≤ t → t < b → P t π} ≤
      (r : ℝ) * Real.exp (-(c : ℝ)) + ((r : ℝ) / 2) * (8 / 9 : ℝ) ^ (4 * c) := by
  let Tset := Finset.Ico a b
  have hsub : {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, a ≤ t → t < b → P t π} ⊆
      ⋃ t ∈ Tset, {π : Equiv.Perm (Fin (2 * r)) | ¬ P t π} := by
    intro π hπ; simp only [Set.mem_ofPred_eq, not_forall] at hπ
    rcases hπ with ⟨t, ht1, ht2, hnot⟩
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht1, ht2⟩, hnot⟩
  have hT_card : (#Tset : ℝ) ≤ (r : ℝ) / 2 := by
    have hcast : (#Tset : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Ico]; exact hab : #Tset ≤ r / 2)
    have hdiv : ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self r 2
    exact hcast.trans hdiv
  calc (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
        {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, a ≤ t → t < b → P t π}
      ≤ ∑ t ∈ Tset, (Equiv.Perm.uniformMeasure (Fin (2 * r))).real {π | ¬ P t π} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _t ∈ Tset, (2 * Real.exp (-(c : ℝ)) + (8 / 9 : ℝ) ^ (4 * c)) := Finset.sum_le_sum hterm
    _ = (#Tset : ℝ) * (2 * Real.exp (-(c : ℝ)) + (8 / 9 : ℝ) ^ (4 * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r : ℝ) / 2) * (2 * Real.exp (-(c : ℝ)) + (8 / 9 : ℝ) ^ (4 * c)) :=
        mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = (r : ℝ) * Real.exp (-(c : ℝ)) + ((r : ℝ) / 2) * (8 / 9 : ℝ) ^ (4 * c) := by ring

private lemma prob_E_pref_le {r : ℕ} (hc : 2000 ≤ natCbrt r) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, 8 * natCbrt r ≤ t → t < (2 * r) / 6 →
        #{x ∈ gridCell r π 0 5 | x.1 ≤ t} ≤
          #{x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t}} ≤
      (r : ℝ) * Real.exp (-(natCbrt r : ℝ)) + ((r : ℝ) / 2) * (8 / 9 : ℝ) ^ (4 * natCbrt r) := by
  set c := natCbrt r; set s := c ^ 2
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r; have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hs_le : 2000 * s ≤ r := by dsimp [s]; nlinarith
  refine prob_forall_Ico_le (by omega) _ fun t ht ↦ ?_
  rcases Finset.mem_Ico.mp ht with ⟨ht_lo, ht_hi⟩
  let A := Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < t + 1
  have hA_card : #A = t + 1 := card_filter_lt_fin (by omega)
  have hrel : {π : Equiv.Perm (Fin (2 * r)) |
      ¬ (#{x ∈ gridCell r π 0 5 | x.1 ≤ t} ≤
        #{x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t})} ⊆
      {π : Equiv.Perm (Fin (2 * r)) | (t + 2) / 2 ≤ #(A.filter fun x ↦ π x ∈ gridBand r 5)} := by
    intro π hnot; simp only [Set.mem_ofPred_eq] at hnot ⊢
    have h1 : #{x ∈ gridCell r π 0 5 | x.1 ≤ t} = #(A.filter fun x ↦ π x ∈ gridBand r 5) := by
      congr 1; ext x
      simp only [A, mem_gridCell_iff, mem_gridBand_iff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    have h2 : #(A.filter fun x ↦ π x ∈ gridBand r 5) +
        #{x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t} ≥ t := by
      have huniv : Finset.univ.filter (fun x : Fin (2 * r) ↦ x.1 < t) ⊆
          (A.filter fun x ↦ π x ∈ gridBand r 5) ∪
            {x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t} := by
        intro x hx; have hxlt : x.1 < t := (Finset.mem_filter.mp hx).2
        by_cases hx5 : π x ∈ gridBand r 5
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx5⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨mem_gridBand_iff.mpr ⟨by omega, by omega⟩,
              fun hcell ↦ hx5 (mem_gridCell_iff.mp hcell).2⟩, hxlt⟩))
      have hc_le := Finset.card_le_card huniv
      rw [card_filter_lt_fin (by omega)] at hc_le
      exact hc_le.trans (Finset.card_union_le _ _)
    omega
  have hB := card_gridBand_bounds r 5
  by_cases ht_big : 40 * s ≤ t
  · have h32 : 32 * c ≤ 40 * s := by dsimp [s]; nlinarith
    have hc_le_t : 32 * c ≤ t + 1 := by omega
    have hl := large_t_tail_bound (P := t + 1) (k := (t + 2) / 2) A (gridBand r 5)
      hA_card (by omega) (by omega) (by omega) hc_le_t
    have hpow_nonneg : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ (4 * c) := by positivity
    exact (measureReal_mono hrel (measure_ne_top _ _)).trans (by linarith)
  · have hs := small_t_tail_bound (P := t + 1) (k := (t + 2) / 2) A (gridBand r 5)
      hA_card (by omega) (by omega) hB.2 (by omega) (by omega) hr_ge
    have hexp_nonneg : (0 : ℝ) ≤ Real.exp (-(c : ℝ)) := (Real.exp_pos _).le
    exact (measureReal_mono hrel (measure_ne_top _ _)).trans (by linarith)

private lemma prob_E_suff_le {r : ℕ} (hc : 2000 ≤ natCbrt r) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, 5 * (2 * r) / 6 ≤ t → t < 2 * r - 8 * natCbrt r →
        #{x ∈ gridCell r π 5 0 | t ≤ x.1} ≤
          #{x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1}} ≤
      (r : ℝ) * Real.exp (-(natCbrt r : ℝ)) + ((r : ℝ) / 2) * (8 / 9 : ℝ) ^ (4 * natCbrt r) := by
  set c := natCbrt r; set s := c ^ 2
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r; have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hs_le : 2000 * s ≤ r := by dsimp [s]; nlinarith
  refine prob_forall_Ico_le (by omega) _ fun t ht ↦ ?_
  rcases Finset.mem_Ico.mp ht with ⟨ht_lo, ht_hi⟩
  let A := Finset.univ.filter fun x : Fin (2 * r) ↦ t ≤ x.1
  have hA_eq : A = Finset.univ \ (Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < t) := by
    ext x; simp [A]
  have hA_card : #A = 2 * r - t := by
    rw [hA_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, card_filter_lt_fin (by omega)]
  have hrel : {π : Equiv.Perm (Fin (2 * r)) |
      ¬ (#{x ∈ gridCell r π 5 0 | t ≤ x.1} ≤
        #{x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1})} ⊆
      {π : Equiv.Perm (Fin (2 * r)) |
        (2 * r - t + 1) / 2 ≤ #(A.filter fun x ↦ π x ∈ gridBand r 0)} := by
    intro π hnot; simp only [Set.mem_ofPred_eq] at hnot ⊢
    have h1 : #{x ∈ gridCell r π 5 0 | t ≤ x.1} = #(A.filter fun x ↦ π x ∈ gridBand r 0) := by
      congr 1; ext x
      simp only [A, mem_gridCell_iff, mem_gridBand_iff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    have h2 : #(A.filter fun x ↦ π x ∈ gridBand r 0) +
        #{x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1} ≥ 2 * r - t - 1 := by
      have huniv : (Finset.univ \ (Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < t + 1)) ⊆
          (A.filter fun x ↦ π x ∈ gridBand r 0) ∪
            {x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1} := by
        intro x hx
        have hxgt : t < x.1 := by
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega
        by_cases hx0 : π x ∈ gridBand r 0
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx0⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨mem_gridBand_iff.mpr ⟨by omega, by omega⟩,
              fun hcell ↦ hx0 (mem_gridCell_iff.mp hcell).2⟩, hxgt⟩))
      have hc_le := Finset.card_le_card huniv
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        Fintype.card_fin, card_filter_lt_fin (by omega)] at hc_le
      exact hc_le.trans (Finset.card_union_le _ _)
    omega
  have hB := card_gridBand_bounds r 0
  by_cases ht_big : 40 * s ≤ 2 * r - t - 1
  · have h32 : 32 * c ≤ 40 * s := by dsimp [s]; nlinarith
    have hc_le_t : 32 * c ≤ 2 * r - t := by omega
    have hl := large_t_tail_bound (P := 2 * r - t) (k := (2 * r - t + 1) / 2) A (gridBand r 0)
      hA_card (by omega) (by omega) (by omega) hc_le_t
    have hpow_nonneg : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ (4 * c) := by positivity
    exact (measureReal_mono hrel (measure_ne_top _ _)).trans (by linarith)
  · have hs := small_t_tail_bound (P := 2 * r - t) (k := (2 * r - t + 1) / 2) A (gridBand r 0)
      hA_card (by omega) (by omega) hB.2 (by omega) (by omega) hr_ge
    have hexp_nonneg : (0 : ℝ) ≤ Real.exp (-(c : ℝ)) := (Real.exp_pos _).le
    exact (measureReal_mono hrel (measure_ne_top _ _)).trans (by linarith)

/-- Quantitative failure probability bound for `IsGoodGrid r (natCbrt r ^ 2) (natCbrt r)` for
large `r`. -/
private lemma prob_not_isGoodGrid_le {r : ℕ} (hc : 2000 ≤ natCbrt r) :
    (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | ¬ IsGoodGrid r (natCbrt r ^ 2) (natCbrt r) π} ≤
      64 * (natCbrt r : ℝ) ^ 2 / (r : ℝ) +
        (80 + 2 * (r : ℝ)) * Real.exp (-(natCbrt r : ℝ) / 16) +
        (r : ℝ) * (8 / 9 : ℝ) ^ (4 * natCbrt r) := by
  set c := natCbrt r; set s := c ^ 2
  have hc3 : c ^ 3 ≤ r := natCbrt_cube_le r; have hc2 : 4000000 ≤ c ^ 2 := by nlinarith
  have hr_ge : 8000000000 ≤ r := by nlinarith
  have hc8_le : 8 * c ≤ 2 * r := by
    have : 4 * c ≤ c ^ 3 := by nlinarith
    omega
  let A_tl := Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < 8 * c
  let A_br := Finset.univ.filter fun x : Fin (2 * r) ↦ 2 * r - 8 * c ≤ x.1
  let B_tl := Finset.univ.filter fun y : Fin (2 * r) ↦ 2 * r - 8 * c ≤ y.1
  let B_br := Finset.univ.filter fun y : Fin (2 * r) ↦ y.1 < 8 * c
  have hA_tl_card : #A_tl = 8 * c := card_filter_lt_fin hc8_le
  have hB_br_card : #B_br = 8 * c := card_filter_lt_fin hc8_le
  have hA_br_card : #A_br = 8 * c := by
    have heq : A_br =
        Finset.univ \ (Finset.univ.filter fun x : Fin (2 * r) ↦ x.1 < 2 * r - 8 * c) := by
      ext x; simp [A_br]
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, card_filter_lt_fin (by omega)]; omega
  have hB_tl_card : #B_tl = 8 * c := by
    have heq : B_tl =
        Finset.univ \ (Finset.univ.filter fun y : Fin (2 * r) ↦ y.1 < 2 * r - 8 * c) := by
      ext y; simp [B_tl]
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, card_filter_lt_fin (by omega)]; omega
  have hB5 := card_gridBand_bounds r 5; have hB0 := card_gridBand_bounds r 0
  let M_dom := Finset.univ.filter fun z : Fin (2 * r) ↦
    2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6
  have hM_dom_card : #M_dom = 5 * (2 * r) / 6 - 2 * r / 6 := by
    have heq : M_dom =
        (Finset.univ.filter fun z : Fin (2 * r) ↦ z.1 < 5 * (2 * r) / 6) \
          (Finset.univ.filter fun z : Fin (2 * r) ↦ z.1 < 2 * r / 6) := by
      ext z; simp [M_dom]; omega
    have hsub : (Finset.univ.filter fun z : Fin (2 * r) ↦ z.1 < 2 * r / 6) ⊆
        (Finset.univ.filter fun z : Fin (2 * r) ↦ z.1 < 5 * (2 * r) / 6) := by
      intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; omega
    rw [heq, Finset.card_sdiff_of_subset hsub, card_filter_lt_fin (by omega),
      card_filter_lt_fin (by omega)]
  have hM_dom_ge : 7 * r ≤ 6 * #M_dom := by omega
  let E₁ := {π : Equiv.Perm (Fin (2 * r)) | 1 ≤ #(A_tl.filter fun x ↦ π x ∈ B_tl)}
  let E₂ := {π : Equiv.Perm (Fin (2 * r)) | 1 ≤ #(A_br.filter fun x ↦ π x ∈ B_br)}
  let E₃ := {π : Equiv.Perm (Fin (2 * r)) |
    ¬ #{x ∈ gridCell r π 0 5 | x.1 < 8 * c} ≤ 2 * c}
  let E₄ := {π : Equiv.Perm (Fin (2 * r)) |
    ¬ 2 * c ≤ #(M_dom.filter fun z ↦ π z ∈ B_tl)}
  let E₅ := {π : Equiv.Perm (Fin (2 * r)) |
    ¬ #{x ∈ gridCell r π 5 0 | 2 * r - 8 * c ≤ x.1} ≤ 2 * c}
  let E₆ := {π : Equiv.Perm (Fin (2 * r)) |
    ¬ 2 * c ≤ #(M_dom.filter fun z ↦ π z ∈ B_br)}
  let E₇ := {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, 8 * c ≤ t → t < (2 * r) / 6 →
    #{x ∈ gridCell r π 0 5 | x.1 ≤ t} ≤ #{x ∈ gridBand r 0 \ gridCell r π 0 5 | x.1 < t}}
  let E₈ := {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ t : ℕ, 5 * (2 * r) / 6 ≤ t → t < 2 * r - 8 * c →
    #{x ∈ gridCell r π 5 0 | t ≤ x.1} ≤ #{x ∈ gridBand r 5 \ gridCell r π 5 0 | t < x.1}}
  let E₉ := {π : Equiv.Perm (Fin (2 * r)) | ¬ ∀ i j : Fin 6,
    ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) - s ≤ #(gridCell r π i j) ∧
      #(gridCell r π i j) ≤ ((#(gridBand r i) * #(gridBand r j)) / (2 * r)) + s + 1}
  have hcov : {π : Equiv.Perm (Fin (2 * r)) | ¬ IsGoodGrid r s c π} ⊆
      E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ := by
    intro π hπ; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    simp only [E₁, E₂, E₃, E₄, E₅, E₆, E₇, E₈, E₉, Set.mem_ofPred_eq, not_le, Nat.lt_one_iff,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hno_tl : ∀ x : Fin (2 * r), x.1 < 8 * c → (π x).1 < 2 * r - 8 * c := fun x hx ↦ by
      by_contra hge
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
    have hno_br : ∀ x : Fin (2 * r), 2 * r - 8 * c ≤ x.1 → 8 * c ≤ (π x).1 := fun x hx ↦ by
      by_contra hlt
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
    have hcatch1 : 2 * c ≤ #{z : Fin (2 * r) |
        2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1} := by
      have hcard : #(M_dom.filter fun z ↦ π z ∈ B_tl) = #{z : Fin (2 * r) |
          2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ 2 * r - 8 * c ≤ (π z).1} := by
        congr 1; ext z; simp [M_dom, B_tl]; omega
      exact hcard ▸ (not_lt.mp h4)
    have hcatch2 : 2 * c ≤ #{z : Fin (2 * r) |
        2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c} := by
      have hcard : #(M_dom.filter fun z ↦ π z ∈ B_br) = #{z : Fin (2 * r) |
          2 * r / 6 ≤ z.1 ∧ z.1 < 5 * (2 * r) / 6 ∧ (π z).1 < 8 * c} := by
        congr 1; ext z; simp [M_dom, B_br]; omega
      exact hcard ▸ (not_lt.mp h6)
    exact hπ (isGoodGrid_def.mpr
      ⟨hno_tl, hno_br, not_lt.mp h3, hcatch1, not_lt.mp h5, hcatch2, h7, h8, h9⟩)
  have h1 := prob_E_extreme_le hc A_tl B_tl hA_tl_card hB_tl_card
  have h2 := prob_E_extreme_le hc A_br B_br hA_br_card hB_br_card
  have h3_sub : E₃ ⊆ {π : Equiv.Perm (Fin (2 * r)) |
      ¬ #(A_tl.filter fun x ↦ π x ∈ gridBand r 5) ≤ 2 * c} := by
    intro π hπ
    have hc25 : 25 * c ≤ r := by nlinarith
    have h1r : 8 * c < (0 + 1) * (2 * r) / 6 := by omega
    have hcard : #{x ∈ gridCell r π 0 5 | x.1 < 8 * c} =
        #(A_tl.filter fun x ↦ π x ∈ gridBand r 5) := by
      congr 1; ext x; simp only [A_tl, mem_gridCell_iff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨⟨_, h5⟩, hx⟩ ↦ ⟨hx, h5⟩, fun ⟨hx, h5⟩ ↦ ⟨⟨?_, h5⟩, hx⟩⟩
      rw [mem_gridBand_iff]
      exact ⟨by simp, lt_trans hx h1r⟩
    change ¬ #{x ∈ gridCell r π 0 5 | x.1 < 8 * c} ≤ 2 * c at hπ
    change ¬ #(A_tl.filter fun x ↦ π x ∈ gridBand r 5) ≤ 2 * c
    exact hcard ▸ hπ
  have h3 := (measureReal_mono h3_sub (measure_ne_top _ _)).trans
    (prob_E_head_le hc A_tl (gridBand r 5) hA_tl_card hB5.2)
  have h4 := prob_E_catch_le hc M_dom B_tl hB_tl_card hM_dom_ge
  have h5_sub : E₅ ⊆ {π : Equiv.Perm (Fin (2 * r)) |
      ¬ #(A_br.filter fun x ↦ π x ∈ gridBand r 0) ≤ 2 * c} := by
    intro π hπ
    have hc25 : 25 * c ≤ r := by nlinarith
    have h5r : 5 * (2 * r) / 6 ≤ 2 * r - 8 * c := by omega
    have h6r : (5 + 1) * (2 * r) / 6 = 2 * r := by omega
    have hcard : #{x ∈ gridCell r π 5 0 | 2 * r - 8 * c ≤ x.1} =
        #(A_br.filter fun x ↦ π x ∈ gridBand r 0) := by
      congr 1; ext x; simp only [A_br, mem_gridCell_iff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨⟨_, h0⟩, hx⟩ ↦ ⟨hx, h0⟩, fun ⟨hx, h0⟩ ↦ ⟨⟨?_, h0⟩, hx⟩⟩
      rw [mem_gridBand_iff]
      exact ⟨le_trans h5r hx, h6r.symm ▸ x.2⟩
    change ¬ #{x ∈ gridCell r π 5 0 | 2 * r - 8 * c ≤ x.1} ≤ 2 * c at hπ
    change ¬ #(A_br.filter fun x ↦ π x ∈ gridBand r 0) ≤ 2 * c
    exact hcard ▸ hπ
  have h5 := (measureReal_mono h5_sub (measure_ne_top _ _)).trans
    (prob_E_head_le hc A_br (gridBand r 0) hA_br_card hB0.2)
  have h6 := prob_E_catch_le hc M_dom B_br hB_br_card hM_dom_ge
  have h7 := prob_E_pref_le hc; have h8 := prob_E_suff_le hc; have h9 := prob_E_cells_le hc
  have hexp_le : Real.exp (-(c : ℝ)) ≤ Real.exp (-(c : ℝ) / 16) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith
  have hunion : (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉) ≤
      (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₁ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₂ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₃ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₄ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₅ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₆ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₇ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₈ +
        (Equiv.Perm.uniformMeasure (Fin (2 * r))).real E₉ := by
    have u8 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r)))
      (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈) E₉
    have u7 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r)))
      (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇) E₈
    have u6 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r)))
      (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) E₇
    have u5 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r)))
      (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) E₆
    have u4 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r)))
      (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅
    have u3 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r)))
      (E₁ ∪ E₂ ∪ E₃) E₄
    have u2 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r))) (E₁ ∪ E₂) E₃
    have u1 := measureReal_union_le (μ := Equiv.Perm.uniformMeasure (Fin (2 * r))) E₁ E₂
    linarith
  have hmono :=
    measureReal_mono (μ := Equiv.Perm.uniformMeasure (Fin (2 * r))) hcov (measure_ne_top _ _)
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  calc (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
        {π | ¬ IsGoodGrid r (natCbrt r ^ 2) (natCbrt r) π}
      ≤ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
          (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉) := hmono
    _ ≤ _ := hunion
    _ ≤ 32 * (c : ℝ) ^ 2 / (r : ℝ) +
          32 * (c : ℝ) ^ 2 / (r : ℝ) +
          2 * Real.exp (-(c : ℝ) / 16) +
          2 * Real.exp (-(c : ℝ)) +
          2 * Real.exp (-(c : ℝ) / 16) +
          2 * Real.exp (-(c : ℝ)) +
          ((r : ℝ) * Real.exp (-(c : ℝ)) + ((r : ℝ) / 2) * (8 / 9) ^ (4 * c)) +
          ((r : ℝ) * Real.exp (-(c : ℝ)) + ((r : ℝ) / 2) * (8 / 9) ^ (4 * c)) +
          72 * Real.exp (-(c : ℝ)) := by gcongr
    _ ≤ 32 * (c : ℝ) ^ 2 / (r : ℝ) +
          32 * (c : ℝ) ^ 2 / (r : ℝ) +
          2 * Real.exp (-(c : ℝ) / 16) +
          2 * Real.exp (-(c : ℝ) / 16) +
          2 * Real.exp (-(c : ℝ) / 16) +
          2 * Real.exp (-(c : ℝ) / 16) +
          ((r : ℝ) * Real.exp (-(c : ℝ) / 16) + ((r : ℝ) / 2) * (8 / 9) ^ (4 * c)) +
          ((r : ℝ) * Real.exp (-(c : ℝ) / 16) + ((r : ℝ) / 2) * (8 / 9) ^ (4 * c)) +
          72 * Real.exp (-(c : ℝ) / 16) := by gcongr
    _ = 64 * (c : ℝ) ^ 2 / (r : ℝ) +
          (80 + 2 * (r : ℝ)) * Real.exp (-(c : ℝ) / 16) +
          (r : ℝ) * (8 / 9 : ℝ) ^ (4 * c) := by ring

private lemma tendsto_prob_bound_zero :
    Tendsto (fun r : ℕ ↦
      64 * (natCbrt r : ℝ) ^ 2 / (r : ℝ) +
        (80 + 2 * (r : ℝ)) * Real.exp (-(natCbrt r : ℝ) / 16) +
        (r : ℝ) * (8 / 9 : ℝ) ^ (4 * natCbrt r)) atTop (𝓝 0) := by
  have hc_pos_of_ge8 : ∀ r : ℕ, 8 ≤ r → 1 ≤ natCbrt r := fun r hr ↦ by
    have hlt := lt_succ_natCbrt_cube r; by_contra h0
    have heq : natCbrt r = 0 := by omega
    rw [heq] at hlt; norm_num at hlt; omega
  have hterm1 : Tendsto (fun r : ℕ ↦ 64 * (natCbrt r : ℝ) ^ 2 / (r : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ ↦ (64 : ℝ) / (natCbrt r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_natCbrt_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 8] with r hr
    have hr_ge : (natCbrt r : ℝ) ^ 3 ≤ (r : ℝ) := by exact_mod_cast natCbrt_cube_le r
    have hc_ge1 : (1 : ℝ) ≤ (natCbrt r : ℝ) := by exact_mod_cast hc_pos_of_ge8 r hr
    have hc_sq : (1 : ℝ) ≤ (natCbrt r : ℝ) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hterm2 : Tendsto (fun r : ℕ ↦ (80 + 2 * (r : ℝ)) * Real.exp (-(natCbrt r : ℝ) / 16))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ ↦ (17592186044416 : ℝ) / ((natCbrt r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp tendsto_natCbrt_atTop |>.atTop_add tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 8] with r hr
    have hr_lt : (r : ℝ) < ((natCbrt r : ℝ) + 1) ^ 3 := by exact_mod_cast lt_succ_natCbrt_cube r
    have hsum_le := Real.sum_le_exp_of_nonneg
      (show (0 : ℝ) ≤ (natCbrt r : ℝ) / 16 by positivity) 5
    have h4 : ((natCbrt r : ℝ)) ^ 4 / 1572864 ≤ Real.exp ((natCbrt r : ℝ) / 16) := by
      have hsingle := Finset.single_le_sum
        (f := fun i : ℕ ↦ ((natCbrt r : ℝ) / 16) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (by decide : 4 ∈ Finset.range 5)
      have h4' : ((natCbrt r : ℝ)) ^ 4 / 1572864 =
          ((natCbrt r : ℝ) / 16) ^ 4 / ((4 : ℕ).factorial : ℝ) := by
        simp [Nat.factorial]; ring
      exact h4'.symm ▸ hsingle.trans hsum_le
    have hc_ge1 : (1 : ℝ) ≤ (natCbrt r : ℝ) := by exact_mod_cast hc_pos_of_ge8 r hr
    have hc_sq : (1 : ℝ) ≤ (natCbrt r : ℝ) ^ 2 := by nlinarith
    have hc_cube : (1 : ℝ) ≤ (natCbrt r : ℝ) ^ 3 := by nlinarith
    have hc_four : ((natCbrt r : ℝ) + 1) ^ 4 ≤ 16 * (natCbrt r : ℝ) ^ 4 := by nlinarith
    have hneg : -(natCbrt r : ℝ) / 16 = -((natCbrt r : ℝ) / 16) := by ring
    rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hterm3 : Tendsto (fun r : ℕ ↦ (r : ℝ) * (8 / 9 : ℝ) ^ (4 * natCbrt r)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ ↦ (98304 : ℝ) / ((natCbrt r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp tendsto_natCbrt_atTop |>.atTop_add tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 8] with r hr
    have hr_lt : (r : ℝ) < ((natCbrt r : ℝ) + 1) ^ 3 := by exact_mod_cast lt_succ_natCbrt_cube r
    have hpow_ge : ((natCbrt r : ℝ)) ^ 4 ≤ 6144 * (9 / 8 : ℝ) ^ (4 * natCbrt r) := by
      have h1 : (1 + (1 / 2 : ℝ)) ≤ (9 / 8 : ℝ) ^ 4 := by norm_num
      have h2 : (1 + (1 / 2 : ℝ)) ^ natCbrt r ≤ (9 / 8 : ℝ) ^ (4 * natCbrt r) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h1 _
      have h3 : ((natCbrt r : ℝ)) ^ 4 ≤ 6144 * (1 + (1 / 2 : ℝ)) ^ natCbrt r := by
        rcases lt_or_ge (natCbrt r) 6 with hlt6 | hge6
        · have hc1 := hc_pos_of_ge8 r hr
          have : natCbrt r = 1 ∨ natCbrt r = 2 ∨ natCbrt r = 3 ∨
              natCbrt r = 4 ∨ natCbrt r = 5 := by omega
          rcases this with h | h | h | h | h <;> rw [h] <;> norm_num
        · have hsum : (∑ m ∈ Finset.range (natCbrt r + 1),
              (1 / 2 : ℝ) ^ m * (1 : ℝ) ^ (natCbrt r - m) * ((natCbrt r).choose m : ℝ)) =
              (1 + (1 / 2 : ℝ)) ^ natCbrt r := by rw [← add_pow]; ring
          have hmem : 4 ∈ Finset.range (natCbrt r + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega : 4 ≤ natCbrt r))
          have hterm4 := Finset.single_le_sum
            (f := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (1 : ℝ) ^ (natCbrt r - m) *
              ((natCbrt r).choose m : ℝ))
            (fun _ _ ↦ by positivity) hmem
          rw [hsum] at hterm4
          have hch4 : ((natCbrt r : ℝ) - 3) ^ 4 / 24 ≤ ((natCbrt r).choose 4 : ℝ) := by
            have hdesc : (natCbrt r - 3) ^ 4 ≤ (natCbrt r).descFactorial 4 := by
              have h1 : natCbrt r - 3 ≤ natCbrt r := Nat.sub_le _ _
              have h2 : natCbrt r - 3 ≤ natCbrt r - 1 := by omega
              have h3 : natCbrt r - 3 ≤ natCbrt r - 2 := by omega
              have hm1 : (natCbrt r - 3) ^ 2 ≤ (natCbrt r - 3) * (natCbrt r - 2) := by
                rw [sq]; exact Nat.mul_le_mul_left _ h3
              have hm2 : (natCbrt r - 3) ^ 3 ≤
                  (natCbrt r - 3) * (natCbrt r - 2) * (natCbrt r - 1) := by
                rw [pow_succ]; exact Nat.mul_le_mul hm1 h2
              have hm3 : (natCbrt r - 3) ^ 4 ≤
                  (natCbrt r - 3) * (natCbrt r - 2) * (natCbrt r - 1) * (natCbrt r) := by
                rw [pow_succ]; exact Nat.mul_le_mul hm2 h1
              have hassoc : (natCbrt r - 3) * (natCbrt r - 2) * (natCbrt r - 1) * (natCbrt r) =
                  (natCbrt r - 3) * ((natCbrt r - 2) * ((natCbrt r - 1) * (natCbrt r - 0))) := by
                simp only [Nat.sub_zero]; ring
              simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]; omega
            have hfac : 24 * (natCbrt r).choose 4 = (natCbrt r).descFactorial 4 := by
              simpa [Nat.factorial] using
                (Nat.descFactorial_eq_factorial_mul_choose (natCbrt r) 4).symm
            have hcast : (((natCbrt r - 3) ^ 4 : ℕ) : ℝ) ≤ 24 * ((natCbrt r).choose 4 : ℝ) := by
              exact_mod_cast (hdesc.trans hfac.symm.le)
            have hsub_r : ((natCbrt r : ℝ) - 3) ≤ ((natCbrt r - 3 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : 3 ≤ natCbrt r)]; norm_num
            have hpow4 : ((natCbrt r : ℝ) - 3) ^ 4 ≤ (((natCbrt r - 3) ^ 4 : ℕ) : ℝ) := by
              push_cast
              exact pow_le_pow_left₀
                (by linarith [show (6 : ℝ) ≤ (natCbrt r : ℝ) by exact_mod_cast hge6]) hsub_r 4
            have hcomb := hpow4.trans hcast
            linarith
          have hc_ge6 : (6 : ℝ) ≤ (natCbrt r : ℝ) := by exact_mod_cast hge6
          have hx4 : (natCbrt r : ℝ) ^ 4 ≤ 16 * ((natCbrt r : ℝ) - 3) ^ 4 := by
            have hx2 : (natCbrt r : ℝ) ^ 2 ≤ 4 * ((natCbrt r : ℝ) - 3) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (natCbrt r : ℝ), sq_nonneg ((natCbrt r : ℝ) - 3)]
          have h32 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
          simp only [one_pow, mul_one] at hterm4; norm_num at hterm4; rw [h32]
          have hch4' : ((natCbrt r : ℝ) - 3) ^ 4 ≤ 24 * ((natCbrt r).choose 4 : ℝ) := by linarith
          linarith [hterm4, hch4', hx4]
      nlinarith
    have hc_ge1 : (1 : ℝ) ≤ (natCbrt r : ℝ) := by exact_mod_cast hc_pos_of_ge8 r hr
    have hc_sq : (1 : ℝ) ≤ (natCbrt r : ℝ) ^ 2 := by nlinarith
    have hc_cube : (1 : ℝ) ≤ (natCbrt r : ℝ) ^ 3 := by nlinarith
    have hc_four : ((natCbrt r : ℝ) + 1) ^ 4 ≤ 16 * (natCbrt r : ℝ) ^ 4 := by nlinarith
    have hpow_eq : (8 / 9 : ℝ) ^ (4 * natCbrt r) = ((9 / 8 : ℝ) ^ (4 * natCbrt r))⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hpow_eq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (natCbrt r : ℝ) + 1 by positivity)
      (show (0 : ℝ) ≤ (9 / 8 : ℝ) ^ (4 * natCbrt r) by positivity)]
  simpa using (hterm1.add hterm2).add hterm3

private lemma hasOrientedTightRTwins_patAsc_even_aas :
    Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ?_ tendsto_prob_bound_zero
    filter_upwards [tendsto_natCbrt_atTop.eventually_ge_atTop 2000] with r hc
    have hsub : {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}ᶜ ⊆
        {π : Equiv.Perm (Fin (2 * r)) | ¬ IsGoodGrid r (natCbrt r ^ 2) (natCbrt r) π} := by
      intro π hπ hgood; apply hπ
      obtain ⟨U, W, hU, hdisj, hunion, f, hbij, hlt, hval⟩ :=
        exists_ascent_matching_of_good hc (natCbrt_cube_le r) rfl hgood
      exact hasOrientedTightRTwins_patAsc_of_bipartite_matching hU hdisj hunion hbij hlt hval
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (prob_not_isGoodGrid_le hc)
  have heq : (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}) =
      fun r : ℕ ↦ 1 - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
        {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}ᶜ := by
    ext r; rw [measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]; ring
  rw [heq]
  have hsub : Tendsto (fun r : ℕ ↦ (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}ᶜ)
      atTop (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hcompl
  simpa using hsub

private lemma hasOrientedTightRTwins_patDesc_even_aas :
    Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patDesc}) atTop (𝓝 1) := by
  have heq : (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patDesc}) =
      fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
        {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc} := by
    ext r
    have hpre : {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patDesc} =
        (fun π : Equiv.Perm (Fin (2 * r)) ↦ revPermFin (2 * r) * π) ⁻¹'
          {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc} := by
      ext π; exact hasOrientedTightRTwins_patDesc_iff π
    have hmeas : Measurable (fun π : Equiv.Perm (Fin (2 * r)) ↦ revPermFin (2 * r) * π) :=
      measurable_of_finite _
    rw [hpre, measureReal_def, ← Measure.map_apply hmeas MeasurableSpace.measurableSet_top,
      Equiv.Perm.map_mulLeft_uniformMeasure, ← measureReal_def]
  rw [heq]; exact hasOrientedTightRTwins_patAsc_even_aas

/-- **Both $(0, 1)$- and $(1, 0)$-oriented tight $r$-twins a.a.s. in $\Pi_{2r}$**:
as $r \to \infty$, a uniformly random permutation $\Pi_{2r} \in S_{2r}$ asymptotically almost
surely simultaneously contains tight $r$-twins of length $2$ similar to $(0, 1)$ and tight
$r$-twins of length $2$ similar to $(1, 0)$. -/
theorem hasTightRTwins_two_both_orientations_aas :
    Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) |
        HasOrientedTightRTwins π r patAsc ∧ HasOrientedTightRTwins π r patDesc})
      atTop (𝓝 1) := by
  let E₁ := fun r : ℕ ↦ {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patAsc}
  let E₂ := fun r : ℕ ↦ {π : Equiv.Perm (Fin (2 * r)) | HasOrientedTightRTwins π r patDesc}
  have hcompl1 : Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r)ᶜ)
      atTop (𝓝 0) := by
    have heq : (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r)ᶜ) =
        fun r : ℕ ↦ 1 - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r) := by
      ext r; rw [measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]
    rw [heq]
    have hsub : Tendsto
        (fun r : ℕ ↦ (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r))
        atTop (𝓝 ((1 : ℝ) - 1)) := tendsto_const_nhds.sub hasOrientedTightRTwins_patAsc_even_aas
    simpa using hsub
  have hcompl2 : Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₂ r)ᶜ)
      atTop (𝓝 0) := by
    have heq : (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₂ r)ᶜ) =
        fun r : ℕ ↦ 1 - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₂ r) := by
      ext r; rw [measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]
    rw [heq]
    have hsub : Tendsto
        (fun r : ℕ ↦ (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₂ r))
        atTop (𝓝 ((1 : ℝ) - 1)) := tendsto_const_nhds.sub hasOrientedTightRTwins_patDesc_even_aas
    simpa using hsub
  have hcompl_inter : Tendsto (fun r : ℕ ↦
      (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r ∩ E₂ r)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun r ↦ ?_)
      (by simpa using hcompl1.add hcompl2)
    rw [Set.compl_inter]; exact measureReal_union_le _ _
  have heq : (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) |
        HasOrientedTightRTwins π r patAsc ∧ HasOrientedTightRTwins π r patDesc}) =
      fun r : ℕ ↦ 1 - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r ∩ E₂ r)ᶜ := by
    ext r
    have hset : {π : Equiv.Perm (Fin (2 * r)) |
        HasOrientedTightRTwins π r patAsc ∧ HasOrientedTightRTwins π r patDesc} = E₁ r ∩ E₂ r := rfl
    rw [hset, measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]; ring
  rw [heq]
  have hsub : Tendsto (fun r : ℕ ↦
      (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin (2 * r))).real (E₁ r ∩ E₂ r)ᶜ)
      atTop (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hcompl_inter
  simpa using hsub

/-- **Theorem `\ref{r2Pi}`**: for even lengths $n = 2r$, a uniformly random permutation
$\Pi_{2r} \in S_{2r}$ asymptotically almost surely has maximum tight $2$-twin multiplicity
$r_{tt}^{(2)}(\Pi_{2r}) = r$. -/
theorem maxTightTwinMult_two_even_aas :
    Tendsto (fun r : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
      {π : Equiv.Perm (Fin (2 * r)) | maxTightTwinMult 2 π = r}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hasOrientedTightRTwins_patAsc_even_aas
    tendsto_const_nhds (fun r ↦ ?_) (fun r ↦ ?_)
  · refine measureReal_mono (fun π hπ ↦ ?_) (measure_ne_top _ _)
    exact maxTightTwinMult_two_eq_of_hasTightRTwins (hasTightRTwins_of_oriented hπ)
  · have hle : (Equiv.Perm.uniformMeasure (Fin (2 * r)))
        {π : Equiv.Perm (Fin (2 * r)) | maxTightTwinMult 2 π = r} ≤ 1 := prob_le_one
    change (Equiv.Perm.uniformMeasure (Fin (2 * r))).real
        {π : Equiv.Perm (Fin (2 * r)) | maxTightTwinMult 2 π = r} ≤ 1
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

end Asymptotics

end Papers.arxiv_2105_02591
