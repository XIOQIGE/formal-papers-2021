module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.AlmostAllDisjoint
public import Papers.arxiv_2111_03526.PairDecomposition

/-!
# Case 3: Asymptotic Normality for Sparse Limit Probability `a = 0`

Formalizes `\label{eq:if_case3_moment}` and Case 3 (`\label{proof: casea=0}`) of Section 3
(`\label{sec:mainProofIf}`) of `solutions-systems-draft_06.tex`:
uniform centered-product estimate (`\label{eq:if_case3_moment}`), compounded variance lower
bounds, non-paired tuple negligibility (`B_k = o(μ_2^{k/2})`), and the standard-normal limit of
`typeSolCount` when `p (ψ k) → 0` and `n p^{c(A_P)} → ∞`.

## Main declarations

* `abs_integral_prod_solSetCentered_sub_pow_le`: `\label{eq:if_case3_moment}`.
* `tendstoInDistribution_stdRV_typeSolCount_of_tendsto_zero`,
  `threeAPMatrix_tendstoInDistribution_stdRV_of_tendsto_zero`: `\label{proof: casea=0}` and its
  joint non-vacuity witness on `threeAPMatrix = [[1, -2, 1]]`.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:mainProofIf}`:
* `\label{eq:if_case3_moment}`: `abs_integral_prod_solSetCentered_sub_pow_le`.
* `\label{proof: casea=0}`: `tendstoInDistribution_stdRV_typeSolCount_of_tendsto_zero`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Finset Matrix Nat ProbabilityTheory Topology

section CaseSparsePHelpers
private lemma exists_erase_minDeg_ge_one {k : ℕ} (R : Fin k → Fin k → Prop)
    (hR_sym : ∀ i j, R i j → R j i) (hmin : ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ R i j)
    (hnot : ¬ ∀ i : Fin k, ∃! j : Fin k, j ≠ i ∧ R i j) :
    ∃ i : Fin k, ∀ u : Fin k, u ≠ i → ∃ v : Fin k, v ≠ i ∧ v ≠ u ∧ R u v := by
  by_cases hleaf : ∃ i : Fin k, (∃! u : Fin k, u ≠ i ∧ R i u) ∧
      ∀ u : Fin k, u ≠ i → R i u → ∃ v₁ v₂ : Fin k, v₁ ≠ v₂ ∧ v₁ ≠ u ∧ v₂ ≠ u ∧ R u v₁ ∧ R u v₂
  · obtain ⟨i, ⟨u, ⟨hui, hRiu⟩, huniq⟩, hdeg⟩ := hleaf
    obtain ⟨v₁, v₂, hv12, hv1u, hv2u, hRuv1, hRuv2⟩ := hdeg u hui hRiu
    refine ⟨i, fun w hwi ↦ ?_⟩; by_cases hwu : w = u
    · subst hwu; by_cases hv1i : v₁ = i
      · exact ⟨v₂, fun h ↦ hv12 (hv1i.trans h.symm), hv2u, hRuv2⟩
      · exact ⟨v₁, hv1i, hv1u, hRuv1⟩
    · obtain ⟨v, hvw, hRwv⟩ := hmin w
      exact ⟨v, fun hvi ↦ hwu (huniq w ⟨hwi, hvi ▸ hR_sym w v hRwv⟩), hvw, hRwv⟩
  · push Not at hnot hleaf; obtain ⟨a, ha_not⟩ := hnot; obtain ⟨b₁, hb1a, hRab1⟩ := hmin a
    obtain ⟨b₂, hb21, hb2a, hRab2⟩ : ∃ b₂ : Fin k, b₂ ≠ b₁ ∧ b₂ ≠ a ∧ R a b₂ := by
      by_contra hno; push Not at hno
      exact ha_not ⟨b₁, ⟨hb1a, hRab1⟩, fun b ⟨hba, hRab⟩ ↦ by_contra fun hne ↦ hno b hne hba hRab⟩
    refine ⟨a, fun w hwa ↦ ?_⟩; by_contra hnone; push Not at hnone
    obtain ⟨u, huw, hRwu, hu_imp⟩ := hleaf w (by
      obtain ⟨v₀, hv0w, hRwv0⟩ := hmin w
      have hv0a : v₀ = a := by_contra fun hne ↦ hnone v₀ hne hv0w hRwv0; subst hv0a
      exact ⟨v₀, ⟨hwa.symm, hRwv0⟩, fun u ⟨huw, hRwu⟩ ↦ by_contra fun hua ↦ hnone u hua huw hRwu⟩)
    have hua : u = a := by_contra fun hne ↦ hnone u hne huw hRwu
    subst hua; exact hu_imp b₁ b₂ hb21.symm hb1a hb2a hRab1 hRab2
private lemma goodTupleFinset_removeNth_mem_of_not_mem_pairedTupleFinset {r m t : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n : ℕ}
    {χ : Fin (t + 1) → Fin m → ℤ} (hχ : χ ∈ goodTupleFinset A Pset b n (t + 1))
    (hnp : χ ∉ pairedTupleFinset A Pset b n (t + 1)) :
    ∃ i : Fin (t + 1), (fun a ↦ χ (i.succAbove a)) ∈ goodTupleFinset A Pset b n t := by
  rw [mem_goodTupleFinset] at hχ; rw [mem_pairedTupleFinset] at hnp
  obtain ⟨i, hi⟩ := exists_erase_minDeg_ge_one (fun i j ↦ ¬ Disjoint (solImg (χ i)) (solImg (χ j)))
    (fun _ _ h hdj ↦ h hdj.symm) hχ.2 fun h ↦ hnp ⟨hχ.1, h⟩
  refine ⟨i, mem_goodTupleFinset.mpr ⟨fun a ↦ hχ.1 (i.succAbove a), fun a ↦ ?_⟩⟩
  obtain ⟨v, hvi, hva, hnd⟩ := hi (i.succAbove a) (i.succAbove_ne a)
  obtain ⟨b', hb'⟩ := (Fin.eq_self_or_eq_succAbove i v).resolve_left hvi
  exact ⟨b', fun heq ↦ hva (hb'.trans (congrArg i.succAbove heq)), hb' ▸ hnd⟩
private lemma card_biUnion_add_one_le_sum_of_not_disjoint {ι : Type*}
    (s : Finset ι) (f : ι → Finset ℤ) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hnd : ¬ Disjoint (f a) (f b)) : #(s.biUnion f) + 1 ≤ ∑ i ∈ s, #(f i) := by
  classical
  let s' := (s.erase a).erase b
  have h1 := ((Finset.card_le_card (fun z hz ↦ by
    obtain ⟨i, his, hzi⟩ := Finset.mem_biUnion.mp hz
    by_cases hia : i = a; · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hia ▸ hzi))
    · by_cases hib : i = b; · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hib ▸ hzi))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, his⟩⟩, hzi⟩) :
    s.biUnion f ⊆ (f a ∪ f b) ∪ s'.biUnion f)).trans (Finset.card_union_le _ _))
  have hinter : 1 ≤ #(f a ∩ f b) := Nat.one_le_iff_ne_zero.mpr
    (Finset.card_ne_zero.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd))
  have hc := Finset.card_union_add_card_inter (f a) (f b)
  have h3 : #(s'.biUnion f) ≤ ∑ i ∈ s', #(f i) := Finset.card_biUnion_le
  have hsum : ∑ i ∈ s, #(f i) = #(f a) + #(f b) + ∑ i ∈ s', #(f i) := by
    rw [← Finset.add_sum_erase s (fun i ↦ #(f i)) ha,
      ← Finset.add_sum_erase (s.erase a) (fun i ↦ #(f i)) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)]
    ring
  omega
private lemma card_biUnion_add_one_le_card_biUnion_add_sum {k : ℕ}
    (V : Fin k → Finset ℤ) (hgood : ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ ¬ Disjoint (V i) (V j))
    {I : Finset (Fin k)} (hI : I ≠ Finset.univ) :
    #(Finset.univ.biUnion V) + 1 ≤ #(I.biUnion V) + ∑ j ∈ Iᶜ, #(V j) := by
  classical
  have hIc : Iᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hI <| by
    ext i; have hni : i ∉ Iᶜ := h0 ▸ Finset.notMem_empty i; simp_all
  have huniv_sub : Finset.univ.biUnion V ⊆ I.biUnion V ∪ Iᶜ.biUnion V := fun z hz ↦ by
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    exact (Classical.em (i ∈ I)).elim
      (fun hi ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hzi⟩))
      (fun hi ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_compl.mpr hi, hzi⟩))
  by_cases hcross : ∃ j₀ ∈ Iᶜ, ∃ i₀ ∈ I, ¬ Disjoint (V j₀) (V i₀)
  · obtain ⟨j₀, hj₀, i₀, hi₀, hnd⟩ := hcross; obtain ⟨z, hzj, hzi⟩ := Finset.not_disjoint_iff.mp hnd
    have hinter : 1 ≤ #(I.biUnion V ∩ Iᶜ.biUnion V) := Nat.one_le_iff_ne_zero.mpr
      (Finset.card_ne_zero.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
        (Finset.not_disjoint_iff.mpr ⟨z, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hzi⟩,
          Finset.mem_biUnion.mpr ⟨j₀, hj₀, hzj⟩⟩)))
    have hc_u := Finset.card_union_add_card_inter (I.biUnion V) (Iᶜ.biUnion V)
    have hle1 := Finset.card_le_card huniv_sub
    have hle2 : #(Iᶜ.biUnion V) ≤ ∑ j ∈ Iᶜ, #(V j) := Finset.card_biUnion_le; omega
  · push Not at hcross; obtain ⟨j₀, hj₀⟩ := hIc; obtain ⟨j₁, hjne, hjnd⟩ := hgood j₀
    have hj₁ : j₁ ∈ Iᶜ := Finset.mem_compl.mpr fun hj1I ↦ absurd (hcross j₀ hj₀ j₁ hj1I) hjnd
    have h1 := card_biUnion_add_one_le_sum_of_not_disjoint Iᶜ V hj₀ hj₁ hjne.symm hjnd
    have h2 := (Finset.card_le_card huniv_sub).trans (Finset.card_union_le _ _); omega

/-- **Uniform centered-product asymptotic (`\label{eq:if_case3_moment}`):** for any `k`-tuple
`χ ∈ goodTupleFinset A Pset b n k`, the difference between `𝔼[∏ i, solSetCentered p (χ i)]` and
`p ^ #⋃ i, solImg (χ i)` is bounded by `2 ^ k * p * p ^ #⋃ i, solImg (χ i)`. -/
theorem abs_integral_prod_solSetCentered_sub_pow_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n k : ℕ}
    (p : unitInterval) {χ : Fin k → Fin m → ℤ} (hχ : χ ∈ goodTupleFinset A Pset b n k) :
    |∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p -
        (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ solImg (χ i))| ≤
      (2 : ℝ) ^ k * (p : ℝ) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ solImg (χ i)) := by
  classical
  have hχ_mem := mem_goodTupleFinset.mp hχ
  have hsub_n (i : Fin k) : (solImg (χ i) : Set ℤ) ⊆ (intInterval n : Set ℤ) :=
    solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hχ_mem.1 i)).2.2
  have hexp (S : Set ℤ) : (∏ i : Fin k, solSetCentered p (χ i) S) =
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Iᶜ, (-(p : ℝ) ^ #(solImg (χ j)))) * ∏ i ∈ I, solSetInd (χ i) S := by
    rw [show (∏ i : Fin k, solSetCentered p (χ i) S) =
        ∏ i : Fin k, (solSetInd (χ i) S + (-(p : ℝ) ^ #(solImg (χ i)))) from
      Finset.prod_congr rfl fun i _ ↦ by rw [solSetCentered_def, sub_eq_add_neg], Finset.prod_add]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, mul_comm]
  have hint_eq : ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p =
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Iᶜ, (-(p : ℝ) ^ #(solImg (χ j)))) * (p : ℝ) ^ #(I.biUnion fun i ↦ solImg (χ i)) := by
    simp_rw [hexp]; rw [integral_finsetSum _ fun I _ ↦ Integrable.const_mul (Integrable.of_bound
      ((Finset.measurable_prod I fun i _ ↦ measurable_solSetInd (χ i)).aestronglyMeasurable) 1
      (ae_of_all _ fun S ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ abs_solSetInd_le_one (χ i) S)) _]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [integral_const_mul, integral_prod_solSetInd p I fun i _ ↦ hsub_n i]
  let U := Finset.univ.biUnion fun i : Fin k ↦ solImg (χ i)
  rw [hint_eq, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.rfl)),
    show (∏ j ∈ (Finset.univ : Finset (Fin k))ᶜ, (-(p : ℝ) ^ #(solImg (χ j)))) *
      (p : ℝ) ^ #((Finset.univ : Finset (Fin k)).biUnion fun i ↦ solImg (χ i)) =
      (p : ℝ) ^ #U by rw [Finset.compl_univ, Finset.prod_empty, one_mul], add_sub_cancel_left]
  have hterm_le : ∀ I ∈ (Finset.univ : Finset (Fin k)).powerset.erase Finset.univ,
      |(∏ j ∈ Iᶜ, (-(p : ℝ) ^ #(solImg (χ j)))) *
        (p : ℝ) ^ #(I.biUnion fun i ↦ solImg (χ i))| ≤ (p : ℝ) * (p : ℝ) ^ #U := fun I hI ↦ by
    rw [abs_mul, Finset.abs_prod, abs_of_nonneg (pow_nonneg p.2.1 _),
      show (∏ j ∈ Iᶜ, |-(p : ℝ) ^ #(solImg (χ j))|) = (p : ℝ) ^ (∑ j ∈ Iᶜ, #(solImg (χ j))) by
        rw [show (∏ j ∈ Iᶜ, |-(p : ℝ) ^ #(solImg (χ j))|) = ∏ j ∈ Iᶜ, (p : ℝ) ^ #(solImg (χ j)) from
          Finset.prod_congr rfl fun j _ ↦ by rw [abs_neg, abs_of_nonneg (pow_nonneg p.2.1 _)],
          Finset.prod_pow_eq_pow_sum], ← pow_add, ← pow_succ']
    have hexp_ge := card_biUnion_add_one_le_card_biUnion_add_sum (fun i ↦ solImg (χ i))
      hχ_mem.2 (Finset.mem_erase.mp hI).1
    exact pow_le_pow_of_le_one p.2.1 p.2.2 (by dsimp [U]; omega)
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_sum hterm_le).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg p.2.1 (pow_nonneg p.2.1 _))
  exact_mod_cast (Finset.card_erase_le.trans_eq
    (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]))
private lemma integral_prod_solSetCentered_bounds_of_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n k : ℕ}
    {p : unitInterval} (hp : (2 : ℝ) ^ k * (p : ℝ) ≤ 1 / 2) {χ : Fin k → Fin m → ℤ}
    (hχ : χ ∈ goodTupleFinset A Pset b n k) :
    (1 / 2 : ℝ) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ solImg (χ i)) ≤
      ∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p ∧
    |∫ S, (∏ i : Fin k, solSetCentered p (χ i) S) ∂randIntSet n p| ≤
      (3 / 2 : ℝ) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ solImg (χ i)) := by
  have habs := abs_integral_prod_solSetCentered_sub_pow_le p hχ
  have herr := mul_le_mul_of_nonneg_right hp
    (pow_nonneg p.2.1 #(Finset.univ.biUnion fun i ↦ solImg (χ i)))
  rw [abs_le] at habs
  exact ⟨by linarith [habs.1], abs_le.mpr ⟨by linarith [habs.1], by linarith [habs.2]⟩⟩
private lemma variance_typeSolCount_ge_compound_lb {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))}
    (hP_mem : P ∈ Pset) (hP_pos : P ∈ posPartSet A)
    (hP_ne : (properSolSet (contractedMatrix A P) b).Nonempty)
    {Q : Finset (Fin #P.parts)} (hQ : Q.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      c * (n : ℝ) ^ (2 * #P.parts - 2 * intRank A - (#Q - colDropRank (contractedMatrix A P) Q)) *
        (p : ℝ) ^ (2 * #P.parts - #Q) * (1 - (p : ℝ)) ≤
        Var[typeSolCount A Pset b n; randIntSet n p] := by
  classical
  let B := contractedMatrix A P; have hB_pos : IsPositive B := (mem_posPartSet.mp hP_pos).2
  have hB_rk : intRank B = intRank A := mem_validPartSet.mp (mem_posPartSet.mp hP_pos).1
  let Q' := compoundSuperset B Q; have hQsub : Q ⊆ Q' := subset_compoundSuperset B Q
  have hQ'ne : Q'.Nonempty := hQ.mono hQsub
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset_compoundSuperset hB_pos
    (let ⟨y, hy⟩ := hP_ne; ⟨y, properSolSet_subset_solSet B b hy⟩) Q
  refine ⟨c, hc0, N₀, fun n hn p ↦ ?_⟩
  let idQ : ↥Q' ↪ Fin #P.parts := Function.Embedding.subtype _
  let eP := contractedSolEquiv A P b (intInterval n : Set ℤ)
  let toTuple : (Fin (#P.parts + #P.parts - #Q') → ℤ) → (Fin 2 → Fin m → ℤ) := fun z i j ↦
    if i = 0 then z (compLeftEmb Q' idQ (indexOf P j)) else z (compRightEmb Q' idQ (indexOf P j))
  let S₂ := (properSolFinset (compoundedSelf B Q') (Fin.append b b) n).image toTuple
  have hmem_pair : ∀ z ∈ properSolFinset (compoundedSelf B Q') (Fin.append b b) n,
      let y₀ := z ∘ compLeftEmb Q' idQ; let y₁ := z ∘ compRightEmb Q' idQ
      y₀ ∈ properSolSet B b ∧ y₁ ∈ properSolSet B b ∧ (∀ k, y₀ k ∈ intInterval n) ∧
      (∀ k, y₁ k ∈ intInterval n) ∧ (∀ i j, y₀ i = y₁ j ↔ ∃ _ : i ∈ Q', j = i) := fun z hz ↦ by
    rw [mem_properSolFinset] at hz
    have hm := (mem_properSolSet_compounded B B Q' idQ b b z).mp (by
      rw [← compoundedSelf_def]; exact ⟨hz.1, hz.2.1⟩)
    refine ⟨hm.1, hm.2.1, fun _ ↦ mem_intInterval.mpr (hz.2.2 _),
      fun _ ↦ mem_intInterval.mpr (hz.2.2 _), fun i j ↦ by simpa [idQ, eq_comm] using hm.2.2 i j⟩
  have htoTuple_inj : Set.InjOn toTuple
      (properSolFinset (compoundedSelf B Q') (Fin.append b b) n) := fun z₁ _ z₂ _ heq ↦ by
    ext k; rcases Nat.lt_or_ge k.1 #P.parts with hk | hk
    · obtain ⟨i, hi, -⟩ := exists_compLeftEmb_of_lt Q' idQ k hk; subst hi
      simpa [toTuple] using congrFun (congrFun heq 0) (partRepsEmb P i)
    · obtain ⟨j, hj, -⟩ := exists_compRightEmb_of_le Q' idQ k (le_trans (Nat.sub_le _ _) hk)
      subst hj; simpa [toTuple] using congrFun (congrFun heq 1) (partRepsEmb P j)
  have hS₂_sub : S₂ ⊆ goodTupleFinset A Pset b n 2 := fun χ hχ ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hχ
    obtain ⟨hy₀, hy₁, hy₀I, hy₁I, hmatch⟩ := hmem_pair z hz
    let x₀ := eP.symm ⟨z ∘ compLeftEmb Q' idQ, hy₀, fun k ↦ hy₀I k⟩
    let x₁ := eP.symm ⟨z ∘ compRightEmb Q' idQ, hy₁, fun k ↦ hy₁I k⟩
    have hnd : ¬ Disjoint (solImg (toTuple z 0)) (solImg (toTuple z 1)) := by
      obtain ⟨q₀, hq₀⟩ := hQ'ne
      exact Finset.not_disjoint_iff.mpr ⟨toTuple z 0 (partRepsEmb P q₀),
        mem_solImg.mpr ⟨partRepsEmb P q₀, rfl⟩, mem_solImg.mpr ⟨partRepsEmb P q₀, by
          dsimp only [toTuple]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte,
            indexOf_partRepsEmb]; exact ((hmatch q₀ q₀).mpr ⟨hq₀, rfl⟩).symm⟩⟩
    refine mem_goodTupleFinset.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact (funext fun j ↦ by
          dsimp only [toTuple, x₀, eP]
          rw [ite_eq_left rfl, contractedSolEquiv_symm_apply]; rfl : toTuple z 0 = x₀.1) ▸
          mem_typeSolFinset.mpr ⟨x₀.2.1, x₀.2.2.1.symm ▸ hP_mem,
            fun j ↦ mem_intInterval.mp (x₀.2.2.2 j)⟩
      · exact (funext fun j ↦ by
          dsimp only [toTuple, x₁, eP]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
            contractedSolEquiv_symm_apply]; rfl : toTuple z 1 = x₁.1) ▸
          mem_typeSolFinset.mpr ⟨x₁.2.1, x₁.2.2.1.symm ▸ hP_mem,
            fun j ↦ mem_intInterval.mp (x₁.2.2.2 j)⟩
    · fin_cases i <;> [exact ⟨1, by decide, hnd⟩; exact ⟨0, by decide, fun h ↦ hnd h.symm⟩]
  have hcov_lb : ∀ χ ∈ S₂, (p : ℝ) ^ (2 * #P.parts - #Q) * (1 - (p : ℝ)) ≤
      pairCov p (solImg (χ 0)) (solImg (χ 1)) := fun χ hχ ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hχ; obtain ⟨hy₀, hy₁, _, _, hmatch⟩ := hmem_pair z hz
    have hsol0 : solImg (toTuple z 0) = solImg (z ∘ compLeftEmb Q' idQ) := by
      ext w; dsimp only [toTuple]; simp only [mem_solImg, ↓reduceIte, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨indexOf P j, hj⟩,
        fun ⟨k, hk⟩ ↦ ⟨partRepsEmb P k, by rw [indexOf_partRepsEmb]; exact hk⟩⟩
    have hsol1 : solImg (toTuple z 1) = solImg (z ∘ compRightEmb Q' idQ) := by
      ext w; dsimp only [toTuple]
      simp only [mem_solImg, Fin.isValue, one_ne_zero, ↓reduceIte, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨indexOf P j, hj⟩,
        fun ⟨k, hk⟩ ↦ ⟨partRepsEmb P k, by rw [indexOf_partRepsEmb]; exact hk⟩⟩
    rw [hsol0, hsol1, pairCov_eq_pow_mul_one_sub]
    let L := solImg (z ∘ compLeftEmb Q' idQ); let R := solImg (z ∘ compRightEmb Q' idQ)
    have hinter_card : #(L ∩ R) = #Q' := by
      rw [show L ∩ R = Q'.image (z ∘ compLeftEmb Q' idQ) by
        ext w; simp only [Finset.mem_inter, mem_solImg, Finset.mem_image, L, R]
        exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨i, ((hmatch i j).mp (hi.trans hj.symm)).1, hi⟩,
          fun ⟨i, hi, hw⟩ ↦ ⟨⟨i, hw⟩, ⟨i, ((hmatch i i).mpr ⟨hi, rfl⟩).symm.trans hw⟩⟩⟩,
        Finset.card_image_of_injOn fun _ _ _ _ h ↦ hy₀.2 h]
    have hcard0 : #L = #P.parts := by simpa [L] using card_solImg_eq_of_injective hy₀.2
    have hcard1 : #R = #P.parts := by simpa [R] using card_solImg_eq_of_injective hy₁.2
    have hcu := Finset.card_union_add_card_inter L R; have hQ'_ge := Finset.card_le_card hQsub
    have hQ'_le : #Q' ≤ #P.parts := (Finset.card_le_univ Q').trans_eq (Finset.card_fin #P.parts)
    have hpow1 := pow_le_pow_of_le_one p.2.1 p.2.2 (Finset.Nonempty.card_pos hQ'ne)
    have hcard_le_u : #(solImg (z ∘ compLeftEmb Q' idQ) ∪ solImg (z ∘ compRightEmb Q' idQ)) ≤
        2 * #P.parts - #Q := by dsimp only [L, R] at hcu hcard0 hcard1 hinter_card; omega
    exact mul_le_mul (pow_le_pow_of_le_one p.2.1 p.2.2 hcard_le_u)
      (by rw [hinter_card, pow_one] at *; exact sub_le_sub_left hpow1 1)
      (sub_nonneg.mpr p.2.2) (pow_nonneg p.2.1 _)
  have hexp_eq : 2 * #P.parts - intRank B - intRank (colSubmatrix B Qᶜ) - #Q =
      2 * #P.parts - 2 * intRank A - (#Q - colDropRank B Q) := by
    have hcd := colDropRank_def B Q; have hcd_le := colDropRank_le_card B Q
    have h1 : intRank B ≤ #P.parts := by simpa [Fintype.card_fin] using intRank_le_card_cols B
    have h2 : intRank (colSubmatrix B Qᶜ) + #Q ≤ #P.parts := by
      have hc : intRank (colSubmatrix B Qᶜ) ≤ #P.parts - #Q := by
        simpa [Finset.card_compl] using intRank_le_card_cols (colSubmatrix B Qᶜ)
      have hQ_le : #Q ≤ #P.parts :=
        (Finset.card_le_univ Q).trans_eq (Finset.card_fin #P.parts); omega
    have h3 := intRank_colSubmatrix_le B Qᶜ; rw [hB_rk] at hcd h1 h3 ⊢; omega
  refine (mul_le_mul_of_nonneg_right (hexp_eq ▸ hN₀ n hn)
    (mul_nonneg (pow_nonneg p.2.1 _) (sub_nonneg.mpr p.2.2))).trans' (by rw [mul_assoc]) |>.trans ?_
  calc (#(properSolFinset (compoundedSelf B Q') (Fin.append b b) n) : ℝ) *
        ((p : ℝ) ^ (2 * #P.parts - #Q) * (1 - (p : ℝ)))
      = ∑ _χ ∈ S₂, ((p : ℝ) ^ (2 * #P.parts - #Q) * (1 - (p : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injOn htoTuple_inj]
    _ ≤ ∑ χ ∈ S₂, pairCov p (solImg (χ 0)) (solImg (χ 1)) := Finset.sum_le_sum hcov_lb
    _ ≤ Var[typeSolCount A Pset b n; randIntSet n p] := sum_le_variance_typeSolCount p hS₂_sub
private lemma tendsto_variance_typeSolCount_atTop_of_tendsto_zero {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {p : ℕ → unitInterval}
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0)) (hrk_pos : 0 < intRank A) (hbot : ⊥ ∈ Pset)
    (hbot_pos : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ posPartSet A)
    (hbot_ne : (properSolSet (contractedMatrix A ⊥) b).Nonempty)
    (hbot_dens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A ⊥))
      atTop atTop) :
    Tendsto (fun k ↦ Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) atTop atTop := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin m)) := ⊥; let B := contractedMatrix A P₀
  have hB_pos : IsPositive B := (mem_posPartSet.mp hbot_pos).2
  have hB_rk : intRank B = intRank A := mem_validPartSet.mp (mem_posPartSet.mp hbot_pos).1
  have hQne : (Finset.univ : Finset (Fin #P₀.parts)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, cols_pos_of_intRank_pos (hB_rk.symm ▸ hrk_pos)⟩⟩
  obtain ⟨c, hc0, N₀, hN₀⟩ := variance_typeSolCount_ge_compound_lb hbot hbot_pos hbot_ne hQne
  have htend_comp : Tendsto (fun k ↦ (ψ k : ℝ) ^ (#P₀.parts - colDropRank B Finset.univ) *
      (p (ψ k) : ℝ) ^ #(Finset.univ : Finset (Fin #P₀.parts))) atTop atTop := by
    have hfull := hB_pos.tendsto_pow_colDropRank_of_tendsto_systemDensity
      (p := fun n ↦ (p n : ℝ)) (Eventually.of_forall fun n ↦ (p n).2) hbot_dens hQne
    simpa [Function.comp_def, Finset.card_univ, Fintype.card_fin] using hfull.comp hψ.tendsto_atTop
  have hexp1 : 2 * #P₀.parts - 2 * intRank A - (#(Finset.univ : Finset (Fin #P₀.parts)) -
      colDropRank B Finset.univ) = #P₀.parts - colDropRank B Finset.univ := by
    simp only [Finset.card_univ, Fintype.card_fin, colDropRank_univ, hB_rk]; omega
  have hexp2 : 2 * #P₀.parts - #(Finset.univ : Finset (Fin #P₀.parts)) =
      #(Finset.univ : Finset (Fin #P₀.parts)) := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (half_pos hc0) htend_comp)
  filter_upwards [hp0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hψ.tendsto_atTop.eventually_ge_atTop N₀] with k hpk hNk
  have hlb := hN₀ (ψ k) hNk (p (ψ k)); rw [hexp1, hexp2] at hlb
  have hnn := mul_nonneg (mul_nonneg hc0.le (pow_nonneg (Nat.cast_nonneg (ψ k))
    (#P₀.parts - colDropRank B Finset.univ)))
    (pow_nonneg (p (ψ k)).2.1 #(Finset.univ : Finset (Fin #P₀.parts)))
  linarith [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (p (ψ k) : ℝ) by linarith) hnn]
private noncomputable def tupleUnion {m k : ℕ} (χ : Fin k → Fin m → ℤ) : Finset ℤ :=
  Finset.univ.biUnion fun i ↦ solImg (χ i)
private lemma tupleUnion_insertNth {m t : ℕ} (i : Fin (t + 1)) (x : Fin m → ℤ)
    (υ : Fin t → Fin m → ℤ) : tupleUnion (i.insertNth x υ) = tupleUnion υ ∪ solImg x := by
  ext z; simp only [tupleUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ (Fin.eq_self_or_eq_succAbove i a).elim
    (fun h ↦ Or.inr (by simpa [h] using ha)) fun ⟨b, hb⟩ ↦ Or.inl ⟨b, by simpa [hb] using ha⟩,
    fun h ↦ h.elim (fun ⟨b, hb⟩ ↦ ⟨i.succAbove b, by simpa using hb⟩)
      fun hx ↦ ⟨i, by simpa using hx⟩⟩
private lemma card_tupleUnion_le {m t : ℕ} (υ : Fin t → Fin m → ℤ) : #(tupleUnion υ) ≤ t * m :=
  Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun a _ ↦ by
    simpa [Fintype.card_fin] using card_solImg_le (υ a)).trans_eq (by simp)
private noncomputable def case3ErrFactor {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m))))
    (p : unitInterval) (n t : ℕ) : ℝ :=
  (t + 1 : ℝ) * ((t * m : ℕ) : ℝ) ^ m *
    ∑ P ∈ Pset, ∑ Q ∈ (Finset.univ : Finset (Finset (Fin #P.parts))).filter Finset.Nonempty,
      (n : ℝ) ^ (#P.parts - intRank A - (#Q - colDropRank (contractedMatrix A P) Q)) *
        (p : ℝ) ^ (#P.parts - #Q)
private lemma case3ErrFactor_nonneg {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m))))
    (p : unitInterval) (n t : ℕ) : 0 ≤ case3ErrFactor A Pset p n t :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg p.2.1 _))
private lemma solImg_partRepsEmb_eq {m : ℕ} {P : Finpartition (Finset.univ : Finset (Fin m))}
    {x : Fin m → ℤ} (hx : solFinpartition x = P) :
    solImg (fun k ↦ x (partRepsEmb P k)) = solImg x := by
  ext z; simp only [mem_solImg]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨partRepsEmb P k, hk⟩, fun ⟨j, hj⟩ ↦
    ⟨indexOf P j, ((mem_part_iff_of_solFinpartition_eq hx).mp
      (partByIndex_def P (indexOf P j) ▸ mem_partByIndex_indexOf P j)).trans hj⟩⟩
private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_rfl]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ ↦ hf a]
private lemma sum_le_sum_of_maps_inj {α β : Type*} (s : Finset α) (t : Finset β)
    (fn : α → β) (f : α → ℝ) (g : β → ℝ) (hmaps : Set.MapsTo fn s t) (hinj : Set.InjOn fn s)
    (hle : ∀ a ∈ s, f a ≤ g (fn a)) (hg : ∀ b ∈ t, 0 ≤ g b) : ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  exact (Finset.sum_le_sum hle).trans_eq (Finset.sum_image hinj).symm |>.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun a ha ↦ hmaps ha)
      fun b hb _ ↦ hg b hb)
private lemma tendsto_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) : Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private lemma sum_sdiff_pairedTupleFinset_pow_le {r m t : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hPval : Pset ⊆ validPartSet A) (b : Fin r → ℤ) (p : unitInterval) (n : ℕ)
    (hm : 0 < m) (ht : 2 ≤ t) :
    (∑ χ ∈ goodTupleFinset A Pset b n (t + 1) \ pairedTupleFinset A Pset b n (t + 1),
        (p : ℝ) ^ #(tupleUnion χ)) ≤
      (∑ υ ∈ goodTupleFinset A Pset b n t, (p : ℝ) ^ #(tupleUnion υ)) *
        case3ErrFactor A Pset p n t := by
  classical
  let sdiff := goodTupleFinset A Pset b n (t + 1) \ pairedTupleFinset A Pset b n (t + 1)
  let drop (i : Fin (t + 1)) (χ : Fin (t + 1) → Fin m → ℤ) (a : Fin t) := χ (i.succAbove a)
  have hsdiff_sub : sdiff ⊆ Finset.univ.biUnion fun i : Fin (t + 1) ↦
      sdiff.filter fun χ ↦ drop i χ ∈ goodTupleFinset A Pset b n t := fun χ hχ ↦ by
    obtain ⟨i, hi⟩ := goodTupleFinset_removeNth_mem_of_not_mem_pairedTupleFinset
      (Finset.mem_sdiff.mp hχ).1 (Finset.mem_sdiff.mp hχ).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hχ, hi⟩⟩
  let errP (P : Finpartition (Finset.univ : Finset (Fin m))) :=
    ∑ Q ∈ (Finset.univ : Finset (Finset (Fin #P.parts))).filter Finset.Nonempty,
      (n : ℝ) ^ (#P.parts - intRank A - (#Q - colDropRank (contractedMatrix A P) Q)) *
        (p : ℝ) ^ (#P.parts - #Q)
  have hfiber_i (i : Fin (t + 1)) :
      (∑ χ ∈ sdiff.filter (fun χ ↦ drop i χ ∈ goodTupleFinset A Pset b n t),
        (p : ℝ) ^ #(tupleUnion χ)) ≤
      (∑ υ ∈ goodTupleFinset A Pset b n t, (p : ℝ) ^ #(tupleUnion υ)) *
        (((t * m : ℕ) : ℝ) ^ m * ∑ P ∈ Pset, errP P) := by
    let Fi := sdiff.filter fun χ ↦ drop i χ ∈ goodTupleFinset A Pset b n t
    rw [(Finset.sum_fiberwise_of_maps_to (fun χ hχ ↦ (Finset.mem_filter.mp hχ).2) _).symm,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun υ _ ↦ ?_; let U := tupleUnion υ
    let candX := (typeSolFinset A Pset b n).filter fun x ↦ ¬ Disjoint (solImg x) U
    have hrec_eq (χ : Fin (t + 1) → Fin m → ℤ) (h : drop i χ = υ) : χ = i.insertNth (χ i) υ :=
      Fin.eq_insertNth_iff.mpr ⟨rfl, h⟩
    have hstep1 : (∑ χ ∈ Fi.filter (fun χ ↦ drop i χ = υ), (p : ℝ) ^ #(tupleUnion χ)) ≤
        ∑ x ∈ candX, (p : ℝ) ^ #(U ∪ solImg x) :=
      sum_le_sum_of_maps_inj _ candX (fun χ ↦ χ i) _ _
        (fun χ hχ ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hχ ⊢
          have hg := mem_goodTupleFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hχ.1).1).1
          refine ⟨hg.1 i, fun hdj ↦ ?_⟩; obtain ⟨j, hji, hnd⟩ := hg.2 i
          obtain ⟨b', rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left hji
          rw [show χ (i.succAbove b') = υ b' from congrFun hχ.2 b'] at hnd
          exact hnd (hdj.mono_right (Finset.subset_biUnion_of_mem (fun b' ↦ solImg (υ b'))
            (Finset.mem_univ b'))))
        (fun χ₁ h₁ χ₂ h₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          have heq' : χ₁ i = χ₂ i := heq; rw [hrec_eq χ₁ h₁.2, hrec_eq χ₂ h₂.2, heq'])
        (fun χ hχ ↦ by rw [hrec_eq χ (Finset.mem_filter.mp hχ).2, tupleUnion_insertNth,
          Fin.insertNth_apply_same]) fun _ _ ↦ pow_nonneg p.2.1 _
    have hcand_sub : candX ⊆ Pset.biUnion fun P ↦
        (typeSolFinset A {P} b n).filter fun x ↦ ¬ Disjoint (solImg x) U := fun x hx ↦ by
      rw [Finset.mem_filter, mem_typeSolFinset] at hx
      exact Finset.mem_biUnion.mpr ⟨solFinpartition x, hx.1.2.1, Finset.mem_filter.mpr
        ⟨mem_typeSolFinset.mpr ⟨hx.1.1, Finset.mem_singleton.mpr rfl, hx.1.2.2⟩, hx.2⟩⟩
    have hstep_P : ∀ P ∈ Pset, (∑ x ∈ (typeSolFinset A {P} b n).filter
        (fun x ↦ ¬ Disjoint (solImg x) U), (p : ℝ) ^ #(U ∪ solImg x)) ≤
        (p : ℝ) ^ #U * (((t * m : ℕ) : ℝ) ^ m * errP P) := fun P hPmem ↦ by
      let B := contractedMatrix A P
      have hB_rk : intRank B = intRank A := mem_validPartSet.mp (hPval hPmem)
      let eP := contractedSolEquiv A P b (intInterval n : Set ℤ)
      let propY := (properSolFinset B b n).filter fun y ↦ ¬ Disjoint (solImg y) U
      rw [show (∑ x ∈ (typeSolFinset A {P} b n).filter (fun x ↦ ¬ Disjoint (solImg x) U),
          (p : ℝ) ^ #(U ∪ solImg x)) = ∑ y ∈ propY, (p : ℝ) ^ #(U ∪ solImg y) from
        Finset.sum_bij (fun x _ k ↦ x (partRepsEmb P k))
          (fun x hx ↦ by
            rw [Finset.mem_filter, mem_typeSolFinset, Finset.mem_singleton] at hx
            have hy := (eP ⟨x, hx.1.1, hx.1.2.1, fun j ↦ mem_intInterval.mpr (hx.1.2.2 j)⟩).2
            exact Finset.mem_filter.mpr ⟨mem_properSolFinset.mpr ⟨hy.1.1, hy.1.2,
              fun k ↦ mem_intInterval.mp (hy.2 k)⟩,
              by rw [solImg_partRepsEmb_eq hx.1.2.1]; exact hx.2⟩)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            rw [Finset.mem_filter, mem_typeSolFinset, Finset.mem_singleton] at hx₁ hx₂
            exact congrArg Subtype.val (eP.injective (Subtype.ext heq :
              eP ⟨x₁, hx₁.1.1, hx₁.1.2.1, fun j ↦ mem_intInterval.mpr (hx₁.1.2.2 j)⟩ =
                eP ⟨x₂, hx₂.1.1, hx₂.1.2.1, fun j ↦ mem_intInterval.mpr (hx₂.1.2.2 j)⟩)))
          (fun y hy ↦ by
            rw [Finset.mem_filter, mem_properSolFinset] at hy
            let x := eP.symm ⟨y, ⟨hy.1.1, hy.1.2.1⟩, fun k ↦ mem_intInterval.mpr (hy.1.2.2 k)⟩
            have hxk : ∀ k, x.1 (partRepsEmb P k) = y k := fun k ↦ by
              dsimp only [x, eP]; rw [contractedSolEquiv_symm_apply]; simp [indexOf_partRepsEmb]
            have himg : solImg x.1 = solImg y := by
              rw [← solImg_partRepsEmb_eq x.2.2.1]; congr 1; exact funext hxk
            exact ⟨x.1, Finset.mem_filter.mpr ⟨mem_typeSolFinset.mpr
              ⟨x.2.1, Finset.mem_singleton.mpr x.2.2.1, fun j ↦ mem_intInterval.mp (x.2.2.2 j)⟩,
              himg ▸ hy.2⟩, funext hxk⟩)
          fun x hx ↦ by
            rw [Finset.mem_filter, mem_typeSolFinset, Finset.mem_singleton] at hx
            rw [solImg_partRepsEmb_eq hx.1.2.1]]
      let qOf (y : Fin #P.parts → ℤ) : Finset (Fin #P.parts) := Finset.univ.filter fun l ↦ y l ∈ U
      have hqOf_maps : Set.MapsTo qOf propY
          ((Finset.univ : Finset (Finset (Fin #P.parts))).filter Finset.Nonempty) := fun y hy ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
        obtain ⟨z, hzy, hzU⟩ := Finset.not_disjoint_iff.mp hy.2
        obtain ⟨l, rfl⟩ := mem_solImg.mp hzy
        exact ⟨Finset.mem_univ _, l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩
      rw [← Finset.sum_fiberwise_of_maps_to hqOf_maps (fun y ↦ (p : ℝ) ^ #(U ∪ solImg y)),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun Q _ ↦ ?_; let propYQ := propY.filter fun y ↦ qOf y = Q
      rw [Finset.sum_congr rfl (fun y hy ↦ by
        have hy' := Finset.mem_filter.mp hy
        have hy_inj := (mem_properSolFinset.mp (Finset.mem_filter.mp hy'.1).1).2.1
        have hsdiff : solImg y \ U = Qᶜ.image y := by
          ext z; simp only [Finset.mem_sdiff, mem_solImg, Finset.mem_image, Finset.mem_compl]
          exact ⟨fun ⟨⟨l, hl⟩, hnz⟩ ↦ ⟨l, by rw [← hy'.2]; simp [qOf, hl ▸ hnz], hl⟩,
            fun ⟨l, hl, hz⟩ ↦ ⟨⟨l, hz⟩, by rw [← hy'.2] at hl; simpa [qOf, hz] using hl⟩⟩
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
          disjoint_sdiff_self_right, hsdiff, Finset.card_image_of_injOn fun _ _ _ _ h ↦ hy_inj h,
          Finset.card_compl, Fintype.card_fin, pow_add] :
          ∀ y ∈ propYQ, (p : ℝ) ^ #(U ∪ solImg y) = (p : ℝ) ^ #U * (p : ℝ) ^ (#P.parts - #Q)),
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((#propYQ : ℝ)),
        mul_comm ((#propYQ : ℝ)) ((p : ℝ) ^ #U), mul_assoc, ← mul_assoc (((t * m : ℕ) : ℝ) ^ m)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 _))
        (pow_nonneg p.2.1 _)
      exact_mod_cast (by
        let zFin := Fintype.piFinset fun _ : Q ↦ U
        have h1 := (Finset.card_le_card (fun y hy ↦ by
          have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_biUnion.mpr ⟨fun q ↦ y q.1, Fintype.mem_piFinset.mpr fun q ↦
            (Finset.mem_filter.mp (hy'.2.symm ▸ q.2 : q.1 ∈ qOf y)).2, Finset.mem_filter.mpr
            ⟨properSolFinset_subset_solFinset B b n (Finset.mem_filter.mp hy'.1).1, fun _ ↦ rfl⟩⟩ :
            propYQ ⊆ zFin.biUnion fun z ↦
              (solFinset B b n).filter fun y ↦ ∀ q : Q, y q.1 = z q)).trans Finset.card_biUnion_le
        have h2 := Finset.sum_le_sum (s := zFin) fun z _ ↦ by
          have hle := card_filter_typeSolFinset_compl_le B b n Q z
          have hcd := colDropRank_def B Q; have hcd_le := colDropRank_le_card B Q
          have h3 := intRank_colSubmatrix_le B Qᶜ
          have h4 : intRank (colSubmatrix B Qᶜ) ≤ #P.parts - #Q := by
            simpa [Finset.card_compl] using intRank_le_card_cols (colSubmatrix B Qᶜ)
          rw [hB_rk] at hcd h3; rwa [show #P.parts - #Q - intRank (colSubmatrix B Qᶜ) =
              #P.parts - intRank A - (#Q - colDropRank B Q) by omega] at hle
        have hQm : #Q ≤ m := ((Finset.card_le_univ Q).trans_eq (Finset.card_fin _)).trans
          (card_partReps P ▸ (Finset.card_le_univ _).trans_eq (Finset.card_fin m))
        have hzcard : #zFin ≤ (t * m) ^ m := (by simp [zFin, Fintype.card_piFinset] :
            #zFin = (#U) ^ #Q).le.trans <| (Nat.pow_le_pow_left (card_tupleUnion_le υ) _).trans
            (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hm) hQm)
        have hsum_z := h1.trans h2; rw [Finset.sum_const, smul_eq_mul] at hsum_z
        exact hsum_z.trans (Nat.mul_le_mul_right _ hzcard) :
        #propYQ ≤ (t * m) ^ m * n ^ (#P.parts - intRank A - (#Q - colDropRank B Q)))
    calc (∑ χ ∈ Fi.filter (fun χ ↦ drop i χ = υ), (p : ℝ) ^ #(tupleUnion χ))
        ≤ ∑ x ∈ candX, (p : ℝ) ^ #(U ∪ solImg x) := hstep1
      _ ≤ ∑ P ∈ Pset, ∑ x ∈ (typeSolFinset A {P} b n).filter (fun x ↦ ¬ Disjoint (solImg x) U),
            (p : ℝ) ^ #(U ∪ solImg x) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcand_sub fun _ _ _ ↦ pow_nonneg p.2.1 _).trans
            (sum_biUnion_le_sum _ _ _ fun _ ↦ pow_nonneg p.2.1 _)
      _ ≤ ∑ P ∈ Pset, (p : ℝ) ^ #U * (((t * m : ℕ) : ℝ) ^ m * errP P) := Finset.sum_le_sum hstep_P
      _ = (p : ℝ) ^ #(tupleUnion υ) * (((t * m : ℕ) : ℝ) ^ m * ∑ P ∈ Pset, errP P) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc ∑ χ ∈ sdiff, (p : ℝ) ^ #(tupleUnion χ)
      ≤ ∑ i : Fin (t + 1), ∑ χ ∈ sdiff.filter (fun χ ↦ drop i χ ∈ goodTupleFinset A Pset b n t),
          (p : ℝ) ^ #(tupleUnion χ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ ↦ pow_nonneg p.2.1 _).trans
          (sum_biUnion_le_sum _ _ _ fun _ ↦ pow_nonneg p.2.1 _)
    _ ≤ ∑ _i : Fin (t + 1), _ := Finset.sum_le_sum fun i _ ↦ hfiber_i i
    _ = (∑ υ ∈ goodTupleFinset A Pset b n t, (p : ℝ) ^ #(tupleUnion υ)) *
          case3ErrFactor A Pset p n t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold case3ErrFactor; push_cast; ring
private lemma tendsto_term_div_sqrt_variance_zero {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {p : ℕ → unitInterval}
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0))
    {P : Finpartition (Finset.univ : Finset (Fin m))}
    (hP_mem : P ∈ Pset) (hP_pos : P ∈ posPartSet A)
    (hP_ne : (properSolSet (contractedMatrix A P) b).Nonempty)
    (hP_dens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P))
      atTop atTop) {Q : Finset (Fin #P.parts)} (hQ : Q.Nonempty) : Tendsto (fun k ↦
      ((ψ k : ℝ) ^ (#P.parts - intRank A - (#Q - colDropRank (contractedMatrix A P) Q)) *
        (p (ψ k) : ℝ) ^ (#P.parts - #Q)) /
        Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) atTop (𝓝 0) := by
  let B := contractedMatrix A P; have hB_pos : IsPositive B := (mem_posPartSet.mp hP_pos).2
  have hB_rk : intRank B = intRank A := mem_validPartSet.mp (mem_posPartSet.mp hP_pos).1
  let d : ℕ := #Q - colDropRank B Q
  have hd_pos : 0 < d := Nat.sub_pos_of_lt (hB_pos.colDropRank_lt_card hQ)
  have hQm : #Q ≤ #P.parts := (Finset.card_le_univ Q).trans_eq (Finset.card_fin #P.parts)
  have hd_le : d ≤ #P.parts - intRank A := by
    have hcd := colDropRank_def B Q; have h3 := intRank_colSubmatrix_le B Qᶜ
    have h4 : intRank (colSubmatrix B Qᶜ) ≤ #P.parts - #Q := by
      simpa [Finset.card_compl] using intRank_le_card_cols (colSubmatrix B Qᶜ)
    rw [hB_rk] at hcd h3; omega
  obtain ⟨c, hc0, N₀, hN₀⟩ := variance_typeSolCount_ge_compound_lb hP_mem hP_pos hP_ne hQ
  have hdens_Q : Tendsto (fun k ↦ (ψ k : ℝ) ^ d * (p (ψ k) : ℝ) ^ #Q) atTop atTop :=
    (hB_pos.tendsto_pow_colDropRank_of_tendsto_systemDensity (p := fun n ↦ (p n : ℝ))
      (Eventually.of_forall fun n ↦ (p n).2) hP_dens hQ).comp hψ.tendsto_atTop
  let num (k : ℕ) := (ψ k : ℝ) ^ (#P.parts - intRank A - d) * (p (ψ k) : ℝ) ^ (#P.parts - #Q)
  let sV (k : ℕ) := Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
  have hsq_tend : Tendsto (fun k ↦ (num k / sV k) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 / c : ℝ))).div_atTop hdens_Q)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hp0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hψ.tendsto_atTop.eventually_ge_atTop N₀, hdens_Q.eventually_gt_atTop 0] with k hpk hNk hdk
    have hprod_eq : (num k) ^ 2 * ((ψ k : ℝ) ^ d * (p (ψ k) : ℝ) ^ #Q) =
        (ψ k : ℝ) ^ (2 * #P.parts - 2 * intRank A - d) * (p (ψ k) : ℝ) ^ (2 * #P.parts - #Q) := by
      dsimp only [num]; rw [mul_pow, ← pow_mul', ← pow_mul', mul_mul_mul_comm, ← pow_add, ← pow_add,
        show 2 * (#P.parts - intRank A - d) + d = 2 * #P.parts - 2 * intRank A - d by omega,
        show 2 * (#P.parts - #Q) + #Q = 2 * #P.parts - #Q by omega]
    have hp_pos : 0 < (p (ψ k) : ℝ) := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) (p (ψ k)).2.1,
        zero_pow hQ.card_pos.ne', mul_zero] at hdk; exact lt_irrefl 0 hdk
    have hn_pos : 0 < (ψ k : ℝ) := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _),
        zero_pow hd_pos.ne', zero_mul] at hdk; exact lt_irrefl 0 hdk
    have hvar_pos : 0 < Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] :=
      lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hc0 (pow_pos hn_pos _)) (pow_pos hp_pos _))
        (by linarith)) (hN₀ (ψ k) hNk (p (ψ k)))
    rw [div_pow, Real.sq_sqrt hvar_pos.le, div_le_div_iff₀ hvar_pos hdk, hprod_eq]
    have hhalf_le : (c / 2) * ((ψ k : ℝ) ^ (2 * #P.parts - 2 * intRank A - d) *
          (p (ψ k) : ℝ) ^ (2 * #P.parts - #Q)) ≤
        Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] := by
      have hnn := mul_nonneg (mul_nonneg hc0.le (pow_nonneg (Nat.cast_nonneg (ψ k))
        (2 * #P.parts - 2 * intRank A - d))) (pow_nonneg (p (ψ k)).2.1 (2 * #P.parts - #Q))
      linarith [hN₀ (ψ k) hNk (p (ψ k)),
        mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (p (ψ k) : ℝ) by linarith) hnn]
    rw [show (ψ k : ℝ) ^ (2 * #P.parts - 2 * intRank A - d) * (p (ψ k) : ℝ) ^ (2 * #P.parts - #Q) =
        (2 / c) * ((c / 2) * ((ψ k : ℝ) ^ (2 * #P.parts - 2 * intRank A - d) *
          (p (ψ k) : ℝ) ^ (2 * #P.parts - #Q))) by field_simp [hc0.ne']]
    exact mul_le_mul_of_nonneg_left hhalf_le (div_pos zero_lt_two hc0).le
  have hsqrt_eq : ∀ k, num k / sV k = Real.sqrt ((num k / sV k) ^ 2) := fun k ↦
    (Real.sqrt_sq (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (p (ψ k)).2.1 _)) (Real.sqrt_nonneg _))).symm
  have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend; rw [Real.sqrt_zero] at hlim
  exact hlim.congr fun k ↦ by dsimp only [num, sV]; exact (hsqrt_eq k).symm
private def mkFour {m : ℕ} (q : (Fin 2 → Fin m → ℤ) × (Fin 2 → Fin m → ℤ)) : Fin 4 → Fin m → ℤ :=
  ![q.1 0, q.1 1, q.2 0, q.2 1]
private lemma mkFour_mem_sdiff {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    {q : (Fin 2 → Fin m → ℤ) × (Fin 2 → Fin m → ℤ)}
    (hq1 : q.1 ∈ goodTupleFinset A Pset b n 2) (hq2 : q.2 ∈ goodTupleFinset A Pset b n 2)
    (hnd : ¬ Disjoint (solImg (q.1 0) ∪ solImg (q.1 1)) (solImg (q.2 0) ∪ solImg (q.2 1))) :
    mkFour q ∈ goodTupleFinset A Pset b n 4 \ pairedTupleFinset A Pset b n 4 := by
  have h1 := mem_goodTupleFinset.mp hq1; have h2 := mem_goodTupleFinset.mp hq2
  have h01 : ¬ Disjoint (solImg (q.1 0)) (solImg (q.1 1)) := by
    obtain ⟨j, hj, h⟩ := h1.2 0; fin_cases j <;> [exact absurd rfl hj; exact h]
  have h23 : ¬ Disjoint (solImg (q.2 0)) (solImg (q.2 1)) := by
    obtain ⟨j, hj, h⟩ := h2.2 0; fin_cases j <;> [exact absurd rfl hj; exact h]
  rw [Finset.mem_sdiff, mem_goodTupleFinset, mem_pairedTupleFinset]
  refine ⟨⟨fun i ↦ by fin_cases i <;> [exact h1.1 0; exact h1.1 1; exact h2.1 0; exact h2.1 1],
    fun i ↦ by fin_cases i <;> [exact ⟨1, by decide, h01⟩; exact ⟨0, by decide, fun h ↦ h01 h.symm⟩;
      exact ⟨3, by decide, h23⟩; exact ⟨2, by decide, fun h ↦ h23 h.symm⟩]⟩, ?_⟩
  rintro ⟨_, huniq⟩; apply hnd
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨by_contra fun h ↦ absurd ((huniq 0).unique ⟨(by decide : (2 : Fin 4) ≠ 0), h⟩
      ⟨(by decide : (1 : Fin 4) ≠ 0), h01⟩) (by decide),
    by_contra fun h ↦ absurd ((huniq 0).unique ⟨(by decide : (3 : Fin 4) ≠ 0), h⟩
      ⟨(by decide : (1 : Fin 4) ≠ 0), h01⟩) (by decide)⟩,
    ⟨by_contra fun h ↦ absurd ((huniq 1).unique ⟨(by decide : (2 : Fin 4) ≠ 1), h⟩
      ⟨(by decide : (0 : Fin 4) ≠ 1), fun h' ↦ h01 h'.symm⟩) (by decide),
    by_contra fun h ↦ absurd ((huniq 1).unique ⟨(by decide : (3 : Fin 4) ≠ 1), h⟩
      ⟨(by decide : (0 : Fin 4) ≠ 1), fun h' ↦ h01 h'.symm⟩) (by decide)⟩⟩
private lemma tupleUnion_mkFour {m : ℕ} (q : (Fin 2 → Fin m → ℤ) × (Fin 2 → Fin m → ℤ)) :
    tupleUnion (mkFour q) =
      (solImg (q.1 0) ∪ solImg (q.1 1)) ∪ (solImg (q.2 0) ∪ solImg (q.2 1)) := by
  ext z; simp only [tupleUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [mkFour], fun h ↦ by
    rcases h with (h | h) | (h | h) <;>
      [exact ⟨0, by simpa [mkFour] using h⟩; exact ⟨1, by simpa [mkFour] using h⟩;
       exact ⟨2, by simpa [mkFour] using h⟩; exact ⟨3, by simpa [mkFour] using h⟩]⟩
private lemma overlap_four_tuple_bound {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n : ℕ) (p : unitInterval) :
    (∑ y₁ ∈ goodTupleFinset A Pset b n 2, ∑ y₂ ∈ goodTupleFinset A Pset b n 2,
      if Disjoint (solImg (y₁ 0) ∪ solImg (y₁ 1)) (solImg (y₂ 0) ∪ solImg (y₂ 1)) then (0 : ℝ)
      else pairCov p (solImg (y₁ 0)) (solImg (y₁ 1)) * pairCov p (solImg (y₂ 0)) (solImg (y₂ 1))) ≤
      ∑ χ ∈ goodTupleFinset A Pset b n 4 \ pairedTupleFinset A Pset b n 4,
        (p : ℝ) ^ #(tupleUnion χ) := by
  classical
  let s := goodTupleFinset A Pset b n 2
  let V : (Fin 2 → Fin m → ℤ) → Finset ℤ := fun y ↦ solImg (y 0) ∪ solImg (y 1)
  let ovlPairs := (s ×ˢ s).filter fun q ↦ ¬ Disjoint (V q.1) (V q.2)
  rw [show (∑ y₁ ∈ s, ∑ y₂ ∈ s, if Disjoint (V y₁) (V y₂) then (0 : ℝ)
        else pairCov p (solImg (y₁ 0)) (solImg (y₁ 1)) *
          pairCov p (solImg (y₂ 0)) (solImg (y₂ 1))) =
      ∑ q ∈ ovlPairs, pairCov p (solImg (q.1 0)) (solImg (q.1 1)) *
        pairCov p (solImg (q.2 0)) (solImg (q.2 1)) by
    rw [← Finset.sum_product', Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl]
  refine sum_le_sum_of_maps_inj ovlPairs _ (mkFour (m := m)) _ _
    (fun q hq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      exact Finset.mem_coe.mpr (mkFour_mem_sdiff A Pset b n hq.1.1 hq.1.2 hq.2))
    (fun q₁ _ q₂ _ heq ↦ by
      ext i j <;> fin_cases i <;>
        [exact congrFun (congrFun heq 0) j; exact congrFun (congrFun heq 1) j;
         exact congrFun (congrFun heq 2) j; exact congrFun (congrFun heq 3) j])
    (fun q _ ↦ by
      rw [tupleUnion_mkFour]; exact (pow_add (p : ℝ) #(V q.1) #(V q.2) ▸ mul_le_mul
        (pairCov_le_pow_union p _ _) (pairCov_le_pow_union p _ _) (pairCov_nonneg p _ _)
        (pow_nonneg p.2.1 _)).trans
          (pow_le_pow_of_le_one p.2.1 p.2.2 (Finset.card_union_le (V q.1) (V q.2))))
    fun _ _ ↦ pow_nonneg p.2.1 _
private lemma tendsto_Bsum_div_pow_sqrt_zero {r m u : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP_val : Pset ⊆ validPartSet A) (hm : 0 < m) (hu : 2 ≤ u)
    {ψ : ℕ → ℕ} {p : ℕ → unitInterval} {Cu : ℝ}
    (hv_pos : ∀ᶠ k in atTop, 0 < Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))])
    (herr : Tendsto (fun k ↦ case3ErrFactor A Pset (p (ψ k)) (ψ k) u /
      Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) atTop (𝓝 0))
    (hS : ∀ᶠ k in atTop,
      (∑ υ ∈ goodTupleFinset A Pset b (ψ k) u, (p (ψ k) : ℝ) ^ #(tupleUnion υ)) ≤
        Cu * (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ u) :
    Tendsto (fun k ↦
      (∑ χ ∈ goodTupleFinset A Pset b (ψ k) (u + 1) \ pairedTupleFinset A Pset b (ψ k) (u + 1),
        (p (ψ k) : ℝ) ^ #(tupleUnion χ)) /
        (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ (u + 1))
      atTop (𝓝 0) := by
  let sV (k : ℕ) := Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul herr : Tendsto (fun k ↦ Cu * _) atTop (𝓝 0))
    (Eventually.of_forall fun k ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (p (ψ k)).2.1 _) (pow_nonneg (Real.sqrt_nonneg _) _))
    ?_
  filter_upwards [hS, hv_pos] with k hk_S hvk; have hsqrt_pos : 0 < sV k := Real.sqrt_pos.mpr hvk
  change _ / (sV k) ^ (u + 1) ≤ Cu * (_ / sV k); rw [pow_succ]
  refine (div_le_div_of_nonneg_right (sum_sdiff_pairedTupleFinset_pow_le hP_val b (p (ψ k))
    (ψ k) hm hu) (mul_pos (pow_pos hsqrt_pos _) hsqrt_pos).le).trans ?_
  rw [← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hsqrt_pos _)).mpr hk_S)
    (div_nonneg (case3ErrFactor_nonneg _ _ _ _ _) hsqrt_pos.le)
private lemma case3_moment_induction {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP_val : Pset ⊆ validPartSet A) (hP_pos : Pset ⊆ posPartSet A)
    (hP_ne : ∀ P ∈ Pset, (properSolSet (contractedMatrix A P) b).Nonempty)
    (hbot : ⊥ ∈ Pset) (hm : 0 < m) (hrk_pos : 0 < intRank A)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {p : ℕ → unitInterval}
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0)) (hdens : ∀ P ∈ Pset, Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P)) atTop atTop) :
    ∀ ℓ : ℕ, (Even ℓ → Tendsto (fun k ↦
        centralMoment (typeSolCount A Pset b (ψ k)) ℓ (randIntSet (ψ k) (p (ψ k))) /
          Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ (ℓ / 2))
        atTop (𝓝 ((ℓ ! : ℝ) / ((2 : ℝ) ^ (ℓ / 2) * ((ℓ / 2)! : ℝ))))) ∧ (Odd ℓ → Tendsto (fun k ↦
        centralMoment (typeSolCount A Pset b (ψ k)) ℓ (randIntSet (ψ k) (p (ψ k))) /
          (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ ℓ)
        atTop (𝓝 0)) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
        (∑ χ ∈ goodTupleFinset A Pset b (ψ k) ℓ, (p (ψ k) : ℝ) ^ #(tupleUnion χ)) ≤
          C * (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ ℓ) := by
  let μ (ℓ k : ℕ) := centralMoment (typeSolCount A Pset b (ψ k)) ℓ (randIntSet (ψ k) (p (ψ k)))
  let v (k : ℕ) := Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]
  let Ssum (ℓ k : ℕ) := ∑ χ ∈ goodTupleFinset A Pset b (ψ k) ℓ, (p (ψ k) : ℝ) ^ #(tupleUnion χ)
  let Bsum (ℓ k : ℕ) :=
    ∑ χ ∈ goodTupleFinset A Pset b (ψ k) ℓ \ pairedTupleFinset A Pset b (ψ k) ℓ,
      (p (ψ k) : ℝ) ^ #(tupleUnion χ)
  have hv_top := tendsto_variance_typeSolCount_atTop_of_tendsto_zero hψ hp0 hrk_pos hbot
    (hP_pos hbot) (hP_ne ⊥ hbot) (hdens ⊥ hbot)
  have hv_pos : ∀ᶠ k in atTop, 0 < v k := hv_top.eventually_gt_atTop 0
  have hbounds (ℓ : ℕ) : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * Ssum ℓ k ≤ μ ℓ k ∧ |μ ℓ k| ≤ (3 / 2 : ℝ) * Ssum ℓ k := by
    filter_upwards [(show Tendsto (fun k ↦ (2 : ℝ) ^ ℓ * (p (ψ k) : ℝ)) atTop (𝓝 0) from by
      simpa using tendsto_const_nhds.mul hp0).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hpk
    rw [show μ ℓ k = ∑ χ ∈ goodTupleFinset A Pset b (ψ k) ℓ,
        ∫ S, (∏ i : Fin ℓ, solSetCentered (p (ψ k)) (χ i) S) ∂randIntSet (ψ k) (p (ψ k)) from
      centralMoment_typeSolCount_eq_sum_goodTupleFinset A Pset b (ψ k) ℓ (p (ψ k))]
    have hpt (χ : Fin ℓ → Fin m → ℤ) (hχ : χ ∈ goodTupleFinset A Pset b (ψ k) ℓ) :=
      integral_prod_solSetCentered_bounds_of_le hpk hχ
    refine ⟨(by simp only [Ssum, tupleUnion, Finset.mul_sum]; exact Finset.sum_le_sum fun χ hχ ↦
        (hpt χ hχ).1 : (1 / 2 : ℝ) * Ssum ℓ k ≤ _),
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun χ hχ ↦
        (hpt χ hχ).2).trans_eq (by simp only [Ssum, tupleUnion, Finset.mul_sum])⟩
  have herr_tend (u : ℕ) :
      Tendsto (fun k ↦ case3ErrFactor A Pset (p (ψ k)) (ψ k) u / Real.sqrt (v k)) atTop (𝓝 0) := by
    rw [show (fun k ↦ case3ErrFactor A Pset (p (ψ k)) (ψ k) u / Real.sqrt (v k)) =
        fun k ↦ ((u + 1 : ℝ) * ((u * m : ℕ) : ℝ) ^ m) * ∑ P ∈ Pset,
          ∑ Q ∈ (Finset.univ : Finset (Finset (Fin #P.parts))).filter Finset.Nonempty,
            ((ψ k : ℝ) ^ (#P.parts - intRank A - (#Q - colDropRank (contractedMatrix A P) Q)) *
              (p (ψ k) : ℝ) ^ (#P.parts - #Q)) / Real.sqrt (v k) from funext fun k ↦ by
        simp only [case3ErrFactor, mul_div_assoc, Finset.sum_div]]
    simpa using tendsto_const_nhds.mul (tendsto_sum_zero Pset _ fun P hPmem ↦
      tendsto_sum_zero _ _ fun Q hQmem ↦ tendsto_term_div_sqrt_variance_zero hψ hp0 hPmem
        (hP_pos hPmem) (hP_ne P hPmem) (hdens P hPmem) (Finset.mem_filter.mp hQmem).2)
  intro ℓ; induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    rcases ℓ with _ | _ | _ | t
    · have hμ0 : ∀ k, μ 0 k = 1 := fun k ↦ by
        simp only [μ, centralMoment, pow_zero, Pi.one_apply, integral_const, smul_eq_mul, mul_one,
          Measure.real, measure_univ, ENNReal.toReal_one]
      have h0 : ∀ k, μ 0 k / (v k) ^ (0 / 2) = 1 := fun k ↦ by
        rw [hμ0 k, show (0 / 2 : ℕ) = 0 from rfl, pow_zero, div_one]
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide), ⟨2, by norm_num, ?_⟩⟩
      · change Tendsto (fun k ↦ μ 0 k / (v k) ^ (0 / 2)) atTop
          (𝓝 ((0 ! : ℝ) / ((2 : ℝ) ^ (0 / 2) * ((0 / 2)! : ℝ))))
        simp_rw [h0]; norm_num
      · filter_upwards [hbounds 0] with k hk; linarith [hk.1, hμ0 k]
    · have hμ1 : ∀ k, centralMoment (typeSolCount A Pset b (ψ k)) 1 (randIntSet (ψ k) (p (ψ k))) /
          (Real.sqrt Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))]) ^ 1 = 0 :=
        fun k ↦ by rw [centralMoment_typeSolCount_eq_sum_goodTupleFinset, goodTupleFinset_one,
          Finset.sum_empty, zero_div]
      refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ (by simp_rw [hμ1]; exact tendsto_const_nhds),
        ⟨0, le_rfl, ?_⟩⟩
      filter_upwards with k
      rw [show (0 + 1 : ℕ) = 1 from rfl, goodTupleFinset_one, Finset.sum_empty, zero_mul]
    · rw [show (0 + 1 + 1 : ℕ) = 2 from rfl]
      refine ⟨fun _ ↦ tendsto_const_nhds.congr' ?_, fun h ↦ absurd h (by decide),
        ⟨2, by norm_num, ?_⟩⟩
      · filter_upwards [hv_pos] with k hvk
        change ((2 ! : ℝ) / ((2 : ℝ) ^ (2 / 2) * ((2 / 2)! : ℝ))) = μ 2 k / (v k) ^ 1
        rw [show μ 2 k = v k from centralMoment_two_eq_variance
          (measurable_typeSolCount A Pset b (ψ k)).aemeasurable,
          show v k ^ 1 = v k from pow_one _, div_self hvk.ne']; norm_num
      · filter_upwards [hbounds 2, hv_pos] with k hk hvk
        have hμ2 : μ 2 k = v k := centralMoment_two_eq_variance
          (measurable_typeSolCount A Pset b (ψ k)).aemeasurable
        rw [Real.sq_sqrt hvk.le, ← hμ2]; linarith [hk.1]
    · obtain ⟨_, _, Cprev, _, hCprev⟩ := ih (t + 2) (by omega)
      have hB_zero := tendsto_Bsum_div_pow_sqrt_zero hP_val hm (by omega : 2 ≤ t + 2) hv_pos
        (herr_tend (t + 2)) hCprev
      rcases Nat.even_or_odd (t + 3) with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hs_ge : 2 ≤ s := by omega
        have hk_eq : t + 3 = 2 * s := by omega
        rw [show t + 1 + 1 + 1 = 2 * s from hk_eq]
        let Dsum (k : ℕ) := disjointPairProdSum (goodTupleFinset A Pset b (ψ k) 2)
          (fun y ↦ solImg (y 0) ∪ solImg (y 1))
          (fun y ↦ pairCov (p (ψ k)) (solImg (y 0)) (solImg (y 1))) s
        let Rsum (k : ℕ) := ∑ χ ∈ goodTupleFinset A Pset b (ψ k) (2 * s) \
            pairedTupleFinset A Pset b (ψ k) (2 * s),
          ∫ S, (∏ i : Fin (2 * s), solSetCentered (p (ψ k)) (χ i) S) ∂randIntSet (ψ k) (p (ψ k))
        have hmain_even : Tendsto (fun k ↦ μ (2 * s) k / (v k) ^ (2 * s / 2))
            atTop (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ (2 * s / 2) * ((2 * s / 2)! : ℝ)))) := by
          obtain ⟨_, _, C3, _, hC3⟩ := ih 3 (by omega)
          have hB4_zero : Tendsto (fun k ↦ Bsum 4 k / (v k) ^ 2) atTop (𝓝 0) := by
            refine (tendsto_Bsum_div_pow_sqrt_zero hP_val hm (by omega : 2 ≤ 3) hv_pos
              (herr_tend 3) hC3).congr' ?_
            filter_upwards [hv_pos] with k hvk
            rw [show (Real.sqrt (v k)) ^ 4 = (v k) ^ 2 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hvk.le]]
          have hdisj_one : Tendsto (fun k ↦ Dsum k / (v k) ^ s) atTop (𝓝 1) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
              simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hB4_zero) :
              Tendsto (fun k ↦ 1 - (s : ℝ) ^ 2 * (Bsum 4 k / (v k) ^ 2)) atTop (𝓝 1))
              tendsto_const_nhds ?_ ?_
            · filter_upwards [hv_pos] with k hvk
              have hdiff := pow_sub_disjointPairProdSum_le (goodTupleFinset A Pset b (ψ k) 2)
                (fun y ↦ solImg (y 0) ∪ solImg (y 1))
                (fun y _ ↦ pairCov_nonneg (p (ψ k)) (solImg (y 0)) (solImg (y 1))) s
              rw [(variance_typeSolCount_eq_sum_goodTupleFinset_two
                A Pset b (ψ k) (p (ψ k))).symm] at hdiff
              have hle1 := hdiff.trans (mul_le_mul_of_nonneg_left
                (overlap_four_tuple_bound A Pset b (ψ k) (p (ψ k)))
                (mul_nonneg (sq_nonneg _) (pow_nonneg hvk.le _)))
              have hdiv_le : ((v k) ^ s - Dsum k) / (v k) ^ s ≤
                  (s : ℝ) ^ 2 * (Bsum 4 k / (v k) ^ 2) := by
                refine (div_le_div_of_nonneg_right hle1 (pow_pos hvk _).le).trans_eq ?_
                dsimp only [v, Bsum]
                rw [show Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ s =
                    Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ (s - 2) *
                    Var[typeSolCount A Pset b (ψ k); randIntSet (ψ k) (p (ψ k))] ^ 2 by
                  rw [← pow_add, Nat.sub_add_cancel hs_ge], mul_assoc ((s : ℝ) ^ 2),
                  mul_div_assoc ((s : ℝ) ^ 2), mul_div_mul_left _ _ (pow_pos hvk (s - 2)).ne']
              rw [sub_div, div_self (pow_pos hvk s).ne'] at hdiv_le; linarith
            · filter_upwards [hv_pos] with k hvk
              have hle := disjointPairProdSum_le_pow (goodTupleFinset A Pset b (ψ k) 2)
                (fun y ↦ solImg (y 0) ∪ solImg (y 1))
                (fun y _ ↦ pairCov_nonneg (p (ψ k)) (solImg (y 0)) (solImg (y 1))) s
              rw [(variance_typeSolCount_eq_sum_goodTupleFinset_two
                A Pset b (ψ k) (p (ψ k))).symm] at hle
              exact (div_le_one (pow_pos hvk s)).mpr hle
          have hrem_zero : Tendsto (fun k ↦ Rsum k / (v k) ^ s) atTop (𝓝 0) := by
            have hdom : Tendsto (fun k ↦ (3 / 2 : ℝ) *
                (Bsum (2 * s) k / (Real.sqrt (v k)) ^ (2 * s))) atTop (𝓝 0) := by
              rw [← hk_eq]; simpa using tendsto_const_nhds.mul hB_zero
            have hp_le : ∀ᶠ k in atTop, (2 : ℝ) ^ (2 * s) * (p (ψ k) : ℝ) ≤ 1 / 2 :=
              (show Tendsto (fun k ↦ (2 : ℝ) ^ (2 * s) * (p (ψ k) : ℝ)) atTop (𝓝 0) from by
                simpa using tendsto_const_nhds.mul hp0).eventually
                (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
              (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            filter_upwards [hp_le, hv_pos] with k hpk hvk
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hvk s),
              show (v k) ^ s = (Real.sqrt (v k)) ^ (2 * s) by rw [pow_mul, Real.sq_sqrt hvk.le]]
            have hsum_abs : |Rsum k| ≤ (3 / 2 : ℝ) * Bsum (2 * s) k :=
              (Finset.abs_sum_le_sum_abs _ _).trans <|
                (Finset.sum_le_sum fun χ hχ ↦ (integral_prod_solSetCentered_bounds_of_le
                  hpk (Finset.sdiff_subset hχ)).2).trans_eq
                    (by simp only [Bsum, tupleUnion, Finset.mul_sum])
            exact (div_le_div_of_nonneg_right hsum_abs
              (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq (mul_div_assoc _ _ _)
          have hsplit_eq : ∀ k, μ (2 * s) k / (v k) ^ s =
              (#(fpfInvolutionFinset (2 * s)) : ℝ) * (Dsum k / (v k) ^ s) + Rsum k / (v k) ^ s :=
            fun k ↦ by
              dsimp [μ, Dsum, Rsum]; rw [centralMoment_typeSolCount_eq_sum_goodTupleFinset,
                ← Finset.sum_sdiff
                  (pairedTupleFinset_subset_goodTupleFinset A Pset b (ψ k) (2 * s)),
                sum_pairedTupleFinset_integral_eq, add_div, mul_div_assoc, add_comm]
          rw [Nat.mul_div_cancel_left s zero_lt_two]
          change Tendsto (fun k ↦ μ (2 * s) k / (v k) ^ s) atTop
            (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ))))
          simp_rw [hsplit_eq]
          exact (by simpa [card_fpfInvolutionFinset_two_mul_real s] using
            (tendsto_const_nhds.mul hdisj_one).add hrem_zero : Tendsto (fun k ↦
              (#(fpfInvolutionFinset (2 * s)) : ℝ) * (Dsum k / (v k) ^ s) + Rsum k / (v k) ^ s)
              atTop (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)))))
        refine ⟨fun _ ↦ hmain_even, fun hodd ↦ absurd hodd (by simp),
          ⟨2 * (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)) + 1), by positivity, ?_⟩⟩
        have hmain' : Tendsto (fun k ↦ μ (2 * s) k / (v k) ^ s) atTop
            (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)))) := by
          simpa [Nat.mul_div_cancel_left s zero_lt_two] using hmain_even
        filter_upwards [hbounds (2 * s), hv_pos,
          hmain'.eventually (eventually_le_nhds (lt_add_one _))] with k hk hvk hle
        change Ssum (2 * s) k ≤ _ * (Real.sqrt (v k)) ^ (2 * s)
        rw [pow_mul, Real.sq_sqrt hvk.le]; linarith [hk.1, (div_le_iff₀ (pow_pos hvk s)).mp hle]
      · have hk_eq : t + 3 = 2 * s + 1 := by omega
        have hpaired_empty : ∀ k, pairedTupleFinset A Pset b (ψ k) (t + 3) = ∅ := fun k ↦ by
          rw [Finset.eq_empty_iff_forall_notMem]; intro χ hχ
          obtain ⟨σ, ⟨hσ, _⟩, _⟩ := existsUnique_fpfInvolution_of_mem_pairedTupleFinset hχ
          have hemp : fpfInvolutionFinset (2 * s + 1) = ∅ := fpfInvolutionFinset_odd s
          rw [← hk_eq] at hemp; rw [hemp] at hσ; exact Finset.notMem_empty σ hσ
        have hS_zero : Tendsto (fun k ↦ Ssum (t + 3) k / (Real.sqrt (v k)) ^ (t + 3))
            atTop (𝓝 0) := by
          simpa [show ∀ k, Ssum (t + 3) k = Bsum (t + 3) k from fun k ↦ by
            simp [Ssum, Bsum, hpaired_empty k]] using hB_zero
        refine ⟨fun hev ↦ absurd hev (by rw [hk_eq]; exact Nat.not_even_bit1 s), fun _ ↦ ?_,
          ⟨1, zero_le_one, ?_⟩⟩
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
            simpa using tendsto_const_nhds.mul hS_zero :
            Tendsto (fun k ↦ (3 / 2 : ℝ) * _) atTop (𝓝 0))
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          filter_upwards [hbounds (t + 3), hv_pos] with k hk hvk
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Real.sqrt_pos.mpr hvk) _)]
          exact (div_le_div_of_nonneg_right hk.2
            (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq (by ring)
        · filter_upwards [hS_zero.eventually (eventually_le_nhds zero_lt_one), hv_pos]
            with k hk hvk
          simpa [one_mul] using (div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hvk) (t + 3))).mp hk
end CaseSparsePHelpers

/-- **Main Case 3 Gaussian convergence theorem (`\label{proof: casea=0}`):**
along any strictly increasing subsequence `ψ` where `p (ψ k) → 0`, if `A` is positive and
abundant with `(solSet A b).Nonempty`, `⊥ ∈ Pset ⊆ validPartSet A`, every `P ∈ Pset` with
nonempty contracted proper solutions lies in `(posPartSet A)`, and
`(n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P) → ∞` whenever
`(typeSolSet A {P} b).Nonempty`, then
`stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k)))` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_typeSolCount_of_tendsto_zero {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {p : ℕ → unitInterval}
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0))
    (hA : IsPositive A) (hAb : IsAbundant A) (hne : (solSet A b).Nonempty)
    (hbot : ⊥ ∈ Pset) (hval : Pset ⊆ validPartSet A)
    (hpos : ∀ P ∈ Pset, (properSolSet (contractedMatrix A P) b).Nonempty → P ∈ posPartSet A)
    (hdens : ∀ P ∈ Pset, (typeSolSet A {P} b).Nonempty →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P))
        atTop atTop) : TendstoInDistribution
      (fun k ↦ stdRV (typeSolCount A Pset b (ψ k)) (randIntSet (ψ k) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (ψ k) (p (ψ k))) (gaussianReal 0 1) := by
  classical
  let Pset_ne := Pset.filter fun P ↦ (properSolSet (contractedMatrix A P) b).Nonempty
  have hP_pos : Pset_ne ⊆ posPartSet A := fun P hP ↦
    hpos P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2
  have hP_ne : ∀ P ∈ Pset_ne, (properSolSet (contractedMatrix A P) b).Nonempty := fun P hP ↦
    (Finset.mem_filter.mp hP).2
  have hbot_ne : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset_ne := by
    refine Finset.mem_filter.mpr ⟨hbot, ?_⟩
    rw [← nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix,
      typeSolSet_singleton_bot]
    obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset hA hne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
      exact_mod_cast lt_of_lt_of_le (mul_pos hc0 (pow_pos (by positivity) _))
        (hN₀ (max 1 N₀) (le_max_right 1 N₀)) : 0 < #(properSolFinset A b (max 1 N₀)))
    exact ⟨x, (mem_properSolFinset.mp hx).1, (mem_properSolFinset.mp hx).2.1⟩
  have hP_dens : ∀ P ∈ Pset_ne, Tendsto (fun n : ℕ ↦
      (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P)) atTop atTop := fun P hP ↦
    hdens P (Finset.mem_filter.mp hP).1
      ((nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix A P b).mpr
        (Finset.mem_filter.mp hP).2)
  have hcount_eq : ∀ n, typeSolCount A Pset b n = typeSolCount A Pset_ne b n := fun n ↦ by
    ext S; simp only [typeSolCount_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [mem_typeSolFinset, Finset.mem_filter, Pset_ne]
    exact ⟨fun ⟨hx0, hxP, hxI⟩ ↦ ⟨hx0, ⟨hxP,
      (nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix A _ b).mp
        ⟨x, mem_typeSolSet.mpr ⟨hx0, Finset.mem_singleton.mpr rfl⟩⟩⟩, hxI⟩,
      fun ⟨hx0, ⟨hxP, _⟩, hxI⟩ ↦ ⟨hx0, hxP, hxI⟩⟩
  have hmom := case3_moment_induction (fun P hP ↦ hval (Finset.mem_filter.mp hP).1)
    hP_pos hP_ne hbot_ne (lt_of_lt_of_le (by norm_num) hAb.three_le_cols)
    hAb.intRank_pos hψ hp0 hP_dens
  have hvar_top := tendsto_variance_typeSolCount_atTop_of_tendsto_zero hψ hp0 hAb.intRank_pos
    hbot_ne (hP_pos hbot_ne) (hP_ne ⊥ hbot_ne) (hP_dens ⊥ hbot_ne)
  exact tendstoInDistribution_stdRV_congr_ae
    (fun k ↦ EventuallyEq.of_eq (hcount_eq (ψ k)).symm)
    (tendstoInDistribution_gaussianReal_of_moment_goal
      (fun k ↦ (measurable_typeSolCount A Pset_ne b (ψ k)).aemeasurable)
      (fun m' ↦ Eventually.of_forall fun k ↦
        integrable_typeSolCount_sub_pow A Pset_ne b (ψ k) m' (p (ψ k)))
      (hvar_top.eventually_gt_atTop 0) (fun t ↦ by
        simpa [Nat.mul_div_cancel_left t zero_lt_two] using (hmom (2 * t)).1 ⟨t, two_mul t⟩)
      fun t ↦ (hmom (2 * t + 1)).2.1 ⟨t, rfl⟩)

/-- Joint non-vacuity witness on `threeAPMatrix = [[1, -2, 1]]`: all hypotheses of
`tendstoInDistribution_stdRV_typeSolCount_of_tendsto_zero` hold for `b = 0`, `Pset = {⊥}`,
`ψ = id`, and `p n = (n + 1) ^ (-1 / 2) → 0`. -/
theorem threeAPMatrix_tendstoInDistribution_stdRV_of_tendsto_zero :
    let p : ℕ → unitInterval := fun n ↦
      ⟨((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)), Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n) (by norm_num)⟩
    TendstoInDistribution (fun k ↦ stdRV (typeSolCount threeAPMatrix {⊥} 0 k) (randIntSet k (p k)))
      atTop id (fun k ↦ randIntSet k (p k)) (gaussianReal 0 1) := by
  intro p; let B := contractedMatrix threeAPMatrix (⊥ : Finpartition (Finset.univ : Finset (Fin 3)))
  have hBpos : IsPositive B := (mem_posPartSet.mp (bot_mem_posPartSet isPositive_threeAPMatrix)).2
  have hBrk : intRank B = 1 :=
    (intRank_contractedMatrix_bot threeAPMatrix).trans intRank_threeAPMatrix
  have hparts : #(⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts = 3 :=
    (Finpartition.card_bot _).trans (Finset.card_fin 3)
  have hdens_le : systemDensity B ≤ 3 / 2 := by
    rw [systemDensity_le_iff B (by omega)]; intro Q hQ; by_cases hQu : Q = Finset.univ
    · subst hQu; rw [colDropRank_univ, hBrk]
      simp only [Finset.card_univ, Fintype.card_fin, hparts]; norm_num
    · have hcne : Qᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hQu <| by
        ext k; simpa using Finset.eq_empty_iff_forall_notMem.mp h0 k
      obtain ⟨k, hk⟩ := hcne; let e := finCongr hparts
      have hcol_ne : (colSubmatrix B Qᶜ) 0 ⟨k, hk⟩ ≠ 0 := by
        have happly := congrFun (congrFun (contractedMatrix_bot threeAPMatrix) 0) (e k)
        simp only [reindex_apply, Equiv.refl_symm, Equiv.refl_apply, submatrix_apply] at happly
        change B 0 k = threeAPMatrix 0 (e k) at happly
        rw [colSubmatrix_apply, happly, threeAPMatrix_def, of_apply]
        generalize e k = j; fin_cases j <;> decide
      have hrk1 : intRank (colSubmatrix B Qᶜ) = 1 := le_antisymm
        ((intRank_le_card_rows (colSubmatrix B Qᶜ)).trans (by simp))
        (Nat.pos_of_ne_zero fun h0 ↦ by
          rw [intRank_def, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
          have hv := congrFun (LinearMap.congr_fun h0 (Pi.single ⟨k, hk⟩ 1)) 0
          exact hcol_ne (by simpa [mulVec_single, map_apply] using hv))
      rw [colDropRank_def B Q, hrk1, hBrk, Nat.sub_self, Nat.cast_zero, sub_zero,
        div_self (Nat.cast_ne_zero.mpr hQ.card_pos.ne')]; norm_num
  refine tendstoInDistribution_stdRV_typeSolCount_of_tendsto_zero strictMono_id
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    isPositive_threeAPMatrix isAbundant_threeAPMatrix ⟨0, by simp [mem_solSet]⟩
    (Finset.mem_singleton.mpr rfl) (Finset.singleton_subset_iff.mpr (bot_mem_validPartSet _))
    (fun P hP _ ↦ (Finset.mem_singleton.mp hP) ▸ bot_mem_posPartSet isPositive_threeAPMatrix)
    fun P hP _ ↦ ?_
  rw [Finset.mem_singleton.mp hP]
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_half : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn]
  dsimp only [Function.comp_apply]
  rw [show (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
      ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) * (p n : ℝ) ^ (3 / 2 : ℝ) by
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = ((n + 1 : ℕ) : ℝ) * (p n : ℝ) ^ (3 / 2 : ℝ) := by
      change _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ)
      rw [← Real.rpow_mul h1.le, ← Real.rpow_one_add' h1.le (by norm_num)]; norm_num
    rw [hrpow]; ring]
  exact (mul_le_mul_of_nonneg_right hn_half (Real.rpow_nonneg (p n).2.1 _)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos h1 _) (p n).2.2 hdens_le)
      (Nat.cast_nonneg _))

end Papers.arxiv_2111_03526
