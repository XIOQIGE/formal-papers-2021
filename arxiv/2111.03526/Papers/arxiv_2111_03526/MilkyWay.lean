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

public import Papers.arxiv_2111_03526.IteratedCompounded
public import Papers.arxiv_2111_03526.PairDecomposition

/-!
# Hypergraph Cover Numbers, `s`-Milky Ways, and Complement Moments for Case 2

Formalizes the hypergraph hitting-set decomposition and complement-product moment estimates for
Case 2 (`a = 1`, `\label{proof: casea=1}`) in Section 3 (`\label{sec:mainProofIf}`) of
`solutions-systems-draft_06.tex`:

1. **Hypergraph cover sets (`tupleCoverNum`, `coverTupleFinset`)**: the minimum hitting-set size
   `τ(H(χ))` of the hypergraph `{solImg (χ i) | i : Fin k}` and the stratified finsets `𝔖_{k,s}`
   partitioning `goodTupleFinset A Pset b n k` over `1 ≤ s ≤ k`.
2. **`s`-Milky ways (`IsMilkyWay`, `milkyWayFinset`)**: tuples `𝔖'_{k,s}` whose hypergraph
   splits into `s` vertex-disjoint stars of size at least `2`, vanishing for `s > ⌊k / 2⌋`,
   characterized at `(k, s) = (2, 1)`, and admitting a unique minimum hitting set of size `s`.
3. **Complement-product moment bounds (`solSetComplCentered`)**: universal `O((1 - p)^s)` upper
   bounds on `|𝔼[∏ i, solSetComplCentered p (χ i)]|` for all `χ ∈ coverTupleFinset ... k s`,
   and sharp `(1 - p)^s + O((1 - p)^(s + 1))` asymptotics for `χ ∈ milkyWayFinset ... k s`.

## Main declarations

* `tupleCoverNum`, `coverTupleFinset`, `goodTupleFinset_eq_biUnion_coverTupleFinset`:
  hypergraph cover number `τ(H(χ))` and cover-stratified tuple finsets `𝔖_{k,s}`.
* `IsMilkyWay`, `milkyWayFinset`, `milkyWayFinset_eq_empty_of_lt`, `mem_milkyWayFinset_two_one`,
  `IsMilkyWay.unique_minHitSet`, `IsMilkyWay.tupleCoverNum_eq`: `s`-milky way predicate,
  `𝔖'_{k,s}`, two-tuple characterization, and unique minimum hitting-set theorem.
* `solSetComplCentered`, `prod_solSetCentered_eq_neg_one_pow_compl`,
  `abs_integral_prod_solSetComplCentered_le`,
  `abs_integral_prod_solSetComplCentered_sub_pow_le`: complement-product moment bounds for Case 2.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:mainProofIf}`, Subsection `\label{proof: casea=1}`:
* `\label{eq:if_case2_moment_terms}`: `solSetComplCentered`,
  `prod_solSetCentered_eq_neg_one_pow_compl`.
* `\label{eq:if_case2_KthMomentAsymp}`: `coverTupleFinset`,
  `goodTupleFinset_eq_biUnion_coverTupleFinset`, `abs_integral_prod_solSetComplCentered_le`.
* `s`-milky ways (`𝔖'_{k,s}`): `IsMilkyWay`, `milkyWayFinset`,
  `abs_integral_prod_solSetComplCentered_sub_pow_le`.

## Source notes

No source divergences.
-/

public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Hypergraph cover numbers and cover-stratified tuples (`𝔖_{k,s}`) -/

section CoverTuples

/-- Hypergraph vertex cover number `τ(H(χ)) = minHitSetCard (fun i ↦ solImg (χ i)) univ` of a
`k`-tuple of vectors `χ : Fin k → Fin m → ℤ`. -/
noncomputable def tupleCoverNum {m k : ℕ} (χ : Fin k → Fin m → ℤ) : ℕ :=
  minHitSetCard (fun i ↦ solImg (χ i)) Finset.univ

theorem tupleCoverNum_def {m k : ℕ} (χ : Fin k → Fin m → ℤ) :
    tupleCoverNum χ = minHitSetCard (fun i ↦ solImg (χ i)) Finset.univ := by rfl

theorem tupleCoverNum_pos {m k : ℕ} (χ : Fin k → Fin m → ℤ) (hk : 0 < k) (hm : 0 < m) :
    0 < tupleCoverNum χ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [tupleCoverNum_def]
  exact minHitSetCard_pos Finset.univ_nonempty fun i _ ↦ solImg_nonempty (χ i)

theorem tupleCoverNum_le_card_biUnion {m k : ℕ} (χ : Fin k → Fin m → ℤ) (hm : 0 < m) :
    tupleCoverNum χ ≤ #(Finset.univ.biUnion fun i ↦ solImg (χ i)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [tupleCoverNum_def]
  exact minHitSetCard_le_card_biUnion fun i _ ↦ solImg_nonempty (χ i)

theorem tupleCoverNum_le_k {m k : ℕ} (χ : Fin k → Fin m → ℤ) (hm : 0 < m) :
    tupleCoverNum χ ≤ k := by
  classical
  let j₀ : Fin m := ⟨0, hm⟩
  let H : Finset ℤ := Finset.univ.image fun i : Fin k ↦ χ i j₀
  have hH : H ∈ hitSetFinset (fun i ↦ solImg (χ i)) Finset.univ := by
    rw [mem_hitSetFinset]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · rw [Finset.image_subset_iff]
      intro i _
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_solImg.mpr ⟨j₀, rfl⟩⟩
    · exact Finset.not_disjoint_iff.mpr ⟨χ i j₀,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, mem_solImg.mpr ⟨j₀, rfl⟩⟩
  calc tupleCoverNum χ ≤ #H := by rw [tupleCoverNum_def]; exact minHitSetCard_le_card hH
    _ ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_image_le
    _ = k := Finset.card_fin k

/-- Finset `𝔖_{k,s}` of `k`-tuples in `goodTupleFinset A Pset b n k` with
`tupleCoverNum χ = s`. -/
noncomputable def coverTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) : Finset (Fin k → Fin m → ℤ) :=
  @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ tupleCoverNum χ = s)
    (Classical.decPred _) (goodTupleFinset A Pset b n k)

theorem coverTupleFinset_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) :
    coverTupleFinset A Pset b n k s =
      @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ tupleCoverNum χ = s)
        (Classical.decPred _) (goodTupleFinset A Pset b n k) := by rfl

@[simp, grind =]
theorem mem_coverTupleFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k s : ℕ} {χ : Fin k → Fin m → ℤ} :
    χ ∈ coverTupleFinset A Pset b n k s ↔
      χ ∈ goodTupleFinset A Pset b n k ∧ tupleCoverNum χ = s := by
  rw [coverTupleFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]

theorem coverTupleFinset_subset_goodTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) :
    coverTupleFinset A Pset b n k s ⊆ goodTupleFinset A Pset b n k := fun _ hχ ↦
  (mem_coverTupleFinset.mp hχ).1

theorem pairwiseDisjoint_coverTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) (coverTupleFinset A Pset b n k) := by
  intro s₁ _ s₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro χ h₁ h₂
  exact hne ((mem_coverTupleFinset.mp h₁).2.symm.trans (mem_coverTupleFinset.mp h₂).2)

theorem goodTupleFinset_eq_biUnion_coverTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k : ℕ) (hk : 1 ≤ k) (hm : 0 < m) :
    goodTupleFinset A Pset b n k =
      (Finset.Icc 1 k).biUnion fun s ↦ coverTupleFinset A Pset b n k s := by
  ext χ
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_coverTupleFinset]
  refine ⟨fun hχ ↦ ⟨tupleCoverNum χ, ⟨tupleCoverNum_pos χ hk hm, tupleCoverNum_le_k χ hm⟩,
    hχ, rfl⟩, fun ⟨_, _, hχ, _⟩ ↦ hχ⟩

theorem sum_goodTupleFinset_eq_sum_Icc_coverTupleFinset {r m : ℕ} {β : Type*} [AddCommMonoid β]
    (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k : ℕ) (hk : 1 ≤ k) (hm : 0 < m) (f : (Fin k → Fin m → ℤ) → β) :
    ∑ χ ∈ goodTupleFinset A Pset b n k, f χ =
      ∑ s ∈ Finset.Icc 1 k, ∑ χ ∈ coverTupleFinset A Pset b n k s, f χ := by
  conv_lhs => rw [goodTupleFinset_eq_biUnion_coverTupleFinset A Pset b n k hk hm]
  exact Finset.sum_biUnion (pairwiseDisjoint_coverTupleFinset A Pset b n k)

end CoverTuples

/-! ### 2. `s`-Milky ways (`IsMilkyWay`, `milkyWayFinset`) and unique minimum hitting sets -/

section MilkyWayDef

/-- A `k`-tuple `χ` is an `s`-milky way (`IsMilkyWay χ s`) if `Fin k` partitions into `s` parts
of size at least `2` whose solution images form `s` vertex-disjoint stars (each sharing a unique
common hub `v B`). -/
def IsMilkyWay {m k : ℕ} (χ : Fin k → Fin m → ℤ) (s : ℕ) : Prop :=
  ∃ (C : Finpartition (Finset.univ : Finset (Fin k))) (v : ↥C.parts → ℤ),
    #C.parts = s ∧
    (∀ B ∈ C.parts, 2 ≤ #B) ∧
    (∀ B : ↥C.parts, ∀ i ∈ B.1, v B ∈ solImg (χ i)) ∧
    (∀ B : ↥C.parts, ∀ i ∈ B.1, ∀ j ∈ B.1, i ≠ j → solImg (χ i) ∩ solImg (χ j) = {v B}) ∧
    (∀ B₁ ∈ C.parts, ∀ B₂ ∈ C.parts, B₁ ≠ B₂ →
      Disjoint (B₁.biUnion fun i ↦ solImg (χ i)) (B₂.biUnion fun i ↦ solImg (χ i)))

theorem isMilkyWay_def {m k : ℕ} (χ : Fin k → Fin m → ℤ) (s : ℕ) :
    IsMilkyWay χ s =
      (∃ (C : Finpartition (Finset.univ : Finset (Fin k))) (v : ↥C.parts → ℤ),
        #C.parts = s ∧
        (∀ B ∈ C.parts, 2 ≤ #B) ∧
        (∀ B : ↥C.parts, ∀ i ∈ B.1, v B ∈ solImg (χ i)) ∧
        (∀ B : ↥C.parts, ∀ i ∈ B.1, ∀ j ∈ B.1, i ≠ j → solImg (χ i) ∩ solImg (χ j) = {v B}) ∧
        (∀ B₁ ∈ C.parts, ∀ B₂ ∈ C.parts, B₁ ≠ B₂ →
          Disjoint (B₁.biUnion fun i ↦ solImg (χ i)) (B₂.biUnion fun i ↦ solImg (χ i)))) := by
  rfl

@[simp, grind =]
theorem isMilkyWay_iff {m k : ℕ} {χ : Fin k → Fin m → ℤ} {s : ℕ} :
    IsMilkyWay χ s ↔
      ∃ (C : Finpartition (Finset.univ : Finset (Fin k))) (v : ↥C.parts → ℤ),
        #C.parts = s ∧
        (∀ B ∈ C.parts, 2 ≤ #B) ∧
        (∀ B : ↥C.parts, ∀ i ∈ B.1, v B ∈ solImg (χ i)) ∧
        (∀ B : ↥C.parts, ∀ i ∈ B.1, ∀ j ∈ B.1, i ≠ j → solImg (χ i) ∩ solImg (χ j) = {v B}) ∧
        (∀ B₁ ∈ C.parts, ∀ B₂ ∈ C.parts, B₁ ≠ B₂ →
          Disjoint (B₁.biUnion fun i ↦ solImg (χ i)) (B₂.biUnion fun i ↦ solImg (χ i))) := by
  rfl

theorem IsMilkyWay.two_mul_le {m k s : ℕ} {χ : Fin k → Fin m → ℤ} (h : IsMilkyWay χ s) :
    2 * s ≤ k := by
  obtain ⟨C, _, hs, h2, _, _, _⟩ := h
  have hsum : 2 * s ≤ ∑ B ∈ C.parts, #B := by
    calc 2 * s = ∑ _B ∈ C.parts, 2 := by rw [Finset.sum_const, smul_eq_mul, hs, mul_comm]
      _ ≤ ∑ B ∈ C.parts, #B := Finset.sum_le_sum h2
  simpa [C.sum_card_parts] using hsum

/-- Every `s`-milky way `χ` admits a unique minimum hitting set `H₀` of size `s` (its set of `s`
distinct hubs), and every other hitting set has cardinality at least `s + 1`. -/
theorem IsMilkyWay.unique_minHitSet {m k s : ℕ} {χ : Fin k → Fin m → ℤ} (h : IsMilkyWay χ s) :
    ∃ H₀ ∈ hitSetFinset (fun i ↦ solImg (χ i)) Finset.univ,
      #H₀ = s ∧
      ∀ H ∈ hitSetFinset (fun i ↦ solImg (χ i)) Finset.univ, H ≠ H₀ → s + 1 ≤ #H := by
  classical
  obtain ⟨C, v, hs, h2, hv_mem, hv_inter, hdisj⟩ := h
  let U : ↥C.parts → Finset ℤ := fun B ↦ B.1.biUnion fun i ↦ solImg (χ i)
  let H₀ : Finset ℤ := Finset.univ.image v
  have hv_inj : Function.Injective v := by
    intro B₁ B₂ hne_v
    by_contra hne
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h2 B₁.1 B₁.2))
    obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h2 B₂.1 B₂.2))
    have hdj := hdisj B₁.1 B₁.2 B₂.1 B₂.2 (fun hcoe ↦ hne (Subtype.ext hcoe))
    have hv1 : v B₁ ∈ U B₁ := Finset.mem_biUnion.mpr ⟨i₁, hi₁, hv_mem B₁ i₁ hi₁⟩
    have hv2 : v B₁ ∈ U B₂ := hne_v ▸ Finset.mem_biUnion.mpr ⟨i₂, hi₂, hv_mem B₂ i₂ hi₂⟩
    exact Finset.disjoint_left.mp hdj hv1 hv2
  have hH₀_card : #H₀ = s := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_coe, hs]
  have hH₀_mem : H₀ ∈ hitSetFinset (fun i ↦ solImg (χ i)) Finset.univ := by
    rw [mem_hitSetFinset]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · rw [Finset.image_subset_iff]
      intro B _
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h2 B.1 B.2))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv_mem B i hi⟩
    · obtain ⟨B, hBC, hiB⟩ := C.exists_mem (Finset.mem_univ i)
      exact Finset.not_disjoint_iff.mpr ⟨v ⟨B, hBC⟩,
        Finset.mem_image.mpr ⟨⟨B, hBC⟩, Finset.mem_univ _, rfl⟩, hv_mem ⟨B, hBC⟩ i hiB⟩
  refine ⟨H₀, hH₀_mem, hH₀_card, fun H hH hne ↦ ?_⟩
  rw [mem_hitSetFinset] at hH
  by_cases hsub : H₀ ⊆ H
  · exact Nat.succ_le_of_lt
      (hH₀_card ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩))
  · have hnot : ∃ B₀ : ↥C.parts, v B₀ ∉ H := by
      by_contra hno
      push Not at hno
      apply hsub
      rw [Finset.image_subset_iff]
      intro B _
      exact hno B
    obtain ⟨B₀, hB₀⟩ := hnot
    have hdisj_H : ((Finset.univ : Finset ↥C.parts) : Set ↥C.parts).PairwiseDisjoint
        fun B ↦ H ∩ U B := by
      intro B₁ _ B₂ _ hne_B
      dsimp only [Function.onFun]
      exact (hdisj B₁.1 B₁.2 B₂.1 B₂.2 (fun h ↦ hne_B (Subtype.ext h))).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hsum_le : ∑ B : ↥C.parts, #(H ∩ U B) ≤ #H := by
      rw [← Finset.card_biUnion hdisj_H]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
    have hcomp_lb (B : ↥C.parts) :
        (if B = B₀ then 2 else 1) ≤ #(H ∩ U B) := by
      obtain ⟨i₁, hi₁, i₂, hi₂, hij⟩ :=
        Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) (h2 B.1 B.2))
      obtain ⟨z₁, hz₁H, hz₁E⟩ := Finset.not_disjoint_iff.mp (hH.2 i₁ (Finset.mem_univ i₁))
      have hz₁U : z₁ ∈ H ∩ U B :=
        Finset.mem_inter.mpr ⟨hz₁H, Finset.mem_biUnion.mpr ⟨i₁, hi₁, hz₁E⟩⟩
      by_cases hB : B = B₀
      · subst hB
        obtain ⟨z₂, hz₂H, hz₂E⟩ := Finset.not_disjoint_iff.mp (hH.2 i₂ (Finset.mem_univ i₂))
        have hz₂U : z₂ ∈ H ∩ U B :=
          Finset.mem_inter.mpr ⟨hz₂H, Finset.mem_biUnion.mpr ⟨i₂, hi₂, hz₂E⟩⟩
        have hz_ne : z₁ ≠ z₂ := by
          intro hzeq
          have hz_inter : z₁ ∈ solImg (χ i₁) ∩ solImg (χ i₂) :=
            Finset.mem_inter.mpr ⟨hz₁E, hzeq ▸ hz₂E⟩
          rw [hv_inter B i₁ hi₁ i₂ hi₂ hij, Finset.mem_singleton] at hz_inter
          exact hB₀ (hz_inter ▸ hz₁H)
        simp only [↓reduceIte]
        exact Finset.one_lt_card.mpr ⟨z₁, hz₁U, z₂, hz₂U, hz_ne⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB)]
        exact Finset.card_pos.mpr ⟨z₁, hz₁U⟩
    have hsum_ge : s + 1 ≤ ∑ B : ↥C.parts, #(H ∩ U B) := by
      have hcalc : ∑ B : ↥C.parts, (if B = B₀ then (2 : ℕ) else 1) = s + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ B₀),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Finset.sum_congr rfl fun B hB ↦
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hB).1),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ B₀), Finset.card_univ,
          Fintype.card_coe, hs, smul_eq_mul, mul_one]
        have hs1 : 1 ≤ s := hs ▸ Finset.card_pos.mpr ⟨B₀.1, B₀.2⟩
        omega
      exact hcalc ▸ Finset.sum_le_sum fun B _ ↦ hcomp_lb B
    exact hsum_ge.trans hsum_le

theorem IsMilkyWay.tupleCoverNum_eq {m k s : ℕ} {χ : Fin k → Fin m → ℤ} (h : IsMilkyWay χ s) :
    tupleCoverNum χ = s := by
  obtain ⟨H₀, hH₀_mem, hH₀_card, huniq⟩ := h.unique_minHitSet
  rw [tupleCoverNum_def]
  refine le_antisymm (hH₀_card ▸ minHitSetCard_le_card hH₀_mem) ?_
  obtain ⟨H, hH_mem, hH_card⟩ := exists_card_eq_minHitSetCard ⟨H₀, hH₀_mem⟩
  rw [← hH_card]
  by_cases heq : H = H₀
  · rw [heq, hH₀_card]
  · exact (Nat.le_succ s).trans (huniq H hH_mem heq)

/-- Finset `𝔖'_{k,s}` of `s`-milky ways in `coverTupleFinset A Pset b n k s`. -/
noncomputable def milkyWayFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) : Finset (Fin k → Fin m → ℤ) :=
  @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ IsMilkyWay χ s)
    (Classical.decPred _) (coverTupleFinset A Pset b n k s)

theorem milkyWayFinset_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) :
    milkyWayFinset A Pset b n k s =
      @Finset.filter (Fin k → Fin m → ℤ) (fun χ ↦ IsMilkyWay χ s)
        (Classical.decPred _) (coverTupleFinset A Pset b n k s) := by rfl

@[simp, grind =]
theorem mem_milkyWayFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k s : ℕ} {χ : Fin k → Fin m → ℤ} :
    χ ∈ milkyWayFinset A Pset b n k s ↔
      χ ∈ goodTupleFinset A Pset b n k ∧ IsMilkyWay χ s := by
  rw [milkyWayFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_coverTupleFinset]
  exact ⟨fun ⟨⟨hg, _⟩, hmw⟩ ↦ ⟨hg, hmw⟩, fun ⟨hg, hmw⟩ ↦ ⟨⟨hg, hmw.tupleCoverNum_eq⟩, hmw⟩⟩

theorem milkyWayFinset_subset_coverTupleFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) :
    milkyWayFinset A Pset b n k s ⊆ coverTupleFinset A Pset b n k s := fun _ hχ ↦ by
  classical
  rw [milkyWayFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)] at hχ
  exact hχ.1

theorem milkyWayFinset_eq_empty_of_lt {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (n k s : ℕ) (h : k / 2 < s) :
    milkyWayFinset A Pset b n k s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  have hle := (mem_milkyWayFinset.mp hχ).2.two_mul_le
  omega

/-- Characterization of `(2, 1)`-milky ways: `χ ∈ milkyWayFinset ... 2 1` iff
`χ ∈ goodTupleFinset ... 2` and `#(solImg (χ 0) ∩ solImg (χ 1)) = 1`. -/
theorem mem_milkyWayFinset_two_one {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n : ℕ} {χ : Fin 2 → Fin m → ℤ} :
    χ ∈ milkyWayFinset A Pset b n 2 1 ↔
      χ ∈ goodTupleFinset A Pset b n 2 ∧ #(solImg (χ 0) ∩ solImg (χ 1)) = 1 := by
  rw [mem_milkyWayFinset]
  constructor
  · rintro ⟨hg, C, v, hs, h2, _, hv_inter, _⟩
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hs
    have hB_mem : B ∈ C.parts := hB ▸ Finset.mem_singleton_self B
    have hB_univ : B = Finset.univ := by
      have hbi := C.biUnion_parts
      rwa [hB, Finset.singleton_biUnion] at hbi
    have h0 : (0 : Fin 2) ∈ B := hB_univ ▸ Finset.mem_univ 0
    have h1 : (1 : Fin 2) ∈ B := hB_univ ▸ Finset.mem_univ 1
    refine ⟨hg, ?_⟩
    rw [hv_inter ⟨B, hB_mem⟩ 0 h0 1 h1 (by decide), Finset.card_singleton]
  · rintro ⟨hg, hinter⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hinter
    have hne_univ : (Finset.univ : Finset (Fin 2)) ≠ ⊥ := by decide
    let C : Finpartition (Finset.univ : Finset (Fin 2)) := ⊤
    have hC_parts : C.parts = {Finset.univ} := Finpartition.parts_top hne_univ
    refine ⟨hg, C, fun _ ↦ z, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hC_parts, Finset.card_singleton]
    · intro B hB
      rw [hC_parts, Finset.mem_singleton] at hB
      subst hB
      simp
    · intro B i _
      have hmem : z ∈ solImg (χ 0) ∩ solImg (χ 1) := hz ▸ Finset.mem_singleton_self z
      rw [Finset.mem_inter] at hmem
      fin_cases i
      · exact hmem.1
      · exact hmem.2
    · intro B i _ j _ hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hz
      · exact Finset.inter_comm (solImg (χ 1)) (solImg (χ 0)) ▸ hz
      · exact absurd rfl hij
    · intro B₁ hB₁ B₂ hB₂ hne
      rw [hC_parts, Finset.mem_singleton] at hB₁ hB₂
      exact absurd (hB₁.trans hB₂.symm) hne

end MilkyWayDef

/-! ### 3. Complement-product moment bounds for Case 2 (`q = 1 - p`) -/

section ComplementMoments

/-- Complement-centered indicator `(1 - solSetInd x S) - (1 - p ^ #(solImg x))`. -/
noncomputable def solSetComplCentered {col : Type*} [Fintype col] (p : unitInterval)
    (x : col → ℤ) (S : Set ℤ) : ℝ :=
  (1 - solSetInd x S) - (1 - (p : ℝ) ^ #(solImg x))

theorem solSetComplCentered_def {col : Type*} [Fintype col] (p : unitInterval) (x : col → ℤ)
    (S : Set ℤ) :
    solSetComplCentered p x S = (1 - solSetInd x S) - (1 - (p : ℝ) ^ #(solImg x)) := by rfl

theorem prod_solSetCentered_eq_neg_one_pow_compl {k : ℕ} {col : Type*} [Fintype col]
    (p : unitInterval) (x : Fin k → col → ℤ) (S : Set ℤ) :
    (∏ i : Fin k, solSetCentered p (x i) S) =
      (-1 : ℝ) ^ k * ∏ i : Fin k, solSetComplCentered p (x i) S := by
  simpa only [solSetComplCentered_def] using prod_solSetCentered_eq_neg_one_pow_mul p x S

private lemma integrable_prod_one_sub_solSetInd {ι col : Type*} [Fintype col] {n : ℕ}
    (p : unitInterval) (I : Finset ι) (x : ι → col → ℤ) :
    Integrable (fun S ↦ ∏ i ∈ I, (1 - solSetInd (x i) S)) (randIntSet n p) := by
  have hmeas : Measurable (fun S ↦ ∏ i ∈ I, (1 - solSetInd (x i) S)) := by fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun S ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have h0 : 0 ≤ 1 - solSetInd (x i) S := sub_nonneg.mpr (solSetInd_le_one (x i) S)
  have h1 : 1 - solSetInd (x i) S ≤ 1 := sub_le_self 1 (solSetInd_nonneg (x i) S)
  rwa [abs_of_nonneg h0]

private lemma integral_prod_solSetComplCentered_eq_sum {m k n : ℕ} (p : unitInterval)
    (χ : Fin k → Fin m → ℤ) :
    ∫ S, (∏ i : Fin k, solSetComplCentered p (χ i) S) ∂randIntSet n p =
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
          ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p := by
  classical
  have hexp (S : Set ℤ) :
      (∏ i : Fin k, solSetComplCentered p (χ i) S) =
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
            ∏ i ∈ J, (1 - solSetInd (χ i) S) := by
    rw [show (∏ i : Fin k, solSetComplCentered p (χ i) S) =
        ∏ i : Fin k, ((1 - solSetInd (χ i) S) + (-(1 - (p : ℝ) ^ #(solImg (χ i))))) from
      Finset.prod_congr rfl fun i _ ↦ by rw [solSetComplCentered_def, sub_eq_add_neg],
      Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, mul_comm]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun J _ ↦ (integrable_prod_one_sub_solSetInd p J χ).const_mul _]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul]

private lemma abs_integral_prod_solSetComplCentered_le_aux {m k n : ℕ} (p : unitInterval)
    (χ : Fin k → Fin m → ℤ) :
    |∫ S, (∏ i : Fin k, solSetComplCentered p (χ i) S) ∂randIntSet n p| ≤ 1 := by
  have hint :
      Integrable (fun S ↦ ∏ i : Fin k, solSetComplCentered p (χ i) S) (randIntSet n p) := by
    have heq : (fun S ↦ ∏ i : Fin k, solSetComplCentered p (χ i) S) =
        fun S ↦ (-1 : ℝ) ^ k * ∏ i : Fin k, solSetCentered p (χ i) S := by
      ext S
      rw [prod_solSetCentered_eq_neg_one_pow_compl, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
    rw [heq]
    exact ((memLp_prod_solSetCentered p Finset.univ χ 1).integrable le_rfl).const_mul _
  calc |∫ S, (∏ i : Fin k, solSetComplCentered p (χ i) S) ∂randIntSet n p|
      ≤ ∫ S, |∏ i : Fin k, solSetComplCentered p (χ i) S| ∂randIntSet n p := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun S ↦ ∏ i : Fin k, solSetComplCentered p (χ i) S) (μ := randIntSet n p)
    _ ≤ ∫ _S, (1 : ℝ) ∂randIntSet n p := by
        refine integral_mono hint.abs (integrable_const 1) fun S ↦ ?_
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        have h1 : 0 ≤ 1 - solSetInd (χ i) S := sub_nonneg.mpr (solSetInd_le_one _ _)
        have h2 : 1 - solSetInd (χ i) S ≤ 1 := sub_le_self 1 (solSetInd_nonneg _ _)
        have h3 : 0 ≤ 1 - (p : ℝ) ^ #(solImg (χ i)) :=
          sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)
        have h4 : 1 - (p : ℝ) ^ #(solImg (χ i)) ≤ 1 := sub_le_self 1 (pow_nonneg p.2.1 _)
        rw [solSetComplCentered_def, abs_le]
        constructor <;> linarith
    _ = 1 := by simp

private lemma abs_term_compl_le {m k n : ℕ} (p : unitInterval) {χ : Fin k → Fin m → ℤ}
    (hx : ∀ i : Fin k, (solImg (χ i) : Set ℤ) ⊆ (intInterval n : Set ℤ)) (J : Finset (Fin k)) :
    |(∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
        ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p| ≤
      (m : ℝ) ^ #Jᶜ * (2 : ℝ) ^ (k * m) *
        (1 - (p : ℝ)) ^ (minHitSetCard (fun i ↦ solImg (χ i)) J + #Jᶜ) := by
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1 : |∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))| ≤
      (m : ℝ) ^ #Jᶜ * (1 - (p : ℝ)) ^ #Jᶜ := by
    rw [Finset.abs_prod]
    calc ∏ j ∈ Jᶜ, |-(1 - (p : ℝ) ^ #(solImg (χ j)))|
        = ∏ j ∈ Jᶜ, (1 - (p : ℝ) ^ #(solImg (χ j))) := Finset.prod_congr rfl fun j _ ↦ by
          rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))]
      _ ≤ ∏ _j ∈ Jᶜ, ((m : ℝ) * (1 - (p : ℝ))) := Finset.prod_le_prod₀
          (fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)) fun j _ ↦ by
            have hle := one_sub_pow_le_nat_mul_one_sub p #(solImg (χ j))
            have hcard : (#(solImg (χ j)) : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (by simpa [Fintype.card_fin] using card_solImg_le (χ j))
            exact hle.trans (mul_le_mul_of_nonneg_right hcard hq0)
      _ = ((m : ℝ) * (1 - (p : ℝ))) ^ #Jᶜ := by rw [Finset.prod_const]
      _ = (m : ℝ) ^ #Jᶜ * (1 - (p : ℝ)) ^ #Jᶜ := mul_pow _ _ _
  have hI_nn : 0 ≤ ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p :=
    integral_nonneg fun S ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (solSetInd_le_one _ _)
  have hI_le : ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p ≤
      (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (χ i)) J := by
    refine (integral_prod_one_sub_solSetInd_le p J χ fun i _ ↦ hx i).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc #(J.biUnion fun i ↦ solImg (χ i)) ≤ ∑ i ∈ J, #(solImg (χ i)) := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ J, m := Finset.sum_le_sum fun i _ ↦ by
          simpa [Fintype.card_fin] using card_solImg_le (χ i)
      _ = #J * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * m := Nat.mul_le_mul_right m ((Finset.card_le_univ J).trans_eq (Finset.card_fin k))
  rw [abs_mul, abs_of_nonneg hI_nn]
  calc |∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))| *
        ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p
      ≤ ((m : ℝ) ^ #Jᶜ * (1 - (p : ℝ)) ^ #Jᶜ) *
          ((2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (χ i)) J) :=
        mul_le_mul h1 hI_le hI_nn (by positivity)
    _ = (m : ℝ) ^ #Jᶜ * (2 : ℝ) ^ (k * m) *
          (1 - (p : ℝ)) ^ (minHitSetCard (fun i ↦ solImg (χ i)) J + #Jᶜ) := by
        rw [pow_add]; ring

/-- **Universal Case 2 complement-product bound (`\label{eq:if_case2_KthMomentAsymp}`):**
for any `χ ∈ coverTupleFinset A Pset b n k s`, the complement-centered product expectation is
`O((1 - p) ^ s)` with an explicit constant depending only on `k` and `m`. -/
theorem abs_integral_prod_solSetComplCentered_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k s : ℕ} (p : unitInterval) {χ : Fin k → Fin m → ℤ}
    (hχ : χ ∈ coverTupleFinset A Pset b n k s) :
    |∫ S, (∏ i : Fin k, solSetComplCentered p (χ i) S) ∂randIntSet n p| ≤
      (2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) * (1 - (p : ℝ)) ^ s := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    exact (abs_integral_prod_solSetComplCentered_le_aux p χ).trans h1
  · have hm : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      have hcov : tupleCoverNum χ = 0 := by
        rw [tupleCoverNum_def, minHitSetCard_def]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have hemp : hitSetFinset (fun i : Fin 0 ↦ solImg (χ i)) Finset.univ = {∅} := by
            ext H; simp [Finset.subset_empty]
          rw [hemp]
          simp
        · have hemp : hitSetFinset (fun i : Fin k ↦ solImg (χ i)) Finset.univ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro H hH
            have h0 := (mem_hitSetFinset.mp hH).2 ⟨0, hk⟩ (Finset.mem_univ _)
            have hsol0 : solImg (χ ⟨0, hk⟩) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
              obtain ⟨j, _⟩ := mem_solImg.mp hz; exact Fin.elim0 j
            rw [hsol0] at h0
            exact h0 (Finset.disjoint_empty_right H)
          rw [hemp]
          simp
      have hcovs := (mem_coverTupleFinset.mp hχ).2
      omega
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨hgood, hcov⟩ := mem_coverTupleFinset.mp hχ
    have hmem := (mem_goodTupleFinset.mp hgood).1
    have hx_sub : ∀ i : Fin k, (solImg (χ i) : Set ℤ) ⊆ (intInterval n : Set ℤ) := fun i ↦
      solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hmem i)).2.2
    have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hq1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
    rw [integral_prod_solSetComplCentered_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        |(∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
            ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p| ≤
          ((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ s := by
      intro J _
      have hexp_ge : s ≤ minHitSetCard (fun i ↦ solImg (χ i)) J + #Jᶜ := by
        rw [← hcov, tupleCoverNum_def, Finset.compl_eq_univ_sdiff]
        exact minHitSetCard_le_card_add (Finset.subset_univ J) fun i _ ↦ solImg_nonempty (χ i)
      have hq_pow : (1 - (p : ℝ)) ^ (minHitSetCard (fun i ↦ solImg (χ i)) J + #Jᶜ) ≤
          (1 - (p : ℝ)) ^ s := pow_le_pow_of_le_one hq0 hq1 hexp_ge
      have hm_pow : (m : ℝ) ^ #Jᶜ ≤ ((m : ℝ) + 1) ^ k := by
        calc (m : ℝ) ^ #Jᶜ ≤ ((m : ℝ) + 1) ^ #Jᶜ :=
              pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) _
          _ ≤ ((m : ℝ) + 1) ^ k :=
              pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
                ((Finset.card_le_univ Jᶜ).trans_eq (Finset.card_fin k))
      refine (abs_term_compl_le p hx_sub J).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right hm_pow (by positivity)) hq_pow
        (pow_nonneg hq0 _) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    have h2_le : (2 : ℝ) ^ (k * m) ≤ (2 * ((m : ℝ) + 1)) ^ (k * m) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) _
    calc (2 : ℝ) ^ k * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m))
        = (2 * ((m : ℝ) + 1)) ^ k * (2 : ℝ) ^ (k * m) := by rw [mul_pow]; ring
      _ ≤ (2 * ((m : ℝ) + 1)) ^ k * (2 * ((m : ℝ) + 1)) ^ (k * m) :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
      _ = (2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) := by rw [← pow_add]; congr 1; ring

/-- **Sharp `s`-milky way asymptotic:** for `1 ≤ s` and `χ ∈ milkyWayFinset A Pset b n k s`,
`|𝔼[∏ i, solSetComplCentered p (χ i)] - (1 - p)^s| ≤ C_{k,m} * (1 - p)^(s + 1)`. -/
theorem abs_integral_prod_solSetComplCentered_sub_pow_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    {n k s : ℕ} (hs : 1 ≤ s) (p : unitInterval) {χ : Fin k → Fin m → ℤ}
    (hχ : χ ∈ milkyWayFinset A Pset b n k s) :
    |∫ S, (∏ i : Fin k, solSetComplCentered p (χ i) S) ∂randIntSet n p - (1 - (p : ℝ)) ^ s| ≤
      ((2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) + (k * m : ℝ)) * (1 - (p : ℝ)) ^ (s + 1) := by
  classical
  obtain ⟨hgood, hmw⟩ := mem_milkyWayFinset.mp hχ
  have hmem := (mem_goodTupleFinset.mp hgood).1
  have hx_sub : ∀ i : Fin k, (solImg (χ i) : Set ℤ) ⊆ (intInterval n : Set ℤ) := fun i ↦
    solImg_subset_intInterval.mpr (mem_typeSolFinset.mp (hmem i)).2.2
  have hmw' := hmw
  obtain ⟨C, v, hsC, h2, hv_mem, _, hdisj⟩ := hmw'
  have hm : 0 < m := by
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < #C.parts)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h2 B hB))
    have hv := hv_mem ⟨B, hB⟩ i hi
    obtain ⟨j, _⟩ := mem_solImg.mp hv
    exact j.pos
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨H₀, hH₀_mem, hH₀_card, huniq⟩ := hmw.unique_minHitSet
  have hcov : tupleCoverNum χ = s := hmw.tupleCoverNum_eq
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
  let V := (Finset.univ : Finset (Fin k)).biUnion fun i ↦ solImg (χ i)
  have hV_card : #V ≤ k * m := by
    calc #V ≤ ∑ i : Fin k, #(solImg (χ i)) := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, m := Finset.sum_le_sum fun i _ ↦ by
          simpa [Fintype.card_fin] using card_solImg_le (χ i)
      _ = k * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [integral_prod_solSetComplCentered_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.rfl))]
  have huniv_term : (∏ j ∈ (Finset.univ : Finset (Fin k))ᶜ,
        (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
        ∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p =
      ∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p := by
    rw [Finset.compl_univ, Finset.prod_empty, one_mul]
  rw [huniv_term, add_sub_right_comm]
  have hmain_abs : |∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p -
      (1 - (p : ℝ)) ^ s| ≤ ((2 : ℝ) ^ (k * m) + (k * m : ℝ)) * (1 - (p : ℝ)) ^ (s + 1) := by
    have hub := integral_prod_one_sub_solSetInd_le_of_unique_min p Finset.univ χ
      (fun i _ ↦ hx_sub i) hH₀_mem hH₀_card huniq
    have hlb := le_integral_prod_one_sub_solSetInd p Finset.univ χ fun i _ ↦ hx_sub i
    rw [← tupleCoverNum_def, hcov] at hlb
    have hV_pow : (2 : ℝ) ^ #V ≤ (2 : ℝ) ^ (k * m) := pow_le_pow_right₀ (by norm_num) hV_card
    have hdiff_hi : ∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p -
        (1 - (p : ℝ)) ^ s ≤ (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (s + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hV_pow (pow_nonneg hq0 (s + 1))
      linarith
    have hdiff_lo : (1 - (p : ℝ)) ^ s -
        ∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p ≤
        (k * m : ℝ) * (1 - (p : ℝ)) ^ (s + 1) := by
      calc (1 - (p : ℝ)) ^ s -
            ∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p
          ≤ (1 - (p : ℝ)) ^ s - (p : ℝ) ^ #V * (1 - (p : ℝ)) ^ s := by linarith
        _ = (1 - (p : ℝ) ^ #V) * (1 - (p : ℝ)) ^ s := by ring
        _ ≤ ((#V : ℝ) * (1 - (p : ℝ))) * (1 - (p : ℝ)) ^ s :=
            mul_le_mul_of_nonneg_right (one_sub_pow_le_nat_mul_one_sub p #V) (pow_nonneg hq0 s)
        _ ≤ ((k * m : ℝ) * (1 - (p : ℝ))) * (1 - (p : ℝ)) ^ s := by
            have hV_real : (#V : ℝ) ≤ (k * m : ℝ) := by exact_mod_cast hV_card
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV_real hq0)
              (pow_nonneg hq0 s)
        _ = (k * m : ℝ) * (1 - (p : ℝ)) ^ (s + 1) := by rw [pow_succ']; ring
    rw [abs_le]
    have hnn1 : 0 ≤ (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (s + 1) := by positivity
    have hnn2 : 0 ≤ (k * m : ℝ) * (1 - (p : ℝ)) ^ (s + 1) := by positivity
    constructor
    · linarith [add_nonneg hnn1 hnn2, show ((2 : ℝ) ^ (k * m) + (k * m : ℝ)) *
        (1 - (p : ℝ)) ^ (s + 1) = (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (s + 1) +
        (k * m : ℝ) * (1 - (p : ℝ)) ^ (s + 1) by ring]
    · linarith [add_nonneg hnn1 hnn2, show ((2 : ℝ) ^ (k * m) + (k * m : ℝ)) *
        (1 - (p : ℝ)) ^ (s + 1) = (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (s + 1) +
        (k * m : ℝ) * (1 - (p : ℝ)) ^ (s + 1) by ring]
  have hrem_term : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset.erase Finset.univ,
      |(∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
          ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p| ≤
        ((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (s + 1) := by
    intro J hJ
    have hJ_ne : J ≠ Finset.univ := (Finset.mem_erase.mp hJ).1
    have hJc_ne : Jᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hJ_ne
      ext i
      simpa using (Finset.eq_empty_iff_forall_notMem.mp h0 i)
    obtain ⟨i₀, hi₀⟩ := hJc_ne
    obtain ⟨B₀, hB₀, hi₀B₀⟩ := C.exists_mem (Finset.mem_univ i₀)
    have hmin_ge : s + 1 ≤ minHitSetCard (fun i ↦ solImg (χ i)) J + #Jᶜ := by
      have hne_hit : (hitSetFinset (fun i ↦ solImg (χ i)) J).Nonempty :=
        nonempty_hitSetFinset fun i _ ↦ solImg_nonempty (χ i)
      obtain ⟨H, hH_mem, hH_card⟩ := exists_card_eq_minHitSetCard hne_hit
      rw [← hH_card]
      let U : ↥C.parts → Finset ℤ := fun B ↦ B.1.biUnion fun i ↦ solImg (χ i)
      have hdisj_H :
          ((Finset.univ : Finset ↥C.parts) : Set ↥C.parts).PairwiseDisjoint fun B ↦ H ∩ U B := by
        intro B₁ _ B₂ _ hne_B
        dsimp only [Function.onFun]
        exact (hdisj B₁.1 B₁.2 B₂.1 B₂.2 (fun h ↦ hne_B (Subtype.ext h))).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hH_ge : ∑ B : ↥C.parts, #(H ∩ U B) ≤ #H := by
        rw [← Finset.card_biUnion hdisj_H]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
      have hdisj_Jc :
          ((Finset.univ : Finset ↥C.parts) : Set ↥C.parts).PairwiseDisjoint
            fun B ↦ B.1 ∩ Jᶜ := by
        intro B₁ _ B₂ _ hne_B
        dsimp only [Function.onFun]
        exact (C.disjoint B₁.2 B₂.2 (fun h ↦ hne_B (Subtype.ext h))).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hJc_ge : ∑ B : ↥C.parts, #(B.1 ∩ Jᶜ) ≤ #Jᶜ := by
        rw [← Finset.card_biUnion hdisj_Jc]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
      have hB_lb (B : ↥C.parts) :
          (if B = ⟨B₀, hB₀⟩ then 2 else 1) ≤ #(H ∩ U B) + #(B.1 ∩ Jᶜ) := by
        by_cases hBc : (B.1 ∩ Jᶜ).Nonempty
        · by_cases hBc2 : 2 ≤ #(B.1 ∩ Jᶜ)
          · have : (if B = ⟨B₀, hB₀⟩ then 2 else 1) ≤ 2 := by split_ifs <;> omega
            omega
          · have hBc1 : #(B.1 ∩ Jᶜ) = 1 := Nat.le_antisymm (by omega) hBc.card_pos
            have hlt : #(B.1 ∩ Jᶜ) < #B.1 := lt_of_eq_of_lt hBc1 (by have := h2 B.1 B.2; omega)
            have hBJ : (B.1 \ (B.1 ∩ Jᶜ)).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff_of_subset Finset.inter_subset_left]
              omega
            obtain ⟨i, hi_sdiff⟩ := hBJ
            rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, not_and, not_not]
              at hi_sdiff
            have hiJ : i ∈ J := hi_sdiff.2 hi_sdiff.1
            obtain ⟨z, hzH, hzE⟩ :=
              Finset.not_disjoint_iff.mp ((mem_hitSetFinset.mp hH_mem).2 i hiJ)
            have hHU : 1 ≤ #(H ∩ U B) :=
              Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
                ⟨hzH, Finset.mem_biUnion.mpr ⟨i, hi_sdiff.1, hzE⟩⟩⟩
            have : (if B = ⟨B₀, hB₀⟩ then 2 else 1) ≤ 2 := by split_ifs <;> omega
            omega
        · have hB_ne : B ≠ ⟨B₀, hB₀⟩ := fun h ↦ hBc ⟨i₀, Finset.mem_inter.mpr
            ⟨h ▸ hi₀B₀, hi₀⟩⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB_ne)]
          obtain ⟨i, hiB⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h2 B.1 B.2))
          have hiJ : i ∈ J := by
            by_contra hni
            exact hBc ⟨i, Finset.mem_inter.mpr ⟨hiB, Finset.mem_compl.mpr hni⟩⟩
          obtain ⟨z, hzH, hzE⟩ :=
            Finset.not_disjoint_iff.mp ((mem_hitSetFinset.mp hH_mem).2 i hiJ)
          have hHU : 1 ≤ #(H ∩ U B) :=
            Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
              ⟨hzH, Finset.mem_biUnion.mpr ⟨i, hiB, hzE⟩⟩⟩
          omega
      have hsum_calc : ∑ B : ↥C.parts, (if B = ⟨B₀, hB₀⟩ then (2 : ℕ) else 1) = s + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨B₀, hB₀⟩ : ↥C.parts)),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Finset.sum_congr rfl fun B hB ↦
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hB).1),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_coe, hsC, smul_eq_mul, mul_one]
        omega
      calc s + 1 = ∑ B : ↥C.parts, (if B = ⟨B₀, hB₀⟩ then 2 else 1) := hsum_calc.symm
        _ ≤ ∑ B : ↥C.parts, (#(H ∩ U B) + #(B.1 ∩ Jᶜ)) :=
            Finset.sum_le_sum fun B _ ↦ hB_lb B
        _ = ∑ B : ↥C.parts, #(H ∩ U B) + ∑ B : ↥C.parts, #(B.1 ∩ Jᶜ) :=
            Finset.sum_add_distrib
        _ ≤ #H + #Jᶜ := Nat.add_le_add hH_ge hJc_ge
    have hq_pow : (1 - (p : ℝ)) ^ (minHitSetCard (fun i ↦ solImg (χ i)) J + #Jᶜ) ≤
        (1 - (p : ℝ)) ^ (s + 1) := pow_le_pow_of_le_one hq0 hq1 hmin_ge
    have hm_pow : (m : ℝ) ^ #Jᶜ ≤ ((m : ℝ) + 1) ^ k := by
      calc (m : ℝ) ^ #Jᶜ ≤ ((m : ℝ) + 1) ^ #Jᶜ :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) _
        _ ≤ ((m : ℝ) + 1) ^ k :=
            pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
              ((Finset.card_le_univ Jᶜ).trans_eq (Finset.card_fin k))
    refine (abs_term_compl_le p hx_sub J).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hm_pow (by positivity)) hq_pow
      (pow_nonneg hq0 _) (by positivity)
  have hrem_sum : |∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.erase Finset.univ,
        (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
          ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p| ≤
      (2 ^ k - 1 : ℝ) * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) * (1 - (p : ℝ)) ^ (s + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hrem_term).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.Subset.rfl)),
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    rw [hcast]
  have hcoeff_comb :
      (2 : ℝ) ^ (k * m) + (2 ^ k - 1 : ℝ) * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) ≤
        (2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) := by
    have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k * m) := by positivity
    have h1 : (2 : ℝ) ^ (k * m) ≤ ((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m) :=
      le_mul_of_one_le_left h2m_nn hm1
    have h2 : (2 : ℝ) ^ (k * m) + (2 ^ k - 1 : ℝ) * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) ≤
        (2 : ℝ) ^ k * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) := by linarith
    have h3 : (2 : ℝ) ^ (k * m) ≤ (2 * ((m : ℝ) + 1)) ^ (k * m) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) _
    calc (2 : ℝ) ^ (k * m) + (2 ^ k - 1 : ℝ) * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m))
        ≤ (2 : ℝ) ^ k * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) := h2
      _ = (2 * ((m : ℝ) + 1)) ^ k * (2 : ℝ) ^ (k * m) := by rw [mul_pow]; ring
      _ ≤ (2 * ((m : ℝ) + 1)) ^ k * (2 * ((m : ℝ) + 1)) ^ (k * m) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) := by rw [← pow_add]; congr 1; ring
  calc |(∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p -
          (1 - (p : ℝ)) ^ s) +
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.erase Finset.univ,
          (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
            ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p|
      ≤ |∫ S, (∏ i ∈ Finset.univ, (1 - solSetInd (χ i) S)) ∂randIntSet n p -
          (1 - (p : ℝ)) ^ s| +
        |∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.erase Finset.univ,
          (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(solImg (χ j))))) *
            ∫ S, (∏ i ∈ J, (1 - solSetInd (χ i) S)) ∂randIntSet n p| := abs_add_le _ _
    _ ≤ ((2 : ℝ) ^ (k * m) + (k * m : ℝ)) * (1 - (p : ℝ)) ^ (s + 1) +
        (2 ^ k - 1 : ℝ) * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) * (1 - (p : ℝ)) ^ (s + 1) :=
        add_le_add hmain_abs hrem_sum
    _ = ((2 : ℝ) ^ (k * m) + (2 ^ k - 1 : ℝ) * (((m : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * m)) +
          (k * m : ℝ)) * (1 - (p : ℝ)) ^ (s + 1) := by ring
    _ ≤ ((2 * ((m : ℝ) + 1)) ^ (k * (m + 1)) + (k * m : ℝ)) * (1 - (p : ℝ)) ^ (s + 1) :=
        mul_le_mul_of_nonneg_right (add_le_add hcoeff_comb le_rfl) (pow_nonneg hq0 _)

end ComplementMoments

end Papers.arxiv_2111_03526
