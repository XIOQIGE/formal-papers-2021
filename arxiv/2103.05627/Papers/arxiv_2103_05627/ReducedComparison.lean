module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, "Survival functions versus conditional aggregation-based survival functions
   on discrete space", arXiv:2103.05627v2, https://arxiv.org/abs/2103.05627v2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2103_05627.AggregationFamilies
public import Papers.arxiv_2103_05627.ReducedJumpSystems

/-!
# Reduced Jump-System Pointwise Comparison and Indistinguishability

This module formalizes the pointwise inequalities, equivalence relations, and indistinguishability
theorems between conditional aggregation-based generalized survival functions and standard
survival functions indexed by the measure-reduced jump system $\Psi_{\mathbf{x}}^*$ from
Subsection 3.1 and the Appendix of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`) under
standard Lean axioms:

- dual complement-infimum survival representation over `psiStarSet μ x` and coincidence of
  `CondAggregationFamily.maxOn` with `MonotoneMeasure.survivalFun` when the conditioning
  collection contains `{(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x}` (plus sorting-permutation
  variants);
- pointwise comparison characterizations under the reduced conditions `(C1*)`–`(C4*)` together
  with the unconditional equivalence `condC2 𝒜 μ x ↔ condC2Star 𝒜 μ x`;
- necessary and sufficient indistinguishability of generalized and standard survival functions via
  `condC1Star 𝒜 μ x ∧ condC2Star 𝒜 μ x`, and via `condC1 𝒜 μ x ∧ condC2 𝒜 μ x` when `μ` is
  strictly monotone on `{upperTailSet x (k + 1) | k ∈ psiSet x}`;
- pairwise and `List.TFAE` equivalence of `condC1Star`, `condC3Star`, and `condC4Star` under
  `condC2Star`, paired with concrete sharpness counterexamples when `condC2Star` or strict
  monotonicity of `μ` is omitted.

## Main declarations

- `survivalFun_eq_sInf_compl_psiStarSet`, `genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet`,
  `genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet_perm`
- `genSurvivalFun_le_survivalFun_of_condC1Star`, `condC2Star_iff_survivalFun_le_genSurvivalFun`,
  `genSurvivalFun_eq_survivalFun_of_condC1Star_of_condC2Star`,
  `condC3Star_iff_genSurvivalFun_le_survivalFun`,
  `condC2Star_and_condC3Star_iff_genSurvivalFun_eq_survivalFun`,
  `condC3Star_iff_condC4Star_of_condC2Star`,
  `condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun`, `condC2_iff_condC2Star`
- `condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun`,
  `condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn`
- `tfae_condC1Star_condC3Star_condC4Star_of_condC2Star`,
  `condC1Star_iff_condC3Star_of_condC2Star`, `condC1Star_iff_condC4Star_of_condC2Star`

## Source correspondence

Compiled source `main_rev_clear.tex` (Subsection 3.1 & Appendix):
- `\label{LM=SLM_max2}` (part ii): `survivalFun_eq_sInf_compl_psiStarSet`,
  `survivalFun_eq_sInf_compl_psiStarSet_perm`,
  `genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet`,
  `genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet_perm`, `condC1Star_maxOn_of_psiStarSet`,
  `condC2Star_maxOn`.
- `\label{summar}` (parts i–viii) & `\label{remark*}`:
  `condC1Star_of_condC1`, `condC3Star_of_condC3`, `condC4Star_of_condC4`,
  `genSurvivalFun_le_survivalFun_of_condC1Star`, `condC2Star_iff_survivalFun_le_genSurvivalFun`,
  `genSurvivalFun_eq_survivalFun_of_condC1Star_of_condC2Star`,
  `condC3Star_iff_genSurvivalFun_le_survivalFun`,
  `condC2Star_and_condC3Star_iff_genSurvivalFun_eq_survivalFun`,
  `condC3Star_iff_condC4Star_of_condC2Star`,
  `condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun`, `condC2_iff_condC2Star`.
- `\label{nutna_postacujuca_2}`: `condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun`,
  `condC1Star_and_condC2_iff_genSurvivalFun_eq_survivalFun`.
- `\label{nutna_postacujuca}`:
  `condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn`,
  `condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn_perm`,
  `exists_genSurvivalFun_eq_survivalFun_and_not_condC1_of_not_isStrictlyMonotoneOn`.
- `\label{corollary_3}`: `condC1Star_iff_condC3Star_of_condC2Star`,
  `condC1Star_iff_condC4Star_of_condC2Star`,
  `tfae_condC1Star_condC3Star_condC4Star_of_condC2Star`, `exists_condC4Star_and_not_condC1Star`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal ENNReal

/-! ### 1. Conditional Maximum Family and Dual Infimum Formula on $\Psi_{\mathbf{x}}^*$ -/

section MaxOnPsiStarSet

variable {n : ℕ}

/-- Along any sorting permutation `σ` with `Monotone (x ∘ σ)`, the reduced complement upper-tail
collection `{(permUpperSet σ (k + 1))ᶜ | k ∈ psiStarSet μ x}` coincides with the canonical
collection `{(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x}`. -/
theorem setOf_compl_permUpperSet_psiStarSet_eq (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    {(permUpperSet σ (k + 1))ᶜ | k ∈ psiStarSet μ x} =
      {(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x} := by
  ext E
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rwa [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ
      (psiStarSet_subset_psiSet μ x hk)] at hE
  · rwa [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ
      (psiStarSet_subset_psiSet μ x hk)] at hE

/-- Dual complement-infimum representation of `μ.survivalFun x α` restricted to the reduced
sublevel collection `{(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x}`. -/
theorem survivalFun_eq_sInf_compl_psiStarSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0)
    (α : ℝ≥0) :
    μ.survivalFun x α =
      sInf {μ Eᶜ | E ∈ {F ∈ {(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x} |
        setMax F x ≤ α}} := by
  let S : Set ℝ≥0 :=
    {μ Eᶜ | E ∈ {F ∈ {(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x} | setMax F x ≤ α}}
  rcases mem_iUnion₂.mp (biUnion_psiStarSet_psiStarInterval μ x ▸ mem_univ α) with ⟨k₀, hk₀, hα⟩
  have hk₀_le : ordStat x k₀ ≤ α := by
    have hlo := (mem_psiStarInterval_iff.mp hα).1
    rwa [extOrdStat_of_le x (le_of_mem_psiStarSet hk₀), ENNReal.coe_le_coe] at hlo
  let F₀ : Set (Fin n) := (upperTailSet x (k₀ + 1))ᶜ
  have hF₀_max : setMax F₀ x ≤ α :=
    (setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiStarSet hk₀)).trans_le hk₀_le
  have hmem : μ F₀ᶜ ∈ S := ⟨F₀, ⟨⟨k₀, hk₀, rfl⟩, hF₀_max⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (le_csInf_iff' ⟨μ F₀ᶜ, hmem⟩).mpr ?_
    rintro _ ⟨E, ⟨_, hE_max⟩, rfl⟩
    exact μ.survivalFun_le_apply_compl_of_setMax_le hE_max
  · calc sInf S ≤ μ F₀ᶜ := csInf_le' hmem
      _ = μ (upperTailSet x (k₀ + 1)) := by rw [compl_compl]
      _ = μ.survivalFun x α :=
        (survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval hk₀ hα).symm

/-- Sorting-permutation variant of `survivalFun_eq_sInf_compl_psiStarSet` along any permutation
`σ` with `Monotone (x ∘ σ)`. -/
theorem survivalFun_eq_sInf_compl_psiStarSet_perm (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) (α : ℝ≥0) :
    μ.survivalFun x α =
      sInf {μ Eᶜ | E ∈ {F ∈ {(permUpperSet σ (k + 1))ᶜ | k ∈ psiStarSet μ x} |
        setMax F x ≤ α}} := by
  rw [setOf_compl_permUpperSet_psiStarSet_eq μ hσ]
  exact survivalFun_eq_sInf_compl_psiStarSet μ x α

/-- If a conditioning collection `ℰ` containing `∅` includes every reduced complement upper-tail
set `(upperTailSet x (k + 1))ᶜ` for `k ∈ psiStarSet μ x`, then the conditional-maximum generalized
survival function coincides identically with `μ.survivalFun x`. -/
theorem genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet {ℰ : Set (Set (Fin n))}
    (hempty : ∅ ∈ ℰ) {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0}
    (hℰ : {(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x} ⊆ ℰ) (α : ℝ≥0) :
    (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun μ x α = μ.survivalFun x α := by
  refine le_antisymm ?_ (CondAggregationFamily.survivalFun_le_genSurvivalFun_maxOn ℰ hempty μ x α)
  rcases mem_iUnion₂.mp (biUnion_psiStarSet_psiStarInterval μ x ▸ mem_univ α) with ⟨k, hk, hα⟩
  have hk_le : ordStat x k ≤ α := by
    have hlo := (mem_psiStarInterval_iff.mp hα).1
    rwa [extOrdStat_of_le x (le_of_mem_psiStarSet hk), ENNReal.coe_le_coe] at hlo
  have hmem : (upperTailSet x (k + 1))ᶜ ∈ ℰ := hℰ ⟨k, hk, rfl⟩
  have hop : (CondAggregationFamily.maxOn ℰ hempty).op (upperTailSet x (k + 1))ᶜ x ≤ α := by
    rw [CondAggregationFamily.maxOn_op,
      setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiStarSet hk)]
    exact hk_le
  calc (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun μ x α
      ≤ μ ((upperTailSet x (k + 1))ᶜ)ᶜ :=
        (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun_le_of_op_le μ hmem hop
    _ = μ (upperTailSet x (k + 1)) := by rw [compl_compl]
    _ = μ.survivalFun x α :=
        (survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval hk hα).symm

/-- Sorting-permutation variant of `genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet` when `ℰ`
contains `{(permUpperSet σ (k + 1))ᶜ | k ∈ psiStarSet μ x}` for `Monotone (x ∘ σ)`. -/
theorem genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet_perm {ℰ : Set (Set (Fin n))}
    (hempty : ∅ ∈ ℰ) {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) (hℰ : {(permUpperSet σ (k + 1))ᶜ | k ∈ psiStarSet μ x} ⊆ ℰ)
    (α : ℝ≥0) :
    (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [setOf_compl_permUpperSet_psiStarSet_eq μ hσ] at hℰ
  exact genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet hempty hℰ α

/-- `CondAggregationFamily.maxOn ℰ hempty` satisfies `condC1Star` whenever `ℰ` contains
`{(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x}`. -/
theorem condC1Star_maxOn_of_psiStarSet {ℰ : Set (Set (Fin n))} (hempty : ∅ ∈ ℰ)
    {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0}
    (hℰ : {(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x} ⊆ ℰ) :
    condC1Star (CondAggregationFamily.maxOn ℰ hempty) μ x := by
  rw [condC1Star_iff]
  intro k hk
  refine ⟨(upperTailSet x (k + 1))ᶜ, hℰ ⟨k, hk, rfl⟩, ?_, by rw [compl_compl]⟩
  rw [CondAggregationFamily.maxOn_op]
  exact setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiStarSet hk)

/-- `CondAggregationFamily.maxOn ℰ hempty` unconditionally satisfies `condC2Star` for every
conditioning collection `ℰ` containing `∅`, monotone set measure `μ`, and input vector `x`. -/
theorem condC2Star_maxOn (ℰ : Set (Set (Fin n))) (hempty : ∅ ∈ ℰ) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) :
    condC2Star (CondAggregationFamily.maxOn ℰ hempty) μ x := by
  rw [condC2Star_iff]
  intro k hk E _ hlt
  rw [CondAggregationFamily.maxOn_op] at hlt
  have hl_psi : psiBlockEnd μ x k ∈ psiSet x :=
    psiBlockEnd_mem_psiSet μ (psiStarSet_subset_psiSet μ x hk)
  have hsub := (coe_setMax_lt_extOrdStat_succ_iff_subset_compl_upperTailSet_succ hl_psi).mp hlt
  exact μ.apply_mono fun _ hi hiE ↦ hsub hiE hi

end MaxOnPsiStarSet

/-! ### 2. Pointwise Comparison Under Reduced Conditions `(C1*)`–`(C4*)` -/

section ReducedComparisonSummary

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0}

/-- Restriction of `condC1` from `psiSet x` to the reduced jump system `psiStarSet μ x`. -/
theorem condC1Star_of_condC1 (h : condC1 𝒜 μ x) : condC1Star 𝒜 μ x := by
  rw [condC1_iff] at h
  rw [condC1Star_iff]
  exact fun k hk ↦ h k (psiStarSet_subset_psiSet μ x hk)

/-- Restriction of `condC3` from `psiSet x` to the reduced jump system `psiStarSet μ x`. -/
theorem condC3Star_of_condC3 (h : condC3 𝒜 μ x) : condC3Star 𝒜 μ x := by
  rw [condC3_iff] at h
  rw [condC3Star_iff]
  exact fun k hk ↦ h k (psiStarSet_subset_psiSet μ x hk)

/-- Restriction of `condC4` from `psiSet x` to the reduced jump system `psiStarSet μ x`. -/
theorem condC4Star_of_condC4 (h : condC4 𝒜 μ x) : condC4Star 𝒜 μ x := by
  rw [condC4_iff] at h
  rw [condC4Star_iff]
  exact fun k hk ↦ h k (psiStarSet_subset_psiSet μ x hk)

/-- `condC1Star` implies `condC4Star` by weakening `𝒜.op G x = ordStat x k` to `≤`. -/
theorem condC4Star_of_condC1Star (h : condC1Star 𝒜 μ x) : condC4Star 𝒜 μ x := by
  rw [condC1Star_iff] at h
  rw [condC4Star_iff]
  intro k hk
  rcases h k hk with ⟨G, hG, hop, hmu⟩
  exact ⟨G, hG, hop.le, hmu⟩

/-- `condC4Star` implies `condC3Star` by weakening `μ Fᶜ = μ (upperTailSet x (k + 1))` to `≤`. -/
theorem condC3Star_of_condC4Star (h : condC4Star 𝒜 μ x) : condC3Star 𝒜 μ x := by
  rw [condC4Star_iff] at h
  rw [condC3Star_iff]
  intro k hk
  rcases h k hk with ⟨F, hF, hop, hmu⟩
  exact ⟨F, hF, hop, hmu.le⟩

/-- `condC1Star` implies `condC3Star`. -/
theorem condC3Star_of_condC1Star (h : condC1Star 𝒜 μ x) : condC3Star 𝒜 μ x :=
  condC3Star_of_condC4Star (condC4Star_of_condC1Star h)

/-- Reduced condition `condC3Star 𝒜 μ x` holds if and only if `𝒜.genSurvivalFun μ x` is pointwise
bounded above by `μ.survivalFun x` on `ℝ≥0`. -/
theorem condC3Star_iff_genSurvivalFun_le_survivalFun :
    condC3Star 𝒜 μ x ↔ ∀ α, 𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α := by
  rw [condC3Star_iff]
  refine ⟨fun hC3 α ↦ ?_, fun hle k hk ↦ ?_⟩
  · rcases mem_iUnion₂.mp (biUnion_psiStarSet_psiStarInterval μ x ▸ mem_univ α) with ⟨k, hk, hα⟩
    have hk_le : ordStat x k ≤ α := by
      have hlo := (mem_psiStarInterval_iff.mp hα).1
      rwa [extOrdStat_of_le x (le_of_mem_psiStarSet hk), ENNReal.coe_le_coe] at hlo
    rcases hC3 k hk with ⟨F, hF, hop, hmu⟩
    calc 𝒜.genSurvivalFun μ x α ≤ μ Fᶜ := 𝒜.genSurvivalFun_le_of_op_le μ hF (hop.trans hk_le)
      _ ≤ μ (upperTailSet x (k + 1)) := hmu
      _ = μ.survivalFun x α :=
        (survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval hk hα).symm
  · have hbound : 𝒜.genSurvivalFun μ x (ordStat x k) ≤ μ (upperTailSet x (k + 1)) :=
      (hle (ordStat x k)).trans_eq (survivalFun_ordStat_of_mem_psiStarSet hk)
    exact CondAggregationFamily.genSurvivalFun_le_iff.mp hbound

/-- Under `condC1Star 𝒜 μ x`, `𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α` holds for every
threshold `α : ℝ≥0`. -/
theorem genSurvivalFun_le_survivalFun_of_condC1Star (hC1 : condC1Star 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α :=
  condC3Star_iff_genSurvivalFun_le_survivalFun.mp (condC3Star_of_condC1Star hC1) α

/-- Reduced condition `condC2Star 𝒜 μ x` holds if and only if `μ.survivalFun x` is pointwise
bounded above by `𝒜.genSurvivalFun μ x` on `ℝ≥0`. -/
theorem condC2Star_iff_survivalFun_le_genSurvivalFun :
    condC2Star 𝒜 μ x ↔ ∀ α, μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α := by
  rw [condC2Star_iff]
  refine ⟨fun hC2 α ↦ ?_, fun hle k hk E hE hlt ↦ ?_⟩
  · rcases mem_iUnion₂.mp (biUnion_psiStarSet_psiStarInterval μ x ▸ mem_univ α) with ⟨k, hk, hα⟩
    rw [survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval hk hα,
      ← apply_upperTailSet_psiBlockEnd μ x k]
    refine CondAggregationFamily.le_genSurvivalFun_iff.mpr fun E hE hop ↦ ?_
    have hop_lt : (𝒜.op E x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) :=
      (ENNReal.coe_le_coe.mpr hop).trans_lt (mem_psiStarInterval_iff.mp hα).2
    exact hC2 k hk E hE hop_lt
  · let α : ℝ≥0 := max (ordStat x k) (𝒜.op E x)
    have hα_lo : extOrdStat x k ≤ (α : ℝ≥0∞) := by
      rw [extOrdStat_of_le x (le_of_mem_psiStarSet hk), ENNReal.coe_le_coe]
      exact le_max_left _ _
    have hα_hi : (α : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) := by
      dsimp only [α]
      rcases max_choice (ordStat x k) (𝒜.op E x) with hmax | hmax <;> rw [hmax]
      · exact (mem_psiStarInterval_iff.mp (ordStat_mem_psiStarInterval_of_mem_psiStarSet hk)).2
      · exact hlt
    have hα_mem : α ∈ psiStarInterval μ x k := mem_psiStarInterval_iff.mpr ⟨hα_lo, hα_hi⟩
    calc μ (upperTailSet x (psiBlockEnd μ x k + 1))
        = μ (upperTailSet x (k + 1)) := apply_upperTailSet_psiBlockEnd μ x k
      _ = μ.survivalFun x α :=
          (survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval hk hα_mem).symm
      _ ≤ 𝒜.genSurvivalFun μ x α := hle α
      _ ≤ μ Eᶜ := 𝒜.genSurvivalFun_le_of_op_le μ hE (le_max_right _ _)

/-- Under `condC1Star 𝒜 μ x` and `condC2Star 𝒜 μ x`, the generalized survival function
`𝒜.genSurvivalFun μ x` coincides identically with `μ.survivalFun x`. -/
theorem genSurvivalFun_eq_survivalFun_of_condC1Star_of_condC2Star (hC1 : condC1Star 𝒜 μ x)
    (hC2 : condC2Star 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α = μ.survivalFun x α :=
  le_antisymm (genSurvivalFun_le_survivalFun_of_condC1Star hC1 α)
    (condC2Star_iff_survivalFun_le_genSurvivalFun.mp hC2 α)

/-- `condC2Star 𝒜 μ x` and `condC3Star 𝒜 μ x` jointly hold if and only if `𝒜.genSurvivalFun μ x`
coincides pointwise with `μ.survivalFun x`. -/
theorem condC2Star_and_condC3Star_iff_genSurvivalFun_eq_survivalFun :
    (condC2Star 𝒜 μ x ∧ condC3Star 𝒜 μ x) ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [condC2Star_iff_survivalFun_le_genSurvivalFun, condC3Star_iff_genSurvivalFun_le_survivalFun]
  exact ⟨fun ⟨h₂, h₃⟩ α ↦ le_antisymm (h₃ α) (h₂ α), fun h ↦ ⟨fun α ↦ (h α).ge, fun α ↦ (h α).le⟩⟩

/-- Under `condC2Star 𝒜 μ x`, the upper-bound condition `condC3Star 𝒜 μ x` is equivalent to the
exact-measure condition `condC4Star 𝒜 μ x`. -/
theorem condC3Star_iff_condC4Star_of_condC2Star (hC2 : condC2Star 𝒜 μ x) :
    condC3Star 𝒜 μ x ↔ condC4Star 𝒜 μ x := by
  refine ⟨fun hC3 ↦ ?_, condC3Star_of_condC4Star⟩
  rw [condC2Star_iff] at hC2
  rw [condC3Star_iff] at hC3
  rw [condC4Star_iff]
  intro k hk
  rcases hC3 k hk with ⟨F, hF, hop, hmu_le⟩
  have hord_lt : (ordStat x k : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) :=
    (mem_psiStarInterval_iff.mp (ordStat_mem_psiStarInterval_of_mem_psiStarSet hk)).2
  have hop_lt : (𝒜.op F x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) :=
    (ENNReal.coe_le_coe.mpr hop).trans_lt hord_lt
  have hmu_ge : μ (upperTailSet x (k + 1)) ≤ μ Fᶜ := by
    rw [← apply_upperTailSet_psiBlockEnd μ x k]
    exact hC2 k hk F hF hop_lt
  exact ⟨F, hF, hop, le_antisymm hmu_le hmu_ge⟩

/-- `condC2Star 𝒜 μ x` and `condC4Star 𝒜 μ x` jointly hold if and only if `𝒜.genSurvivalFun μ x`
coincides pointwise with `μ.survivalFun x`. -/
theorem condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun :
    (condC2Star 𝒜 μ x ∧ condC4Star 𝒜 μ x) ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [← condC2Star_and_condC3Star_iff_genSurvivalFun_eq_survivalFun]
  exact and_congr_right fun hC2 ↦ (condC3Star_iff_condC4Star_of_condC2Star hC2).symm

/-- Unconditional equivalence between the full jump-system lower-bound condition `condC2 𝒜 μ x`
and the measure-reduced condition `condC2Star 𝒜 μ x`. -/
theorem condC2_iff_condC2Star : condC2 𝒜 μ x ↔ condC2Star 𝒜 μ x := by
  rw [condC2_iff, condC2Star_iff]
  refine ⟨fun hC2 k hk E hE hlt ↦ ?_, fun hC2Star k hk E hE hlt ↦ ?_⟩
  · exact hC2 (psiBlockEnd μ x k) (psiBlockEnd_mem_psiSet μ (psiStarSet_subset_psiSet μ x hk))
      E hE hlt
  · let j := psiBlockStart μ x k
    have hj_star : j ∈ psiStarSet μ x := psiBlockStart_mem_psiStarSet μ hk
    have hkl : k ≤ psiBlockEnd μ x j := le_psiBlockEnd_psiBlockStart μ hk
    have hlt_end : (𝒜.op E x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x j + 1) :=
      hlt.trans_le (extOrdStat_mono x (Nat.add_le_add_right hkl 1))
    have hge := hC2Star j hj_star E hE hlt_end
    rwa [psiBlockEnd_psiBlockStart, apply_upperTailSet_psiBlockEnd] at hge

end ReducedComparisonSummary

/-! ### 3. Necessary and Sufficient Equality Characterizations via `(C1*)` and `(C2*)` -/

section Indistinguishability

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0}

/-- Necessary and sufficient characterization of survival-function indistinguishability without
strict monotonicity of `μ`: `condC1Star 𝒜 μ x` and `condC2Star 𝒜 μ x` hold if and only if
`𝒜.genSurvivalFun μ x α = μ.survivalFun x α` for all `α : ℝ≥0`. -/
theorem condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun :
    (condC1Star 𝒜 μ x ∧ condC2Star 𝒜 μ x) ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  refine ⟨fun ⟨hC1, hC2⟩ ↦ genSurvivalFun_eq_survivalFun_of_condC1Star_of_condC2Star hC1 hC2,
    fun heq ↦ ?_⟩
  rcases condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun.mpr heq with ⟨hC2, hC4⟩
  refine ⟨?_, hC2⟩
  rw [condC2Star_iff] at hC2
  rw [condC4Star_iff] at hC4
  rw [condC1Star_iff]
  intro k hk
  rcases hC4 k hk with ⟨F, hF, hF_le, hF_mu⟩
  refine ⟨F, hF, ?_, hF_mu⟩
  rcases eq_or_ne k ((psiStarSet μ x).min' (psiStarSet_nonempty μ x)) with rfl | hne
  · rw [ordStat_min'_psiStarSet_eq_zero] at hF_le ⊢
    exact nonpos_iff_eq_zero.mp hF_le
  · rcases exists_lt_mem_psiStarSet_ordStat_eq hk hne with
      ⟨r, hr_star, _, _, _, hext_eq, hmu_lt⟩
    refine le_antisymm hF_le ?_
    by_contra hlt_op
    have hop_lt_ext : (𝒜.op F x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x r + 1) := by
      rw [← hext_eq, extOrdStat_of_le x (le_of_mem_psiStarSet hk), ENNReal.coe_lt_coe]
      exact not_le.mp hlt_op
    have hmu_ge : μ (upperTailSet x (psiBlockEnd μ x r + 1)) ≤ μ (upperTailSet x (k + 1)) :=
      hF_mu ▸ hC2 r hr_star F hF hop_lt_ext
    exact not_lt_of_ge hmu_ge hmu_lt

/-- Mixed characterization: `condC1Star 𝒜 μ x` and `condC2 𝒜 μ x` hold if and only if
`𝒜.genSurvivalFun μ x` coincides pointwise with `μ.survivalFun x`. -/
theorem condC1Star_and_condC2_iff_genSurvivalFun_eq_survivalFun :
    (condC1Star 𝒜 μ x ∧ condC2 𝒜 μ x) ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [condC2_iff_condC2Star, condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun]

/-- Along any sorting permutation `σ` with `Monotone (x ∘ σ)`, the upper-tail family
`{permUpperSet σ (k + 1) | k ∈ psiSet x}` coincides with
`{upperTailSet x (k + 1) | k ∈ psiSet x}`. -/
theorem setOf_permUpperSet_psiSet_eq {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) :
    {permUpperSet σ (k + 1) | k ∈ psiSet x} = {upperTailSet x (k + 1) | k ∈ psiSet x} := by
  ext E
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rwa [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk] at hE
  · rwa [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk] at hE

/-- When `μ` is strictly monotone on `{upperTailSet x (k + 1) | k ∈ psiSet x}`, `condC1 𝒜 μ x` is
equivalent to `condC1Star 𝒜 μ x`. -/
theorem condC1_iff_condC1Star_of_isStrictlyMonotoneOn
    (hμ : μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x}) :
    condC1 𝒜 μ x ↔ condC1Star 𝒜 μ x := by
  rw [condC1_iff, condC1Star_iff, psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn hμ]

/-- When `μ` is strictly monotone on `{upperTailSet x (k + 1) | k ∈ psiSet x}`, `condC3 𝒜 μ x` is
equivalent to `condC3Star 𝒜 μ x`. -/
theorem condC3_iff_condC3Star_of_isStrictlyMonotoneOn
    (hμ : μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x}) :
    condC3 𝒜 μ x ↔ condC3Star 𝒜 μ x := by
  rw [condC3_iff, condC3Star_iff, psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn hμ]

/-- When `μ` is strictly monotone on `{upperTailSet x (k + 1) | k ∈ psiSet x}`, `condC4 𝒜 μ x` is
equivalent to `condC4Star 𝒜 μ x`. -/
theorem condC4_iff_condC4Star_of_isStrictlyMonotoneOn
    (hμ : μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x}) :
    condC4 𝒜 μ x ↔ condC4Star 𝒜 μ x := by
  rw [condC4_iff, condC4Star_iff, psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn hμ]

/-- Under strict monotonicity of `μ` on `{upperTailSet x (k + 1) | k ∈ psiSet x}`, `condC1 𝒜 μ x`
and `condC2 𝒜 μ x` jointly hold if and only if `𝒜.genSurvivalFun μ x` coincides pointwise with
`μ.survivalFun x`. -/
theorem condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn
    (hμ : μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x}) :
    (condC1 𝒜 μ x ∧ condC2 𝒜 μ x) ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [condC1_iff_condC1Star_of_isStrictlyMonotoneOn hμ, condC2_iff_condC2Star,
    condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun]

/-- Sorting-permutation variant of
`condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn` assuming `μ` is
strictly monotone on `{permUpperSet σ (k + 1) | k ∈ psiSet x}` for `Monotone (x ∘ σ)`. -/
theorem condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn_perm
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ))
    (hμ : μ.IsStrictlyMonotoneOn {permUpperSet σ (k + 1) | k ∈ psiSet x}) :
    (condC1 𝒜 μ x ∧ condC2 𝒜 μ x) ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [setOf_permUpperSet_psiSet_eq hσ] at hμ
  exact condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn hμ

/-- Sharpness of strict monotonicity in
`condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn`: on `Fin 3`,
`example38Measure` and `example38Vec` admit an FCA whose generalized survival function coincides
everywhere with `example38Measure.survivalFun example38Vec` while `condC1` fails. -/
theorem exists_genSurvivalFun_eq_survivalFun_and_not_condC1_of_not_isStrictlyMonotoneOn :
    ∃ (𝒜 : CondAggregationFamily (Fin 3)),
      ¬ example38Measure.IsStrictlyMonotoneOn
          {upperTailSet example38Vec (k + 1) | k ∈ psiSet example38Vec} ∧
        (∀ α, 𝒜.genSurvivalFun example38Measure example38Vec α =
          example38Measure.survivalFun example38Vec α) ∧
        condC1Star 𝒜 example38Measure example38Vec ∧
        condC2 𝒜 example38Measure example38Vec ∧
        ¬ condC1 𝒜 example38Measure example38Vec := by
  let μ := example38Measure
  let x := example38Vec
  let ℰ : Set (Set (Fin 3)) := {(upperTailSet x (k + 1))ᶜ | k ∈ psiStarSet μ x}
  have hempty : ∅ ∈ ℰ := ⟨0, by rw [psiStarSet_example38]; simp,
    by rw [upperTailSet_one, compl_univ]⟩
  let 𝒜 := CondAggregationFamily.maxOn ℰ hempty
  have hnot_strict : ¬ μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x} := by
    intro hstrict
    have heq := psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn hstrict
    have h2 : 2 ∈ psiStarSet μ x := heq ▸ (by rw [psiSet_example38Vec]; simp : 2 ∈ psiSet x)
    rw [psiStarSet_example38] at h2
    simp at h2
  have hsurv : ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α :=
    genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet hempty Subset.rfl
  have hnot_c1 : ¬ condC1 𝒜 μ x := by
    rw [condC1_iff]
    intro hc1
    have h2_psi : 2 ∈ psiSet x := by rw [psiSet_example38Vec]; simp
    rcases hc1 2 h2_psi with ⟨G, ⟨k, hk_star, rfl⟩, hG_op, _⟩
    rw [CondAggregationFamily.maxOn_op,
      setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiStarSet hk_star)] at hG_op
    have hk_eq : k = 2 :=
      injOn_ordStat_psiSet x (psiStarSet_subset_psiSet μ x hk_star) h2_psi hG_op
    rw [hk_eq, psiStarSet_example38] at hk_star
    simp at hk_star
  exact ⟨𝒜, hnot_strict, hsurv, condC1Star_maxOn_of_psiStarSet hempty Subset.rfl,
    condC2_iff_condC2Star.mpr (condC2Star_maxOn ℰ hempty μ x), hnot_c1⟩

end Indistinguishability

/-! ### 4. Equivalence of `(C1*)`, `(C3*)`, and `(C4*)` Under `(C2*)` -/

section ReducedConditionEquivalences

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0}

/-- Under `condC2Star 𝒜 μ x`, `condC1Star 𝒜 μ x` is equivalent to `condC4Star 𝒜 μ x`. -/
theorem condC1Star_iff_condC4Star_of_condC2Star (hC2 : condC2Star 𝒜 μ x) :
    condC1Star 𝒜 μ x ↔ condC4Star 𝒜 μ x := by
  refine ⟨condC4Star_of_condC1Star, fun hC4 ↦ ?_⟩
  exact (condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun.mpr
    (condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun.mp ⟨hC2, hC4⟩)).1

/-- Under `condC2Star 𝒜 μ x`, `condC1Star 𝒜 μ x` is equivalent to `condC3Star 𝒜 μ x`. -/
theorem condC1Star_iff_condC3Star_of_condC2Star (hC2 : condC2Star 𝒜 μ x) :
    condC1Star 𝒜 μ x ↔ condC3Star 𝒜 μ x :=
  (condC1Star_iff_condC4Star_of_condC2Star hC2).trans
    (condC3Star_iff_condC4Star_of_condC2Star hC2).symm

/-- Under `condC2Star 𝒜 μ x`, the three reduced conditions `condC1Star 𝒜 μ x`, `condC3Star 𝒜 μ x`,
and `condC4Star 𝒜 μ x` are pairwise equivalent. -/
theorem tfae_condC1Star_condC3Star_condC4Star_of_condC2Star (hC2 : condC2Star 𝒜 μ x) :
    List.TFAE [condC1Star 𝒜 μ x, condC3Star 𝒜 μ x, condC4Star 𝒜 μ x] := by
  refine List.tfae_of_forall (b := condC1Star 𝒜 μ x) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (condC1Star_iff_condC3Star_of_condC2Star hC2).symm
  · exact (condC1Star_iff_condC4Star_of_condC2Star hC2).symm

/-- Sharpness of `condC2Star` in `tfae_condC1Star_condC3Star_condC4Star_of_condC2Star`: without
`condC2Star`, `condC4Star` and `condC3Star` can both hold while `condC1Star` fails. -/
theorem exists_condC4Star_and_not_condC1Star :
    ∃ (𝒜 : CondAggregationFamily (Fin 1)) (μ : MonotoneMeasure (Fin 1)) (x : Fin 1 → ℝ≥0),
      condC4Star 𝒜 μ x ∧ condC3Star 𝒜 μ x ∧ ¬ condC1Star 𝒜 μ x := by
  let 𝒜 : CondAggregationFamily (Fin 1) := CondAggregationFamily.essSup 0
  let μ : MonotoneMeasure (Fin 1) := MonotoneMeasure.counting (Fin 1)
  let x : Fin 1 → ℝ≥0 := ![1]
  have hop_zero : ∀ E : Set (Fin 1), 𝒜.op E x = 0 := fun E ↦ by
    rw [CondAggregationFamily.essSup_op]
    exact le_antisymm
      (MonotoneMeasure.essSup_le_iff.mpr (MonotoneMeasure.mem_nullSets_iff.mpr fun _ ↦ rfl))
      zero_le
  have hord1 : ordStat x 1 = 1 := by
    rw [ordStat_succ_of_lt x Nat.zero_lt_one,
      Subsingleton.elim (Tuple.sort x ⟨0, Nat.zero_lt_one⟩) 0]
    rfl
  have hpsi : psiSet x = {0, 1} := by
    ext k
    rw [mem_psiSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases k with _ | _ | k
    · simp [hord1]
    · simp
    · omega
  have hstar1 : 1 ∈ psiStarSet μ x := by
    rw [mem_psiStarSet_iff, hpsi]
    refine ⟨by simp, fun j hj hjk ↦ ?_⟩
    have hj0 : j = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    subst hj0
    rw [upperTailSet_succ_self, μ.apply_empty, upperTailSet_one]
    exact MonotoneMeasure.isPositive_iff.mp (MonotoneMeasure.isPositive_counting (Fin 1))
  have hC4 : condC4Star 𝒜 μ x := by
    rw [condC4Star_iff]
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by
      have hk_psi := psiStarSet_subset_psiSet μ x hk
      rw [hpsi] at hk_psi
      simpa using hk_psi
    rcases hk_cases with rfl | rfl
    · refine ⟨∅, by simp [𝒜], by simp [hop_zero], ?_⟩
      rw [compl_empty, upperTailSet_one]
    · refine ⟨Set.univ, by simp [𝒜], by simp [hop_zero], ?_⟩
      rw [compl_univ, upperTailSet_succ_self]
  have hnotC1 : ¬ condC1Star 𝒜 μ x := by
    rw [condC1Star_iff]
    intro hC1
    rcases hC1 1 hstar1 with ⟨G, _, hG_op, _⟩
    rw [hop_zero G, hord1] at hG_op
    exact zero_ne_one hG_op
  exact ⟨𝒜, μ, x, hC4, condC3Star_of_condC4Star hC4, hnotC1⟩

end ReducedConditionEquivalences

end Papers.arxiv_2103_05627
