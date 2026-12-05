module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Groß, "A Note On The Randomized
   Kaczmarz Method With A Partially Weighted Selection Step", arXiv:2105.14583,
   https://arxiv.org/abs/2105.14583. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14583.Algorithms

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Partially Weighted Randomized Kaczmarz, Residual Bounds, and Trajectory Reduction

This module formalizes Section 3 (``) and concrete non-vacuity and sharpness
witnesses for Jürgen Groß,
*A Note On The Randomized Kaczmarz Method With A Partially Weighted Selection Step*
(`arXiv:2105.14583`):

1. **Algorithm 3 (``): Partially Weighted Selection Step (`partiallyWeightedStepAux`,
   `partiallyWeightedStepPMF`, `partiallyWeightedSelectPMF`, `alg3IteratePMF`)**: models the
   without-replacement candidate-competitor residual comparison scheme on `U = {1, ..., m}`,
   tracking both the selected row index `i` and the random number `c` of residual evaluations.
2. **Residual-evaluation count bounds (`partiallyWeightedStepPMF_evalCount_bounds`,
   `counterexample_partiallyWeighted_evalCount_one`)**: proves that for `m ≥ 2`, every realization
   in the support of Algorithm 3's selection step evaluates at least `2` and at most `m` residuals
   (`2 ≤ c ∧ c ≤ m`), and provides a `1 × 1` counterexample showing `c = 1` when `m = n = 1`.
3. **Two-residuals variant & classical RK reduction (`twoResidualsSelectPMF`,
   `classicalRKSelectPMF`, `classicalRKSelectPMF_apply_eq_strohmer_vershynin`)**: formalizes the
   two-residual comparison variant and verifies that skipping steps 2.2–2.3 recovers classical
   randomized Kaczmarz (`1 / m = ‖a_i‖_2^2 / ‖A‖_F^2`) for standardized matrices.
4. **Zero probability of consecutive row repetition across Algorithms 1, 2, and 3
   (`alg1_no_repeat_row_of_ne_sol`, `alg2_no_repeat_row_of_ne_sol`,
   `alg3_no_repeat_row_of_ne_sol`, `counterexample_alg1_repeat_row_at_zero`)**: proves Remark
   (Section 3) that once row `i` is selected at step `k`, `r_{k+1}(i) = 0`, so as long as
   `x_{k+1} ≠ x` (`rank A = n`), row `i` cannot be selected at step `k + 1` by Algorithm 1
   (`p > 0`), Algorithm 2, or Algorithm 3, with a `2 × 2` sharpness counterexample at `p = 0`.
5. **Trajectory reduction to classical randomized Kaczmarz
   (`subset_support_partiallyWeightedSelectPMF`,
   `mem_support_alg3IteratePMF_imp_classicalRKIteratePMF`,
   `mem_support_alg3IteratePMF_iff_exists_trajectory`)**: formalizes the Section 3 convergence
   argument that every iterate and trajectory reachable under Algorithm 3 is reachable under
   classical randomized Kaczmarz because `{1, ..., m}` is available at every iteration.
6. **Row standardization & concrete non-vacuity witnesses (`standardizeRows`,
   `isStandardized_standardizeRows`, `witnessComplexMatrix`, `witnessComplex_joint_sanity`)**:
   constructs the row-standardization operator from Section 4.1 and verifies all hypotheses jointly
   on a non-degenerate `2 × 2` complex linear system.

## Main declarations

- `uniformFinsetPMF`, `partiallyWeightedStepAux`, `partiallyWeightedStepPMF`,
  `partiallyWeightedSelectPMF`, `alg3IteratePMF`, `classicalRKIteratePMF`.
- `partiallyWeightedStepPMF_evalCount_bounds`, `counterexample_partiallyWeighted_evalCount_one`,
  `twoResidualsSelectPMF`, `classicalRKSelectPMF`,
  `classicalRKSelectPMF_apply_eq_strohmer_vershynin`.
- `alg1_no_repeat_row_of_ne_sol`, `alg2_no_repeat_row_of_ne_sol`,
  `alg3_no_repeat_row_of_ne_sol`, `counterexample_alg1_repeat_row_at_zero`.
- `subset_support_partiallyWeightedSelectPMF`,
  `mem_support_alg3IteratePMF_imp_classicalRKIteratePMF`,
  `mem_support_alg3IteratePMF_iff_exists_trajectory`.
- `standardizeRows`, `isStandardized_standardizeRows`, `witnessComplexMatrix`,
  `witnessComplex_joint_sanity`.

## Source correspondence

- `Kaczmarz.tex` (`arXiv:2105.14583`):
  - Section 3 (``), Algorithm 3 (``): `partiallyWeightedStepAux`,
    `partiallyWeightedStepPMF`, `partiallyWeightedSelectPMF`, `alg3IteratePMF`.
  - Section 3 (``), residual evaluation bounds `2 ≤ #residuals ≤ m`:
    `partiallyWeightedStepPMF_evalCount_bounds`, `counterexample_partiallyWeighted_evalCount_one`.
  - Section 3 (``), two-residuals variant & classical RK reduction:
    `twoResidualsSelectPMF`, `classicalRKSelectPMF`,
    `classicalRKSelectPMF_apply_eq_strohmer_vershynin`.
  - Section 3 (``), Remark on consecutive row non-repetition:
    `alg1_no_repeat_row_of_ne_sol`, `alg2_no_repeat_row_of_ne_sol`,
    `alg3_no_repeat_row_of_ne_sol`, `counterexample_alg1_repeat_row_at_zero`.
  - Section 3 (``), trajectory convergence reduction:
    `subset_support_partiallyWeightedSelectPMF`,
    `mem_support_alg3IteratePMF_imp_classicalRKIteratePMF`,
    `mem_support_alg3IteratePMF_iff_exists_trajectory`.
  - Section 4 (``), row standardization and concrete full-rank standardized
    witnesses: `standardizeRows`, `isStandardized_standardizeRows`, `witnessComplexMatrix`,
    `witnessComplex_joint_sanity`.

## Formalization Notes

- Section 3 (``): the claim that Algorithm 3 requires at least `2` residuals per
  iteration fails at the boundary `m = n = 1` (`c = 1`, witnessed by
  `counterexample_partiallyWeighted_evalCount_one`), so `partiallyWeightedStepPMF_evalCount_bounds`
  explicitly assumes `2 ≤ m`.
- Section 3 (``), Remark: consecutive row non-repetition for Algorithm 1 requires
  `0 < p` (failing at `p = 0` where all weights equal `1`, witnessed by
  `counterexample_alg1_repeat_row_at_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2105_14583

open scoped InnerProductSpace ENNReal

section UniformFinset

/-- Uniform probability mass function on a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
          (ENNReal.natCast_ne_top _)])
    (fun a ha ↦ by simp [ha])

/-- Support characterization for `uniformFinsetPMF`. -/
theorem mem_support_uniformFinsetPMF_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [uniformFinsetPMF, PMF.mem_support_ofFinset_iff]
  constructor
  · exact fun h ↦ h.1
  · intro ha
    refine ⟨ha, ?_⟩
    simp [ha, ENNReal.natCast_ne_top s.card]

/-- Vanishing characterization for `uniformFinsetPMF`. -/
@[simp]
theorem uniformFinsetPMF_apply_eq_zero_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = 0 ↔ a ∉ s := by
  rw [PMF.apply_eq_zero_iff, mem_support_uniformFinsetPMF_iff]

/-- Evaluation of `uniformFinsetPMF` on elements of `s`. -/
theorem uniformFinsetPMF_apply_of_mem {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    uniformFinsetPMF s hs a = ((s.card : ℝ≥0∞))⁻¹ := by
  simp [uniformFinsetPMF, ha]

end UniformFinset

section PartiallyWeightedAlgorithm

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Recursive candidate-competitor selection step (Steps 2.1–2.3 of Algorithm 3)
given residual magnitudes `s : Fin m → ℝ`, remaining candidate pool `U : Finset (Fin m)`, and
current candidate `i₁ : Fin m`. Returns the joint distribution `(selectedIndex, residualEvals)`. -/
noncomputable def partiallyWeightedStepAux (s : Fin m → ℝ) (U : Finset (Fin m)) (i₁ : Fin m) :
    PMF (Fin m × ℕ) :=
  let U' := U.erase i₁
  if hU' : U'.Nonempty then
    (uniformFinsetPMF U' hU').bind fun i₂ ↦
      if hi₂ : i₂ ∈ U' then
        if s i₁ > s i₂ then
          PMF.pure (i₁, 2)
        else
          (partiallyWeightedStepAux s U' i₂).map fun p ↦ (p.1, p.2 + 1)
      else
        PMF.pure (i₁, 2)
  else
    PMF.pure (i₁, 1)
termination_by (U.erase i₁).card
decreasing_by
  exact Finset.card_erase_lt_of_mem hi₂

/-- Joint distribution `(selectedRow, residualEvalCount)` of Step 2 in Algorithm 3
starting from `U = Finset.univ`. -/
noncomputable def partiallyWeightedStepPMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m × ℕ) :=
  let s : Fin m → ℝ := fun j ↦ ‖residualEntry A b x_k j‖
  (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
    partiallyWeightedStepAux s Finset.univ i₁

/-- Definitional formula for `partiallyWeightedStepPMF`. -/
theorem partiallyWeightedStepPMF_def [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    partiallyWeightedStepPMF A b x_k =
      (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
        partiallyWeightedStepAux (fun j ↦ ‖residualEntry A b x_k j‖) Finset.univ i₁ :=
  rfl

/-- Marginal row-selection distribution of Step 2 in Algorithm 3. -/
noncomputable def partiallyWeightedSelectPMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m) :=
  (partiallyWeightedStepPMF A b x_k).map Prod.fst

/-- Definitional formula for `partiallyWeightedSelectPMF`. -/
theorem partiallyWeightedSelectPMF_def [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    partiallyWeightedSelectPMF A b x_k = (partiallyWeightedStepPMF A b x_k).map Prod.fst :=
  rfl

/-- Multi-step `PMF` evolution of Algorithm 3 starting from `x₀`. -/
noncomputable def alg3IteratePMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → PMF (EuclideanSpace 𝕜 (Fin n))
  | 0 => PMF.pure x₀
  | k + 1 =>
    (alg3IteratePMF A b x₀ k).bind fun x_k ↦
      (partiallyWeightedSelectPMF A b x_k).map (kaczmarzStepStd A b x_k)

/-- Zero-step evaluation of `alg3IteratePMF`. -/
@[simp, grind =]
theorem alg3IteratePMF_zero [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    alg3IteratePMF A b x₀ 0 = PMF.pure x₀ :=
  rfl

/-- Successor step of `alg3IteratePMF`. -/
@[simp, grind =]
theorem alg3IteratePMF_succ [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    alg3IteratePMF A b x₀ (k + 1) =
      (alg3IteratePMF A b x₀ k).bind fun x_k ↦
        (partiallyWeightedSelectPMF A b x_k).map (kaczmarzStepStd A b x_k) :=
  rfl

/-- Classical randomized Kaczmarz row selection (skipping Steps 2.2 and 2.3 in Algorithm 3):
uniform distribution on `{1, ..., m}`. -/
noncomputable def classicalRKSelectPMF (m : ℕ) [NeZero m] : PMF (Fin m) :=
  uniformFinPMF (Fin m)

/-- Definitional formula for `classicalRKSelectPMF`. -/
theorem classicalRKSelectPMF_def (m : ℕ) [NeZero m] :
    classicalRKSelectPMF m = uniformFinPMF (Fin m) :=
  rfl

/-- Multi-step `PMF` evolution of classical randomized Kaczmarz for standardized `A`. -/
noncomputable def classicalRKIteratePMF [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → PMF (EuclideanSpace 𝕜 (Fin n))
  | 0 => PMF.pure x₀
  | k + 1 =>
    (classicalRKIteratePMF A b x₀ k).bind fun x_k ↦
      (classicalRKSelectPMF m).map (kaczmarzStepStd A b x_k)

/-- Zero-step evaluation of `classicalRKIteratePMF`. -/
@[simp, grind =]
theorem classicalRKIteratePMF_zero [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    classicalRKIteratePMF A b x₀ 0 = PMF.pure x₀ :=
  rfl

/-- Successor step of `classicalRKIteratePMF`. -/
@[simp, grind =]
theorem classicalRKIteratePMF_succ [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    classicalRKIteratePMF A b x₀ (k + 1) =
      (classicalRKIteratePMF A b x₀ k).bind fun x_k ↦
        (classicalRKSelectPMF m).map (kaczmarzStepStd A b x_k) :=
  rfl

/-- Structural bounds on the residual evaluation count `c` in `partiallyWeightedStepAux`:
`1 ≤ c ≤ (U.erase i₁).card + 1`, and `2 ≤ c` whenever `(U.erase i₁).Nonempty`. -/
theorem partiallyWeightedStepAux_count_bounds (s : Fin m → ℝ) :
    ∀ (k : ℕ) (U : Finset (Fin m)) (i₁ : Fin m),
      (U.erase i₁).card = k →
      ∀ (i : Fin m) (c : ℕ),
        (i, c) ∈ (partiallyWeightedStepAux s U i₁).support →
        1 ≤ c ∧ c ≤ (U.erase i₁).card + 1 ∧ ((U.erase i₁).Nonempty → 2 ≤ c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U i₁ hk i c hmem
    unfold partiallyWeightedStepAux at hmem
    dsimp only at hmem
    split_ifs at hmem with hU'
    · rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨i₂, hi₂_supp, hmem₂⟩ := hmem
      have hi₂ : i₂ ∈ U.erase i₁ := (mem_support_uniformFinsetPMF_iff _ hU' i₂).mp hi₂_supp
      rw [dite_eq_left_of_eq_true (eq_true hi₂)] at hmem₂
      split_ifs at hmem₂ with hgt
      · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem₂
        rcases hmem₂ with ⟨rfl, rfl⟩
        exact ⟨by omega, by have := hU'.card_pos; omega, fun _ ↦ le_rfl⟩
      · rw [PMF.mem_support_map_iff] at hmem₂
        obtain ⟨⟨i', c'⟩, hmem', hp_eq⟩ := hmem₂
        rw [Prod.mk.injEq] at hp_eq
        rcases hp_eq with ⟨rfl, rfl⟩
        have hlt : ((U.erase i₁).erase i₂).card < k := hk ▸ Finset.card_erase_lt_of_mem hi₂
        obtain ⟨hc₁, hc₂, _⟩ := ih _ hlt (U.erase i₁) i₂ rfl i' c' hmem'
        have herase_card : ((U.erase i₁).erase i₂).card + 1 = (U.erase i₁).card :=
          Finset.card_erase_add_one hi₂
        exact ⟨by omega, by omega, fun _ ↦ by omega⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, fun hne ↦ (hU' hne).elim⟩

/-- Section 3 residual evaluation count bounds for Algorithm 3: when `2 ≤ m`, every realization
`(i, c)` of Step 2 evaluates at least `2` and at most `m` residuals (`2 ≤ c ∧ c ≤ m`). -/
theorem partiallyWeightedStepPMF_evalCount_bounds [Nonempty (Fin m)] (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) {i : Fin m} {c : ℕ}
    (hmem : (i, c) ∈ (partiallyWeightedStepPMF A b x_k).support) :
    2 ≤ c ∧ c ≤ m := by
  rw [partiallyWeightedStepPMF, PMF.mem_support_bind_iff] at hmem
  obtain ⟨i₁, _, hmem₁⟩ := hmem
  obtain ⟨_, hle, hge2⟩ :=
    partiallyWeightedStepAux_count_bounds (fun j ↦ ‖residualEntry A b x_k j‖)
      (Finset.univ.erase i₁).card Finset.univ i₁ rfl i c hmem₁
  have hcard : (Finset.univ.erase i₁).card = m - 1 := by simp
  have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨hge2 hne, by omega⟩

/-- Counterexample showing `2 ≤ m` is sharp in `partiallyWeightedStepPMF_evalCount_bounds`: at
the standing boundary `m = n = 1` (`A = I_1`, `b = 0`, `x_k = (1)`), Algorithm 3 evaluates only
`1` residual (`(0, 1)` lies in the support). -/
theorem counterexample_partiallyWeighted_evalCount_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let x_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    IsStandardized A ∧
      IsFullColumnRank A ∧
      (0, 1) ∈ (partiallyWeightedStepPMF A b x_k).support := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := 0
  let x_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hstd : IsStandardized A := by
    intro i
    fin_cases i
    have h0 : rowNormal A 0 = EuclideanSpace.single 0 1 := by
      ext j; fin_cases j; simp [A]
    change ‖rowNormal A 0‖ = 1
    rw [h0]; simp
  have hrank : IsFullColumnRank A := by
    rw [isFullColumnRank_iff]
    exact Matrix.rank_one
  refine ⟨hstd, hrank, ?_⟩
  rw [partiallyWeightedStepPMF, PMF.mem_support_bind_iff]
  refine ⟨0, (mem_support_uniformFinsetPMF_iff _ _ _).mpr (Finset.mem_univ 0), ?_⟩
  unfold partiallyWeightedStepAux
  simp

/-- Two-residuals variant from Section 3: samples two distinct rows `i₁ ≠ i₂` uniformly without
replacement and selects the one with larger residual magnitude. -/
noncomputable def twoResidualsSelectPMF (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m) :=
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩⟩
  (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
    have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by simp; omega)
    (uniformFinsetPMF (Finset.univ.erase i₁) hne).map fun i₂ ↦
      if ‖residualEntry A b x_k i₁‖ > ‖residualEntry A b x_k i₂‖ then i₁ else i₂

/-- Definitional formula for `twoResidualsSelectPMF`. -/
theorem twoResidualsSelectPMF_def (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    let _ : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩⟩
    twoResidualsSelectPMF hm A b x_k =
      (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
        have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by simp; omega)
        (uniformFinsetPMF (Finset.univ.erase i₁) hne).map fun i₂ ↦
          if ‖residualEntry A b x_k i₁‖ > ‖residualEntry A b x_k i₂‖ then i₁ else i₂ :=
  rfl

/-- Every index selected by `twoResidualsSelectPMF` belongs to `(classicalRKSelectPMF m).support`.
-/
theorem subset_support_twoResidualsSelectPMF (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    have _ : NeZero m := ⟨by omega⟩
    (twoResidualsSelectPMF hm A b x_k).support ⊆ (classicalRKSelectPMF m).support := by
  intro _ a _
  rw [classicalRKSelectPMF, PMF.mem_support_iff, uniformFinPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Section 3 reduction: for a standardized matrix `A`, skipping Steps 2.2 and 2.3 yields the
classical Strohmer–Vershynin randomized Kaczmarz selection probability
`1 / m = ‖a_i‖_2^2 / ‖A‖_F^2`. -/
theorem classicalRKSelectPMF_apply_eq_strohmer_vershynin [NeZero m]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (i : Fin m) :
    (classicalRKSelectPMF m i).toReal = classicalRKProb A i := by
  rw [classicalRKSelectPMF, uniformFinPMF_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, classicalRKProb_eq_inv_of_isStandardized hA i, one_div]

end PartiallyWeightedAlgorithm

section NoRepeatRowRemark

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

private lemma exists_pos_residual_of_ne_sol
    {A : Matrix (Fin m) (Fin n) 𝕜} (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    {z : EuclideanSpace 𝕜 (Fin n)} (hne : z ≠ x) :
    ∃ j : Fin m, 0 < ‖residualEntry A b z j‖ := by
  have hres_ne : residualVec A b z ≠ 0 := by
    intro h0
    have hmul : A.mulVec z.ofLp = b := (sub_eq_zero.mp h0).symm
    exact hne (unique_solution_of_isFullColumnRank hrank hmul hx)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hres_ne
  refine ⟨j, norm_pos_iff.mpr ?_⟩
  simpa [residualEntry_eq_residualVec] using hj

/-- Remark (Section 3) for Algorithm 1: if row `i` is selected at step `k` (`x_{k+1} ≠ x`,
`rank A = n`, `0 < p`), then `r_{k+1}(i) = 0` and row `i` has probability `0` of being selected
at iteration `k + 1`. -/
theorem alg1_no_repeat_row_of_ne_sol [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m)
    (hne : kaczmarzStepStd A b x_k i ≠ x) {p : ℝ} (hp : 0 < p) :
    weightedKaczmarzProb A b (kaczmarzStepStd A b x_k i) p i = 0 := by
  let x_next := kaczmarzStepStd A b x_k i
  have htoReal : (weightedKaczmarzProb A b x_next p i).toReal = 0 := by
    rw [weightedKaczmarzProb_apply_of_ne hrank hx hne (Or.inl hp.le) i,
      residualEntry_kaczmarzStepStd_self_eq_zero hA b x_k i, norm_zero, Real.zero_rpow hp.ne',
      zero_div]
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
    ((weightedKaczmarzProb A b x_next p).apply_ne_top i)

/-- Sharpness counterexample showing `0 < p` is necessary for `alg1_no_repeat_row_of_ne_sol`:
for `A = I_2`, `b = 0`, `x = 0`, `x_k = (1, 1)` and `p = 0`, stepping along row `0` yields
`x_{k+1} = (0, 1) ≠ x`, yet Algorithm 1 at `p = 0` assigns positive probability `1 / 2 ≠ 0` to
selecting row `0` again. -/
theorem counterexample_alg1_repeat_row_at_zero :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := 0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsStandardized A ∧
      IsFullColumnRank A ∧
      A.mulVec x.ofLp = b ∧
      kaczmarzStepStd A b x_k 0 ≠ x ∧
      weightedKaczmarzProb A b (kaczmarzStepStd A b x_k 0) 0 0 = (2 : ℝ≥0∞)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hstd : IsStandardized A := by
    intro i
    fin_cases i
    · have h0 : rowNormal A ⟨0, by decide⟩ = EuclideanSpace.single 0 1 := by
        ext j; fin_cases j <;> simp [A]
      rw [h0]; simp
    · have h1 : rowNormal A ⟨1, by decide⟩ = EuclideanSpace.single 1 1 := by
        ext j; fin_cases j <;> simp [A]
      rw [h1]; simp
  have hrank : IsFullColumnRank A := by
    rw [isFullColumnRank_iff]
    exact Matrix.rank_one
  have hx : A.mulVec x.ofLp = b := by simp [A, x, b]
  have hstep : kaczmarzStepStd A b x_k 0 = WithLp.toLp 2 ![0, 1] := by
    ext j
    fin_cases j
    · simp [kaczmarzStepStd_def, residualVec_def, A, b, x_k]
    · simp [kaczmarzStepStd_def, residualVec_def, A, b, x_k]
  have hne : kaczmarzStepStd A b x_k 0 ≠ x := by
    intro h0
    have h01 := congr_fun (congr_arg WithLp.ofLp h0) 1
    rw [hstep] at h01
    simp [x] at h01
  have htoReal : (weightedKaczmarzProb A b (kaczmarzStepStd A b x_k 0) 0 0).toReal = 1 / 2 := by
    rw [weightedKaczmarzProb_apply_of_ne hrank hx hne (Or.inl le_rfl) 0, Fin.sum_univ_two]
    norm_num
  refine ⟨hstd, hrank, hx, hne, ?_⟩
  have hne_top := (weightedKaczmarzProb A b (kaczmarzStepStd A b x_k 0) 0).apply_ne_top 0
  have hofReal : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_toReal hne_top, htoReal, hofReal]

/-- Remark (Section 3) for Algorithm 2: if row `i` is selected at step `k` (`x_{k+1} ≠ x`,
`rank A = n`), then Algorithm 2 never selects row `i` at iteration `k + 1`. -/
theorem alg2_no_repeat_row_of_ne_sol [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m)
    (hne : kaczmarzStepStd A b x_k i ≠ x) :
    greedyKaczmarzSelect A b (kaczmarzStepStd A b x_k i) ≠ i ∧
      greedyKaczmarzProb A b (kaczmarzStepStd A b x_k i) i = 0 := by
  let x_next := kaczmarzStepStd A b x_k i
  obtain ⟨j, hj_pos⟩ := exists_pos_residual_of_ne_sol hrank hx hne
  have hmax := isMaxResidualIndex_greedyKaczmarzSelect A b x_next j
  have hne_idx : greedyKaczmarzSelect A b x_next ≠ i := by
    intro heq
    rw [heq, residualEntry_kaczmarzStepStd_self_eq_zero hA b x_k i, norm_zero] at hmax
    linarith
  refine ⟨hne_idx, ?_⟩
  simp only [greedyKaczmarzProb_def, PMF.pure_apply, ite_eq_right_iff]
  intro h
  exact (hne_idx h.symm).elim

private lemma not_mem_support_partiallyWeightedStepAux_of_score_zero
    {s : Fin m → ℝ} (hs_nn : ∀ j, 0 ≤ s j) {i₀ : Fin m} (hi₀ : s i₀ = 0) :
    ∀ (k : ℕ) (U : Finset (Fin m)) (i₁ : Fin m),
      (U.erase i₁).card = k → i₁ ∈ U → (∃ j₀ ∈ U, 0 < s j₀) →
      ∀ c : ℕ, (i₀, c) ∉ (partiallyWeightedStepAux s U i₁).support := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U i₁ hk hi₁U ⟨j₀, hj₀U, hj₀_pos⟩ c hmem
    unfold partiallyWeightedStepAux at hmem
    dsimp only at hmem
    split_ifs at hmem with hU'
    · rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨i₂, hi₂_supp, hmem₂⟩ := hmem
      have hi₂ : i₂ ∈ U.erase i₁ := (mem_support_uniformFinsetPMF_iff _ hU' i₂).mp hi₂_supp
      rw [dite_eq_left_of_eq_true (eq_true hi₂)] at hmem₂
      split_ifs at hmem₂ with hgt
      · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem₂
        rcases hmem₂ with ⟨rfl, _⟩
        have := hs_nn i₂
        linarith
      · rw [PMF.mem_support_map_iff] at hmem₂
        obtain ⟨⟨i', c'⟩, hmem', hp_eq⟩ := hmem₂
        rw [Prod.mk.injEq] at hp_eq
        rcases hp_eq with ⟨rfl, _⟩
        have hlt : ((U.erase i₁).erase i₂).card < k := hk ▸ Finset.card_erase_lt_of_mem hi₂
        have hex' : ∃ j₁ ∈ U.erase i₁, 0 < s j₁ := by
          by_cases hj₀_eq : j₀ = i₁
          · subst hj₀_eq
            exact ⟨i₂, hi₂, by linarith⟩
          · exact ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_eq, hj₀U⟩, hj₀_pos⟩
        exact ih _ hlt (U.erase i₁) i₂ rfl hi₂ hex' c' hmem'
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hi_eq, _⟩
      subst hi_eq
      by_cases hj₀_eq : j₀ = i₀
      · subst hj₀_eq
        linarith
      · exact hU' ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_eq, hj₀U⟩⟩

/-- Remark (Section 3) for Algorithm 3: if row `i` is selected at step `k` (`x_{k+1} ≠ x`,
`rank A = n`), then Algorithm 3 assigns probability `0` to selecting row `i` at iteration `k + 1`.
-/
theorem alg3_no_repeat_row_of_ne_sol [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m)
    (hne : kaczmarzStepStd A b x_k i ≠ x) :
    partiallyWeightedSelectPMF A b (kaczmarzStepStd A b x_k i) i = 0 := by
  let x_next := kaczmarzStepStd A b x_k i
  let s : Fin m → ℝ := fun j ↦ ‖residualEntry A b x_next j‖
  have hs_zero : s i = 0 := by
    dsimp only [s]
    rw [residualEntry_kaczmarzStepStd_self_eq_zero hA b x_k i, norm_zero]
  obtain ⟨j₀, hj₀_pos⟩ := exists_pos_residual_of_ne_sol hrank hx hne
  rw [PMF.apply_eq_zero_iff, partiallyWeightedSelectPMF, PMF.mem_support_map_iff]
  rintro ⟨⟨i', c⟩, hmem, rfl⟩
  rw [partiallyWeightedStepPMF, PMF.mem_support_bind_iff] at hmem
  obtain ⟨i₁, _, hmem₁⟩ := hmem
  exact not_mem_support_partiallyWeightedStepAux_of_score_zero
    (fun _ ↦ norm_nonneg _) hs_zero (Finset.univ.erase i₁).card Finset.univ i₁ rfl
    (Finset.mem_univ i₁) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩ c hmem₁

end NoRepeatRowRemark

section TrajectoryConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Every row selectable with positive probability by Algorithm 3 (`partiallyWeightedSelectPMF`)
belongs to the support of classical randomized Kaczmarz (`classicalRKSelectPMF m`). -/
theorem subset_support_partiallyWeightedSelectPMF [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    (partiallyWeightedSelectPMF A b x_k).support ⊆ (classicalRKSelectPMF m).support := by
  intro i _
  rw [classicalRKSelectPMF, PMF.mem_support_iff, uniformFinPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Section 3 support inclusion: every `k`-step iterate reachable with positive probability under
Algorithm 3 (`alg3IteratePMF`) is also reachable with positive probability under classical
randomized Kaczmarz (`classicalRKIteratePMF`), because the full row set `{1, ..., m}` is available
at each iteration of classical randomized Kaczmarz. -/
theorem mem_support_alg3IteratePMF_imp_classicalRKIteratePMF [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) {z : EuclideanSpace 𝕜 (Fin n)}
    (hz : z ∈ (alg3IteratePMF A b x₀ k).support) :
    z ∈ (classicalRKIteratePMF A b x₀ k).support := by
  induction k generalizing z with
  | zero =>
    simpa [alg3IteratePMF, classicalRKIteratePMF] using hz
  | succ k ih =>
    rw [alg3IteratePMF, PMF.mem_support_bind_iff] at hz
    obtain ⟨x_k, hx_k, hz_map⟩ := hz
    rw [PMF.mem_support_map_iff] at hz_map
    obtain ⟨i_k, _, rfl⟩ := hz_map
    rw [classicalRKIteratePMF, PMF.mem_support_bind_iff]
    refine ⟨x_k, ih hx_k, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨i_k, ?_, rfl⟩
    rw [classicalRKSelectPMF, PMF.mem_support_iff, uniformFinPMF_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Every iterate in the support of Algorithm 3 (`alg3IteratePMF A b x₀ k`) is realized by a
row-selection sequence `ω : ℕ → Fin m` whose steps belong to the support of
`partiallyWeightedSelectPMF`. -/
theorem mem_support_alg3IteratePMF_iff_exists_trajectory [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) (z : EuclideanSpace 𝕜 (Fin n)) :
    z ∈ (alg3IteratePMF A b x₀ k).support ↔
      ∃ ω : ℕ → Fin m,
        (∀ t < k,
          ω t ∈ (partiallyWeightedSelectPMF A b (kaczmarzTrajectory A b x₀ ω t)).support) ∧
        kaczmarzTrajectory A b x₀ ω k = z := by
  induction k generalizing z with
  | zero =>
    simp only [alg3IteratePMF, PMF.mem_support_pure_iff, kaczmarzTrajectory_zero]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ Classical.arbitrary (Fin m), fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  | succ k ih =>
    rw [alg3IteratePMF, PMF.mem_support_bind_iff]
    constructor
    · rintro ⟨x_k, hx_k, hz⟩
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨i_k, hi_k, rfl⟩ := hz
      obtain ⟨ω, hω, rfl⟩ := (ih x_k).mp hx_k
      let ω' : ℕ → Fin m := fun t ↦ if t = k then i_k else ω t
      have hprefix :
          ∀ t ≤ k, kaczmarzTrajectory A b x₀ ω' t = kaczmarzTrajectory A b x₀ ω t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          have ht_lt : t < k := Nat.lt_of_succ_le ht
          simp [kaczmarzTrajectory_succ, iht ht_lt.le, ω', ht_lt.ne]
      refine ⟨ω', ?_, ?_⟩
      · intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht_lt | rfl
        · simpa [ω', ht_lt.ne, hprefix t ht_lt.le] using hω t ht_lt
        · simpa [ω', hprefix t le_rfl] using hi_k
      · simp [kaczmarzTrajectory_succ, hprefix k le_rfl, ω']
    · rintro ⟨ω, hω, rfl⟩
      refine ⟨kaczmarzTrajectory A b x₀ ω k,
        (ih _).mpr ⟨ω, fun t ht ↦ hω t (Nat.lt_succ_of_lt ht), rfl⟩, ?_⟩
      rw [PMF.mem_support_map_iff]
      exact ⟨ω k, hω k (Nat.lt_succ_self k), rfl⟩

end TrajectoryConvergence

section NonVacuityWitnesses

/-- Row-standardization operator (Section 4.1): normalizes each row `i` of `A` by dividing by its
Euclidean norm `‖rowNormal A i‖`. -/
noncomputable def standardizeRows {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ A i j / ((‖rowNormal A i‖ : ℝ) : 𝕜)

/-- Entrywise definitional formula for `standardizeRows`. -/
@[simp]
theorem standardizeRows_apply {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    standardizeRows A i j = A i j / ((‖rowNormal A i‖ : ℝ) : 𝕜) :=
  rfl

/-- Dividing every row by its Euclidean norm produces a standardized matrix whenever all rows are
nonzero. -/
theorem isStandardized_standardizeRows {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : ∀ i : Fin m, rowNormal A i ≠ 0) :
    IsStandardized (standardizeRows A) := by
  intro i
  have hnorm_pos : 0 < ‖rowNormal A i‖ := norm_pos_iff.mpr (hA i)
  have hrow : rowNormal (standardizeRows A) i =
      (((‖rowNormal A i‖ : ℝ) : 𝕜))⁻¹ • rowNormal A i := by
    ext j
    simp [standardizeRows, div_eq_inv_mul]
  rw [hrow, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
    inv_mul_cancel₀ hnorm_pos.ne']

/-- Concrete non-degenerate `2 × 2` complex standardized matrix
`A = [[1, 0], [0, I]]` witnessing all standing assumptions (`m ≥ n`, `rank A = n`,
`IsStandardized A`) over `ℂ`. -/
noncomputable def witnessComplexMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (1 : ℂ) else Complex.I) else 0

/-- Exact solution `x = (1, 1) ∈ EuclideanSpace ℂ (Fin 2)` for `witnessComplexMatrix`. -/
noncomputable def witnessComplexSol : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))

/-- Right-hand side `b = A x = (1, I)` for `witnessComplexMatrix`. -/
noncomputable def witnessComplexRhs : Fin 2 → ℂ :=
  witnessComplexMatrix.mulVec witnessComplexSol.ofLp

/-- Non-trivial initial guess `x₀ = (0, 0) ≠ x` for `witnessComplexMatrix`. -/
noncomputable def witnessComplexInit : EuclideanSpace ℂ (Fin 2) := 0

/-- Joint verification that `witnessComplexMatrix` is standardized, has full column rank `2`,
satisfies `A x = b` with `x₀ ≠ x`, satisfies the Proposition, and obeys Algorithm 3's residual
evaluation count bounds `2 ≤ c ≤ 2`. -/
theorem witnessComplex_joint_sanity :
    IsStandardized witnessComplexMatrix ∧
    IsFullColumnRank witnessComplexMatrix ∧
    witnessComplexMatrix.mulVec witnessComplexSol.ofLp = witnessComplexRhs ∧
    witnessComplexInit ≠ witnessComplexSol ∧
    pmfExpectation (greedyKaczmarzProb witnessComplexMatrix witnessComplexRhs witnessComplexInit)
        (fun i ↦ ‖kaczmarzStepStd witnessComplexMatrix witnessComplexRhs witnessComplexInit i -
          witnessComplexSol‖ ^ 2) ≤
      pmfExpectation
        (weightedKaczmarzProb witnessComplexMatrix witnessComplexRhs witnessComplexInit 2)
        (fun i ↦ ‖kaczmarzStepStd witnessComplexMatrix witnessComplexRhs witnessComplexInit i -
          witnessComplexSol‖ ^ 2) ∧
    (∀ i c,
      (i, c) ∈
        (partiallyWeightedStepPMF witnessComplexMatrix witnessComplexRhs
          witnessComplexInit).support →
        c = 2) := by
  have hstd : IsStandardized witnessComplexMatrix := by
    intro i
    fin_cases i
    · have h0 : rowNormal witnessComplexMatrix ⟨0, by decide⟩ =
          EuclideanSpace.single 0 (1 : ℂ) := by
        ext j; fin_cases j <;> simp [witnessComplexMatrix]
      rw [h0]; simp
    · have h1 : rowNormal witnessComplexMatrix ⟨1, by decide⟩ =
          EuclideanSpace.single 1 (-Complex.I) := by
        ext j; fin_cases j <;> simp [witnessComplexMatrix]
      rw [h1]; simp
  have hrank : IsFullColumnRank witnessComplexMatrix := by
    rw [isFullColumnRank_iff]
    refine Matrix.rank_of_det_ne_zero ?_
    rw [Matrix.det_fin_two]
    simp [witnessComplexMatrix]
  have hne : witnessComplexInit ≠ witnessComplexSol := by
    intro h0
    have h00 : (witnessComplexInit.ofLp) 0 = (witnessComplexSol.ofLp) 0 :=
      congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [witnessComplexInit, witnessComplexSol] at h00
  refine ⟨hstd, hrank, rfl, hne, proposition_alg2_le_alg1 hstd rfl witnessComplexInit 2, ?_⟩
  intro i c hc
  obtain ⟨h2, hm⟩ := partiallyWeightedStepPMF_evalCount_bounds (le_refl 2)
    witnessComplexMatrix witnessComplexRhs witnessComplexInit hc
  omega

end NonVacuityWitnesses

end Papers.arxiv_2105_14583
