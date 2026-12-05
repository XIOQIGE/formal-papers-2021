module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2108_04854.Estimators
public import Papers.arxiv_2108_04854.Recovery
import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete Random Left-Truncation: Covariance Structure and Benchmark Distributions

This module establishes the piecewise and simplified diagonal forms of the asymptotic covariance
matrices, positive semidefiniteness and strict positive definiteness on the non-degenerate test
support, corner-entry invariance of the survival asymptotic covariance matrix, finite-sample
plug-in covariance equivalences, and concrete truncated-geometric and discrete-uniform benchmark
distributions.

## Main declarations

- **Covariance identities and definiteness**: `atRiskCovMatrix_apply_ite`,
  `hazardCovMatrix_diag_eq_alt`, `revHazardCovMatrix_diag_eq_alt`,
  `revHazardTestCovMatrix_diag_eq_alt`, `posSemidef_hazardCovMatrix`,
  `posSemidef_revHazardCovMatrix`, `posSemidef_revHazardTestCovMatrix`,
  `posDef_revHazardTestCovMatrix`, `posSemidef_survCovMatrix`, `posSemidef_cdfGCovMatrix`,
  `survCovMatrix_eq_of_eq_off_top`, `empAtRisk_sub_empFStar`, `empAtRisk_sub_empGStar`,
  `emp_hazardCov_entry_eq_alt`, `emp_revHazardCov_entry_eq_alt`.
- **Benchmark distributions**: `discreteUnifMeasure`, `truncGeomMeasure`,
  `pmfY_discreteUnifMeasure`, `pmfX_truncGeomMeasure`,
  `isProbabilityMeasure_discreteUnifMeasure`, `isProbabilityMeasure_truncGeomMeasure`,
  `revHazardRate_discreteUnifMeasure`, `revHazardTestVec_discreteUnifMeasure`,
  `isLeftTruncSupport_truncGeom_discreteUnif`.

## Source correspondence

- `arXiv:2108.04854`, Section 3 (``, ``,
  ``, ``, ``, ``,
  ``, ``): covariance structure, simplified diagonal formulas,
  plug-in equivalence, and discrete-uniform reverse hazard formula `\beta(y) = (y - \Delta)⁻¹`.
- `arXiv:2108.04854`, Section 4 (``, ``): truncated geometric
  lifetime distribution paired with discrete uniform truncation distribution.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2108_04854

/-! ### Piecewise and simplified covariance matrix identities -/

/-- Piecewise diagonal and off-diagonal entries of `atRiskCovMatrix`. -/
lemma atRiskCovMatrix_apply_ite (Δ ω : ℕ) (μX μY : Measure ℕ) (k' k : xSupport Δ ω) :
    atRiskCovMatrix Δ ω μX μY k' k =
      if k' = k then atRiskProb μX μY k.1 * (1 - atRiskProb μX μY k.1)
      else jointAtRiskProb μX μY k'.1 k.1 - atRiskProb μX μY k'.1 * atRiskProb μX μY k.1 := by
  rw [atRiskCovMatrix_apply]
  split_ifs with hkk
  · subst hkk
    rw [jointAtRiskProb_self]
    ring
  · rfl

section CovDiagAlt

variable {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Simplified diagonal entry formula `\lambda(x)^2 (1 - \lambda(x)) / f_*(x)` for
`hazardCovMatrix`. -/
theorem hazardCovMatrix_diag_eq_alt (h : IsLeftTruncSupport Δ m ω μX μY) (x : xSupport Δ ω) :
    hazardCovMatrix Δ ω μX μY x x =
      hazardRate μX x.1 ^ 2 * (1 - hazardRate μX x.1) / margXCondPmf μX μY x.1 := by
  rw [hazardCovMatrix_apply, ite_eq_left rfl]
  by_cases hxω : x.1 = ω
  · rw [ite_eq_left hxω, hxω, hazardRate_top h, sub_self, mul_zero, zero_div]
  · rw [ite_eq_right hxω]
    by_cases hf0 : margXCondPmf μX μY x.1 = 0
    · rw [hf0, zero_mul, zero_div, div_zero]
    · have hC0 : atRiskProb μX μY x.1 ≠ 0 := (atRiskProb_pos h x.2).ne'
      rw [hazardRate_eq_margXCondPmf_div_atRiskProb h x.2, ← atRiskProb_sub_margXCondPmf x.1]
      field_simp

/-- Simplified diagonal entry formula `\beta(y)^2 (1 - \beta(y)) / g_*(y)` for
`revHazardCovMatrix`. -/
theorem revHazardCovMatrix_diag_eq_alt (h : IsLeftTruncSupport Δ m ω μX μY) (y : ySupport Δ m) :
    revHazardCovMatrix Δ m μX μY y y =
      revHazardRate μY y.1 ^ 2 * (1 - revHazardRate μY y.1) / margYCondPmf μX μY y.1 := by
  rw [revHazardCovMatrix_apply, ite_eq_left rfl]
  by_cases hy0 : y.1 = Δ + 1
  · rw [ite_eq_left hy0, hy0, revHazardRate_bot h, sub_self, mul_zero, zero_div]
  · rw [ite_eq_right hy0]
    by_cases hg0 : margYCondPmf μX μY y.1 = 0
    · rw [hg0, zero_mul, zero_div, div_zero]
    · have hC0 : atRiskProb μX μY y.1 ≠ 0 :=
        (atRiskProb_pos h (ySupport_subset_xSupport h.hm_le y.2)).ne'
      have hy1 : 1 ≤ y.1 := by have := (mem_ySupport.mp y.2).1; omega
      rw [revHazardRate_eq_margYCondPmf_div_atRiskProb h y.2, ← atRiskProb_sub_margYCondPmf hy1]
      field_simp

/-- Simplified diagonal entry formula `\beta(y)^2 (1 - \beta(y)) / g_*(y)` for
`revHazardTestCovMatrix`. -/
theorem revHazardTestCovMatrix_diag_eq_alt (h : IsLeftTruncSupport Δ m ω μX μY)
    (y : yTestSupport Δ m) :
    revHazardTestCovMatrix Δ m μX μY y y =
      revHazardRate μY y.1 ^ 2 * (1 - revHazardRate μY y.1) / margYCondPmf μX μY y.1 := by
  have hy_mem := mem_yTestSupport.mp y.2
  have hy_supp : y.1 ∈ ySupport Δ m := yTestSupport_subset_ySupport Δ m y.2
  have hy_ne : y.1 ≠ Δ + 1 := by omega
  have halt := revHazardCovMatrix_diag_eq_alt h ⟨y.1, hy_supp⟩
  rw [revHazardCovMatrix_apply, ite_eq_left rfl, ite_eq_right hy_ne] at halt
  rw [revHazardTestCovMatrix_apply, ite_eq_left rfl, halt]

/-- When `μY` assigns strictly positive mass to every point of `yTestSupport Δ m`, the test
covariance matrix `revHazardTestCovMatrix Δ m μX μY` is strictly positive definite. -/
theorem posDef_revHazardTestCovMatrix (h : IsLeftTruncSupport Δ m ω μX μY)
    (hY_pos : ∀ y ∈ yTestSupport Δ m, 0 < pmfY μY y) :
    (revHazardTestCovMatrix Δ m μX μY).PosDef := by
  rw [revHazardTestCovMatrix_def, Matrix.posDef_diagonal_iff]
  intro y
  have hy_supp : y.1 ∈ ySupport Δ m := yTestSupport_subset_ySupport Δ m y.2
  have hg_pos : 0 < margYCondPmf μX μY y.1 := (margYCondPmf_pos_iff h hy_supp).mpr (hY_pos y.1 y.2)
  exact div_pos (mul_pos hg_pos (jointAtRiskProb_pred_pos h y.2))
    (pow_pos (atRiskProb_pos h (ySupport_subset_xSupport h.hm_le hy_supp)) 3)

end CovDiagAlt

/-- `hazardCovMatrix Δ ω μX μY` is positive semidefinite. -/
lemma posSemidef_hazardCovMatrix (Δ ω : ℕ) (μX μY : Measure ℕ) :
    (hazardCovMatrix Δ ω μX μY).PosSemidef := by
  rw [hazardCovMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro x; split_ifs
  · exact le_rfl
  · rw [margXCondPmf_def, jointAtRiskProb_def, atRiskProb_def]
    exact div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (pow_nonneg measureReal_nonneg 3)

/-- `revHazardCovMatrix Δ m μX μY` is positive semidefinite. -/
lemma posSemidef_revHazardCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    (revHazardCovMatrix Δ m μX μY).PosSemidef := by
  rw [revHazardCovMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro y; split_ifs
  · exact le_rfl
  · rw [margYCondPmf_def, jointAtRiskProb_def, atRiskProb_def]
    exact div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (pow_nonneg measureReal_nonneg 3)

/-- `revHazardTestCovMatrix Δ m μX μY` is positive semidefinite. -/
lemma posSemidef_revHazardTestCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    (revHazardTestCovMatrix Δ m μX μY).PosSemidef := by
  rw [revHazardTestCovMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro y
  rw [margYCondPmf_def, jointAtRiskProb_def, atRiskProb_def]
  exact div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
    (pow_nonneg measureReal_nonneg 3)

/-- `survCovMatrix Δ ω μX μY` is positive semidefinite. -/
lemma posSemidef_survCovMatrix (Δ ω : ℕ) (μX μY : Measure ℕ) :
    (survCovMatrix Δ ω μX μY).PosSemidef := by
  rw [survCovMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_hazardCovMatrix Δ ω μX μY).mul_mul_conjTranspose_same
      (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX)

/-- `cdfGCovMatrix Δ m μX μY` is positive semidefinite. -/
lemma posSemidef_cdfGCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    (cdfGCovMatrix Δ m μX μY).PosSemidef := by
  rw [cdfGCovMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_revHazardCovMatrix Δ m μX μY).mul_mul_conjTranspose_same
      (cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY)

/-- Any matrix `K'` agreeing with `survLogJacobian Δ ω μX` on all columns `k` with `k.1 < ω`
yields the exact same survival covariance `(R * K') * Σ_f * (R * K')ᵀ = survCovMatrix`, since
`(Σ_f)_{ω, ω} = 0`. -/
lemma survCovMatrix_eq_of_eq_off_top (Δ ω : ℕ) (μX μY : Measure ℕ)
    {K' : Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ}
    (hK' : ∀ x k : xSupport Δ ω, k.1 < ω → K' x k = survLogJacobian Δ ω μX x k) :
    (survDiagMatrix Δ ω μX * K') * hazardCovMatrix Δ ω μX μY *
        (survDiagMatrix Δ ω μX * K').transpose =
      survCovMatrix Δ ω μX μY := by
  have hmul :
      (survDiagMatrix Δ ω μX * K') * hazardCovMatrix Δ ω μX μY =
        (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) * hazardCovMatrix Δ ω μX μY := by
    ext x k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      by_cases hkω : j.1 = ω
      · simp [hazardCovMatrix_apply, hkω]
      · have hlt : j.1 < ω := lt_of_le_of_ne (mem_xSupport.mp j.2).2 hkω
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hxr : x = r
        · subst hxr; rw [hK' x j hlt]
        · simp [survDiagMatrix_apply, hxr]
    · simp [hazardCovMatrix_apply, hjk]
  ext x y
  rw [survCovMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := congr_fun (congr_fun hmul x) k
  rw [h1]
  by_cases hkω : k.1 = ω
  · have hzero : ((survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) *
        hazardCovMatrix Δ ω μX μY) x k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [hazardCovMatrix_apply, hkω]
      · simp [hazardCovMatrix_apply, hjk]
    rw [hzero, zero_mul, zero_mul]
  · have hlt : k.1 < ω := lt_of_le_of_ne (mem_xSupport.mp k.2).2 hkω
    congr 1
    rw [Matrix.transpose_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hyr : y = r
    · subst hyr; rw [hK' y k hlt]
    · simp [survDiagMatrix_apply, hyr]

/-! ### Empirical covariance identities -/

/-- When all observations lie in `trapezoid Δ m ω`, `\hat{C}_n(x) - \hat{f}_{*,n}(x) =
\hat{c}_n(x, x + 1)`. -/
lemma empAtRisk_sub_empFStar {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (x : ℕ) :
    empAtRisk obs x - empFStar obs x = empJointAtRisk obs x (x + 1) := by
  rw [empAtRisk_def, empFStar_def, empJointAtRisk_def, Nat.min_eq_left (Nat.le_succ x),
    Nat.max_eq_right (Nat.le_succ x), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (mem_trapezoid.mp (hobs i)).2.2
  by_cases h1 : (obs i).1 = x
  · have h2 : (obs i).2 ≤ x ∧ x ≤ (obs i).1 := ⟨h1 ▸ hi, le_of_eq h1.symm⟩
    simp [h1, h2]
  · have hiff : ((obs i).2 ≤ x ∧ x ≤ (obs i).1) ↔ ((obs i).2 ≤ x ∧ x + 1 ≤ (obs i).1) := by
      omega
    simp only [h1, ↓reduceIte, sub_zero]
    exact if_congr hiff rfl rfl

/-- When all observations lie in `trapezoid Δ m ω` and `1 ≤ y`, `\hat{C}_n(y) - \hat{g}_{*,n}(y) =
\hat{c}_n(y - 1, y)`. -/
lemma empAtRisk_sub_empGStar {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) {y : ℕ} (hy : 1 ≤ y) :
    empAtRisk obs y - empGStar obs y = empJointAtRisk obs (y - 1) y := by
  rw [empAtRisk_def, empGStar_def, empJointAtRisk_def, Nat.min_eq_left (Nat.sub_le y 1),
    Nat.max_eq_right (Nat.sub_le y 1), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (mem_trapezoid.mp (hobs i)).2.2
  by_cases h1 : (obs i).2 = y
  · have h2 : (obs i).2 ≤ y ∧ y ≤ (obs i).1 := ⟨le_of_eq h1, h1 ▸ hi⟩
    have h3 : ¬ y ≤ y - 1 := by omega
    simp [h1, h2, h3]
  · have hiff : ((obs i).2 ≤ y ∧ y ≤ (obs i).1) ↔ ((obs i).2 ≤ y - 1 ∧ y ≤ (obs i).1) := by
      omega
    simp only [h1, ↓reduceIte, sub_zero]
    exact if_congr hiff rfl rfl

/-- Finite-sample equivalence of the plug-in hazard variance estimators when all observations lie
in `trapezoid Δ m ω`. -/
theorem emp_hazardCov_entry_eq_alt {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) (x : ℕ) :
    empFStar obs x * empJointAtRisk obs x (x + 1) / empAtRisk obs x ^ 3 =
      empHazard obs x ^ 2 * (1 - empHazard obs x) / empFStar obs x := by
  by_cases hf0 : empFStar obs x = 0
  · rw [hf0, zero_mul, zero_div, div_zero]
  · have hf_pos : 0 < empFStar obs x := lt_of_le_of_ne (empFStar_nonneg obs x) (Ne.symm hf0)
    have hsub := empAtRisk_sub_empFStar hobs x
    have hc_nn := empJointAtRisk_nonneg obs x (x + 1)
    have hC0 : empAtRisk obs x ≠ 0 := by linarith
    rw [empHazard_def, ← hsub]
    field_simp

/-- Finite-sample equivalence of the plug-in reverse-hazard variance estimators when all
observations lie in `trapezoid Δ m ω` and `1 ≤ y`. -/
theorem emp_revHazardCov_entry_eq_alt {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) {y : ℕ} (hy : 1 ≤ y) :
    empGStar obs y * empJointAtRisk obs (y - 1) y / empAtRisk obs y ^ 3 =
      empRevHazard obs y ^ 2 * (1 - empRevHazard obs y) / empGStar obs y := by
  by_cases hg0 : empGStar obs y = 0
  · rw [hg0, zero_mul, zero_div, div_zero]
  · have hg_pos : 0 < empGStar obs y := lt_of_le_of_ne (empGStar_nonneg obs y) (Ne.symm hg0)
    have hsub := empAtRisk_sub_empGStar hobs hy
    have hc_nn := empJointAtRisk_nonneg obs (y - 1) y
    have hC0 : empAtRisk obs y ≠ 0 := by linarith
    rw [empRevHazard_def, ← hsub]
    field_simp

/-! ### Concrete benchmark distributions -/

/-- Discrete uniform measure on `ySupport Δ m = {\Delta + 1, ..., \Delta + m}`, assigning mass
`m⁻¹` to each support point. -/
noncomputable def discreteUnifMeasure (Δ m : ℕ) : Measure ℕ :=
  ∑ y ∈ ySupport Δ m, (m : ℝ≥0∞)⁻¹ • Measure.dirac y

/-- Upper-truncated geometric measure on `xSupport Δ ω = {\Delta + 1, ..., \omega}` with failure
parameter `p`, assigning mass `p (1 - p)^{x - (\Delta + 1)}` for `\Delta + 1 \le x < \omega` and
upper tail mass `(1 - p)^{\omega - (\Delta + 1)}` at `x = \omega`. -/
noncomputable def truncGeomMeasure (Δ ω : ℕ) (p : ℝ) : Measure ℕ :=
  ∑ x ∈ xSupport Δ ω,
    ENNReal.ofReal
      (if x = ω then (1 - p) ^ (ω - (Δ + 1)) else p * (1 - p) ^ (x - (Δ + 1))) •
      Measure.dirac x

lemma discreteUnifMeasure_def (Δ m : ℕ) :
    discreteUnifMeasure Δ m = ∑ y ∈ ySupport Δ m, (m : ℝ≥0∞)⁻¹ • Measure.dirac y := by rfl

lemma truncGeomMeasure_def (Δ ω : ℕ) (p : ℝ) :
    truncGeomMeasure Δ ω p =
      ∑ x ∈ xSupport Δ ω,
        ENNReal.ofReal
          (if x = ω then (1 - p) ^ (ω - (Δ + 1)) else p * (1 - p) ^ (x - (Δ + 1))) •
          Measure.dirac x := by rfl

private lemma weightedDiracSum_compl_eq_zero (s : Finset ℕ) (w : ℕ → ℝ≥0∞) :
    (∑ z ∈ s, w z • Measure.dirac z) (s : Set ℕ)ᶜ = 0 := by
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hz_not : z ∉ (s : Set ℕ)ᶜ := by simpa using hz
  simp [Measure.dirac_apply' z .of_discrete, hz_not]

private lemma weightedDiracSum_singleton (s : Finset ℕ) (w : ℕ → ℝ≥0∞) (u : ℕ) :
    (∑ z ∈ s, w z • Measure.dirac z) {u} = if u ∈ s then w u else 0 := by
  simp only [sum_apply, smul_apply, smul_eq_mul]
  by_cases hu : u ∈ s
  · rw [ite_eq_left hu, Finset.sum_eq_single u]
    · simp [Measure.dirac_apply' u .of_discrete]
    · intro z _ hzu
      have hdisj : z ∉ ({u} : Set ℕ) := by simpa using hzu
      simp [Measure.dirac_apply' z .of_discrete, hdisj]
    · exact fun hnot ↦ absurd hu hnot
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hdisj : z ∉ ({u} : Set ℕ) := fun h ↦ hu (Set.mem_singleton_iff.mp h ▸ hz)
    simp [Measure.dirac_apply' z .of_discrete, hdisj]

@[simp, grind =]
lemma pmfY_discreteUnifMeasure (Δ m v : ℕ) :
    pmfY (discreteUnifMeasure Δ m) v = if v ∈ ySupport Δ m then (m : ℝ)⁻¹ else 0 := by
  rw [pmfY_def, discreteUnifMeasure_def, Measure.real, weightedDiracSum_singleton]
  split_ifs <;> simp [ENNReal.toReal_inv]

@[simp]
lemma pmfX_truncGeomMeasure {Δ ω : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : ℕ) :
    pmfX (truncGeomMeasure Δ ω p) u =
      if u ∈ xSupport Δ ω then
        if u = ω then (1 - p) ^ (ω - (Δ + 1)) else p * (1 - p) ^ (u - (Δ + 1))
      else 0 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  rw [pmfX_def, truncGeomMeasure_def, Measure.real, weightedDiracSum_singleton]
  by_cases hu : u ∈ xSupport Δ ω
  · have hnn :
        0 ≤ (if u = ω then (1 - p) ^ (ω - (Δ + 1)) else p * (1 - p) ^ (u - (Δ + 1))) := by
      split_ifs
      · exact pow_nonneg h1p _
      · exact mul_nonneg hp₀ (pow_nonneg h1p _)
    rw [ite_eq_left hu, ite_eq_left hu, ENNReal.toReal_ofReal hnn]
  · rw [ite_eq_right hu, ite_eq_right hu, ENNReal.toReal_zero]

/-- For `0 < m`, `discreteUnifMeasure Δ m` is a probability measure. -/
lemma isProbabilityMeasure_discreteUnifMeasure {Δ m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (discreteUnifMeasure Δ m) := by
  refine ⟨?_⟩
  rw [discreteUnifMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, Finset.sum_const, card_ySupport, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)

private lemma sum_geom_prefix_add_tail (p : ℝ) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, p * (1 - p) ^ j) + (1 - p) ^ k = 1
  | 0 => by simp
  | k + 1 => by
      calc
        (∑ j ∈ Finset.range (k + 1), p * (1 - p) ^ j) + (1 - p) ^ (k + 1)
          = (∑ j ∈ Finset.range k, p * (1 - p) ^ j) +
              (p * (1 - p) ^ k + (1 - p) ^ (k + 1)) := by
              rw [Finset.sum_range_succ, add_assoc]
        _ = (∑ j ∈ Finset.range k, p * (1 - p) ^ j) + (1 - p) ^ k := by ring
        _ = 1 := sum_geom_prefix_add_tail p k

/-- For `Δ + 1 ≤ ω` and `0 < p < 1`, `truncGeomMeasure Δ ω p` is a probability measure. -/
lemma isProbabilityMeasure_truncGeomMeasure {Δ ω : ℕ} {p : ℝ}
    (hω : Δ + 1 ≤ ω) (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsProbabilityMeasure (truncGeomMeasure Δ ω p) := by
  have h1p : 0 ≤ 1 - p := (sub_pos.mpr hp₁).le
  refine ⟨?_⟩
  rw [truncGeomMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · have hsplit : xSupport Δ ω = insert ω (Finset.Ico (Δ + 1) ω) := by
      ext x; simp only [mem_xSupport, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), ite_eq_left rfl]
    have hIco :
        ∑ x ∈ Finset.Ico (Δ + 1) ω,
            (if x = ω then (1 - p) ^ (ω - (Δ + 1)) else p * (1 - p) ^ (x - (Δ + 1))) =
          ∑ j ∈ Finset.range (ω - (Δ + 1)), p * (1 - p) ^ j := by
      refine Finset.sum_bij (fun x _ ↦ x - (Δ + 1)) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
        (fun j hj ↦ ?_) (fun x hx ↦ ?_)
      · simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
      · simp only [Finset.mem_Ico] at hx₁ hx₂; omega
      · simp only [Finset.mem_range] at hj
        exact ⟨Δ + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [ite_eq_right (Finset.mem_Ico.mp hx).2.ne]
    rw [hIco, add_comm, sum_geom_prefix_add_tail p (ω - (Δ + 1)), ENNReal.ofReal_one]
  · intro x _
    split_ifs
    · exact pow_nonneg h1p _
    · exact mul_nonneg hp₀.le (pow_nonneg h1p _)

/-- Under `discreteUnifMeasure Δ m`, the reverse hazard rate at `y ∈ ySupport Δ m` equals
`(y - Δ : ℝ)⁻¹`. -/
theorem revHazardRate_discreteUnifMeasure {Δ m y : ℕ} (hy : y ∈ ySupport Δ m) :
    revHazardRate (discreteUnifMeasure Δ m) y = (y - Δ : ℝ)⁻¹ := by
  have hy_mem := mem_ySupport.mp hy
  have hm_pos : 0 < m := by omega
  have hprob : IsProbabilityMeasure (discreteUnifMeasure Δ m) :=
    isProbabilityMeasure_discreteUnifMeasure hm_pos
  have hcompl : (discreteUnifMeasure Δ m) (ySupport Δ m : Set ℕ)ᶜ = 0 := by
    rw [discreteUnifMeasure_def]; exact weightedDiracSum_compl_eq_zero _ _
  have hcdf : cdfY (discreteUnifMeasure Δ m) y = (y - Δ : ℝ) * (m : ℝ)⁻¹ := by
    rw [cdfY_def]
    have hdiff : Set.Iic y \ (Set.Iic y ∩ (ySupport Δ m : Set ℕ)) ⊆ (ySupport Δ m : Set ℕ)ᶜ :=
      fun _ hx hmem ↦ hx.2 ⟨hx.1, hmem⟩
    have hnull : (discreteUnifMeasure Δ m).real
        (Set.Iic y \ (Set.Iic y ∩ (ySupport Δ m : Set ℕ))) = 0 := by
      rw [Measure.real, measure_mono_null hdiff hcompl, ENNReal.toReal_zero]
    rw [← measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_left hnull]
    have hfin : Set.Iic y ∩ (ySupport Δ m : Set ℕ) = (Finset.Icc (Δ + 1) y : Set ℕ) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, mem_ySupport, Finset.mem_Icc]
      omega
    rw [hfin, ← sum_measureReal_singleton]
    have hsum : ∑ z ∈ Finset.Icc (Δ + 1) y, (discreteUnifMeasure Δ m).real {z} =
        ∑ _z ∈ Finset.Icc (Δ + 1) y, (m : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun z hz ↦ by
        have hz_mem : z ∈ ySupport Δ m := by
          simp only [Finset.mem_Icc, mem_ySupport] at hz ⊢; omega
        rw [← pmfY_def, pmfY_discreteUnifMeasure, ite_eq_left hz_mem]
    rw [hsum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : y + 1 - (Δ + 1) = y - Δ := by omega
    rw [hcard, Nat.cast_sub (by omega : Δ ≤ y)]
  rw [revHazardRate_def, pmfY_discreteUnifMeasure, ite_eq_left hy, hcdf]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hyd_pos : 0 < (y - Δ : ℝ) := by
    have : (Δ : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hy_mem.1
    linarith
  field_simp

/-- Under `discreteUnifMeasure Δ m`, `revHazardTestVec` coincides with `unifRevHazardTestVec`. -/
lemma revHazardTestVec_discreteUnifMeasure (Δ m : ℕ) :
    revHazardTestVec Δ m (discreteUnifMeasure Δ m) = unifRevHazardTestVec Δ m := by
  ext y
  rw [revHazardTestVec_apply, unifRevHazardTestVec_apply,
    revHazardRate_discreteUnifMeasure (yTestSupport_subset_ySupport Δ m y.2)]

/-- `discreteUnifMeasure Δ m` assigns zero mass outside `ySupport Δ m`. -/
lemma discreteUnifMeasure_compl_eq_zero (Δ m : ℕ) :
    discreteUnifMeasure Δ m (ySupport Δ m : Set ℕ)ᶜ = 0 := by
  rw [discreteUnifMeasure_def]
  exact weightedDiracSum_compl_eq_zero _ _

/-- If `μX` satisfies the lifetime support conditions on `xSupport Δ ω` with `0 < m` and
`Δ + m ≤ ω`, then `(μX, discreteUnifMeasure Δ m)` satisfies `IsLeftTruncSupport Δ m ω`. -/
lemma isLeftTruncSupport_discreteUnifMeasure {Δ m ω : ℕ} {μX : Measure ℕ}
    (hm : 0 < m) (hm_le : Δ + m ≤ ω) (hX_supp : μX (xSupport Δ ω : Set ℕ)ᶜ = 0)
    (hX_bot : 0 < μX.real {Δ + 1}) (hX_top : 0 < μX.real {ω}) :
    IsLeftTruncSupport Δ m ω μX (discreteUnifMeasure Δ m) := by
  rw [isLeftTruncSupport_iff]
  refine ⟨hm, hm_le, hX_supp, discreteUnifMeasure_compl_eq_zero Δ m, hX_bot, hX_top, ?_, ?_⟩
  · rw [← pmfY_def, pmfY_discreteUnifMeasure, ite_eq_left (mem_ySupport.mpr ⟨le_rfl, by omega⟩)]
    exact inv_pos.mpr (Nat.cast_pos.mpr hm)
  · rw [← pmfY_def, pmfY_discreteUnifMeasure, ite_eq_left (mem_ySupport.mpr ⟨by omega, le_rfl⟩)]
    exact inv_pos.mpr (Nat.cast_pos.mpr hm)

/-- The truncated geometric law `truncGeomMeasure Δ ω p` and discrete uniform law
`discreteUnifMeasure Δ m` jointly satisfy `IsLeftTruncSupport Δ m ω` whenever `0 < m`,
`Δ + m ≤ ω`, and `0 < p < 1`. -/
theorem isLeftTruncSupport_truncGeom_discreteUnif {Δ m ω : ℕ} {p : ℝ}
    (hm : 0 < m) (hm_le : Δ + m ≤ ω) (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsLeftTruncSupport Δ m ω (truncGeomMeasure Δ ω p) (discreteUnifMeasure Δ m) := by
  have hω : Δ + 1 ≤ ω := by omega
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine isLeftTruncSupport_discreteUnifMeasure hm hm_le ?_ ?_ ?_
  · rw [truncGeomMeasure_def]; exact weightedDiracSum_compl_eq_zero _ _
  · rw [← pmfX_def, pmfX_truncGeomMeasure hp₀.le hp₁.le,
      ite_eq_left (mem_xSupport.mpr ⟨le_rfl, hω⟩)]
    split_ifs
    · exact pow_pos h1p _
    · exact mul_pos hp₀ (pow_pos h1p _)
  · rw [← pmfX_def, pmfX_truncGeomMeasure hp₀.le hp₁.le,
      ite_eq_left (mem_xSupport.mpr ⟨hω, le_rfl⟩), ite_eq_left rfl]
    exact pow_pos h1p _

end Papers.arxiv_2108_04854
