module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew David Pearce, Armin Hatefi,
   "Multiple Observers Ranked Set Samples for Shrinkage Estimators", arXiv:2110.07851 (v1),
   https://arxiv.org/abs/2110.07851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Dependence.Correlation

/-!
# Vector Mean, Covariance Matrix, and Cross-Covariance Matrix Moments

This module develops coordinatewise mean vectors `meanVec`, covariance matrices `covMatrixVec`
(via `TauCeti.covMatrix` on `WithLp 2 (ι → ℝ)`), and cross-covariance matrices
`crossCovMatrixVec` for random vectors `Ω → ι → ℝ`, together with affine/linear transformation
identities, independence orthogonality, and a finite non-vacuity sanity witness on `Bool × Bool`.

## Main declarations

* `meanVec`, `integrable_mulVec_coord`, `memLp_mulVec_coord`, `meanVec_mulVec`: coordinatewise
  expectation vector and linear transformation compatibility.
* `covMatrixVec`, `memLp_toLp_two_iff`, `covMatrixVec_apply`, `covMatrixVec_posSemidef`,
  `covMatrixVec_mulVec`: covariance matrix via `TauCeti.covMatrix`, `L²` characterization,
  symmetry, positive semidefiniteness, and congruence law.
* `crossCovMatrixVec`, `crossCovMatrixVec_eq_zero_of_indep`, `covMatrixVec_add_of_indep`,
  `covMatrixVec_mulVec_add_mulVec_of_indep`: cross-covariance and independence additivity.
* `rademacherPair`, `exists_rademacherPair_meanVec_zero_covMatrixVec_one`: finite two-point
  non-vacuity witness on `Bool × Bool`.

## Source correspondence

* `arXiv:2110.07851v1` (`shrinkage_oct5.tex`): provides the multivariate mean-vector and
  covariance-matrix foundations (`\E`, `\text{Var}`) used throughout ``,
  ``, ``, ``,
  ``, ``, ``, and
  ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_07851

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Mean Vectors -/

section MeanVec

/-- Coordinatewise expectation vector of a random vector `Y : Ω → ι → ℝ` under `P`. -/
noncomputable def meanVec {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) : ι → ℝ :=
  fun i ↦ ∫ ω, Y ω i ∂P

/-- Definitional unfolding of `meanVec`. -/
theorem meanVec_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ι → ℝ) :
    meanVec P Y = fun i ↦ ∫ ω, Y ω i ∂P := by rfl

/-- Coordinate evaluation of `meanVec`. -/
@[simp]
theorem meanVec_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) (i : ι) :
    meanVec P Y i = ∫ ω, Y ω i ∂P := by rfl

/-- The mean vector of the zero random vector is zero. -/
@[simp]
theorem meanVec_zero {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    meanVec P (0 : Ω → ι → ℝ) = 0 := by
  ext i
  simp

/-- The mean vector of a deterministic constant vector under a probability measure is itself. -/
theorem meanVec_const {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ι → ℝ) :
    meanVec P (fun _ ↦ c) = c := by
  ext i
  simp

/-- Linearity of `meanVec` under pointwise addition of coordinatewise integrable vectors. -/
theorem meanVec_add {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ι → ℝ}
    (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) (hZ : ∀ i, Integrable (fun ω ↦ Z ω i) P) :
    meanVec P (fun ω ↦ Y ω + Z ω) = meanVec P Y + meanVec P Z := by
  ext i
  simp only [meanVec_apply, Pi.add_apply]
  exact integral_add (hY i) (hZ i)

/-- Linearity of `meanVec` under pointwise subtraction of coordinatewise integrable vectors. -/
theorem meanVec_sub {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ι → ℝ}
    (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) (hZ : ∀ i, Integrable (fun ω ↦ Z ω i) P) :
    meanVec P (fun ω ↦ Y ω - Z ω) = meanVec P Y - meanVec P Z := by
  ext i
  simp only [meanVec_apply, Pi.sub_apply]
  exact integral_sub (hY i) (hZ i)

/-- Shifting by a constant vector on the left shifts `meanVec` by the same constant. -/
theorem meanVec_const_add {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P)
    (c : ι → ℝ) :
    meanVec P (fun ω ↦ c + Y ω) = c + meanVec P Y := by
  ext i
  simp only [meanVec_apply, Pi.add_apply]
  rw [integral_add (integrable_const (c i)) (hY i)]
  simp

/-- Shifting by a constant vector on the right shifts `meanVec` by the same constant. -/
theorem meanVec_add_const {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P)
    (c : ι → ℝ) :
    meanVec P (fun ω ↦ Y ω + c) = meanVec P Y + c := by
  ext i
  simp only [meanVec_apply, Pi.add_apply]
  rw [integral_add (hY i) (integrable_const (c i))]
  simp

/-- Scalar homogeneity of `meanVec`. -/
theorem meanVec_smul {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ) (Y : Ω → ι → ℝ) :
    meanVec P (fun ω ↦ c • Y ω) = c • meanVec P Y := by
  ext i
  simp only [meanVec_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Linear transformations preserve coordinatewise integrability. -/
theorem integrable_mulVec_coord {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (A : Matrix κ ι ℝ) {Y : Ω → ι → ℝ}
    (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) (k : κ) :
    Integrable (fun ω ↦ (A *ᵥ Y ω) k) P := by
  simp only [Matrix.mulVec, dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul (A k i)

/-- Linear transformations preserve coordinatewise `L²` membership. -/
theorem memLp_mulVec_coord {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (A : Matrix κ ι ℝ) {Y : Ω → ι → ℝ}
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (k : κ) :
    MemLp (fun ω ↦ (A *ᵥ Y ω) k) 2 P := by
  simp only [Matrix.mulVec, dotProduct]
  convert memLp_finsetSum' Finset.univ fun i _ ↦ (hY i).const_mul (A k i) using 1
  ext ω
  simp

/-- Expectation commutes with deterministic matrix multiplication `A *ᵥ Y`. -/
theorem meanVec_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (A : Matrix κ ι ℝ) {Y : Ω → ι → ℝ}
    (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) :
    meanVec P (fun ω ↦ A *ᵥ Y ω) = A *ᵥ meanVec P Y := by
  ext k
  simp only [meanVec_apply, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul (A k i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (A k i) _

end MeanVec

/-! ### 2. Covariance Matrices -/

section CovMatrixVec

/-- Covariance matrix of a random vector `Y : Ω → ι → ℝ` under `P`, defined via the pushforward
law to `EuclideanSpace ℝ ι = WithLp 2 (ι → ℝ)`. -/
noncomputable def covMatrixVec {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (Y ω)))

/-- Definitional unfolding of `covMatrixVec`. -/
theorem covMatrixVec_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ι → ℝ) :
    covMatrixVec P Y = TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (Y ω))) := by rfl

/-- `WithLp.toLp 2 (Y ·)` belongs to `L²(P)` if and only if each coordinate `Y · i` does. -/
theorem memLp_toLp_two_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Y : Ω → ι → ℝ} :
    MemLp (fun ω ↦ WithLp.toLp 2 (Y ω)) 2 P ↔ ∀ i, MemLp (fun ω ↦ Y ω i) 2 P :=
  MeasureTheory.memLp_piLp_iff

/-- Entrywise evaluation of `covMatrixVec` as scalar coordinate covariance. -/
theorem covMatrixVec_apply {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {Y : Ω → ι → ℝ} (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (i j : ι) :
    covMatrixVec P Y i j = cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] := by
  let _ := Fintype.ofFinite ι
  exact ProbabilityTheory.covMatrix_map_apply (memLp_toLp_two_iff.mpr hY) i j

/-- Every covariance matrix `covMatrixVec P Y` is symmetric. -/
theorem covMatrixVec_isSymm {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) :
    (covMatrixVec P Y).IsSymm :=
  (TauCeti.isHermitian_covMatrix _).isSymm

/-- Transposing `covMatrixVec P Y` leaves it unchanged. -/
theorem covMatrixVec_transpose {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) :
    (covMatrixVec P Y)ᵀ = covMatrixVec P Y :=
  (covMatrixVec_isSymm P Y).eq

/-- The covariance matrix of a square-integrable random vector under a finite measure is positive
semidefinite. -/
theorem covMatrixVec_posSemidef {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ι → ℝ}
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) :
    (covMatrixVec P Y).PosSemidef := by
  let _ := Fintype.ofFinite ι
  exact ProbabilityTheory.posSemidef_covMatrix_map (memLp_toLp_two_iff.mpr hY)

/-- Shifting by a deterministic vector on the left leaves `covMatrixVec` unchanged. -/
theorem covMatrixVec_const_add {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ}
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (c : ι → ℝ) :
    covMatrixVec P (fun ω ↦ c + Y ω) = covMatrixVec P Y := by
  have hcY : ∀ i, MemLp (fun ω ↦ (c + Y ω) i) 2 P := fun i ↦ (memLp_const (c i)).add (hY i)
  ext i j
  rw [covMatrixVec_apply hcY i j, covMatrixVec_apply hY i j]
  simp only [Pi.add_apply]
  rw [covariance_const_add_left ((hY i).integrable one_le_two),
    covariance_const_add_right ((hY j).integrable one_le_two)]

/-- Shifting by a deterministic vector on the right leaves `covMatrixVec` unchanged. -/
theorem covMatrixVec_add_const {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ}
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (c : ι → ℝ) :
    covMatrixVec P (fun ω ↦ Y ω + c) = covMatrixVec P Y := by
  have hYc : ∀ i, MemLp (fun ω ↦ (Y ω + c) i) 2 P := fun i ↦ (hY i).add (memLp_const (c i))
  ext i j
  rw [covMatrixVec_apply hYc i j, covMatrixVec_apply hY i j]
  simp only [Pi.add_apply]
  rw [covariance_add_const_left ((hY i).integrable one_le_two),
    covariance_add_const_right ((hY j).integrable one_le_two)]

/-- Scaling a square-integrable random vector by `c : ℝ` scales `covMatrixVec` by `c ^ 2`. -/
theorem covMatrixVec_smul {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} (c : ℝ) {Y : Ω → ι → ℝ} (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) :
    covMatrixVec P (fun ω ↦ c • Y ω) = (c ^ 2) • covMatrixVec P Y := by
  have hcY : ∀ i, MemLp (fun ω ↦ (c • Y ω) i) 2 P := fun i ↦ (hY i).const_mul c
  ext i j
  rw [covMatrixVec_apply hcY i j, Matrix.smul_apply, covMatrixVec_apply hY i j, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Congruence formula for the covariance matrix of a linear transformation `A *ᵥ Y`. -/
theorem covMatrixVec_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Finite κ]
    {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix κ ι ℝ) {Y : Ω → ι → ℝ}
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) :
    covMatrixVec P (fun ω ↦ A *ᵥ Y ω) = A * covMatrixVec P Y * Aᵀ := by
  let _ := Fintype.ofFinite κ
  have hAY : ∀ k, MemLp (fun ω ↦ (A *ᵥ Y ω) k) 2 P := memLp_mulVec_coord A hY
  ext k l
  rw [covMatrixVec_apply hAY k l]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hY i).const_mul (A k i))
    (fun j ↦ (hY j).const_mul (A l j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, covMatrixVec_apply hY]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end CovMatrixVec

/-! ### 3. Cross-Covariance Matrices and Independence Additivity -/

section CrossCovMatrixVec

/-- Coordinatewise cross-covariance matrix `cov[Y · i, Z · j; P]` of two random vectors. -/
noncomputable def crossCovMatrixVec {Ω ι κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) (Z : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ Y ω i, fun ω ↦ Z ω j; P]

/-- Definitional unfolding of `crossCovMatrixVec`. -/
theorem crossCovMatrixVec_def {Ω ι κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) (Z : Ω → κ → ℝ) :
    crossCovMatrixVec P Y Z =
      Matrix.of fun i j ↦ cov[fun ω ↦ Y ω i, fun ω ↦ Z ω j; P] := by rfl

/-- Entrywise evaluation of `crossCovMatrixVec`. -/
@[simp]
theorem crossCovMatrixVec_apply {Ω ι κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ι → ℝ) (Z : Ω → κ → ℝ) (i : ι) (j : κ) :
    crossCovMatrixVec P Y Z i j = cov[fun ω ↦ Y ω i, fun ω ↦ Z ω j; P] := by rfl

/-- Independent square-integrable random vectors have zero cross-covariance matrix. -/
theorem crossCovMatrixVec_eq_zero_of_indep {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℝ} {Z : Ω → κ → ℝ} (hind : Y ⟂ᵢ[P] Z)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 P) :
    crossCovMatrixVec P Y Z = 0 := by
  ext i j
  simp only [crossCovMatrixVec_apply, Matrix.zero_apply]
  exact (hind.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
    (hY i) (hZ j)

/-- Covariance matrix of the sum of two independent square-integrable random vectors. -/
theorem covMatrixVec_add_of_indep {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y Z : Ω → ι → ℝ} (hind : Y ⟂ᵢ[P] Z)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) :
    covMatrixVec P (fun ω ↦ Y ω + Z ω) = covMatrixVec P Y + covMatrixVec P Z := by
  have hYZ : ∀ i, MemLp (fun ω ↦ (Y ω + Z ω) i) 2 P := fun i ↦ (hY i).add (hZ i)
  have hcross₁ : crossCovMatrixVec P Y Z = 0 := crossCovMatrixVec_eq_zero_of_indep hind hY hZ
  have hcross₂ : crossCovMatrixVec P Z Y = 0 :=
    crossCovMatrixVec_eq_zero_of_indep hind.symm hZ hY
  ext i j
  rw [covMatrixVec_apply hYZ i j, Matrix.add_apply, covMatrixVec_apply hY i j,
    covMatrixVec_apply hZ i j]
  have hsum : cov[fun ω ↦ (Y ω + Z ω) i, fun ω ↦ (Y ω + Z ω) j; P] =
      cov[(fun ω ↦ Y ω i) + (fun ω ↦ Z ω i), (fun ω ↦ Y ω j) + (fun ω ↦ Z ω j); P] := rfl
  rw [hsum, covariance_add_left (hY i) (hZ i) ((hY j).add (hZ j)),
    covariance_add_right (hY i) (hY j) (hZ j),
    covariance_add_right (hZ i) (hY j) (hZ j)]
  have h12 : cov[fun ω ↦ Y ω i, fun ω ↦ Z ω j; P] = 0 := by
    simpa only [crossCovMatrixVec_apply, Matrix.zero_apply] using
      congrFun (congrFun hcross₁ i) j
  have h21 : cov[fun ω ↦ Z ω i, fun ω ↦ Y ω j; P] = 0 := by
    simpa only [crossCovMatrixVec_apply, Matrix.zero_apply] using
      congrFun (congrFun hcross₂ i) j
  rw [h12, h21, add_zero, zero_add]

/-- Covariance matrix of `A *ᵥ Y + B *ᵥ Z` for independent square-integrable vectors `Y, Z`. -/
theorem covMatrixVec_mulVec_add_mulVec_of_indep {Ω ι κ τ : Type*} [MeasurableSpace Ω]
    [Finite ι] [Fintype κ] [Fintype τ] {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix ι κ ℝ) (B : Matrix ι τ ℝ) {Y : Ω → κ → ℝ} {Z : Ω → τ → ℝ}
    (hind : Y ⟂ᵢ[P] Z)
    (hY : ∀ k, MemLp (fun ω ↦ Y ω k) 2 P) (hZ : ∀ t, MemLp (fun ω ↦ Z ω t) 2 P) :
    covMatrixVec P (fun ω ↦ A *ᵥ Y ω + B *ᵥ Z ω) =
      A * covMatrixVec P Y * Aᵀ + B * covMatrixVec P Z * Bᵀ := by
  let _ := Fintype.ofFinite ι
  have hA_meas : Measurable (fun v : κ → ℝ ↦ A *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ by fun_prop
  have hB_meas : Measurable (fun v : τ → ℝ ↦ B *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun t _ ↦ by fun_prop
  have hind_AB : (fun ω ↦ A *ᵥ Y ω) ⟂ᵢ[P] (fun ω ↦ B *ᵥ Z ω) := hind.comp hA_meas hB_meas
  rw [covMatrixVec_add_of_indep hind_AB (memLp_mulVec_coord A hY) (memLp_mulVec_coord B hZ),
    covMatrixVec_mulVec A hY, covMatrixVec_mulVec B hZ]

end CrossCovMatrixVec

/-! ### 4. Finite Non-Vacuity Witness on `Bool × Bool` -/

section NonVacuityWitness

/-- Two-coordinate Rademacher random vector on `Bool × Bool`. -/
noncomputable def rademacherPair (p : Bool × Bool) : Fin 2 → ℝ :=
  ![rademacherBool p.1, rademacherBool p.2]

/-- Definitional characterization of `rademacherPair`. -/
theorem rademacherPair_def (p : Bool × Bool) :
    rademacherPair p = ![_root_.cond p.1 1 (-1), _root_.cond p.2 1 (-1)] := by
  simp [rademacherPair, rademacherBool_def]

/-- First coordinate of `rademacherPair`. -/
@[simp]
theorem rademacherPair_apply_zero (p : Bool × Bool) :
    rademacherPair p 0 = _root_.cond p.1 1 (-1) := by
  simp [rademacherPair_def]

/-- Second coordinate of `rademacherPair`. -/
@[simp]
theorem rademacherPair_apply_one (p : Bool × Bool) :
    rademacherPair p 1 = _root_.cond p.2 1 (-1) := by
  simp [rademacherPair_def]

/-- Non-vacuity witness on `Bool × Bool`: `rademacherPair` under `fairBoolMeasure.prod
fairBoolMeasure` has square-integrable coordinates, zero `meanVec`, and identity `covMatrixVec`. -/
theorem exists_rademacherPair_meanVec_zero_covMatrixVec_one :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P),
      (∀ i, MemLp (fun ω ↦ rademacherPair ω i) 2 P) ∧
        meanVec P rademacherPair = 0 ∧
        covMatrixVec P rademacherPair = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let P : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  have h0_eq : (fun ω : Bool × Bool ↦ rademacherPair ω 0) = fun ω ↦ rademacherBool ω.1 := by
    ext ω; simp [rademacherPair]
  have h1_eq : (fun ω : Bool × Bool ↦ rademacherPair ω 1) = fun ω ↦ rademacherBool ω.2 := by
    ext ω; simp [rademacherPair]
  have hMem : ∀ i, MemLp (fun ω ↦ rademacherPair ω i) 2 P := by
    rw [Fin.forall_fin_two, h0_eq, h1_eq]
    exact ⟨memLp_rademacherBool.comp_fst fairBoolMeasure,
      memLp_rademacherBool.comp_snd fairBoolMeasure⟩
  have hMean : meanVec P rademacherPair = 0 := by
    ext i
    rw [meanVec_apply]
    fin_cases i
    · change ∫ ω, rademacherPair ω 0 ∂P = 0
      rw [h0_eq, integral_fun_fst rademacherBool]
      simp
    · change ∫ ω, rademacherPair ω 1 ∂P = 0
      rw [h1_eq, integral_fun_snd rademacherBool]
      simp
  have hsq (b : Bool) : rademacherBool b * rademacherBool b = 1 := by
    cases b <;> simp
  have hCov : covMatrixVec P rademacherPair = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [covMatrixVec_apply hMem i j]
    fin_cases i <;> fin_cases j
    · change cov[fun ω ↦ rademacherPair ω 0, fun ω ↦ rademacherPair ω 0; P] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [h0_eq, covariance_eq_sub (memLp_rademacherBool.comp_fst fairBoolMeasure)
        (memLp_rademacherBool.comp_fst fairBoolMeasure)]
      have hmul : ((fun ω : Bool × Bool ↦ rademacherBool ω.1) *
          fun ω : Bool × Bool ↦ rademacherBool ω.1) = fun _ ↦ (1 : ℝ) := by
        ext ω; exact hsq ω.1
      rw [hmul, integral_fun_fst rademacherBool]
      simp
    · change cov[fun ω ↦ rademacherPair ω 0, fun ω ↦ rademacherPair ω 1; P] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [h0_eq, h1_eq]
      simpa using covariance_fst_snd_prod memLp_rademacherBool memLp_rademacherBool
    · change cov[fun ω ↦ rademacherPair ω 1, fun ω ↦ rademacherPair ω 0; P] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [h0_eq, h1_eq, covariance_comm]
      simpa using covariance_fst_snd_prod memLp_rademacherBool memLp_rademacherBool
    · change cov[fun ω ↦ rademacherPair ω 1, fun ω ↦ rademacherPair ω 1; P] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [h1_eq, covariance_eq_sub (memLp_rademacherBool.comp_snd fairBoolMeasure)
        (memLp_rademacherBool.comp_snd fairBoolMeasure)]
      have hmul : ((fun ω : Bool × Bool ↦ rademacherBool ω.2) *
          fun ω : Bool × Bool ↦ rademacherBool ω.2) = fun _ ↦ (1 : ℝ) := by
        ext ω; exact hsq ω.2
      rw [hmul, integral_fun_snd rademacherBool]
      simp
  exact ⟨P, hP, hMem, hMean, hCov⟩

end NonVacuityWitness

end Papers.arxiv_2110_07851

end
