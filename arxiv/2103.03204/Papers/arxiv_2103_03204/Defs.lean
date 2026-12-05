module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.MatrixModels
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Moment Assumptions, Signed-Weight Limits, and Matrix Ensembles for `arXiv:2103.03204v1`

This module re-exports the deterministic matrix models and resolvent perturbation identities from
`Papers.«arxiv-2103.03204».MatrixModels` and develops the probabilistic second-moment matrices,
quadratic-form concentration hypothesis (Assumption 1), signed-weight and second-moment weak limit
hypotheses (Assumption 2), and the finite-dimensional Rademacher isotropic witness.

## Main declarations

* `Papers.«arxiv-2103.03204».secondMomentMatrix`,
  `Papers.«arxiv-2103.03204».crossMomentMatrix`,
  `Papers.«arxiv-2103.03204».posSemidef_secondMomentMatrix`,
  `Papers.«arxiv-2103.03204».trace_secondMomentMatrix_eq`,
  `Papers.«arxiv-2103.03204».integral_dotProduct_mulVec_eq_trace`,
  `Papers.«arxiv-2103.03204».integral_dotProduct_mulVec_vecOfReal_eq_trace`.
* `Papers.«arxiv-2103.03204».HasQuadraticFormConcentration`,
  `Papers.«arxiv-2103.03204».HasQuadraticFormConcentration.eventually_variance_le`,
  `Papers.«arxiv-2103.03204».HasQuadraticFormConcentration.eventually_integral_complex_sub_sq_le`,
  `Papers.«arxiv-2103.03204».HasQuadraticFormConcentration.exists_fourth_moment_bound`.
* `Papers.«arxiv-2103.03204».SignedMeasure.realIntegral`,
  `Papers.«arxiv-2103.03204».tiltedWeightSignedMeasure`,
  `Papers.«arxiv-2103.03204».TendstoSignedMeasureWeakly`,
  `Papers.«arxiv-2103.03204».HasSignedWeightLimit`,
  `Papers.«arxiv-2103.03204».tiltedSecondMomentMeasure`,
  `Papers.«arxiv-2103.03204».HasSecondMomentWeightLimit`,
  `Papers.«arxiv-2103.03204».HasSignedWeightLimit.hasSecondMomentWeightLimit`.
* `Papers.«arxiv-2103.03204».rademacherCubeMeasure`,
  `Papers.«arxiv-2103.03204».rademacherIsotropicVec`,
  `Papers.«arxiv-2103.03204».norm_toLp_rademacherIsotropicVec_sq`,
  `Papers.«arxiv-2103.03204».secondMomentMatrix_rademacherIsotropicVec`,
  `Papers.«arxiv-2103.03204».variance_rademacherIsotropicVec_quadraticForm`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\eqref{Ayy2}`, Assumptions 1 and 2, and isotropic Rademacher verification.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204


section SecondMoments

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Second-moment matrix `Q = E[y yᵀ]` of a random vector `y : Ω → ι → ℝ`. -/
def secondMomentMatrix (P : Measure Ω) (y : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ ω, y ω i * y ω j ∂P

theorem secondMomentMatrix_def (P : Measure Ω) (y : Ω → ι → ℝ) :
    secondMomentMatrix P y = fun i j ↦ ∫ ω, y ω i * y ω j ∂P := by rfl

@[simp, grind =]
theorem secondMomentMatrix_apply (P : Measure Ω) (y : Ω → ι → ℝ) (i j : ι) :
    secondMomentMatrix P y i j = ∫ ω, y ω i * y ω j ∂P := by rfl

/-- Cross-second-moment matrix `Q^{xy} = E[x yᵀ]` of random vectors `x, y : Ω → ι → ℝ`. -/
def crossMomentMatrix (P : Measure Ω) (x y : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ ω, x ω i * y ω j ∂P

theorem crossMomentMatrix_def (P : Measure Ω) (x y : Ω → ι → ℝ) :
    crossMomentMatrix P x y = fun i j ↦ ∫ ω, x ω i * y ω j ∂P := by rfl

@[simp, grind =]
theorem crossMomentMatrix_apply (P : Measure Ω) (x y : Ω → ι → ℝ) (i j : ι) :
    crossMomentMatrix P x y i j = ∫ ω, x ω i * y ω j ∂P := by rfl

theorem secondMomentMatrix_eq_crossMomentMatrix (P : Measure Ω) (y : Ω → ι → ℝ) :
    secondMomentMatrix P y = crossMomentMatrix P y y := by rfl

@[simp, grind =]
theorem transpose_crossMomentMatrix (P : Measure Ω) (x y : Ω → ι → ℝ) :
    (crossMomentMatrix P x y)ᵀ = crossMomentMatrix P y x := by
  ext i j; simp [mul_comm]

/-- `secondMomentMatrix P y` is Hermitian (symmetric). -/
theorem isHermitian_secondMomentMatrix (P : Measure Ω) (y : Ω → ι → ℝ) :
    (secondMomentMatrix P y).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

private lemma integrable_coord_mul_of_memLp_two [Fintype ι] {P : Measure Ω}
    {x y : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hy : MemLp (fun ω ↦ WithLp.toLp 2 (y ω)) 2 P) (i j : ι) :
    Integrable (fun ω ↦ x ω i * y ω j) P :=
  (hx.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)).integrable_mul
    (hy.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j))

/-- `secondMomentMatrix P y` is positive semidefinite when `y ∈ L²(P)`. -/
theorem posSemidef_secondMomentMatrix [Fintype ι] {P : Measure Ω}
    {y : Ω → ι → ℝ} (hy : MemLp (fun ω ↦ WithLp.toLp 2 (y ω)) 2 P) :
    (secondMomentMatrix P y).PosSemidef := by
  refine ⟨isHermitian_secondMomentMatrix P y, fun u ↦ ?_⟩
  have hint : ∀ i ∈ u.support, ∀ j ∈ u.support,
      Integrable (fun ω ↦ u i * (y ω i * y ω j) * u j) P :=
    fun i _ j _ ↦ ((integrable_coord_mul_of_memLp_two hy hy i j).const_mul _).mul_const _
  have hquad :
      (∑ i ∈ u.support, ∑ j ∈ u.support, star (u i) * secondMomentMatrix P y i j * u j) =
        ∫ ω, (∑ i ∈ u.support, u i * y ω i) ^ 2 ∂P := by
    have hpt (ω : Ω) : (∑ i ∈ u.support, u i * y ω i) ^ 2 =
        ∑ i ∈ u.support, ∑ j ∈ u.support, u i * (y ω i * y ω j) * u j := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpt, integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint i hi j hj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hint i hi j hj]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_mul_const, integral_const_mul, star_trivial, secondMomentMatrix_apply]
  dsimp only [Finsupp.sum]
  rw [hquad]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Trace of `secondMomentMatrix P y` equals `∫ ω, ‖WithLp.toLp 2 (y ω)‖ ^ 2 ∂P`. -/
theorem trace_secondMomentMatrix_eq [Fintype ι] {P : Measure Ω}
    {y : Ω → ι → ℝ} (hy : MemLp (fun ω ↦ WithLp.toLp 2 (y ω)) 2 P) :
    (secondMomentMatrix P y).trace = ∫ ω, ‖WithLp.toLp 2 (y ω)‖ ^ 2 ∂P := by
  have hint (i : ι) : Integrable (fun ω ↦ y ω i * y ω i) P :=
    integrable_coord_mul_of_memLp_two hy hy i i
  simp_rw [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply, norm_toLp_two_sq]
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  exact integral_congr_ae (.of_forall fun ω ↦ Finset.sum_congr rfl fun i _ ↦ (sq (y ω i)).symm)

/-- Expectation of a real bilinear form `x ⬝ᵥ (D *ᵥ y)` equals `tr(D * E[y xᵀ])`. -/
theorem integral_dotProduct_mulVec_eq_trace [Fintype ι] {P : Measure Ω}
    {x y : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hy : MemLp (fun ω ↦ WithLp.toLp 2 (y ω)) 2 P) (D : Matrix ι ι ℝ) :
    ∫ ω, x ω ⬝ᵥ (D *ᵥ y ω) ∂P = (D * crossMomentMatrix P y x).trace := by
  have hint (i j : ι) : Integrable (fun ω ↦ x ω i * (D i j * y ω j)) P := by
    simpa [mul_left_comm] using (integrable_coord_mul_of_memLp_two hx hy i j).const_mul (D i j)
  have hpt (ω : Ω) : x ω ⬝ᵥ (D *ᵥ y ω) = ∑ i : ι, ∑ j : ι, x ω i * (D i j * y ω j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, crossMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (ω : Ω) : x ω i * (D i j * y ω j) = D i j * (y ω j * x ω i) := by ring
  simp_rw [hterm, integral_const_mul]

/-- Expectation of a complex bilinear form `vecOfReal x ⬝ᵥ (M *ᵥ vecOfReal y)` equals
`tr(M * (E[y xᵀ])_ℂ)`. -/
theorem integral_dotProduct_mulVec_vecOfReal_eq_trace [Fintype ι] {P : Measure Ω}
    {x y : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hy : MemLp (fun ω ↦ WithLp.toLp 2 (y ω)) 2 P) (M : Matrix ι ι ℂ) :
    ∫ ω, vecOfReal (x ω) ⬝ᵥ (M *ᵥ vecOfReal (y ω)) ∂P =
      (M * (crossMomentMatrix P y x).map Complex.ofReal).trace := by
  have hint (i j : ι) :
      Integrable (fun ω ↦ (x ω i : ℂ) * (M i j * (y ω j : ℂ))) P := by
    have hxy := integrable_coord_mul_of_memLp_two hx hy i j
    have hceq : (fun ω ↦ (x ω i : ℂ) * (M i j * (y ω j : ℂ))) =
        fun ω ↦ (x ω i * y ω j) • M i j := by
      ext ω; simp [Complex.real_smul]; ring
    rw [hceq]
    exact hxy.smul_const (M i j)
  have hpt (ω : Ω) :
      vecOfReal (x ω) ⬝ᵥ (M *ᵥ vecOfReal (y ω)) =
        ∑ i : ι, ∑ j : ι, (x ω i : ℂ) * (M i j * (y ω j : ℂ)) := by
    simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
  simp_rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    crossMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (ω : Ω) :
      (x ω i : ℂ) * (M i j * (y ω j : ℂ)) = M i j * (((y ω j * x ω i : ℝ) : ℂ)) := by
    push_cast; ring
  simp_rw [hterm, integral_const_mul, integral_complex_ofReal]

end SecondMoments

section AssumptionOne

/-- **Assumption 1 (Quadratic-form concentration)**: for each `n`, the `m n` random vectors
`y n α : Ω n → Fin (dim n) → ℝ` are mutually independent, belong to `L⁴`, and satisfy
`sup_α Var[(D y_α, y_α)] = o(1)` uniformly over all real matrices `D` with `‖D‖_{op} = 1`. -/
def HasQuadraticFormConcentration {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (dim m : ℕ → ℕ)
    (y : ∀ n, Fin (m n) → Ω n → Fin (dim n) → ℝ) : Prop :=
  (∀ n, iIndepFun (y n) (P n)) ∧
    (∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n)) (D : Matrix (Fin (dim n)) (Fin (dim n)) ℝ),
      ‖D‖ = 1 → variance (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) (P n) < ε)

theorem hasQuadraticFormConcentration_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (dim m : ℕ → ℕ)
    (y : ∀ n, Fin (m n) → Ω n → Fin (dim n) → ℝ) :
    HasQuadraticFormConcentration P dim m y ↔
      (∀ n, iIndepFun (y n) (P n)) ∧
        (∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n)) ∧
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n)) (D : Matrix (Fin (dim n)) (Fin (dim n)) ℝ),
          ‖D‖ = 1 → variance (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) (P n) < ε) := Iff.rfl

@[simp, grind =]
theorem hasQuadraticFormConcentration_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (dim m : ℕ → ℕ)
    (y : ∀ n, Fin (m n) → Ω n → Fin (dim n) → ℝ) :
    HasQuadraticFormConcentration P dim m y ↔
      (∀ n, iIndepFun (y n) (P n)) ∧
        (∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n)) ∧
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ (α : Fin (m n)) (D : Matrix (Fin (dim n)) (Fin (dim n)) ℝ),
          ‖D‖ = 1 → variance (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) (P n) < ε) := Iff.rfl

/-- Extension of Assumption 1 to arbitrary real matrices `D` by homogeneity of variance:
`Var[(D y_α, y_α)] ≤ ε * ‖D‖_{op}²`. -/
theorem HasQuadraticFormConcentration.eventually_variance_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {dim m : ℕ → ℕ} {y : ∀ n, Fin (m n) → Ω n → Fin (dim n) → ℝ}
    (hy : HasQuadraticFormConcentration P dim m y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (α : Fin (m n)) (D : Matrix (Fin (dim n)) (Fin (dim n)) ℝ),
      variance (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) (P n) ≤ ε * ‖D‖ ^ 2 := by
  filter_upwards [(hasQuadraticFormConcentration_def P dim m y).mp hy |>.2.2 ε hε] with n hn
  intro α D
  by_cases hD : ‖D‖ = 0
  · have hD0 : D = 0 := norm_eq_zero.mp hD
    subst hD0
    have hz : (fun ω ↦ y n α ω ⬝ᵥ ((0 : Matrix (Fin (dim n)) (Fin (dim n)) ℝ) *ᵥ y n α ω)) =
        0 := by ext ω; simp
    rw [hz, variance_zero]; positivity
  · have hpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD)
    have hunit : ‖‖D‖⁻¹ • D‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hD]
    have hvar := hn α (‖D‖⁻¹ • D) hunit
    have hscale :
        (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) =
          fun ω ↦ ‖D‖ * (y n α ω ⬝ᵥ ((‖D‖⁻¹ • D) *ᵥ y n α ω)) := by
      ext ω
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hD, one_mul]
    rw [hscale, variance_const_mul]
    exact (mul_le_mul_of_nonneg_left hvar.le (sq_nonneg ‖D‖)).trans_eq (mul_comm _ _)

/-- Extension of Assumption 1 to complex matrices `M`: splitting `M` into real and imaginary parts
yields `∫ ‖(y_α, M y_α) - E[(y_α, M y_α)]‖² ≤ 2 * ε * ‖M‖_{op}²`. -/
theorem HasQuadraticFormConcentration.eventually_integral_complex_sub_sq_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {dim m : ℕ → ℕ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (dim n) → ℝ}
    (hy : HasQuadraticFormConcentration P dim m y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (α : Fin (m n)) (M : Matrix (Fin (dim n)) (Fin (dim n)) ℂ),
      ∫ ω, ‖vecOfReal (y n α ω) ⬝ᵥ (M *ᵥ vecOfReal (y n α ω)) -
        ∫ ω', vecOfReal (y n α ω') ⬝ᵥ (M *ᵥ vecOfReal (y n α ω')) ∂(P n)‖ ^ 2
        ∂(P n) ≤ 2 * ε * ‖M‖ ^ 2 := by
  have hmem4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P dim m y).mp hy |>.2.1
  filter_upwards [hy.eventually_variance_le hε] with n hn α M
  let D₁ : Matrix (Fin (dim n)) (Fin (dim n)) ℝ := M.map Complex.re
  let D₂ : Matrix (Fin (dim n)) (Fin (dim n)) ℝ := M.map Complex.im
  let q₁ : Ω n → ℝ := fun ω ↦ y n α ω ⬝ᵥ (D₁ *ᵥ y n α ω)
  let q₂ : Ω n → ℝ := fun ω ↦ y n α ω ⬝ᵥ (D₂ *ᵥ y n α ω)
  have hmemLp_quad (D : Matrix (Fin (dim n)) (Fin (dim n)) ℝ) :
      MemLp (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) 2 (P n) := by
    have h4 := hmem4 n α
    have hcoord (i : Fin (dim n)) : MemLp (fun ω ↦ y n α ω i) 4 (P n) :=
      h4.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
    have hterm (i j : Fin (dim n)) :
        MemLp (fun ω ↦ y n α ω i * (D i j * y n α ω j)) 2 (P n) := by
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
        rw [h4, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
      have h2' : MemLp (fun ω ↦ y n α ω i * y n α ω j) 2 (P n) :=
        (hcoord i).fun_mul (hcoord j)
      simpa [mul_left_comm] using h2'.const_mul (D i j)
    have hsum : (fun ω ↦ y n α ω ⬝ᵥ (D *ᵥ y n α ω)) =
        ∑ i : Fin (dim n), ∑ j : Fin (dim n), fun ω ↦ y n α ω i * (D i j * y n α ω j) := by
      ext ω; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum]
    exact memLp_finsetSum' _ fun i _ ↦ memLp_finsetSum' _ fun j _ ↦ hterm i j
  have hq₁ : MemLp q₁ 2 (P n) := hmemLp_quad D₁
  have hq₂ : MemLp q₂ 2 (P n) := hmemLp_quad D₂
  have hq_eq (ω : Ω n) :
      vecOfReal (y n α ω) ⬝ᵥ (M *ᵥ vecOfReal (y n α ω)) =
        ((q₁ ω : ℂ) + Complex.I * (q₂ ω : ℂ)) := by
    apply Complex.ext
    · simp [q₁, D₁, dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
    · simp [q₂, D₂, dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum]
  have hint_eq :
      ∫ ω', vecOfReal (y n α ω') ⬝ᵥ (M *ᵥ vecOfReal (y n α ω')) ∂(P n) =
        ((∫ ω', q₁ ω' ∂(P n) : ℝ) : ℂ) + Complex.I * ((∫ ω', q₂ ω' ∂(P n) : ℝ) : ℂ) := by
    have hfun : (fun ω' ↦ vecOfReal (y n α ω') ⬝ᵥ (M *ᵥ vecOfReal (y n α ω'))) =
        fun ω' ↦ (q₁ ω' : ℂ) + Complex.I * (q₂ ω' : ℂ) := funext hq_eq
    have hi1 : Integrable (fun ω' ↦ (q₁ ω' : ℂ)) (P n) := (hq₁.integrable one_le_two).ofReal
    have hi2 : Integrable (fun ω' ↦ Complex.I * (q₂ ω' : ℂ)) (P n) :=
      ((hq₂.integrable one_le_two).ofReal).const_mul Complex.I
    rw [hfun, integral_add hi1 hi2, integral_complex_ofReal, integral_const_mul,
      integral_complex_ofReal]
  have hnorm_sq (ω : Ω n) :
      ‖vecOfReal (y n α ω) ⬝ᵥ (M *ᵥ vecOfReal (y n α ω)) -
        ∫ ω', vecOfReal (y n α ω') ⬝ᵥ (M *ᵥ vecOfReal (y n α ω')) ∂(P n)‖ ^ 2 =
        (q₁ ω - ∫ ω', q₁ ω' ∂(P n)) ^ 2 + (q₂ ω - ∫ ω', q₂ ω' ∂(P n)) ^ 2 := by
    rw [hq_eq, hint_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre :
        (((q₁ ω : ℂ) + Complex.I * (q₂ ω : ℂ)) -
          (((∫ ω', q₁ ω' ∂(P n) : ℝ) : ℂ) + Complex.I * ((∫ ω', q₂ ω' ∂(P n) : ℝ) : ℂ))).re =
          q₁ ω - ∫ ω', q₁ ω' ∂(P n) := by simp
    have him :
        (((q₁ ω : ℂ) + Complex.I * (q₂ ω : ℂ)) -
          (((∫ ω', q₁ ω' ∂(P n) : ℝ) : ℂ) + Complex.I * ((∫ ω', q₂ ω' ∂(P n) : ℝ) : ℂ))).im =
          q₂ ω - ∫ ω', q₂ ω' ∂(P n) := by simp
    rw [hre, him, sq, sq]
  have hsq₁ : Integrable (fun ω ↦ (q₁ ω - ∫ ω', q₁ ω' ∂(P n)) ^ 2) (P n) :=
    (memLp_two_iff_integrable_sq (hq₁.sub (memLp_const _)).aestronglyMeasurable).mp
      (hq₁.sub (memLp_const _))
  have hsq₂ : Integrable (fun ω ↦ (q₂ ω - ∫ ω', q₂ ω' ∂(P n)) ^ 2) (P n) :=
    (memLp_two_iff_integrable_sq (hq₂.sub (memLp_const _)).aestronglyMeasurable).mp
      (hq₂.sub (memLp_const _))
  simp_rw [hnorm_sq]
  rw [integral_add hsq₁ hsq₂, ← variance_eq_integral hq₁.aemeasurable,
    ← variance_eq_integral hq₂.aemeasurable]
  have hop_re : ‖D₁‖ ≤ ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    have hxC : ‖WithLp.toLp 2 (vecOfReal x.ofLp)‖ = ‖x‖ := by simp
    have hmul_le : ‖WithLp.toLp 2 (D₁ *ᵥ x.ofLp)‖ ≤
        ‖WithLp.toLp 2 (M *ᵥ vecOfReal x.ofLp)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_toLp_two_sq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hre : (D₁ *ᵥ x.ofLp) i = ((M *ᵥ vecOfReal x.ofLp) i).re := by
        simp only [D₁, Matrix.mulVec, dotProduct, Matrix.map_apply, vecOfReal_apply,
          Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hre, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
    calc
      ‖D₁.toEuclideanLin x‖ = ‖WithLp.toLp 2 (D₁ *ᵥ x.ofLp)‖ := rfl
      _ ≤ ‖WithLp.toLp 2 (M *ᵥ vecOfReal x.ofLp)‖ := hmul_le
      _ ≤ ‖M‖ * ‖WithLp.toLp 2 (vecOfReal x.ofLp)‖ :=
        M.l2_opNorm_mulVec (WithLp.toLp 2 (vecOfReal x.ofLp))
      _ = ‖M‖ * ‖x‖ := by rw [hxC]
  have hop_im : ‖D₂‖ ≤ ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    have hxC : ‖WithLp.toLp 2 (vecOfReal x.ofLp)‖ = ‖x‖ := by simp
    have hmul_le : ‖WithLp.toLp 2 (D₂ *ᵥ x.ofLp)‖ ≤
        ‖WithLp.toLp 2 (M *ᵥ vecOfReal x.ofLp)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_toLp_two_sq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have him : (D₂ *ᵥ x.ofLp) i = ((M *ᵥ vecOfReal x.ofLp) i).im := by
        simp only [D₂, Matrix.mulVec, dotProduct, Matrix.map_apply, vecOfReal_apply,
          Complex.im_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [him, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_im_le_norm _)
    calc
      ‖D₂.toEuclideanLin x‖ = ‖WithLp.toLp 2 (D₂ *ᵥ x.ofLp)‖ := rfl
      _ ≤ ‖WithLp.toLp 2 (M *ᵥ vecOfReal x.ofLp)‖ := hmul_le
      _ ≤ ‖M‖ * ‖WithLp.toLp 2 (vecOfReal x.ofLp)‖ :=
        M.l2_opNorm_mulVec (WithLp.toLp 2 (vecOfReal x.ofLp))
      _ = ‖M‖ * ‖x‖ := by rw [hxC]
  have hv₁ : variance q₁ (P n) ≤ ε * ‖M‖ ^ 2 :=
    (hn α D₁).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg D₁) (norm_nonneg M)).mpr hop_re) hε.le)
  have hv₂ : variance q₂ (P n) ≤ ε * ‖M‖ ^ 2 :=
    (hn α D₂).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg D₂) (norm_nonneg M)).mpr hop_im) hε.le)
  linarith

/-- Uniform fourth-moment bound `∃ C₄, ∀ n α, ∫ ‖y_{n,α}‖₂⁴ ≤ C₄` derived from Assumption 1
with `D = 1` whenever `sup_α |tr Q_{n,α} - a| = o(1)`. -/
theorem HasQuadraticFormConcentration.exists_fourth_moment_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {dim m : ℕ → ℕ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (dim n) → ℝ}
    (hy : HasQuadraticFormConcentration P dim m y) (a : ℝ)
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - a|) atTop (𝓝 0)) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ n (α : Fin (m n)), ∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n) ≤ C₄ := by
  have hmem4 : ∀ n α, MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 4 (P n) :=
    (hasQuadraticFormConcentration_def P dim m y).mp hy |>.2.1
  have hv1 := hy.eventually_variance_le zero_lt_one
  have htr1 : ∀ᶠ n in atTop, ∀ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - a| ≤ 1 := by
    filter_upwards [htr.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn α
    have hle : |(secondMomentMatrix (P n) (y n α)).trace - a| ≤
        ⨆ β : Fin (m n), |(secondMomentMatrix (P n) (y n β)).trace - a| :=
      le_ciSup (Finite.bddAbove_range (fun β : Fin (m n) ↦
        |(secondMomentMatrix (P n) (y n β)).trace - a|)) α
    have hball : ⨆ β : Fin (m n), |(secondMomentMatrix (P n) (y n β)).trace - a| < 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hn
      · exact hn
      · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    exact hle.trans hball.le
  obtain ⟨N, hN⟩ := (hv1.and htr1).exists_forall_of_atTop
  have htail (n : ℕ) (hn : N ≤ n) (α : Fin (m n)) :
      ∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n) ≤ 1 + (|a| + 1) ^ 2 := by
    have h4 := hmem4 n α
    have h2 : MemLp (fun ω ↦ WithLp.toLp 2 (y n α ω)) 2 (P n) := h4.mono_exponent (by norm_num)
    have hnorm_sq_eq (ω : Ω n) :
        ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 = y n α ω ⬝ᵥ ((1 : Matrix (Fin (dim n)) (Fin (dim n)) ℝ) *ᵥ
          y n α ω) := by
      rw [Matrix.one_mulVec, norm_toLp_two_sq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ sq (y n α ω i)
    have hmem_sq : MemLp (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2) 2 (P n) := by
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        have h4eq : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
        rw [h4eq, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
      have h4_norm : MemLp (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖) 4 (P n) := h4.norm
      have hmul : MemLp (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ * ‖WithLp.toLp 2 (y n α ω)‖)
          2 (P n) := h4_norm.fun_mul h4_norm
      have hsq_eq : (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ * ‖WithLp.toLp 2 (y n α ω)‖) =
          fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 := funext fun ω ↦ (sq _).symm
      rwa [hsq_eq] at hmul
    have hvar_eq :
        variance (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2) (P n) =
          ∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n) -
            (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ∂(P n)) ^ 2 := by
      rw [variance_eq_sub hmem_sq]
      congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
        simp only [Pi.pow_apply]; ring)
    have hvar_le : variance (fun ω ↦ ‖WithLp.toLp 2 (y n α ω)‖ ^ 2) (P n) ≤ 1 := by
      simp_rw [hnorm_sq_eq]
      have hv := (hN n hn).1 α 1
      have h1_le : ‖(1 : Matrix (Fin (dim n)) (Fin (dim n)) ℝ)‖ ≤ 1 :=
        Matrix.l2_opNorm_one_le
      have hsq1 : ‖(1 : Matrix (Fin (dim n)) (Fin (dim n)) ℝ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (1 : Matrix (Fin (dim n)) (Fin (dim n)) ℝ)]
      linarith
    have hmean_le : |∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ∂(P n)| ≤ |a| + 1 := by
      rw [← trace_secondMomentMatrix_eq h2]
      have htr_le := (hN n hn).2 α
      linarith [abs_sub_abs_le_abs_sub (secondMomentMatrix (P n) (y n α)).trace a]
    have hmean_sq : (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ∂(P n)) ^ 2 ≤ (|a| + 1) ^ 2 := by
      rw [← sq_abs (∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 2 ∂(P n))]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean_le 2
    linarith
  classical
  let finMax : ℝ :=
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦
      if hk : Nonempty (Fin (m k)) then
        Finset.univ.sup' ⟨Classical.arbitrary (Fin (m k)), Finset.mem_univ _⟩
          fun α ↦ ∫ ω, ‖WithLp.toLp 2 (y k α ω)‖ ^ 4 ∂(P k)
      else 0
  refine ⟨max finMax (1 + (|a| + 1) ^ 2), le_trans (by positivity) (le_max_right _ _), fun n α ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (htail n hn α).trans (le_max_right _ _)
  · have hn_lt : n < N + 1 := Nat.lt_succ_of_lt (not_le.mp hn)
    have hne : Nonempty (Fin (m n)) := ⟨α⟩
    have hle1 : ∫ ω, ‖WithLp.toLp 2 (y n α ω)‖ ^ 4 ∂(P n) ≤
        Finset.univ.sup' ⟨Classical.arbitrary (Fin (m n)), Finset.mem_univ _⟩
          fun β ↦ ∫ ω, ‖WithLp.toLp 2 (y n β ω)‖ ^ 4 ∂(P n) :=
      Finset.le_sup' (fun β ↦ ∫ ω, ‖WithLp.toLp 2 (y n β ω)‖ ^ 4 ∂(P n)) (Finset.mem_univ α)
    have hle2 :
        (if hk : Nonempty (Fin (m n)) then
          Finset.univ.sup' ⟨Classical.arbitrary (Fin (m n)), Finset.mem_univ _⟩
            fun β ↦ ∫ ω, ‖WithLp.toLp 2 (y n β ω)‖ ^ 4 ∂(P n) else 0) ≤ finMax :=
      Finset.le_sup' (f := fun k ↦ if hk : Nonempty (Fin (m k)) then
          Finset.univ.sup' ⟨Classical.arbitrary (Fin (m k)), Finset.mem_univ _⟩
            fun β ↦ ∫ ω, ‖WithLp.toLp 2 (y k β ω)‖ ^ 4 ∂(P k) else 0)
        (Finset.mem_range.mpr hn_lt)
    rw [dite_eq_left hne] at hle2
    exact (hle1.trans hle2).trans (le_max_left _ _)

end AssumptionOne

section AssumptionTwo

/-- Real integral of a function `g : ℝ → ℝ` against a `SignedMeasure ℝ` via its Jordan
decomposition: `∫ g d(s⁺) - ∫ g d(s⁻)`. -/
def SignedMeasure.realIntegral (s : SignedMeasure ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart

theorem SignedMeasure.realIntegral_def (s : SignedMeasure ℝ) (g : ℝ → ℝ) :
    SignedMeasure.realIntegral s g =
      ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart := by
  rfl

/-- Signed weight measure `w̃_n(Δ) = ratio * ∫_Δ x d(P.map ξ)` represented as the difference of two
finite positive `withDensity` measures on `ℝ`. -/
def tiltedWeightSignedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ratio : ℝ) (P : Measure Ω) (ξ : Ω → ℝ) : SignedMeasure ℝ :=
  let _ := Classical.propDecidable
  if h : 0 ≤ ratio ∧ MemLp ξ 2 P ∧ IsFiniteMeasure P then
    have _ : IsFiniteMeasure P := h.2.2
    let posM := (P.map ξ).withDensity (fun x ↦ ENNReal.ofReal (ratio * max x 0))
    let negM := (P.map ξ).withDensity (fun x ↦ ENNReal.ofReal (ratio * max (-x) 0))
    have hξ : AEMeasurable ξ P := h.2.1.aemeasurable
    have hint1 : Integrable (fun x : ℝ ↦ ratio * x) (P.map ξ) :=
      (((memLp_map_measure_iff aestronglyMeasurable_id hξ).mpr h.2.1).integrable
        one_le_two).const_mul ratio
    have hpos_fin : IsFiniteMeasure posM :=
      isFiniteMeasure_withDensity_ofReal <| by
        have h_eq : (fun x : ℝ ↦ ratio * max x 0) =ᵐ[P.map ξ] (fun x : ℝ ↦ ratio * x)⁺ := by
          filter_upwards with x
          change ratio * max x 0 = max (ratio * x) 0
          rw [mul_max_of_nonneg x 0 h.1, mul_zero]
        exact (hint1.pos_part.congr (EventuallyEq.symm h_eq)).hasFiniteIntegral
    have hneg_fin : IsFiniteMeasure negM :=
      isFiniteMeasure_withDensity_ofReal <| by
        have h_eq :
            (fun x : ℝ ↦ ratio * max (-x) 0) =ᵐ[P.map ξ] (-(fun x : ℝ ↦ ratio * x))⁺ := by
          filter_upwards with x
          change ratio * max (-x) 0 = max (-(ratio * x)) 0
          rw [← mul_neg, mul_max_of_nonneg (-x) 0 h.1, mul_zero]
        exact (hint1.neg.pos_part.congr (EventuallyEq.symm h_eq)).hasFiniteIntegral
    @Measure.toSignedMeasure ℝ _ posM hpos_fin - @Measure.toSignedMeasure ℝ _ negM hneg_fin
  else 0

theorem tiltedWeightSignedMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    {ratio : ℝ} (hr : 0 ≤ ratio) {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    tiltedWeightSignedMeasure ratio P ξ Δ = ratio * ∫ x in Δ, x ∂(P.map ξ) := by
  classical
  have hm : AEMeasurable ξ P := hξ.aemeasurable
  have hint_id : Integrable (fun x : ℝ ↦ x) (P.map ξ) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hm).mpr hξ).integrable one_le_two
  have hint : Integrable (fun x : ℝ ↦ ratio * x) (P.map ξ) := hint_id.const_mul ratio
  have heq : tiltedWeightSignedMeasure ratio P ξ =
      (P.map ξ).withDensityᵥ (fun x ↦ ratio * x) := by
    rw [tiltedWeightSignedMeasure, dite_eq_left ⟨hr, hξ, inferInstance⟩,
      withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint]
    ext s hs
    simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hs]
    have h1 : (fun x : ℝ ↦ ENNReal.ofReal (ratio * max x 0)) =
        fun x : ℝ ↦ ENNReal.ofReal (ratio * x) := by
      ext x
      have hl : 0 ≤ ratio * max x 0 := mul_nonneg hr (le_max_right _ _)
      by_cases hx : 0 ≤ x
      · rw [max_eq_left hx]
      · have hx0 : x ≤ 0 := le_of_not_ge hx
        rw [max_eq_right hx0, mul_zero, ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hr hx0)]
    have h2 : (fun x : ℝ ↦ ENNReal.ofReal (ratio * max (-x) 0)) =
        fun x : ℝ ↦ ENNReal.ofReal (-(ratio * x)) := by
      ext x
      by_cases hx : x ≤ 0
      · rw [max_eq_left (neg_nonneg.mpr hx), mul_neg]
      · have hx0 : 0 ≤ x := (not_le.mp hx).le
        rw [max_eq_right (neg_nonpos.mpr hx0), mul_zero, ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (mul_nonneg hr hx0))]
    simp_rw [h1, h2]
  rw [heq, withDensityᵥ_apply hint hΔ, integral_const_mul]

/-- Positivity of `tiltedWeightSignedMeasure` on measurable subsets of `(0, ∞)`. -/
theorem tiltedWeightSignedMeasure_nonneg_of_subset_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {ratio : ℝ} (hr : 0 ≤ ratio) {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (hsub : Δ ⊆ Ioi 0) :
    0 ≤ tiltedWeightSignedMeasure ratio P ξ Δ := by
  rw [tiltedWeightSignedMeasure_apply hr hξ hΔ]
  exact mul_nonneg hr (setIntegral_nonneg hΔ fun x hx ↦ (hsub hx).le)

/-- Nonpositivity of `tiltedWeightSignedMeasure` on measurable subsets of `(-∞, 0)`. -/
theorem tiltedWeightSignedMeasure_nonpos_of_subset_Iio {Ω : Type*} [MeasurableSpace Ω]
    {ratio : ℝ} (hr : 0 ≤ ratio) {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (hsub : Δ ⊆ Iio 0) :
    tiltedWeightSignedMeasure ratio P ξ Δ ≤ 0 := by
  rw [tiltedWeightSignedMeasure_apply hr hξ hΔ]
  exact mul_nonpos_of_nonneg_of_nonpos hr (setIntegral_nonpos hΔ fun x hx ↦ (hsub hx).le)

/-- Bounded-continuous test integration against `tiltedWeightSignedMeasure ratio P ξ`:
`realIntegral (tiltedWeightSignedMeasure ratio P ξ) g = ratio * ∫ ω, g (ξ ω) * ξ ω ∂P`. -/
theorem realIntegral_tiltedWeightSignedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ratio : ℝ} (hr : 0 ≤ ratio) {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) (g : BoundedContinuousFunction ℝ ℝ) :
    SignedMeasure.realIntegral (tiltedWeightSignedMeasure ratio P ξ) g =
      ratio * ∫ ω, g (ξ ω) * ξ ω ∂P := by
  classical
  have hm : AEMeasurable ξ P := hξ.aemeasurable
  have hint_id : Integrable (fun x : ℝ ↦ x) (P.map ξ) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hm).mpr hξ).integrable one_le_two
  let fpos : ℝ → ℝ := fun x ↦ ratio * max x 0
  let fneg : ℝ → ℝ := fun x ↦ ratio * max (-x) 0
  let posM := (P.map ξ).withDensity (fun x ↦ ENNReal.ofReal (fpos x))
  let negM := (P.map ξ).withDensity (fun x ↦ ENNReal.ofReal (fneg x))
  have hfpos_int : Integrable fpos (P.map ξ) :=
    (hint_id.pos_part.const_mul ratio).congr (.of_forall fun x ↦ by
      simp [fpos, mul_max_of_nonneg _ _ hr])
  have hfneg_int : Integrable fneg (P.map ξ) :=
    (hint_id.neg.pos_part.const_mul ratio).congr (.of_forall fun x ↦ by
      simp [fneg, mul_max_of_nonneg _ _ hr])
  have hpos_fin : IsFiniteMeasure posM :=
    isFiniteMeasure_withDensity_ofReal hfpos_int.hasFiniteIntegral
  have hneg_fin : IsFiniteMeasure negM :=
    isFiniteMeasure_withDensity_ofReal hfneg_int.hasFiniteIntegral
  have hs_eq : tiltedWeightSignedMeasure ratio P ξ =
      (@Measure.toSignedMeasure ℝ _ posM hpos_fin -
        @Measure.toSignedMeasure ℝ _ negM hneg_fin) := by
    rw [tiltedWeightSignedMeasure, dite_eq_left ⟨hr, hξ, inferInstance⟩]
  have hsing : posM ⟂ₘ negM := by
    refine ⟨Iic 0, measurableSet_Iic, ?_, ?_⟩
    · rw [withDensity_apply _ measurableSet_Iic,
        setLIntegral_eq_zero_iff measurableSet_Iic (by fun_prop)]
      filter_upwards with x hx
      have hx0 : max x 0 = 0 := max_eq_right hx
      simp [fpos, hx0]
    · rw [withDensity_apply _ measurableSet_Iic.compl,
        setLIntegral_eq_zero_iff measurableSet_Iic.compl (by fun_prop)]
      filter_upwards with x hx
      have hgt : 0 < x := by
        change x ∉ Iic 0 at hx
        exact not_le.mp hx
      have hneg0 : max (-x) 0 = 0 := max_eq_right (by linarith)
      simp [fneg, hneg0]
  have hjor : (tiltedWeightSignedMeasure ratio P ξ).toJordanDecomposition =
      ⟨posM, negM, hsing⟩ := by
    apply SignedMeasure.toJordanDecomposition_eq
    rw [hs_eq, JordanDecomposition.toSignedMeasure]
  rw [SignedMeasure.realIntegral_def, hjor]
  have hI1 : ∫ x, g x ∂posM = ∫ x, fpos x * g x ∂(P.map ξ) := by
    have hnn : ∀ x, 0 ≤ fpos x := fun x ↦ mul_nonneg hr (le_max_right _ _)
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul])
  have hI2 : ∫ x, g x ∂negM = ∫ x, fneg x * g x ∂(P.map ξ) := by
    have hnn : ∀ x, 0 ≤ fneg x := fun x ↦ mul_nonneg hr (le_max_right _ _)
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul])
  have hfg1 : Integrable (fun x ↦ fpos x * g x) (P.map ξ) :=
    (hfpos_int.bdd_mul (g.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ g.norm_coe_le_norm x)).congr (.of_forall fun x ↦ by ring)
  have hfg2 : Integrable (fun x ↦ fneg x * g x) (P.map ξ) :=
    (hfneg_int.bdd_mul (g.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ g.norm_coe_le_norm x)).congr (.of_forall fun x ↦ by ring)
  rw [hI1, hI2, ← integral_sub hfg1 hfg2]
  have hdiff (x : ℝ) : fpos x * g x - fneg x * g x = ratio * (g x * x) := by
    dsimp only [fpos, fneg]
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  simp_rw [hdiff, integral_const_mul]
  congr 1
  exact integral_map hm (by fun_prop)

/-- Weak convergence of signed measures on `ℝ` tested against bounded continuous functions. -/
def TendstoSignedMeasureWeakly (s : ℕ → SignedMeasure ℝ) (ws : SignedMeasure ℝ) : Prop :=
  ∀ φ : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n ↦ SignedMeasure.realIntegral (s n) φ) atTop
      (𝓝 (SignedMeasure.realIntegral ws φ))

theorem tendstoSignedMeasureWeakly_def (s : ℕ → SignedMeasure ℝ) (ws : SignedMeasure ℝ) :
    TendstoSignedMeasureWeakly s ws ↔
      ∀ φ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n ↦ SignedMeasure.realIntegral (s n) φ) atTop
          (𝓝 (SignedMeasure.realIntegral ws φ)) := Iff.rfl

/-- **Assumption 2 (Signed weight limit)**: for each `n`, `(ξ n α)_α` are i.i.d. copies of
`ξ₀ n ∈ L⁴`, the tilted signed measures `tiltedWeightSignedMeasure ((m n)/(n+1)) (P n) (ξ₀ n)`
converge weakly to a finite signed measure `ws`, and the moment sequence `(m n / (n + 1)) *
E[|ξ₀ n|^(p + 1)]` is uniformly bounded for `p ∈ {1, 2, 3}`. -/
def HasSignedWeightLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (m : ℕ → ℕ) (ξ : ∀ n, Fin (m n) → Ω n → ℝ)
    (ξ₀ : ∀ n, Ω n → ℝ) (ws : SignedMeasure ℝ) : Prop :=
  (∀ n, iIndepFun (ξ n) (P n)) ∧
    (∀ n α, IdentDistrib (ξ n α) (ξ₀ n) (P n) (P n)) ∧
    (∀ n, MemLp (ξ₀ n) 4 (P n)) ∧
    TendstoSignedMeasureWeakly
      (fun n ↦ tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)) ws ∧
    (∃ M : ℝ, ∀ n, ∀ p ∈ ({1, 2, 3} : Finset ℕ),
      ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, |ξ₀ n ω| ^ (p + 1) ∂(P n) ≤ M)

theorem hasSignedWeightLimit_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (m : ℕ → ℕ) (ξ : ∀ n, Fin (m n) → Ω n → ℝ)
    (ξ₀ : ∀ n, Ω n → ℝ) (ws : SignedMeasure ℝ) :
    HasSignedWeightLimit P m ξ ξ₀ ws ↔
      (∀ n, iIndepFun (ξ n) (P n)) ∧
        (∀ n α, IdentDistrib (ξ n α) (ξ₀ n) (P n) (P n)) ∧
        (∀ n, MemLp (ξ₀ n) 4 (P n)) ∧
        TendstoSignedMeasureWeakly
          (fun n ↦ tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)) ws ∧
        (∃ M : ℝ, ∀ n, ∀ p ∈ ({1, 2, 3} : Finset ℕ),
          ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, |ξ₀ n ω| ^ (p + 1) ∂(P n) ≤ M) := Iff.rfl

/-- Second-moment tilted measure `ratio * x² d(P.map ξ)(x)` on `ℝ`. -/
def tiltedSecondMomentMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ratio : ℝ) (P : Measure Ω) (ξ : Ω → ℝ) : Measure ℝ :=
  (P.map ξ).withDensity (fun x ↦ ENNReal.ofReal (ratio * x ^ 2))

theorem tiltedSecondMomentMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (ratio : ℝ) (P : Measure Ω) (ξ : Ω → ℝ) :
    tiltedSecondMomentMeasure ratio P ξ =
      (P.map ξ).withDensity (fun x ↦ ENNReal.ofReal (ratio * x ^ 2)) := by rfl

/-- Weak second-moment formulation of Assumption 2: `(m n / (n + 1)) * E[ξ₀ n] → c₁` and the
positive second-moment tilted measures `tiltedSecondMomentMeasure ((m n)/(n+1)) (P n) (ξ₀ n)`
converge weakly to a finite measure `μ` on `ℝ`, with bounded moments for `p ∈ {1, 2, 3}`. -/
def HasSecondMomentWeightLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (m : ℕ → ℕ) (ξ : ∀ n, Fin (m n) → Ω n → ℝ)
    (ξ₀ : ∀ n, Ω n → ℝ) (c₁ : ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    (∀ n, iIndepFun (ξ n) (P n)) ∧
    (∀ n α, IdentDistrib (ξ n α) (ξ₀ n) (P n) (P n)) ∧
    (∀ n, MemLp (ξ₀ n) 4 (P n)) ∧
    Tendsto (fun n ↦ ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ₀ n ω ∂(P n)) atTop (𝓝 c₁) ∧
    (∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ ∫ x, φ x ∂tiltedSecondMomentMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n))
        atTop (𝓝 (∫ x, φ x ∂μ))) ∧
    (∃ M : ℝ, ∀ n, ∀ p ∈ ({1, 2, 3} : Finset ℕ),
      ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, |ξ₀ n ω| ^ (p + 1) ∂(P n) ≤ M)

/-- Any family satisfying `HasSignedWeightLimit` with limit signed measure `ws` satisfies
`HasSecondMomentWeightLimit` with `c₁ = ws Set.univ` and `μ` obtained from the signed weak limit
whenever `ws` has finite first moment `∫ |x| d|ws| < ∞`. -/
theorem HasSignedWeightLimit.hasSecondMomentWeightLimit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    (h : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hfin : ∫⁻ x, ENNReal.ofReal |x| ∂ws.totalVariation ≠ ⊤)
    (hconv : ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ ∫ x, φ x ∂tiltedSecondMomentMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n))
        atTop (𝓝 (∫ x, φ x ∂(ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|))))) :
    HasSecondMomentWeightLimit P m ξ ξ₀ (ws Set.univ)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) := by
  have hμ_fin : IsFiniteMeasure (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) :=
    isFiniteMeasure_withDensity hfin
  refine ⟨hμ_fin, h.1, h.2.1, h.2.2.1, ?_, hconv, h.2.2.2.2⟩
  have h1 := h.2.2.2.1 (BoundedContinuousFunction.const ℝ (1 : ℝ))
  have hlhs (n : ℕ) :
      SignedMeasure.realIntegral
          (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n))
          (BoundedContinuousFunction.const ℝ (1 : ℝ)) =
        ((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, ξ₀ n ω ∂(P n) := by
    rw [realIntegral_tiltedWeightSignedMeasure (by positivity)
      ((h.2.2.1 n).mono_exponent (by norm_num))]
    simp
  have hrhs :
      SignedMeasure.realIntegral ws (BoundedContinuousFunction.const ℝ (1 : ℝ)) = ws Set.univ := by
    rw [SignedMeasure.realIntegral_def,
      ws.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
    simp [measureReal_def]
  simp_rw [hlhs, hrhs] at h1
  exact h1

end AssumptionTwo

section RademacherWitness

/-- Discrete uniform probability measure on the `d`-dimensional boolean cube `Fin d → Bool`. -/
def rademacherCubeMeasure (d : ℕ) : Measure (Fin d → Bool) :=
  Measure.pi fun _ : Fin d ↦ Measure.uniformOfFinset Finset.univ

private instance instIsProbabilityMeasure_uniformBool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  refine ⟨?_⟩
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [Measure.uniformOfFinset, huniv, Finset.sum_pair (by decide), add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  norm_num [ENNReal.inv_two_add_inv_two]

instance instIsProbabilityMeasure_rademacherCube (d : ℕ) :
    IsProbabilityMeasure (rademacherCubeMeasure d) := by
  rw [rademacherCubeMeasure]
  infer_instance

/-- Normalized isotropic Rademacher vector `v_i(ω) = (±1) / √d` on `Fin d → Bool`. -/
def rademacherIsotropicVec (d : ℕ) (ω : Fin d → Bool) (i : Fin d) : ℝ :=
  (if ω i then (1 : ℝ) else -1) / Real.sqrt d

theorem rademacherIsotropicVec_def (d : ℕ) (ω : Fin d → Bool) (i : Fin d) :
    rademacherIsotropicVec d ω i = (if ω i then (1 : ℝ) else -1) / Real.sqrt d := by rfl

@[simp, grind =]
theorem rademacherIsotropicVec_apply (d : ℕ) (ω : Fin d → Bool) (i : Fin d) :
    rademacherIsotropicVec d ω i = (if ω i then (1 : ℝ) else -1) / Real.sqrt d := by rfl

/-- Squared Euclidean `ℓ²` norm of `rademacherIsotropicVec d ω` equals `1` for `d ≠ 0`. -/
theorem norm_toLp_rademacherIsotropicVec_sq {d : ℕ} (hd : d ≠ 0) (ω : Fin d → Bool) :
    ‖WithLp.toLp 2 (rademacherIsotropicVec d ω)‖ ^ 2 = 1 := by
  rw [norm_toLp_two_sq]
  have hsq (i : Fin d) : rademacherIsotropicVec d ω i ^ 2 = (d : ℝ)⁻¹ := by
    rw [rademacherIsotropicVec_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), inv_eq_one_div]
    cases ω i <;> norm_num
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd)

private lemma rademacher_coord_integral {d : ℕ} (f : Bool → ℝ) (i : Fin d) :
    ∫ ω, f (ω i) ∂rademacherCubeMeasure d = (f true + f false) / 2 := by
  rw [rademacherCubeMeasure]
  have hev := measurePreserving_eval
    (fun _ : Fin d ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) i
  have hmap : ∫ x, f x ∂Measure.uniformOfFinset (Finset.univ : Finset Bool) =
      ∫ ω : Fin d → Bool, f (ω i)
        ∂Measure.pi (fun _ : Fin d ↦ Measure.uniformOfFinset Finset.univ) := by
    conv_lhs => rw [← hev.map_eq]
    exact integral_map (β := Bool)
      (Measurable.of_discrete (f := Function.eval i)).aemeasurable .of_discrete
  rw [← hmap, integral_fintype (μ := Measure.uniformOfFinset (Finset.univ : Finset Bool))
    (f := f) .of_finite]
  have ht : (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {true} = 1 / 2 := by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    norm_num
  have hf : (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {false} = 1 / 2 := by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    norm_num
  have hsum : ∑ a : Bool, (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {a} • f a =
      (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    rw [Fintype.sum_bool, ht, hf, smul_eq_mul, smul_eq_mul]
  rw [hsum]; ring

private lemma rademacher_pair_integral {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (f g : Bool → ℝ) :
    ∫ ω, f (ω i) * g (ω j) ∂rademacherCubeMeasure d =
      ((f true + f false) / 2) * ((g true + g false) / 2) := by
  have hind : iIndepFun (fun k (ω : Fin d → Bool) ↦ ω k) (rademacherCubeMeasure d) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hij_ind : (fun ω : Fin d → Bool ↦ f (ω i)) ⟂ᵢ[rademacherCubeMeasure d]
      fun ω : Fin d → Bool ↦ g (ω j) :=
    (hind.indepFun hij).comp measurable_from_top measurable_from_top
  have hmul := hij_ind.integral_mul_eq_mul_integral .of_discrete .of_discrete
  change ∫ ω, f (ω i) * g (ω j) ∂rademacherCubeMeasure d =
    (∫ ω, f (ω i) ∂rademacherCubeMeasure d) * ∫ ω, g (ω j) ∂rademacherCubeMeasure d at hmul
  rw [hmul, rademacher_coord_integral f i, rademacher_coord_integral g j]

/-- `rademacherIsotropicVec d` is isotropic: `E[v vᵀ] = d⁻¹ • 1`. -/
theorem secondMomentMatrix_rademacherIsotropicVec (d : ℕ) :
    secondMomentMatrix (rademacherCubeMeasure d) (rademacherIsotropicVec d) = (d : ℝ)⁻¹ • 1 := by
  ext i j
  rw [secondMomentMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hpt (ω : Fin d → Bool) :
        rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω i = (d : ℝ)⁻¹ := by
      rw [← sq, rademacherIsotropicVec_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg d),
        inv_eq_one_div]
      cases ω i <;> norm_num
    simp_rw [hpt, integral_const, probReal_univ, one_smul]; simp
  · simp only [hij, ↓reduceIte, mul_zero]
    have hpt (ω : Fin d → Bool) :
        rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j =
          ((if ω i then (1 : ℝ) else -1) / Real.sqrt d) *
            ((if ω j then (1 : ℝ) else -1) / Real.sqrt d) := rfl
    simp_rw [hpt]
    rw [rademacher_pair_integral hij (fun b ↦ (if b then (1 : ℝ) else -1) / Real.sqrt d)
      (fun b ↦ (if b then (1 : ℝ) else -1) / Real.sqrt d)]
    have h0 : (((if true then (1 : ℝ) else -1) / Real.sqrt d +
        (if false then (1 : ℝ) else -1) / Real.sqrt d) / 2) = 0 := by
      simp; ring
    rw [h0, zero_mul]

/-- Quadratic-form variance bound for `rademacherIsotropicVec d`:
`Var[(D v, v)] ≤ 2 * ‖D‖_{op}² / d`. -/
theorem variance_rademacherIsotropicVec_quadraticForm (d : ℕ) (D : Matrix (Fin d) (Fin d) ℝ) :
    variance (fun ω ↦ rademacherIsotropicVec d ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec d ω))
      (rademacherCubeMeasure d) ≤ 2 * ‖D‖ ^ 2 / d := by
  by_cases hd : d = 0
  · subst hd
    have hconst :
        (fun ω : Fin 0 → Bool ↦
          rademacherIsotropicVec 0 ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec 0 ω)) = 0 := by
      ext ω; simp [dotProduct]
    rw [hconst, variance_zero]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  let s : Fin d → Fin d → ℝ := fun i j ↦ (D i j + D j i) / 2
  have hsymm (i j : Fin d) : s i j = s j i := by dsimp only [s]; ring
  have hquad_eq (ω : Fin d → Bool) :
      rademacherIsotropicVec d ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec d ω) =
        (d : ℝ)⁻¹ * ∑ i : Fin d, D i i +
          (d : ℝ)⁻¹ * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            s i j * (if ω i then (1 : ℝ) else -1) * (if ω j then (1 : ℝ) else -1) := by
    have hsplit : rademacherIsotropicVec d ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec d ω) =
        ∑ i : Fin d, ∑ j : Fin d,
          D i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have hsymm_sum :
        (∑ i : Fin d, ∑ j : Fin d,
          D i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j) =
          ∑ i : Fin d, ∑ j : Fin d,
            s i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j := by
      have h1 : (∑ i : Fin d, ∑ j : Fin d,
          D i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j) =
          ∑ i : Fin d, ∑ j : Fin d,
            D j i * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h2eq :
          2 * ∑ i : Fin d, ∑ j : Fin d,
              s i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j =
            ∑ i : Fin d, ∑ j : Fin d,
              D i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j +
            ∑ i : Fin d, ∑ j : Fin d,
              D j i * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [s]; ring
      linarith
    rw [hsymm_sum]
    have hdiag_off (i : Fin d) :
        ∑ j : Fin d, s i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j =
          D i i * (d : ℝ)⁻¹ + ∑ j ∈ Finset.univ.erase i,
            s i j * rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      have hsq : rademacherIsotropicVec d ω i * rademacherIsotropicVec d ω i = (d : ℝ)⁻¹ := by
        rw [← sq, rademacherIsotropicVec_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg d),
          inv_eq_one_div]
        cases ω i <;> norm_num
      dsimp only [s]; rw [mul_assoc, hsq]; ring
    simp_rw [hdiag_off, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ (d : ℝ)⁻¹]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rademacherIsotropicVec_apply, div_eq_mul_inv]
    have hsq : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    calc
      s i j * ((if ω i then (1 : ℝ) else -1) * (Real.sqrt d)⁻¹) *
          ((if ω j then (1 : ℝ) else -1) * (Real.sqrt d)⁻¹)
          = ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) *
              (s i j * (if ω i then (1 : ℝ) else -1) * (if ω j then (1 : ℝ) else -1)) := by ring
      _ = (d : ℝ)⁻¹ * (s i j * (if ω i then (1 : ℝ) else -1) *
            (if ω j then (1 : ℝ) else -1)) := by rw [hsq]
  let c₀ : ℝ := (d : ℝ)⁻¹ * ∑ i : Fin d, D i i
  let off : (Fin d → Bool) → ℝ := fun ω ↦
    ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      s i j * (if ω i then (1 : ℝ) else -1) * (if ω j then (1 : ℝ) else -1)
  have hfun_eq :
      (fun ω ↦ rademacherIsotropicVec d ω ⬝ᵥ (D *ᵥ rademacherIsotropicVec d ω)) =
        fun ω ↦ c₀ + (d : ℝ)⁻¹ * off ω := funext hquad_eq
  rw [hfun_eq, variance_const_add .of_discrete, variance_const_mul]
  have hoff_mean : ∫ ω, off ω ∂rademacherCubeMeasure d = 0 := by
    dsimp only [off]
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hm : (fun ω : Fin d → Bool ↦
        s i j * (if ω i then (1 : ℝ) else -1) * (if ω j then (1 : ℝ) else -1)) =
        fun ω ↦ s i j * ((if ω i then (1 : ℝ) else -1) * (if ω j then (1 : ℝ) else -1)) := by
      ext ω; ring
    rw [hm, integral_const_mul, rademacher_pair_integral hij (fun b ↦ if b then (1 : ℝ) else -1)
      (fun b ↦ if b then (1 : ℝ) else -1)]
    norm_num
  have hvar_off :
      variance off (rademacherCubeMeasure d) = ∫ ω, off ω ^ 2 ∂rademacherCubeMeasure d := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x ↦ |off x|
    have hmem2 : MemLp off 2 (rademacherCubeMeasure d) :=
      memLp_of_bounded (a := -B) (b := B) (.of_forall fun ω ↦
        abs_le.mp (Finset.le_sup' (fun x ↦ |off x|) (Finset.mem_univ ω))) .of_discrete 2
    rw [variance_eq_sub hmem2, hoff_mean, zero_pow (by norm_num), sub_zero]; rfl
  have h4_term (i₁ j₁ i₂ j₂ : Fin d) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
      ∫ ω, ((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
          ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1))
          ∂rademacherCubeMeasure d =
        if ({i₁, j₁} : Finset (Fin d)) = {i₂, j₂} then 1 else 0 := by
    let ε (k : Fin d) (ω : Fin d → Bool) : ℝ := if ω k then (1 : ℝ) else -1
    have hε_sq (k : Fin d) (ω : Fin d → Bool) : ε k ω * ε k ω = 1 := by
      dsimp only [ε]; cases ω k <;> norm_num
    by_cases hset : ({i₁, j₁} : Finset (Fin d)) = {i₂, j₂}
    · rw [ite_eq_left hset]
      have hmem1 : i₁ ∈ ({i₂, j₂} : Finset (Fin d)) := by rw [← hset]; simp
      have hmem2 : j₁ ∈ ({i₂, j₂} : Finset (Fin d)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with hi_eq | hi_eq <;> rcases hmem2 with hj_eq | hj_eq
      · exact absurd (hi_eq.trans hj_eq.symm) h₁
      · have h1 (ω : Fin d → Bool) :
            ((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
              ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1)) = 1 := by
          rw [← hi_eq, ← hj_eq]
          change (ε i₁ ω * ε j₁ ω) * (ε i₁ ω * ε j₁ ω) = 1
          calc (ε i₁ ω * ε j₁ ω) * (ε i₁ ω * ε j₁ ω)
              = (ε i₁ ω * ε i₁ ω) * (ε j₁ ω * ε j₁ ω) := by ring
          _ = 1 := by rw [hε_sq, hε_sq, mul_one]
        simp_rw [h1, integral_const, probReal_univ, one_smul]
      · have h1 (ω : Fin d → Bool) :
            ((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
              ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1)) = 1 := by
          rw [← hi_eq, ← hj_eq]
          change (ε i₁ ω * ε j₁ ω) * (ε j₁ ω * ε i₁ ω) = 1
          calc (ε i₁ ω * ε j₁ ω) * (ε j₁ ω * ε i₁ ω)
              = (ε i₁ ω * ε i₁ ω) * (ε j₁ ω * ε j₁ ω) := by ring
          _ = 1 := by rw [hε_sq, hε_sq, mul_one]
        simp_rw [h1, integral_const, probReal_univ, one_smul]
      · exact absurd (hi_eq.trans hj_eq.symm) h₁
    · rw [ite_eq_right hset]
      have hex : ∃ k : Fin d, (k ∈ ({i₁, j₁} : Finset (Fin d)) ∧ k ∉ ({i₂, j₂} : Finset (Fin d))) ∨
          (k ∈ ({i₂, j₂} : Finset (Fin d)) ∧ k ∉ ({i₁, j₁} : Finset (Fin d))) := by
        by_contra hno
        push Not at hno
        apply hset; ext k
        exact ⟨fun hk ↦ (hno k).1 hk, fun hk ↦ (hno k).2 hk⟩
      have hflip_zero (k : Fin d) (hk_odd : (k ∈ ({i₁, j₁} : Finset (Fin d)) ∧
          k ∉ ({i₂, j₂} : Finset (Fin d))) ∨
          (k ∈ ({i₂, j₂} : Finset (Fin d)) ∧ k ∉ ({i₁, j₁} : Finset (Fin d)))) :
          ∫ ω, (ε i₁ ω * ε j₁ ω) * (ε i₂ ω * ε j₂ ω) ∂rademacherCubeMeasure d = 0 := by
        let flip : (Fin d → Bool) → (Fin d → Bool) := fun ω m ↦ if m = k then !ω m else ω m
        have hmp : MeasurePreserving flip (rademacherCubeMeasure d) (rademacherCubeMeasure d) := by
          rw [rademacherCubeMeasure]
          have hcomp (m : Fin d) :
              MeasurePreserving (fun b : Bool ↦ if m = k then !b else b)
                (Measure.uniformOfFinset (Finset.univ : Finset Bool))
                (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
            by_cases hmk : m = k
            · subst hmk
              refine ⟨Measurable.of_discrete, ?_⟩
              ext s _
              rw [Measure.map_apply Measurable.of_discrete .of_discrete,
                Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
              congr 1
              refine congrArg Nat.cast (Finset.card_bij (fun b _ ↦ !b)
                (fun b hb ↦ by simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage,
                  true_and] at hb ⊢; exact hb)
                (fun _ _ _ _ hb ↦ by simpa using congrArg Bool.not hb)
                (fun b hb ↦ ⟨!b, by simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage,
                  Bool.not_not, true_and] at hb ⊢; exact hb, Bool.not_not b⟩))
            · have hid : (fun b : Bool ↦ if m = k then !b else b) = id := by ext b; simp [hmk]
              rw [hid]; exact MeasurePreserving.id _
          exact measurePreserving_pi (fun _ ↦ Measure.uniformOfFinset Finset.univ)
            (fun _ ↦ Measure.uniformOfFinset Finset.univ) hcomp
        have hneg (ω : Fin d → Bool) :
            (ε i₁ (flip ω) * ε j₁ (flip ω)) * (ε i₂ (flip ω) * ε j₂ (flip ω)) =
              -((ε i₁ ω * ε j₁ ω) * (ε i₂ ω * ε j₂ ω)) := by
          have hε_flip (m : Fin d) : ε m (flip ω) = if m = k then -ε m ω else ε m ω := by
            by_cases hmk : m = k
            · subst hmk; simp only [ε, flip, ↓reduceIte]; cases ω m <;> norm_num
            · simp [ε, flip, hmk]
          rw [hε_flip, hε_flip, hε_flip, hε_flip]
          rcases hk_odd with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩
          · have hnot1 : i₂ ≠ k ∧ j₂ ≠ k := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk2
              exact ⟨Ne.symm hk2.1, Ne.symm hk2.2⟩
            simp only [hnot1.1, hnot1.2, ↓reduceIte]
            rcases (by simpa using hk1 : k = i₁ ∨ k = j₁) with rfl | rfl
            · simp only [↓reduceIte, h₁.symm]; ring
            · simp only [↓reduceIte, h₁]; ring
          · have hnot1 : i₁ ≠ k ∧ j₁ ≠ k := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk1
              exact ⟨Ne.symm hk1.1, Ne.symm hk1.2⟩
            simp only [hnot1.1, hnot1.2, ↓reduceIte]
            rcases (by simpa using hk2 : k = i₂ ∨ k = j₂) with rfl | rfl
            · simp only [↓reduceIte, h₂.symm]; ring
            · simp only [↓reduceIte, h₂]; ring
        have hint_eq :
            ∫ ω, (ε i₁ (flip ω) * ε j₁ (flip ω)) * (ε i₂ (flip ω) * ε j₂ (flip ω))
                ∂rademacherCubeMeasure d =
              ∫ ω, (ε i₁ ω * ε j₁ ω) * (ε i₂ ω * ε j₂ ω) ∂rademacherCubeMeasure d := by
          nth_rw 2 [← hmp.map_eq]
          rw [integral_map Measurable.of_discrete.aemeasurable .of_discrete]
        simp_rw [hneg, integral_neg] at hint_eq
        linarith
      obtain ⟨k, hk⟩ := hex
      exact hflip_zero k hk
  have hoff_sq : ∫ ω, off ω ^ 2 ∂rademacherCubeMeasure d =
      2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, s i j ^ 2 := by
    have hexp (ω : Fin d → Bool) :
        off ω ^ 2 =
          ∑ i₁ : Fin d, ∑ j₁ ∈ Finset.univ.erase i₁, ∑ i₂ : Fin d, ∑ j₂ ∈ Finset.univ.erase i₂,
            (s i₁ j₁ * s i₂ j₂) *
              (((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
                ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1))) := by
      dsimp only [off]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    have hterm_int (i₁ : Fin d) (j₁ : Fin d) (hj₁ : j₁ ∈ Finset.univ.erase i₁)
        (i₂ : Fin d) (j₂ : Fin d) (hj₂ : j₂ ∈ Finset.univ.erase i₂) :
        ∫ ω, (s i₁ j₁ * s i₂ j₂) *
            (((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
              ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1)))
            ∂rademacherCubeMeasure d =
          if i₂ = i₁ ∧ j₂ = j₁ ∨ i₂ = j₁ ∧ j₂ = i₁ then s i₁ j₁ ^ 2 else 0 := by
      rw [integral_const_mul, h4_term i₁ j₁ i₂ j₂ (Finset.ne_of_mem_erase hj₁).symm
        (Finset.ne_of_mem_erase hj₂).symm]
      have hset_iff : ({i₁, j₁} : Finset (Fin d)) = {i₂, j₂} ↔
          i₂ = i₁ ∧ j₂ = j₁ ∨ i₂ = j₁ ∧ j₂ = i₁ := by
        constructor
        · intro heq
          have hi2 : i₂ ∈ ({i₁, j₁} : Finset (Fin d)) := by rw [heq]; simp
          have hj2' : j₂ ∈ ({i₁, j₁} : Finset (Fin d)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi2 hj2'
          rcases hi2 with rfl | rfl <;> rcases hj2' with rfl | rfl
          · exact absurd rfl (Finset.ne_of_mem_erase hj₂).symm
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl (Finset.ne_of_mem_erase hj₂).symm
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact Finset.pair_comm _ _
      by_cases h1 : ({i₁, j₁} : Finset (Fin d)) = {i₂, j₂}
      · rw [ite_eq_left h1, ite_eq_left (hset_iff.mp h1)]
        rcases hset_iff.mp h1 with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · subst hi; subst hj; ring
        · rw [hsymm i₁ j₁] at *; subst hi; subst hj; ring
      · have h2 : ¬ (i₂ = i₁ ∧ j₂ = j₁ ∨ i₂ = j₁ ∧ j₂ = i₁) := fun hc ↦ h1 (hset_iff.mpr hc)
        rw [ite_eq_right h1, ite_eq_right h2]; simp
    have hinner_sum (i₁ : Fin d) (j₁ : Fin d) (hj₁ : j₁ ∈ Finset.univ.erase i₁) :
        (∑ i₂ : Fin d, ∫ ω, ∑ j₂ ∈ Finset.univ.erase i₂, (s i₁ j₁ * s i₂ j₂) *
            (((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
              ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1)))
            ∂rademacherCubeMeasure d) = 2 * s i₁ j₁ ^ 2 := by
      have h2 (i₂ : Fin d) :
          (∫ ω, ∑ j₂ ∈ Finset.univ.erase i₂, (s i₁ j₁ * s i₂ j₂) *
              (((if ω i₁ then (1 : ℝ) else -1) * (if ω j₁ then (1 : ℝ) else -1)) *
                ((if ω i₂ then (1 : ℝ) else -1) * (if ω j₂ then (1 : ℝ) else -1)))
              ∂rademacherCubeMeasure d) =
            ∑ j₂ ∈ Finset.univ.erase i₂,
              if i₂ = i₁ ∧ j₂ = j₁ ∨ i₂ = j₁ ∧ j₂ = i₁ then s i₁ j₁ ^ 2 else 0 := by
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
        exact Finset.sum_congr rfl fun j₂ hj₂ ↦ hterm_int i₁ j₁ hj₁ i₂ j₂ hj₂
      simp_rw [h2]
      have hne : i₁ ≠ j₁ := (Finset.ne_of_mem_erase hj₁).symm
      rw [Finset.sum_eq_add i₁ j₁ hne]
      · have hs1 : (∑ j₂ ∈ Finset.univ.erase i₁,
            if i₁ = i₁ ∧ j₂ = j₁ ∨ i₁ = j₁ ∧ j₂ = i₁ then s i₁ j₁ ^ 2 else 0) =
            s i₁ j₁ ^ 2 := by
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j₂ _ hj₂; simp [hne, hj₂]
          · intro h; exact absurd hj₁ h
        have hs2 : (∑ j₂ ∈ Finset.univ.erase j₁,
            if j₁ = i₁ ∧ j₂ = j₁ ∨ j₁ = j₁ ∧ j₂ = i₁ then s i₁ j₁ ^ 2 else 0) =
            s i₁ j₁ ^ 2 := by
          rw [Finset.sum_eq_single i₁]
          · simp
          · intro j₂ _ hj₂; simp [hne.symm, hj₂]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h
        rw [hs1, hs2, two_mul]
      · intro i₂ hi1 hi2
        exact Finset.sum_eq_zero fun j₂ _ ↦ by simp [hi2]
      · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro h; exact absurd (Finset.mem_univ j₁) h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    exact hinner_sum i₁ j₁ hj₁
  have hfrob_s : (Matrix.of s).matrixFrobNorm ^ 2 ≤ d * ‖D‖ ^ 2 := by
    have hop_s : ‖Matrix.of s‖ ≤ ‖D‖ := by
      have hs_eq : Matrix.of s = ((1 / 2 : ℝ) • (D + Dᵀ)) := by ext i j; simp [s]; ring
      rw [hs_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hDT : ‖Dᵀ‖ = ‖D‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
          norm_star]
      have hadd := norm_add_le D Dᵀ
      rw [hDT] at hadd
      linarith
    have hfr := frobeniusNorm_le_sqrt_card_mul_opNorm (Matrix.of s)
    rw [Fintype.card_fin] at hfr
    have hsq := (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (by positivity)).mpr hfr
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hop_s) (Nat.cast_nonneg d))
  have hoff_le_frob :
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, s i j ^ 2 ≤ (Matrix.of s).matrixFrobNorm ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq_real]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset i Finset.univ) fun _ _ _ ↦ sq_nonneg _
  rw [hvar_off, hoff_sq]
  calc
    ((d : ℝ)⁻¹) ^ 2 * (2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, s i j ^ 2)
        ≤ ((d : ℝ)⁻¹) ^ 2 * (2 * (Matrix.of s).matrixFrobNorm ^ 2) := by gcongr
    _ ≤ ((d : ℝ)⁻¹) ^ 2 * (2 * (d * ‖D‖ ^ 2)) := by gcongr
    _ = 2 * ‖D‖ ^ 2 / d := by field_simp [hd_pos.ne']

end RademacherWitness

end Papers.arxiv_2103_03204

