module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, Chacko V M, "On a generalized
   Birnbaum Saunders Distribution", arXiv:2109.00880, https://arxiv.org/abs/2109.00880. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.MultivariateCdf
public import Papers.arxiv_2109_00880.Univariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Birnbaum–Saunders and $\nu$-Birnbaum–Saunders Distributions

Formalization under standard Lean axioms of Sections 2.3 and 5 of Beenu Thomas and Chacko V. M.,
*On a generalized Birnbaum Saunders Distribution* (`arXiv:2109.00880`, `arXiv:2109.00880v1`,
lines 149–170 and 354–369), covering positive-definite correlation matrices, coordinatewise
$\nu$-Birnbaum–Saunders forward and inverse diffeomorphisms on `EuclideanSpace ℝ (Fin m)`,
canonical multivariate $\nu$-Birnbaum–Saunders and classical multivariate Birnbaum–Saunders
probability measures, exact joint cumulative distribution functions via
`ProbabilityTheory.multivariateCdf`, exact joint probability density functions with respect to
Lebesgue measure, coordinate and subvector marginals, subset-reciprocal and full-reciprocal
transformations, one-dimensional compatibility, and an explicit $3$-dimensional non-diagonal
correlation witness.

In Section 5, Definition 1 (line 359), the source writes $\alpha_1 > 0, \beta_i > 0$ for
$i = 1, 2, \dots, m$ while dividing coordinatewise by $\alpha_1, \dots, \alpha_m$ in line 362
(matching $\alpha_i > 0, \beta_i > 0$ in Section 2.3, line 151); coordinatewise positivity
`∀ i, 0 < α i` is stated explicitly throughout.

## Main declarations

- Positive-definite correlation matrices: `IsCorrelationMatrix`, `isCorrelationMatrix_iff`,
  `IsCorrelationMatrix.abs_lt_one`, `IsCorrelationMatrix.sq_lt_one`, `isCorrelationMatrix_one`,
  `IsCorrelationMatrix.diagonal_conj`, `IsCorrelationMatrix.map_eval_multivariateGaussian`,
  `IsCorrelationMatrix.covariance_eval_multivariateGaussian`.
- Coordinatewise diffeomorphisms and Jacobians: `mvNuBSTransformVec`, `mvNuBSInvTransformVec`,
  `mvNuBSTransform`, `mvNuBSInvTransform`, `mvBSTransform`, `mvBSInvTransform`,
  `mvNuBSTransformVec_mvNuBSInvTransformVec`, `mvNuBSInvTransformVec_mvNuBSTransformVec`,
  `hasFDerivAt_mvNuBSTransformVec`, `det_fderiv_mvNuBSTransformVec`.
- Multivariate laws, joint CDFs, and joint PDFs: `mvGenNuBSMeasure`, `mvNuBSMeasure`,
  `mvBSMeasure`, `multivariateCdf_mvGenNuBSMeasure_of_pos`, `multivariateCdf_mvNuBSMeasure_of_pos`,
  `multivariateCdf_mvBSMeasure_of_pos`, `mvGenNuBSPDFReal`, `mvGenNuBSPDF`, `mvNuBSPDFReal`,
  `mvNuBSPDF`, `mvBSPDFReal`, `mvBSPDF`, `mvBSPDFReal_of_pos_explicit`,
  `mvGenNuBSMeasure_eq_withDensity`, `mvNuBSMeasure_eq_withDensity`, `mvBSMeasure_eq_withDensity`.
- Marginals, reciprocal symmetries, dimension-one bridge, and 3D witness:
  `map_eval_mvGenNuBSMeasure`, `map_eval_mvNuBSMeasure`, `map_eval_mvBSMeasure`,
  `map_subsetInv_mvGenNuBSMeasure`, `map_subsetInv_mvNuBSMeasure`, `map_allInv_mvGenNuBSMeasure`,
  `map_allInv_mvNuBSMeasure`, `map_fin_one_mvNuBSMeasure`, `exampleCorrMatrix3`,
  `isCorrelationMatrix_exampleCorrMatrix3`, `exampleCorrMatrix3_mvNuBS_witness`.

## Source correspondence

- `main.tex`, `arXiv:2109.00880` (`arXiv:2109.00880v1`):
  - Section 2.3, lines 149–170: `IsCorrelationMatrix`, `mvBSTransform`, `mvBSInvTransform`,
    `mvBSMeasure`, `multivariateCdf_mvBSMeasure_of_pos`, `multivariateCdf_mvBSMeasure_of_pos_sqrt`,
    `mvBSPDFReal`, `mvBSPDF`, `mvBSPDFReal_of_pos_explicit`, `mvBSPDFReal_of_pos_sqrt`,
    `mvBSMeasure_eq_withDensity`.
  - Section 5, Definition 1, lines 354–369: `mvNuBSTransform`, `mvNuBSInvTransform`,
    `mvNuBSMeasure`, `multivariateCdf_mvNuBSMeasure_of_pos`,
    `multivariateCdf_mvNuBSMeasure_of_pos_explicit`, `mvNuBSPDFReal`, `mvNuBSPDF`,
    `mvNuBSMeasure_eq_withDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2109_00880

/-! ### 1. Positive-definite correlation matrices -/

/-- A real $m \times m$ matrix `Γ` is a positive-definite correlation matrix if it is positive
definite and has unit diagonal entries. -/
structure IsCorrelationMatrix {m : ℕ} (Γ : Matrix (Fin m) (Fin m) ℝ) : Prop where
  posDef : Γ.PosDef
  diag_one : ∀ i, Γ i i = 1

/-- Equivalence between `IsCorrelationMatrix Γ` and the conjunction `Γ.PosDef ∧ ∀ i, Γ i i = 1`. -/
@[grind =]
theorem isCorrelationMatrix_iff {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ} :
    IsCorrelationMatrix Γ ↔ Γ.PosDef ∧ ∀ i, Γ i i = 1 :=
  ⟨fun h ↦ ⟨h.posDef, h.diag_one⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every positive-definite correlation matrix is positive semidefinite. -/
theorem IsCorrelationMatrix.posSemidef {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) : Γ.PosSemidef :=
  hΓ.posDef.posSemidef

/-- Every positive-definite correlation matrix is Hermitian. -/
theorem IsCorrelationMatrix.isHermitian {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) : Γ.IsHermitian :=
  hΓ.posDef.isHermitian

/-- Every positive-definite correlation matrix is symmetric. -/
theorem IsCorrelationMatrix.isSymm {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) : Γ.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hΓ.isHermitian.eq

/-- Symmetry of off-diagonal entries of a positive-definite correlation matrix. -/
theorem IsCorrelationMatrix.apply_symm {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) (i j : Fin m) : Γ i j = Γ j i := by
  simpa only [Matrix.transpose_apply] using congrFun (congrFun hΓ.isSymm j) i

/-- Every positive-definite correlation matrix has strictly positive determinant. -/
theorem IsCorrelationMatrix.det_pos {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) : 0 < Γ.det :=
  hΓ.posDef.det_pos

/-- Every off-diagonal entry of a positive-definite correlation matrix satisfies $\Gamma_{ij}^2 < 1$
for $i \ne j$. -/
theorem IsCorrelationMatrix.sq_lt_one {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) {i j : Fin m} (hij : i ≠ j) :
    Γ i j ^ 2 < 1 := by
  let e : Fin 2 → Fin m := ![i, j]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hdet : 0 < (Γ.submatrix e e).det := (hΓ.posDef.submatrix he).det_pos
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e,
    hΓ.diag_one i, hΓ.diag_one j, hΓ.apply_symm j i] at hdet
  nlinarith

/-- Every off-diagonal entry of a positive-definite correlation matrix satisfies
$|\Gamma_{ij}| < 1$ for $i \ne j$. -/
theorem IsCorrelationMatrix.abs_lt_one {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) {i j : Fin m} (hij : i ≠ j) :
    |Γ i j| < 1 := by
  have hsq := hΓ.sq_lt_one hij
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every entry of a positive-definite correlation matrix satisfies $|\Gamma_{ij}| \le 1$. -/
theorem IsCorrelationMatrix.abs_le_one {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) (i j : Fin m) :
    |Γ i j| ≤ 1 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [hΓ.diag_one i]
  · exact (hΓ.abs_lt_one hij).le

/-- The $m \times m$ identity matrix is a positive-definite correlation matrix. -/
theorem isCorrelationMatrix_one (m : ℕ) :
    IsCorrelationMatrix (1 : Matrix (Fin m) (Fin m) ℝ) :=
  ⟨Matrix.PosDef.one, fun i ↦ Matrix.one_apply_eq i⟩

/-- Any principal submatrix of a positive-definite correlation matrix along an injective index map
is again a positive-definite correlation matrix. -/
theorem IsCorrelationMatrix.submatrix {m k : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) {e : Fin k → Fin m} (he : Function.Injective e) :
    IsCorrelationMatrix (Γ.submatrix e e) :=
  ⟨hΓ.posDef.submatrix he, fun i ↦ hΓ.diag_one (e i)⟩

/-- Conjugating a positive-definite correlation matrix by a diagonal matrix with unit-square
entries preserves `IsCorrelationMatrix`. -/
theorem IsCorrelationMatrix.diagonal_conj_of_sq_eq_one {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) {s : Fin m → ℝ} (hs : ∀ i, s i ^ 2 = 1) :
    IsCorrelationMatrix (Matrix.diagonal s * Γ * (Matrix.diagonal s)ᵀ) := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin m) (α := ℝ) with i
    simpa [sq] using hs i
  have hU : IsUnit D := isUnit_iff_exists_inv.mpr ⟨D, hDD⟩
  have hDT : Dᵀ = star D := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, fun i ↦ ?_⟩
  · change (D * Γ * Dᵀ).PosDef
    rw [hDT, Matrix.IsUnit.posDef_star_right_conjugate_iff hU]
    exact hΓ.posDef
  · simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hΓ.diag_one i, mul_one]
    simpa [sq] using hs i

/-- Conjugating a positive-definite correlation matrix by a diagonal $\pm 1$ sign matrix preserves
`IsCorrelationMatrix`. -/
theorem IsCorrelationMatrix.diagonal_conj {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) {s : Fin m → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsCorrelationMatrix (Matrix.diagonal s * Γ * (Matrix.diagonal s)ᵀ) :=
  hΓ.diagonal_conj_of_sq_eq_one fun i ↦ by rcases hs i with h | h <;> simp [h]

/-- Under `multivariateGaussian 0 Γ` with `IsCorrelationMatrix Γ`, each coordinate `i : Fin m` has
standard normal marginal law `gaussianReal 0 1`. -/
theorem IsCorrelationMatrix.map_eval_multivariateGaussian {m : ℕ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : IsCorrelationMatrix Γ) (i : Fin m) :
    (multivariateGaussian 0 Γ).map (fun z ↦ z i) = gaussianReal 0 1 := by
  have hmp := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin m))) hΓ.posSemidef (i := i)).map_eq
  simpa [hΓ.diag_one i] using hmp

/-- Under `multivariateGaussian 0 Γ` with `IsCorrelationMatrix Γ`, the covariance between
coordinates `i` and `j` equals `Γ i j`. -/
theorem IsCorrelationMatrix.covariance_eval_multivariateGaussian {m : ℕ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : IsCorrelationMatrix Γ) (i j : Fin m) :
    cov[fun z ↦ z i, fun z ↦ z j; multivariateGaussian 0 Γ] = Γ i j :=
  ProbabilityTheory.covariance_eval_multivariateGaussian hΓ.posSemidef i j

/-- Under `multivariateGaussian 0 Γ` with `IsCorrelationMatrix Γ`, every coordinate has unit
variance. -/
theorem IsCorrelationMatrix.variance_eval_multivariateGaussian {m : ℕ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : IsCorrelationMatrix Γ) (i : Fin m) :
    Var[fun z ↦ z i; multivariateGaussian 0 Γ] = 1 := by
  rw [ProbabilityTheory.variance_eval_multivariateGaussian hΓ.posSemidef i, hΓ.diag_one i]

/-! ### 2. Coordinatewise $\nu$-BS diffeomorphisms and Jacobians on Euclidean space -/

/-- Coordinatewise multi-exponent $\nu$-Birnbaum–Saunders forward transformation on
`EuclideanSpace ℝ (Fin m)`. -/
def mvNuBSTransformVec (m : ℕ) (α β ν : Fin m → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ nuBSTransform (α i) (β i) (ν i) (t i))

/-- Definitional expansion of `mvNuBSTransformVec`. -/
theorem mvNuBSTransformVec_def (m : ℕ) (α β ν : Fin m → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    mvNuBSTransformVec m α β ν t =
      WithLp.toLp 2 (fun i ↦ nuBSTransform (α i) (β i) (ν i) (t i)) := by rfl

@[simp, grind =]
theorem mvNuBSTransformVec_apply (m : ℕ) (α β ν : Fin m → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    mvNuBSTransformVec m α β ν t i = nuBSTransform (α i) (β i) (ν i) (t i) := by rfl

/-- Coordinatewise multi-exponent $\nu$-Birnbaum–Saunders inverse transformation on
`EuclideanSpace ℝ (Fin m)`. -/
def mvNuBSInvTransformVec (m : ℕ) (α β ν : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ nuBSInvTransform (α i) (β i) (ν i) (z i))

/-- Definitional expansion of `mvNuBSInvTransformVec`. -/
theorem mvNuBSInvTransformVec_def (m : ℕ) (α β ν : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    mvNuBSInvTransformVec m α β ν z =
      WithLp.toLp 2 (fun i ↦ nuBSInvTransform (α i) (β i) (ν i) (z i)) := by rfl

@[simp, grind =]
theorem mvNuBSInvTransformVec_apply (m : ℕ) (α β ν : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    mvNuBSInvTransformVec m α β ν z i = nuBSInvTransform (α i) (β i) (ν i) (z i) := by rfl

/-- Coordinatewise $\nu$-Birnbaum–Saunders forward transformation on `EuclideanSpace ℝ (Fin m)`
with common scalar exponent $\nu$. -/
def mvNuBSTransform (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  mvNuBSTransformVec m α β (fun _ ↦ ν) t

/-- Definitional expansion of `mvNuBSTransform`. -/
theorem mvNuBSTransform_def (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    mvNuBSTransform m α β ν t = mvNuBSTransformVec m α β (fun _ ↦ ν) t := by rfl

@[simp, grind =]
theorem mvNuBSTransform_apply (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    mvNuBSTransform m α β ν t i = nuBSTransform (α i) (β i) ν (t i) := by rfl

/-- Coordinatewise $\nu$-Birnbaum–Saunders inverse transformation on `EuclideanSpace ℝ (Fin m)`
with common scalar exponent $\nu$. -/
def mvNuBSInvTransform (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  mvNuBSInvTransformVec m α β (fun _ ↦ ν) z

/-- Definitional expansion of `mvNuBSInvTransform`. -/
theorem mvNuBSInvTransform_def (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    mvNuBSInvTransform m α β ν z = mvNuBSInvTransformVec m α β (fun _ ↦ ν) z := by rfl

@[simp, grind =]
theorem mvNuBSInvTransform_apply (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    mvNuBSInvTransform m α β ν z i = nuBSInvTransform (α i) (β i) ν (z i) := by rfl

/-- Classical multivariate Birnbaum–Saunders forward transformation ($\nu = 1/2$) on
`EuclideanSpace ℝ (Fin p)`. -/
def mvBSTransform (p : ℕ) (α β : Fin p → ℝ)
    (t : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  mvNuBSTransform p α β (1 / 2) t

/-- Definitional expansion of `mvBSTransform`. -/
theorem mvBSTransform_def (p : ℕ) (α β : Fin p → ℝ) (t : EuclideanSpace ℝ (Fin p)) :
    mvBSTransform p α β t = mvNuBSTransform p α β (1 / 2) t := by rfl

@[simp, grind =]
theorem mvBSTransform_apply (p : ℕ) (α β : Fin p → ℝ)
    (t : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    mvBSTransform p α β t i = nuBSTransform (α i) (β i) (1 / 2) (t i) := by rfl

/-- Square-root coordinate formula for `mvBSTransform`:
$u_i = (\sqrt{t_i / \beta_i} - \sqrt{\beta_i / t_i}) / \alpha_i$. -/
theorem mvBSTransform_apply_eq_sqrt (p : ℕ) (α β : Fin p → ℝ)
    (t : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    mvBSTransform p α β t i =
      (Real.sqrt (t i / β i) - Real.sqrt (β i / t i)) / α i := by
  rw [mvBSTransform_apply, nuBSTransform_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Classical multivariate Birnbaum–Saunders inverse transformation ($\nu = 1/2$) on
`EuclideanSpace ℝ (Fin p)`. -/
def mvBSInvTransform (p : ℕ) (α β : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  mvNuBSInvTransform p α β (1 / 2) z

/-- Definitional expansion of `mvBSInvTransform`. -/
theorem mvBSInvTransform_def (p : ℕ) (α β : Fin p → ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    mvBSInvTransform p α β z = mvNuBSInvTransform p α β (1 / 2) z := by rfl

@[simp, grind =]
theorem mvBSInvTransform_apply (p : ℕ) (α β : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    mvBSInvTransform p α β z i = nuBSInvTransform (α i) (β i) (1 / 2) (z i) := by rfl

@[fun_prop]
theorem measurable_mvNuBSTransformVec (m : ℕ) (α β ν : Fin m → ℝ) :
    Measurable (mvNuBSTransformVec m α β ν) :=
  (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ).measurable.comp
    (Measurable.of_eval fun i ↦
      (measurable_nuBSTransform (α i) (β i) (ν i)).comp
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable)

@[fun_prop]
theorem measurable_mvNuBSTransform (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ) :
    Measurable (mvNuBSTransform m α β ν) :=
  measurable_mvNuBSTransformVec m α β (fun _ ↦ ν)

@[fun_prop]
theorem measurable_mvBSTransform (p : ℕ) (α β : Fin p → ℝ) :
    Measurable (mvBSTransform p α β) :=
  measurable_mvNuBSTransform p α β (1 / 2)

@[fun_prop]
theorem continuous_mvNuBSInvTransformVec (m : ℕ) (α β ν : Fin m → ℝ) :
    Continuous (mvNuBSInvTransformVec m α β ν) :=
  (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ).comp
    (continuous_pi fun i ↦
      (continuous_nuBSInvTransform (α i) (β i) (ν i)).comp
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))

@[fun_prop]
theorem measurable_mvNuBSInvTransformVec (m : ℕ) (α β ν : Fin m → ℝ) :
    Measurable (mvNuBSInvTransformVec m α β ν) :=
  (continuous_mvNuBSInvTransformVec m α β ν).measurable

@[fun_prop]
theorem continuous_mvNuBSInvTransform (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ) :
    Continuous (mvNuBSInvTransform m α β ν) :=
  continuous_mvNuBSInvTransformVec m α β (fun _ ↦ ν)

@[fun_prop]
theorem measurable_mvNuBSInvTransform (m : ℕ) (α β : Fin m → ℝ) (ν : ℝ) :
    Measurable (mvNuBSInvTransform m α β ν) :=
  (continuous_mvNuBSInvTransform m α β ν).measurable

@[fun_prop]
theorem continuous_mvBSInvTransform (p : ℕ) (α β : Fin p → ℝ) :
    Continuous (mvBSInvTransform p α β) :=
  continuous_mvNuBSInvTransform p α β (1 / 2)

@[fun_prop]
theorem measurable_mvBSInvTransform (p : ℕ) (α β : Fin p → ℝ) :
    Measurable (mvBSInvTransform p α β) :=
  (continuous_mvBSInvTransform p α β).measurable

@[simp]
theorem mvNuBSInvTransformVec_zero (m : ℕ) (α β ν : Fin m → ℝ) :
    mvNuBSInvTransformVec m α β ν 0 = WithLp.toLp 2 β := by
  ext i; simp [mvNuBSInvTransformVec_apply]

@[simp]
theorem mvNuBSTransformVec_scale {m : ℕ} {α β ν : Fin m → ℝ} (hβ : ∀ i, 0 < β i) :
    mvNuBSTransformVec m α β ν (WithLp.toLp 2 β) = 0 := by
  ext i; simp [mvNuBSTransformVec_apply, nuBSTransform_self (hβ i)]

/-- Every coordinate of `mvNuBSInvTransformVec m α β ν z` is strictly positive when
`∀ i, 0 < β i`. -/
theorem mvNuBSInvTransformVec_pos {m : ℕ} {α β ν : Fin m → ℝ} (hβ : ∀ i, 0 < β i)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < mvNuBSInvTransformVec m α β ν z i :=
  nuBSInvTransform_pos (hβ i) (z i)

/-- Every coordinate of `mvNuBSInvTransform m α β ν z` is strictly positive when
`∀ i, 0 < β i`. -/
theorem mvNuBSInvTransform_pos {m : ℕ} {α β : Fin m → ℝ} {ν : ℝ} (hβ : ∀ i, 0 < β i)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < mvNuBSInvTransform m α β ν z i :=
  mvNuBSInvTransformVec_pos hβ z i

/-- Right-inverse identity `mvNuBSTransformVec m α β ν (mvNuBSInvTransformVec m α β ν z) = z` on
`EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem mvNuBSTransformVec_mvNuBSInvTransformVec {m : ℕ} {α β ν : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i)
    (z : EuclideanSpace ℝ (Fin m)) :
    mvNuBSTransformVec m α β ν (mvNuBSInvTransformVec m α β ν z) = z := by
  ext i; exact nuBSTransform_nuBSInvTransform (hα i) (hβ i) (hν i) (z i)

/-- Left-inverse identity `mvNuBSInvTransformVec m α β ν (mvNuBSTransformVec m α β ν t) = t` on
the positive orthant `{t | ∀ i, 0 < t i}`. -/
@[simp]
theorem mvNuBSInvTransformVec_mvNuBSTransformVec {m : ℕ} {α β ν : Fin m → ℝ}
    {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) (ht : ∀ i, 0 < t i) :
    mvNuBSInvTransformVec m α β ν (mvNuBSTransformVec m α β ν t) = t := by
  ext i; exact nuBSInvTransform_nuBSTransform (hα i) (hβ i) (hν i) (ht i)

@[simp]
theorem mvNuBSTransform_mvNuBSInvTransform {m : ℕ} {α β : Fin m → ℝ} {ν : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν)
    (z : EuclideanSpace ℝ (Fin m)) :
    mvNuBSTransform m α β ν (mvNuBSInvTransform m α β ν z) = z :=
  mvNuBSTransformVec_mvNuBSInvTransformVec hα hβ (fun _ ↦ hν) z

@[simp]
theorem mvNuBSInvTransform_mvNuBSTransform {m : ℕ} {α β : Fin m → ℝ} {ν : ℝ}
    {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) (ht : ∀ i, 0 < t i) :
    mvNuBSInvTransform m α β ν (mvNuBSTransform m α β ν t) = t :=
  mvNuBSInvTransformVec_mvNuBSTransformVec hα hβ (fun _ ↦ hν) ht

/-- Injectivity of `mvNuBSInvTransformVec` on `EuclideanSpace ℝ (Fin m)`. -/
theorem mvNuBSInvTransformVec_injective {m : ℕ} {α β ν : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    Function.Injective (mvNuBSInvTransformVec m α β ν) :=
  Function.LeftInverse.injective (mvNuBSTransformVec_mvNuBSInvTransformVec hα hβ hν)

/-- Injectivity of `mvNuBSTransformVec` on the positive orthant `{t | ∀ i, 0 < t i}`. -/
theorem injOn_mvNuBSTransformVec {m : ℕ} {α β ν : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    Set.InjOn (mvNuBSTransformVec m α β ν) {t | ∀ i, 0 < t i} := by
  intro t₁ ht₁ t₂ ht₂ hEq
  rw [← mvNuBSInvTransformVec_mvNuBSTransformVec hα hβ hν ht₁, hEq,
    mvNuBSInvTransformVec_mvNuBSTransformVec hα hβ hν ht₂]

/-- The range of `mvNuBSInvTransformVec` equals the positive orthant `{t | ∀ i, 0 < t i}`. -/
@[simp]
theorem range_mvNuBSInvTransformVec {m : ℕ} {α β ν : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    Set.range (mvNuBSInvTransformVec m α β ν) = {t | ∀ i, 0 < t i} := by
  ext t
  exact ⟨by rintro ⟨z, rfl⟩; exact mvNuBSInvTransformVec_pos hβ z,
    fun ht ↦ ⟨mvNuBSTransformVec m α β ν t, mvNuBSInvTransformVec_mvNuBSTransformVec hα hβ hν ht⟩⟩

/-- Coordinatewise monotonicity of `mvNuBSInvTransformVec`. -/
theorem mvNuBSInvTransformVec_mono {m : ℕ} {α β ν : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i)
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)} (hz : ∀ i, z₁ i ≤ z₂ i) (i : Fin m) :
    mvNuBSInvTransformVec m α β ν z₁ i ≤ mvNuBSInvTransformVec m α β ν z₂ i :=
  (strictMono_nuBSInvTransform (hα i) (hβ i) (hν i)).monotone (hz i)

/-- Coordinatewise monotonicity of `mvNuBSTransformVec` on the positive orthant. -/
theorem mvNuBSTransformVec_monoOn {m : ℕ} {α β ν : Fin m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i)
    {t₁ t₂ : EuclideanSpace ℝ (Fin m)} (ht₁ : ∀ j, 0 < t₁ j) (ht₂ : ∀ j, 0 < t₂ j)
    (ht : ∀ j, t₁ j ≤ t₂ j) (i : Fin m) :
    mvNuBSTransformVec m α β ν t₁ i ≤ mvNuBSTransformVec m α β ν t₂ i :=
  (strictMonoOn_nuBSTransform (hα i) (hβ i) (hν i)).monotoneOn (ht₁ i) (ht₂ i) (ht i)

/-- Preimage of `lowerOrthant t` under `mvNuBSInvTransformVec` for `t` in the positive orthant. -/
theorem preimage_mvNuBSInvTransformVec_lowerOrthant {m : ℕ} {α β ν : Fin m → ℝ}
    {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) (ht : ∀ i, 0 < t i) :
    mvNuBSInvTransformVec m α β ν ⁻¹' lowerOrthant t =
      lowerOrthant (mvNuBSTransformVec m α β ν t) := by
  ext z
  simp only [mem_preimage, mem_lowerOrthant_iff, mvNuBSInvTransformVec_apply,
    mvNuBSTransformVec_apply]
  refine forall_congr' fun i ↦ ?_
  refine Iff.trans ?_ (strictMono_nuBSInvTransform (hα i) (hβ i) (hν i)).le_iff_le
  rw [nuBSInvTransform_nuBSTransform (hα i) (hβ i) (hν i) (ht i)]

/-- Diagonal Fréchet derivative of `mvNuBSTransformVec` on the positive orthant
`{t | ∀ i, 0 < t i}`. -/
theorem hasFDerivAt_mvNuBSTransformVec {m : ℕ} {α β ν : Fin m → ℝ}
    {t : EuclideanSpace ℝ (Fin m)} (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    HasFDerivAt (mvNuBSTransformVec m α β ν)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦
        (ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1)))) t := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hd := hasDerivAt_nuBSTransform (α := α i) (ν := ν i) (hβ i) (ht i)
  refine (hd.comp_hasFDerivAt t (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 t i)).congr_fderiv ?_
  ext y
  simp [ContinuousLinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Diagonal Fréchet derivative of `mvNuBSTransform` on the positive orthant. -/
theorem hasFDerivAt_mvNuBSTransform {m : ℕ} {α β : Fin m → ℝ} {ν : ℝ}
    {t : EuclideanSpace ℝ (Fin m)} (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    HasFDerivAt (mvNuBSTransform m α β ν)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦
        (ν / (α i * β i)) * ((t i / β i) ^ (ν - 1) + (β i / t i) ^ (ν + 1)))) t :=
  hasFDerivAt_mvNuBSTransformVec hβ ht

/-- Jacobian determinant of `mvNuBSTransformVec` on the positive orthant `{t | ∀ i, 0 < t i}`. -/
theorem det_fderiv_mvNuBSTransformVec {m : ℕ} {α β ν : Fin m → ℝ}
    {t : EuclideanSpace ℝ (Fin m)} (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    (fderiv ℝ (mvNuBSTransformVec m α β ν) t).det =
      ∏ i, ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1))) := by
  rw [(hasFDerivAt_mvNuBSTransformVec hβ ht).fderiv, Matrix.det_toEuclideanCLM_diagonal]

/-- Jacobian determinant of `mvNuBSTransform` on the positive orthant `{t | ∀ i, 0 < t i}`. -/
theorem det_fderiv_mvNuBSTransform {m : ℕ} {α β : Fin m → ℝ} {ν : ℝ}
    {t : EuclideanSpace ℝ (Fin m)} (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    (fderiv ℝ (mvNuBSTransform m α β ν) t).det =
      ∏ i, ((ν / (α i * β i)) * ((t i / β i) ^ (ν - 1) + (β i / t i) ^ (ν + 1))) :=
  det_fderiv_mvNuBSTransformVec hβ ht

private lemma mvNuBSJacobianProd_pos {m : ℕ} {α β ν : Fin m → ℝ}
    {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) (ht : ∀ i, 0 < t i) :
    0 < ∏ i, ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1))) := by
  refine Finset.prod_pos fun i _ ↦ ?_
  have h1 := Real.rpow_pos_of_pos (div_pos (ht i) (hβ i)) (ν i - 1)
  have h2 := Real.rpow_pos_of_pos (div_pos (hβ i) (ht i)) (ν i + 1)
  have hαi := hα i; have hβi := hβ i; have hνi := hν i
  positivity

/-- Strict positivity of the Jacobian determinant of `mvNuBSTransformVec` on the positive
orthant. -/
theorem det_fderiv_mvNuBSTransformVec_pos {m : ℕ} {α β ν : Fin m → ℝ}
    {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) (ht : ∀ i, 0 < t i) :
    0 < (fderiv ℝ (mvNuBSTransformVec m α β ν) t).det := by
  rw [det_fderiv_mvNuBSTransformVec hβ ht]
  exact mvNuBSJacobianProd_pos hα hβ hν ht

/-! ### 3. Multivariate $\nu$-BS and BS measures, joint CDFs, and joint PDFs -/

/-- Multi-exponent multivariate $\nu$-Birnbaum–Saunders law on `EuclideanSpace ℝ (Fin m)`, defined
as the pushforward of `multivariateGaussian 0 Γ` under `mvNuBSInvTransformVec m α β ν`. -/
def mvGenNuBSMeasure (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  (multivariateGaussian 0 Γ).map (mvNuBSInvTransformVec m α β ν)

/-- Definitional expansion of `mvGenNuBSMeasure`. -/
theorem mvGenNuBSMeasure_def (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    mvGenNuBSMeasure m α β ν Γ =
      (multivariateGaussian 0 Γ).map (mvNuBSInvTransformVec m α β ν) := by rfl

/-- Multivariate $\nu$-Birnbaum–Saunders law on `EuclideanSpace ℝ (Fin m)` with scalar exponent
parameter $\nu$. -/
def mvNuBSMeasure (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  mvGenNuBSMeasure m α β (fun _ ↦ ν) Γ

/-- Definitional expansion of `mvNuBSMeasure`. -/
theorem mvNuBSMeasure_def (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) :
    mvNuBSMeasure m α β Γ ν = mvGenNuBSMeasure m α β (fun _ ↦ ν) Γ := by rfl

/-- Classical $p$-variate Birnbaum–Saunders law on `EuclideanSpace ℝ (Fin p)`, obtained as the
$\nu = 1/2$ specialization of `mvNuBSMeasure`. -/
def mvBSMeasure (p : ℕ) (α β : Fin p → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  mvNuBSMeasure p α β Γ (1 / 2)

/-- Definitional expansion of `mvBSMeasure`. -/
theorem mvBSMeasure_def (p : ℕ) (α β : Fin p → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) :
    mvBSMeasure p α β Γ = mvNuBSMeasure p α β Γ (1 / 2) := by rfl

instance isProbabilityMeasure_mvGenNuBSMeasure (m : ℕ) (α β ν : Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (mvGenNuBSMeasure m α β ν Γ) := by
  rw [mvGenNuBSMeasure_def]; infer_instance

instance isProbabilityMeasure_mvNuBSMeasure (m : ℕ) (α β : Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) :
    IsProbabilityMeasure (mvNuBSMeasure m α β Γ ν) := by
  rw [mvNuBSMeasure_def]; infer_instance

instance isProbabilityMeasure_mvBSMeasure (p : ℕ) (α β : Fin p → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (mvBSMeasure p α β Γ) := by
  rw [mvBSMeasure_def]; infer_instance

/-- `mvGenNuBSMeasure m α β ν Γ` is concentrated on the positive orthant `{t | ∀ i, 0 < t i}`
whenever `∀ i, 0 < β i`. -/
theorem ae_pos_mvGenNuBSMeasure {m : ℕ} {α β ν : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ t ∂mvGenNuBSMeasure m α β ν Γ, ∀ i, 0 < t i := by
  rw [mvGenNuBSMeasure_def, ae_map_iff (measurable_mvNuBSInvTransformVec m α β ν).aemeasurable
    EuclideanSpace.measurableSet_setOf_forall_pos]
  exact Eventually.of_forall (mvNuBSInvTransformVec_pos hβ)

/-- `mvNuBSMeasure m α β Γ ν` is concentrated on the positive orthant `{t | ∀ i, 0 < t i}`
whenever `∀ i, 0 < β i`. -/
theorem ae_pos_mvNuBSMeasure {m : ℕ} {α β : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ t ∂mvNuBSMeasure m α β Γ ν, ∀ i, 0 < t i :=
  ae_pos_mvGenNuBSMeasure Γ hβ

/-- `mvBSMeasure p α β Γ` is concentrated on the positive orthant `{t | ∀ i, 0 < t i}` whenever
`∀ i, 0 < β i`. -/
theorem ae_pos_mvBSMeasure {p : ℕ} {α β : Fin p → ℝ}
    (Γ : Matrix (Fin p) (Fin p) ℝ) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ t ∂mvBSMeasure p α β Γ, ∀ i, 0 < t i :=
  ae_pos_mvNuBSMeasure Γ (1 / 2) hβ

/-- Pushing `mvGenNuBSMeasure` forward along `mvNuBSTransformVec` recovers
`multivariateGaussian 0 Γ` when `∀ i, 0 < α i`, `∀ i, 0 < β i`, and `∀ i, 0 < ν i`. -/
@[simp]
theorem map_mvNuBSTransformVec_mvGenNuBSMeasure {m : ℕ} {α β ν : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    (mvGenNuBSMeasure m α β ν Γ).map (mvNuBSTransformVec m α β ν) =
      multivariateGaussian 0 Γ := by
  rw [mvGenNuBSMeasure_def, Measure.map_map (measurable_mvNuBSTransformVec m α β ν)
    (measurable_mvNuBSInvTransformVec m α β ν)]
  have hcomp : mvNuBSTransformVec m α β ν ∘ mvNuBSInvTransformVec m α β ν = id :=
    funext (mvNuBSTransformVec_mvNuBSInvTransformVec hα hβ hν)
  rw [hcomp, Measure.map_id]

/-- Exact joint cumulative distribution function of `mvGenNuBSMeasure m α β ν Γ` on the positive
orthant `{t | ∀ i, 0 < t i}`. -/
theorem multivariateCdf_mvGenNuBSMeasure_of_pos {m : ℕ} {α β ν : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) (ht : ∀ i, 0 < t i) :
    multivariateCdf (mvGenNuBSMeasure m α β ν Γ) t =
      multivariateCdf (multivariateGaussian 0 Γ) (mvNuBSTransformVec m α β ν t) := by
  rw [multivariateCdf_def, multivariateCdf_def, mvGenNuBSMeasure_def,
    map_measureReal_apply (measurable_mvNuBSInvTransformVec m α β ν) (measurableSet_lowerOrthant t),
    preimage_mvNuBSInvTransformVec_lowerOrthant hα hβ hν ht]

/-- Outside the positive orthant (whenever `∃ i, t i ≤ 0`), the joint cumulative distribution
function of `mvGenNuBSMeasure m α β ν Γ` vanishes. -/
theorem multivariateCdf_mvGenNuBSMeasure_of_exists_nonpos {m : ℕ} {α β ν : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) {t : EuclideanSpace ℝ (Fin m)}
    (hβ : ∀ i, 0 < β i) (ht : ∃ i, t i ≤ 0) :
    multivariateCdf (mvGenNuBSMeasure m α β ν Γ) t = 0 := by
  obtain ⟨i₀, hi₀⟩ := ht
  rw [multivariateCdf_def, mvGenNuBSMeasure_def,
    map_measureReal_apply (measurable_mvNuBSInvTransformVec m α β ν) (measurableSet_lowerOrthant t)]
  have hemp : mvNuBSInvTransformVec m α β ν ⁻¹' lowerOrthant t = ∅ := by
    ext z
    simp only [mem_preimage, mem_lowerOrthant_iff, mem_empty_iff_false, iff_false]
    intro hz
    exact not_lt_of_ge (hz i₀) (lt_of_le_of_lt hi₀ (mvNuBSInvTransformVec_pos hβ z i₀))
  simp [hemp]

/-- Piecewise formula for the joint cumulative distribution function of `mvGenNuBSMeasure` on all
of `EuclideanSpace ℝ (Fin m)`. -/
theorem multivariateCdf_mvGenNuBSMeasure_eq {m : ℕ} {α β ν : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (t : EuclideanSpace ℝ (Fin m))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    multivariateCdf (mvGenNuBSMeasure m α β ν Γ) t =
      if ∀ i, 0 < t i then
        multivariateCdf (multivariateGaussian 0 Γ) (mvNuBSTransformVec m α β ν t)
      else 0 := by
  by_cases ht : ∀ i, 0 < t i
  · rw [ite_eq_left ht, multivariateCdf_mvGenNuBSMeasure_of_pos Γ hα hβ hν ht]
  · rw [ite_eq_right ht]
    push Not at ht
    exact multivariateCdf_mvGenNuBSMeasure_of_exists_nonpos Γ hβ ht

/-- Exact joint cumulative distribution function of `mvNuBSMeasure m α β Γ ν` on the positive
orthant `{t | ∀ i, 0 < t i}`, valid for all $\nu > 0$ (in particular $0 < \nu < 1$). -/
theorem multivariateCdf_mvNuBSMeasure_of_pos {m : ℕ} {α β : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) {ν : ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) (ht : ∀ i, 0 < t i) :
    multivariateCdf (mvNuBSMeasure m α β Γ ν) t =
      multivariateCdf (multivariateGaussian 0 Γ) (mvNuBSTransform m α β ν t) :=
  multivariateCdf_mvGenNuBSMeasure_of_pos Γ hα hβ (fun _ ↦ hν) ht

/-- Coordinatewise power-difference form of the joint cumulative distribution function of
`mvNuBSMeasure m α β Γ ν` on the positive orthant. -/
theorem multivariateCdf_mvNuBSMeasure_of_pos_explicit {m : ℕ} {α β : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) {ν : ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) (ht : ∀ i, 0 < t i) :
    multivariateCdf (mvNuBSMeasure m α β Γ ν) t =
      multivariateCdf (multivariateGaussian 0 Γ)
        (WithLp.toLp 2 fun i ↦ ((t i / β i) ^ ν - (β i / t i) ^ ν) / α i) := by
  rw [multivariateCdf_mvNuBSMeasure_of_pos Γ hα hβ hν ht]
  congr 1
  ext i
  simp [mvNuBSTransform_apply, nuBSTransform_def]

/-- Outside the positive orthant, the joint cumulative distribution function of `mvNuBSMeasure`
vanishes. -/
theorem multivariateCdf_mvNuBSMeasure_of_exists_nonpos {m : ℕ} {α β : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) {t : EuclideanSpace ℝ (Fin m)}
    (hβ : ∀ i, 0 < β i) (ht : ∃ i, t i ≤ 0) :
    multivariateCdf (mvNuBSMeasure m α β Γ ν) t = 0 :=
  multivariateCdf_mvGenNuBSMeasure_of_exists_nonpos Γ hβ ht

/-- Piecewise formula for the joint cumulative distribution function of `mvNuBSMeasure` on all of
`EuclideanSpace ℝ (Fin m)`. -/
theorem multivariateCdf_mvNuBSMeasure_eq {m : ℕ} {α β : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) {ν : ℝ} (t : EuclideanSpace ℝ (Fin m))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) :
    multivariateCdf (mvNuBSMeasure m α β Γ ν) t =
      if ∀ i, 0 < t i then
        multivariateCdf (multivariateGaussian 0 Γ) (mvNuBSTransform m α β ν t)
      else 0 :=
  multivariateCdf_mvGenNuBSMeasure_eq Γ t hα hβ (fun _ ↦ hν)

/-- Exact joint cumulative distribution function of the classical $p$-variate Birnbaum–Saunders
law `mvBSMeasure p α β Γ` on the positive orthant `{t | ∀ i, 0 < t i}`. -/
theorem multivariateCdf_mvBSMeasure_of_pos {p : ℕ} {α β : Fin p → ℝ}
    (Γ : Matrix (Fin p) (Fin p) ℝ) {t : EuclideanSpace ℝ (Fin p)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    multivariateCdf (mvBSMeasure p α β Γ) t =
      multivariateCdf (multivariateGaussian 0 Γ) (mvBSTransform p α β t) :=
  multivariateCdf_mvNuBSMeasure_of_pos Γ hα hβ one_half_pos ht

/-- Explicit square-root form of the joint cumulative distribution function of `mvBSMeasure` on
the positive orthant:
$P(T \le t) = \Phi_p((\sqrt{t_1 / \beta_1} - \sqrt{\beta_1 / t_1}) / \alpha_1, \dots,
(\sqrt{t_p / \beta_p} - \sqrt{\beta_p / t_p}) / \alpha_p; \Gamma)$. -/
theorem multivariateCdf_mvBSMeasure_of_pos_sqrt {p : ℕ} {α β : Fin p → ℝ}
    (Γ : Matrix (Fin p) (Fin p) ℝ) {t : EuclideanSpace ℝ (Fin p)}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    multivariateCdf (mvBSMeasure p α β Γ) t =
      multivariateCdf (multivariateGaussian 0 Γ)
        (WithLp.toLp 2 fun i ↦ (Real.sqrt (t i / β i) - Real.sqrt (β i / t i)) / α i) := by
  rw [multivariateCdf_mvBSMeasure_of_pos Γ hα hβ ht]
  congr 1
  ext i
  exact mvBSTransform_apply_eq_sqrt p α β t i

/-- Outside the positive orthant, the joint cumulative distribution function of `mvBSMeasure`
vanishes. -/
theorem multivariateCdf_mvBSMeasure_of_exists_nonpos {p : ℕ} {α β : Fin p → ℝ}
    (Γ : Matrix (Fin p) (Fin p) ℝ) {t : EuclideanSpace ℝ (Fin p)}
    (hβ : ∀ i, 0 < β i) (ht : ∃ i, t i ≤ 0) :
    multivariateCdf (mvBSMeasure p α β Γ) t = 0 :=
  multivariateCdf_mvNuBSMeasure_of_exists_nonpos Γ (1 / 2) hβ ht

/-- Real-valued joint probability density function of the multi-exponent multivariate
$\nu$-Birnbaum–Saunders distribution, vanishing outside the positive orthant. -/
def mvGenNuBSPDFReal (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if ∀ i, 0 < t i then
    TauCeti.Probability.multivariateGaussianPDFReal 0 Γ (mvNuBSTransformVec m α β ν t) *
      ∏ i, ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1)))
  else 0

/-- Extended-nonnegative-real joint probability density function of `mvGenNuBSMeasure`. -/
def mvGenNuBSPDF (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ENNReal.ofReal (mvGenNuBSPDFReal m α β ν Γ t)

/-- Definitional expansion of `mvGenNuBSPDFReal`. -/
theorem mvGenNuBSPDFReal_def (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    mvGenNuBSPDFReal m α β ν Γ t =
      if ∀ i, 0 < t i then
        TauCeti.Probability.multivariateGaussianPDFReal 0 Γ (mvNuBSTransformVec m α β ν t) *
          ∏ i, ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1)))
      else 0 := by rfl

/-- Definitional expansion of `mvGenNuBSPDF`. -/
theorem mvGenNuBSPDF_def (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    mvGenNuBSPDF m α β ν Γ t = ENNReal.ofReal (mvGenNuBSPDFReal m α β ν Γ t) := by rfl

/-- Real-valued joint probability density function of the multivariate $\nu$-Birnbaum–Saunders
distribution with common scalar exponent $\nu$. -/
def mvNuBSPDFReal (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  mvGenNuBSPDFReal m α β (fun _ ↦ ν) Γ t

/-- Extended-nonnegative-real joint probability density function of `mvNuBSMeasure`. -/
def mvNuBSPDF (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ENNReal.ofReal (mvNuBSPDFReal m α β Γ ν t)

/-- Definitional expansion of `mvNuBSPDFReal`. -/
theorem mvNuBSPDFReal_def (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    mvNuBSPDFReal m α β Γ ν t = mvGenNuBSPDFReal m α β (fun _ ↦ ν) Γ t := by rfl

/-- Definitional expansion of `mvNuBSPDF`. -/
theorem mvNuBSPDF_def (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    mvNuBSPDF m α β Γ ν t = ENNReal.ofReal (mvNuBSPDFReal m α β Γ ν t) := by rfl

/-- Real-valued joint probability density function of the classical $p$-variate Birnbaum–Saunders
distribution ($\nu = 1/2$). -/
def mvBSPDFReal (p : ℕ) (α β : Fin p → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (t : EuclideanSpace ℝ (Fin p)) : ℝ :=
  mvNuBSPDFReal p α β Γ (1 / 2) t

/-- Extended-nonnegative-real joint probability density function of `mvBSMeasure`. -/
def mvBSPDF (p : ℕ) (α β : Fin p → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (t : EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ENNReal.ofReal (mvBSPDFReal p α β Γ t)

/-- Definitional expansion of `mvBSPDFReal`. -/
theorem mvBSPDFReal_def (p : ℕ) (α β : Fin p → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (t : EuclideanSpace ℝ (Fin p)) :
    mvBSPDFReal p α β Γ t = mvNuBSPDFReal p α β Γ (1 / 2) t := by rfl

/-- Definitional expansion of `mvBSPDF`. -/
theorem mvBSPDF_def (p : ℕ) (α β : Fin p → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (t : EuclideanSpace ℝ (Fin p)) :
    mvBSPDF p α β Γ t = ENNReal.ofReal (mvBSPDFReal p α β Γ t) := by rfl

@[simp]
theorem mvGenNuBSPDFReal_of_pos (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : ∀ i, 0 < t i) :
    mvGenNuBSPDFReal m α β ν Γ t =
      TauCeti.Probability.multivariateGaussianPDFReal 0 Γ (mvNuBSTransformVec m α β ν t) *
        ∏ i, ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1))) := by
  rw [mvGenNuBSPDFReal_def, ite_eq_left ht]

@[simp]
theorem mvGenNuBSPDFReal_of_not_pos (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : ¬ ∀ i, 0 < t i) :
    mvGenNuBSPDFReal m α β ν Γ t = 0 := by
  rw [mvGenNuBSPDFReal_def, ite_eq_right ht]

@[simp]
theorem mvGenNuBSPDF_of_not_pos (m : ℕ) (α β ν : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : ¬ ∀ i, 0 < t i) :
    mvGenNuBSPDF m α β ν Γ t = 0 := by
  rw [mvGenNuBSPDF_def, mvGenNuBSPDFReal_of_not_pos m α β ν Γ ht, ENNReal.ofReal_zero]

@[simp]
theorem mvNuBSPDFReal_of_pos (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : ∀ i, 0 < t i) :
    mvNuBSPDFReal m α β Γ ν t =
      TauCeti.Probability.multivariateGaussianPDFReal 0 Γ (mvNuBSTransform m α β ν t) *
        ∏ i, ((ν / (α i * β i)) * ((t i / β i) ^ (ν - 1) + (β i / t i) ^ (ν + 1))) :=
  mvGenNuBSPDFReal_of_pos m α β (fun _ ↦ ν) Γ ht

@[simp]
theorem mvNuBSPDFReal_of_not_pos (m : ℕ) (α β : Fin m → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : ¬ ∀ i, 0 < t i) :
    mvNuBSPDFReal m α β Γ ν t = 0 :=
  mvGenNuBSPDFReal_of_not_pos m α β (fun _ ↦ ν) Γ ht

/-- Centered multivariate Gaussian density written explicitly in terms of the matrix determinant
and quadratic form `u ⬝ᵥ (Γ⁻¹ *ᵥ u)`. -/
theorem multivariateGaussianPDFReal_zero_apply {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 Γ u =
      (2 * Real.pi) ^ (-(p : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (u.ofLp ⬝ᵥ (Γ⁻¹ *ᵥ u.ofLp))) := by
  have hquad : ⟪u - 0, Γ⁻¹.toEuclideanLin (u - 0)⟫ = u.ofLp ⬝ᵥ (Γ⁻¹ *ᵥ u.ofLp) := by
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hexp : -⟪u - 0, Γ⁻¹.toEuclideanLin (u - 0)⟫ / 2 =
      -(1 / 2) * (u.ofLp ⬝ᵥ (Γ⁻¹ *ᵥ u.ofLp)) := by
    rw [hquad]; ring
  have hcard := congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 Γ) u
  simpa only [Fintype.card_fin, hexp] using hcard

/-- Explicit closed-form density formula for `mvNuBSPDFReal` on the positive orthant. -/
theorem mvNuBSPDFReal_of_pos_explicit {m : ℕ} {α β : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ) {ν : ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (ht : ∀ i, 0 < t i) :
    let u : Fin m → ℝ := fun i ↦ ((t i / β i) ^ ν - (β i / t i) ^ ν) / α i
    mvNuBSPDFReal m α β Γ ν t =
      ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (u ⬝ᵥ (Γ⁻¹ *ᵥ u)))) *
      ∏ i : Fin m, ((ν / (α i * β i)) *
        ((t i / β i) ^ (ν - 1) + (β i / t i) ^ (ν + 1))) := by
  intro u
  have hu : (mvNuBSTransform m α β ν t).ofLp = u := by
    ext i
    change mvNuBSTransform m α β ν t i = u i
    rw [mvNuBSTransform_apply, nuBSTransform_def]
  rw [mvNuBSPDFReal_of_pos m α β Γ ν ht, multivariateGaussianPDFReal_zero_apply, hu]

/-- Explicit closed-form density formula for the classical $p$-variate Birnbaum–Saunders density
`mvBSPDFReal p α β Γ t` on the positive orthant `{t | ∀ i, 0 < t i}`. -/
theorem mvBSPDFReal_of_pos_explicit {p : ℕ} {α β : Fin p → ℝ}
    (Γ : Matrix (Fin p) (Fin p) ℝ) {t : EuclideanSpace ℝ (Fin p)}
    (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    let u : Fin p → ℝ :=
      fun i ↦ ((t i / β i) ^ ((1 : ℝ) / 2) - (β i / t i) ^ ((1 : ℝ) / 2)) / α i
    mvBSPDFReal p α β Γ t =
      ((2 * Real.pi) ^ (-(p : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (u ⬝ᵥ (Γ⁻¹ *ᵥ u)))) *
      ∏ i : Fin p, ((1 / (2 * α i * β i)) *
        ((β i / t i) ^ ((1 : ℝ) / 2) + (β i / t i) ^ ((3 : ℝ) / 2))) := by
  intro u
  rw [mvBSPDFReal_def, mvNuBSPDFReal_of_pos_explicit Γ ht]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow : (t i / β i) ^ ((1 : ℝ) / 2 - 1) = (β i / t i) ^ ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (div_pos (ht i) (hβ i)).le,
      ← Real.inv_rpow (div_pos (ht i) (hβ i)).le, inv_div]
  rw [hpow, show (1 : ℝ) / 2 + 1 = 3 / 2 by ring]
  ring

/-- Square-root and reciprocal-power presentation of `mvBSPDFReal` on the positive orthant when
`0 ≤ Γ.det` (in particular for every positive-definite correlation matrix `Γ`). -/
theorem mvBSPDFReal_of_pos_sqrt {p : ℕ} {α β : Fin p → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {t : EuclideanSpace ℝ (Fin p)}
    (hdet : 0 ≤ Γ.det) (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    let u : Fin p → ℝ :=
      fun i ↦ (Real.sqrt (t i / β i) - Real.sqrt (β i / t i)) / α i
    mvBSPDFReal p α β Γ t =
      (1 / ((2 * Real.pi) ^ ((p : ℝ) / 2) * Γ.det ^ ((1 : ℝ) / 2)) *
        Real.exp (-(1 / 2) * (u ⬝ᵥ (Γ⁻¹ *ᵥ u)))) *
      ∏ i : Fin p, ((1 / (2 * α i * β i)) *
        ((β i / t i) ^ ((1 : ℝ) / 2) + (β i / t i) ^ ((3 : ℝ) / 2))) := by
  intro u
  rw [mvBSPDFReal_of_pos_explicit Γ hβ ht]
  have hpi : (2 * Real.pi) ^ (-(p : ℝ) / 2) = ((2 * Real.pi) ^ ((p : ℝ) / 2))⁻¹ := by
    rw [show -(p : ℝ) / 2 = -((p : ℝ) / 2) by ring, Real.rpow_neg Real.two_pi_pos.le]
  have hd : Γ.det ^ (-(1 : ℝ) / 2) = (Γ.det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet]
  have hu : (fun i ↦ ((t i / β i) ^ ((1 : ℝ) / 2) - (β i / t i) ^ ((1 : ℝ) / 2)) / α i) = u := by
    ext i
    simp only [u, Real.sqrt_eq_rpow]
  rw [hpi, hd, hu]
  ring

@[fun_prop]
theorem measurable_mvGenNuBSPDFReal (m : ℕ) (α β ν : Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (mvGenNuBSPDFReal m α β ν Γ) := by
  unfold mvGenNuBSPDFReal
  refine Measurable.ite EuclideanSpace.measurableSet_setOf_forall_pos ?_ measurable_const
  exact ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 Γ).comp
    (measurable_mvNuBSTransformVec m α β ν)).mul (by fun_prop)

@[fun_prop]
theorem measurable_mvGenNuBSPDF (m : ℕ) (α β ν : Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (mvGenNuBSPDF m α β ν Γ) :=
  (measurable_mvGenNuBSPDFReal m α β ν Γ).ennreal_ofReal

@[fun_prop]
theorem measurable_mvNuBSPDFReal (m : ℕ) (α β : Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) :
    Measurable (mvNuBSPDFReal m α β Γ ν) :=
  measurable_mvGenNuBSPDFReal m α β (fun _ ↦ ν) Γ

@[fun_prop]
theorem measurable_mvNuBSPDF (m : ℕ) (α β : Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ) :
    Measurable (mvNuBSPDF m α β Γ ν) :=
  (measurable_mvNuBSPDFReal m α β Γ ν).ennreal_ofReal

@[fun_prop]
theorem measurable_mvBSPDFReal (p : ℕ) (α β : Fin p → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (mvBSPDFReal p α β Γ) :=
  measurable_mvNuBSPDFReal p α β Γ (1 / 2)

@[fun_prop]
theorem measurable_mvBSPDF (p : ℕ) (α β : Fin p → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (mvBSPDF p α β Γ) :=
  (measurable_mvBSPDFReal p α β Γ).ennreal_ofReal

/-- Nonnegativity of `mvGenNuBSPDFReal` for positive shape, scale, and exponent parameters. -/
theorem mvGenNuBSPDFReal_nonneg {m : ℕ} {α β ν : Fin m → ℝ}
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i)
    (t : EuclideanSpace ℝ (Fin m)) :
    0 ≤ mvGenNuBSPDFReal m α β ν Γ t := by
  by_cases ht : ∀ i, 0 < t i
  · rw [mvGenNuBSPDFReal_of_pos m α β ν Γ ht]
    exact mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 Γ _)
      (mvNuBSJacobianProd_pos hα hβ hν ht).le
  · rw [mvGenNuBSPDFReal_of_not_pos m α β ν Γ ht]

/-- Strict positivity of `mvGenNuBSPDFReal` on the positive orthant whenever `0 < Γ.det`. -/
theorem mvGenNuBSPDFReal_pos {m : ℕ} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (hdet : 0 < Γ.det) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hν : ∀ i, 0 < ν i) (ht : ∀ i, 0 < t i) :
    0 < mvGenNuBSPDFReal m α β ν Γ t := by
  rw [mvGenNuBSPDFReal_of_pos m α β ν Γ ht]
  exact mul_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet 0 _)
    (mvNuBSJacobianProd_pos hα hβ hν ht)

/-- Strict positivity of `mvNuBSPDFReal` on the positive orthant whenever `0 < Γ.det`. -/
theorem mvNuBSPDFReal_pos {m : ℕ} {α β : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {ν : ℝ} {t : EuclideanSpace ℝ (Fin m)}
    (hdet : 0 < Γ.det) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hν : 0 < ν) (ht : ∀ i, 0 < t i) :
    0 < mvNuBSPDFReal m α β Γ ν t :=
  mvGenNuBSPDFReal_pos hdet hα hβ (fun _ ↦ hν) ht

/-- Exact Lebesgue density representation of `mvGenNuBSMeasure` for positive-definite `Γ`. -/
theorem mvGenNuBSMeasure_eq_withDensity {m : ℕ} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    mvGenNuBSMeasure m α β ν Γ = volume.withDensity (mvGenNuBSPDF m α β ν Γ) := by
  ext s hs
  let g := mvNuBSInvTransformVec m α β ν
  let h := mvNuBSTransformVec m α β ν
  let posOrth : Set (EuclideanSpace ℝ (Fin m)) := {t | ∀ i, 0 < t i}
  have hpos_meas : MeasurableSet posOrth := EuclideanSpace.measurableSet_setOf_forall_pos
  have hg_meas : Measurable g := measurable_mvNuBSInvTransformVec m α β ν
  rw [mvGenNuBSMeasure_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ 0,
    Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs), withDensity_apply _ hs]
  have himg : h '' (s ∩ posOrth) = g ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨t, ⟨hts, ht0⟩, rfl⟩
      simpa [g, h, mvNuBSInvTransformVec_mvNuBSTransformVec hα hβ hν ht0] using hts
    · intro hzs
      exact ⟨g z, ⟨hzs, mvNuBSInvTransformVec_pos hβ z⟩,
        mvNuBSTransformVec_mvNuBSInvTransformVec hα hβ hν z⟩
  let f' : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦
      (ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1)))
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.inter hpos_meas)
    (f' := f') (fun t ht ↦ (hasFDerivAt_mvNuBSTransformVec hβ ht.2).hasFDerivWithinAt)
    ((injOn_mvNuBSTransformVec hα hβ hν).mono inter_subset_right)]
  have hunion : (s ∩ posOrth) ∪ (s \ posOrth) = s := inter_union_sdiff s posOrth
  conv_rhs =>
    rw [← hunion, lintegral_union (hs.diff hpos_meas)
      (disjoint_sdiff_self_right.mono_left inter_subset_right)]
  have hzero : ∫⁻ t in s \ posOrth, mvGenNuBSPDF m α β ν Γ t = 0 :=
    setLIntegral_eq_zero (hs.diff hpos_meas) fun t ht ↦
      mvGenNuBSPDF_of_not_pos m α β ν Γ ht.2
  rw [hzero, add_zero]
  refine setLIntegral_congr_fun (hs.inter hpos_meas) fun t ht ↦ ?_
  have hdet : (f' t).det =
      ∏ i, ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1))) :=
    Matrix.det_toEuclideanCLM_diagonal _
  have hprod_pos : 0 < ∏ i,
      ((ν i / (α i * β i)) * ((t i / β i) ^ (ν i - 1) + (β i / t i) ^ (ν i + 1))) :=
    mvNuBSJacobianProd_pos hα hβ hν ht.2
  have hpdf_def := congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 Γ) (h t)
  rw [hdet, abs_of_pos hprod_pos, hpdf_def, ← ENNReal.ofReal_mul hprod_pos.le, mul_comm,
    ← mvGenNuBSPDFReal_of_pos m α β ν Γ ht.2, ← mvGenNuBSPDF_def]

/-- Exact Lebesgue density representation of `mvNuBSMeasure` for positive-definite `Γ`. -/
theorem mvNuBSMeasure_eq_withDensity {m : ℕ} {α β : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {ν : ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) :
    mvNuBSMeasure m α β Γ ν = volume.withDensity (mvNuBSPDF m α β Γ ν) :=
  mvGenNuBSMeasure_eq_withDensity hΓ hα hβ (fun _ ↦ hν)

/-- Exact Lebesgue density representation of `mvBSMeasure` for positive-definite `Γ`. -/
theorem mvBSMeasure_eq_withDensity {p : ℕ} {α β : Fin p → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    mvBSMeasure p α β Γ = volume.withDensity (mvBSPDF p α β Γ) :=
  mvNuBSMeasure_eq_withDensity hΓ hα hβ one_half_pos

/-- Any random vector with law `mvGenNuBSMeasure m α β ν Γ` admits a Lebesgue probability density
when `Γ.PosDef` and all parameters are positive. -/
theorem hasPDF_of_hasLaw_mvGenNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {T : Ω → EuclideanSpace ℝ (Fin m)} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i)
    (hT : HasLaw T (mvGenNuBSMeasure m α β ν Γ) P) : HasPDF T P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_mvGenNuBSPDF m α β ν Γ).aemeasurable
    (mvGenNuBSMeasure_eq_withDensity hΓ hα hβ hν ▸ hT)

/-- Almost-everywhere identification of `pdf T P` with `mvGenNuBSPDF m α β ν Γ`. -/
theorem pdf_ae_eq_mvGenNuBSPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {T : Ω → EuclideanSpace ℝ (Fin m)} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i)
    (hT : HasLaw T (mvGenNuBSMeasure m α β ν Γ) P) :
    pdf T P =ᵐ[volume] mvGenNuBSPDF m α β ν Γ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_mvGenNuBSPDF m α β ν Γ).aemeasurable
    (mvGenNuBSMeasure_eq_withDensity hΓ hα hβ hν ▸ hT)

/-- Any random vector with law `mvNuBSMeasure m α β Γ ν` admits a Lebesgue probability density
when `Γ.PosDef` and all parameters are positive. -/
theorem hasPDF_of_hasLaw_mvNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {T : Ω → EuclideanSpace ℝ (Fin m)} {α β : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {ν : ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν)
    (hT : HasLaw T (mvNuBSMeasure m α β Γ ν) P) : HasPDF T P :=
  hasPDF_of_hasLaw_mvGenNuBSMeasure hΓ hα hβ (fun _ ↦ hν) hT

/-- Any random vector with law `mvBSMeasure p α β Γ` admits a Lebesgue probability density when
`Γ.PosDef` and shape/scale parameters are positive. -/
theorem hasPDF_of_hasLaw_mvBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {T : Ω → EuclideanSpace ℝ (Fin p)} {α β : Fin p → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hT : HasLaw T (mvBSMeasure p α β Γ) P) : HasPDF T P :=
  hasPDF_of_hasLaw_mvNuBSMeasure hΓ hα hβ one_half_pos hT

/-- Normalization `∫⁻ t, mvGenNuBSPDF m α β ν Γ t = 1` for positive-definite `Γ`. -/
@[simp]
theorem lintegral_mvGenNuBSPDF_eq_one {m : ℕ} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    ∫⁻ t, mvGenNuBSPDF m α β ν Γ t = 1 := by
  have h := measure_univ (μ := mvGenNuBSMeasure m α β ν Γ)
  rwa [mvGenNuBSMeasure_eq_withDensity hΓ hα hβ hν, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- Lebesgue integrability of `mvGenNuBSPDFReal m α β ν Γ` for positive-definite `Γ`. -/
theorem integrable_mvGenNuBSPDFReal {m : ℕ} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    Integrable (mvGenNuBSPDFReal m α β ν Γ) :=
  TauCeti.Probability.integrable_of_eq_withDensity
    (mvGenNuBSMeasure_eq_withDensity hΓ hα hβ hν)
    (measurable_mvGenNuBSPDFReal m α β ν Γ).aemeasurable
    (ae_of_all _ (mvGenNuBSPDFReal_nonneg Γ hα hβ hν))

/-- Bochner integral normalization `∫ t, mvGenNuBSPDFReal m α β ν Γ t = 1` for
positive-definite `Γ`. -/
@[simp]
theorem integral_mvGenNuBSPDFReal_eq_one {m : ℕ} {α β ν : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : ∀ i, 0 < ν i) :
    ∫ t, mvGenNuBSPDFReal m α β ν Γ t = 1 := by
  have h := lintegral_mvGenNuBSPDF_eq_one hΓ hα hβ hν
  simp_rw [mvGenNuBSPDF_def] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mvGenNuBSPDFReal hΓ hα hβ hν)
    (ae_of_all _ (mvGenNuBSPDFReal_nonneg Γ hα hβ hν)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (mvGenNuBSPDFReal_nonneg Γ hα hβ hν)) zero_le_one).mp h

/-- Normalization `∫⁻ t, mvNuBSPDF m α β Γ ν t = 1` for positive-definite `Γ`. -/
@[simp]
theorem lintegral_mvNuBSPDF_eq_one {m : ℕ} {α β : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {ν : ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) :
    ∫⁻ t, mvNuBSPDF m α β Γ ν t = 1 :=
  lintegral_mvGenNuBSPDF_eq_one hΓ hα hβ (fun _ ↦ hν)

/-- Bochner integral normalization `∫ t, mvNuBSPDFReal m α β Γ ν t = 1` for
positive-definite `Γ`. -/
@[simp]
theorem integral_mvNuBSPDFReal_eq_one {m : ℕ} {α β : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {ν : ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hν : 0 < ν) :
    ∫ t, mvNuBSPDFReal m α β Γ ν t = 1 :=
  integral_mvGenNuBSPDFReal_eq_one hΓ hα hβ (fun _ ↦ hν)

/-- Normalization `∫⁻ t, mvBSPDF p α β Γ t = 1` for positive-definite `Γ`. -/
@[simp]
theorem lintegral_mvBSPDF_eq_one {p : ℕ} {α β : Fin p → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∫⁻ t, mvBSPDF p α β Γ t = 1 :=
  lintegral_mvNuBSPDF_eq_one hΓ hα hβ one_half_pos

/-- Bochner integral normalization `∫ t, mvBSPDFReal p α β Γ t = 1` for positive-definite `Γ`. -/
@[simp]
theorem integral_mvBSPDFReal_eq_one {p : ℕ} {α β : Fin p → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∫ t, mvBSPDFReal p α β Γ t = 1 :=
  integral_mvNuBSPDFReal_eq_one hΓ hα hβ one_half_pos

/-! ### 4. Coordinate marginals, reciprocal symmetries, dimension-1 bridge, and 3D witness -/

/-- Every coordinate marginal of `mvGenNuBSMeasure m α β ν Γ` is `nuBSMeasure (α i) (β i) (ν i)`
whenever `IsCorrelationMatrix Γ`. -/
@[simp]
theorem map_eval_mvGenNuBSMeasure {m : ℕ} (α β ν : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : IsCorrelationMatrix Γ) (i : Fin m) :
    (mvGenNuBSMeasure m α β ν Γ).map (fun t ↦ t i) = nuBSMeasure (α i) (β i) (ν i) := by
  rw [mvGenNuBSMeasure_def, nuBSMeasure_def, ← hΓ.map_eval_multivariateGaussian i,
    Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable
      (measurable_mvNuBSInvTransformVec m α β ν),
    Measure.map_map (measurable_nuBSInvTransform (α i) (β i) (ν i))
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable]
  rfl

/-- Every coordinate marginal of `mvNuBSMeasure m α β Γ ν` is `nuBSMeasure (α i) (β i) ν`
whenever `IsCorrelationMatrix Γ`. -/
@[simp]
theorem map_eval_mvNuBSMeasure {m : ℕ} (α β : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (ν : ℝ) (hΓ : IsCorrelationMatrix Γ) (i : Fin m) :
    (mvNuBSMeasure m α β Γ ν).map (fun t ↦ t i) = nuBSMeasure (α i) (β i) ν :=
  map_eval_mvGenNuBSMeasure α β (fun _ ↦ ν) hΓ i

/-- Every coordinate marginal of `mvBSMeasure p α β Γ` is `bsMeasure (α i) (β i)` whenever
`IsCorrelationMatrix Γ`. -/
@[simp]
theorem map_eval_mvBSMeasure {p : ℕ} (α β : Fin p → ℝ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : IsCorrelationMatrix Γ) (i : Fin p) :
    (mvBSMeasure p α β Γ).map (fun t ↦ t i) = bsMeasure (α i) (β i) := by
  rw [mvBSMeasure_def, bsMeasure_def]
  exact map_eval_mvNuBSMeasure α β (1 / 2) hΓ i

/-- Random-vector version of coordinate marginal preservation for `mvNuBSMeasure`. -/
theorem hasLaw_eval_mvNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {T : Ω → EuclideanSpace ℝ (Fin m)} {α β : Fin m → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {ν : ℝ} (hΓ : IsCorrelationMatrix Γ)
    (hT : HasLaw T (mvNuBSMeasure m α β Γ ν) P) (i : Fin m) :
    HasLaw (fun ω ↦ T ω i) (nuBSMeasure (α i) (β i) ν) P :=
  map_eval_mvNuBSMeasure α β ν hΓ i ▸
    (hasLaw_map (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.aemeasurable).comp hT

/-- Reindexing/projecting coordinates of `mvGenNuBSMeasure` along `f : Fin k → Fin m` yields
`mvGenNuBSMeasure` with reindexed parameters and submatrix `Γ.submatrix f f`. -/
theorem map_comp_mvGenNuBSMeasure {m k : ℕ} (α β ν : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosSemidef) (f : Fin k → Fin m) :
    (mvGenNuBSMeasure m α β ν Γ).map (fun t ↦ WithLp.toLp 2 fun r ↦ t (f r)) =
      mvGenNuBSMeasure k (α ∘ f) (β ∘ f) (ν ∘ f) (Γ.submatrix f f) := by
  have hm1 : Measurable fun t : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 fun r ↦ t (f r) :=
    (PiLp.continuous_toLp 2 fun _ : Fin k ↦ ℝ).measurable.comp
      (Measurable.of_eval fun r ↦
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) (f r)).measurable)
  have hzero : (WithLp.toLp 2 fun r : Fin k ↦ (0 : EuclideanSpace ℝ (Fin m)) (f r)) = 0 := by
    ext r; rfl
  rw [mvGenNuBSMeasure_def, mvGenNuBSMeasure_def,
    ← hzero, ← TauCeti.Probability.map_comp_multivariateGaussian 0 hΓ f,
    Measure.map_map hm1 (measurable_mvNuBSInvTransformVec m α β ν),
    Measure.map_map (measurable_mvNuBSInvTransformVec k (α ∘ f) (β ∘ f) (ν ∘ f)) hm1]
  rfl

/-- Subset-reciprocal transformation on `EuclideanSpace ℝ (Fin m)` inverting coordinates in `S`
and fixing coordinates outside `S`. -/
def mvSubsetInv (m : ℕ) (S : Finset (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then (t i)⁻¹ else t i

/-- Definitional expansion of `mvSubsetInv`. -/
theorem mvSubsetInv_def (m : ℕ) (S : Finset (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    mvSubsetInv m S t = WithLp.toLp 2 fun i ↦ if i ∈ S then (t i)⁻¹ else t i := by rfl

@[simp, grind =]
theorem mvSubsetInv_apply (m : ℕ) (S : Finset (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    mvSubsetInv m S t i = if i ∈ S then (t i)⁻¹ else t i := by rfl

@[fun_prop]
theorem measurable_mvSubsetInv (m : ℕ) (S : Finset (Fin m)) :
    Measurable (mvSubsetInv m S) :=
  (PiLp.continuous_toLp 2 fun _ : Fin m ↦ ℝ).measurable.comp
    (Measurable.of_eval fun i ↦ by
      by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte]
      · exact measurable_inv.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable
      · exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable)

/-- Diagonal sign matrix with entry `-1` on `S` and `1` off `S`. -/
def subsetSignDiag (m : ℕ) (S : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ S then (-1 : ℝ) else 1

/-- Definitional expansion of `subsetSignDiag`. -/
theorem subsetSignDiag_def (m : ℕ) (S : Finset (Fin m)) :
    subsetSignDiag m S = Matrix.diagonal fun i ↦ if i ∈ S then (-1 : ℝ) else 1 := by rfl

/-- Conjugating a positive-definite correlation matrix by `subsetSignDiag m S` preserves
`IsCorrelationMatrix`. -/
theorem IsCorrelationMatrix.subsetSignDiag_conj {m : ℕ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : IsCorrelationMatrix Γ) (S : Finset (Fin m)) :
    IsCorrelationMatrix (subsetSignDiag m S * Γ * (subsetSignDiag m S)ᵀ) := by
  rw [subsetSignDiag_def]
  exact hΓ.diagonal_conj fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

/-- Subset-reciprocal transformation law: inverting coordinates in `S : Finset (Fin m)` sends
`mvGenNuBSMeasure m α β ν Γ` (for `Γ.PosSemidef`) to the multivariate $\nu$-BS law with inverted
scales `(β i)⁻¹` on `S`, unchanged exponents `ν`, and sign-conjugated matrix
`D * Γ * Dᵀ` (`D = subsetSignDiag m S`). -/
theorem map_subsetInv_mvGenNuBSMeasure {m : ℕ} (α β ν : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosSemidef) (S : Finset (Fin m)) :
    (mvGenNuBSMeasure m α β ν Γ).map (mvSubsetInv m S) =
      mvGenNuBSMeasure m α (fun i ↦ if i ∈ S then (β i)⁻¹ else β i) ν
        (subsetSignDiag m S * Γ * (subsetSignDiag m S)ᵀ) := by
  let D := subsetSignDiag m S
  let β' : Fin m → ℝ := fun i ↦ if i ∈ S then (β i)⁻¹ else β i
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) hΓ D 0
  simp only [map_zero, add_zero] at haff
  have hmD : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ D.toEuclideanLin x) :=
    D.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [mvGenNuBSMeasure_def, mvGenNuBSMeasure_def, ← haff,
    Measure.map_map (measurable_mvSubsetInv m S) (measurable_mvNuBSInvTransformVec m α β ν),
    Measure.map_map (measurable_mvNuBSInvTransformVec m α β' ν) hmD]
  congr 1
  ext z i
  simp only [Function.comp_apply, mvSubsetInv_apply, mvNuBSInvTransformVec_apply, β', D,
    subsetSignDiag_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, neg_one_mul]
    have hneg := (nuBSInvTransform_neg (α i) (β i)⁻¹ (ν i) (z i)).symm
    rwa [inv_inv] at hneg
  · simp [hi]

/-- Subset-reciprocal transformation law for `mvNuBSMeasure`. -/
theorem map_subsetInv_mvNuBSMeasure {m : ℕ} (α β : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (ν : ℝ) (hΓ : Γ.PosSemidef) (S : Finset (Fin m)) :
    (mvNuBSMeasure m α β Γ ν).map (mvSubsetInv m S) =
      mvNuBSMeasure m α (fun i ↦ if i ∈ S then (β i)⁻¹ else β i)
        (subsetSignDiag m S * Γ * (subsetSignDiag m S)ᵀ) ν :=
  map_subsetInv_mvGenNuBSMeasure α β (fun _ ↦ ν) hΓ S

/-- Subset-reciprocal transformation law for `mvBSMeasure`. -/
theorem map_subsetInv_mvBSMeasure {p : ℕ} (α β : Fin p → ℝ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef) (S : Finset (Fin p)) :
    (mvBSMeasure p α β Γ).map (mvSubsetInv p S) =
      mvBSMeasure p α (fun i ↦ if i ∈ S then (β i)⁻¹ else β i)
        (subsetSignDiag p S * Γ * (subsetSignDiag p S)ᵀ) :=
  map_subsetInv_mvNuBSMeasure α β (1 / 2) hΓ S

/-- Full coordinatewise reciprocal invariance of `mvGenNuBSMeasure`: inverting every coordinate
inverts every scale parameter $\beta_i \mapsto \beta_i^{-1}$ while preserving all shapes $\alpha_i$,
all exponents $\nu_i$, and the full covariance/correlation matrix $\Gamma$ unchanged. -/
@[simp]
theorem map_allInv_mvGenNuBSMeasure {m : ℕ} (α β ν : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosSemidef) :
    (mvGenNuBSMeasure m α β ν Γ).map (fun t ↦ WithLp.toLp 2 fun i ↦ (t i)⁻¹) =
      mvGenNuBSMeasure m α (fun i ↦ (β i)⁻¹) ν Γ := by
  have hfun : (fun t : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 fun i ↦ (t i)⁻¹) =
      mvSubsetInv m Finset.univ := by
    ext t i; simp [mvSubsetInv_apply]
  have hD : subsetSignDiag m Finset.univ = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [subsetSignDiag_def, hij]
  have hconj : subsetSignDiag m Finset.univ * Γ * (subsetSignDiag m Finset.univ)ᵀ = Γ := by
    rw [hD, Matrix.transpose_neg, Matrix.transpose_one]
    simp
  simpa [hfun, hconj] using map_subsetInv_mvGenNuBSMeasure α β ν hΓ Finset.univ

/-- Full coordinatewise reciprocal invariance of `mvNuBSMeasure`. -/
@[simp]
theorem map_allInv_mvNuBSMeasure {m : ℕ} (α β : Fin m → ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (ν : ℝ) (hΓ : Γ.PosSemidef) :
    (mvNuBSMeasure m α β Γ ν).map (fun t ↦ WithLp.toLp 2 fun i ↦ (t i)⁻¹) =
      mvNuBSMeasure m α (fun i ↦ (β i)⁻¹) Γ ν :=
  map_allInv_mvGenNuBSMeasure α β (fun _ ↦ ν) hΓ

/-- Full coordinatewise reciprocal invariance of `mvBSMeasure`. -/
@[simp]
theorem map_allInv_mvBSMeasure {p : ℕ} (α β : Fin p → ℝ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef) :
    (mvBSMeasure p α β Γ).map (fun t ↦ WithLp.toLp 2 fun i ↦ (t i)⁻¹) =
      mvBSMeasure p α (fun i ↦ (β i)⁻¹) Γ :=
  map_allInv_mvNuBSMeasure α β (1 / 2) hΓ

/-- Dimension-one projection bridge: pushing `mvNuBSMeasure 1 (fun _ ↦ α) (fun _ ↦ β) 1 ν`
forward along `fun x ↦ x 0` recovers `nuBSMeasure α β ν`. -/
@[simp]
theorem map_fin_one_mvNuBSMeasure (α β ν : ℝ) :
    (mvNuBSMeasure 1 (fun _ ↦ α) (fun _ ↦ β) 1 ν).map (fun x ↦ x 0) =
      nuBSMeasure α β ν :=
  map_eval_mvNuBSMeasure (fun _ ↦ α) (fun _ ↦ β) ν (isCorrelationMatrix_one 1) 0

/-- Dimension-one embedding bridge: pushing `nuBSMeasure α β ν` forward along
`t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)` recovers `mvNuBSMeasure 1 (fun _ ↦ α) (fun _ ↦ β) 1 ν`. -/
theorem map_toLp_fin_one_nuBSMeasure (α β ν : ℝ) :
    (nuBSMeasure α β ν).map (fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t) =
      mvNuBSMeasure 1 (fun _ ↦ α) (fun _ ↦ β) 1 ν := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he_apply : (fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t) = e := rfl
  rw [← map_fin_one_mvNuBSMeasure α β ν, he_apply]
  have hcomp : (e : ℝ → EuclideanSpace ℝ (Fin 1)) ∘ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
      id := by
    ext x i
    rw [Fin.eq_zero i]
    rfl
  rw [Measure.map_map e.measurable
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable, hcomp, Measure.map_id]

/-- Dimension-one CDF bridge: `multivariateCdf` of `mvNuBSMeasure 1 (fun _ ↦ α) (fun _ ↦ β) 1 ν`
agrees with univariate `cdf (nuBSMeasure α β ν)`. -/
theorem multivariateCdf_fin_one_mvNuBSMeasure (α β ν t₀ : ℝ) :
    multivariateCdf (mvNuBSMeasure 1 (fun _ ↦ α) (fun _ ↦ β) 1 ν)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ t₀) = cdf (nuBSMeasure α β ν) t₀ := by
  rw [← map_toLp_fin_one_nuBSMeasure α β ν]
  exact multivariateCdf_map_fin_one_eq_cdf (nuBSMeasure α β ν) t₀

/-- Explicit $3 \times 3$ non-diagonal equicorrelation matrix with unit diagonal and off-diagonal
entries equal to $1 / 2$. -/
def exampleCorrMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 / 2

/-- Definitional expansion of `exampleCorrMatrix3`. -/
theorem exampleCorrMatrix3_def :
    exampleCorrMatrix3 = Matrix.of fun i j ↦ if i = j then 1 else 1 / 2 := by rfl

/-- `exampleCorrMatrix3` has non-zero off-diagonal correlation $1 / 2$ between coordinates $0$
and $1$. -/
theorem exampleCorrMatrix3_zero_one : exampleCorrMatrix3 0 1 = 1 / 2 := by
  simp [exampleCorrMatrix3_def]

/-- Non-diagonality of `exampleCorrMatrix3`. -/
theorem exampleCorrMatrix3_zero_one_ne_zero : exampleCorrMatrix3 0 1 ≠ 0 := by
  rw [exampleCorrMatrix3_zero_one]; norm_num

/-- `exampleCorrMatrix3` is a genuine $3 \times 3$ positive-definite correlation matrix. -/
theorem isCorrelationMatrix_exampleCorrMatrix3 : IsCorrelationMatrix exampleCorrMatrix3 := by
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_, fun i ↦ ?_⟩
  · ext i j
    simp [exampleCorrMatrix3_def, eq_comm]
  · have hquad : star x ⬝ᵥ (exampleCorrMatrix3 *ᵥ x) =
        (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (1 / 2) * (x 0 + x 1 + x 2) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        exampleCorrMatrix3_def, Matrix.of_apply]
      norm_num
      ring
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      apply hx
      ext i
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      fin_cases i <;> simp_all
    rw [hquad]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  · simp [exampleCorrMatrix3_def]

/-- Concrete $3$-dimensional non-degenerate intended-domain witness verifying joint satisfiability
of all hypotheses for `mvNuBSMeasure` on a correlated $3 \times 3$ correlation structure with
distinct positive shapes $\alpha = (1, 2, 3)$, distinct positive scales $\beta = (1, 2, 4)$, and
exponent $\nu = 1 / 3 \in (0, 1)$. -/
theorem exampleCorrMatrix3_mvNuBS_witness :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let β : Fin 3 → ℝ := ![1, 2, 4]
    let ν : ℝ := 1 / 3
    let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 β
    IsCorrelationMatrix exampleCorrMatrix3 ∧
      exampleCorrMatrix3 0 1 ≠ 0 ∧
      (∀ i, 0 < α i) ∧
      (∀ i, 0 < β i) ∧
      0 < ν ∧ ν < 1 ∧
      mvNuBSMeasure 3 α β exampleCorrMatrix3 ν =
        volume.withDensity (mvNuBSPDF 3 α β exampleCorrMatrix3 ν) ∧
      0 < mvNuBSPDFReal 3 α β exampleCorrMatrix3 ν t ∧
      multivariateCdf (mvNuBSMeasure 3 α β exampleCorrMatrix3 ν) t =
        multivariateCdf (multivariateGaussian 0 exampleCorrMatrix3) 0 := by
  intro α β ν t
  have hΓ : IsCorrelationMatrix exampleCorrMatrix3 := isCorrelationMatrix_exampleCorrMatrix3
  have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hβ : ∀ i, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hν : 0 < ν := by norm_num [ν]
  have hν1 : ν < 1 := by norm_num [ν]
  have ht : ∀ i, 0 < t i := fun i ↦ hβ i
  refine ⟨hΓ, exampleCorrMatrix3_zero_one_ne_zero, hα, hβ, hν, hν1,
    mvNuBSMeasure_eq_withDensity hΓ.posDef hα hβ hν,
    mvNuBSPDFReal_pos hΓ.det_pos hα hβ hν ht, ?_⟩
  rw [multivariateCdf_mvNuBSMeasure_of_pos exampleCorrMatrix3 hα hβ hν ht, mvNuBSTransform_def,
    mvNuBSTransformVec_scale hβ]

end Papers.arxiv_2109_00880
