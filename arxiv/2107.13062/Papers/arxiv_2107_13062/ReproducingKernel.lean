module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reproducing Kernel Parametric Derivative Operators

This module formalizes the nonlocal integral and discrete reproducing-kernel (RK) parametric
derivative operators on two-dimensional local tangent-plane coordinates from Section 3.2 of
Behzadinasab, Alaydin, Trask, and Bazilevs (`arXiv:2107.13062v1`).

## Main declarations

* `Papers.arxiv_2107_13062.bondDiffState`, `Papers.arxiv_2107_13062.contParamDeriv1`: bond
  difference state
  `f q - f p` and continuous nonlocal first-order operator `∫ q, Φ₁ (xi p q) j • (f q - f p) ∂μ`.
* `Papers.arxiv_2107_13062.rkKernel1`, `Papers.arxiv_2107_13062.rkKernel2`,
  `Papers.arxiv_2107_13062.discParamDeriv1`,
  `Papers.arxiv_2107_13062.discParamDeriv2`: kernel component extractors and nodal-quadrature
  operators.
* `Papers.arxiv_2107_13062.rkMonomialDim`, `Papers.arxiv_2107_13062.rkMonomialExp`,
  `Papers.arxiv_2107_13062.rkMonomialExpEquiv`, `Papers.arxiv_2107_13062.rkMonomialVec`:
  bivariate monomial
  dimension `n * (n + 3) / 2`, exponent map, bijection, and monomial vector `Ξ^{[n]}(ξ)`.
* `Papers.arxiv_2107_13062.rkMomentMatrix`, `Papers.arxiv_2107_13062.isSymm_rkMomentMatrix`,
  `Papers.arxiv_2107_13062.posSemidef_rkMomentMatrix`,
  `Papers.arxiv_2107_13062.posDef_rkMomentMatrix_iff`:
  discrete moment matrix `M^{[n]}_{(P)}` and its symmetry and positivity/unisolvence criteria.
* `Papers.arxiv_2107_13062.rkDiffExtractMatrix`, `Papers.arxiv_2107_13062.rkKernelVec`:
  extraction matrix
  `Ξ̃^{[n]}` and reproducing-kernel bond vector `Φ^{[n]}_{\langle P - Q \rangle}`.
* `Papers.arxiv_2107_13062.sum_area_rkKernelVec_mul_rkMonomialVec`,
  `Papers.arxiv_2107_13062.discParamDeriv1_rkKernelVec_mvPolynomial`,
  `Papers.arxiv_2107_13062.discParamDeriv2_rkKernelVec_mvPolynomial`: discrete reproducing moment
  identity and bivariate polynomial derivative exactness up to total degree `n`.
* `Papers.arxiv_2107_13062.rkMonomialVec_three`,
  `Papers.arxiv_2107_13062.rkDiffExtractMatrix_three`,
  `Papers.arxiv_2107_13062.posDef_rkMomentMatrix_two_sixNode`,
  `Papers.arxiv_2107_13062.isUnit_det_rkMomentMatrix_two_sixNode`,
  `Papers.arxiv_2107_13062.discParamDeriv2_rkKernelVec_one`,
  `Papers.arxiv_2107_13062.discParamDeriv2_rkKernelVec_one_ne_pderiv_sq`: cubic (`n = 3`) basis,
  explicit
  6-node unisolvent stencil in `ℝ²` (`n = 2`), and necessity of `n ≥ 2`.

## Source correspondence

* Section 3.2 (`\label{sec:PD_gradient}`, lines 515--600 of `main.tex` in `arXiv:2107.13062v1`):
  `\label{eqn:grad1}` (`contParamDeriv1`), `\label{eqn:grad1disc}` (`discParamDeriv1`,
  `contParamDeriv1_sum_dirac`, `contParamDeriv1_restrict_count`), line 535 (`bondDiffState`),
  `\label{eqn:grad2}` (`discParamDeriv2`), `\label{eqn:kernel_vector}` (`rkKernelVec`,
  `rkKernel1`, `rkKernel2`, `rkKernelVec_of_weight_eq_zero`), line 561 (`rkMomentMatrix`),
  lines 567--575 (`rkDiffExtractMatrix`), line 577 (`discParamDeriv2_rkKernelVec_one`,
  `discParamDeriv2_rkKernelVec_one_ne_pderiv_sq`), and Example 1 on lines 579--599
  (`rkMonomialDim_three`, `rkMonomialVec_three`, `rkDiffExtractMatrix_three`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2107_13062

/-! ### Bond Difference State -/

/-- The bond difference state `f q - f p` of `f : α → E` along the directed bond `(p, q)`. -/
def bondDiffState {α E : Type*} [Sub E] (f : α → E) (p q : α) : E := f q - f p

/-- Definitional unfolding of `bondDiffState`. -/
theorem bondDiffState_def {α E : Type*} [Sub E] (f : α → E) (p q : α) :
    bondDiffState f p q = f q - f p := rfl
@[simp, grind =] theorem bondDiffState_apply {α E : Type*} [Sub E] (f : α → E) (p q : α) :
    bondDiffState f p q = f q - f p := rfl

/-- The bond difference state along a self-bond `(p, p)` vanishes. -/
theorem bondDiffState_self {α E : Type*} [AddGroup E] (f : α → E) (p : α) :
    bondDiffState f p p = 0 := sub_self (f p)
/-- Reversing bond orientation negates `bondDiffState`. -/
theorem bondDiffState_swap {α E : Type*} [AddGroup E] (f : α → E) (p q : α) :
    bondDiffState f q p = -bondDiffState f p q := (neg_sub (f q) (f p)).symm
/-- Constant fields are annihilated by `bondDiffState`. -/
theorem bondDiffState_const {α E : Type*} [AddGroup E] (c : E) (p q : α) :
    bondDiffState (fun _ : α ↦ c) p q = 0 := sub_self c
/-- Additivity of `bondDiffState` in the field argument. -/
theorem bondDiffState_add {α E : Type*} [AddCommGroup E] (f g : α → E) (p q : α) :
    bondDiffState (f + g) p q = bondDiffState f p q + bondDiffState g p q :=
  add_sub_add_comm (f q) (g q) (f p) (g p)
/-- Negation equivariance of `bondDiffState`. -/
theorem bondDiffState_neg {α E : Type*} [AddCommGroup E] (f : α → E) (p q : α) :
    bondDiffState (-f) p q = -bondDiffState f p q := by
  simp only [bondDiffState_apply, Pi.neg_apply]; abel
/-- Subtraction linearity of `bondDiffState` in the field argument. -/
theorem bondDiffState_sub {α E : Type*} [AddCommGroup E] (f g : α → E) (p q : α) :
    bondDiffState (f - g) p q = bondDiffState f p q - bondDiffState g p q := by
  simp only [bondDiffState_apply, Pi.sub_apply]; abel
/-- Scalar-multiplication homogeneity of `bondDiffState`. -/
theorem bondDiffState_smul {α R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    (c : R) (f : α → E) (p q : α) :
    bondDiffState (c • f) p q = c • bondDiffState f p q := (smul_sub c (f q) (f p)).symm
/-- Linear maps commute pointwise with `bondDiffState`. -/
theorem map_bondDiffState {α R E F : Type*} [Semiring R] [AddCommGroup E] [AddCommGroup F]
    [Module R E] [Module R F] (L : E →ₗ[R] F) (f : α → E) (p q : α) :
    L (bondDiffState f p q) = bondDiffState (L ∘ f) p q := map_sub L (f q) (f p)

/-! ### Continuous Nonlocal First-Order Parametric Derivative Operator -/

section ContinuousParametricDerivative

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous nonlocal first-order parametric derivative operator acting on `f : α → E` in
in-plane coordinate direction `j : Fin 2` at `p : α` with respect to measure `μ`. -/
noncomputable def contParamDeriv1 (μ : MeasureTheory.Measure α)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (Φ1 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : α → E) (j : Fin 2) (p : α) : E :=
  ∫ q, Φ1 (xi p q) j • bondDiffState f p q ∂μ

/-- Definitional unfolding of `contParamDeriv1`. -/
theorem contParamDeriv1_def (μ : MeasureTheory.Measure α)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (Φ1 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : α → E) (j : Fin 2) (p : α) :
    contParamDeriv1 μ xi Φ1 f j p = ∫ q, Φ1 (xi p q) j • bondDiffState f p q ∂μ := rfl

section ContAlgebraic
variable (μ : MeasureTheory.Measure α) (xi : α → α → EuclideanSpace ℝ (Fin 2))
  (Φ1 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)

@[simp] theorem contParamDeriv1_zero (j : Fin 2) (p : α) :
    contParamDeriv1 μ xi Φ1 (0 : α → E) j p = 0 := by simp [contParamDeriv1]
@[simp] theorem contParamDeriv1_const (c : E) (j : Fin 2) (p : α) :
    contParamDeriv1 μ xi Φ1 (fun _ ↦ c) j p = 0 := by simp [contParamDeriv1]
@[simp] theorem contParamDeriv1_measure_zero (f : α → E) (j : Fin 2) (p : α) :
    contParamDeriv1 (0 : MeasureTheory.Measure α) xi Φ1 f j p = 0 := by simp [contParamDeriv1]
/-- Negation equivariance of `contParamDeriv1`. -/
theorem contParamDeriv1_neg (f : α → E) (j : Fin 2) (p : α) :
    contParamDeriv1 μ xi Φ1 (-f) j p = -contParamDeriv1 μ xi Φ1 f j p := by
  simp_rw [contParamDeriv1_def, bondDiffState_neg, smul_neg, MeasureTheory.integral_neg]
/-- Scalar homogeneity of `contParamDeriv1`. -/
theorem contParamDeriv1_smul (c : ℝ) (f : α → E) (j : Fin 2) (p : α) :
    contParamDeriv1 μ xi Φ1 (c • f) j p = c • contParamDeriv1 μ xi Φ1 f j p := by
  simp_rw [contParamDeriv1_def, bondDiffState_smul, smul_comm _ c, MeasureTheory.integral_smul]
/-- Additivity of `contParamDeriv1` on bond-integrable fields. -/
theorem contParamDeriv1_add (f g : α → E) (j : Fin 2) (p : α)
    (hf : MeasureTheory.Integrable (fun q ↦ Φ1 (xi p q) j • bondDiffState f p q) μ)
    (hg : MeasureTheory.Integrable (fun q ↦ Φ1 (xi p q) j • bondDiffState g p q) μ) :
    contParamDeriv1 μ xi Φ1 (f + g) j p =
      contParamDeriv1 μ xi Φ1 f j p + contParamDeriv1 μ xi Φ1 g j p := by
  simp_rw [contParamDeriv1_def, bondDiffState_add, smul_add]; exact MeasureTheory.integral_add hf hg
/-- Subtraction linearity of `contParamDeriv1` on bond-integrable fields. -/
theorem contParamDeriv1_sub (f g : α → E) (j : Fin 2) (p : α)
    (hf : MeasureTheory.Integrable (fun q ↦ Φ1 (xi p q) j • bondDiffState f p q) μ)
    (hg : MeasureTheory.Integrable (fun q ↦ Φ1 (xi p q) j • bondDiffState g p q) μ) :
    contParamDeriv1 μ xi Φ1 (f - g) j p =
      contParamDeriv1 μ xi Φ1 f j p - contParamDeriv1 μ xi Φ1 g j p := by
  simp_rw [contParamDeriv1_def, bondDiffState_sub, smul_sub]; exact MeasureTheory.integral_sub hf hg
end ContAlgebraic
end ContinuousParametricDerivative

/-! ### Kernel Component Extractors & Discrete Parametric Derivative Operators -/

/-- Extracts the first-order parametric derivative kernel component (`0 ↦ v 0`, `1 ↦ v 1`) from a
5-component RK vector `v = [Φ_{ξ₁}, Φ_{ξ₂}, Φ_{ξ₁ξ₁}, Φ_{ξ₁ξ₂}, Φ_{ξ₂ξ₂}]ᵀ`. -/
def rkKernel1 (v : Fin 5 → ℝ) (j : Fin 2) : ℝ := match j with | 0 => v 0 | 1 => v 1

/-- Extracts the second-order parametric derivative kernel component
(`(0, 0) ↦ v 2`, `(0, 1) ↦ v 3`, `(1, 0) ↦ v 3`, `(1, 1) ↦ v 4`) from a 5-component RK vector. -/
def rkKernel2 (v : Fin 5 → ℝ) (j k : Fin 2) : ℝ :=
  match j, k with | 0, 0 => v 2 | 0, 1 => v 3 | 1, 0 => v 3 | 1, 1 => v 4

/-- Definitional unfolding of `rkKernel1`. -/
theorem rkKernel1_def (v : Fin 5 → ℝ) (j : Fin 2) :
    rkKernel1 v j = match j with | 0 => v 0 | 1 => v 1 := rfl
/-- Definitional unfolding of `rkKernel2`. -/
theorem rkKernel2_def (v : Fin 5 → ℝ) (j k : Fin 2) : rkKernel2 v j k =
    match j, k with | 0, 0 => v 2 | 0, 1 => v 3 | 1, 0 => v 3 | 1, 1 => v 4 := rfl

@[simp, grind =] theorem rkKernel1_zero (v : Fin 5 → ℝ) : rkKernel1 v 0 = v 0 := rfl
@[simp, grind =] theorem rkKernel1_one (v : Fin 5 → ℝ) : rkKernel1 v 1 = v 1 := rfl
@[simp, grind =] theorem rkKernel2_zero_zero (v : Fin 5 → ℝ) : rkKernel2 v 0 0 = v 2 := rfl
@[simp, grind =] theorem rkKernel2_zero_one (v : Fin 5 → ℝ) : rkKernel2 v 0 1 = v 3 := rfl
@[simp, grind =] theorem rkKernel2_one_zero (v : Fin 5 → ℝ) : rkKernel2 v 1 0 = v 3 := rfl
@[simp, grind =] theorem rkKernel2_one_one (v : Fin 5 → ℝ) : rkKernel2 v 1 1 = v 4 := rfl

/-- Scalar homogeneity of `rkKernel1`. -/
theorem rkKernel1_smul (c : ℝ) (v : Fin 5 → ℝ) (j : Fin 2) :
    rkKernel1 (c • v) j = c * rkKernel1 v j := by fin_cases j <;> rfl
/-- Scalar homogeneity of `rkKernel2`. -/
theorem rkKernel2_smul (c : ℝ) (v : Fin 5 → ℝ) (j k : Fin 2) :
    rkKernel2 (c • v) j k = c * rkKernel2 v j k := by fin_cases j <;> fin_cases k <;> rfl
/-- Symmetry of the second-order RK kernel extractor in `(j, k)`. -/
theorem rkKernel2_symm (v : Fin 5 → ℝ) (j k : Fin 2) : rkKernel2 v k j = rkKernel2 v j k := by
  fin_cases j <;> fin_cases k <;> rfl

section DiscreteParametricDerivatives
variable {α E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Nodal-quadrature discrete first-order nonlocal parametric derivative operator over
`s : Finset α` with nodal areas `area : α → ℝ` and 5-component bond kernel `Φ`. -/
def discParamDeriv1 (s : Finset α) (area : α → ℝ) (Φ : α → α → Fin 5 → ℝ)
    (f : α → E) (j : Fin 2) (p : α) : E :=
  ∑ q ∈ s, (rkKernel1 (Φ p q) j * area q) • bondDiffState f p q

/-- Nodal-quadrature discrete second-order nonlocal parametric derivative operator over
`s : Finset α` with nodal areas `area : α → ℝ` and 5-component bond kernel `Φ`. -/
def discParamDeriv2 (s : Finset α) (area : α → ℝ) (Φ : α → α → Fin 5 → ℝ)
    (f : α → E) (j k : Fin 2) (p : α) : E :=
  ∑ q ∈ s, (rkKernel2 (Φ p q) j k * area q) • bondDiffState f p q

/-- Definitional unfolding of `discParamDeriv1`. -/
theorem discParamDeriv1_def (s : Finset α) (area : α → ℝ) (Φ : α → α → Fin 5 → ℝ)
    (f : α → E) (j : Fin 2) (p : α) : discParamDeriv1 s area Φ f j p =
      ∑ q ∈ s, (rkKernel1 (Φ p q) j * area q) • bondDiffState f p q := rfl
/-- Definitional unfolding of `discParamDeriv2`. -/
theorem discParamDeriv2_def (s : Finset α) (area : α → ℝ) (Φ : α → α → Fin 5 → ℝ)
    (f : α → E) (j k : Fin 2) (p : α) : discParamDeriv2 s area Φ f j k p =
      ∑ q ∈ s, (rkKernel2 (Φ p q) j k * area q) • bondDiffState f p q := rfl

section Algebraic
variable (s : Finset α) (area : α → ℝ) (Φ : α → α → Fin 5 → ℝ)

@[simp] theorem discParamDeriv1_empty (f : α → E) (j : Fin 2) (p : α) :
    discParamDeriv1 ∅ area Φ f j p = 0 := by simp [discParamDeriv1]
@[simp] theorem discParamDeriv2_empty (f : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 ∅ area Φ f j k p = 0 := by simp [discParamDeriv2]
@[simp] theorem discParamDeriv1_zero (j : Fin 2) (p : α) :
    discParamDeriv1 s area Φ (0 : α → E) j p = 0 := by simp [discParamDeriv1]
@[simp] theorem discParamDeriv2_zero (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ (0 : α → E) j k p = 0 := by simp [discParamDeriv2]
@[simp] theorem discParamDeriv1_const (c : E) (j : Fin 2) (p : α) :
    discParamDeriv1 s area Φ (fun _ ↦ c) j p = 0 := by simp [discParamDeriv1]
@[simp] theorem discParamDeriv2_const (c : E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ (fun _ ↦ c) j k p = 0 := by simp [discParamDeriv2]
/-- Additivity of `discParamDeriv1` in the surface field. -/
theorem discParamDeriv1_add (f g : α → E) (j : Fin 2) (p : α) :
    discParamDeriv1 s area Φ (f + g) j p =
      discParamDeriv1 s area Φ f j p + discParamDeriv1 s area Φ g j p := by
  simp only [discParamDeriv1_def, bondDiffState_add, smul_add, Finset.sum_add_distrib]
/-- Negation equivariance of `discParamDeriv1`. -/
theorem discParamDeriv1_neg (f : α → E) (j : Fin 2) (p : α) :
    discParamDeriv1 s area Φ (-f) j p = -discParamDeriv1 s area Φ f j p := by
  simp only [discParamDeriv1_def, bondDiffState_neg, smul_neg, Finset.sum_neg_distrib]
/-- Subtraction linearity of `discParamDeriv1` in the surface field. -/
theorem discParamDeriv1_sub (f g : α → E) (j : Fin 2) (p : α) :
    discParamDeriv1 s area Φ (f - g) j p =
      discParamDeriv1 s area Φ f j p - discParamDeriv1 s area Φ g j p := by
  simp only [discParamDeriv1_def, bondDiffState_sub, smul_sub, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `discParamDeriv1` in the surface field. -/
theorem discParamDeriv1_smul (c : ℝ) (f : α → E) (j : Fin 2) (p : α) :
    discParamDeriv1 s area Φ (c • f) j p = c • discParamDeriv1 s area Φ f j p := by
  simp only [discParamDeriv1_def, bondDiffState_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ c _
/-- Additivity of `discParamDeriv2` in the surface field. -/
theorem discParamDeriv2_add (f g : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ (f + g) j k p =
      discParamDeriv2 s area Φ f j k p + discParamDeriv2 s area Φ g j k p := by
  simp only [discParamDeriv2_def, bondDiffState_add, smul_add, Finset.sum_add_distrib]
/-- Negation equivariance of `discParamDeriv2`. -/
theorem discParamDeriv2_neg (f : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ (-f) j k p = -discParamDeriv2 s area Φ f j k p := by
  simp only [discParamDeriv2_def, bondDiffState_neg, smul_neg, Finset.sum_neg_distrib]
/-- Subtraction linearity of `discParamDeriv2` in the surface field. -/
theorem discParamDeriv2_sub (f g : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ (f - g) j k p =
      discParamDeriv2 s area Φ f j k p - discParamDeriv2 s area Φ g j k p := by
  simp only [discParamDeriv2_def, bondDiffState_sub, smul_sub, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `discParamDeriv2` in the surface field. -/
theorem discParamDeriv2_smul (c : ℝ) (f : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ (c • f) j k p = c • discParamDeriv2 s area Φ f j k p := by
  simp only [discParamDeriv2_def, bondDiffState_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ c _
/-- Symmetry of `discParamDeriv2` in the Hessian coordinate directions `(j, k)`. -/
theorem discParamDeriv2_symm (f : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area Φ f k j p = discParamDeriv2 s area Φ f j k p := by
  simp only [discParamDeriv2_def, rkKernel2_symm]
end Algebraic

/-- `ℝ`-linear maps commute with `discParamDeriv1`. -/
theorem map_discParamDeriv1 (L : E →ₗ[ℝ] F) (s : Finset α) (area : α → ℝ)
    (Φ : α → α → Fin 5 → ℝ) (f : α → E) (j : Fin 2) (p : α) :
    L (discParamDeriv1 s area Φ f j p) = discParamDeriv1 s area Φ (L ∘ f) j p := by
  simp only [discParamDeriv1_def, map_sum, map_smul, map_bondDiffState]
/-- `ℝ`-linear maps commute with `discParamDeriv2`. -/
theorem map_discParamDeriv2 (L : E →ₗ[ℝ] F) (s : Finset α) (area : α → ℝ)
    (Φ : α → α → Fin 5 → ℝ) (f : α → E) (j k : Fin 2) (p : α) :
    L (discParamDeriv2 s area Φ f j k p) = discParamDeriv2 s area Φ (L ∘ f) j k p := by
  simp only [discParamDeriv2_def, map_sum, map_smul, map_bondDiffState]
end DiscreteParametricDerivatives

section QuadratureReduction
variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- When `μ` is the nodal-quadrature weighted atomic measure
`∑ q ∈ s, ENNReal.ofReal (area q) • Measure.dirac q` with non-negative nodal areas `area`,
`contParamDeriv1` reduces to `discParamDeriv1`. -/
theorem contParamDeriv1_sum_dirac (s : Finset α) (area : α → ℝ) (harea : ∀ q ∈ s, 0 ≤ area q)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (Φ1 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (Φ : α → α → Fin 5 → ℝ) {j : Fin 2} {p : α}
    (hΦ : ∀ q ∈ s, rkKernel1 (Φ p q) j = Φ1 (xi p q) j) (f : α → E) :
    contParamDeriv1 (∑ q ∈ s, ENNReal.ofReal (area q) • MeasureTheory.Measure.dirac q)
        xi Φ1 f j p = discParamDeriv1 s area Φ f j p := by
  rw [contParamDeriv1_def, discParamDeriv1_def, MeasureTheory.integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (harea q hq), smul_smul, mul_comm, hΦ q hq]
  · exact fun _ _ ↦ (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- On counting measure restricted to `s : Finset α` in a complete space `E`, `contParamDeriv1`
reduces to `discParamDeriv1` with unit nodal areas `area = 1`. -/
theorem contParamDeriv1_restrict_count (s : Finset α) (xi : α → α → EuclideanSpace ℝ (Fin 2))
    (Φ1 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (Φ : α → α → Fin 5 → ℝ) {j : Fin 2} {p : α}
    (hΦ : ∀ q ∈ s, rkKernel1 (Φ p q) j = Φ1 (xi p q) j) (f : α → E) :
    contParamDeriv1 (MeasureTheory.Measure.count.restrict (s : Set α)) xi Φ1 f j p =
      discParamDeriv1 s (fun _ ↦ 1) Φ f j p := by
  classical
  have hmeas : ∀ t : Finset α, MeasureTheory.Measure.count.restrict (t : Set α) =
      ∑ q ∈ t, ENNReal.ofReal 1 • MeasureTheory.Measure.dirac q := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u hau ih =>
      rw [Finset.coe_insert, ← Set.singleton_union,
        MeasureTheory.Measure.restrict_union (by simp [hau]) u.measurableSet,
        Finset.sum_insert hau, ← ih, MeasureTheory.Measure.restrict_singleton,
        MeasureTheory.Measure.count_singleton', ENNReal.ofReal_one]
      exact MeasurableSet.singleton a
  rw [hmeas s]
  exact contParamDeriv1_sum_dirac s (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) xi Φ1 Φ hΦ f
end QuadratureReduction

/-! ### Bivariate Monomial Enumeration, Moment Matrix, Extraction Matrix & RK Kernel Vector -/

/-- Dimension `d_Ξ = n * (n + 3) / 2` of non-constant bivariate monomials of degree `≤ n`. -/
def rkMonomialDim (n : ℕ) : ℕ := n * (n + 3) / 2
/-- Definitional unfolding of `rkMonomialDim`. -/
theorem rkMonomialDim_def (n : ℕ) : rkMonomialDim n = n * (n + 3) / 2 := rfl

/-- Exact divisibility identity `2 * rkMonomialDim n = n * (n + 3)`. -/
theorem two_mul_rkMonomialDim (n : ℕ) : 2 * rkMonomialDim n = n * (n + 3) := by
  rw [rkMonomialDim]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k * (2 * k + 3) = 2 * (k * (2 * k + 3)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · rw [show (2 * k + 1) * (2 * k + 1 + 3) = 2 * ((2 * k + 1) * (k + 2)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]

@[simp, grind =] theorem rkMonomialDim_zero : rkMonomialDim 0 = 0 := rfl
@[simp, grind =] theorem rkMonomialDim_one : rkMonomialDim 1 = 2 := rfl
@[simp, grind =] theorem rkMonomialDim_two : rkMonomialDim 2 = 5 := rfl
@[simp, grind =] theorem rkMonomialDim_three : rkMonomialDim 3 = 9 := rfl

/-- Adding homogeneous degree `n + 1` appends `n + 2` bivariate monomials. -/
theorem rkMonomialDim_succ (n : ℕ) : rkMonomialDim (n + 1) = rkMonomialDim n + (n + 2) := by
  have h1 := two_mul_rkMonomialDim n; have h2 := two_mul_rkMonomialDim (n + 1)
  have h3 : (n + 1) * (n + 1 + 3) = n * (n + 3) + 2 * (n + 2) := by ring
  omega
/-- Monotonicity of `rkMonomialDim`. -/
theorem rkMonomialDim_mono : Monotone rkMonomialDim :=
  monotone_nat_of_le_succ fun n ↦ by rw [rkMonomialDim_succ]; omega

/-- Ordered bivariate non-constant monomial exponent map `Fin (rkMonomialDim n) → ℕ × ℕ`,
ordering homogeneous degrees `m = 1, …, n` and within degree `m` ordering `(m - b, b)`. -/
def rkMonomialExp : (n : ℕ) → Fin (rkMonomialDim n) → ℕ × ℕ
  | 0, idx => Fin.elim0 idx
  | m + 1, idx =>
    if h : idx.1 < rkMonomialDim m then rkMonomialExp m ⟨idx.1, h⟩
    else (m + 1 - (idx.1 - rkMonomialDim m), idx.1 - rkMonomialDim m)

/-- Prefix-stability of `rkMonomialExp` on indices below `rkMonomialDim m`. -/
theorem rkMonomialExp_succ_of_lt {m : ℕ} (idx : Fin (rkMonomialDim (m + 1)))
    (h : idx.1 < rkMonomialDim m) :
    rkMonomialExp (m + 1) idx = rkMonomialExp m ⟨idx.1, h⟩ := by simp [rkMonomialExp, h]
/-- Top-degree evaluation of `rkMonomialExp (m + 1)` on indices `≥ rkMonomialDim m`. -/
theorem rkMonomialExp_succ_of_le {m : ℕ} (idx : Fin (rkMonomialDim (m + 1)))
    (h : rkMonomialDim m ≤ idx.1) : rkMonomialExp (m + 1) idx =
      (m + 1 - (idx.1 - rkMonomialDim m), idx.1 - rkMonomialDim m) := by
  simp [rkMonomialExp, show ¬ idx.1 < rkMonomialDim m by omega]
/-- Increasing polynomial order from `m` to `n` preserves the first `rkMonomialDim m` exponents. -/
theorem rkMonomialExp_castLE {m n : ℕ} (hmn : m ≤ n) (idx : Fin (rkMonomialDim m)) :
    rkMonomialExp n (idx.castLE (rkMonomialDim_mono hmn)) = rkMonomialExp m idx := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    rw [rkMonomialExp_succ_of_lt _ (Nat.lt_of_lt_of_le idx.2 (rkMonomialDim_mono hmk))]; exact ih

/-- Degree bounds and exact inverse-index recovery for `rkMonomialExp n`. -/
theorem rkMonomialExp_bounds_and_index :
    ∀ (n : ℕ) (idx : Fin (rkMonomialDim n)),
      1 ≤ (rkMonomialExp n idx).1 + (rkMonomialExp n idx).2 ∧
        (rkMonomialExp n idx).1 + (rkMonomialExp n idx).2 ≤ n ∧
        rkMonomialDim ((rkMonomialExp n idx).1 + (rkMonomialExp n idx).2 - 1) +
          (rkMonomialExp n idx).2 = idx.1
  | 0, idx => Fin.elim0 idx
  | m + 1, idx => by
    by_cases h : idx.1 < rkMonomialDim m
    · rw [rkMonomialExp_succ_of_lt idx h]
      obtain ⟨h1, h2, h3⟩ := rkMonomialExp_bounds_and_index m ⟨idx.1, h⟩; exact ⟨h1, by omega, h3⟩
    · have hlt : idx.1 < rkMonomialDim m + (m + 2) := by rw [← rkMonomialDim_succ]; exact idx.2
      rw [rkMonomialExp_succ_of_le idx (by omega)]; dsimp only; refine ⟨by omega, by omega, ?_⟩
      have hdeg : m + 1 - (idx.1 - rkMonomialDim m) + (idx.1 - rkMonomialDim m) - 1 = m := by omega
      rw [hdeg]; omega

/-- Every exponent pair produced by `rkMonomialExp n` has total degree at least `1`. -/
theorem one_le_add_rkMonomialExp (n : ℕ) (idx : Fin (rkMonomialDim n)) :
    1 ≤ (rkMonomialExp n idx).1 + (rkMonomialExp n idx).2 :=
  (rkMonomialExp_bounds_and_index n idx).1
/-- Every exponent pair produced by `rkMonomialExp n` has total degree at most `n`. -/
theorem add_rkMonomialExp_le (n : ℕ) (idx : Fin (rkMonomialDim n)) :
    (rkMonomialExp n idx).1 + (rkMonomialExp n idx).2 ≤ n :=
  (rkMonomialExp_bounds_and_index n idx).2.1

/-- Graded-lexicographic bijection between `Fin (rkMonomialDim n)` and the set of non-constant
bivariate exponent pairs `(a, b) : ℕ × ℕ` with `1 ≤ a + b ≤ n`. -/
def rkMonomialExpEquiv (n : ℕ) :
    Fin (rkMonomialDim n) ≃ {ab : ℕ × ℕ // 1 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ n} where
  toFun idx := ⟨rkMonomialExp n idx, one_le_add_rkMonomialExp n idx, add_rkMonomialExp_le n idx⟩
  invFun ab := ⟨rkMonomialDim (ab.1.1 + ab.1.2 - 1) + ab.1.2, by
    have h1 : rkMonomialDim (ab.1.1 + ab.1.2 - 1) + ab.1.2 <
        rkMonomialDim (ab.1.1 + ab.1.2 - 1 + 1) := by rw [rkMonomialDim_succ]; omega
    exact lt_of_lt_of_le h1 (rkMonomialDim_mono (by omega))⟩
  left_inv idx := Fin.ext (rkMonomialExp_bounds_and_index n idx).2.2
  right_inv := by
    rintro ⟨⟨a, b⟩, h1, h2⟩; apply Subtype.ext; dsimp only
    set m := a + b - 1
    have hm_le : m + 1 ≤ n := by omega
    have hlt_m : rkMonomialDim m + b < rkMonomialDim (m + 1) := by rw [rkMonomialDim_succ]; omega
    have hcast : (⟨rkMonomialDim m + b, lt_of_lt_of_le hlt_m (rkMonomialDim_mono hm_le)⟩ :
          Fin (rkMonomialDim n)) =
        (⟨rkMonomialDim m + b, hlt_m⟩ : Fin (rkMonomialDim (m + 1))).castLE
          (rkMonomialDim_mono hm_le) := rfl
    rw [hcast, rkMonomialExp_castLE hm_le, rkMonomialExp_succ_of_le _ (Nat.le_add_right _ _)]
    ext <;> dsimp <;> omega

@[simp, grind =] theorem rkMonomialExpEquiv_coe_apply (n : ℕ) (idx : Fin (rkMonomialDim n)) :
    (rkMonomialExpEquiv n idx : ℕ × ℕ) = rkMonomialExp n idx := rfl
@[simp, grind =] theorem rkMonomialExpEquiv_symm_val (n : ℕ)
    (ab : {ab : ℕ × ℕ // 1 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ n}) :
    ((rkMonomialExpEquiv n).symm ab).1 = rkMonomialDim (ab.1.1 + ab.1.2 - 1) + ab.1.2 := rfl
/-- `rkMonomialExp n` is injective on `Fin (rkMonomialDim n)`. -/
theorem rkMonomialExp_injective (n : ℕ) : Function.Injective (rkMonomialExp n) := fun _ _ hij ↦
  (rkMonomialExpEquiv n).injective (Subtype.ext hij)

/-- Explicit value of `rkMonomialExp n` at index `0` (`(1, 0)`) for any `1 ≤ n`. -/
theorem rkMonomialExp_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    rkMonomialExp n ⟨0, lt_of_lt_of_le (by decide : 0 < rkMonomialDim 1) (rkMonomialDim_mono hn)⟩ =
      (1, 0) := rkMonomialExp_castLE hn ⟨0, by decide⟩
/-- Explicit value of `rkMonomialExp n` at index `1` (`(0, 1)`) for any `1 ≤ n`. -/
theorem rkMonomialExp_one_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    rkMonomialExp n ⟨1, lt_of_lt_of_le (by decide : 1 < rkMonomialDim 1) (rkMonomialDim_mono hn)⟩ =
      (0, 1) := rkMonomialExp_castLE hn ⟨1, by decide⟩
/-- Explicit values of `rkMonomialExp n` at quadratic indices `2, 3, 4` for any `2 ≤ n`. -/
theorem rkMonomialExp_two_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    rkMonomialExp n ⟨2, lt_of_lt_of_le (by decide : 2 < rkMonomialDim 2) (rkMonomialDim_mono hn)⟩ =
      (2, 0) ∧
    rkMonomialExp n ⟨3, lt_of_lt_of_le (by decide : 3 < rkMonomialDim 2) (rkMonomialDim_mono hn)⟩ =
      (1, 1) ∧
    rkMonomialExp n ⟨4, lt_of_lt_of_le (by decide : 4 < rkMonomialDim 2) (rkMonomialDim_mono hn)⟩ =
      (0, 2) := ⟨rkMonomialExp_castLE hn ⟨2, by decide⟩, rkMonomialExp_castLE hn ⟨3, by decide⟩,
    rkMonomialExp_castLE hn ⟨4, by decide⟩⟩
/-- Explicit values of `rkMonomialExp n` at cubic indices `5, 6, 7, 8` for any `3 ≤ n`. -/
theorem rkMonomialExp_three_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    rkMonomialExp n ⟨5, lt_of_lt_of_le (by decide : 5 < rkMonomialDim 3) (rkMonomialDim_mono hn)⟩ =
      (3, 0) ∧
    rkMonomialExp n ⟨6, lt_of_lt_of_le (by decide : 6 < rkMonomialDim 3) (rkMonomialDim_mono hn)⟩ =
      (2, 1) ∧
    rkMonomialExp n ⟨7, lt_of_lt_of_le (by decide : 7 < rkMonomialDim 3) (rkMonomialDim_mono hn)⟩ =
      (1, 2) ∧
    rkMonomialExp n ⟨8, lt_of_lt_of_le (by decide : 8 < rkMonomialDim 3) (rkMonomialDim_mono hn)⟩ =
      (0, 3) := ⟨rkMonomialExp_castLE hn ⟨5, by decide⟩, rkMonomialExp_castLE hn ⟨6, by decide⟩,
    rkMonomialExp_castLE hn ⟨7, by decide⟩, rkMonomialExp_castLE hn ⟨8, by decide⟩⟩

/-- Bivariate non-constant monomial vector `Ξ^{[n]}(ξ) : Fin (rkMonomialDim n) → ℝ`. -/
def rkMonomialVec (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) : Fin (rkMonomialDim n) → ℝ :=
  fun idx ↦ ξ 0 ^ (rkMonomialExp n idx).1 * ξ 1 ^ (rkMonomialExp n idx).2
/-- Definitional unfolding of `rkMonomialVec`. -/
theorem rkMonomialVec_def (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) : rkMonomialVec n ξ =
    fun idx ↦ ξ 0 ^ (rkMonomialExp n idx).1 * ξ 1 ^ (rkMonomialExp n idx).2 := rfl
@[simp, grind =] theorem rkMonomialVec_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 2))
    (idx : Fin (rkMonomialDim n)) :
    rkMonomialVec n ξ idx = ξ 0 ^ (rkMonomialExp n idx).1 * ξ 1 ^ (rkMonomialExp n idx).2 := rfl
@[simp] theorem rkMonomialVec_zero (n : ℕ) : rkMonomialVec n 0 = 0 := by
  ext idx; simp only [rkMonomialVec_apply, PiLp.zero_apply, Pi.zero_apply]
  have hdeg := one_le_add_rkMonomialExp n idx
  by_cases ha : (rkMonomialExp n idx).1 = 0
  · have hb : (rkMonomialExp n idx).2 ≠ 0 := by omega
    rw [zero_pow hb, mul_zero]
  · rw [zero_pow ha, zero_mul]

/-- Factorial Taylor derivative scaling `(1, 1, 2, 1, 2)` for `(∂₁, ∂₂, ∂₁², ∂₁∂₂, ∂₂²)`. -/
def rkDiffExtractFactor : Fin 5 → ℝ | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
/-- The `5 × rkMonomialDim n` Taylor derivative extraction matrix `Ξ̃^{[n]}` with `(0, 0) ↦ 1`,
`(1, 1) ↦ 1`, `(2, 2) ↦ 2`, `(3, 3) ↦ 1`, `(4, 4) ↦ 2` when in bounds and `0` otherwise. -/
def rkDiffExtractMatrix (n : ℕ) : Matrix (Fin 5) (Fin (rkMonomialDim n)) ℝ :=
  Matrix.of fun r u ↦ if u.1 = r.1 then rkDiffExtractFactor r else 0
/-- Definitional unfolding of `rkDiffExtractMatrix`. -/
theorem rkDiffExtractMatrix_def (n : ℕ) : rkDiffExtractMatrix n =
    Matrix.of fun r u ↦ if u.1 = r.1 then rkDiffExtractFactor r else 0 := rfl
@[simp, grind =] theorem rkDiffExtractMatrix_apply (n : ℕ) (r : Fin 5) (u : Fin (rkMonomialDim n)) :
    rkDiffExtractMatrix n r u = if u.1 = r.1 then rkDiffExtractFactor r else 0 := rfl
/-- Cubic (`n = 3`, `d_Ξ = 9`) bivariate monomial vector `[ξ₁, ξ₂, ξ₁², ξ₁ξ₂, ξ₂², ξ₁³, ξ₁²ξ₂,
ξ₁ξ₂², ξ₂³]ᵀ`. -/
theorem rkMonomialVec_three (ξ : EuclideanSpace ℝ (Fin 2)) :
    rkMonomialVec 3 ξ = ![ξ 0, ξ 1, ξ 0 ^ 2, ξ 0 * ξ 1, ξ 1 ^ 2,
      ξ 0 ^ 3, ξ 0 ^ 2 * ξ 1, ξ 0 * ξ 1 ^ 2, ξ 1 ^ 3] := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    try { dsimp [rkMonomialVec, rkMonomialExp, rkMonomialDim]; ring }
  change k + 9 < 9 at hk; omega
/-- Cubic (`n = 3`) `5 × 9` derivative extraction matrix `Ξ̃^{[3]}`. -/
theorem rkDiffExtractMatrix_three : rkDiffExtractMatrix 3 =
    Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
                ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0],
                ![0, 0, 0, 0, 2, 0, 0, 0, 0]] := by ext r u; fin_cases r <;> fin_cases u <;> rfl
/-- Discrete `d_Ξ × d_Ξ` reproducing-kernel moment matrix `M^{[n]}_{(P)}`. -/
def rkMomentMatrix {α : Type*} (n : ℕ) (s : Finset α) (area : α → ℝ) (ω : α → α → ℝ)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p : α) :
    Matrix (Fin (rkMonomialDim n)) (Fin (rkMonomialDim n)) ℝ :=
  Matrix.of fun u v ↦
    ∑ q ∈ s, ω p q * area q * rkMonomialVec n (xi p q) u * rkMonomialVec n (xi p q) v
/-- Reproducing-kernel 5-component bond vector
`Φ^{[n]}_{\langle P - Q \rangle} = ω_{\langle P - Q \rangle} Ξ̃^{[n]} (M^{[n]}_{(P)})⁻¹ Ξ^{[n]}`. -/
noncomputable def rkKernelVec {α : Type*} (n : ℕ) (s : Finset α) (area : α → ℝ)
    (ω : α → α → ℝ) (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p q : α) : Fin 5 → ℝ :=
  ω p q • ((rkDiffExtractMatrix n * (rkMomentMatrix n s area ω xi p)⁻¹) *ᵥ
    rkMonomialVec n (xi p q))

section MomentAndKernelAPI
variable {α : Type*} (n : ℕ) (s : Finset α) (area : α → ℝ) (ω : α → α → ℝ)
  (xi : α → α → EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `rkMomentMatrix`. -/
theorem rkMomentMatrix_def (p : α) : rkMomentMatrix n s area ω xi p = Matrix.of fun u v ↦
    ∑ q ∈ s, ω p q * area q * rkMonomialVec n (xi p q) u * rkMonomialVec n (xi p q) v := rfl
@[simp, grind =] theorem rkMomentMatrix_apply (p : α) (u v : Fin (rkMonomialDim n)) :
    rkMomentMatrix n s area ω xi p u v =
      ∑ q ∈ s, ω p q * area q * rkMonomialVec n (xi p q) u * rkMonomialVec n (xi p q) v := rfl
/-- Symmetry of the discrete moment matrix `rkMomentMatrix`. -/
theorem isSymm_rkMomentMatrix (p : α) : (rkMomentMatrix n s area ω xi p).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, rkMomentMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form identity `c ⬝ᵥ (M *ᵥ c) = ∑ q ∈ s, (ω p q * area q) * (c ⬝ᵥ Ξ(xi p q))²`. -/
theorem dotProduct_rkMomentMatrix_mulVec (p : α) (c : Fin (rkMonomialDim n) → ℝ) :
    c ⬝ᵥ (rkMomentMatrix n s area ω xi p *ᵥ c) =
      ∑ q ∈ s, ω p q * area q * (c ⬝ᵥ rkMonomialVec n (xi p q)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rkMomentMatrix_apply]
  calc
    (∑ u : Fin (rkMonomialDim n), c u * ∑ v : Fin (rkMonomialDim n),
        (∑ q ∈ s, ω p q * area q * rkMonomialVec n (xi p q) u * rkMonomialVec n (xi p q) v) * c v)
      = ∑ u : Fin (rkMonomialDim n), ∑ q ∈ s, ω p q * area q * (c u * rkMonomialVec n (xi p q) u) *
            ∑ v : Fin (rkMonomialDim n), c v * rkMonomialVec n (xi p q) v := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          trans ∑ v : Fin (rkMonomialDim n), ∑ q ∈ s, ω p q * area q *
              (c u * rkMonomialVec n (xi p q) u) * (c v * rkMonomialVec n (xi p q) v)
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ q ∈ s, ∑ u : Fin (rkMonomialDim n), ω p q * area q * (c u * rkMonomialVec n (xi p q) u) *
          ∑ v : Fin (rkMonomialDim n), c v * rkMonomialVec n (xi p q) v := Finset.sum_comm
    _ = ∑ q ∈ s, ω p q * area q *
          (∑ u : Fin (rkMonomialDim n), c u * rkMonomialVec n (xi p q) u) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [sq, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

/-- Positive semidefiniteness of `rkMomentMatrix` under non-negative quadrature weights. -/
theorem posSemidef_rkMomentMatrix (p : α) (h_nonneg : ∀ q ∈ s, 0 ≤ ω p q * area q) :
    (rkMomentMatrix n s area ω xi p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_rkMomentMatrix n s area ω xi p), fun c ↦ ?_⟩
  rw [star_trivial, dotProduct_rkMomentMatrix_mulVec]
  exact Finset.sum_nonneg fun q hq ↦ mul_nonneg (h_nonneg q hq) (sq_nonneg _)

/-- Under non-negative quadrature weights `0 ≤ ω p q * area q`, `rkMomentMatrix` is strictly
positive definite if and only if no nonzero coefficient vector `c` vanishes on all monomial
vectors `rkMonomialVec n (xi p q)` carrying strictly positive weight `0 < ω p q * area q`. -/
theorem posDef_rkMomentMatrix_iff (p : α) (h_nonneg : ∀ q ∈ s, 0 ≤ ω p q * area q) :
    (rkMomentMatrix n s area ω xi p).PosDef ↔
      ∀ c : Fin (rkMonomialDim n) → ℝ,
        (∀ q ∈ s, 0 < ω p q * area q → c ⬝ᵥ rkMonomialVec n (xi p q) = 0) → c = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ c hc; by_contra hne
    have hgt := hpos hne; rw [star_trivial, dotProduct_rkMomentMatrix_mulVec] at hgt
    have hzero : ∑ q ∈ s, ω p q * area q * (c ⬝ᵥ rkMonomialVec n (xi p q)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rcases eq_or_lt_of_le (h_nonneg q hq) with hw0 | hwpos
        · rw [← hw0, zero_mul]
        · rw [hc q hq hwpos, sq, mul_zero, mul_zero]
    linarith
  · intro hunisolv
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_rkMomentMatrix n s area ω xi p),
      fun c hc ↦ ?_⟩
    rw [star_trivial, dotProduct_rkMomentMatrix_mulVec]
    have hex : ∃ q ∈ s, 0 < ω p q * area q ∧ c ⬝ᵥ rkMonomialVec n (xi p q) ≠ 0 := by
      by_contra h_all; push Not at h_all; exact hc (hunisolv c h_all)
    rcases hex with ⟨q₀, hq₀, hw₀, hc₀⟩
    exact Finset.sum_pos' (fun q hq ↦ mul_nonneg (h_nonneg q hq) (sq_nonneg _))
      ⟨q₀, hq₀, mul_pos hw₀ (sq_pos_of_ne_zero hc₀)⟩

/-- Definitional unfolding of `rkKernelVec`. -/
theorem rkKernelVec_def (p q : α) : rkKernelVec n s area ω xi p q =
    ω p q • ((rkDiffExtractMatrix n * (rkMomentMatrix n s area ω xi p)⁻¹) *ᵥ
      rkMonomialVec n (xi p q)) := rfl
/-- Bonds outside the peridynamic horizon (`ω p q = 0`) have vanishing `rkKernelVec`. -/
theorem rkKernelVec_of_weight_eq_zero {p q : α} (hω : ω p q = 0) :
    rkKernelVec n s area ω xi p q = 0 := by rw [rkKernelVec_def, hω, zero_smul]
/-- Along a self-bond with `xi p p = 0`, `rkKernelVec` vanishes. -/
theorem rkKernelVec_self_of_xi_eq_zero {p : α} (hxi : xi p p = 0) :
    rkKernelVec n s area ω xi p p = 0 := by
  rw [rkKernelVec_def, hxi, rkMonomialVec_zero, Matrix.mulVec_zero, smul_zero]
end MomentAndKernelAPI

/-- Strict positive definiteness of `rkMomentMatrix` implies `IsUnit det`. -/
theorem isUnit_det_of_posDef_rkMomentMatrix {α : Type*} {n : ℕ} {s : Finset α} {area : α → ℝ}
    {ω : α → α → ℝ} {xi : α → α → EuclideanSpace ℝ (Fin 2)} {p : α}
    (hM : (rkMomentMatrix n s area ω xi p).PosDef) :
    IsUnit (rkMomentMatrix n s area ω xi p).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'

/-! ### Reproducing Moment Identity & Bivariate Polynomial Exactness -/

/-- Discrete reproducing moment identity: whenever `rkMomentMatrix n s area ω xi p` has unit
determinant, nodal quadrature of `rkKernelVec` against `rkMonomialVec` recovers
`rkDiffExtractMatrix n` entry-for-entry. -/
theorem sum_area_rkKernelVec_mul_rkMonomialVec {α : Type*} (n : ℕ) (s : Finset α)
    (area : α → ℝ) (ω : α → α → ℝ) (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p : α)
    (hM : IsUnit (rkMomentMatrix n s area ω xi p).det)
    (r : Fin 5) (u : Fin (rkMonomialDim n)) :
    ∑ q ∈ s, area q * rkKernelVec n s area ω xi p q r * rkMonomialVec n (xi p q) u =
      rkDiffExtractMatrix n r u := by
  set M := rkMomentMatrix n s area ω xi p; set E := rkDiffExtractMatrix n
  have hsum : ∑ q ∈ s, area q * rkKernelVec n s area ω xi p q r * rkMonomialVec n (xi p q) u =
      ∑ v : Fin (rkMonomialDim n), (E * M⁻¹) r v * M v u := by
    calc
      ∑ q ∈ s, area q * rkKernelVec n s area ω xi p q r * rkMonomialVec n (xi p q) u
          = ∑ q ∈ s, ∑ v : Fin (rkMonomialDim n), (E * M⁻¹) r v *
              (ω p q * area q * rkMonomialVec n (xi p q) v * rkMonomialVec n (xi p q) u) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [rkKernelVec_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ v : Fin (rkMonomialDim n), (E * M⁻¹) r v *
            ∑ q ∈ s, ω p q * area q * rkMonomialVec n (xi p q) v * rkMonomialVec n (xi p q) u := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin (rkMonomialDim n), (E * M⁻¹) r v * M v u := rfl
  rw [hsum, ← Matrix.mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM, Matrix.mul_one]

section PolynomialExactness
private noncomputable def pairToFinsupp (ab : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2
private lemma pairToFinsupp_zero (ab : ℕ × ℕ) : pairToFinsupp ab 0 = ab.1 := by simp [pairToFinsupp]
private lemma pairToFinsupp_one (ab : ℕ × ℕ) : pairToFinsupp ab 1 = ab.2 := by simp [pairToFinsupp]
private lemma pairToFinsupp_injective : Function.Injective pairToFinsupp := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Prod.ext (by simpa [pairToFinsupp_zero] using DFunLike.congr_fun h 0)
    (by simpa [pairToFinsupp_one] using DFunLike.congr_fun h 1)
private lemma finsupp_fin2_eq_pairToFinsupp (d : Fin 2 →₀ ℕ) : d = pairToFinsupp (d 0, d 1) := by
  ext i; fin_cases i <;> simp [pairToFinsupp]
private lemma finsupp_fin2_sum_eq (d : Fin 2 →₀ ℕ) : (d.sum fun _ e ↦ e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
private noncomputable def shiftMvPoly (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (ξ₀ i) + MvPolynomial.X i
private lemma eval_shiftMvPoly (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (Δ : Fin 2 → ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval Δ (shiftMvPoly ξ₀ P) = MvPolynomial.eval (fun i ↦ ξ₀ i + Δ i) P := by
  change (MvPolynomial.aeval Δ).comp (shiftMvPoly ξ₀) P = MvPolynomial.aeval (fun i ↦ ξ₀ i + Δ i) P
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp [shiftMvPoly]
private lemma pderiv_shiftMvPoly (ξ₀ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv j (shiftMvPoly ξ₀ P) = shiftMvPoly ξ₀ (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 1; rw [shiftMvPoly, MvPolynomial.aeval_X, map_add, MvPolynomial.pderiv_C, zero_add]
    congr 1; by_cases hij : i = j
    · subst hij; simp
    · simp [MvPolynomial.pderiv_X_of_ne hij]
private lemma totalDegree_shiftMvPoly_le (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (P : MvPolynomial (Fin 2) ℝ) : (shiftMvPoly ξ₀ P).totalDegree ≤ P.totalDegree := by
  have hlin : ∀ i : Fin 2,
      (MvPolynomial.C (ξ₀ i) + MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    intro i; refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [shiftMvPoly, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h0 := le_trans (MvPolynomial.totalDegree_pow _ (d 0)) (Nat.mul_le_mul_left _ (hlin 0))
  have h1 := le_trans (MvPolynomial.totalDegree_pow _ (d 1)) (Nat.mul_le_mul_left _ (hlin 1))
  have hdeg := MvPolynomial.le_totalDegree hd; rw [finsupp_fin2_sum_eq] at hdeg; omega
private lemma eval_sub_eval_zero_eq_sum_rkMonomialVec {n : ℕ}
    (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ n) (Δ : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval Δ Q - MvPolynomial.eval 0 Q =
      ∑ u : Fin (rkMonomialDim n),
        Q.coeff (pairToFinsupp (rkMonomialExp n u)) * rkMonomialVec n Δ u := by
  classical
  have hevalΔ : MvPolynomial.eval Δ Q = ∑ d ∈ Q.support, Q.coeff d * (Δ 0 ^ d 0 * Δ 1 ^ d 1) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hevalΔ]
  have hsplit : (∑ d ∈ Q.support, Q.coeff d * (Δ 0 ^ d 0 * Δ 1 ^ d 1)) - Q.coeff 0 =
      ∑ d ∈ Q.support.erase 0, Q.coeff d * (Δ 0 ^ d 0 * Δ 1 ^ d 1) := by
    by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ Q.support
    · rw [← Finset.add_sum_erase _ _ h0]; simp
    · rw [Finset.erase_eq_of_notMem h0, MvPolynomial.notMem_support_iff.mp h0, sub_zero]
  rw [hsplit]
  let U : Finset (Fin (rkMonomialDim n)) := Finset.univ
  let S : Finset (Fin 2 →₀ ℕ) := U.image (fun u ↦ pairToFinsupp (rkMonomialExp n u))
  have hsub : Q.support.erase 0 ⊆ S := fun d hd ↦ by
    rcases Finset.mem_erase.mp hd with ⟨hd0, hdsupp⟩
    have hdeg := le_trans (MvPolynomial.le_totalDegree hdsupp) hQ
    rw [finsupp_fin2_sum_eq] at hdeg
    have hpos : 1 ≤ d 0 + d 1 := by
      by_contra hlt; apply hd0; rw [finsupp_fin2_eq_pairToFinsupp d]
      rw [show d 0 = 0 by omega, show d 1 = 0 by omega]; ext i; fin_cases i <;> simp [pairToFinsupp]
    refine Finset.mem_image.mpr
      ⟨(rkMonomialExpEquiv n).symm ⟨(d 0, d 1), hpos, hdeg⟩, Finset.mem_univ _, ?_⟩
    have heq : rkMonomialExp n ((rkMonomialExpEquiv n).symm ⟨(d 0, d 1), hpos, hdeg⟩) =
        (d 0, d 1) := by
      simpa only [← rkMonomialExpEquiv_coe_apply] using
        congrArg Subtype.val ((rkMonomialExpEquiv n).apply_symm_apply ⟨(d 0, d 1), hpos, hdeg⟩)
    rw [heq, ← finsupp_fin2_eq_pairToFinsupp d]
  have hzero : ∀ d ∈ S, d ∉ Q.support.erase 0 → Q.coeff d * (Δ 0 ^ d 0 * Δ 1 ^ d 1) = 0 := by
    intro d hdS hdnot; rcases Finset.mem_image.mp hdS with ⟨u, _, rfl⟩
    have hne0 : pairToFinsupp (rkMonomialExp n u) ≠ 0 := fun h0 ↦ by
      have h00 := DFunLike.congr_fun h0 0; have h01 := DFunLike.congr_fun h0 1
      rw [pairToFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply] at h00
      rw [pairToFinsupp_one, Finsupp.coe_zero, Pi.zero_apply] at h01
      have hdeg := one_le_add_rkMonomialExp n u; omega
    rw [MvPolynomial.notMem_support_iff.mp (fun hs ↦ hdnot (Finset.mem_erase.mpr ⟨hne0, hs⟩)),
      zero_mul]
  rw [Finset.sum_subset hsub hzero, Finset.sum_image fun _ _ _ _ h ↦
    rkMonomialExp_injective n (pairToFinsupp_injective h)]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [pairToFinsupp_zero, pairToFinsupp_one, rkMonomialVec_apply]

private lemma sum_rkKernelVec_mul_eval_sub {α : Type*} {n : ℕ}
    {s : Finset α} {area : α → ℝ} {ω : α → α → ℝ}
    {xi : α → α → EuclideanSpace ℝ (Fin 2)} {p : α}
    (hxi : xi p p = 0) (hM : IsUnit (rkMomentMatrix n s area ω xi p).det)
    (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ n)
    (r : Fin 5) (hr : r.1 < rkMonomialDim n) :
    (∑ q ∈ s, (rkKernelVec n s area ω xi p q r * area q) *
        (MvPolynomial.eval (xi p q) Q - MvPolynomial.eval (xi p p) Q)) =
      rkDiffExtractFactor r * Q.coeff (pairToFinsupp (rkMonomialExp n ⟨r.1, hr⟩)) := by
  have hpp : MvPolynomial.eval (xi p p) Q = MvPolynomial.eval (0 : Fin 2 → ℝ) Q := by rw [hxi]; rfl
  calc
    (∑ q ∈ s, (rkKernelVec n s area ω xi p q r * area q) *
        (MvPolynomial.eval (xi p q) Q - MvPolynomial.eval (xi p p) Q))
      = ∑ q ∈ s, (rkKernelVec n s area ω xi p q r * area q) * ∑ u : Fin (rkMonomialDim n),
          Q.coeff (pairToFinsupp (rkMonomialExp n u)) * rkMonomialVec n (xi p q) u :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [hpp, eval_sub_eval_zero_eq_sum_rkMonomialVec Q hQ (xi p q)]
    _ = ∑ u : Fin (rkMonomialDim n), Q.coeff (pairToFinsupp (rkMonomialExp n u)) *
          ∑ q ∈ s, area q * rkKernelVec n s area ω xi p q r * rkMonomialVec n (xi p q) u := by
          trans ∑ q ∈ s, ∑ u : Fin (rkMonomialDim n), Q.coeff (pairToFinsupp (rkMonomialExp n u)) *
              (area q * rkKernelVec n s area ω xi p q r * rkMonomialVec n (xi p q) u)
          · refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u : Fin (rkMonomialDim n),
          Q.coeff (pairToFinsupp (rkMonomialExp n u)) * rkDiffExtractMatrix n r u :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [sum_area_rkKernelVec_mul_rkMonomialVec n s area ω xi p hM r u]
    _ = rkDiffExtractFactor r * Q.coeff (pairToFinsupp (rkMonomialExp n ⟨r.1, hr⟩)) := by
          rw [Finset.sum_eq_single ⟨r.1, hr⟩]
          · simp [rkDiffExtractMatrix_apply, mul_comm]
          · intro u _ hne
            simp [rkDiffExtractMatrix_apply, show u.1 ≠ r.1 from fun hv ↦ hne (Fin.ext hv)]
          · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

private lemma eval_shift_zero_eq_coeff (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (R : MvPolynomial (Fin 2) ℝ) : MvPolynomial.eval ξ₀ R = (shiftMvPoly ξ₀ R).coeff 0 := by
  have hz : (fun i : Fin 2 ↦ ξ₀ i + (0 : Fin 2 → ℝ) i) = ξ₀ := by ext i; simp
  rw [← hz, ← eval_shiftMvPoly, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

/-- First-order bivariate polynomial exactness: for any `1 ≤ n`, any polynomial
`P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree ≤ n`, and any base coordinate `ξ₀` with
`xi p p = 0` and `IsUnit (rkMomentMatrix n s area ω xi p).det`, `discParamDeriv1` with
`rkKernelVec n` reproduces `MvPolynomial.eval ξ₀ (MvPolynomial.pderiv j P)` for `j = 0, 1`. -/
theorem discParamDeriv1_rkKernelVec_mvPolynomial {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (s : Finset α) (area : α → ℝ) (ω : α → α → ℝ)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p : α) (hxi : xi p p = 0)
    (hM : IsUnit (rkMomentMatrix n s area ω xi p).det)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ n) (ξ₀ : EuclideanSpace ℝ (Fin 2))
    {f : α → ℝ} (hf : ∀ q, f q = MvPolynomial.eval (fun i ↦ ξ₀ i + xi p q i) P) (j : Fin 2) :
    discParamDeriv1 s area (rkKernelVec n s area ω xi) f j p =
      MvPolynomial.eval ξ₀ (MvPolynomial.pderiv j P) := by
  set Q := shiftMvPoly ξ₀ P
  have hQ : Q.totalDegree ≤ n := le_trans (totalDegree_shiftMvPoly_le ξ₀ P) hP
  have hfeval : ∀ q, f q = MvPolynomial.eval (xi p q) Q := fun q ↦ by rw [hf q, eval_shiftMvPoly]
  rw [discParamDeriv1_def, eval_shift_zero_eq_coeff, ← pderiv_shiftMvPoly,
    Finset.sum_congr rfl fun q _ ↦ show (rkKernel1 (rkKernelVec n s area ω xi p q) j * area q) •
      bondDiffState f p q = (rkKernel1 (rkKernelVec n s area ω xi p q) j * area q) *
        (MvPolynomial.eval (xi p q) Q - MvPolynomial.eval (xi p p) Q) by
          rw [bondDiffState_apply, hfeval q, hfeval p, smul_eq_mul]]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · have hlt : 0 < rkMonomialDim n :=
      lt_of_lt_of_le (by decide : 0 < rkMonomialDim 1) (rkMonomialDim_mono hn)
    simp only [rkKernel1_zero]
    rw [sum_rkKernelVec_mul_eval_sub hxi hM Q hQ 0 hlt,
      show (⟨(0 : Fin 5).1, hlt⟩ : Fin (rkMonomialDim n)) = ⟨0, hlt⟩ from rfl,
      rkMonomialExp_zero_of_one_le hn, MvPolynomial.coeff_pderiv, zero_add,
      show pairToFinsupp (1, 0) = Finsupp.single 0 1 by ext i; fin_cases i <;> simp [pairToFinsupp]]
    simp [rkDiffExtractFactor]; rfl
  · have hlt : 1 < rkMonomialDim n :=
      lt_of_lt_of_le (by decide : 1 < rkMonomialDim 1) (rkMonomialDim_mono hn)
    simp only [rkKernel1_one]
    rw [sum_rkKernelVec_mul_eval_sub hxi hM Q hQ 1 hlt,
      show (⟨(1 : Fin 5).1, hlt⟩ : Fin (rkMonomialDim n)) = ⟨1, hlt⟩ from rfl,
      rkMonomialExp_one_of_one_le hn, MvPolynomial.coeff_pderiv, zero_add,
      show pairToFinsupp (0, 1) = Finsupp.single 1 1 by ext i; fin_cases i <;> simp [pairToFinsupp]]
    simp [rkDiffExtractFactor]; rfl

/-- Second-order bivariate polynomial exactness: for any `2 ≤ n`, any polynomial
`P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree ≤ n`, and any base coordinate `ξ₀` with
`xi p p = 0` and `IsUnit (rkMomentMatrix n s area ω xi p).det`, `discParamDeriv2` with
`rkKernelVec n` reproduces `MvPolynomial.eval ξ₀ (MvPolynomial.pderiv k (MvPolynomial.pderiv j P))`
for all `j, k : Fin 2`. -/
theorem discParamDeriv2_rkKernelVec_mvPolynomial {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (s : Finset α) (area : α → ℝ) (ω : α → α → ℝ)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p : α) (hxi : xi p p = 0)
    (hM : IsUnit (rkMomentMatrix n s area ω xi p).det)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ n) (ξ₀ : EuclideanSpace ℝ (Fin 2))
    {f : α → ℝ} (hf : ∀ q, f q = MvPolynomial.eval (fun i ↦ ξ₀ i + xi p q i) P) (j k : Fin 2) :
    discParamDeriv2 s area (rkKernelVec n s area ω xi) f j k p =
      MvPolynomial.eval ξ₀ (MvPolynomial.pderiv k (MvPolynomial.pderiv j P)) := by
  set Q := shiftMvPoly ξ₀ P
  have hQ : Q.totalDegree ≤ n := le_trans (totalDegree_shiftMvPoly_le ξ₀ P) hP
  have hfeval : ∀ q, f q = MvPolynomial.eval (xi p q) Q := fun q ↦ by rw [hf q, eval_shiftMvPoly]
  obtain ⟨hexp2, hexp3, hexp4⟩ := rkMonomialExp_two_of_two_le hn
  have hbd : ∀ j' k' : Fin 2, discParamDeriv2 s area (rkKernelVec n s area ω xi) f j' k' p =
      ∑ q ∈ s, (rkKernel2 (rkKernelVec n s area ω xi p q) j' k' * area q) *
        (MvPolynomial.eval (xi p q) Q - MvPolynomial.eval (xi p p) Q) := fun j' k' ↦ by
    rw [discParamDeriv2_def]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [bondDiffState_apply, hfeval q, hfeval p, smul_eq_mul]
  have hrhs : ∀ j' k' : Fin 2,
      MvPolynomial.eval ξ₀ (MvPolynomial.pderiv k' (MvPolynomial.pderiv j' P)) =
        (MvPolynomial.pderiv k' (MvPolynomial.pderiv j' Q)).coeff 0 := fun j' k' ↦ by
    rw [eval_shift_zero_eq_coeff, ← pderiv_shiftMvPoly, ← pderiv_shiftMvPoly]
  have hcase : ∀ (r : Fin 5) (j' k' : Fin 2) (hr : r.1 < rkMonomialDim n),
      pairToFinsupp (rkMonomialExp n ⟨r.1, hr⟩) = Finsupp.single k' 1 + Finsupp.single j' 1 →
      rkDiffExtractFactor r = ((Finsupp.single k' 1 : Fin 2 →₀ ℕ) j' : ℝ) + 1 →
      (∑ q ∈ s, (rkKernelVec n s area ω xi p q r * area q) *
        (MvPolynomial.eval (xi p q) Q - MvPolynomial.eval (xi p p) Q)) =
        (MvPolynomial.pderiv k' (MvPolynomial.pderiv j' Q)).coeff 0 := by
    intro r j' k' hr hfs hfac
    rw [sum_rkKernelVec_mul_eval_sub hxi hM Q hQ r hr, hfs, hfac,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, zero_add]
    simp only [Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]; ring
  have h01 : discParamDeriv2 s area (rkKernelVec n s area ω xi) f 0 1 p =
      MvPolynomial.eval ξ₀ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P)) := by
    rw [hbd, hrhs]; simp only [rkKernel2_zero_one]
    exact hcase 3 0 1 (lt_of_lt_of_le (by decide : 3 < rkMonomialDim 2) (rkMonomialDim_mono hn))
      (by change pairToFinsupp (rkMonomialExp n ⟨3, _⟩) = _; rw [hexp3]
          ext i; fin_cases i <;> simp [pairToFinsupp])
      (by simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), rkDiffExtractFactor])
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [hbd, hrhs]; simp only [rkKernel2_zero_zero]
    exact hcase 2 0 0 (lt_of_lt_of_le (by decide : 2 < rkMonomialDim 2) (rkMonomialDim_mono hn))
      (by change pairToFinsupp (rkMonomialExp n ⟨2, _⟩) = _; rw [hexp2]
          ext i; fin_cases i <;> simp [pairToFinsupp])
      (by simp [rkDiffExtractFactor]; norm_num)
  · exact h01
  · rw [discParamDeriv2_symm, MvPolynomial.pderiv_comm, h01]
  · rw [hbd, hrhs]; simp only [rkKernel2_one_one]
    exact hcase 4 1 1 (lt_of_lt_of_le (by decide : 4 < rkMonomialDim 2) (rkMonomialDim_mono hn))
      (by change pairToFinsupp (rkMonomialExp n ⟨4, _⟩) = _; rw [hexp4]
          ext i; fin_cases i <;> simp [pairToFinsupp])
      (by simp [rkDiffExtractFactor]; norm_num)
end PolynomialExactness

/-! ### Explicit 6-Node Unisolvent Stencil in `ℝ²` (`n = 2`) -/

section SixNodeStencil
/-- Reference positions of an explicit 6-node stencil in `EuclideanSpace ℝ (Fin 2)`:
center `0 ↦ (0, 0)` and five neighbors `(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1)`. -/
noncomputable def sixNodePos : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![1, 0] | 2 => WithLp.toLp 2 ![-1, 0]
  | 3 => WithLp.toLp 2 ![0, 1] | 4 => WithLp.toLp 2 ![0, -1] | 5 => WithLp.toLp 2 ![1, 1]
/-- Pairwise local parametric coordinates `sixNodePos q - sixNodePos p` on the 6-node stencil. -/
noncomputable def sixNodeXi (p q : Fin 6) : EuclideanSpace ℝ (Fin 2) := sixNodePos q - sixNodePos p
/-- Unit nodal quadrature areas on the 6-node stencil. -/
def sixNodeArea : Fin 6 → ℝ := fun _ ↦ 1
/-- Compactly supported radial horizon weight with horizon radius `δ = 2` on `Fin 6`. -/
noncomputable def sixNodeHorizonWeight (p q : Fin 6) : ℝ :=
  if ‖sixNodeXi p q‖ < 2 then 1 else 0
@[simp] theorem sixNodeXi_self (p : Fin 6) : sixNodeXi p p = 0 := sub_self (sixNodePos p)
/-- All 6 stencil nodes have strictly positive nodal area `1`. -/
theorem sixNodeArea_pos (q : Fin 6) : 0 < sixNodeArea q := zero_lt_one
/-- Every node `q : Fin 6` lies strictly within horizon `δ = 2` of the center node `0`. -/
theorem sixNodeHorizonWeight_zero_eq_one (q : Fin 6) : sixNodeHorizonWeight 0 q = 1 := by
  have hsq : ‖sixNodeXi 0 q‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs]
    fin_cases q <;> norm_num [sixNodeXi, sixNodePos]
  simp [sixNodeHorizonWeight, show ‖sixNodeXi 0 q‖ < 2 by nlinarith [norm_nonneg (sixNodeXi 0 q)]]
/-- Strict positivity of `sixNodeHorizonWeight 0 q` on all 6 stencil nodes. -/
theorem sixNodeHorizonWeight_zero_pos (q : Fin 6) : 0 < sixNodeHorizonWeight 0 q := by
  rw [sixNodeHorizonWeight_zero_eq_one]; exact zero_lt_one

/-- Quadratic (`n = 2`) moment matrix on the 6-node stencil at center `0` is strictly positive
definite. -/
theorem posDef_rkMomentMatrix_two_sixNode :
    (rkMomentMatrix 2 Finset.univ sixNodeArea sixNodeHorizonWeight sixNodeXi 0).PosDef := by
  have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin 6)),
      0 ≤ sixNodeHorizonWeight 0 q * sixNodeArea q := fun q _ ↦ by
    rw [sixNodeHorizonWeight_zero_eq_one, sixNodeArea]; norm_num
  rw [posDef_rkMomentMatrix_iff 2 Finset.univ sixNodeArea sixNodeHorizonWeight sixNodeXi 0 hnonneg]
  intro c hc
  have hq : ∀ q : Fin 6, c ⬝ᵥ rkMonomialVec 2 (sixNodeXi 0 q) = 0 := fun q ↦
    hc q (Finset.mem_univ q) (by rw [sixNodeHorizonWeight_zero_eq_one, sixNodeArea]; norm_num)
  have hexp : ∀ ξ : EuclideanSpace ℝ (Fin 2), c ⬝ᵥ rkMonomialVec 2 ξ =
      c ⟨0, by decide⟩ * ξ 0 + c ⟨1, by decide⟩ * ξ 1 + c ⟨2, by decide⟩ * ξ 0 ^ 2 +
        c ⟨3, by decide⟩ * (ξ 0 * ξ 1) + c ⟨4, by decide⟩ * ξ 1 ^ 2 := fun ξ ↦ by
    change (∑ i : Fin 5, c i * rkMonomialVec 2 ξ i) = _
    rw [Fin.sum_univ_five]; dsimp [rkMonomialVec, rkMonomialExp, rkMonomialDim]; ring
  have h1 := hq 1; have h2 := hq 2; have h3 := hq 3; have h4 := hq 4; have h5 := hq 5
  rw [hexp] at h1 h2 h3 h4 h5
  simp only [sixNodeXi, sixNodePos, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5; ext ⟨i, hi⟩; simp only [Pi.zero_apply]
  rcases i with _ | _ | _ | _ | _ | i
  · change c ⟨0, by decide⟩ = 0; linarith
  · change c ⟨1, by decide⟩ = 0; linarith
  · change c ⟨2, by decide⟩ = 0; linarith
  · change c ⟨3, by decide⟩ = 0; linarith
  · change c ⟨4, by decide⟩ = 0; linarith
  · change i + 5 < 5 at hi; omega
/-- Non-singularity (`IsUnit det`) of the `n = 2` moment matrix on the explicit 6-node stencil. -/
theorem isUnit_det_rkMomentMatrix_two_sixNode :
    IsUnit (rkMomentMatrix 2 Finset.univ sixNodeArea sixNodeHorizonWeight sixNodeXi 0).det :=
  isUnit_det_of_posDef_rkMomentMatrix posDef_rkMomentMatrix_two_sixNode
end SixNodeStencil

/-! ### Sharpness of the `n ≥ 2` Order Requirement -/

/-- For linear monomial order `n = 1` (`rkMonomialDim 1 = 2`), rows `2, 3, 4` of
`rkDiffExtractMatrix 1` vanish identically. -/
theorem rkDiffExtractMatrix_one_eq_zero_of_two_le (r : Fin 5) (hr : 2 ≤ r.1)
    (u : Fin (rkMonomialDim 1)) : rkDiffExtractMatrix 1 r u = 0 := by
  have hu : u.1 < 2 := u.2; simp [rkDiffExtractMatrix_apply, show u.1 ≠ r.1 by omega]
/-- For `n = 1`, all second-order kernel components `rkKernel2 (rkKernelVec 1 ...)` vanish
identically on every stencil. -/
theorem rkKernel2_rkKernelVec_one {α : Type*} (s : Finset α) (area : α → ℝ)
    (ω : α → α → ℝ) (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p q : α) (j k : Fin 2) :
    rkKernel2 (rkKernelVec 1 s area ω xi p q) j k = 0 := by
  have hrow : ∀ r : Fin 5, 2 ≤ r.1 → rkKernelVec 1 s area ω xi p q r = 0 := fun r hr ↦ by
    simp only [rkKernelVec_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
    have hz : ∀ u : Fin (rkMonomialDim 1), (∑ v : Fin (rkMonomialDim 1),
        rkDiffExtractMatrix 1 r v * (rkMomentMatrix 1 s area ω xi p)⁻¹ v u) = 0 := fun _ ↦
      Finset.sum_eq_zero fun v _ ↦ by
        rw [rkDiffExtractMatrix_one_eq_zero_of_two_le r hr v, zero_mul]
    rw [Finset.sum_eq_zero fun u _ ↦ by rw [hz u, zero_mul], mul_zero]
  fin_cases j <;> fin_cases k
  · exact hrow 2 (by decide)
  · exact hrow 3 (by decide)
  · exact hrow 3 (by decide)
  · exact hrow 4 (by decide)
/-- Sharpness of `n ≥ 2`: for `n = 1`, the second-order discrete operator `discParamDeriv2`
with `rkKernelVec 1` vanishes identically on every surface field `f : α → E` and every stencil. -/
theorem discParamDeriv2_rkKernelVec_one {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset α) (area : α → ℝ) (ω : α → α → ℝ)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (f : α → E) (j k : Fin 2) (p : α) :
    discParamDeriv2 s area (rkKernelVec 1 s area ω xi) f j k p = 0 := by
  rw [discParamDeriv2_def]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [rkKernel2_rkKernelVec_one, zero_mul, zero_smul]
/-- For `n = 1`, `discParamDeriv2` with `rkKernelVec 1` fails to reproduce `∂₁² (ξ₁²) = 2` on
every stencil. -/
theorem discParamDeriv2_rkKernelVec_one_ne_pderiv_sq {α : Type*}
    (s : Finset α) (area : α → ℝ) (ω : α → α → ℝ)
    (xi : α → α → EuclideanSpace ℝ (Fin 2)) (p : α) (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    discParamDeriv2 s area (rkKernelVec 1 s area ω xi)
        (fun q ↦ MvPolynomial.eval (fun i ↦ ξ₀ i + xi p q i)
          (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)) 0 0 p ≠
      MvPolynomial.eval ξ₀ (MvPolynomial.pderiv 0
        (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ))) := by
  rw [discParamDeriv2_rkKernelVec_one]
  have hp2 : MvPolynomial.eval ξ₀ (MvPolynomial.pderiv 0
      (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ))) = 2 := by
    rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one,
      map_add, MvPolynomial.pderiv_X_self, map_add, map_one]; norm_num
  rw [hp2]; norm_num

end Papers.arxiv_2107_13062
end
