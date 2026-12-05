module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2102_11536.Defs

import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Single-Patch Isogeometric Mass Matrix Preconditioner

This module formalizes Sections 5.1, 5.2, and 5.4 of Behnoudfar et al. (`Explicitrev4.tex`):
univariate and tensor-product B-splines on open quasi-uniform knot vectors, single-patch
isoparametric spaces and Jacobian determinant regularity, physical and parametric mass matrices
with Kronecker product structure, the diagonal-scaled mass preconditioner
$\boldsymbol{\mathcal{M}} = \mathbf{D}^{1/2} \widehat{\mathbf{D}}^{-1/2} \widehat{\mathbf{M}}
\widehat{\mathbf{D}}^{-1/2} \mathbf{D}^{1/2}$, uniform spectral conditioning bounds, and
asymptotic exactness $\lim_{h \to 0^+} \kappa(\boldsymbol{\mathcal{M}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{M}}^{-1/2}) = 1$.

## Main declarations

- `IsOpenClampedKnotSeq`, `univariateMeshSize`, `IsQuasiUniformKnot`, `multivariateMeshSize`,
  `IsQuasiUniformMultivariateKnot`, `singlePatchParamBasis`, `singlePatch_partition_unity`
- `SinglePatchGeometry.continuousOn_jacDet`, `SinglePatchGeometry.exists_upper_bound_jacDet`,
  `singlePatchPhysicalSpace`, `finite_singlePatchPhysicalSpace`
- `univariateParamMass`, `parametricMass`, `parametricMassKronecker2D`,
  `parametricMass_tensorBasis_eq_kronecker2D`, `physicalMass`, `diagMatrix`, `diagSqrtMatrix`,
  `diagInvSqrtMatrix`, `singlePatchPrecond`, `singlePatchPreconditionedMass`
- `posDef_parametricMassKronecker2D`, `posDef_physicalMass`, `posDef_singlePatchPrecond`,
  `posDef_singlePatchPreconditionedMass`, `spectralCond_singlePatchPreconditionedMass_le_of_bounds`,
  `spectralCond_singlePatchPreconditionedMass_le_of_regular`,
  `quadForm_sandwich_of_jacDet_oscillation`,
  `tendsto_singlePatchPrecond_cond_one`, `tendsto_singlePatchPrecond_cond_one_of_meshSize`,
  `exists_regular_singlePatchGeometry_witness`

## Source correspondence

- `Explicitrev4.tex` (Section 5.1, Eq. (37), Assumption 1):
  `IsOpenClampedKnotSeq`, `univariateMeshSize`, `IsQuasiUniformKnot`, `multivariateMeshSize`,
  `IsQuasiUniformMultivariateKnot`, `singlePatchParamBasis`, `singlePatch_partition_unity`.
- `Explicitrev4.tex` (Section 5.2, Eq. (38)): `singlePatchPhysicalSpace`,
  `finite_singlePatchPhysicalSpace`.
- `Explicitrev4.tex` (Section 5.4, Eq. (45), Assumption 3, Eqs. (46)–(49)):
  `SinglePatchGeometry.continuousOn_jacDet`,
  `SinglePatchGeometry.exists_upper_bound_jacDet`, `physicalMass`, `singlePatchPrecond`,
  `parametricMass`, `parametricMassKronecker2D`, `parametricMass_tensorBasis_eq_kronecker2D`,
  `diagMatrix`, `diagSqrtMatrix`, `diagInvSqrtMatrix`, `singlePatchPreconditionedMass`,
  `spectralCond_singlePatchPreconditionedMass_le_of_regular`,
  `quadForm_sandwich_of_jacDet_oscillation`,
  `tendsto_singlePatchPrecond_cond_one`, `tendsto_singlePatchPrecond_cond_one_of_meshSize`.
-/

public section

namespace Papers.arxiv_2102_11536

open scoped Matrix Kronecker MatrixOrder
open MeasureTheory Filter Topology

/-! ### 1. Open Quasi-Uniform Knot Vectors and Tensor-Product B-Splines -/

/-- An open (clamped) knot sequence `ξ : ℕ → ℝ` on `[0, 1]` for `n + 1` univariate B-spline
basis functions of degree `p ≤ n`, satisfying `ξ i = 0` for `i ≤ p` and `ξ j = 1` for
`n + 1 ≤ j ≤ n + p + 1` (`Explicitrev4.tex`, Section 5.1). -/
@[expose]
def IsOpenClampedKnotSeq (n p : ℕ) (ξ : ℕ → ℝ) : Prop :=
  p ≤ n ∧ Monotone ξ ∧ (∀ i ≤ p, ξ i = 0) ∧ (∀ j, n + 1 ≤ j → j ≤ n + p + 1 → ξ j = 1)

/-- Definitional unfolding of `IsOpenClampedKnotSeq`. -/
theorem isOpenClampedKnotSeq_def (n p : ℕ) (ξ : ℕ → ℝ) :
    IsOpenClampedKnotSeq n p ξ =
      (p ≤ n ∧ Monotone ξ ∧ (∀ i ≤ p, ξ i = 0) ∧
        (∀ j, n + 1 ≤ j → j ≤ n + p + 1 → ξ j = 1)) :=
  rfl

/-- Characterization of `IsOpenClampedKnotSeq`. -/
@[simp, grind =]
theorem isOpenClampedKnotSeq_iff (n p : ℕ) (ξ : ℕ → ℝ) :
    IsOpenClampedKnotSeq n p ξ ↔
      p ≤ n ∧ Monotone ξ ∧ (∀ i ≤ p, ξ i = 0) ∧
        (∀ j, n + 1 ≤ j → j ≤ n + p + 1 → ξ j = 1) :=
  Iff.rfl

/-- The clamped uniform knot sequence `BSpline.clampedUniformKnot n p 0 1` is an open clamped
knot sequence whenever `p ≤ n`. -/
theorem clampedUniformKnot_isOpenClampedKnotSeq {n p : ℕ} (hpn : p ≤ n) :
    IsOpenClampedKnotSeq n p (BSpline.clampedUniformKnot n p 0 1) :=
  ⟨hpn, BSpline.monotone_clampedUniformKnot n p zero_le_one,
    fun _ hi ↦ BSpline.clampedUniformKnot_of_le n p 0 1 hi,
    fun _ hj _ ↦ BSpline.clampedUniformKnot_of_ge hpn 0 1 hj⟩

/-- Maximal mesh size $h = \max_{0 \le i \le n + p} |\xi_{i+1} - \xi_i|$ of a univariate knot
sequence (`Explicitrev4.tex`, Section 5.1). -/
@[expose]
noncomputable def univariateMeshSize (n p : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos _⟩⟩)
    fun i : Fin (n + p + 1) ↦ |ξ (i.1 + 1) - ξ i.1|

/-- Definitional unfolding of `univariateMeshSize`. -/
theorem univariateMeshSize_def (n p : ℕ) (ξ : ℕ → ℝ) :
    univariateMeshSize n p ξ =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos _⟩⟩)
        fun i : Fin (n + p + 1) ↦ |ξ (i.1 + 1) - ξ i.1| :=
  rfl

/-- Quasi-uniformity of a univariate knot sequence with constant $\alpha > 0$: every non-empty
knot span $(\xi_i, \xi_{i+1})$ satisfies $\alpha h \le \xi_{i+1} - \xi_i$
(`Explicitrev4.tex`, Assumption 1). -/
@[expose]
def IsQuasiUniformKnot (n p : ℕ) (ξ : ℕ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ i : Fin (n + p + 1), ξ i.1 < ξ (i.1 + 1) →
    α * univariateMeshSize n p ξ ≤ ξ (i.1 + 1) - ξ i.1

/-- Definitional unfolding of `IsQuasiUniformKnot`. -/
theorem isQuasiUniformKnot_def (n p : ℕ) (ξ : ℕ → ℝ) (α : ℝ) :
    IsQuasiUniformKnot n p ξ α =
      (0 < α ∧ ∀ i : Fin (n + p + 1), ξ i.1 < ξ (i.1 + 1) →
        α * univariateMeshSize n p ξ ≤ ξ (i.1 + 1) - ξ i.1) :=
  rfl

/-- Characterization of `IsQuasiUniformKnot`. -/
@[simp, grind =]
theorem isQuasiUniformKnot_iff (n p : ℕ) (ξ : ℕ → ℝ) (α : ℝ) :
    IsQuasiUniformKnot n p ξ α ↔
      0 < α ∧ ∀ i : Fin (n + p + 1), ξ i.1 < ξ (i.1 + 1) →
        α * univariateMeshSize n p ξ ≤ ξ (i.1 + 1) - ξ i.1 :=
  Iff.rfl

/-- Maximal mesh size $h = \max_{1 \le k \le d} h_k$ across all $d$ parametric directions. -/
@[expose]
noncomputable def multivariateMeshSize {d : ℕ} [NeZero d] (n p : Fin d → ℕ)
    (ξ : Fin d → ℕ → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin d ↦ univariateMeshSize (n k) (p k) (ξ k)

/-- Definitional unfolding of `multivariateMeshSize`. -/
theorem multivariateMeshSize_def {d : ℕ} [NeZero d] (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ) :
    multivariateMeshSize n p ξ =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun k : Fin d ↦ univariateMeshSize (n k) (p k) (ξ k) :=
  rfl

/-- Multivariate quasi-uniformity (`Explicitrev4.tex`, Assumption 1):
there exists $\alpha > 0$ such that every non-empty knot span in every coordinate direction $k$
satisfies $\alpha h \le \xi_{k,i+1} - \xi_{k,i}$. -/
@[expose]
def IsQuasiUniformMultivariateKnot {d : ℕ} [NeZero d] (n p : Fin d → ℕ)
    (ξ : Fin d → ℕ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ (k : Fin d) (i : Fin (n k + p k + 1)),
    ξ k i.1 < ξ k (i.1 + 1) → α * multivariateMeshSize n p ξ ≤ ξ k (i.1 + 1) - ξ k i.1

/-- Definitional unfolding of `IsQuasiUniformMultivariateKnot`. -/
theorem isQuasiUniformMultivariateKnot_def {d : ℕ} [NeZero d] (n p : Fin d → ℕ)
    (ξ : Fin d → ℕ → ℝ) (α : ℝ) :
    IsQuasiUniformMultivariateKnot n p ξ α =
      (0 < α ∧ ∀ (k : Fin d) (i : Fin (n k + p k + 1)),
        ξ k i.1 < ξ k (i.1 + 1) → α * multivariateMeshSize n p ξ ≤ ξ k (i.1 + 1) - ξ k i.1) :=
  rfl

/-- Tensor-product multivariate B-spline basis $\widehat{B}_{\mathbf{i}}(\boldsymbol{\zeta}) =
\prod_{k=1}^d \widehat{b}_{i_k, p_k}(\zeta_k)$ on $[0, 1]^d$
(`Explicitrev4.tex`, Section 5.1). -/
@[expose]
noncomputable def singlePatchParamBasis {d : ℕ} (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ) :
    (∀ k : Fin d, Fin (n k + 1)) → (Fin d → ℝ) → ℝ :=
  BSpline.piTensorBasis fun k i ↦ BSpline.clampedBasis (ξ k) (p k) (n k) i.1

/-- Definitional unfolding of `singlePatchParamBasis`. -/
theorem singlePatchParamBasis_def {d : ℕ} (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ) :
    singlePatchParamBasis n p ξ =
      BSpline.piTensorBasis fun k i ↦ BSpline.clampedBasis (ξ k) (p k) (n k) i.1 :=
  rfl

/-- Pointwise evaluation of `singlePatchParamBasis`. -/
@[simp, grind =]
theorem singlePatchParamBasis_apply {d : ℕ} (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ)
    (i : ∀ k : Fin d, Fin (n k + 1)) (ζ : Fin d → ℝ) :
    singlePatchParamBasis n p ξ i ζ =
      ∏ k : Fin d, BSpline.clampedBasis (ξ k) (p k) (n k) (i k).1 (ζ k) :=
  rfl

/-- Nonnegativity of `singlePatchParamBasis` when every directional knot sequence is monotone. -/
theorem singlePatchParamBasis_nonneg {d : ℕ} {n p : Fin d → ℕ} {ξ : Fin d → ℕ → ℝ}
    (hξ : ∀ k, Monotone (ξ k)) (i : ∀ k : Fin d, Fin (n k + 1)) (ζ : Fin d → ℝ) :
    0 ≤ singlePatchParamBasis n p ξ i ζ :=
  BSpline.piTensorBasis_nonneg
    (b := fun k (j : Fin (n k + 1)) ↦ BSpline.clampedBasis (ξ k) (p k) (n k) j.1)
    (fun k j ↦ BSpline.clampedBasis_nonneg (hξ k) (p k) (n k) j.1 _) i

/-- Upper bound `≤ 1` for `singlePatchParamBasis` when every directional knot sequence is
monotone. -/
theorem singlePatchParamBasis_le_one {d : ℕ} {n p : Fin d → ℕ} {ξ : Fin d → ℕ → ℝ}
    (hξ : ∀ k, Monotone (ξ k)) (i : ∀ k : Fin d, Fin (n k + 1)) (ζ : Fin d → ℝ) :
    singlePatchParamBasis n p ξ i ζ ≤ 1 :=
  BSpline.piTensorBasis_le_one
    (b := fun k (j : Fin (n k + 1)) ↦ BSpline.clampedBasis (ξ k) (p k) (n k) j.1)
    (fun k j ↦ BSpline.clampedBasis_nonneg (hξ k) (p k) (n k) j.1 _)
    (fun k j ↦ BSpline.clampedBasis_le_one (hξ k) (p k) (n k) j.1 _) i

/-- Closed-cube partition of unity $\sum_{\mathbf{i}} \widehat{B}_{\mathbf{i}}(\boldsymbol{\zeta})
= 1$ on $[0, 1]^d$ (`Explicitrev4.tex`, Eq. (37)). -/
theorem singlePatch_partition_unity {d : ℕ} {n p : Fin d → ℕ} {ξ : Fin d → ℕ → ℝ}
    (hopen : ∀ k, IsOpenClampedKnotSeq (n k) (p k) (ξ k)) {ζ : Fin d → ℝ}
    (hζ : ∀ k, ζ k ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : ∀ k : Fin d, Fin (n k + 1), singlePatchParamBasis n p ξ i ζ = 1 := by
  refine BSpline.sum_piTensorBasis_eq_one fun k ↦ ?_
  obtain ⟨hpn, hmono, h0, h1⟩ := hopen k
  have hkp : ξ k (p k) = 0 := h0 (p k) le_rfl
  have hkn : ξ k (n k + 1) = 1 := h1 (n k + 1) le_rfl (by omega)
  exact BSpline.sum_clampedBasis_fin_eq_one hmono hpn (by simp [hkp, hkn])
    (by simpa [hkp, hkn] using hζ k)

/-! ### 2. Single-Patch Geometry Regularity and Isoparametric Space -/

/-- Continuity of the Jacobian determinant $\det(D\mathbf{F})$ on $[0, 1]^d$ when $\mathbf{F}$
is $C^1$ on $[0, 1]^d$ and differentiable at every point of $[0, 1]^d$
(`Explicitrev4.tex`, Assumption 3). -/
theorem SinglePatchGeometry.continuousOn_jacDet {d : ℕ} (G : SinglePatchGeometry d)
    (hdiff : ∀ ξ ∈ parametricUnitCube d, DifferentiableAt ℝ G.toFun ξ) :
    ContinuousOn G.jacDet (parametricUnitCube d) := by
  have hconv : Convex ℝ (parametricUnitCube d) := convex_pi fun _ _ ↦ convex_Icc 0 1
  have hint_ne : (interior (parametricUnitCube d)).Nonempty := by
    refine ⟨fun _ : Fin d ↦ (1 / 2 : ℝ), ?_⟩
    rw [parametricUnitCube_def, interior_pi_set Set.finite_univ, interior_Icc]
    exact fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have huniq : UniqueDiffOn ℝ (parametricUnitCube d) := uniqueDiffOn_convex hconv hint_ne
  have hfderivWithin : ContinuousOn (fderivWithin ℝ G.toFun (parametricUnitCube d))
      (parametricUnitCube d) :=
    G.contDiffOn.continuousOn_fderivWithin huniq le_rfl
  have hdet_cont :
      Continuous fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦
        LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by
    have heq :
        (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦
          LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) =
        fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦
          (LinearMap.toMatrix' (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).det := by
      ext L; exact (LinearMap.det_toMatrix' _).symm
    rw [heq]
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact (continuous_apply i).comp (continuous_eval_const (Pi.single j 1))
  exact (hdet_cont.comp_continuousOn hfderivWithin).congr fun ξ hξ ↦ by
    simp only [Function.comp_apply, SinglePatchGeometry.jacDet_def,
      (hdiff ξ hξ).fderivWithin (huniq ξ hξ)]

/-- Existence of a positive upper bound $|\det(D\mathbf{F}(\boldsymbol{\xi}))| \le M_{\max}$
on the compact unit cube $[0, 1]^d$ (`Explicitrev4.tex`, Section 5.4). -/
theorem SinglePatchGeometry.exists_upper_bound_jacDet {d : ℕ} (G : SinglePatchGeometry d)
    (hdiff : ∀ ξ ∈ parametricUnitCube d, DifferentiableAt ℝ G.toFun ξ) :
    ∃ M_max > 0, ∀ ξ ∈ parametricUnitCube d, |G.jacDet ξ| ≤ M_max := by
  have hcomp : IsCompact (parametricUnitCube d) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : ContinuousOn (fun ξ ↦ |G.jacDet ξ|) (parametricUnitCube d) :=
    (G.continuousOn_jacDet hdiff).norm
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun ξ hξ ↦ ?_⟩
  have hξ' : |G.jacDet ξ| ≤ C := by simpa only [Real.norm_eq_abs, abs_abs] using hC ξ hξ
  exact hξ'.trans (le_max_left C 1)

/-- Physical single-patch isogeometric space $\mathcal{S}_h(\overline{\Omega}) =
\mathrm{span}\{\widehat{B}_{\mathbf{i}} \circ \mathbf{F}^{-1}\}$
(`Explicitrev4.tex`, Eq. (38)). -/
@[expose]
noncomputable def singlePatchPhysicalSpace {d : ℕ} (G : SinglePatchGeometry d)
    (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ) : Submodule ℝ (G.closedDomain → ℝ) :=
  Isoparametric.space G.equiv fun i (ζ : parametricUnitCube d) ↦ singlePatchParamBasis n p ξ i ζ.1

/-- Definitional unfolding of `singlePatchPhysicalSpace`. -/
theorem singlePatchPhysicalSpace_def {d : ℕ} (G : SinglePatchGeometry d)
    (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ) :
    singlePatchPhysicalSpace G n p ξ =
      Isoparametric.space G.equiv
        fun i (ζ : parametricUnitCube d) ↦ singlePatchParamBasis n p ξ i ζ.1 :=
  rfl

/-- Finite dimensionality of `singlePatchPhysicalSpace`. -/
theorem finite_singlePatchPhysicalSpace {d : ℕ} (G : SinglePatchGeometry d)
    (n p : Fin d → ℕ) (ξ : Fin d → ℕ → ℝ) :
    Module.Finite ℝ (singlePatchPhysicalSpace G n p ξ) :=
  Isoparametric.finite_space G.equiv _

/-! ### 3. Parametric & Physical Mass Matrices, Kronecker Structure, and Preconditioner -/

/-- Univariate parametric mass matrix
$[\widehat{\mathbf{M}}_1]_{i,j} = \int_0^1 \widehat{b}_i(x) \widehat{b}_j(x) \, dx$. -/
@[expose]
noncomputable def univariateParamMass (n p : ℕ) (ξ : ℕ → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Set.Icc (0 : ℝ) 1,
      BSpline.clampedBasis ξ p n i.1 x * BSpline.clampedBasis ξ p n j.1 x

/-- Entry formula for `univariateParamMass`. -/
@[simp, grind =]
theorem univariateParamMass_apply (n p : ℕ) (ξ : ℕ → ℝ) (i j : Fin (n + 1)) :
    univariateParamMass n p ξ i j =
      ∫ x in Set.Icc (0 : ℝ) 1,
        BSpline.clampedBasis ξ p n i.1 x * BSpline.clampedBasis ξ p n j.1 x :=
  rfl

/-- Multivariate parametric mass matrix
$[\widehat{\mathbf{M}}]_{i,j} = \int_{[0,1]^d} \widehat{B}_i(\boldsymbol{\xi})
\widehat{B}_j(\boldsymbol{\xi}) \, d\boldsymbol{\xi}$
(`Explicitrev4.tex`, Eq. (47)). -/
@[expose]
noncomputable def parametricMass {d : ℕ} {ι : Type*} (B_hat : ι → (Fin d → ℝ) → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in parametricUnitCube d, B_hat i x * B_hat j x

/-- Entry formula for `parametricMass`. -/
@[simp, grind =]
theorem parametricMass_apply {d : ℕ} {ι : Type*} (B_hat : ι → (Fin d → ℝ) → ℝ) (i j : ι) :
    parametricMass B_hat i j = ∫ x in parametricUnitCube d, B_hat i x * B_hat j x :=
  rfl

/-- Symmetry of `parametricMass`. -/
theorem isSymm_parametricMass {d : ℕ} {ι : Type*} (B_hat : ι → (Fin d → ℝ) → ℝ) :
    (parametricMass B_hat).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [parametricMass_apply, mul_comm]

/-- Bivariate Kronecker-product parametric mass matrix
$\widehat{\mathbf{M}}_1 \otimes_K \widehat{\mathbf{M}}_2$ (`Explicitrev4.tex`, Section 5.6). -/
@[expose]
noncomputable def parametricMassKronecker2D (n₁ n₂ p₁ p₂ : ℕ) (ξ₁ ξ₂ : ℕ → ℝ) :
    Matrix (Fin (n₁ + 1) × Fin (n₂ + 1)) (Fin (n₁ + 1) × Fin (n₂ + 1)) ℝ :=
  univariateParamMass n₁ p₁ ξ₁ ⊗ₖ univariateParamMass n₂ p₂ ξ₂

/-- Entry formula for `parametricMassKronecker2D`. -/
@[simp, grind =]
theorem parametricMassKronecker2D_apply (n₁ n₂ p₁ p₂ : ℕ) (ξ₁ ξ₂ : ℕ → ℝ)
    (i j : Fin (n₁ + 1) × Fin (n₂ + 1)) :
    parametricMassKronecker2D n₁ n₂ p₁ p₂ ξ₁ ξ₂ i j =
      univariateParamMass n₁ p₁ ξ₁ i.1 j.1 * univariateParamMass n₂ p₂ ξ₂ i.2 j.2 :=
  rfl

/-- Positive definiteness of `parametricMassKronecker2D` from positive definiteness of the two
univariate factor mass matrices via `Matrix.PosDef.kronecker`. -/
theorem posDef_parametricMassKronecker2D {n₁ n₂ p₁ p₂ : ℕ} {ξ₁ ξ₂ : ℕ → ℝ}
    (h₁ : (univariateParamMass n₁ p₁ ξ₁).PosDef) (h₂ : (univariateParamMass n₂ p₂ ξ₂).PosDef) :
    (parametricMassKronecker2D n₁ n₂ p₁ p₂ ξ₁ ξ₂).PosDef :=
  h₁.kronecker h₂

/-- Kronecker-product factorization of the 2D tensor-product parametric mass matrix
$\widehat{\mathbf{M}} = \widehat{\mathbf{M}}_1 \otimes_K \widehat{\mathbf{M}}_2$
(`Explicitrev4.tex`, Section 5.6). -/
theorem parametricMass_tensorBasis_eq_kronecker2D (n₁ n₂ p₁ p₂ : ℕ) (ξ₁ ξ₂ : ℕ → ℝ) :
    parametricMass (d := 2)
        (fun (i : Fin (n₁ + 1) × Fin (n₂ + 1)) (x : Fin 2 → ℝ) ↦
          BSpline.tensorBasis (fun i₁ x₁ ↦ BSpline.clampedBasis ξ₁ p₁ n₁ i₁.1 x₁)
            (fun i₂ x₂ ↦ BSpline.clampedBasis ξ₂ p₂ n₂ i₂.1 x₂) i (x 0, x 1)) =
      parametricMassKronecker2D n₁ n₂ p₁ p₂ ξ₁ ξ₂ := by
  ext i j
  rw [parametricMass_apply, parametricMassKronecker2D_apply,
    univariateParamMass_apply, univariateParamMass_apply]
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hpre : parametricUnitCube 2 = e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [parametricUnitCube_def, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_preimage, Set.mem_prod, e, MeasurableEquiv.piFinTwo_apply]
    exact ⟨fun hx ↦ ⟨hx 0, hx 1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> assumption⟩
  have hfun : (fun x : Fin 2 → ℝ ↦
      BSpline.tensorBasis (fun i₁ x₁ ↦ BSpline.clampedBasis ξ₁ p₁ n₁ i₁.1 x₁)
        (fun i₂ x₂ ↦ BSpline.clampedBasis ξ₂ p₂ n₂ i₂.1 x₂) i (x 0, x 1) *
      BSpline.tensorBasis (fun i₁ x₁ ↦ BSpline.clampedBasis ξ₁ p₁ n₁ i₁.1 x₁)
        (fun i₂ x₂ ↦ BSpline.clampedBasis ξ₂ p₂ n₂ i₂.1 x₂) j (x 0, x 1)) =
      fun x ↦ (BSpline.clampedBasis ξ₁ p₁ n₁ i.1.1 (e x).1 *
        BSpline.clampedBasis ξ₁ p₁ n₁ j.1.1 (e x).1) *
        (BSpline.clampedBasis ξ₂ p₂ n₂ i.2.1 (e x).2 *
        BSpline.clampedBasis ξ₂ p₂ n₂ j.2.1 (e x).2) :=
    funext fun x ↦ by simp only [e, MeasurableEquiv.piFinTwo_apply, BSpline.tensorBasis_apply]; ring
  have hprod_int :
      ∫ y : ℝ × ℝ in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (BSpline.clampedBasis ξ₁ p₁ n₁ i.1.1 y.1 * BSpline.clampedBasis ξ₁ p₁ n₁ j.1.1 y.1) *
        (BSpline.clampedBasis ξ₂ p₂ n₂ i.2.1 y.2 * BSpline.clampedBasis ξ₂ p₂ n₂ j.2.1 y.2)
          ∂(volume.prod volume) =
      (∫ x₁ in Set.Icc (0 : ℝ) 1,
        BSpline.clampedBasis ξ₁ p₁ n₁ i.1.1 x₁ * BSpline.clampedBasis ξ₁ p₁ n₁ j.1.1 x₁) *
      ∫ x₂ in Set.Icc (0 : ℝ) 1,
        BSpline.clampedBasis ξ₂ p₂ n₂ i.2.1 x₂ * BSpline.clampedBasis ξ₂ p₂ n₂ j.2.1 x₂ :=
    setIntegral_prod_mul
      (fun x₁ ↦ BSpline.clampedBasis ξ₁ p₁ n₁ i.1.1 x₁ * BSpline.clampedBasis ξ₁ p₁ n₁ j.1.1 x₁)
      (fun x₂ ↦ BSpline.clampedBasis ξ₂ p₂ n₂ i.2.1 x₂ * BSpline.clampedBasis ξ₂ p₂ n₂ j.2.1 x₂)
      (Set.Icc 0 1) (Set.Icc 0 1)
  rw [hpre, hfun, (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).setIntegral_preimage_emb
      e.measurableEmbedding (fun z : ℝ × ℝ ↦
        (BSpline.clampedBasis ξ₁ p₁ n₁ i.1.1 z.1 * BSpline.clampedBasis ξ₁ p₁ n₁ j.1.1 z.1) *
        (BSpline.clampedBasis ξ₂ p₂ n₂ i.2.1 z.2 * BSpline.clampedBasis ξ₂ p₂ n₂ j.2.1 z.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), Measure.volume_eq_prod]
  exact hprod_int

/-- Physical single-patch mass matrix
$[\mathbf{M}]_{i,j} = \int_{[0,1]^d} \widehat{B}_i(\boldsymbol{\xi})
\widehat{B}_j(\boldsymbol{\xi}) |\det(D\mathbf{F}(\boldsymbol{\xi}))| \, d\boldsymbol{\xi}$
(`Explicitrev4.tex`, Eq. (45)). -/
@[expose]
noncomputable def physicalMass {d : ℕ} {ι : Type*} (B_hat : ι → (Fin d → ℝ) → ℝ)
    (jacDet : (Fin d → ℝ) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in parametricUnitCube d, B_hat i x * B_hat j x * |jacDet x|

/-- Entry formula for `physicalMass`. -/
@[simp, grind =]
theorem physicalMass_apply {d : ℕ} {ι : Type*} (B_hat : ι → (Fin d → ℝ) → ℝ)
    (jacDet : (Fin d → ℝ) → ℝ) (i j : ι) :
    physicalMass B_hat jacDet i j =
      ∫ x in parametricUnitCube d, B_hat i x * B_hat j x * |jacDet x| :=
  rfl

/-- Symmetry of `physicalMass`. -/
theorem isSymm_physicalMass {d : ℕ} {ι : Type*} (B_hat : ι → (Fin d → ℝ) → ℝ)
    (jacDet : (Fin d → ℝ) → ℝ) :
    (physicalMass B_hat jacDet).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [physicalMass_apply, mul_comm, mul_left_comm]

/-- Diagonal part $\mathrm{diag}(\mathbf{A})$ (`Explicitrev4.tex`, Eq. (47)). -/
@[expose]
def diagMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (Matrix.diag A)

/-- Entry formula for `diagMatrix`. -/
@[simp, grind =]
theorem diagMatrix_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    diagMatrix A i j = if i = j then A i i else 0 := by
  simp [diagMatrix, Matrix.diagonal_apply]

/-- Entrywise square root $\mathbf{D}^{1/2} = \mathrm{diag}(\sqrt{A_{ii}})$ of a diagonal. -/
@[expose]
noncomputable def diagSqrtMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (A i i)

/-- Entry formula for `diagSqrtMatrix`. -/
@[simp, grind =]
theorem diagSqrtMatrix_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    diagSqrtMatrix A i j = if i = j then Real.sqrt (A i i) else 0 := by
  simp [diagSqrtMatrix, Matrix.diagonal_apply]

/-- Entrywise inverse square root $\mathbf{D}^{-1/2} = \mathrm{diag}((\sqrt{A_{ii}})^{-1})$. -/
@[expose]
noncomputable def diagInvSqrtMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹

/-- Entry formula for `diagInvSqrtMatrix`. -/
@[simp, grind =]
theorem diagInvSqrtMatrix_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    diagInvSqrtMatrix A i j = if i = j then (Real.sqrt (A i i))⁻¹ else 0 := by
  simp [diagInvSqrtMatrix, Matrix.diagonal_apply]

/-- Single-patch diagonal-scaled mass preconditioner
$\boldsymbol{\mathcal{M}} = \mathbf{D}^{1/2} \widehat{\mathbf{D}}^{-1/2} \widehat{\mathbf{M}}
\widehat{\mathbf{D}}^{-1/2} \mathbf{D}^{1/2}$
(`Explicitrev4.tex`, Eq. (46)). -/
@[expose]
noncomputable def singlePatchPrecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_hat M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let S := diagSqrtMatrix M * diagInvSqrtMatrix M_hat
  S * M_hat * Sᵀ

/-- Definitional unfolding of `singlePatchPrecond`. -/
theorem singlePatchPrecond_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_hat M : Matrix ι ι ℝ) :
    singlePatchPrecond M_hat M =
      (diagSqrtMatrix M * diagInvSqrtMatrix M_hat) * M_hat *
        (diagSqrtMatrix M * diagInvSqrtMatrix M_hat)ᵀ :=
  rfl

/-- Five-factor representation $\mathbf{D}^{1/2} \widehat{\mathbf{D}}^{-1/2} \widehat{\mathbf{M}}
\widehat{\mathbf{D}}^{-1/2} \mathbf{D}^{1/2}$ of `singlePatchPrecond`. -/
theorem singlePatchPrecond_eq_five_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_hat M : Matrix ι ι ℝ) :
    singlePatchPrecond M_hat M =
      diagSqrtMatrix M * diagInvSqrtMatrix M_hat * M_hat *
        diagInvSqrtMatrix M_hat * diagSqrtMatrix M := by
  rw [singlePatchPrecond_def, Matrix.transpose_mul, diagSqrtMatrix, diagInvSqrtMatrix,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- Symmetrically preconditioned single-patch mass matrix
$\boldsymbol{\mathcal{M}}^{-1/2} \mathbf{M} \boldsymbol{\mathcal{M}}^{-1/2}$
(`Explicitrev4.tex`, Eq. (49)). -/
@[expose]
noncomputable def singlePatchPreconditionedMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_cal M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt M_cal)⁻¹ * M * (CFC.sqrt M_cal)⁻¹

/-- Definitional unfolding of `singlePatchPreconditionedMass`. -/
theorem singlePatchPreconditionedMass_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_cal M : Matrix ι ι ℝ) :
    singlePatchPreconditionedMass M_cal M = (CFC.sqrt M_cal)⁻¹ * M * (CFC.sqrt M_cal)⁻¹ :=
  rfl

/-! ### 4. Quadratic Form Bounds, Positive Definiteness, and Asymptotic Exactness -/

private lemma integrableOn_finset_sum {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset κ) {f : κ → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset κ) {f : κ → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_quadForm_weighted {d : ℕ} {ι : Type*} [Fintype ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {w : (Fin d → ℝ) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * w x) (parametricUnitCube d))
    (c : ι → ℝ) :
    dotProduct c ((Matrix.of fun i j ↦ ∫ x in parametricUnitCube d,
        B_hat i x * B_hat j x * w x) *ᵥ c) =
      ∫ x in parametricUnitCube d, (∑ i, c i * B_hat i x) ^ 2 * w x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have h1 : ∀ i, c i * ∑ j, (∫ x in parametricUnitCube d, B_hat i x * B_hat j x * w x) * c j =
      ∫ x in parametricUnitCube d, ∑ j, c i * (B_hat i x * B_hat j x * w x) * c j := by
    intro i
    rw [Finset.mul_sum]
    have hterm : ∀ j, c i * ((∫ x in parametricUnitCube d, B_hat i x * B_hat j x * w x) * c j) =
        ∫ x in parametricUnitCube d, c i * (B_hat i x * B_hat j x * w x) * c j := fun j ↦ by
      rw [← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    simp_rw [hterm]
    exact (setIntegral_finset_sum Finset.univ fun j _ ↦
      ((hint i j).const_mul (c i)).mul_const (c j)).symm
  simp_rw [h1]
  rw [← setIntegral_finset_sum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · intro i _
    exact integrableOn_finset_sum _ fun j _ ↦ ((hint i j).const_mul (c i)).mul_const (c j)

private lemma integral_quadForm_parametricMass {d : ℕ} {ι : Type*} [Fintype ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x) (parametricUnitCube d))
    (c : ι → ℝ) :
    dotProduct c (parametricMass B_hat *ᵥ c) =
      ∫ x in parametricUnitCube d, (∑ i, c i * B_hat i x) ^ 2 := by
  have hM : parametricMass B_hat =
      Matrix.of fun i j ↦ ∫ x in parametricUnitCube d, B_hat i x * B_hat j x * 1 := by
    ext i j; simp [parametricMass_apply]
  rw [hM, integral_quadForm_weighted (w := fun _ ↦ 1) (fun i j ↦ by simpa using hint i j) c]
  simp

private lemma integral_quadForm_physicalMass {d : ℕ} {ι : Type*} [Fintype ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet x|)
      (parametricUnitCube d))
    (c : ι → ℝ) :
    dotProduct c (physicalMass B_hat jacDet *ᵥ c) =
      ∫ x in parametricUnitCube d, (∑ i, c i * B_hat i x) ^ 2 * |jacDet x| :=
  integral_quadForm_weighted hint c

private lemma integrableOn_sq_weighted_sum {d : ℕ} {ι : Type*} [Fintype ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {w : (Fin d → ℝ) → ℝ}
    (hint : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * w x) (parametricUnitCube d))
    (c : ι → ℝ) :
    IntegrableOn (fun x ↦ (∑ i, c i * B_hat i x) ^ 2 * w x) (parametricUnitCube d) := by
  have hrew : (fun x ↦ (∑ i, c i * B_hat i x) ^ 2 * w x) =
      fun x ↦ ∑ i, ∑ j, c i * (B_hat i x * B_hat j x * w x) * c j := by
    ext x; simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  exact integrableOn_finset_sum _ fun i _ ↦
    integrableOn_finset_sum _ fun j _ ↦ ((hint i j).const_mul (c i)).mul_const (c j)

/-- Two-sided quadratic-form equivalence
$\delta (c^\top \widehat{\mathbf{M}} c) \le c^\top \mathbf{M} c \le
M_{\max} (c^\top \widehat{\mathbf{M}} c)$ under Jacobian regularity
(`Explicitrev4.tex`, Assumption 3). -/
theorem quadForm_physicalMass_sandwich {d : ℕ} {ι : Type*} [Fintype ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ} {δ M_max : ℝ}
    (hreg : ∀ x ∈ parametricUnitCube d, δ ≤ |jacDet x| ∧ |jacDet x| ≤ M_max)
    (hint0 : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x) (parametricUnitCube d))
    (hintJ : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet x|)
      (parametricUnitCube d))
    (c : ι → ℝ) :
    δ * dotProduct c (parametricMass B_hat *ᵥ c) ≤ dotProduct c (physicalMass B_hat jacDet *ᵥ c) ∧
      dotProduct c (physicalMass B_hat jacDet *ᵥ c) ≤
        M_max * dotProduct c (parametricMass B_hat *ᵥ c) := by
  rw [integral_quadForm_parametricMass hint0 c, integral_quadForm_physicalMass hintJ c,
    ← integral_const_mul, ← integral_const_mul]
  have hsq_int : IntegrableOn (fun x ↦ (∑ i, c i * B_hat i x) ^ 2) (parametricUnitCube d) := by
    simpa using integrableOn_sq_weighted_sum (w := fun _ ↦ 1)
      (fun i j ↦ by simpa using hint0 i j) c
  have hsqJ_int := integrableOn_sq_weighted_sum hintJ c
  refine ⟨setIntegral_mono_on (hsq_int.const_mul δ) hsqJ_int
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_,
    setIntegral_mono_on hsqJ_int (hsq_int.const_mul M_max)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hreg x hx).1 (sq_nonneg _)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hreg x hx).2 (sq_nonneg _)

/-- Positive definiteness of the physical single-patch mass matrix $\mathbf{M}$ when
$\widehat{\mathbf{M}}$ is positive definite and $|\det(D\mathbf{F})| \ge \delta > 0$. -/
theorem posDef_physicalMass {d : ℕ} {ι : Type*} [Finite ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ} {δ M_max : ℝ}
    (hM_hat : (parametricMass B_hat).PosDef) (hδ : 0 < δ)
    (hreg : ∀ x ∈ parametricUnitCube d, δ ≤ |jacDet x| ∧ |jacDet x| ≤ M_max)
    (hint0 : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x) (parametricUnitCube d))
    (hintJ : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet x|)
      (parametricUnitCube d)) :
    (physicalMass B_hat jacDet).PosDef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_physicalMass B_hat jacDet)) fun c hc ↦ ?_
  rw [star_trivial]
  have hpos : 0 < dotProduct c (parametricMass B_hat *ᵥ c) := by
    simpa [star_trivial] using hM_hat.dotProduct_mulVec_pos hc
  exact lt_of_lt_of_le (mul_pos hδ hpos)
    (quadForm_physicalMass_sandwich hreg hint0 hintJ c).1

/-- Symmetry of `singlePatchPrecond` when $\widehat{\mathbf{M}}$ is symmetric. -/
theorem isSymm_singlePatchPrecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M_hat M : Matrix ι ι ℝ} (hM_hat : M_hat.IsSymm) :
    (singlePatchPrecond M_hat M).IsSymm := by
  simp only [singlePatchPrecond_def, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM_hat.eq, Matrix.mul_assoc]

private lemma posDef_diag_pos {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) : 0 < A i i := by
  classical
  let := Fintype.ofFinite ι
  have h := hA.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
    (fun h0 ↦ by have := congrFun h0 i; simp at this)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h
  exact h

private lemma dotProduct_mulVec_singlePatchPrecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_hat M : Matrix ι ι ℝ) (c : ι → ℝ) :
    dotProduct c (singlePatchPrecond M_hat M *ᵥ c) =
      dotProduct (fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i)
        (M_hat *ᵥ fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) := by
  let S := diagSqrtMatrix M * diagInvSqrtMatrix M_hat
  have hSu : Sᵀ *ᵥ c = fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i := by
    ext i
    simp [S, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, div_eq_mul_inv]
  rw [singlePatchPrecond_def]
  change dotProduct c ((S * M_hat * Sᵀ) *ᵥ c) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.transpose_transpose S, Matrix.vecMul_transpose, Matrix.transpose_transpose, hSu]

/-- Positive definiteness of $\boldsymbol{\mathcal{M}}$ when $\widehat{\mathbf{M}}$ and
$\mathbf{M}$ are positive definite (`Explicitrev4.tex`, Section 5.6). -/
theorem posDef_singlePatchPrecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M_hat M : Matrix ι ι ℝ} (hM_hat : M_hat.PosDef) (hM : M.PosDef) :
    (singlePatchPrecond M_hat M).PosDef := by
  let S := diagSqrtMatrix M * diagInvSqrtMatrix M_hat
  have hS_inj : Function.Injective Sᵀ.mulVec := by
    intro u v huv
    ext i
    have hi := congrFun huv i
    have hM_ii : 0 < M i i := posDef_diag_pos hM i
    have hMh_ii : 0 < M_hat i i := posDef_diag_pos hM_hat i
    simp only [S, diagSqrtMatrix, diagInvSqrtMatrix, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (mul_ne_zero (Real.sqrt_pos.mpr hM_ii).ne'
      (inv_ne_zero (Real.sqrt_pos.mpr hMh_ii).ne')) hi
  exact hM_hat.conjTranspose_mul_mul_same (B := Sᵀ) hS_inj

private lemma cfcSqrt_inv_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (y : ι → ℝ) :
    let c := (CFC.sqrt A)⁻¹ *ᵥ y
    dotProduct c (A *ᵥ c) = dotProduct y y := by
  intro c
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hcy : CFC.sqrt A *ᵥ c = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hAc : A *ᵥ c = CFC.sqrt A *ᵥ y := by
    conv_lhs => rw [← hsq]
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  calc dotProduct c (A *ᵥ c)
      = dotProduct c (CFC.sqrt A *ᵥ y) := by rw [hAc]
    _ = dotProduct (CFC.sqrt A *ᵥ c) y := by
          rw [Matrix.dotProduct_mulVec]
          conv_lhs => arg 1; rw [← htr]
          rw [Matrix.vecMul_transpose]
    _ = dotProduct y y := by rw [hcy]

/-- Positive definiteness of the symmetrically preconditioned mass matrix
$\boldsymbol{\mathcal{M}}^{-1/2} \mathbf{M} \boldsymbol{\mathcal{M}}^{-1/2}$ from a positive
lower quadratic-form equivalence bound `γ_min * (c ⬝ᵥ 𝓜 *ᵥ c) ≤ c ⬝ᵥ (M *ᵥ c)`. -/
theorem posDef_singlePatchPreconditionedMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M_cal M : Matrix ι ι ℝ} (hM_cal : M_cal.PosDef) (hM : M.PosDef)
    {γ_min : ℝ} (hγ : 0 < γ_min)
    (hlo : ∀ c : ι → ℝ, γ_min * dotProduct c (M_cal *ᵥ c) ≤ dotProduct c (M *ᵥ c)) :
    (singlePatchPreconditionedMass M_cal M).PosDef := by
  have htr : ((CFC.sqrt M_cal)⁻¹)ᵀ = (CFC.sqrt M_cal)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M_cal)).isHermitian.eq
  have hrew : singlePatchPreconditionedMass M_cal M =
      ((CFC.sqrt M_cal)⁻¹)ᵀ * M * (CFC.sqrt M_cal)⁻¹ := by
    rw [singlePatchPreconditionedMass_def, htr]
  rw [hrew]
  exact Matrix.posDef_transpose_mul_mul hM.isHermitian.isSymm hγ fun y ↦ by
    have h := hlo ((CFC.sqrt M_cal)⁻¹ *ᵥ y)
    rwa [cfcSqrt_inv_quadForm_eq hM_cal y] at h

/-- Spectral condition number bound $\kappa(\boldsymbol{\mathcal{M}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{M}}^{-1/2}) \le \gamma_{\max} / \gamma_{\min}$ from two-sided
quadratic-form equivalence `γ_min (cᵀ 𝓜 c) ≤ cᵀ M c ≤ γ_max (cᵀ 𝓜 c)`. -/
theorem spectralCond_singlePatchPreconditionedMass_le_of_bounds {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M_cal M : Matrix ι ι ℝ} (hM_cal : M_cal.PosDef) (hM : M.PosDef)
    {γ_min γ_max : ℝ} (hγ : 0 < γ_min)
    (hlo : ∀ c : ι → ℝ, γ_min * dotProduct c (M_cal *ᵥ c) ≤ dotProduct c (M *ᵥ c))
    (hhi : ∀ c : ι → ℝ, dotProduct c (M *ᵥ c) ≤ γ_max * dotProduct c (M_cal *ᵥ c)) :
    (posDef_singlePatchPreconditionedMass hM_cal hM hγ hlo).spectralCond ≤ γ_max / γ_min := by
  have htr : ((CFC.sqrt M_cal)⁻¹)ᵀ = (CFC.sqrt M_cal)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M_cal)).isHermitian.eq
  have hrew : singlePatchPreconditionedMass M_cal M =
      ((CFC.sqrt M_cal)⁻¹)ᵀ * M * (CFC.sqrt M_cal)⁻¹ := by
    rw [singlePatchPreconditionedMass_def, htr]
  have hbound := Matrix.spectralCond_transpose_mul_mul_le (R := (CFC.sqrt M_cal)⁻¹)
    hM.isHermitian.isSymm hγ
    (fun y ↦ by have h := hlo ((CFC.sqrt M_cal)⁻¹ *ᵥ y)
                rwa [cfcSqrt_inv_quadForm_eq hM_cal y] at h)
    (fun y ↦ by have h := hhi ((CFC.sqrt M_cal)⁻¹ *ᵥ y)
                rwa [cfcSqrt_inv_quadForm_eq hM_cal y] at h)
  simpa only [hrew] using hbound

/-- Uniform mesh-independent conditioning bound $\kappa(\boldsymbol{\mathcal{M}}^{-1/2}
\mathbf{M} \boldsymbol{\mathcal{M}}^{-1/2}) \le (M_{\max} \mu_{\max} / (\delta \mu_{\min}))^2$
under Jacobian regularity $\delta \le |\det(D\mathbf{F})| \le M_{\max}$ and B-spline Riesz
stability $\mu_{\min} \sum_i c_i^2 \widehat{\mathbf{M}}_{ii} \le c^\top \widehat{\mathbf{M}} c
\le \mu_{\max} \sum_i c_i^2 \widehat{\mathbf{M}}_{ii}$ (`Explicitrev4.tex`, Section 5.4). -/
theorem spectralCond_singlePatchPreconditionedMass_le_of_regular {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ}
    {δ M_max μ_min μ_max : ℝ} (hM_hat : (parametricMass B_hat).PosDef)
    (hδ : 0 < δ) (hμ_min : 0 < μ_min)
    (hreg : ∀ x ∈ parametricUnitCube d, δ ≤ |jacDet x| ∧ |jacDet x| ≤ M_max)
    (hriesz : ∀ c : ι → ℝ,
      μ_min * ∑ i, c i ^ 2 * parametricMass B_hat i i ≤ dotProduct c (parametricMass B_hat *ᵥ c) ∧
      dotProduct c (parametricMass B_hat *ᵥ c) ≤
        μ_max * ∑ i, c i ^ 2 * parametricMass B_hat i i)
    (hint0 : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x) (parametricUnitCube d))
    (hintJ : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet x|)
      (parametricUnitCube d)) :
    let M_hat := parametricMass B_hat
    let M := physicalMass B_hat jacDet
    let M_cal := singlePatchPrecond M_hat M
    ∃ hPrec : (singlePatchPreconditionedMass M_cal M).PosDef,
      hPrec.spectralCond ≤ (M_max * μ_max / (δ * μ_min)) ^ 2 := by
  intro M_hat M M_cal
  have hM : M.PosDef := posDef_physicalMass hM_hat hδ hreg hint0 hintJ
  have hM_cal : M_cal.PosDef := posDef_singlePatchPrecond hM_hat hM
  have hMh_pos : ∀ i : ι, 0 < M_hat i i := posDef_diag_pos hM_hat
  have hdiag : ∀ i : ι, δ * M_hat i i ≤ M i i ∧ M i i ≤ M_max * M_hat i i := by
    intro i
    have h := quadForm_physicalMass_sandwich hreg hint0 hintJ (Pi.single i 1)
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h
    exact h
  have hMmax_pos : 0 < M_max := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact pos_of_mul_pos_left
      (lt_of_lt_of_le (mul_pos hδ (hMh_pos i₀)) ((hdiag i₀).1.trans (hdiag i₀).2))
      (hMh_pos i₀).le
  have hμmax_pos : 0 < μ_max := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hpos := hM_hat.dotProduct_mulVec_pos (x := Pi.single i₀ (1 : ℝ))
      (fun h0 ↦ by have := congrFun h0 i₀; simp at this)
    have hle := (hriesz (Pi.single i₀ 1)).2
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, ite_pow, one_pow,
      zero_pow two_ne_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at hpos hle
    exact pos_of_mul_pos_left (lt_of_lt_of_le hpos hle) (hMh_pos i₀).le
  have hquad_cal : ∀ c : ι → ℝ,
      dotProduct c (M_cal *ᵥ c) =
        dotProduct (fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i)
          (M_hat *ᵥ fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) :=
    dotProduct_mulVec_singlePatchPrecond M_hat M
  have hdiag_sum_cal : ∀ c : ι → ℝ,
      δ * ∑ i, c i ^ 2 * M_hat i i ≤ ∑ i, (Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) ^ 2 *
        M_hat i i ∧
      ∑ i, (Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) ^ 2 * M_hat i i ≤
        M_max * ∑ i, c i ^ 2 * M_hat i i := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
    · have hM_pos : 0 < M i i := lt_of_lt_of_le (mul_pos hδ (hMh_pos i)) (hdiag i).1
      have hsq : (Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) ^ 2 * M_hat i i =
          M i i * c i ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hM_pos.le, Real.sq_sqrt (hMh_pos i).le]
        field_simp [(hMh_pos i).ne']
      rw [hsq]
      nlinarith [(hdiag i).1, sq_nonneg (c i)]
    · have hM_pos : 0 < M i i := lt_of_lt_of_le (mul_pos hδ (hMh_pos i)) (hdiag i).1
      have hsq : (Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) ^ 2 * M_hat i i =
          M i i * c i ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hM_pos.le, Real.sq_sqrt (hMh_pos i).le]
        field_simp [(hMh_pos i).ne']
      rw [hsq]
      nlinarith [(hdiag i).2, sq_nonneg (c i)]
  have hlo : ∀ c : ι → ℝ,
      (δ * μ_min / (M_max * μ_max)) * dotProduct c (M_cal *ᵥ c) ≤ dotProduct c (M *ᵥ c) := by
    intro c
    have h1 : dotProduct c (M_cal *ᵥ c) ≤ M_max * μ_max * ∑ i, c i ^ 2 * M_hat i i := by
      rw [hquad_cal c]
      calc dotProduct (fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i)
              (M_hat *ᵥ fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i)
          ≤ μ_max * ∑ i, (Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) ^ 2 * M_hat i i :=
            (hriesz _).2
        _ ≤ μ_max * (M_max * ∑ i, c i ^ 2 * M_hat i i) :=
            mul_le_mul_of_nonneg_left (hdiag_sum_cal c).2 hμmax_pos.le
        _ = M_max * μ_max * ∑ i, c i ^ 2 * M_hat i i := by ring
    have h2 : δ * μ_min * ∑ i, c i ^ 2 * M_hat i i ≤ dotProduct c (M *ᵥ c) := by
      calc δ * μ_min * ∑ i, c i ^ 2 * M_hat i i
          = δ * (μ_min * ∑ i, c i ^ 2 * M_hat i i) := by ring
        _ ≤ δ * dotProduct c (M_hat *ᵥ c) := mul_le_mul_of_nonneg_left (hriesz c).1 hδ.le
        _ ≤ dotProduct c (M *ᵥ c) := (quadForm_physicalMass_sandwich hreg hint0 hintJ c).1
    have hpos_den : 0 < M_max * μ_max := mul_pos hMmax_pos hμmax_pos
    calc (δ * μ_min / (M_max * μ_max)) * dotProduct c (M_cal *ᵥ c)
        ≤ (δ * μ_min / (M_max * μ_max)) * (M_max * μ_max * ∑ i, c i ^ 2 * M_hat i i) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ * μ_min * ∑ i, c i ^ 2 * M_hat i i := by field_simp [hpos_den.ne']
      _ ≤ dotProduct c (M *ᵥ c) := h2
  have hhi : ∀ c : ι → ℝ,
      dotProduct c (M *ᵥ c) ≤ (M_max * μ_max / (δ * μ_min)) * dotProduct c (M_cal *ᵥ c) := by
    intro c
    have h1 : dotProduct c (M *ᵥ c) ≤ M_max * μ_max * ∑ i, c i ^ 2 * M_hat i i := by
      calc dotProduct c (M *ᵥ c)
          ≤ M_max * dotProduct c (M_hat *ᵥ c) :=
            (quadForm_physicalMass_sandwich hreg hint0 hintJ c).2
        _ ≤ M_max * (μ_max * ∑ i, c i ^ 2 * M_hat i i) :=
            mul_le_mul_of_nonneg_left (hriesz c).2 hMmax_pos.le
        _ = M_max * μ_max * ∑ i, c i ^ 2 * M_hat i i := by ring
    have h2 : δ * μ_min * ∑ i, c i ^ 2 * M_hat i i ≤ dotProduct c (M_cal *ᵥ c) := by
      rw [hquad_cal c]
      calc δ * μ_min * ∑ i, c i ^ 2 * M_hat i i
          = μ_min * (δ * ∑ i, c i ^ 2 * M_hat i i) := by ring
        _ ≤ μ_min * ∑ i, (Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) ^ 2 * M_hat i i :=
            mul_le_mul_of_nonneg_left (hdiag_sum_cal c).1 hμ_min.le
        _ ≤ dotProduct (fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i)
              (M_hat *ᵥ fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i) * c i) :=
            (hriesz _).1
    have hpos_den : 0 < δ * μ_min := mul_pos hδ hμ_min
    calc dotProduct c (M *ᵥ c)
        ≤ M_max * μ_max * ∑ i, c i ^ 2 * M_hat i i := h1
      _ = (M_max * μ_max / (δ * μ_min)) * (δ * μ_min * ∑ i, c i ^ 2 * M_hat i i) := by
          field_simp [hpos_den.ne']
      _ ≤ (M_max * μ_max / (δ * μ_min)) * dotProduct c (M_cal *ᵥ c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hγ_pos : 0 < δ * μ_min / (M_max * μ_max) := by positivity
  refine ⟨posDef_singlePatchPreconditionedMass hM_cal hM hγ_pos hlo, ?_⟩
  refine (spectralCond_singlePatchPreconditionedMass_le_of_bounds hM_cal hM hγ_pos hlo hhi).trans_eq
    ?_
  field_simp [hδ.ne', hμ_min.ne', hMmax_pos.ne', hμmax_pos.ne']

/-- **Asymptotic exactness condition-number bound** (`Explicitrev4.tex`, Eq. (49)):
if $(1 - \varepsilon)(c^\top \boldsymbol{\mathcal{M}} c) \le c^\top \mathbf{M} c \le
(1 + \varepsilon)(c^\top \boldsymbol{\mathcal{M}} c)$ with $\varepsilon \in (0, 1)$, then
$\kappa(\boldsymbol{\mathcal{M}}^{-1/2} \mathbf{M} \boldsymbol{\mathcal{M}}^{-1/2}) \le
\frac{1 + \varepsilon}{1 - \varepsilon}$. -/
theorem spectralCond_singlePatchPreconditionedMass_le_of_eps {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M_cal M : Matrix ι ι ℝ} (hM_cal : M_cal.PosDef) (hM : M.PosDef)
    {ε : ℝ} (hε1 : ε < 1)
    (hsandwich : ∀ c : ι → ℝ,
      (1 - ε) * dotProduct c (M_cal *ᵥ c) ≤ dotProduct c (M *ᵥ c) ∧
      dotProduct c (M *ᵥ c) ≤ (1 + ε) * dotProduct c (M_cal *ᵥ c)) :
    ∃ hPrec : (singlePatchPreconditionedMass M_cal M).PosDef,
      hPrec.spectralCond ≤ (1 + ε) / (1 - ε) := by
  have hγ : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨posDef_singlePatchPreconditionedMass hM_cal hM hγ fun c ↦ (hsandwich c).1, ?_⟩
  exact spectralCond_singlePatchPreconditionedMass_le_of_bounds hM_cal hM hγ
    (fun c ↦ (hsandwich c).1) (fun c ↦ (hsandwich c).2)

/-- **Asymptotic exactness limit** (`Explicitrev4.tex`, Eq. (49)):
as the relative quadratic-form error $\varepsilon \to 0^+$, the condition number bound
$(1 + \varepsilon) / (1 - \varepsilon)$ converges to $1$. -/
theorem tendsto_singlePatchPrecond_cond_one :
    Tendsto (fun ε : ℝ ↦ (1 + ε) / (1 - ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) / (1 - ε)) (nhds 0) (nhds ((1 + (0 : ℝ)) / (1 - 0))) :=
    ((continuous_const.add continuous_id).tendsto 0).div
      ((continuous_const.sub continuous_id).tendsto 0) (by norm_num)
  norm_num at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- **End-to-end asymptotic exactness limit** (`Explicitrev4.tex`, Eq. (49)):
whenever the relative quadratic-form approximation error $\eta(h) \in [0, 1)$ satisfies
$\eta(h) \to 0$ as $h \to 0^+$, the spectral condition number
$\kappa(\boldsymbol{\mathcal{M}}(h)^{-1/2} \mathbf{M}(h) \boldsymbol{\mathcal{M}}(h)^{-1/2})$
converges to $1$ as $h \to 0^+$ by the squeeze theorem
$1 \le \kappa \le \frac{1 + \eta(h)}{1 - \eta(h)}$. -/
theorem tendsto_singlePatchPrecond_cond_one_of_meshSize {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (M_cal M : ℝ → Matrix ι ι ℝ) (η : ℝ → ℝ)
    (hη_lim : Tendsto η (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hη_bounds : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), 0 ≤ η h ∧ η h < 1)
    (hM_cal : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (M_cal h).PosDef)
    (hM : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (M h).PosDef)
    (hsandwich : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ c : ι → ℝ,
      (1 - η h) * dotProduct c (M_cal h *ᵥ c) ≤ dotProduct c (M h *ᵥ c) ∧
      dotProduct c (M h *ᵥ c) ≤ (1 + η h) * dotProduct c (M_cal h *ᵥ c)) :
    Tendsto
      (fun h : ℝ ↦
        @dite ℝ ((singlePatchPreconditionedMass (M_cal h) (M h)).PosDef)
          (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_lo : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      (1 : ℝ) ≤
        @dite ℝ ((singlePatchPreconditionedMass (M_cal h) (M h)).PosDef)
          (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1) := by
    filter_upwards [hη_bounds, hM_cal, hM, hsandwich] with h hη hMc hMh hs
    obtain ⟨hPrec, _⟩ :=
      spectralCond_singlePatchPreconditionedMass_le_of_eps hMc hMh hη.2 hs
    simp only [hPrec, ↓reduceDIte]
    exact hPrec.one_le_spectralCond
  have h_hi : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      (@dite ℝ ((singlePatchPreconditionedMass (M_cal h) (M h)).PosDef)
        (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1)) ≤
          (1 + η h) / (1 - η h) := by
    filter_upwards [hη_bounds, hM_cal, hM, hsandwich] with h hη hMc hMh hs
    obtain ⟨hPrec, hcond⟩ :=
      spectralCond_singlePatchPreconditionedMass_le_of_eps hMc hMh hη.2 hs
    simp only [hPrec, ↓reduceDIte]
    exact hcond
  have h_upper :
      Tendsto (fun h : ℝ ↦ (1 + η h) / (1 - η h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlim :
        Tendsto (fun h : ℝ ↦ (1 + η h) / (1 - η h)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 + (0 : ℝ)) / (1 - 0))) :=
      (tendsto_const_nhds.add hη_lim).div
        (tendsto_const_nhds.sub hη_lim) (by norm_num)
    norm_num at hlim
    exact hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper h_lo h_hi

/-- Local Jacobian determinant oscillation bound on each basis function support implies the
two-sided quadratic-form sandwich $(1 - \varepsilon(\eta)) \boldsymbol{\mathcal{M}} \preceq
\mathbf{M} \preceq (1 + \varepsilon(\eta)) \boldsymbol{\mathcal{M}}$ with
$\varepsilon(\eta) = 2 \sqrt{C_{\mathrm{int}} / \mu_{\min}} (\sqrt{(1 + \eta)/(1 - \eta)} - 1)
\to 0$ as $\eta \to 0^+$ (`Explicitrev4.tex`, Eq. (49)). -/
theorem quadForm_sandwich_of_jacDet_oscillation {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ} {j_ref : ι → ℝ}
    {η μ_min C_int : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hj : ∀ i, 0 < j_ref i)
    (hμ : 0 < μ_min) (hC : 0 < C_int)
    (hB_nonneg : ∀ i x, 0 ≤ B_hat i x)
    (hB_sum : ∀ x ∈ parametricUnitCube d, ∑ i, B_hat i x ≤ 1)
    (hosc : ∀ i, ∀ x ∈ parametricUnitCube d, B_hat i x ≠ 0 →
      (1 - η) * j_ref i ≤ |jacDet x| ∧ |jacDet x| ≤ (1 + η) * j_ref i)
    (hriesz : ∀ u : ι → ℝ,
      μ_min * ∑ i, u i ^ 2 * parametricMass B_hat i i ≤ dotProduct u (parametricMass B_hat *ᵥ u))
    (hint_le : ∀ i : ι,
      ∫ x in parametricUnitCube d, B_hat i x ≤ C_int * parametricMass B_hat i i)
    (hM_hat : (parametricMass B_hat).PosDef)
    (hint0 : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x) (parametricUnitCube d))
    (hint1 : ∀ i, IntegrableOn (fun x ↦ B_hat i x) (parametricUnitCube d))
    (hintJ : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet x|)
      (parametricUnitCube d)) :
    let M_hat := parametricMass B_hat
    let M := physicalMass B_hat jacDet
    let M_cal := singlePatchPrecond M_hat M
    let α := Real.sqrt (C_int / μ_min) * (Real.sqrt ((1 + η) / (1 - η)) - 1)
    let eps := 2 * α + α ^ 2
    ∀ c : ι → ℝ,
      (1 - eps) * dotProduct c (M_cal *ᵥ c) ≤ dotProduct c (M *ᵥ c) ∧
      dotProduct c (M *ᵥ c) ≤ (1 + eps) * dotProduct c (M_cal *ᵥ c) := by
  intro M_hat M M_cal α eps c
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hMh_pos : ∀ i : ι, 0 < M_hat i i := posDef_diag_pos hM_hat
  have hdiag_osc : ∀ i : ι,
      (1 - η) * j_ref i * M_hat i i ≤ M i i ∧ M i i ≤ (1 + η) * j_ref i * M_hat i i := by
    intro i
    simp only [M, M_hat, physicalMass_apply, parametricMass_apply]
    rw [← integral_const_mul, ← integral_const_mul]
    refine ⟨setIntegral_mono_on ((hint0 i i).const_mul ((1 - η) * j_ref i)) (hintJ i i)
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_,
      setIntegral_mono_on (hintJ i i) ((hint0 i i).const_mul ((1 + η) * j_ref i))
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_⟩
    · by_cases hBi : B_hat i x = 0
      · simp [hBi]
      · rw [mul_comm ((1 - η) * j_ref i)]
        exact mul_le_mul_of_nonneg_left (hosc i x hx hBi).1
          (mul_nonneg (hB_nonneg i x) (hB_nonneg i x))
    · by_cases hBi : B_hat i x = 0
      · simp [hBi]
      · rw [mul_comm ((1 + η) * j_ref i)]
        exact mul_le_mul_of_nonneg_left (hosc i x hx hBi).2
          (mul_nonneg (hB_nonneg i x) (hB_nonneg i x))
  let d_scale : ι → ℝ := fun i ↦ Real.sqrt (M i i) / Real.sqrt (M_hat i i)
  have hd_pos : ∀ i : ι, 0 < d_scale i := fun i ↦ by
    have hMi : 0 < M i i :=
      lt_of_lt_of_le (mul_pos (mul_pos h1m (hj i)) (hMh_pos i)) (hdiag_osc i).1
    exact div_pos (Real.sqrt_pos.mpr hMi) (Real.sqrt_pos.mpr (hMh_pos i))
  let ρ : ℝ := Real.sqrt ((1 + η) / (1 - η)) - 1
  have hρ_nonneg : 0 ≤ ρ := by
    have hge1 : 1 ≤ (1 + η) / (1 - η) := (one_le_div h1m).mpr (by linarith)
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr hge1)
  have hratio_err : ∀ i : ι, ∀ x ∈ parametricUnitCube d, B_hat i x ≠ 0 →
      |Real.sqrt |jacDet x| / d_scale i - 1| ≤ ρ := by
    intro i x hx hBi
    have hMi : 0 < M i i :=
      lt_of_lt_of_le (mul_pos (mul_pos h1m (hj i)) (hMh_pos i)) (hdiag_osc i).1
    have hd_sq : d_scale i ^ 2 = M i i / M_hat i i := by
      simp only [d_scale, div_pow, Real.sq_sqrt hMi.le, Real.sq_sqrt (hMh_pos i).le]
    have hq_lo : (1 - η) / (1 + η) ≤ (Real.sqrt |jacDet x| / d_scale i) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (abs_nonneg _), hd_sq, div_div_eq_mul_div, le_div_iff₀ hMi]
      have h1 : (1 - η) / (1 + η) * M i i ≤ (1 - η) * j_ref i * M_hat i i := by
        calc (1 - η) / (1 + η) * M i i
            ≤ (1 - η) / (1 + η) * ((1 + η) * j_ref i * M_hat i i) :=
              mul_le_mul_of_nonneg_left (hdiag_osc i).2 (by positivity)
          _ = (1 - η) * j_ref i * M_hat i i := by field_simp [h1p.ne']
      exact h1.trans (mul_le_mul_of_nonneg_right (hosc i x hx hBi).1 (hMh_pos i).le)
    have hq_hi : (Real.sqrt |jacDet x| / d_scale i) ^ 2 ≤ (1 + η) / (1 - η) := by
      rw [div_pow, Real.sq_sqrt (abs_nonneg _), hd_sq, div_div_eq_mul_div, div_le_iff₀ hMi]
      have h1 : (1 + η) * j_ref i * M_hat i i ≤ (1 + η) / (1 - η) * M i i := by
        calc (1 + η) * j_ref i * M_hat i i
            = (1 + η) / (1 - η) * ((1 - η) * j_ref i * M_hat i i) := by field_simp [h1m.ne']
          _ ≤ (1 + η) / (1 - η) * M i i :=
              mul_le_mul_of_nonneg_left (hdiag_osc i).1 (by positivity)
      exact (mul_le_mul_of_nonneg_right (hosc i x hx hBi).2 (hMh_pos i).le).trans h1
    have hq_nonneg : 0 ≤ Real.sqrt |jacDet x| / d_scale i :=
      div_nonneg (Real.sqrt_nonneg _) (hd_pos i).le
    have hq_le : Real.sqrt |jacDet x| / d_scale i ≤ Real.sqrt ((1 + η) / (1 - η)) := by
      rw [← Real.sqrt_sq hq_nonneg]
      exact Real.sqrt_le_sqrt hq_hi
    have hq_ge : Real.sqrt ((1 - η) / (1 + η)) ≤ Real.sqrt |jacDet x| / d_scale i := by
      rw [← Real.sqrt_sq hq_nonneg]
      exact Real.sqrt_le_sqrt hq_lo
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have hinv : Real.sqrt ((1 - η) / (1 + η)) * Real.sqrt ((1 + η) / (1 - η)) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ h1p.ne', div_self h1m.ne',
        Real.sqrt_one]
    have hsqrt_ge : 1 ≤ Real.sqrt ((1 + η) / (1 - η)) :=
      Real.one_le_sqrt.mpr ((one_le_div h1m).mpr (by linarith))
    nlinarith
  let u : ι → ℝ := fun i ↦ d_scale i * c i
  let v : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i, u i * B_hat i x
  let w : (Fin d → ℝ) → ℝ :=
    fun x ↦ ∑ i, u i * (Real.sqrt |jacDet x| / d_scale i - 1) * B_hat i x
  have hcal_eq : dotProduct c (M_cal *ᵥ c) = ∫ x in parametricUnitCube d, v x ^ 2 := by
    rw [dotProduct_mulVec_singlePatchPrecond M_hat M c, integral_quadForm_parametricMass hint0 u]
  have hphys_eq : dotProduct c (M *ᵥ c) = ∫ x in parametricUnitCube d, (v x + w x) ^ 2 := by
    rw [integral_quadForm_physicalMass hintJ c]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x _ ↦ ?_
    have hsum : v x + w x = ∑ i, c i * B_hat i x * Real.sqrt |jacDet x| := by
      simp only [v, w, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd_ne : d_scale i ≠ 0 := (hd_pos i).ne'
      simp only [u]
      field_simp [hd_ne]
      ring
    rw [hsum, ← Finset.sum_mul, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hw_point : ∀ x ∈ parametricUnitCube d, w x ^ 2 ≤ ρ ^ 2 * ∑ i, u i ^ 2 * B_hat i x := by
    intro x hx
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ Real.sqrt (B_hat i x))
      (fun i ↦ u i * (Real.sqrt |jacDet x| / d_scale i - 1) * Real.sqrt (B_hat i x))
    have hrew : ∑ i, Real.sqrt (B_hat i x) *
        (u i * (Real.sqrt |jacDet x| / d_scale i - 1) * Real.sqrt (B_hat i x)) = w x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc Real.sqrt (B_hat i x) *
              (u i * (Real.sqrt |jacDet x| / d_scale i - 1) * Real.sqrt (B_hat i x))
          = u i * (Real.sqrt |jacDet x| / d_scale i - 1) *
              (Real.sqrt (B_hat i x) * Real.sqrt (B_hat i x)) := by ring
        _ = u i * (Real.sqrt |jacDet x| / d_scale i - 1) * B_hat i x := by
              rw [Real.mul_self_sqrt (hB_nonneg i x)]
    rw [hrew] at hcs
    have hsum1 : ∑ i, Real.sqrt (B_hat i x) ^ 2 ≤ 1 := by
      simpa [Real.sq_sqrt (hB_nonneg _ x)] using hB_sum x hx
    have hsum2 : ∑ i, (u i * (Real.sqrt |jacDet x| / d_scale i - 1) *
        Real.sqrt (B_hat i x)) ^ 2 ≤ ρ ^ 2 * ∑ i, u i ^ 2 * B_hat i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hBi : B_hat i x = 0
      · simp [hBi]
      · have herr : (Real.sqrt |jacDet x| / d_scale i - 1) ^ 2 ≤ ρ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hratio_err i x hx hBi) 2
        calc (u i * (Real.sqrt |jacDet x| / d_scale i - 1) * Real.sqrt (B_hat i x)) ^ 2
            = (Real.sqrt |jacDet x| / d_scale i - 1) ^ 2 * (u i ^ 2 * B_hat i x) := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (hB_nonneg i x)]; ring
          _ ≤ ρ ^ 2 * (u i ^ 2 * B_hat i x) :=
                mul_le_mul_of_nonneg_right herr (mul_nonneg (sq_nonneg _) (hB_nonneg i x))
    calc w x ^ 2
        ≤ (∑ i, Real.sqrt (B_hat i x) ^ 2) *
            ∑ i, (u i * (Real.sqrt |jacDet x| / d_scale i - 1) * Real.sqrt (B_hat i x)) ^ 2 := hcs
      _ ≤ 1 * (ρ ^ 2 * ∑ i, u i ^ 2 * B_hat i x) :=
            mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      _ = ρ ^ 2 * ∑ i, u i ^ 2 * B_hat i x := one_mul _
  have hv_int : IntegrableOn (fun x ↦ v x ^ 2) (parametricUnitCube d) := by
    have hrew : (fun x ↦ v x ^ 2) = fun x ↦ ∑ i, ∑ j, (u i * u j) * (B_hat i x * B_hat j x) := by
      ext x; simp only [v, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦ (hint0 i j).const_mul (u i * u j)
  have hvw_sq_int : IntegrableOn (fun x ↦ (v x + w x) ^ 2) (parametricUnitCube d) := by
    have hrew : (fun x ↦ (v x + w x) ^ 2) =
        fun x ↦ ∑ i, ∑ j, (c i * c j) * (B_hat i x * B_hat j x * |jacDet x|) := by
      ext x
      have hsum : v x + w x = ∑ i, c i * B_hat i x * Real.sqrt |jacDet x| := by
        simp only [v, w, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd_ne : d_scale i ≠ 0 := (hd_pos i).ne'
        simp only [u]; field_simp [hd_ne]; ring
      rw [hsum, ← Finset.sum_mul, mul_pow, Real.sq_sqrt (abs_nonneg _), sq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦ (hintJ i j).const_mul (c i * c j)
  have hlin_int : IntegrableOn (fun x ↦ ∑ i, u i ^ 2 * B_hat i x) (parametricUnitCube d) :=
    integrableOn_finset_sum _ fun i _ ↦ (hint1 i).const_mul (u i ^ 2)
  have hw_sq_int : IntegrableOn (fun x ↦ w x ^ 2) (parametricUnitCube d) := by
    have hrew : (fun x ↦ w x ^ 2) = fun x ↦ (v x + w x) ^ 2 - v x ^ 2 -
        2 * (∑ i, ∑ j, u i * (u j * (Real.sqrt |jacDet x| / d_scale j - 1)) *
          (B_hat i x * B_hat j x)) := by
      ext x
      have hcross : v x * w x =
          ∑ i, ∑ j, u i * (u j * (Real.sqrt |jacDet x| / d_scale j - 1)) *
            (B_hat i x * B_hat j x) := by
        simp only [v, w]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hrew]
    refine (hvw_sq_int.sub hv_int).sub ((integrableOn_finset_sum _ fun i _ ↦
      integrableOn_finset_sum _ fun j _ ↦ ?_).const_mul 2)
    have hsplit : (fun x ↦ u i * (u j * (Real.sqrt |jacDet x| / d_scale j - 1)) *
        (B_hat i x * B_hat j x)) = fun x ↦
        (u i * u j / d_scale j) * (B_hat i x * B_hat j x * Real.sqrt |jacDet x|) -
          (u i * u j) * (B_hat i x * B_hat j x) := by
      ext x; ring
    rw [hsplit]
    refine IntegrableOn.sub ?_ ((hint0 i j).const_mul _)
    have hsqrt_bound : ∀ x ∈ parametricUnitCube d,
        ‖B_hat i x * B_hat j x * Real.sqrt |jacDet x|‖ ≤
          (1 + Real.sqrt ((1 + η) / (1 - η)) * (d_scale j)) * (B_hat i x * B_hat j x) := by
      intro x hx
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hB_nonneg i x) (hB_nonneg j x))
        (Real.sqrt_nonneg _))]
      by_cases hBj : B_hat j x = 0
      · simp [hBj]
      · have herr := (abs_le.mp (hratio_err j x hx hBj)).2
        have hsq_le : Real.sqrt |jacDet x| ≤ (1 + ρ) * d_scale j := by
          have h1 : Real.sqrt |jacDet x| / d_scale j ≤ 1 + ρ := by linarith
          calc Real.sqrt |jacDet x|
              = (Real.sqrt |jacDet x| / d_scale j) * d_scale j :=
                (div_mul_cancel₀ _ (hd_pos j).ne').symm
            _ ≤ (1 + ρ) * d_scale j := mul_le_mul_of_nonneg_right h1 (hd_pos j).le
        have h1ρ : 1 + ρ = Real.sqrt ((1 + η) / (1 - η)) := by simp [ρ]
        rw [h1ρ] at hsq_le
        have hnonneg : 0 ≤ B_hat i x * B_hat j x := mul_nonneg (hB_nonneg i x) (hB_nonneg j x)
        nlinarith [mul_nonneg (Real.sqrt_nonneg ((1 + η) / (1 - η))) (hd_pos j).le]
    have hint_sqrt : IntegrableOn (fun x ↦ B_hat i x * B_hat j x * Real.sqrt |jacDet x|)
        (parametricUnitCube d) := by
      refine ((hint0 i j).const_mul (1 + Real.sqrt ((1 + η) / (1 - η)) * d_scale j)).mono'
        ?_ (ae_restrict_of_forall_mem
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hsqrt_bound)
      refine (Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hint0 i j).aestronglyMeasurable.mul (hintJ i j).aestronglyMeasurable)).congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnonneg : 0 ≤ B_hat i x * B_hat j x := mul_nonneg (hB_nonneg i x) (hB_nonneg j x)
      calc Real.sqrt ((B_hat i x * B_hat j x) * (B_hat i x * B_hat j x * |jacDet x|))
          = Real.sqrt ((B_hat i x * B_hat j x) * (B_hat i x * B_hat j x)) *
              Real.sqrt |jacDet x| := by
            rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hnonneg hnonneg)]
        _ = B_hat i x * B_hat j x * Real.sqrt |jacDet x| := by
            rw [Real.sqrt_mul_self hnonneg]
    exact hint_sqrt.const_mul _
  have hw_int_bound : ∫ x in parametricUnitCube d, w x ^ 2 ≤
      (C_int / μ_min) * ρ ^ 2 * ∫ x in parametricUnitCube d, v x ^ 2 := by
    calc ∫ x in parametricUnitCube d, w x ^ 2
        ≤ ∫ x in parametricUnitCube d, ρ ^ 2 * ∑ i, u i ^ 2 * B_hat i x :=
          setIntegral_mono_on hw_sq_int (hlin_int.const_mul (ρ ^ 2))
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hw_point
      _ = ρ ^ 2 * ∑ i, u i ^ 2 * ∫ x in parametricUnitCube d, B_hat i x := by
          rw [integral_const_mul, setIntegral_finset_sum _ fun i _ ↦ (hint1 i).const_mul _]
          simp [integral_const_mul]
      _ ≤ ρ ^ 2 * ∑ i, u i ^ 2 * (C_int * M_hat i i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg ρ)
          exact mul_le_mul_of_nonneg_left (hint_le i) (sq_nonneg _)
      _ = (C_int / μ_min) * ρ ^ 2 * (μ_min * ∑ i, u i ^ 2 * M_hat i i) := by
          have : ∑ i, u i ^ 2 * (C_int * M_hat i i) = C_int * ∑ i, u i ^ 2 * M_hat i i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [this]; field_simp [hμ.ne']
      _ ≤ (C_int / μ_min) * ρ ^ 2 * ∫ x in parametricUnitCube d, v x ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hu_riesz := hriesz u
          rw [integral_quadForm_parametricMass hint0 u] at hu_riesz
          exact hu_riesz
  rw [hcal_eq, hphys_eq]
  have hα_nonneg : 0 ≤ α := mul_nonneg (Real.sqrt_nonneg _) hρ_nonneg
  have hα_sq : α ^ 2 = (C_int / μ_min) * ρ ^ 2 := by
    simp only [α, ρ, mul_pow, Real.sq_sqrt (div_nonneg hC.le hμ.le)]
  by_cases hα0 : α = 0
  · have hw0 : ∫ x in parametricUnitCube d, w x ^ 2 = 0 := by
      refine le_antisymm ?_
        (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
          fun _ _ ↦ sq_nonneg _)
      have h0 : (C_int / μ_min) * ρ ^ 2 = 0 := by rw [← hα_sq, hα0, zero_pow two_ne_zero]
      rwa [h0, zero_mul] at hw_int_bound
    have hw_ae : ∀ᵐ x ∂volume.restrict (parametricUnitCube d), w x = 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg (w x)) hw_sq_int).mp hw0
      filter_upwards [h0] with x hx
      exact sq_eq_zero_iff.mp hx
    have heq_int : ∫ x in parametricUnitCube d, (v x + w x) ^ 2 =
        ∫ x in parametricUnitCube d, v x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hw_ae] with x hx
      simp [hx]
    have heps0 : eps = 0 := by simp [eps, hα0]
    rw [heps0, heq_int]
    refine ⟨le_of_eq (by ring), le_of_eq (by ring)⟩
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
    have hpt_lo : ∀ x ∈ parametricUnitCube d,
        (1 - α) * v x ^ 2 - α⁻¹ * w x ^ 2 ≤ (v x + w x) ^ 2 := fun x _ ↦ by
      have hsq : 0 ≤ (Real.sqrt α * v x + (Real.sqrt α)⁻¹ * w x) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_nonneg
      have h2 : (Real.sqrt α)⁻¹ ^ 2 = α⁻¹ := by rw [inv_pow, h1]
      have h3 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne'
      have hexp : (Real.sqrt α * v x + (Real.sqrt α)⁻¹ * w x) ^ 2 =
          α * v x ^ 2 + 2 * v x * w x + α⁻¹ * w x ^ 2 := by
        calc (Real.sqrt α * v x + (Real.sqrt α)⁻¹ * w x) ^ 2
            = Real.sqrt α ^ 2 * v x ^ 2 + 2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * v x * w x +
                (Real.sqrt α)⁻¹ ^ 2 * w x ^ 2 := by ring
          _ = α * v x ^ 2 + 2 * v x * w x + α⁻¹ * w x ^ 2 := by rw [h1, h2, h3]; ring
      linarith [sq_nonneg (w x)]
    have hpt_hi : ∀ x ∈ parametricUnitCube d,
        (v x + w x) ^ 2 ≤ (1 + α) * v x ^ 2 + (1 + α⁻¹) * w x ^ 2 := fun x _ ↦ by
      have hsq : 0 ≤ (Real.sqrt α * v x - (Real.sqrt α)⁻¹ * w x) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_nonneg
      have h2 : (Real.sqrt α)⁻¹ ^ 2 = α⁻¹ := by rw [inv_pow, h1]
      have h3 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne'
      have hexp : (Real.sqrt α * v x - (Real.sqrt α)⁻¹ * w x) ^ 2 =
          α * v x ^ 2 - 2 * v x * w x + α⁻¹ * w x ^ 2 := by
        calc (Real.sqrt α * v x - (Real.sqrt α)⁻¹ * w x) ^ 2
            = Real.sqrt α ^ 2 * v x ^ 2 - 2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * v x * w x +
                (Real.sqrt α)⁻¹ ^ 2 * w x ^ 2 := by ring
          _ = α * v x ^ 2 - 2 * v x * w x + α⁻¹ * w x ^ 2 := by rw [h1, h2, h3]; ring
      linarith
    have hint_lo_int : IntegrableOn (fun x ↦ (1 - α) * v x ^ 2 - α⁻¹ * w x ^ 2)
        (parametricUnitCube d) :=
      (hv_int.const_mul (1 - α)).sub (hw_sq_int.const_mul α⁻¹)
    have hint_hi_int : IntegrableOn (fun x ↦ (1 + α) * v x ^ 2 + (1 + α⁻¹) * w x ^ 2)
        (parametricUnitCube d) :=
      (hv_int.const_mul (1 + α)).add (hw_sq_int.const_mul (1 + α⁻¹))
    have hint_lo := setIntegral_mono_on hint_lo_int hvw_sq_int
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hpt_lo
    have hint_hi := setIntegral_mono_on hvw_sq_int hint_hi_int
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hpt_hi
    rw [integral_sub (hv_int.const_mul _) (hw_sq_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint_lo
    rw [integral_add (hv_int.const_mul _) (hw_sq_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint_hi
    have hw_bound' : ∫ x in parametricUnitCube d, w x ^ 2 ≤
        α ^ 2 * ∫ x in parametricUnitCube d, v x ^ 2 := by
      rwa [← hα_sq] at hw_int_bound
    have hw_scaled : α⁻¹ * ∫ x in parametricUnitCube d, w x ^ 2 ≤
        α * ∫ x in parametricUnitCube d, v x ^ 2 := by
      calc α⁻¹ * ∫ x in parametricUnitCube d, w x ^ 2
          ≤ α⁻¹ * (α ^ 2 * ∫ x in parametricUnitCube d, v x ^ 2) :=
            mul_le_mul_of_nonneg_left hw_bound' (inv_nonneg.mpr hα_nonneg)
        _ = α * ∫ x in parametricUnitCube d, v x ^ 2 := by field_simp [hα_pos.ne']
    have hv_nonneg : 0 ≤ ∫ x in parametricUnitCube d, v x ^ 2 :=
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ sq_nonneg _
    set Iv : ℝ := ∫ x in parametricUnitCube d, v x ^ 2
    set Iw : ℝ := ∫ x in parametricUnitCube d, w x ^ 2
    have hlo_final : (1 - eps) * Iv ≤ ∫ x in parametricUnitCube d, (v x + w x) ^ 2 := by
      have hsplit : (1 - eps) * Iv = (1 - α) * Iv - α * Iv - α ^ 2 * Iv := by
        dsimp only [eps]; ring
      nlinarith [sq_nonneg α]
    have hhi_final : ∫ x in parametricUnitCube d, (v x + w x) ^ 2 ≤ (1 + eps) * Iv := by
      have hsplit : (1 + eps) * Iv = (1 + α) * Iv + α ^ 2 * Iv + α * Iv := by
        dsimp only [eps]; ring
      linarith
    exact ⟨hlo_final, hhi_final⟩

/-- Non-vacuity witness: the diagonal scaling parametrization
$\mathbf{F}(\xi_1, \xi_2) = (2\xi_1, 3\xi_2)$ from $[0, 1]^2$ onto $[0, 2] \times [0, 3]$
forms a $C^1$ `SinglePatchGeometry 2` with constant Jacobian determinant
$\det(D\mathbf{F}(\boldsymbol{\xi})) = 6$ and satisfies `G.IsRegular 6`. -/
theorem exists_regular_singlePatchGeometry_witness :
    ∃ G : SinglePatchGeometry 2,
      (∀ ξ ∈ parametricUnitCube 2, DifferentiableAt ℝ G.toFun ξ) ∧
      (∀ ξ, G.jacDet ξ = 6) ∧
      G.IsRegular 6 := by
  let scale : Fin 2 → ℝ := ![2, 3]
  have hscale_pos : ∀ i : Fin 2, 0 < scale i := fun i ↦ by fin_cases i <;> norm_num [scale]
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ (scale i) • ContinuousLinearMap.proj i
  let G : SinglePatchGeometry 2 :=
    { closedDomain := Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (scale i)
      toFun := L
      bijOn := by
        refine ⟨fun ξ hξ i _ ↦ ?_, fun ξ₁ _ ξ₂ _ h ↦ ?_, fun y hy ↦ ?_⟩
        · simp only [L, ContinuousLinearMap.pi_apply, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          exact ⟨mul_nonneg (hscale_pos i).le (hξ i trivial).1,
            by nlinarith [(hξ i trivial).2, hscale_pos i]⟩
        · ext i
          have hi := congrFun h i
          simp only [L, ContinuousLinearMap.pi_apply, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul] at hi
          exact mul_left_cancel₀ (hscale_pos i).ne' hi
        · refine ⟨fun i ↦ (scale i)⁻¹ * y i, fun i _ ↦ ?_, ?_⟩
          · have hyi := hy i trivial
            refine ⟨mul_nonneg (inv_nonneg.mpr (hscale_pos i).le) hyi.1, ?_⟩
            rw [inv_mul_le_iff₀ (hscale_pos i)]
            linarith [hyi.2]
          · ext i
            simp only [L, ContinuousLinearMap.pi_apply, smul_apply,
              ContinuousLinearMap.proj_apply, smul_eq_mul]
            exact mul_inv_cancel_left₀ (hscale_pos i).ne' (y i)
      contDiffOn := L.contDiff.contDiffOn }
  have hdet : ∀ ξ, G.jacDet ξ = 6 := by
    intro ξ
    simp only [G, SinglePatchGeometry.jacDet_def, ContinuousLinearMap.fderiv]
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, L,
      ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, scale]
    norm_num
  refine ⟨G, fun ξ _ ↦ L.differentiableAt, hdet, ?_⟩
  rw [SinglePatchGeometry.isRegular_iff]
  exact ⟨by norm_num, fun ξ _ ↦ by rw [hdet ξ]⟩

end Papers.arxiv_2102_11536
