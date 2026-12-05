module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Local Stretching, Cauchy–Green Tensor, and Isotropic Set

Local directional stretching $\Lambda(x, y, \theta)$, the right Cauchy--Green strain tensor
$C(x, y) = [DF(x, y)]^\top DF(x, y)$, partial derivatives and quadratic stretching invariants
$\phi(x, y)$, $\psi(x, y)$, and $\frac{|\nabla u|^2 + |\nabla v|^2}{2}$, Frobenius norm and trace
identities (together with bridges to `Matrix.deformationMatrix`, `Matrix.rightCauchyGreen`,
and `Matrix.Norms.Frobenius`), and equivalent characterizations of the isotropic set
$I \subseteq \Omega$ and remaining set $\Omega_0 = \Omega \setminus I$.

## Main declarations

* `Papers.arxiv_2101_10387.localStretching`, `Papers.arxiv_2101_10387.localStretching_add_pi`,
  `Papers.arxiv_2101_10387.tendsto_norm_sub_div_eq_localStretching`,
  `Papers.arxiv_2101_10387.cauchyGreen`, `Papers.arxiv_2101_10387.isSymmetric_cauchyGreen`,
  `Papers.arxiv_2101_10387.localStretching_sq_eq_inner_cauchyGreen`.
* `Papers.arxiv_2101_10387.partialUx`, `Papers.arxiv_2101_10387.partialUy`,
  `Papers.arxiv_2101_10387.partialVx`, `Papers.arxiv_2101_10387.partialVy`,
  `Papers.arxiv_2101_10387.detFDeriv`, `Papers.arxiv_2101_10387.stretchingPhi`,
  `Papers.arxiv_2101_10387.stretchingPsi`, `Papers.arxiv_2101_10387.stretchingTraceHalf`,
  `Papers.arxiv_2101_10387.frobeniusNorm`, `Papers.arxiv_2101_10387.cauchyGreenTrace`,
  `Papers.arxiv_2101_10387.localStretching_sq_eq`,
  `Papers.arxiv_2101_10387.contDiffOn_stretchingPhi`,
  `Papers.arxiv_2101_10387.contDiffOn_stretchingPsi`.
* `Papers.arxiv_2101_10387.isotropicSet`, `Papers.arxiv_2101_10387.mem_isotropicSet_iff`,
  `Papers.arxiv_2101_10387.mem_isotropicSet_iff_forall_localStretching_eq`,
  `Papers.arxiv_2101_10387.mem_isotropicSet_iff_deriv_localStretching`,
  `Papers.arxiv_2101_10387.remainingSet`, `Papers.arxiv_2101_10387.isOpen_remainingSet`,
  `Papers.arxiv_2101_10387.remainingSetOpens`,
  `Papers.arxiv_2101_10387.measurableSet_isotropicSet`,
  `Papers.arxiv_2101_10387.localStretching_eq_of_mem_isotropicSet`,
  `Papers.arxiv_2101_10387.localStretching_eq_frobenius_of_mem_isotropicSet`.
* `Papers.arxiv_2101_10387.cauchyGreen_toLinearMap_eq_rightCauchyGreen`,
  `Papers.arxiv_2101_10387.cauchyGreenTrace_eq_trace_rightCauchyGreen`,
  `Papers.arxiv_2101_10387.trace_deformationMatrix_mul_transpose_eq_cauchyGreenTrace`,
  `Papers.arxiv_2101_10387.frobeniusNorm_eq_norm_deformationMatrix`,
  and `Papers.arxiv_2101_10387.localStretching_eq_frobenius_of_mem_isotropicSet` bridges.

## Source correspondence

Corresponds to `optimize_stretching_012531.tex`
(`arXiv:2101.10387v1`): Section 3 (``, lines 190--356 and 471--489) and
Appendix A (``, lines 1256--1280).

## Formalization Notes

* In Remark (``, lines 475--484), the integrand on the isotropic set $I$,
  $\bigl[\frac{|\nabla u|^2 + |\nabla v|^2}{2}\bigr]^{1/2}$, equals
  $\frac{1}{\sqrt{2}} \|DF\|_{\mathrm{Frob}} = \frac{1}{\sqrt{2}} \{\mathrm{Tr}[C]\}^{1/2}$
  rather than $\frac{1}{2} \|DF\|_{\mathrm{Frob}}$; proved with the exact factor $1 / \sqrt{2}$ in
  `localStretching_eq_frobenius_of_mem_isotropicSet` and `frobeniusNorm_sq_eq_two_mul_traceHalf`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2101_10387

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]; ring

private lemma planarPoint_eq_smul_add_smul (x y : ℝ) :
    EuclideanGeometry.planarPoint x y =
      x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
  apply planar_ext <;> simp

private lemma unitDir_eq_smul_add_smul (θ : ℝ) :
    EuclideanGeometry.unitDir θ =
      Real.cos θ • EuclideanGeometry.planarPoint 1 0 +
        Real.sin θ • EuclideanGeometry.planarPoint 0 1 := by
  rw [EuclideanGeometry.unitDir_def, planarPoint_eq_smul_add_smul]

/-! ### Section 1: Local Stretching and Cauchy–Green Tensor -/

section LocalStretching

section
variable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))

/-- Local directional stretching $\Lambda(p, \theta) = \|D F(p)(\cos\theta, \sin\theta)\|$ of a
planar map `F` at `p` along angle `θ`. -/
noncomputable def localStretching (θ : ℝ) : ℝ := ‖fderiv ℝ F p (EuclideanGeometry.unitDir θ)‖

/-- Definitional unfolding of `localStretching`. -/
theorem localStretching_def (θ : ℝ) :
    localStretching F p θ = ‖fderiv ℝ F p (EuclideanGeometry.unitDir θ)‖ := rfl

/-- Local stretching is always nonnegative. -/
@[simp]
theorem localStretching_nonneg (θ : ℝ) : 0 ≤ localStretching F p θ := by
  rw [localStretching_def]; exact norm_nonneg _

/-- Local stretching is $\pi$-periodic in the direction angle `θ`. -/
theorem localStretching_add_pi (θ : ℝ) :
    localStretching F p (θ + Real.pi) = localStretching F p θ := by
  have hdir : EuclideanGeometry.unitDir (θ + Real.pi) = -EuclideanGeometry.unitDir θ := by
    apply planar_ext <;> simp
  rw [localStretching_def, localStretching_def, hdir, map_neg, norm_neg]

/-- The right Cauchy--Green strain tensor $C(p) = [D F(p)]^\top D F(p)$ at `p`. -/
noncomputable def cauchyGreen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ F p)).comp (fderiv ℝ F p)

/-- Definitional unfolding of `cauchyGreen`. -/
theorem cauchyGreen_def :
    cauchyGreen F p = (ContinuousLinearMap.adjoint (fderiv ℝ F p)).comp (fderiv ℝ F p) := rfl

/-- Pointwise evaluation of `cauchyGreen`. -/
@[simp, grind =]
theorem cauchyGreen_apply (v : EuclideanSpace ℝ (Fin 2)) :
    cauchyGreen F p v = ContinuousLinearMap.adjoint (fderiv ℝ F p) (fderiv ℝ F p v) := rfl

/-- The Cauchy--Green tensor `cauchyGreen F p` is symmetric with respect to the Euclidean inner
product. -/
theorem isSymmetric_cauchyGreen :
    (cauchyGreen F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, cauchyGreen_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Squared local stretching equals the Rayleigh form of `cauchyGreen F p` along `unitDir θ`. -/
theorem localStretching_sq_eq_inner_cauchyGreen (θ : ℝ) :
    localStretching F p θ ^ 2 =
      ⟪EuclideanGeometry.unitDir θ, cauchyGreen F p (EuclideanGeometry.unitDir θ)⟫_ℝ := by
  rw [localStretching_def, cauchyGreen_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

end

/-- When `F` is Fréchet differentiable at `p`, `‖F (p + δ • unitDir θ) - F p‖ / |δ|` converges
to `localStretching F p θ` as `δ → 0` (`δ ≠ 0`). -/
theorem tendsto_norm_sub_div_eq_localStretching
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F p) (θ : ℝ) :
    Tendsto (fun δ : ℝ ↦ ‖F (p + δ • EuclideanGeometry.unitDir θ) - F p‖ / |δ|)
      (nhdsWithin 0 {0}ᶜ) (nhds (localStretching F p θ)) := by
  set u := EuclideanGeometry.unitDir θ
  have hline : HasDerivAt (fun δ : ℝ ↦ p + δ • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add p
  have hf0 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • u) := by simpa using hF.hasFDerivAt
  rw [localStretching_def]
  refine (hasDerivAt_iff_tendsto_slope.mp (hf0.comp_hasDerivAt 0 hline)).norm.congr fun δ ↦ ?_
  simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, norm_smul,
    norm_inv, Real.norm_eq_abs, inv_mul_eq_div]

end LocalStretching

/-! ### Section 2: Partial Derivatives and Quadratic Stretching Invariants -/

section PartialInvariants

section
variable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))

/-- Partial derivative $u_x(p) = (DF(p)(1, 0))_0$ of the first component with respect to $x$. -/
noncomputable def partialUx : ℝ := fderiv ℝ F p (EuclideanGeometry.planarPoint 1 0) 0

/-- Definitional unfolding of `partialUx`. -/
theorem partialUx_def : partialUx F p = fderiv ℝ F p (EuclideanGeometry.planarPoint 1 0) 0 := rfl

/-- Partial derivative $u_y(p) = (DF(p)(0, 1))_0$ of the first component with respect to $y$. -/
noncomputable def partialUy : ℝ := fderiv ℝ F p (EuclideanGeometry.planarPoint 0 1) 0

/-- Definitional unfolding of `partialUy`. -/
theorem partialUy_def : partialUy F p = fderiv ℝ F p (EuclideanGeometry.planarPoint 0 1) 0 := rfl

/-- Partial derivative $v_x(p) = (DF(p)(1, 0))_1$ of the second component with respect to $x$. -/
noncomputable def partialVx : ℝ := fderiv ℝ F p (EuclideanGeometry.planarPoint 1 0) 1

/-- Definitional unfolding of `partialVx`. -/
theorem partialVx_def : partialVx F p = fderiv ℝ F p (EuclideanGeometry.planarPoint 1 0) 1 := rfl

/-- Partial derivative $v_y(p) = (DF(p)(0, 1))_1$ of the second component with respect to $y$. -/
noncomputable def partialVy : ℝ := fderiv ℝ F p (EuclideanGeometry.planarPoint 0 1) 1

/-- Definitional unfolding of `partialVy`. -/
theorem partialVy_def : partialVy F p = fderiv ℝ F p (EuclideanGeometry.planarPoint 0 1) 1 := rfl

/-- Jacobian determinant $\det DF(p) = u_x(p) v_y(p) - u_y(p) v_x(p)$. -/
noncomputable def detFDeriv : ℝ :=
  partialUx F p * partialVy F p - partialUy F p * partialVx F p

/-- Definitional unfolding of `detFDeriv`. -/
theorem detFDeriv_def :
    detFDeriv F p = partialUx F p * partialVy F p - partialUy F p * partialVx F p := rfl

/-- First coordinate of the directional derivative `fderiv ℝ F p (unitDir θ)`. -/
theorem fderiv_unitDir_apply_zero (θ : ℝ) :
    fderiv ℝ F p (EuclideanGeometry.unitDir θ) 0 =
      partialUx F p * Real.cos θ + partialUy F p * Real.sin θ := by
  rw [unitDir_eq_smul_add_smul, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← partialUx_def, ← partialUy_def]; ring

/-- Second coordinate of the directional derivative `fderiv ℝ F p (unitDir θ)`. -/
theorem fderiv_unitDir_apply_one (θ : ℝ) :
    fderiv ℝ F p (EuclideanGeometry.unitDir θ) 1 =
      partialVx F p * Real.cos θ + partialVy F p * Real.sin θ := by
  rw [unitDir_eq_smul_add_smul, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← partialVx_def, ← partialVy_def]; ring

/-- The stretching anisotropy invariant
$\phi(p) = \frac{u_x(p)^2 + v_x(p)^2 - u_y(p)^2 - v_y(p)^2}{2}$. -/
noncomputable def stretchingPhi : ℝ :=
  (partialUx F p ^ 2 + partialVx F p ^ 2 - partialUy F p ^ 2 - partialVy F p ^ 2) / 2

/-- Definitional unfolding of `stretchingPhi`. -/
theorem stretchingPhi_def : stretchingPhi F p =
    (partialUx F p ^ 2 + partialVx F p ^ 2 - partialUy F p ^ 2 - partialVy F p ^ 2) / 2 := rfl

/-- The stretching shear invariant $\psi(p) = u_x(p) u_y(p) + v_x(p) v_y(p)$. -/
noncomputable def stretchingPsi : ℝ :=
  partialUx F p * partialUy F p + partialVx F p * partialVy F p

/-- Definitional unfolding of `stretchingPsi`. -/
theorem stretchingPsi_def :
    stretchingPsi F p = partialUx F p * partialUy F p + partialVx F p * partialVy F p := rfl

/-- Half the squared Frobenius norm $\frac{u_x^2 + v_x^2 + u_y^2 + v_y^2}{2}$ of $D F(p)$. -/
noncomputable def stretchingTraceHalf : ℝ :=
  (partialUx F p ^ 2 + partialVx F p ^ 2 + partialUy F p ^ 2 + partialVy F p ^ 2) / 2

/-- Definitional unfolding of `stretchingTraceHalf`. -/
theorem stretchingTraceHalf_def : stretchingTraceHalf F p =
    (partialUx F p ^ 2 + partialVx F p ^ 2 + partialUy F p ^ 2 + partialVy F p ^ 2) / 2 := rfl

/-- `stretchingTraceHalf F p` is always nonnegative. -/
@[simp]
theorem stretchingTraceHalf_nonneg : 0 ≤ stretchingTraceHalf F p := by
  rw [stretchingTraceHalf_def]; positivity

/-- Frobenius norm $\|DF(p)\|_{\mathrm{Frob}} = \sqrt{u_x^2 + u_y^2 + v_x^2 + v_y^2}$ of $DF(p)$. -/
noncomputable def frobeniusNorm : ℝ :=
  Real.sqrt (partialUx F p ^ 2 + partialUy F p ^ 2 + partialVx F p ^ 2 + partialVy F p ^ 2)

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def : frobeniusNorm F p =
    Real.sqrt (partialUx F p ^ 2 + partialUy F p ^ 2 + partialVx F p ^ 2 + partialVy F p ^ 2) :=
  rfl

/-- `frobeniusNorm F p` is always nonnegative. -/
@[simp]
theorem frobeniusNorm_nonneg : 0 ≤ frobeniusNorm F p := by
  rw [frobeniusNorm_def]; exact Real.sqrt_nonneg _

/-- Squared Frobenius norm equals twice `stretchingTraceHalf F p`. -/
theorem frobeniusNorm_sq_eq_two_mul_traceHalf :
    frobeniusNorm F p ^ 2 = 2 * stretchingTraceHalf F p := by
  rw [frobeniusNorm_def, stretchingTraceHalf_def, Real.sq_sqrt (by positivity)]; ring

/-- Exact relation `√(stretchingTraceHalf F p) = (1 / √2) * frobeniusNorm F p`. -/
theorem sqrt_stretchingTraceHalf_eq_div_sqrt_two :
    Real.sqrt (stretchingTraceHalf F p) = (1 / Real.sqrt 2) * frobeniusNorm F p := by
  rw [frobeniusNorm_def, stretchingTraceHalf_def, one_div, inv_mul_eq_div,
    ← Real.sqrt_div (by positivity)]
  congr 1; ring

/-- Trace $\mathrm{Tr}[C(p)] = \langle e_0, C(p) e_0 \rangle + \langle e_1, C(p) e_1 \rangle$
of the right Cauchy--Green strain tensor. -/
noncomputable def cauchyGreenTrace : ℝ :=
  ⟪EuclideanGeometry.planarPoint 1 0, cauchyGreen F p (EuclideanGeometry.planarPoint 1 0)⟫_ℝ +
    ⟪EuclideanGeometry.planarPoint 0 1, cauchyGreen F p (EuclideanGeometry.planarPoint 0 1)⟫_ℝ

/-- Definitional unfolding of `cauchyGreenTrace`. -/
theorem cauchyGreenTrace_def : cauchyGreenTrace F p =
    ⟪EuclideanGeometry.planarPoint 1 0, cauchyGreen F p (EuclideanGeometry.planarPoint 1 0)⟫_ℝ +
      ⟪EuclideanGeometry.planarPoint 0 1, cauchyGreen F p (EuclideanGeometry.planarPoint 0 1)⟫_ℝ :=
  rfl

/-- Matrix action of `cauchyGreen F p` on the first standard basis vector `(1, 0)`. -/
theorem cauchyGreen_apply_basis_zero :
    cauchyGreen F p (EuclideanGeometry.planarPoint 1 0) =
      EuclideanGeometry.planarPoint (stretchingTraceHalf F p + stretchingPhi F p)
        (stretchingPsi F p) := by
  apply ext_inner_right ℝ; intro w
  rw [cauchyGreen_apply, ContinuousLinearMap.adjoint_inner_left, inner_fin_two, inner_fin_two]
  have hw : w = w 0 • EuclideanGeometry.planarPoint 1 0 +
      w 1 • EuclideanGeometry.planarPoint 0 1 := by apply planar_ext <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ← partialUx_def, ← partialUy_def, ← partialVx_def, ← partialVy_def,
    stretchingTraceHalf_def, stretchingPhi_def, stretchingPsi_def]
  simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  ring

/-- Matrix action of `cauchyGreen F p` on the second standard basis vector `(0, 1)`. -/
theorem cauchyGreen_apply_basis_one :
    cauchyGreen F p (EuclideanGeometry.planarPoint 0 1) =
      EuclideanGeometry.planarPoint (stretchingPsi F p)
        (stretchingTraceHalf F p - stretchingPhi F p) := by
  apply ext_inner_right ℝ; intro w
  rw [cauchyGreen_apply, ContinuousLinearMap.adjoint_inner_left, inner_fin_two, inner_fin_two]
  have hw : w = w 0 • EuclideanGeometry.planarPoint 1 0 +
      w 1 • EuclideanGeometry.planarPoint 0 1 := by apply planar_ext <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ← partialUx_def, ← partialUy_def, ← partialVx_def, ← partialVy_def,
    stretchingTraceHalf_def, stretchingPhi_def, stretchingPsi_def]
  simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  ring

/-- Trace of the Cauchy--Green tensor equals `2 * stretchingTraceHalf F p`. -/
theorem cauchyGreenTrace_eq_two_mul_traceHalf :
    cauchyGreenTrace F p = 2 * stretchingTraceHalf F p := by
  rw [cauchyGreenTrace_def, cauchyGreen_apply_basis_zero, cauchyGreen_apply_basis_one,
    inner_fin_two, inner_fin_two]
  simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  ring

/-- Trace of the Cauchy--Green tensor equals the squared Frobenius norm of $DF(p)$. -/
theorem cauchyGreenTrace_eq_frobeniusNorm_sq :
    cauchyGreenTrace F p = frobeniusNorm F p ^ 2 := by
  rw [cauchyGreenTrace_eq_two_mul_traceHalf, frobeniusNorm_sq_eq_two_mul_traceHalf]

/-- Double-angle Fourier expansion of squared local stretching:
$\Lambda(p, \theta)^2 = \phi(p)\cos(2\theta) + \psi(p)\sin(2\theta) +
\frac{|\nabla u(p)|^2 + |\nabla v(p)|^2}{2}$. -/
theorem localStretching_sq_eq (θ : ℝ) :
    localStretching F p θ ^ 2 =
      stretchingPhi F p * Real.cos (2 * θ) + stretchingPsi F p * Real.sin (2 * θ) +
        stretchingTraceHalf F p := by
  rw [localStretching_def, norm_sq_fin_two, fderiv_unitDir_apply_zero, fderiv_unitDir_apply_one,
    stretchingPhi_def, stretchingPsi_def, stretchingTraceHalf_def, Real.cos_two_mul',
    Real.sin_two_mul]
  linear_combination ((partialUx F p ^ 2 + partialVx F p ^ 2 +
    partialUy F p ^ 2 + partialVy F p ^ 2) / 2) * (Real.cos_sq_add_sin_sq θ)

/-- Discriminant inequality $\phi(p)^2 + \psi(p)^2 \le \left(\frac{|\nabla u|^2 +
|\nabla v|^2}{2}\right)^2$. -/
theorem stretchingPhi_sq_add_stretchingPsi_sq_le :
    stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 ≤ stretchingTraceHalf F p ^ 2 := by
  rw [stretchingPhi_def, stretchingPsi_def, stretchingTraceHalf_def, ← sub_nonneg]
  exact (sq_nonneg (partialUx F p * partialVy F p - partialUy F p * partialVx F p)).trans_eq
    (by ring)

/-- Determinant--discriminant identity
$(\det DF(p))^2 = \left(\frac{|\nabla u|^2 + |\nabla v|^2}{2}\right)^2 - (\phi(p)^2 + \psi(p)^2)$.
-/
theorem detFDeriv_sq_eq_traceHalf_sq_sub :
    detFDeriv F p ^ 2 =
      stretchingTraceHalf F p ^ 2 - (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [detFDeriv_def, stretchingTraceHalf_def, stretchingPhi_def, stretchingPsi_def]; ring

/-- Nonnegativity of $\frac{|\nabla u|^2 + |\nabla v|^2}{2} - \sqrt{\phi^2 + \psi^2}$. -/
theorem stretchingTraceHalf_sub_sqrt_nonneg :
    0 ≤ stretchingTraceHalf F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
  sub_nonneg.mpr <| (Real.sqrt_le_sqrt (stretchingPhi_sq_add_stretchingPsi_sq_le F p)).trans_eq
    (Real.sqrt_sq (stretchingTraceHalf_nonneg F p))

end

/-- Evaluation of `partialUx` on a continuous linear map. -/
@[simp] theorem partialUx_continuousLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUx L p = L (EuclideanGeometry.planarPoint 1 0) 0 := by rw [partialUx_def, L.fderiv]

/-- Evaluation of `partialUy` on a continuous linear map. -/
@[simp] theorem partialUy_continuousLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUy L p = L (EuclideanGeometry.planarPoint 0 1) 0 := by rw [partialUy_def, L.fderiv]

/-- Evaluation of `partialVx` on a continuous linear map. -/
@[simp] theorem partialVx_continuousLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    partialVx L p = L (EuclideanGeometry.planarPoint 1 0) 1 := by rw [partialVx_def, L.fderiv]

/-- Evaluation of `partialVy` on a continuous linear map. -/
@[simp] theorem partialVy_continuousLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    partialVy L p = L (EuclideanGeometry.planarPoint 0 1) 1 := by rw [partialVy_def, L.fderiv]

private lemma contDiffOn_coord_fderiv {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ (n + 1) F Ω) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ContDiffOn ℝ n (fun p ↦ fderiv ℝ F p v i) Ω := by
  let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _j : Fin 2 ↦ ℝ) i
  exact pr.contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).contDiff.comp_contDiffOn
      (hF.fderiv_of_isOpen Ω.isOpen le_rfl))

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- Under `ContDiffOn ℝ 2 F Ω`, `partialUx F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_partialUx (hF : ContDiffOn ℝ 2 F Ω) : ContDiffOn ℝ 1 (partialUx F) Ω :=
  contDiffOn_coord_fderiv (n := 1) hF (EuclideanGeometry.planarPoint 1 0) 0

/-- Under `ContDiffOn ℝ 2 F Ω`, `partialUy F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_partialUy (hF : ContDiffOn ℝ 2 F Ω) : ContDiffOn ℝ 1 (partialUy F) Ω :=
  contDiffOn_coord_fderiv (n := 1) hF (EuclideanGeometry.planarPoint 0 1) 0

/-- Under `ContDiffOn ℝ 2 F Ω`, `partialVx F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_partialVx (hF : ContDiffOn ℝ 2 F Ω) : ContDiffOn ℝ 1 (partialVx F) Ω :=
  contDiffOn_coord_fderiv (n := 1) hF (EuclideanGeometry.planarPoint 1 0) 1

/-- Under `ContDiffOn ℝ 2 F Ω`, `partialVy F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_partialVy (hF : ContDiffOn ℝ 2 F Ω) : ContDiffOn ℝ 1 (partialVy F) Ω :=
  contDiffOn_coord_fderiv (n := 1) hF (EuclideanGeometry.planarPoint 0 1) 1

/-- Under `ContDiffOn ℝ 2 F Ω`, `stretchingPhi F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_stretchingPhi (hF : ContDiffOn ℝ 2 F Ω) : ContDiffOn ℝ 1 (stretchingPhi F) Ω :=
  ((((contDiffOn_partialUx hF).pow 2).add ((contDiffOn_partialVx hF).pow 2)).sub
    ((contDiffOn_partialUy hF).pow 2)).sub ((contDiffOn_partialVy hF).pow 2) |>.div_const 2

/-- Under `ContDiffOn ℝ 2 F Ω`, `stretchingPsi F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_stretchingPsi (hF : ContDiffOn ℝ 2 F Ω) : ContDiffOn ℝ 1 (stretchingPsi F) Ω :=
  ((contDiffOn_partialUx hF).mul (contDiffOn_partialUy hF)).add
    ((contDiffOn_partialVx hF).mul (contDiffOn_partialVy hF))

/-- Under `ContDiffOn ℝ 2 F Ω`, `stretchingTraceHalf F` is $C^1$-smooth on `Ω`. -/
theorem contDiffOn_stretchingTraceHalf (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (stretchingTraceHalf F) Ω :=
  ((((contDiffOn_partialUx hF).pow 2).add ((contDiffOn_partialVx hF).pow 2)).add
    ((contDiffOn_partialUy hF).pow 2)).add ((contDiffOn_partialVy hF).pow 2) |>.div_const 2

/-- Under `ContDiffOn ℝ 1 F Ω`, `stretchingPhi F` is continuous on `Ω`. -/
theorem continuousOn_stretchingPhi (hF : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (stretchingPhi F) Ω := by
  have hc := fun v i ↦ (contDiffOn_coord_fderiv (n := 0) hF v i).continuousOn
  exact ((((hc (EuclideanGeometry.planarPoint 1 0) 0).pow 2).add
    ((hc (EuclideanGeometry.planarPoint 1 0) 1).pow 2)).sub
    ((hc (EuclideanGeometry.planarPoint 0 1) 0).pow 2)).sub
    ((hc (EuclideanGeometry.planarPoint 0 1) 1).pow 2) |>.div_const 2

/-- Under `ContDiffOn ℝ 1 F Ω`, `stretchingPsi F` is continuous on `Ω`. -/
theorem continuousOn_stretchingPsi (hF : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (stretchingPsi F) Ω := by
  have hc := fun v i ↦ (contDiffOn_coord_fderiv (n := 0) hF v i).continuousOn
  exact ((hc (EuclideanGeometry.planarPoint 1 0) 0).mul
    (hc (EuclideanGeometry.planarPoint 0 1) 0)).add
    ((hc (EuclideanGeometry.planarPoint 1 0) 1).mul (hc (EuclideanGeometry.planarPoint 0 1) 1))

/-- Under `ContDiffOn ℝ 1 F Ω`, `stretchingTraceHalf F` is continuous on `Ω`. -/
theorem continuousOn_stretchingTraceHalf (hF : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (stretchingTraceHalf F) Ω := by
  have hc := fun v i ↦ (contDiffOn_coord_fderiv (n := 0) hF v i).continuousOn
  exact ((((hc (EuclideanGeometry.planarPoint 1 0) 0).pow 2).add
    ((hc (EuclideanGeometry.planarPoint 1 0) 1).pow 2)).add
    ((hc (EuclideanGeometry.planarPoint 0 1) 0).pow 2)).add
    ((hc (EuclideanGeometry.planarPoint 0 1) 1).pow 2) |>.div_const 2

end

end PartialInvariants

/-! ### Section 3: Isotropic Set, Remaining Set, and Lemma 1 -/

section IsotropicAndRemaining

private lemma hasDerivAt_localStretching_sq
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) :
    HasDerivAt (fun t ↦ localStretching F p t ^ 2)
      (-2 * stretchingPhi F p * Real.sin (2 * θ) + 2 * stretchingPsi F p * Real.cos (2 * θ)) θ := by
  rw [show (fun t ↦ localStretching F p t ^ 2) = fun t ↦
      stretchingPhi F p * Real.cos (2 * t) + stretchingPsi F p * Real.sin (2 * t) +
        stretchingTraceHalf F p from funext (localStretching_sq_eq F p)]
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
  have hsum : HasDerivAt (fun t : ℝ ↦ stretchingPhi F p * Real.cos (2 * t) +
      stretchingPsi F p * Real.sin (2 * t) + stretchingTraceHalf F p)
      (stretchingPhi F p * (-Real.sin (2 * θ) * 2) +
        stretchingPsi F p * (Real.cos (2 * θ) * 2)) θ := by
    simpa [Function.comp_apply] using
      ((((Real.hasDerivAt_cos (2 * θ)).comp θ h2).const_mul (stretchingPhi F p)).add
        (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul (stretchingPsi F p))).add_const
        (stretchingTraceHalf F p)
  convert hsum using 1; ring

private lemma deriv_localStretching_sq_eq
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) :
    deriv (fun t ↦ localStretching F p t ^ 2) θ =
      -2 * stretchingPhi F p * Real.sin (2 * θ) + 2 * stretchingPsi F p * Real.cos (2 * θ) :=
  (hasDerivAt_localStretching_sq F p θ).deriv

private lemma measurable_coord_fderiv
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : Measurable (fun p ↦ fderiv ℝ F p v i) :=
  (PiLp.continuous_apply 2 (fun _j : Fin 2 ↦ ℝ) i).measurable.comp
    (measurable_fderiv_apply_const ℝ F v)

private lemma measurable_stretchingPhi (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    Measurable (stretchingPhi F) := by
  have hm := measurable_coord_fderiv F
  exact ((((hm (EuclideanGeometry.planarPoint 1 0) 0).pow_const 2).add
    ((hm (EuclideanGeometry.planarPoint 1 0) 1).pow_const 2)).sub
    ((hm (EuclideanGeometry.planarPoint 0 1) 0).pow_const 2)).sub
    ((hm (EuclideanGeometry.planarPoint 0 1) 1).pow_const 2) |>.div_const 2

private lemma measurable_stretchingPsi (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    Measurable (stretchingPsi F) := by
  have hm := measurable_coord_fderiv F
  exact ((hm (EuclideanGeometry.planarPoint 1 0) 0).mul
    (hm (EuclideanGeometry.planarPoint 0 1) 0)).add
    ((hm (EuclideanGeometry.planarPoint 1 0) 1).mul (hm (EuclideanGeometry.planarPoint 0 1) 1))

section
variable (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
  (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))

/-- The isotropic set $I \subseteq \Omega$ where $\partial_\theta (\Lambda(p, \theta)^2) = 0$
for all $\theta \in \mathbb{R}$. -/
def isotropicSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
    ∀ θ : ℝ, deriv (fun t ↦ localStretching F p t ^ 2) θ = 0}

/-- Definitional unfolding of `isotropicSet`. -/
theorem isotropicSet_def : isotropicSet Ω F = {p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
    ∀ θ : ℝ, deriv (fun t ↦ localStretching F p t ^ 2) θ = 0} := rfl

/-- **Isotropic set characterization**: $p \in I$ if and only if $p \in \Omega$ and
$\phi(p) = \psi(p) = 0$. -/
@[simp, grind =]
theorem mem_isotropicSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ isotropicSet Ω F ↔ p ∈ Ω ∧ stretchingPhi F p = 0 ∧ stretchingPsi F p = 0 := by
  rw [isotropicSet_def]
  simp only [SetLike.mem_coe, deriv_localStretching_sq_eq]
  refine and_congr_right fun _hpΩ ↦ ⟨fun h ↦ ?_, fun ⟨hφ, hψ⟩ θ ↦ by simp [hφ, hψ]⟩
  have h0 := h 0; have hpi4 := h (Real.pi / 4)
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at h0
  rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Real.cos_pi_div_two, h0] at hpi4
  exact ⟨by linarith, h0⟩

/-- Set equality identifying `isotropicSet Ω F` with `{p ∈ Ω | stretchingPhi F p = 0 ∧
stretchingPsi F p = 0}`. -/
theorem isotropicSet_eq_phi_psi_zero : isotropicSet Ω F =
    {p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | stretchingPhi F p = 0 ∧ stretchingPsi F p = 0} := by
  ext p; exact mem_isotropicSet_iff Ω F p

/-- Direction-independence characterization of `isotropicSet Ω F`: $p \in I$ if and only if
$p \in \Omega$ and $\Lambda(p, \theta_1) = \Lambda(p, \theta_2)$ for all $\theta_1, \theta_2$. -/
theorem mem_isotropicSet_iff_forall_localStretching_eq (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ isotropicSet Ω F ↔
      p ∈ Ω ∧ ∀ θ₁ θ₂ : ℝ, localStretching F p θ₁ = localStretching F p θ₂ := by
  refine ⟨fun hp ↦ ?_, fun ⟨hpΩ, hconst⟩ ↦ ⟨hpΩ, fun θ ↦ ?_⟩⟩
  · rcases (mem_isotropicSet_iff Ω F p).mp hp with ⟨hpΩ, hφ, hψ⟩
    refine ⟨hpΩ, fun θ₁ θ₂ ↦ ?_⟩
    have hsq : ∀ θ, localStretching F p θ ^ 2 = stretchingTraceHalf F p := fun θ ↦ by
      rw [localStretching_sq_eq, hφ, hψ]; ring
    rw [← Real.sqrt_sq (localStretching_nonneg F p θ₁), hsq,
      ← Real.sqrt_sq (localStretching_nonneg F p θ₂), hsq]
  · rw [show (fun t ↦ localStretching F p t ^ 2) = Function.const ℝ (localStretching F p 0 ^ 2)
      from funext fun t ↦ by rw [hconst t 0]; rfl]
    exact deriv_const θ (localStretching F p 0 ^ 2)

/-- First-derivative characterization of `isotropicSet Ω F`: $p \in I$ if and only if
$p \in \Omega$ and $\frac{\partial \Lambda}{\partial \theta}(p, \theta) = 0$ whenever
$\Lambda(p, \theta) \ne 0$. -/
theorem mem_isotropicSet_iff_deriv_localStretching (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ isotropicSet Ω F ↔
      p ∈ Ω ∧ ∀ θ : ℝ, localStretching F p θ ≠ 0 → deriv (localStretching F p) θ = 0 := by
  constructor
  · intro hp
    rcases (mem_isotropicSet_iff Ω F p).mp hp with ⟨hpΩ, hφ, hψ⟩
    refine ⟨hpΩ, fun θ _hne ↦ ?_⟩
    rw [show localStretching F p = Function.const ℝ (Real.sqrt (stretchingTraceHalf F p)) from
      funext fun t ↦ by
        rw [← Real.sqrt_sq (localStretching_nonneg F p t), localStretching_sq_eq, hφ, hψ]
        ring_nf; rfl]
    exact deriv_const θ (Real.sqrt (stretchingTraceHalf F p))
  · rintro ⟨hpΩ, hderiv⟩
    refine ⟨hpΩ, fun θ ↦ ?_⟩
    by_cases h0 : localStretching F p θ = 0
    · have hmin : IsLocalMin (fun t ↦ localStretching F p t ^ 2) θ :=
        Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [h0, zero_pow two_ne_zero]; exact sq_nonneg _
      exact hmin.deriv_eq_zero
    · have hsq_pos : 0 < localStretching F p θ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (localStretching_nonneg F p θ) (Ne.symm h0))
      have hlam : HasDerivAt (localStretching F p)
          ((-2 * stretchingPhi F p * Real.sin (2 * θ) +
            2 * stretchingPsi F p * Real.cos (2 * θ)) /
            (2 * Real.sqrt (localStretching F p θ ^ 2))) θ :=
        ((hasDerivAt_localStretching_sq F p θ).sqrt hsq_pos.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ (Real.sqrt_sq (localStretching_nonneg F p t)).symm)
      rw [deriv_localStretching_sq_eq]
      exact (div_eq_zero_iff.mp (hlam.deriv ▸ hderiv θ h0)).resolve_right (by positivity)

/-- The remaining set $\Omega_0 := \Omega \setminus I$ where stretching depends nontrivially on
direction. -/
def remainingSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ isotropicSet Ω F

/-- Definitional unfolding of `remainingSet`. -/
theorem remainingSet_def :
    remainingSet Ω F = (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ isotropicSet Ω F := rfl

/-- Membership characterization for `remainingSet`. -/
@[simp, grind =]
theorem mem_remainingSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ remainingSet Ω F ↔ p ∈ Ω ∧ (stretchingPhi F p ≠ 0 ∨ stretchingPsi F p ≠ 0) := by
  rw [remainingSet_def, Set.mem_sdiff, mem_isotropicSet_iff]; tauto

/-- `remainingSet Ω F` is a subset of `Ω`. -/
theorem remainingSet_subset : remainingSet Ω F ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  Set.sdiff_subset

/-- `isotropicSet Ω F` is a subset of `Ω`. -/
theorem isotropicSet_subset : isotropicSet Ω F ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun _ hp ↦ hp.1

/-- `remainingSet Ω F` and `isotropicSet Ω F` are disjoint. -/
theorem disjoint_remainingSet_isotropicSet : Disjoint (remainingSet Ω F) (isotropicSet Ω F) :=
  Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp1.2 hp2

/-- `remainingSet Ω F ∪ isotropicSet Ω F = Ω`. -/
theorem remainingSet_union_isotropicSet :
    remainingSet Ω F ∪ isotropicSet Ω F = (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  Set.sdiff_union_of_subset (isotropicSet_subset Ω F)

/-- When `ContDiffOn ℝ 1 F Ω`, the remaining set `remainingSet Ω F` is open in `ℝ²`. -/
theorem isOpen_remainingSet (hF : ContDiffOn ℝ 1 F Ω) : IsOpen (remainingSet Ω F) := by
  rw [show remainingSet Ω F =
      ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ stretchingPhi F ⁻¹' {0}ᶜ) ∪
        ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ stretchingPsi F ⁻¹' {0}ᶜ) by
    ext p; simp only [mem_remainingSet_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]; tauto]
  exact ((continuousOn_stretchingPhi hF).isOpen_inter_preimage Ω.isOpen
    isOpen_compl_singleton).union
    ((continuousOn_stretchingPsi hF).isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton)

/-- The remaining set $\Omega_0$ bundled as a `TopologicalSpace.Opens` subset of `ℝ²`. -/
def remainingSetOpens (hF : ContDiffOn ℝ 1 F Ω) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨remainingSet Ω F, isOpen_remainingSet Ω F hF⟩

/-- Underlying set of `remainingSetOpens`. -/
@[simp, grind =]
theorem coe_remainingSetOpens (hF : ContDiffOn ℝ 1 F Ω) :
    (remainingSetOpens Ω F hF : Set (EuclideanSpace ℝ (Fin 2))) = remainingSet Ω F := rfl

/-- The isotropic set `isotropicSet Ω F` is Borel measurable for any planar map `F`. -/
theorem measurableSet_isotropicSet : MeasurableSet (isotropicSet Ω F) :=
  isotropicSet_eq_phi_psi_zero Ω F ▸ Ω.isOpen.measurableSet.inter
    (((measurable_stretchingPhi F) (MeasurableSet.singleton 0)).inter
      ((measurable_stretchingPsi F) (MeasurableSet.singleton 0)))

/-- The remaining set `remainingSet Ω F` is Borel measurable for any planar map `F`. -/
theorem measurableSet_remainingSet : MeasurableSet (remainingSet Ω F) :=
  Ω.isOpen.measurableSet.diff (measurableSet_isotropicSet Ω F)

end

/-- At any isotropic point $p \in I$, `localStretching F p θ` equals
$\sqrt{\frac{|\nabla u(p)|^2 + |\nabla v(p)|^2}{2}}$ independently of $\theta$. -/
theorem localStretching_eq_of_mem_isotropicSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ isotropicSet Ω F) (θ : ℝ) :
    localStretching F p θ = Real.sqrt (stretchingTraceHalf F p) := by
  rcases (mem_isotropicSet_iff Ω F p).mp hp with ⟨_, hφ, hψ⟩
  have hsq : localStretching F p θ ^ 2 = stretchingTraceHalf F p := by
    rw [localStretching_sq_eq, hφ, hψ]; ring
  rw [← Real.sqrt_sq (localStretching_nonneg F p θ), hsq]

/-- At any isotropic point $p \in I$, `localStretching F p θ` equals
$\frac{1}{\sqrt{2}} \|DF(p)\|_{\mathrm{Frob}}$ and $\frac{1}{\sqrt{2}} \sqrt{\mathrm{Tr}[C(p)]}$
(repaired form of Remark ``). -/
theorem localStretching_eq_frobenius_of_mem_isotropicSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ isotropicSet Ω F) (θ : ℝ) :
    localStretching F p θ = (1 / Real.sqrt 2) * frobeniusNorm F p ∧
      localStretching F p θ = (1 / Real.sqrt 2) * Real.sqrt (cauchyGreenTrace F p) := by
  rw [localStretching_eq_of_mem_isotropicSet hp θ, sqrt_stretchingTraceHalf_eq_div_sqrt_two,
    cauchyGreenTrace_eq_frobeniusNorm_sq, Real.sqrt_sq (frobeniusNorm_nonneg F p)]
  exact ⟨rfl, rfl⟩

end IsotropicAndRemaining

/-! ### Section 4: Canonical Continuum Strain and Frobenius-Norm Bridges -/

section CanonicalMatrixBridges

private lemma deformationMatrix_entries
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix F p 0 0 = partialUx F p ∧
      Matrix.deformationMatrix F p 0 1 = partialUy F p ∧
      Matrix.deformationMatrix F p 1 0 = partialVx F p ∧
      Matrix.deformationMatrix F p 1 1 = partialVy F p := by
  have hmul := fun v ↦ Matrix.deformationMatrix_mulVec F p v
  have hentry : ∀ (i j : Fin 2) (e : EuclideanSpace ℝ (Fin 2)),
      e = (if j = 0 then EuclideanGeometry.planarPoint 1 0
        else EuclideanGeometry.planarPoint 0 1) →
      Matrix.deformationMatrix F p i j = fderiv ℝ F p e i := by
    intro i j e he
    rw [← hmul e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, he]
    fin_cases j <;> simp
  exact ⟨hentry 0 0 _ rfl, hentry 0 1 _ rfl, hentry 1 0 _ rfl, hentry 1 1 _ rfl⟩

/-- The linear map underlying `cauchyGreen F p` coincides with `toEuclideanLin` of the canonical
matrix right Cauchy--Green tensor `Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)`. -/
theorem cauchyGreen_toLinearMap_eq_rightCauchyGreen
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    (cauchyGreen F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanLin (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)) := by
  rcases deformationMatrix_entries F p with ⟨h00, h01, h10, h11⟩
  have he0 : cauchyGreen F p (EuclideanGeometry.planarPoint 1 0) =
      Matrix.toEuclideanLin (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p))
        (EuclideanGeometry.planarPoint 1 0) := by
    rw [cauchyGreen_apply_basis_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    apply planar_ext <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.rightCauchyGreen_apply,
        h00, h01, h10, h11, stretchingTraceHalf_def, stretchingPhi_def, stretchingPsi_def] <;>
      ring
  have he1 : cauchyGreen F p (EuclideanGeometry.planarPoint 0 1) =
      Matrix.toEuclideanLin (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p))
        (EuclideanGeometry.planarPoint 0 1) := by
    rw [cauchyGreen_apply_basis_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    apply planar_ext <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.rightCauchyGreen_apply,
        h00, h01, h10, h11, stretchingTraceHalf_def, stretchingPhi_def, stretchingPsi_def];
      ring
  ext v i
  have hv : v = v 0 • EuclideanGeometry.planarPoint 1 0 +
      v 1 • EuclideanGeometry.planarPoint 0 1 := by apply planar_ext <;> simp
  change (cauchyGreen F p v) i =
    (Matrix.toEuclideanLin (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)) v) i
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, he0, he1]

/-- `cauchyGreenTrace F p` equals `(Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)).trace`.
-/
theorem cauchyGreenTrace_eq_trace_rightCauchyGreen
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    cauchyGreenTrace F p =
      (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)).trace := by
  rcases deformationMatrix_entries F p with ⟨h00, h01, h10, h11⟩
  rw [cauchyGreenTrace_eq_two_mul_traceHalf, stretchingTraceHalf_def, Matrix.trace,
    Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.rightCauchyGreen_apply, Fin.sum_univ_two, h00, h01, h10,
    h11]
  ring

/-- The trace $\mathrm{Tr}(DF(p) DF(p)^\top)$ equals `cauchyGreenTrace F p`. -/
theorem trace_deformationMatrix_mul_transpose_eq_cauchyGreenTrace
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.deformationMatrix F p * Matrix.transpose (Matrix.deformationMatrix F p)).trace =
      cauchyGreenTrace F p := by
  rw [cauchyGreenTrace_eq_trace_rightCauchyGreen, Matrix.rightCauchyGreen_def,
    Matrix.trace_mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusNorm F p` coincides with the canonical `Matrix.Norms.Frobenius` norm of
`Matrix.deformationMatrix F p`. -/
theorem frobeniusNorm_eq_norm_deformationMatrix
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    frobeniusNorm F p = ‖Matrix.deformationMatrix F p‖ := by
  rcases deformationMatrix_entries F p with ⟨h00, h01, h10, h11⟩
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, frobeniusNorm_def]
  simp only [Real.norm_eq_abs, Real.rpow_two, _root_.sq_abs, h00, h01, h10, h11]
  congr 1; ring

open scoped Matrix.Norms.Frobenius in
/-- Repaired Remark (``) stated on the canonical
`Matrix.deformationMatrix` and `Matrix.rightCauchyGreen` carriers: on `isotropicSet Ω F`,
`localStretching F p θ` equals $\frac{1}{\sqrt{2}}$ times $\|DF(p)\|_{\mathrm{Frob}}$,
$\sqrt{\mathrm{Tr}(DF(p) DF(p)^\top)}$, and $\sqrt{\mathrm{Tr}[C(p)]}$. -/
theorem localStretching_eq_frobenius_norm_deformationMatrix_of_mem_isotropicSet
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ isotropicSet Ω F) (θ : ℝ) :
    localStretching F p θ = (1 / Real.sqrt 2) * ‖Matrix.deformationMatrix F p‖ ∧
      localStretching F p θ =
        (1 / Real.sqrt 2) * Real.sqrt
          (Matrix.deformationMatrix F p * Matrix.transpose (Matrix.deformationMatrix F p)).trace ∧
      localStretching F p θ =
        (1 / Real.sqrt 2) *
          Real.sqrt (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)).trace := by
  rcases localStretching_eq_frobenius_of_mem_isotropicSet hp θ with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rwa [← frobeniusNorm_eq_norm_deformationMatrix]
  · rwa [trace_deformationMatrix_mul_transpose_eq_cauchyGreenTrace]
  · rwa [← cauchyGreenTrace_eq_trace_rightCauchyGreen]

end CanonicalMatrixBridges

end Papers.arxiv_2101_10387

end
