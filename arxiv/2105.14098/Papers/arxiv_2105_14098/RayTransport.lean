module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098, https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# WKB Ray Theory, Transport Equations, and Green's Law (`arXiv:2105.14098`)

Formalization of Section 3.4 (``, ``,
``) of Ashkan Javaherian and Ben Cox, *Ray-based inversion
accounting for scattering for biomedical ultrasound tomography* (`RayToWave_v3.tex`), establishing
the WKB lossy Helmholtz decomposition, dispersive eikonal and transport equations, arc-length ray
phase and absorption integrals, and Green's law with 2D/3D reference-point invariance.

The companion module `Papers.arxiv_2105_14098.RayHamiltonian` develops Section 5.1 (ray equations,
Fermat's variational principle, and Lagrangian/Hamiltonian equivalence).

## Main declarations

- **WKB Lossy Helmholtz & Dispersive Eikonal (``)**:
  `Papers.arxiv_2105_14098.wkbField`, `Papers.arxiv_2105_14098.wkbExactRealResidual`,
  `Papers.arxiv_2105_14098.wkbRealResidual`, `Papers.arxiv_2105_14098.wkbImagResidual`,
  `Papers.arxiv_2105_14098.IsDispersiveEikonalOn`,
  `Papers.arxiv_2105_14098.laplacian_wkbField`,
  `Papers.arxiv_2105_14098.wkbField_helmholtz_decomp`,
  `Papers.arxiv_2105_14098.wkbField_helmholtz_eq_zero_iff`,
  `Papers.arxiv_2105_14098.wkbExactRealResidual_eq_sub`,
  `Papers.arxiv_2105_14098.abs_wkbExactRealResidual_sub_wkbRealResidual`,
  `Papers.arxiv_2105_14098.isDispersiveEikonalOn_const_one_iff`,
  `Papers.arxiv_2105_14098.isDispersiveEikonalOn_iff_norm_eq`,
  `Papers.arxiv_2105_14098.norm_gradient_sq_sub_sq_of_wkbRealResidual_eq_zero`,
  `Papers.arxiv_2105_14098.wkbRealResidual_eq_zero_iff_of_laplacian_eq_zero`,
  `Papers.arxiv_2105_14098.dampedPlaneWave_helmholtz_eq_zero`.
- **Arc-Length Rays, Phase Integral & Absorption (``)**:
  `Papers.arxiv_2105_14098.IsArcLengthRayOn`,
  `Papers.arxiv_2105_14098.rayPhaseLineIntegral`,
  `Papers.arxiv_2105_14098.rayScalarPhaseIntegral`,
  `Papers.arxiv_2105_14098.rayPhaseLineIntegral_eq_rayScalarPhaseIntegral`,
  `Papers.arxiv_2105_14098.rayPhaseLineIntegral_gradient_eq`,
  `Papers.arxiv_2105_14098.rayPhaseLineIntegral_gradient_eq_of_isOpen`,
  `Papers.arxiv_2105_14098.rayTotalAmplitude`,
  `Papers.arxiv_2105_14098.homogAbsorptionFactor`,
  `Papers.arxiv_2105_14098.rayAbsorptionLineIntegral`,
  `Papers.arxiv_2105_14098.rayAbsorptionFactor`,
  `Papers.arxiv_2105_14098.rayAbsorptionFactor_pos`,
  `Papers.arxiv_2105_14098.rayAbsorptionFactor_le_one`,
  `Papers.arxiv_2105_14098.rayAbsorptionLineIntegral_eq_rayAbsorptionFactor`,
  `Papers.arxiv_2105_14098.rayAbsorptionFactor_straight_eq_homogAbsorptionFactor`.
- **Transport Equation, Green's Law & Reference Point (``)**:
  `Papers.arxiv_2105_14098.gradient_exp_neg_of_gradient_eq`,
  `Papers.arxiv_2105_14098.wkbImagResidual_mul_eq`,
  `Papers.arxiv_2105_14098.euclideanDiv_gradient_eq_laplacian`,
  `Papers.arxiv_2105_14098.euclideanDiv_sq_smul_gradient`,
  `Papers.arxiv_2105_14098.euclideanDiv_sq_smul_gradient_eq_zero_of_wkbImagResidual_eq_zero`,
  `Papers.arxiv_2105_14098.wkbImagResidual_eq_zero_iff_euclideanDiv_eq_zero`,
  `Papers.arxiv_2105_14098.rayTubeFlux`, `Papers.arxiv_2105_14098.greensLawAmplitude`,
  `Papers.arxiv_2105_14098.rayTubeFlux_eq_iff_eq_greensLawAmplitude`,
  `Papers.arxiv_2105_14098.greensLawAmplitude_self`,
  `Papers.arxiv_2105_14098.greensLawAmplitude_trans`,
  `Papers.arxiv_2105_14098.greensLawAmplitude_eq_zero_of_area_zero`,
  `Papers.arxiv_2105_14098.homogAmplitude2D`,
  `Papers.arxiv_2105_14098.greensLawAmplitude_homog2D_eq`,
  `Papers.arxiv_2105_14098.homogAmplitude3D`,
  `Papers.arxiv_2105_14098.greensLawAmplitude_homog3D_eq`.

## Source correspondence

- ``, ``, ``,
  `` (`RayToWave_v3.tex` lines 306–325):
  `wkbField`, `wkbExactRealResidual`, `wkbRealResidual`, `wkbImagResidual`,
  `IsDispersiveEikonalOn`, `wkbField_helmholtz_decomp`, `wkbField_helmholtz_eq_zero_iff`,
  `wkbExactRealResidual_eq_sub`, `isDispersiveEikonalOn_const_one_iff`,
  `norm_gradient_sq_sub_sq_of_wkbRealResidual_eq_zero`,
  `wkbRealResidual_eq_zero_iff_of_laplacian_eq_zero`.
- ``, Definition 2, ``, ``, ``,
  ``, `` (`RayToWave_v3.tex` lines 326–363):
  `IsArcLengthRayOn`, `rayPhaseLineIntegral`, `rayScalarPhaseIntegral`,
  `rayPhaseLineIntegral_eq_rayScalarPhaseIntegral`, `rayPhaseLineIntegral_gradient_eq`,
  `rayTotalAmplitude`, `homogAbsorptionFactor`, `rayAbsorptionLineIntegral`,
  `rayAbsorptionFactor`, `rayAbsorptionFactor_straight_eq_homogAbsorptionFactor`.
- ``, ``, ``,
  `` (`RayToWave_v3.tex` lines 364–392):
  `wkbImagResidual_mul_eq`, `euclideanDiv_sq_smul_gradient`,
  `wkbImagResidual_eq_zero_iff_euclideanDiv_eq_zero`, `rayTubeFlux`, `greensLawAmplitude`,
  `rayTubeFlux_eq_iff_eq_greensLawAmplitude`, `greensLawAmplitude_eq_zero_of_area_zero`,
  `greensLawAmplitude_homog2D_eq`, `greensLawAmplitude_homog3D_eq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14098

/-! ### Calculus helpers on Euclidean space -/

section PrivateHelpers

variable {d : ℕ}

private lemma differentiableAt_gradient_of_contDiffAt_two {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma gradient_add_const (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ φ y + c) x = gradient φ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, inner_gradient_left, fderiv_add_const]

private lemma laplacian_add_const {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (c : ℝ) :
    Δ (fun y ↦ φ y + c) x = Δ φ x := by
  have h := hφ.laplacian_add (contDiffAt_const (c := c) (E := EuclideanSpace ℝ (Fin d)))
  change Δ (fun y ↦ φ y + c) x = Δ φ x + Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x at h
  rw [h, laplacian_const, Pi.zero_apply, add_zero]

private lemma gradient_fun_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = f x • gradient g x + g x • gradient f x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left, inner_add_left,
    real_inner_smul_left]

private lemma gradient_comp_scalar {F : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F (q x))
    (hq : DifferentiableAt ℝ q x) :
    gradient (F ∘ q) x = deriv F (q x) • gradient q x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hfd : fderiv ℝ (F ∘ q) x = deriv F (q x) • fderiv ℝ q x :=
    (hF.hasDerivAt.comp_hasFDerivAt x hq.hasFDerivAt).fderiv
  rw [inner_gradient_left, hfd, smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]

end PrivateHelpers

/-! ### Section 3.4.1: WKB Lossy Helmholtz Decomposition & Dispersive Eikonal Equation -/

section WKBHelmholtz

variable {d : ℕ}

/-- Oscillatory WKB wavefield $u(x) = A(x) \exp(i(\varphi(x) + \theta_0))$ on $\mathbb{R}^d$,
encompassing both the 2D asymptotic Green's function ($\theta_0 = \pi / 4$) and the 3D Green's
function ($\theta_0 = 0$). -/
noncomputable def wkbField (A φ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (A x : ℂ) * Complex.exp (Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)))

lemma wkbField_def (A φ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbField A φ θ₀ x = (A x : ℂ) * Complex.exp (Complex.I * ((φ x : ℂ) + (θ₀ : ℂ))) := rfl

@[grind =]
lemma wkbField_apply (A φ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbField A φ θ₀ x = (A x : ℂ) * Complex.exp (Complex.I * ((φ x : ℂ) + (θ₀ : ℂ))) := rfl

@[simp]
lemma norm_wkbField (A φ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖wkbField A φ θ₀ x‖ = |A x| := by
  rw [wkbField_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)) = (((φ x + θ₀ : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact real part residual
$(k(x)^2 - \alpha(x)^2) A(x) + \Delta A(x) - A(x)\|\nabla\varphi(x)\|^2$
obtained by substituting `wkbField` into the lossy Helmholtz operator $((k + i\alpha)^2 + \Delta)$
prior to neglecting $\alpha^2$. -/
noncomputable def wkbExactRealResidual (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (k x ^ 2 - α x ^ 2) * A x + Δ A x - A x * ‖gradient φ x‖ ^ 2

lemma wkbExactRealResidual_def (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbExactRealResidual k α A φ x =
      (k x ^ 2 - α x ^ 2) * A x + Δ A x - A x * ‖gradient φ x‖ ^ 2 := rfl

@[simp, grind =]
lemma wkbExactRealResidual_apply (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbExactRealResidual k α A φ x =
      (k x ^ 2 - α x ^ 2) * A x + Δ A x - A x * ‖gradient φ x‖ ^ 2 := rfl

/-- Small-absorption ($\alpha^2 \ll k^2$) real WKB residual
$k(x)^2 A(x) + \Delta A(x) - A(x)\|\nabla\varphi(x)\|^2$. -/
noncomputable def wkbRealResidual (k A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  k x ^ 2 * A x + Δ A x - A x * ‖gradient φ x‖ ^ 2

lemma wkbRealResidual_def (k A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbRealResidual k A φ x = k x ^ 2 * A x + Δ A x - A x * ‖gradient φ x‖ ^ 2 := rfl

@[simp, grind =]
lemma wkbRealResidual_apply (k A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbRealResidual k A φ x = k x ^ 2 * A x + Δ A x - A x * ‖gradient φ x‖ ^ 2 := rfl

/-- Imaginary WKB residual
$2 k(x) \alpha(x) A(x) + 2\langle \nabla A(x), \nabla\varphi(x)\rangle + A(x)\Delta\varphi(x)$
obtained by substituting `wkbField` into the lossy Helmholtz operator
$((k + i\alpha)^2 + \Delta)$. -/
noncomputable def wkbImagResidual (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * k x * α x * A x + 2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x

lemma wkbImagResidual_def (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbImagResidual k α A φ x =
      2 * k x * α x * A x + 2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x := rfl

@[simp, grind =]
lemma wkbImagResidual_apply (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbImagResidual k α A φ x =
      2 * k x * α x * A x + 2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x := rfl

/-- Dispersive eikonal predicate asserting that $\varphi$ is differentiable on $U$ and satisfies
$\|\nabla\varphi(x)\|^2 = k(x)^2$ for every $x \in U$. -/
def IsDispersiveEikonalOn (k φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ ^ 2 = k x ^ 2

lemma isDispersiveEikonalOn_def (k φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    IsDispersiveEikonalOn k φ U =
      (DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ ^ 2 = k x ^ 2) := rfl

@[simp, grind =]
lemma isDispersiveEikonalOn_iff {k φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} :
    IsDispersiveEikonalOn k φ U ↔
      DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ ^ 2 = k x ^ 2 := Iff.rfl

/-- Monotonicity of `IsDispersiveEikonalOn` under domain restriction `W ⊆ U`. -/
lemma IsDispersiveEikonalOn.mono {k φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U W : Set (EuclideanSpace ℝ (Fin d))} (h : IsDispersiveEikonalOn k φ U) (hWU : W ⊆ U) :
    IsDispersiveEikonalOn k φ W :=
  ⟨h.1.mono hWU, fun x hx ↦ h.2 x (hWU hx)⟩

/-- Exact Laplacian of an oscillatory WKB field $A(x)\exp(i(\varphi(x) + \theta_0))$ when $A$ and
$\varphi$ are $C^2$ at $x$. -/
theorem laplacian_wkbField {A φ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : ContDiffAt ℝ 2 A x) (hφ : ContDiffAt ℝ 2 φ x) :
    Δ (wkbField A φ θ₀) x =
      (((Δ A x - A x * ‖gradient φ x‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((φ x : ℂ) + (θ₀ : ℂ))) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ y + θ₀
  have hψ : ContDiffAt ℝ 2 ψ x := hφ.add contDiffAt_const
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hgradψ : gradient ψ x = gradient φ x := gradient_add_const φ θ₀ x
  have hlapψ : Δ ψ x = Δ φ x := laplacian_add_const hφ θ₀
  have hcos : ContDiffAt ℝ 2 (Real.cos ∘ ψ) x := hψ.cos
  have hsin : ContDiffAt ℝ 2 (Real.sin ∘ ψ) x := hψ.sin
  have hlap_cos : Δ (Real.cos ∘ ψ) x =
      -Real.cos (ψ x) * ‖gradient φ x‖ ^ 2 - Real.sin (ψ x) * Δ φ x := by
    rw [Real.contDiff_cos.contDiffAt.laplacian_comp hψ, Real.deriv_cos,
      show deriv (deriv Real.cos) (ψ x) = -Real.cos (ψ x) by
        rw [show deriv Real.cos = fun t ↦ -Real.sin t from funext fun t ↦ Real.deriv_cos]
        exact ((Real.hasDerivAt_sin (ψ x)).neg).deriv, hgradψ, hlapψ]
    ring
  have hlap_sin : Δ (Real.sin ∘ ψ) x =
      -Real.sin (ψ x) * ‖gradient φ x‖ ^ 2 + Real.cos (ψ x) * Δ φ x := by
    rw [Real.contDiff_sin.contDiffAt.laplacian_comp hψ, Real.deriv_sin, Real.deriv_cos,
      hgradψ, hlapψ]
  have hgrad_cos : gradient (Real.cos ∘ ψ) x = (-Real.sin (ψ x)) • gradient φ x := by
    rw [gradient_comp_scalar (Real.differentiable_cos _) hψ_diff, Real.deriv_cos, hgradψ]
  have hgrad_sin : gradient (Real.sin ∘ ψ) x = Real.cos (ψ x) • gradient φ x := by
    rw [gradient_comp_scalar (Real.differentiable_sin _) hψ_diff, Real.deriv_sin, hgradψ]
  let uRe : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ A y * (Real.cos ∘ ψ) y
  let uIm : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ A y * (Real.sin ∘ ψ) y
  have huRe : ContDiffAt ℝ 2 uRe x := hA.mul hcos
  have huIm : ContDiffAt ℝ 2 uIm x := hA.mul hsin
  have hlap_uRe : Δ uRe x =
      (Δ A x - A x * ‖gradient φ x‖ ^ 2) * Real.cos (ψ x) -
        (2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x) * Real.sin (ψ x) := by
    change Δ (fun y ↦ A y * (Real.cos ∘ ψ) y) x = _
    rw [hA.laplacian_fun_mul hcos, hlap_cos, hgrad_cos, real_inner_smul_right]
    simp only [Function.comp_apply]
    ring
  have hlap_uIm : Δ uIm x =
      (Δ A x - A x * ‖gradient φ x‖ ^ 2) * Real.sin (ψ x) +
        (2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x) * Real.cos (ψ x) := by
    change Δ (fun y ↦ A y * (Real.sin ∘ ψ) y) x = _
    rw [hA.laplacian_fun_mul hsin, hlap_sin, hgrad_sin, real_inner_smul_right]
    simp only [Function.comp_apply]
    ring
  let c₁ : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let c₂ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hwkb_eq : wkbField A φ θ₀ = (c₁ ∘ uRe) + (c₂ ∘ uIm) := by
    ext y
    simp only [wkbField_def, Pi.add_apply, Function.comp_apply, c₁, c₂,
      smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, uRe, uIm, ψ]
    have hexp : Complex.exp (Complex.I * ((φ y : ℂ) + (θ₀ : ℂ))) =
        (Real.cos (φ y + θ₀) : ℂ) + Complex.I * (Real.sin (φ y + θ₀) : ℂ) := by
      have harg : Complex.I * ((φ y : ℂ) + (θ₀ : ℂ)) = ((φ y + θ₀ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp]
    push_cast
    ring
  rw [hwkb_eq, (c₁.contDiff.contDiffAt.comp x huRe).laplacian_add
    (c₂.contDiff.contDiffAt.comp x huIm), huRe.laplacian_CLM_comp_left,
    huIm.laplacian_CLM_comp_left]
  simp only [Function.comp_apply, c₁, c₂, smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, hlap_uRe, hlap_uIm]
  have hexp_x : Complex.exp (Complex.I * ((φ x : ℂ) + (θ₀ : ℂ))) =
      (Real.cos (ψ x) : ℂ) + Complex.I * (Real.sin (ψ x) : ℂ) := by
    have harg : Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)) = ((ψ x : ℝ) : ℂ) * Complex.I := by
      simp only [ψ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hexp_x]
  push_cast
  set αR : ℂ := ((Δ A x - A x * ‖gradient φ x‖ ^ 2 : ℝ) : ℂ)
  set βR : ℂ := ((2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x : ℝ) : ℂ)
  set cR : ℂ := ((Real.cos (ψ x) : ℝ) : ℂ)
  set sR : ℂ := ((Real.sin (ψ x) : ℝ) : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have halg : (αR * cR - βR * sR) + Complex.I * (αR * sR + βR * cR) =
      (αR + Complex.I * βR) * (cR + Complex.I * sR) := by
    calc (αR * cR - βR * sR) + Complex.I * (αR * sR + βR * cR)
        = (αR + Complex.I * βR) * (cR + Complex.I * sR) - (1 + Complex.I ^ 2) * βR * sR := by
            ring
      _ = (αR + Complex.I * βR) * (cR + Complex.I * sR) := by rw [hI2]; ring
  simpa only [αR, βR, cR, sR, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_sin] using halg

/-- Exact WKB decomposition of the lossy Helmholtz operator $((k + i\alpha)^2 + \Delta)$ applied to
$u(x) = A(x)\exp(i(\varphi(x) + \theta_0))$ into `wkbExactRealResidual` and `wkbImagResidual`. -/
theorem wkbField_helmholtz_decomp (k α : EuclideanSpace ℝ (Fin d) → ℝ)
    {A φ : EuclideanSpace ℝ (Fin d) → ℝ} (θ₀ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hA : ContDiffAt ℝ 2 A x) (hφ : ContDiffAt ℝ 2 φ x) :
    (((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2 * wkbField A φ θ₀ x + Δ (wkbField A φ θ₀) x) *
        Complex.exp (-Complex.I * ((φ x : ℂ) + (θ₀ : ℂ))) =
      (wkbExactRealResidual k α A φ x : ℂ) + Complex.I * (wkbImagResidual k α A φ x : ℂ) := by
  rw [laplacian_wkbField hA hφ, wkbField_def]
  set E₁ := Complex.exp (Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)))
  set E₂ := Complex.exp (-Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)))
  have hE : E₁ * E₂ = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)) + -Complex.I * ((φ x : ℂ) + (θ₀ : ℂ)) = 0 := by
      ring
    rw [h0, Complex.exp_zero]
  have hfactor :
      (((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2 * ((A x : ℂ) * E₁) +
        (((Δ A x - A x * ‖gradient φ x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x : ℝ) : ℂ)) * E₁) * E₂ =
      (((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2 * (A x : ℂ) +
        (((Δ A x - A x * ‖gradient φ x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * ⟪gradient A x, gradient φ x⟫ + A x * Δ φ x : ℝ) : ℂ))) *
        (E₁ * E₂) := by ring
  rw [hfactor, hE, mul_one, wkbExactRealResidual_def, wkbImagResidual_def]
  have hsq : ((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2 =
      ((k x ^ 2 - α x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * k x * α x : ℝ) : ℂ) := by
    push_cast
    calc ((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2
        = (k x : ℂ) ^ 2 + Complex.I ^ 2 * (α x : ℂ) ^ 2 +
            Complex.I * (2 * (k x : ℂ) * (α x : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hsq]
  push_cast
  ring

/-- At any $C^2$ point $x$, the homogeneous lossy Helmholtz equation
$((k(x) + i\alpha(x))^2 + \Delta) u(x) = 0$ for `wkbField A φ θ₀` is equivalent to simultaneous
vanishing of `wkbExactRealResidual` and `wkbImagResidual`. -/
theorem wkbField_helmholtz_eq_zero_iff (k α : EuclideanSpace ℝ (Fin d) → ℝ)
    {A φ : EuclideanSpace ℝ (Fin d) → ℝ} (θ₀ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hA : ContDiffAt ℝ 2 A x) (hφ : ContDiffAt ℝ 2 φ x) :
    ((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2 * wkbField A φ θ₀ x + Δ (wkbField A φ θ₀) x = 0 ↔
      wkbExactRealResidual k α A φ x = 0 ∧ wkbImagResidual k α A φ x = 0 := by
  have hexp_ne : Complex.exp (-Complex.I * ((φ x : ℂ) + (θ₀ : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_eq_zero_iff_right hexp_ne, wkbField_helmholtz_decomp k α θ₀ hA hφ, Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, add_zero, zero_add]

/-- Exact algebraic relation between `wkbExactRealResidual` and the small-absorption
`wkbRealResidual`: neglecting $\alpha^2$ drops precisely $-\alpha(x)^2 A(x)$. -/
theorem wkbExactRealResidual_eq_sub (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wkbExactRealResidual k α A φ x = wkbRealResidual k A φ x - α x ^ 2 * A x := by
  rw [wkbExactRealResidual_def, wkbRealResidual_def]
  ring

/-- Magnitude of the discrepancy between `wkbExactRealResidual` and `wkbRealResidual`. -/
theorem abs_wkbExactRealResidual_sub_wkbRealResidual (k α A φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |wkbExactRealResidual k α A φ x - wkbRealResidual k A φ x| = α x ^ 2 * |A x| := by
  rw [wkbExactRealResidual_eq_sub, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg _)]

/-- For unit wavenumber $k \equiv 1$, `IsDispersiveEikonalOn` coincides with
`EuclideanGeometry.IsEikonalOn`. -/
theorem isDispersiveEikonalOn_const_one_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} :
    IsDispersiveEikonalOn (fun _ ↦ 1) φ U ↔ EuclideanGeometry.IsEikonalOn φ U := by
  rw [isDispersiveEikonalOn_iff, EuclideanGeometry.isEikonalOn_iff]
  refine and_congr_right' (forall₂_congr fun x _ ↦ ?_)
  rw [one_pow, sq_eq_one_iff]
  exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg (gradient φ x)]), fun h ↦ Or.inl h⟩

/-- On a domain where $k \ge 0$, `IsDispersiveEikonalOn k φ U` is equivalent to differentiability
of $\varphi$ and $\|\nabla\varphi(x)\| = k(x)$ on $U$. -/
theorem isDispersiveEikonalOn_iff_norm_eq {k φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hk : ∀ x ∈ U, 0 ≤ k x) :
    IsDispersiveEikonalOn k φ U ↔
      DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ = k x := by
  rw [isDispersiveEikonalOn_iff]
  exact and_congr_right' (forall₂_congr fun x hx ↦ sq_eq_sq₀ (norm_nonneg _) (hk x hx))

/-- High-frequency eikonal discrepancy: whenever `wkbRealResidual k A φ x = 0` and $A(x) \ne 0$,
$\|\nabla\varphi(x)\|^2 - k(x)^2 = \Delta A(x) / A(x)$. -/
theorem norm_gradient_sq_sub_sq_of_wkbRealResidual_eq_zero
    {k A φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hres : wkbRealResidual k A φ x = 0) (hA : A x ≠ 0) :
    ‖gradient φ x‖ ^ 2 - k x ^ 2 = Δ A x / A x := by
  rw [wkbRealResidual_def] at hres
  rw [eq_div_iff hA]
  linarith

/-- When $\Delta A(x) = 0$ and $A(x) \ne 0$, vanishing of `wkbRealResidual` is equivalent to the
dispersive eikonal identity $\|\nabla\varphi(x)\|^2 = k(x)^2$. -/
theorem wkbRealResidual_eq_zero_iff_of_laplacian_eq_zero
    {k A φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hlap : Δ A x = 0) (hA : A x ≠ 0) :
    wkbRealResidual k A φ x = 0 ↔ ‖gradient φ x‖ ^ 2 = k x ^ 2 := by
  rw [wkbRealResidual_def, hlap, add_zero]
  constructor
  · intro h
    have hmul : A x * (k x ^ 2 - ‖gradient φ x‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hA
    · linarith
  · intro h
    rw [h, mul_comm, sub_self]

/-- Non-vacuity benchmark: a damped plane wave $A(x) = \exp(-\alpha_0 \langle u, x\rangle)$,
$\varphi(x) = k_0 \langle u, x\rangle$ along any unit vector $\|u\| = 1$ simultaneously has
vanishing `wkbExactRealResidual` and `wkbImagResidual` and solves the exact lossy Helmholtz
equation $((k_0 + i\alpha_0)^2 + \Delta) u(x) = 0$ everywhere on $\mathbb{R}^d$. -/
theorem dampedPlaneWave_helmholtz_eq_zero {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (k₀ α₀ θ₀ : ℝ) :
    (∀ x, wkbExactRealResidual (fun _ ↦ k₀) (fun _ ↦ α₀)
        (fun y ↦ Real.exp (-α₀ * ⟪u, y⟫)) (fun y ↦ k₀ * ⟪u, y⟫) x = 0) ∧
      (∀ x, wkbImagResidual (fun _ ↦ k₀) (fun _ ↦ α₀)
        (fun y ↦ Real.exp (-α₀ * ⟪u, y⟫)) (fun y ↦ k₀ * ⟪u, y⟫) x = 0) ∧
      ∀ x, ((k₀ : ℂ) + Complex.I * (α₀ : ℂ)) ^ 2 *
          wkbField (fun y ↦ Real.exp (-α₀ * ⟪u, y⟫)) (fun y ↦ k₀ * ⟪u, y⟫) θ₀ x +
        Δ (wkbField (fun y ↦ Real.exp (-α₀ * ⟪u, y⟫)) (fun y ↦ k₀ * ⟪u, y⟫) θ₀) x = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ u
  let A : EuclideanSpace ℝ (Fin d) → ℝ := (fun t ↦ Real.exp (-α₀ * t)) ∘ L
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := (fun t ↦ k₀ * t) ∘ L
  have hL_grad : ∀ x, gradient L x = u := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, L.fderiv, innerSL_apply_apply]
  have hL_lap : ∀ x, Δ (⇑L) x = 0 := fun x ↦ by
    have h1 := (contDiff_id (E := EuclideanSpace ℝ (Fin d))).contDiffAt (x := x)
      |>.laplacian_CLM_comp_left (l := L)
    have hid : Δ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
      have hid2 : ∀ y, iteratedFDeriv ℝ 2
          (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y = 0 := by
        intro y
        change iteratedFDeriv ℝ 2 (⇑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y = 0
        rw [iteratedFDeriv_succ_eq_comp_right]
        ext m
        have hconst : fderiv ℝ (⇑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) =
            fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
          funext fun z ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).fderiv
        rw [hconst]
        simp [iteratedFDeriv_const_of_ne]
      have hstd := congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) x
      simp [hstd, hid2]
    have h2 : Δ (⇑L ∘ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) x =
        L (Δ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) := h1
    rw [hid, map_zero] at h2
    exact h2
  have hφ_C2 : ContDiff ℝ 2 φ := (contDiff_const.mul contDiff_id).comp L.contDiff
  have hA_C2 : ContDiff ℝ 2 A :=
    ((contDiff_const.mul contDiff_id).exp).comp L.contDiff
  have hgrad_φ : ∀ x, gradient φ x = k₀ • u := fun x ↦ by
    let gφ : ℝ → ℝ := fun t ↦ k₀ * t
    have hgφ_diff : DifferentiableAt ℝ gφ (L x) :=
      ((differentiable_const k₀).mul differentiable_id) (L x)
    have hder1 : deriv gφ (L x) = k₀ := by
      have hd : HasDerivAt gφ (k₀ * 1) (L x) := (hasDerivAt_id (L x)).const_mul k₀
      simpa only [mul_one] using hd.deriv
    change gradient (gφ ∘ ⇑L) x = k₀ • u
    rw [gradient_comp_scalar hgφ_diff L.differentiableAt, hder1, hL_grad]
  have hlap_φ : ∀ x, Δ φ x = 0 := fun x ↦ by
    let gφ : ℝ → ℝ := fun t ↦ k₀ * t
    have hgφ_C2 : ContDiffAt ℝ 2 gφ (L x) := (contDiff_const.mul contDiff_id).contDiffAt
    change Δ (gφ ∘ ⇑L) x = 0
    rw [hgφ_C2.laplacian_comp L.contDiff.contDiffAt]
    have hder1 : deriv gφ (L x) = k₀ := by
      have hd : HasDerivAt gφ (k₀ * 1) (L x) := (hasDerivAt_id (L x)).const_mul k₀
      simpa only [mul_one] using hd.deriv
    have hder2 : deriv (deriv gφ) (L x) = 0 := by
      have hfn : deriv gφ = fun _ ↦ k₀ := funext fun t ↦ by
        have hd : HasDerivAt gφ (k₀ * 1) t := (hasDerivAt_id t).const_mul k₀
        simpa only [mul_one] using hd.deriv
      rw [hfn, deriv_const]
    rw [hder1, hder2, hL_lap, zero_mul, mul_zero, add_zero]
  have hF_deriv : ∀ t, deriv (fun s ↦ Real.exp (-α₀ * s)) t = -α₀ * Real.exp (-α₀ * t) := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ Real.exp (-α₀ * s)) (Real.exp (-α₀ * t) * (-α₀ * 1)) t :=
      (Real.hasDerivAt_exp (-α₀ * t)).comp t ((hasDerivAt_id t).const_mul (-α₀))
    simpa [mul_comm] using hd.deriv
  have hF_deriv2 : ∀ t, deriv (deriv (fun s ↦ Real.exp (-α₀ * s))) t =
      α₀ ^ 2 * Real.exp (-α₀ * t) := fun t ↦ by
    rw [funext hF_deriv, deriv_const_mul_field, hF_deriv]
    ring
  have hgrad_A : ∀ x, gradient A x = (-α₀ * A x) • u := fun x ↦ by
    let gA : ℝ → ℝ := fun t ↦ Real.exp (-α₀ * t)
    change gradient (gA ∘ ⇑L) x = (-α₀ * A x) • u
    have hgA_diff : DifferentiableAt ℝ gA (L x) :=
      (Real.differentiable_exp.comp ((differentiable_const (-α₀)).mul differentiable_id)) (L x)
    rw [gradient_comp_scalar hgA_diff L.differentiableAt, hF_deriv, hL_grad]
    rfl
  have hlap_A : ∀ x, Δ A x = α₀ ^ 2 * A x := fun x ↦ by
    let gA : ℝ → ℝ := fun t ↦ Real.exp (-α₀ * t)
    have hgA_C2 : ContDiffAt ℝ 2 gA (L x) := ((contDiff_const.mul contDiff_id).exp).contDiffAt
    change Δ (gA ∘ ⇑L) x = α₀ ^ 2 * A x
    rw [hgA_C2.laplacian_comp L.contDiff.contDiffAt, hF_deriv2, hF_deriv, hL_grad, hu, one_pow,
      mul_one, hL_lap, mul_zero, add_zero]
    rfl
  have hreal : ∀ x, wkbExactRealResidual (fun _ ↦ k₀) (fun _ ↦ α₀) A φ x = 0 := fun x ↦ by
    rw [wkbExactRealResidual_def, hlap_A, hgrad_φ, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs]
    ring
  have himag : ∀ x, wkbImagResidual (fun _ ↦ k₀) (fun _ ↦ α₀) A φ x = 0 := fun x ↦ by
    rw [wkbImagResidual_def, hgrad_A, hgrad_φ, hlap_φ, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, mul_zero, add_zero]
    ring
  refine ⟨hreal, himag, fun x ↦ ?_⟩
  exact (wkbField_helmholtz_eq_zero_iff (fun _ ↦ k₀) (fun _ ↦ α₀) θ₀
    hA_C2.contDiffAt hφ_C2.contDiffAt).mpr ⟨hreal x, himag x⟩

end WKBHelmholtz

/-! ### Sections 3.4.2–3.4.4: Arc-Length Rays, Phase Integrals & Ray Absorption -/

section RaysPhaseAbsorption

variable {d : ℕ}

/-- Arc-length parameterized ray $\gamma \colon [0, L] \to \mathbb{R}^d$ ($L \ge 0$) joining an
emission point $x_e = \gamma(0)$ to $x = \gamma(L)$ with $C^1$ regularity, unit speed
$\|\gamma'(s)\| = 1$, and zero-locus membership $f(\gamma(s)) = 0$ along $[0, L]$. -/
def IsArcLengthRayOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_e x : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) : Prop :=
  0 ≤ L ∧ γ 0 = x_e ∧ γ L = x ∧ ContDiffOn ℝ 1 γ (Icc 0 L) ∧
    (∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) ∧ ∀ s ∈ Icc 0 L, f (γ s) = 0

lemma isArcLengthRayOn_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_e x : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IsArcLengthRayOn f x_e x γ L =
      (0 ≤ L ∧ γ 0 = x_e ∧ γ L = x ∧ ContDiffOn ℝ 1 γ (Icc 0 L) ∧
        (∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) ∧ ∀ s ∈ Icc 0 L, f (γ s) = 0) := rfl

@[simp, grind =]
lemma isArcLengthRayOn_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_e x : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L : ℝ} :
    IsArcLengthRayOn f x_e x γ L ↔
      0 ≤ L ∧ γ 0 = x_e ∧ γ L = x ∧ ContDiffOn ℝ 1 γ (Icc 0 L) ∧
        (∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) ∧ ∀ s ∈ Icc 0 L, f (γ s) = 0 := Iff.rfl

/-- Unit speed along `[0, L]` forces two-sided differentiability of `γ` at every point of `[0, L]`,
ruling out Mathlib's `deriv = 0` non-differentiable default. -/
theorem IsArcLengthRayOn.differentiableAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_e x : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hray : IsArcLengthRayOn f x_e x γ L) {s : ℝ} (hs : s ∈ Icc 0 L) :
    DifferentiableAt ℝ γ s := by
  by_contra hnd
  have h0 : ‖deriv γ s‖ = 0 := by rw [deriv_zero_of_not_differentiableAt hnd, norm_zero]
  linarith [hray.2.2.2.2.1 s hs]

/-- For an arc-length ray `IsArcLengthRayOn f x_e x γ L`, the physical arc-length integral
$\int_0^L \|\gamma'(s)\|\,ds$ equals $L$. -/
theorem IsArcLengthRayOn.arcLength_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_e x : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hray : IsArcLengthRayOn f x_e x γ L) :
    (∫ s in (0 : ℝ)..L, ‖deriv γ s‖) = L := by
  have hcongr : ∫ s in (0 : ℝ)..L, ‖deriv γ s‖ = ∫ _ in (0 : ℝ)..L, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ hray.2.2.2.2.1 s (by rwa [uIcc_of_le hray.1] at hs)
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Line-integral phase $\int_0^L \langle \mathbf{k}(\gamma(s)), \gamma'(s)\rangle\,ds + \varphi_e$
along a parameterized ray $\gamma$. -/
noncomputable def rayPhaseLineIntegral
    (kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..L, ⟪kVec (γ s), deriv γ s⟫) + φ_e

lemma rayPhaseLineIntegral_def (kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) :
    rayPhaseLineIntegral kVec γ L φ_e = (∫ s in (0 : ℝ)..L, ⟪kVec (γ s), deriv γ s⟫) + φ_e := rfl

@[grind =]
lemma rayPhaseLineIntegral_apply (kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) :
    rayPhaseLineIntegral kVec γ L φ_e = (∫ s in (0 : ℝ)..L, ⟪kVec (γ s), deriv γ s⟫) + φ_e := rfl

@[simp]
lemma rayPhaseLineIntegral_zero (kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (φ_e : ℝ) :
    rayPhaseLineIntegral kVec γ 0 φ_e = φ_e := by
  simp [rayPhaseLineIntegral_apply]

/-- Scalar wavenumber phase integral $\int_0^L k(\gamma(s))\,ds + \varphi_e$
along a ray $\gamma$. -/
noncomputable def rayScalarPhaseIntegral (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..L, k (γ s)) + φ_e

lemma rayScalarPhaseIntegral_def (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) :
    rayScalarPhaseIntegral k γ L φ_e = (∫ s in (0 : ℝ)..L, k (γ s)) + φ_e := rfl

@[grind =]
lemma rayScalarPhaseIntegral_apply (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) :
    rayScalarPhaseIntegral k γ L φ_e = (∫ s in (0 : ℝ)..L, k (γ s)) + φ_e := rfl

@[simp]
lemma rayScalarPhaseIntegral_zero (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (φ_e : ℝ) :
    rayScalarPhaseIntegral k γ 0 φ_e = φ_e := by
  simp [rayScalarPhaseIntegral_apply]

/-- When the wavevector $\mathbf{k}(\gamma(s)) = k(\gamma(s))\,\gamma'(s)$ is parallel to a
unit-speed ray $\gamma$, the vector line integral `rayPhaseLineIntegral` equals the scalar integral
`rayScalarPhaseIntegral`. -/
theorem rayPhaseLineIntegral_eq_rayScalarPhaseIntegral
    {kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L φ_e : ℝ}
    (htan : ∀ s ∈ [[(0 : ℝ), L]], kVec (γ s) = k (γ s) • deriv γ s)
    (hunit : ∀ s ∈ [[(0 : ℝ), L]], ‖deriv γ s‖ = 1) :
    rayPhaseLineIntegral kVec γ L φ_e = rayScalarPhaseIntegral k γ L φ_e := by
  rw [rayPhaseLineIntegral_def, rayScalarPhaseIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [htan s hs, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit s hs, one_pow, mul_one]

/-- Specialization of `rayPhaseLineIntegral_eq_rayScalarPhaseIntegral` to an `IsArcLengthRayOn`
curve. -/
theorem IsArcLengthRayOn.rayPhaseLineIntegral_eq_rayScalarPhaseIntegral
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x_e x : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hray : IsArcLengthRayOn f x_e x γ L)
    {kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (φ_e : ℝ)
    (htan : ∀ s ∈ Icc 0 L, kVec (γ s) = k (γ s) • deriv γ s) :
    rayPhaseLineIntegral kVec γ L φ_e = rayScalarPhaseIntegral k γ L φ_e :=
  Papers.arxiv_2105_14098.rayPhaseLineIntegral_eq_rayScalarPhaseIntegral
    (fun s hs ↦ htan s (by rwa [uIcc_of_le hray.1] at hs))
    (fun s hs ↦ hray.2.2.2.2.1 s (by rwa [uIcc_of_le hray.1] at hs))

/-- Fundamental theorem of calculus along a ray: integrating $\mathbf{k} = \nabla\varphi$ along a
differentiable ray $\gamma$ from $x_e = \gamma(0)$ to $x = \gamma(L)$ recovers $\varphi(x)$. -/
theorem rayPhaseLineIntegral_gradient_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {x_e x : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (h0 : γ 0 = x_e) (hL : γ L = x)
    (hφ_diff : ∀ s ∈ [[(0 : ℝ), L]], DifferentiableAt ℝ φ (γ s))
    (hφ_cont : ContinuousOn (fun s ↦ gradient φ (γ s)) [[(0 : ℝ), L]])
    (hγ_diff : ∀ s ∈ [[(0 : ℝ), L]], DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) [[(0 : ℝ), L]]) :
    rayPhaseLineIntegral (gradient φ) γ L (φ x_e) = φ x := by
  rw [rayPhaseLineIntegral_def]
  have hderiv : ∀ s ∈ [[(0 : ℝ), L]],
      HasDerivAt (fun t ↦ φ (γ t)) ⟪gradient φ (γ s), deriv γ s⟫ s := fun s hs ↦ by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hφ_diff s hs).hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hγ_diff s hs).hasDerivAt
  have hint : IntervalIntegrable (fun s ↦ ⟪gradient φ (γ s), deriv γ s⟫) volume 0 L :=
    (hφ_cont.inner hγ_cont).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, h0, hL, sub_add_cancel]

/-- Open-domain $C^1$ corollary of `rayPhaseLineIntegral_gradient_eq`. -/
theorem rayPhaseLineIntegral_gradient_eq_of_isOpen {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {x_e x : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (h0 : γ 0 = x_e) (hL : γ L = x) (hγU : ∀ s ∈ [[(0 : ℝ), L]], γ s ∈ U) :
    rayPhaseLineIntegral (gradient φ) γ L (φ x_e) = φ x := by
  have hfd_cont : ContinuousOn (fderiv ℝ φ) U :=
    (hφ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  have hgrad_cont : ContinuousOn (gradient φ) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hfd_cont
  refine rayPhaseLineIntegral_gradient_eq h0 hL
    (fun s hs ↦ (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hγU s hs)))
    (hgrad_cont.comp hγ.continuous.continuousOn hγU)
    (fun s _ ↦ (hγ.differentiable one_ne_zero) s)
    (hγ.continuous_deriv le_rfl).continuousOn

/-- In a homogeneous medium $k \equiv k_0$, `rayScalarPhaseIntegral` reduces to $k_0 L + \varphi_e$,
recovering $\varphi_0(x; x_e) = k_0 \|x - x_e\|$ when $L = \|x - x_e\|$ and $\varphi_e = 0$. -/
theorem rayScalarPhaseIntegral_const (k₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L φ_e : ℝ) :
    rayScalarPhaseIntegral (fun _ ↦ k₀) γ L φ_e = k₀ * L + φ_e := by
  rw [rayScalarPhaseIntegral_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Factored WKB amplitude $A(x) = A_{\mathrm{abs}}(x) A_{\mathrm{geom}}(x)$ into absorptive decay
and geometric/refractive spreading. -/
def rayTotalAmplitude (A_abs A_geom : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  A_abs x * A_geom x

lemma rayTotalAmplitude_def (A_abs A_geom : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rayTotalAmplitude A_abs A_geom x = A_abs x * A_geom x := rfl

@[simp, grind =]
lemma rayTotalAmplitude_apply (A_abs A_geom : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rayTotalAmplitude A_abs A_geom x = A_abs x * A_geom x := rfl

/-- Homogeneous medium absorption factor $\exp(-\langle \mathbf{k}_i, x - x_e\rangle)$. -/
noncomputable def homogAbsorptionFactor (k_i x x_e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-⟪k_i, x - x_e⟫)

lemma homogAbsorptionFactor_def (k_i x x_e : EuclideanSpace ℝ (Fin d)) :
    homogAbsorptionFactor k_i x x_e = Real.exp (-⟪k_i, x - x_e⟫) := rfl

@[grind =]
lemma homogAbsorptionFactor_apply (k_i x x_e : EuclideanSpace ℝ (Fin d)) :
    homogAbsorptionFactor k_i x x_e = Real.exp (-⟪k_i, x - x_e⟫) := rfl

@[simp]
lemma homogAbsorptionFactor_self (k_i x_e : EuclideanSpace ℝ (Fin d)) :
    homogAbsorptionFactor k_i x_e x_e = 1 := by
  simp [homogAbsorptionFactor_apply]

/-- Vector line-integral absorption factor $\exp(-\int_0^L \langle \mathbf{k}_i(\gamma(s)),
\gamma'(s)\rangle\,ds)$ along a ray $\gamma$. -/
noncomputable def rayAbsorptionLineIntegral
    (k_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..L, ⟪k_i (γ s), deriv γ s⟫)

lemma rayAbsorptionLineIntegral_def (k_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    rayAbsorptionLineIntegral k_i γ L = Real.exp (-∫ s in (0 : ℝ)..L, ⟪k_i (γ s), deriv γ s⟫) :=
  rfl

@[simp, grind =]
lemma rayAbsorptionLineIntegral_apply (k_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    rayAbsorptionLineIntegral k_i γ L = Real.exp (-∫ s in (0 : ℝ)..L, ⟪k_i (γ s), deriv γ s⟫) :=
  rfl

/-- Scalar ray absorption factor $\exp(-\int_0^L \alpha(\gamma(s))\,ds)$ along an arc-length ray. -/
noncomputable def rayAbsorptionFactor (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..L, α (γ s))

lemma rayAbsorptionFactor_def (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    rayAbsorptionFactor α γ L = Real.exp (-∫ s in (0 : ℝ)..L, α (γ s)) := rfl

@[grind =]
lemma rayAbsorptionFactor_apply (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    rayAbsorptionFactor α γ L = Real.exp (-∫ s in (0 : ℝ)..L, α (γ s)) := rfl

@[simp]
lemma rayAbsorptionFactor_zero (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    rayAbsorptionFactor α γ 0 = 1 := by
  simp [rayAbsorptionFactor_apply]

/-- The ray absorption factor is strictly positive everywhere. -/
theorem rayAbsorptionFactor_pos (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    0 < rayAbsorptionFactor α γ L := by
  rw [rayAbsorptionFactor_def]
  exact Real.exp_pos _

/-- For $L \ge 0$ and nonnegative absorption $\alpha(\gamma(s)) \ge 0$ on $[0, L]$, the ray
absorption factor satisfies `rayAbsorptionFactor α γ L ≤ 1`. -/
theorem rayAbsorptionFactor_le_one {α : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
    (hα : ∀ s ∈ Icc 0 L, 0 ≤ α (γ s)) :
    rayAbsorptionFactor α γ L ≤ 1 := by
  rw [rayAbsorptionFactor_def, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact intervalIntegral.integral_nonneg hL hα

/-- Along a unit-speed ray tangent to $\mathbf{k}$ with $\mathbf{k}_i = (\alpha / k)\mathbf{k}$ and
$k \ne 0$, `rayAbsorptionLineIntegral` reduces to `rayAbsorptionFactor`. -/
theorem rayAbsorptionLineIntegral_eq_rayAbsorptionFactor
    {k_i kVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α k : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hki : ∀ s ∈ [[(0 : ℝ), L]], k_i (γ s) = (α (γ s) / k (γ s)) • kVec (γ s))
    (htan : ∀ s ∈ [[(0 : ℝ), L]], kVec (γ s) = k (γ s) • deriv γ s)
    (hk : ∀ s ∈ [[(0 : ℝ), L]], k (γ s) ≠ 0)
    (hunit : ∀ s ∈ [[(0 : ℝ), L]], ‖deriv γ s‖ = 1) :
    rayAbsorptionLineIntegral k_i γ L = rayAbsorptionFactor α γ L := by
  rw [rayAbsorptionLineIntegral_def, rayAbsorptionFactor_def]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [hki s hs, htan s hs, smul_smul, div_mul_cancel₀ _ (hk s hs), real_inner_smul_left,
    real_inner_self_eq_norm_sq, hunit s hs, one_pow, mul_one]

/-- On a straight unit-speed ray $\gamma(s) = x_e + s\,\mathrm{dir}$ ($\|\mathrm{dir}\| = 1$) in a
homogeneous medium with constant absorption $\alpha_0$ and imaginary wavevector
$\mathbf{k}_i = \alpha_0\,\mathrm{dir}$, `rayAbsorptionFactor` agrees identically with
`homogAbsorptionFactor`. -/
theorem rayAbsorptionFactor_straight_eq_homogAbsorptionFactor (α₀ : ℝ)
    {x_e dir : EuclideanSpace ℝ (Fin d)} (hdir : ‖dir‖ = 1) (L : ℝ) :
    rayAbsorptionFactor (fun _ ↦ α₀) (fun s ↦ x_e + s • dir) L =
      homogAbsorptionFactor (α₀ • dir) (x_e + L • dir) x_e := by
  rw [rayAbsorptionFactor_def, homogAbsorptionFactor_def, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hdir, one_pow, mul_one, mul_comm L α₀]

end RaysPhaseAbsorption

/-! ### Sections 3.4.5–3.4.6: Absorption Cancellation, Transport Equation & Green's Law -/

section TransportAndGreensLaw

variable {d : ℕ}

/-- Exponential attenuation identity: if $A_{\mathrm{abs}}(y) = \exp(-\psi(y))$ with
$\nabla\psi(x) = (\alpha(x)/k(x))\,\nabla\varphi(x)$, then
$\nabla A_{\mathrm{abs}}(x) = -(\alpha(x)/k(x))\,A_{\mathrm{abs}}(x)\,\nabla\varphi(x)$. -/
theorem gradient_exp_neg_of_gradient_eq {ψ α k φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ ψ x)
    (hgrad : gradient ψ x = (α x / k x) • gradient φ x) :
    gradient (fun y ↦ Real.exp (-ψ y)) x =
      -(α x / k x) • (Real.exp (-ψ x) • gradient φ x) := by
  have hcomp : (fun y ↦ Real.exp (-ψ y)) = (fun t ↦ Real.exp (-t)) ∘ ψ := rfl
  have hder : deriv (fun t ↦ Real.exp (-t)) (ψ x) = -Real.exp (-ψ x) := by
    have hd : HasDerivAt (fun t ↦ Real.exp (-t)) (Real.exp (-ψ x) * (-1)) (ψ x) :=
      (Real.hasDerivAt_exp (-ψ x)).comp (ψ x) (hasDerivAt_id (ψ x)).neg
    simpa using hd.deriv
  have hdiff : DifferentiableAt ℝ (fun t ↦ Real.exp (-t)) (ψ x) :=
    (Real.differentiable_exp.comp differentiable_neg) (ψ x)
  rw [hcomp, gradient_comp_scalar hdiff hψ, hder, hgrad, smul_smul, smul_smul]
  congr 1
  ring

/-- Exact absorption cancellation in `wkbImagResidual`: substituting
$A = A_{\mathrm{abs}} A_{\mathrm{geom}}$ with
$\nabla A_{\mathrm{abs}}(x) = -(\alpha(x)/k(x)) A_{\mathrm{abs}}(x)\nabla\varphi(x)$ and
$\|\nabla\varphi(x)\|^2 = k(x)^2$ ($k(x) \ne 0$) cancels the $2 k \alpha A$ absorption term,
isolating the lossless geometric transport factor. -/
theorem wkbImagResidual_mul_eq {k α A_abs A_geom φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hA_abs : DifferentiableAt ℝ A_abs x)
    (hA_geom : DifferentiableAt ℝ A_geom x)
    (hgrad_abs : gradient A_abs x = -(α x / k x) • (A_abs x • gradient φ x))
    (heik : ‖gradient φ x‖ ^ 2 = k x ^ 2) (hk : k x ≠ 0) :
    wkbImagResidual k α (fun y ↦ A_abs y * A_geom y) φ x =
      A_abs x * (2 * ⟪gradient A_geom x, gradient φ x⟫ + A_geom x * Δ φ x) := by
  rw [wkbImagResidual_def, gradient_fun_mul hA_abs hA_geom, hgrad_abs, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, heik]
  have hcancel : (-(α x / k x)) * (A_abs x * k x ^ 2) = -(k x * α x * A_abs x) := by
    field_simp [hk]
  rw [hcancel]
  ring

/-- Reformulation of `wkbImagResidual_mul_eq` in terms of `rayTotalAmplitude`. -/
theorem wkbImagResidual_rayTotalAmplitude_eq {k α A_abs A_geom φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hA_abs : DifferentiableAt ℝ A_abs x)
    (hA_geom : DifferentiableAt ℝ A_geom x)
    (hgrad_abs : gradient A_abs x = -(α x / k x) • (A_abs x • gradient φ x))
    (heik : ‖gradient φ x‖ ^ 2 = k x ^ 2) (hk : k x ≠ 0) :
    wkbImagResidual k α (rayTotalAmplitude A_abs A_geom) φ x =
      A_abs x * (2 * ⟪gradient A_geom x, gradient φ x⟫ + A_geom x * Δ φ x) :=
  wkbImagResidual_mul_eq hA_abs hA_geom hgrad_abs heik hk

/-- For any $C^2$ scalar function $\varphi$ at $x \in \mathbb{R}^d$, the Euclidean divergence of
$\nabla\varphi$ equals the Laplacian $\Delta\varphi(x)$. -/
theorem euclideanDiv_gradient_eq_laplacian {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    EuclideanGeometry.euclideanDiv (gradient φ) x = Δ φ x := by
  have hg : DifferentiableAt ℝ (gradient φ) x := differentiableAt_gradient_of_contDiffAt_two hφ
  rw [EuclideanGeometry.euclideanDiv_eq_sum_inner hg,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ← EuclideanGeometry.stdBasisVec_eq_basisFun]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  have hcomp : fderiv ℝ φ = L ∘ gradient φ := by
    ext y v
    change (fderiv ℝ φ y) v =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ y)) v
    rw [toDual_gradient]
  have hfd : HasFDerivAt (fderiv ℝ φ) (L.comp (fderiv ℝ (gradient φ) x)) x := by
    rw [hcomp]; exact L.hasFDerivAt.comp x hg.hasFDerivAt
  rw [hfd.fderiv, real_inner_comm]
  rfl

/-- Euclidean divergence identity for the geometric spreading flux:
$\nabla \cdot (A_{\mathrm{geom}}^2 \nabla\varphi)(x) = A_{\mathrm{geom}}(x)
(2\langle \nabla A_{\mathrm{geom}}(x), \nabla\varphi(x)\rangle +
A_{\mathrm{geom}}(x)\Delta\varphi(x))$. -/
theorem euclideanDiv_sq_smul_gradient {A_geom φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A_geom x)
    (hφ : ContDiffAt ℝ 2 φ x) :
    EuclideanGeometry.euclideanDiv (fun y ↦ (A_geom y ^ 2) • gradient φ y) x =
      A_geom x * (2 * ⟪gradient A_geom x, gradient φ x⟫ + A_geom x * Δ φ x) := by
  have hA2 : DifferentiableAt ℝ (fun y ↦ A_geom y ^ 2) x := hA.pow 2
  have hg : DifferentiableAt ℝ (gradient φ) x := differentiableAt_gradient_of_contDiffAt_two hφ
  have htr : EuclideanGeometry.euclideanDiv (fun y ↦ (A_geom y ^ 2) • gradient φ y) x =
      (A_geom x ^ 2) * EuclideanGeometry.euclideanDiv (gradient φ) x +
        fderiv ℝ (fun y ↦ A_geom y ^ 2) x (gradient φ x) := by
    have h1 := EuclideanGeometry.euclideanDiv_eq_trace (F := fun y ↦ (A_geom y ^ 2) • gradient φ y)
      (hA2.smul hg)
    have h2 := EuclideanGeometry.euclideanDiv_eq_trace (F := gradient φ) hg
    have h3 := TauCeti.trace_fderiv_smul hA2 hg
    rw [h1, h3, ← h2]
  rw [htr, euclideanDiv_gradient_eq_laplacian hφ]
  have hsq : (fun y ↦ A_geom y ^ 2) = fun y ↦ A_geom y * A_geom y := funext fun y ↦ sq (A_geom y)
  have hfderiv_sq : fderiv ℝ (fun y ↦ A_geom y ^ 2) x (gradient φ x) =
      2 * A_geom x * ⟪gradient A_geom x, gradient φ x⟫ := by
    rw [hsq, fderiv_fun_mul hA hA]
    simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left]
    ring
  rw [hfderiv_sq]
  ring

/-- When $A_{\mathrm{abs}}(x) \ne 0$, vanishing of `wkbImagResidual` for
$A_{\mathrm{abs}} A_{\mathrm{geom}}$ unconditionally implies the transport equation
$\nabla \cdot (A_{\mathrm{geom}}^2 \nabla\varphi)(x) = 0$. -/
theorem euclideanDiv_sq_smul_gradient_eq_zero_of_wkbImagResidual_eq_zero
    {k α A_abs A_geom φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hA_abs : DifferentiableAt ℝ A_abs x) (hA_geom : DifferentiableAt ℝ A_geom x)
    (hφ : ContDiffAt ℝ 2 φ x)
    (hgrad_abs : gradient A_abs x = -(α x / k x) • (A_abs x • gradient φ x))
    (heik : ‖gradient φ x‖ ^ 2 = k x ^ 2) (hk : k x ≠ 0) (hA_abs_ne : A_abs x ≠ 0)
    (himag : wkbImagResidual k α (fun y ↦ A_abs y * A_geom y) φ x = 0) :
    EuclideanGeometry.euclideanDiv (fun y ↦ (A_geom y ^ 2) • gradient φ y) x = 0 := by
  rw [wkbImagResidual_mul_eq hA_abs hA_geom hgrad_abs heik hk, mul_eq_zero] at himag
  rw [euclideanDiv_sq_smul_gradient hA_geom hφ, himag.resolve_left hA_abs_ne, mul_zero]

/-- When both $A_{\mathrm{abs}}(x) \ne 0$ and $A_{\mathrm{geom}}(x) \ne 0$, vanishing of
`wkbImagResidual` is equivalent to the transport equation
$\nabla \cdot (A_{\mathrm{geom}}^2 \nabla\varphi)(x) = 0$. -/
theorem wkbImagResidual_eq_zero_iff_euclideanDiv_eq_zero
    {k α A_abs A_geom φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hA_abs : DifferentiableAt ℝ A_abs x) (hA_geom : DifferentiableAt ℝ A_geom x)
    (hφ : ContDiffAt ℝ 2 φ x)
    (hgrad_abs : gradient A_abs x = -(α x / k x) • (A_abs x • gradient φ x))
    (heik : ‖gradient φ x‖ ^ 2 = k x ^ 2) (hk : k x ≠ 0)
    (hA_abs_ne : A_abs x ≠ 0) (hA_geom_ne : A_geom x ≠ 0) :
    wkbImagResidual k α (fun y ↦ A_abs y * A_geom y) φ x = 0 ↔
      EuclideanGeometry.euclideanDiv (fun y ↦ (A_geom y ^ 2) • gradient φ y) x = 0 := by
  rw [wkbImagResidual_mul_eq hA_abs hA_geom hgrad_abs heik hk,
    euclideanDiv_sq_smul_gradient hA_geom hφ, mul_eq_zero_iff_left hA_abs_ne,
    mul_eq_zero_iff_left hA_geom_ne]

/-- Acoustic ray-tube flux $A_{\mathrm{geom}}(x)^2 \frac{S(x)}{\rho(x) c(x)}$ conserved along a
ray tube of cross-sectional area $S$, density $\rho$, and sound speed $c$. -/
noncomputable def rayTubeFlux (A_geom S ρ c : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  A_geom x ^ 2 * (S x / (ρ x * c x))

lemma rayTubeFlux_def (A_geom S ρ c : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rayTubeFlux A_geom S ρ c x = A_geom x ^ 2 * (S x / (ρ x * c x)) := rfl

@[simp, grind =]
lemma rayTubeFlux_apply (A_geom S ρ c : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rayTubeFlux A_geom S ρ c x = A_geom x ^ 2 * (S x / (ρ x * c x)) := rfl

/-- Green's law formula computing the geometric amplitude at $x$ from a reference point
$x_{\mathrm{ref}}$ and reference amplitude $A_{\mathrm{ref}}$ via
$\sqrt{\frac{S(x_{\mathrm{ref}})/(\rho(x_{\mathrm{ref}}) c(x_{\mathrm{ref}}))}{S(x)/(\rho(x) c(x))}}
\,A_{\mathrm{ref}}$. -/
noncomputable def greensLawAmplitude (S ρ c : EuclideanSpace ℝ (Fin d) → ℝ)
    (A_ref : ℝ) (x_ref x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((S x_ref / (ρ x_ref * c x_ref)) / (S x / (ρ x * c x))) * A_ref

lemma greensLawAmplitude_def (S ρ c : EuclideanSpace ℝ (Fin d) → ℝ)
    (A_ref : ℝ) (x_ref x : EuclideanSpace ℝ (Fin d)) :
    greensLawAmplitude S ρ c A_ref x_ref x =
      Real.sqrt ((S x_ref / (ρ x_ref * c x_ref)) / (S x / (ρ x * c x))) * A_ref := rfl

@[simp, grind =]
lemma greensLawAmplitude_apply (S ρ c : EuclideanSpace ℝ (Fin d) → ℝ)
    (A_ref : ℝ) (x_ref x : EuclideanSpace ℝ (Fin d)) :
    greensLawAmplitude S ρ c A_ref x_ref x =
      Real.sqrt ((S x_ref / (ρ x_ref * c x_ref)) / (S x / (ρ x * c x))) * A_ref := rfl

/-- For positive ray-tube area $S$, density $\rho$, and sound speed $c$ and nonnegative amplitudes,
ray-tube flux conservation between $x_{\mathrm{ref}}$ and $x$ is equivalent to Green's law. -/
theorem rayTubeFlux_eq_iff_eq_greensLawAmplitude
    {A_geom S ρ c : EuclideanSpace ℝ (Fin d) → ℝ} {x_ref x : EuclideanSpace ℝ (Fin d)}
    (hSx : 0 < S x) (hρx : 0 < ρ x) (hcx : 0 < c x)
    (hSr : 0 < S x_ref) (hρr : 0 < ρ x_ref) (hcr : 0 < c x_ref)
    (hAx : 0 ≤ A_geom x) (hAr : 0 ≤ A_geom x_ref) :
    rayTubeFlux A_geom S ρ c x = rayTubeFlux A_geom S ρ c x_ref ↔
      A_geom x = greensLawAmplitude S ρ c (A_geom x_ref) x_ref x := by
  rw [rayTubeFlux_def, rayTubeFlux_def, greensLawAmplitude_def]
  set wx := S x / (ρ x * c x)
  set wr := S x_ref / (ρ x_ref * c x_ref)
  have hwx : 0 < wx := div_pos hSx (mul_pos hρx hcx)
  have hwr : 0 < wr := div_pos hSr (mul_pos hρr hcr)
  have hratio : 0 ≤ wr / wx := div_nonneg hwr.le hwx.le
  constructor
  · intro hflux
    have hsq : A_geom x ^ 2 = (Real.sqrt (wr / wx) * A_geom x_ref) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hratio, div_mul_eq_mul_div, eq_div_iff hwx.ne']
      calc A_geom x ^ 2 * wx = A_geom x_ref ^ 2 * wr := hflux
        _ = wr * A_geom x_ref ^ 2 := mul_comm _ _
    exact (sq_eq_sq₀ hAx (mul_nonneg (Real.sqrt_nonneg _) hAr)).mp hsq
  · intro hEq
    rw [hEq, mul_pow, Real.sq_sqrt hratio, div_mul_eq_mul_div, div_mul_cancel₀ _ hwx.ne', mul_comm]

/-- Evaluating Green's law at $x = x_{\mathrm{ref}}$ with positive $S, \rho, c$ returns
$A_{\mathrm{ref}}$. -/
theorem greensLawAmplitude_self {S ρ c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (A_ref : ℝ) (hS : 0 < S x) (hρ : 0 < ρ x) (hc : 0 < c x) :
    greensLawAmplitude S ρ c A_ref x x = A_ref := by
  have hw : S x / (ρ x * c x) ≠ 0 := (div_pos hS (mul_pos hρ hc)).ne'
  rw [greensLawAmplitude_def, div_self hw, Real.sqrt_one, one_mul]

/-- Transitivity of Green's law across intermediate reference points $x_{\mathrm{ref1}} \to
x_{\mathrm{ref2}} \to x$ along a nonvanishing ray tube. -/
theorem greensLawAmplitude_trans {S ρ c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_ref1 x_ref2 x : EuclideanSpace ℝ (Fin d)} (A_ref : ℝ)
    (hS1 : 0 < S x_ref1) (hρ1 : 0 < ρ x_ref1) (hc1 : 0 < c x_ref1)
    (hS2 : 0 < S x_ref2) (hρ2 : 0 < ρ x_ref2) (hc2 : 0 < c x_ref2) :
    greensLawAmplitude S ρ c (greensLawAmplitude S ρ c A_ref x_ref1 x_ref2) x_ref2 x =
      greensLawAmplitude S ρ c A_ref x_ref1 x := by
  rw [greensLawAmplitude_def, greensLawAmplitude_def, greensLawAmplitude_def]
  set w1 := S x_ref1 / (ρ x_ref1 * c x_ref1)
  set w2 := S x_ref2 / (ρ x_ref2 * c x_ref2)
  set wx := S x / (ρ x * c x)
  have hw1 : 0 < w1 := div_pos hS1 (mul_pos hρ1 hc1)
  have hw2 : 0 < w2 := div_pos hS2 (mul_pos hρ2 hc2)
  have hprod : Real.sqrt (w2 / wx) * (Real.sqrt (w1 / w2) * A_ref) =
      (Real.sqrt (w1 / w2) * Real.sqrt (w2 / wx)) * A_ref := by ring
  rw [hprod, ← Real.sqrt_mul (div_nonneg hw1.le hw2.le), div_mul_div_cancel₀ hw2.ne']

/-- Degeneracy at the emission point: if $S(x_e) = 0$, choosing $x_e$ as reference point forces
`greensLawAmplitude` to vanish identically at every point $x$. -/
theorem greensLawAmplitude_eq_zero_of_area_zero {S ρ c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_e : EuclideanSpace ℝ (Fin d)} (hSe : S x_e = 0) (A_ref : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    greensLawAmplitude S ρ c A_ref x_e x = 0 := by
  rw [greensLawAmplitude_def, hSe, zero_div, zero_div, Real.sqrt_zero, zero_mul]

/-- Homogeneous 2D cylindrical-spreading Green's amplitude $A_0(r) = (8\pi k_0 r)^{-1/2}$. -/
noncomputable def homogAmplitude2D (k₀ r : ℝ) : ℝ :=
  (Real.sqrt (8 * Real.pi * k₀ * r))⁻¹

lemma homogAmplitude2D_def (k₀ r : ℝ) :
    homogAmplitude2D k₀ r = (Real.sqrt (8 * Real.pi * k₀ * r))⁻¹ := rfl

@[simp, grind =]
lemma homogAmplitude2D_apply (k₀ r : ℝ) :
    homogAmplitude2D k₀ r = (Real.sqrt (8 * Real.pi * k₀ * r))⁻¹ := rfl

/-- Reference-point invariance in a homogeneous 2D medium: for cylindrical ray tubes
$S(y) = \|y - x_e\| \Delta\theta$ ($\Delta\theta > 0$) and homogeneous parameters
$\rho_0, c_0, k_0 > 0$, Green's law initialized with `homogAmplitude2D` at *any* point
$x_{\mathrm{ref}} \ne x_e$ recovers `homogAmplitude2D` at every $x \ne x_e$. -/
theorem greensLawAmplitude_homog2D_eq {x_e x_ref x : EuclideanSpace ℝ (Fin d)}
    {Δθ ρ₀ c₀ k₀ : ℝ} (hΔθ : 0 < Δθ) (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hk₀ : 0 < k₀)
    (href : x_ref ≠ x_e) (hx : x ≠ x_e) :
    greensLawAmplitude (fun y ↦ ‖y - x_e‖ * Δθ) (fun _ ↦ ρ₀) (fun _ ↦ c₀)
        (homogAmplitude2D k₀ ‖x_ref - x_e‖) x_ref x =
      homogAmplitude2D k₀ ‖x - x_e‖ := by
  have hr_ref : 0 < ‖x_ref - x_e‖ := norm_sub_pos_iff.mpr href
  have hr_x : 0 < ‖x - x_e‖ := norm_sub_pos_iff.mpr hx
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [greensLawAmplitude_def, homogAmplitude2D_def, homogAmplitude2D_def]
  have hratio :
      (‖x_ref - x_e‖ * Δθ / (ρ₀ * c₀)) / (‖x - x_e‖ * Δθ / (ρ₀ * c₀)) =
        ‖x_ref - x_e‖ / ‖x - x_e‖ := by
    have hρc : ρ₀ * c₀ ≠ 0 := (mul_pos hρ₀ hc₀).ne'
    field_simp [hΔθ.ne', hρc, hr_x.ne']
  rw [hratio, Real.sqrt_div hr_ref.le]
  have hc_pos : 0 < 8 * Real.pi * k₀ := by positivity
  rw [Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le, mul_inv, mul_inv]
  have hsr_ne : Real.sqrt ‖x_ref - x_e‖ ≠ 0 := (Real.sqrt_pos.mpr hr_ref).ne'
  have hsx_ne : Real.sqrt ‖x - x_e‖ ≠ 0 := (Real.sqrt_pos.mpr hr_x).ne'
  field_simp [hsr_ne, hsx_ne]

/-- Nonzero constancy of $S(y)\,A_0(y)^2 = \Delta\theta / (8\pi k_0)$ across all radii $r > 0$ in a
homogeneous 2D cylindrical ray tube (realizing the conserved quantity required by Green's law as
$x_{e'} \to x_e$). -/
theorem area_mul_sq_homogAmplitude2D_eq {k₀ Δθ r : ℝ} (hk₀ : 0 < k₀) (hr : 0 < r) :
    (r * Δθ) * homogAmplitude2D k₀ r ^ 2 = Δθ / (8 * Real.pi * k₀) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 8 * Real.pi * k₀ * r := by positivity
  rw [homogAmplitude2D_def, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [hk₀.ne', hr.ne', hpi.ne']

/-- Homogeneous 3D spherical-spreading Green's amplitude $A_0(r) = (4\pi r)^{-1}$. -/
noncomputable def homogAmplitude3D (r : ℝ) : ℝ :=
  (4 * Real.pi * r)⁻¹

lemma homogAmplitude3D_def (r : ℝ) :
    homogAmplitude3D r = (4 * Real.pi * r)⁻¹ := rfl

@[simp, grind =]
lemma homogAmplitude3D_apply (r : ℝ) :
    homogAmplitude3D r = (4 * Real.pi * r)⁻¹ := rfl

/-- Reference-point invariance in a homogeneous 3D medium: for spherical ray cones
$S(y) = \|y - x_e\|^2 \Delta\Omega$ ($\Delta\Omega > 0$) and homogeneous parameters
$\rho_0, c_0 > 0$, Green's law initialized with `homogAmplitude3D` at *any* point
$x_{\mathrm{ref}} \ne x_e$ recovers `homogAmplitude3D` at every $x \ne x_e$. -/
theorem greensLawAmplitude_homog3D_eq {x_e x_ref x : EuclideanSpace ℝ (Fin d)}
    {ΔΩ ρ₀ c₀ : ℝ} (hΔΩ : 0 < ΔΩ) (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀)
    (href : x_ref ≠ x_e) (hx : x ≠ x_e) :
    greensLawAmplitude (fun y ↦ ‖y - x_e‖ ^ 2 * ΔΩ) (fun _ ↦ ρ₀) (fun _ ↦ c₀)
        (homogAmplitude3D ‖x_ref - x_e‖) x_ref x =
      homogAmplitude3D ‖x - x_e‖ := by
  have hr_ref : 0 < ‖x_ref - x_e‖ := norm_sub_pos_iff.mpr href
  have hr_x : 0 < ‖x - x_e‖ := norm_sub_pos_iff.mpr hx
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [greensLawAmplitude_def, homogAmplitude3D_def, homogAmplitude3D_def]
  have hratio :
      (‖x_ref - x_e‖ ^ 2 * ΔΩ / (ρ₀ * c₀)) / (‖x - x_e‖ ^ 2 * ΔΩ / (ρ₀ * c₀)) =
        (‖x_ref - x_e‖ / ‖x - x_e‖) ^ 2 := by
    have hρc : ρ₀ * c₀ ≠ 0 := (mul_pos hρ₀ hc₀).ne'
    field_simp [hΔΩ.ne', hρc, hr_x.ne']
  rw [hratio, Real.sqrt_sq (div_nonneg hr_ref.le hr_x.le)]
  field_simp [hr_ref.ne', hr_x.ne', hpi.ne']

/-- Nonzero constancy of $S(y)\,A_0(y)^2 = \Delta\Omega / (16\pi^2)$ across all radii $r > 0$ in a
homogeneous 3D spherical ray cone. -/
theorem area_mul_sq_homogAmplitude3D_eq {ΔΩ r : ℝ} (hr : 0 < r) :
    (r ^ 2 * ΔΩ) * homogAmplitude3D r ^ 2 = ΔΩ / (16 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [homogAmplitude3D_def]
  field_simp [hr.ne', hpi]
  ring

end TransportAndGreensLaw

end Papers.arxiv_2105_14098

