module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01580.RadiallyHolomorphic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Quaternionic Möbius Transformations with Real Coefficients and Möbius Potential

Formalization of the real-coefficient quaternionic Möbius transformations and the Section 4 Möbius
potential example (`\label{Jacobian-merid-4-Moebius}`) of `arXiv:2111.01580v2`:
radial holomorphicity and radial derivatives of $F(x) = (ax + b)(cx + d)^{-1}$ for $ad - bc = 1$,
radial anti-holomorphicity of $H(x) = -(\overline{x} + d)^{-1} + a$, the radially holomorphic
potential $G(x) = -\ln(x + d) + a x = g + I \hat{g}$, the associated 4D scalar potential $h$ and
meridional gradient field $\vec V = \mathrm{grad}\,h$, satisfaction of the $\alpha = 2$ axial
static potential field system `\label{2-axial-isotropic-system-4}`, the explicit $4 \times 4$
Jacobian matrix `\label{Jacobian-merid-4-Moebius}`, its characteristic polynomial and eigenvalues
$\lambda_{0,1} = -((x_0 + d)^2 + \rho^2)^{-1}$, $\lambda_{2,3} = \pm((x_0 + d)^2 + \rho^2)^{-1}$,
and emptiness of the degenerate set on $\{\rho > 0\}$.

## Main declarations

* Real-coefficient quaternionic Möbius transformations:
  `quatMoebius`, `quatMoebius_sliceEmbed`, `radialCauchyRiemann_quatMoebius`,
  `radialDeriv_quatMoebius`, `isRadiallyHolomorphicOn_quatMoebius`, `quatMoebius_unitC_eq`,
  `star_quatMoebius_unitC`, `isRadiallyAntiHolomorphicOn_star_quatMoebius_unitC`.
* Möbius radially holomorphic potential:
  `moebiusPotential`, `radialCauchyRiemann_moebiusPotential`, `radialDeriv_moebiusPotential`,
  `isRadiallyHolomorphicPrimitiveOn_moebiusPotential`, `moebiusG`, `moebiusGHat`,
  `moebiusPotential_eq_fueterLift`, `isRadiallyHolomorphicPotentialOn_moebius`,
  `isRadiallyHolomorphicPotentialOn_moebius_upperHalf`.
* Möbius meridional vector field, Jacobian matrix, eigenvalues, and nondegeneracy:
  `moebiusScalarPotential`, `moebiusField`, `moebiusV0`, `moebiusVRho`, `moebiusField_apply`,
  `moebiusField_eq_fueterMeridField`, `meridPartialX0_moebiusVRho`, `meridPartialRho_moebiusVRho`,
  `isAlphaAxialFieldAt_two_moebiusField`, `moebiusJacobianMatrix`,
  `jacobianMatrix_moebiusField_eq`, `charpoly_moebiusField`, `eigenvalues_moebiusField_iff`,
  `degenerateSet_moebiusField_eq_empty`.

## Source correspondence

Formalizes Section 4 (`\label{Jacobian-merid-4-Moebius}` and the Möbius Example) of Dmitry
Bryukhov, *Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann
System*, `arXiv:2111.01580v2`.
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Polynomial Quaternion ContDiff

/-! ### 1. Quaternionic Möbius Transformations with Real Coefficients -/

/-- Quaternionic Möbius transformation with real coefficients:
$F(x) = (a x + b)(c x + d)^{-1}$. -/
noncomputable def quatMoebius (a b c d : ℝ) (x : ℍ) : ℍ :=
  ((a : ℍ) * x + (b : ℍ)) * ((c : ℍ) * x + (d : ℍ))⁻¹

/-- Definitional unfolding of `quatMoebius`. -/
theorem quatMoebius_def (a b c d : ℝ) (x : ℍ) :
    quatMoebius a b c d x = ((a : ℍ) * x + (b : ℍ)) * ((c : ℍ) * x + (d : ℍ))⁻¹ := rfl

/-- Slice-embedding compatibility for real-coefficient quaternionic Möbius transformations. -/
theorem quatMoebius_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (a b c d : ℝ) (z : ℂ) :
    quatMoebius a b c d (Quaternion.sliceEmbed I z) =
      Quaternion.sliceEmbed I (((a : ℂ) * z + (b : ℂ)) * ((c : ℂ) * z + (d : ℂ))⁻¹) := by
  rw [quatMoebius_def, Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_add,
    Quaternion.sliceEmbed_inv hI, Quaternion.sliceEmbed_add, Quaternion.sliceEmbed_mul hI,
    Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_coe_real, Quaternion.sliceEmbed_coe_real,
    Quaternion.sliceEmbed_coe_real, Quaternion.sliceEmbed_coe_real]

private lemma moebius_den_ne_zero_complex {a b c d : ℝ} (hdet : a * d - b * c = 1)
    {x₀ ρ : ℝ} (hρ : 0 < ρ) :
    (c : ℂ) * ⟨x₀, ρ⟩ + (d : ℂ) ≠ 0 := by
  intro h0
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := fun h ↦ by simp [h] at hdet
    simp [hd] at h0
  · have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at him
    exact mul_ne_zero hc hρ.ne' him

private lemma hasDerivAt_complexMoebius {a b c d : ℝ} (hdet : a * d - b * c = 1)
    {x₀ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun z : ℂ ↦ ((a : ℂ) * z + (b : ℂ)) * ((c : ℂ) * z + (d : ℂ))⁻¹)
      ((((c : ℂ) * ⟨x₀, ρ⟩ + (d : ℂ)) ^ 2)⁻¹) ⟨x₀, ρ⟩ := by
  set z₀ : ℂ := ⟨x₀, ρ⟩
  have hne : (c : ℂ) * z₀ + (d : ℂ) ≠ 0 := moebius_den_ne_zero_complex hdet hρ
  have hnum : HasDerivAt (fun z : ℂ ↦ (a : ℂ) * z + (b : ℂ)) (a : ℂ) z₀ := by
    simpa using ((hasDerivAt_id' z₀).const_mul (a : ℂ)).add_const (b : ℂ)
  have hden : HasDerivAt (fun z : ℂ ↦ (c : ℂ) * z + (d : ℂ)) (c : ℂ) z₀ := by
    simpa using ((hasDerivAt_id' z₀).const_mul (c : ℂ)).add_const (d : ℂ)
  refine (hnum.mul (hden.inv hne)).congr_deriv ?_
  change (a : ℂ) * ((c : ℂ) * z₀ + (d : ℂ))⁻¹ +
    ((a : ℂ) * z₀ + (b : ℂ)) * (-(c : ℂ) / ((c : ℂ) * z₀ + (d : ℂ)) ^ 2) = _
  have hc : ((a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ)) = 1 := by exact_mod_cast hdet
  field_simp [hne]
  linear_combination hc

/-- Real-coefficient quaternionic Möbius transformations with $ad - bc = 1$ satisfy
$\overline{\partial}_{\mathrm{rad}} F(x) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_quatMoebius {a b c d : ℝ} (hdet : a * d - b * c = 1)
    {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann (quatMoebius a b c d) x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed hx (hasDerivAt_complexMoebius hdet hx)
    (Eventually.of_forall fun z ↦
      quatMoebius_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) a b c d z)

/-- Radial derivative of real-coefficient quaternionic Möbius transformations with $ad - bc = 1$:
$\partial_{\mathrm{rad}} F(x) = ((c x + d)^2)^{-1}$ for $\rho(x) > 0$. -/
theorem radialDeriv_quatMoebius {a b c d : ℝ} (hdet : a * d - b * c = 1)
    {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv (quatMoebius a b c d) x = (((c : ℍ) * x + (d : ℍ)) ^ 2)⁻¹ := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed hx (hasDerivAt_complexMoebius hdet hx)
    (Eventually.of_forall fun z ↦ quatMoebius_sliceEmbed hI a b c d z),
    Quaternion.sliceEmbed_inv hI, Quaternion.sliceEmbed_pow hI, Quaternion.sliceEmbed_add,
    Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_coe_real, Quaternion.sliceEmbed_coe_real,
    ← eq_sliceEmbed_quatUnitIm hx]

/-- Every real-coefficient quaternionic Möbius transformation with $ad - bc = 1$ is radially
holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyHolomorphicOn_quatMoebius {a b c d : ℝ} (hdet : a * d - b * c = 1) :
    IsRadiallyHolomorphicOn (quatMoebius a b c d) {q : ℍ | 0 < quatRho q} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun _ hx ↦
    ⟨hx, fun z ↦ ((a : ℂ) * z + (b : ℂ)) * ((c : ℂ) * z + (d : ℂ))⁻¹, _,
      hasDerivAt_complexMoebius hdet hx,
      Eventually.of_forall fun z ↦
        quatMoebius_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) a b c d z⟩

private lemma add_real_ne_zero {x : ℍ} (hx : 0 < quatRho x) (d : ℝ) : x + (d : ℍ) ≠ 0 := by
  intro h0
  have hρ := congrArg quatRho h0
  rw [quatRho_add_real, quatRho_def, quatRho_def, show (0 : ℍ).im = 0 by simp, norm_zero,
    ← quatRho_def] at hρ
  exact hx.ne' hρ

/-- Normal form in the Section 4 Example ($c = 1, ad - b = 1$):
$(ax + b)(x + d)^{-1} = -(x + d)^{-1} + a$. -/
theorem quatMoebius_unitC_eq {a b d : ℝ} (hdet : a * d - b = 1)
    {x : ℍ} (hx : 0 < quatRho x) :
    quatMoebius a b 1 d x = -(x + (d : ℍ))⁻¹ + (a : ℍ) := by
  have hne : x + (d : ℍ) ≠ 0 := add_real_ne_zero hx d
  have hnum : (a : ℍ) * x + (b : ℍ) = (a : ℍ) * (x + (d : ℍ)) - 1 := by
    have hb : (b : ℍ) = (a : ℍ) * (d : ℍ) - 1 := by
      rw [← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_sub]
      congr 1; linarith
    rw [hb, mul_add]; abel
  rw [quatMoebius_def, Quaternion.coe_one, one_mul, hnum, sub_mul, mul_assoc,
    mul_inv_cancel₀ hne, mul_one, one_mul, sub_eq_neg_add]

/-- Conjugate form in the Section 4 Example:
$\overline{F(x)} = -(\overline{x} + d)^{-1} + a$. -/
theorem star_quatMoebius_unitC {a b d : ℝ} (hdet : a * d - b = 1)
    {x : ℍ} (hx : 0 < quatRho x) :
    star (quatMoebius a b 1 d x) = -(star x + (d : ℍ))⁻¹ + (a : ℍ) := by
  rw [quatMoebius_unitC_eq hdet hx, star_add, star_neg, star_inv₀, star_add,
    Quaternion.star_coe, Quaternion.star_coe]

/-- The conjugated Möbius function $H(x) = -(\overline{x} + d)^{-1} + a$ is radially
anti-holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyAntiHolomorphicOn_star_quatMoebius_unitC (a d : ℝ) :
    IsRadiallyAntiHolomorphicOn (fun x : ℍ ↦ -(star x + (d : ℍ))⁻¹ + (a : ℍ))
      {q : ℍ | 0 < quatRho q} := by
  refine isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦ ?_
  have hdet : a * d - (a * d - 1) * 1 = 1 := by ring
  have hne : (⟨x.re, quatRho x⟩ : ℂ) + (d : ℂ) ≠ 0 := by
    simpa using moebius_den_ne_zero_complex hdet hx
  have hd : HasDerivAt (fun z : ℂ ↦ -(z + (d : ℂ))⁻¹ + (a : ℂ))
      (((⟨x.re, quatRho x⟩ : ℂ) + (d : ℂ)) ^ 2)⁻¹ ⟨x.re, quatRho x⟩ := by
    have h1 := ((hasDerivAt_id' (⟨x.re, quatRho x⟩ : ℂ)).add_const (d : ℂ)).inv hne
    refine (h1.neg.add_const (a : ℂ)).congr_deriv ?_
    simp [div_eq_mul_inv]
  refine ⟨hx, fun z ↦ -(z + (d : ℂ))⁻¹ + (a : ℂ), _, hd, Eventually.of_forall fun z ↦ ?_⟩
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [star_add, star_neg, star_inv₀, star_add, star_star, Quaternion.star_coe,
    Quaternion.star_coe, Quaternion.sliceEmbed_add, Quaternion.sliceEmbed_neg,
    Quaternion.sliceEmbed_inv hI, Quaternion.sliceEmbed_add, Quaternion.sliceEmbed_coe_real,
    Quaternion.sliceEmbed_coe_real]

/-! ### 2. Möbius Radially Holomorphic Potential and Meridional Vector Field -/

/-- Radially holomorphic potential of the Section 4 Möbius Example:
$G(x) = -\ln(x + d) + a x$. -/
noncomputable def moebiusPotential (a d : ℝ) (x : ℍ) : ℍ :=
  -quatLog (x + (d : ℍ)) + (a : ℝ) • x

/-- Definitional unfolding of `moebiusPotential`. -/
theorem moebiusPotential_def (a d : ℝ) (x : ℍ) :
    moebiusPotential a d x = -quatLog (x + (d : ℍ)) + (a : ℝ) • x := rfl

private lemma sliceEmbed_moebiusPotential_eventually (a d : ℝ) {x : ℍ} (hx : 0 < quatRho x) :
    ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
      moebiusPotential a d (Quaternion.sliceEmbed (quatUnitIm x) z) =
        Quaternion.sliceEmbed (quatUnitIm x) (-Complex.log (z + (d : ℂ)) + (a : ℂ) * z) := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds (by simpa using hx)] with z hz
  have hzd : 0 < (z + (d : ℂ)).im := by simpa using hz
  rw [moebiusPotential_def, ← Quaternion.sliceEmbed_coe_real (quatUnitIm x) d,
    ← Quaternion.sliceEmbed_add, quatLog_sliceEmbed hI hzd, Quaternion.sliceEmbed_add,
    Quaternion.sliceEmbed_neg, Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_coe_real,
    Quaternion.coe_mul_eq_smul]

private lemma hasDerivAt_complexMoebiusPotential (a d : ℝ) {x : ℍ} (hx : 0 < quatRho x) :
    HasDerivAt (fun z : ℂ ↦ -Complex.log (z + (d : ℂ)) + (a : ℂ) * z)
      (-((⟨x.re, quatRho x⟩ : ℂ) + (d : ℂ))⁻¹ + (a : ℂ)) ⟨x.re, quatRho x⟩ := by
  set z₀ : ℂ := ⟨x.re, quatRho x⟩
  have hsp : z₀ + (d : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [z₀] using hx.ne'))
  have hlog := (Complex.hasDerivAt_log hsp).comp z₀ ((hasDerivAt_id' z₀).add_const (d : ℂ))
  have hlin : HasDerivAt (fun z : ℂ ↦ (a : ℂ) * z) (a : ℂ) z₀ := by
    simpa using (hasDerivAt_id' z₀).const_mul (a : ℂ)
  exact ((hlog.neg.add hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- The Möbius potential $G(x) = -\ln(x + d) + a x$ satisfies
$\overline{\partial}_{\mathrm{rad}} G(x) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_moebiusPotential (a d : ℝ) {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann (moebiusPotential a d) x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed hx (hasDerivAt_complexMoebiusPotential a d hx)
    (sliceEmbed_moebiusPotential_eventually a d hx)

/-- Radial derivative of the Möbius potential:
$\partial_{\mathrm{rad}} (-\ln(x + d) + a x) = -(x + d)^{-1} + a$ for $\rho(x) > 0$. -/
theorem radialDeriv_moebiusPotential (a d : ℝ) {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv (moebiusPotential a d) x = -(x + (d : ℍ))⁻¹ + (a : ℍ) := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed hx (hasDerivAt_complexMoebiusPotential a d hx)
    (sliceEmbed_moebiusPotential_eventually a d hx), Quaternion.sliceEmbed_add,
    Quaternion.sliceEmbed_neg, Quaternion.sliceEmbed_inv hI, Quaternion.sliceEmbed_add,
    Quaternion.sliceEmbed_coe_real, Quaternion.sliceEmbed_coe_real,
    ← eq_sliceEmbed_quatUnitIm hx]

/-- On $\{\rho > 0\}$, `moebiusPotential a d` is a radially holomorphic primitive of
`quatMoebius a b 1 d` whenever $a d - b = 1$. -/
theorem isRadiallyHolomorphicPrimitiveOn_moebiusPotential {a b d : ℝ} (hdet : a * d - b = 1) :
    IsRadiallyHolomorphicPrimitiveOn (moebiusPotential a d) (quatMoebius a b 1 d)
      {q : ℍ | 0 < quatRho q} := by
  refine ⟨isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦ ?_,
    isRadiallyHolomorphicOn_quatMoebius (by simpa using hdet), fun x hx ↦ ?_⟩
  · exact ⟨hx, _, _, hasDerivAt_complexMoebiusPotential a d hx,
      sliceEmbed_moebiusPotential_eventually a d hx⟩
  · rw [radialDeriv_moebiusPotential a d hx, quatMoebius_unitC_eq hdet hx]

/-- Real part $g(x_0, \rho) = -\frac{1}{2}\ln((x_0 + d)^2 + \rho^2) + a x_0$ of the Möbius
potential. -/
noncomputable def moebiusG (a d x₀ ρ : ℝ) : ℝ :=
  -(2⁻¹ : ℝ) * Real.log ((x₀ + d) ^ 2 + ρ ^ 2) + a * x₀

/-- Stream component $\hat{g}(x_0, \rho) = -\arccos\left(\frac{x_0 + d}{\sqrt{(x_0 + d)^2 +
\rho^2}}\right) + a \rho$ of the Möbius potential. -/
noncomputable def moebiusGHat (a d x₀ ρ : ℝ) : ℝ :=
  -Real.arccos ((x₀ + d) / Real.sqrt ((x₀ + d) ^ 2 + ρ ^ 2)) + a * ρ

/-- On $\{\rho > 0\}$, `moebiusPotential a d` coincides with
`fueterLift (moebiusG a d) (moebiusGHat a d)`. -/
theorem moebiusPotential_eq_fueterLift (a d : ℝ) {x : ℍ} (hx : 0 < quatRho x) :
    moebiusPotential a d x = fueterLift (moebiusG a d) (moebiusGHat a d) x := by
  have hnorm_sq : ‖x + (d : ℍ)‖ ^ 2 = (x.re + d) ^ 2 + quatRho x ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have hρ2 : quatRho x ^ 2 = x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
      rw [quatRho_eq_sqrt, Real.sq_sqrt (by positivity)]
    simp only [QuaternionAlgebra.re_add, Quaternion.re_coe, QuaternionAlgebra.imI_add,
      Quaternion.imI_coe, add_zero, QuaternionAlgebra.imJ_add, Quaternion.imJ_coe,
      QuaternionAlgebra.imK_add, Quaternion.imK_coe]
    linarith
  have hpos : 0 < (x.re + d) ^ 2 + quatRho x ^ 2 := by nlinarith
  have hnorm : ‖x + (d : ℍ)‖ = Real.sqrt ((x.re + d) ^ 2 + quatRho x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x + (d : ℍ))), hnorm_sq]
  have hlog : Real.log ‖x + (d : ℍ)‖ = (2⁻¹ : ℝ) * Real.log ((x.re + d) ^ 2 + quatRho x ^ 2) := by
    rw [hnorm, Real.sqrt_eq_rpow, Real.log_rpow hpos]; ring
  have hre : (x + (d : ℍ)).re = x.re + d := by simp
  have hu : quatUnitIm (x + (d : ℍ)) = quatUnitIm x := quatUnitIm_add_real x d
  rw [moebiusPotential_def, quatLog_def, quatAngle_def, hlog, hnorm, hre, hu, fueterLift_def,
    moebiusG, moebiusGHat]
  conv_lhs =>
    congr
    · skip
    · rw [eq_re_add_quatRho_mul_quatUnitIm hx]
  rw [Quaternion.coe_mul_eq_smul, smul_add, ← Quaternion.coe_mul_eq_smul a (x.re : ℍ), smul_smul,
    neg_add_rev, add_smul, neg_smul]
  simp only [Quaternion.coe_add, Quaternion.coe_neg, Quaternion.coe_mul, neg_mul]
  abel

/-- For any open simply connected domain $\Lambda \subseteq \{\rho > 0\}$, `(moebiusG a d,
moebiusGHat a d)` defines a radially holomorphic potential on $\Lambda$. -/
theorem isRadiallyHolomorphicPotentialOn_moebius (a d : ℝ) {Λ : Set ℍ}
    (hopen : IsOpen Λ) (hsc : IsSimplyConnected Λ) (hρ : ∀ x ∈ Λ, 0 < quatRho x) :
    IsRadiallyHolomorphicPotentialOn (moebiusG a d) (moebiusGHat a d) Λ := by
  refine ⟨hopen, hsc, fun x hxΛ ↦ ?_, ⟨quatMoebius a (a * d - 1) 1 d, ?_⟩⟩
  · have hx := hρ x hxΛ
    have hpos : 0 < (x.re + d) ^ 2 + quatRho x ^ 2 := by nlinarith
    have hs_pos : 0 < Real.sqrt ((x.re + d) ^ 2 + quatRho x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsum_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 + d) ^ 2 + p.2 ^ 2) (x.re, quatRho x) :=
      ((contDiffAt_fst.add contDiffAt_const).pow 2).add (contDiffAt_snd.pow 2)
    have hg_cd : ContDiffAt ℝ 2 (Function.uncurry (moebiusG a d)) (x.re, quatRho x) :=
      (contDiffAt_const.mul (hsum_cd.log hpos.ne')).add
        (contDiffAt_const.mul contDiffAt_fst)
    have hquot : ContDiffAt ℝ 2
        (fun p : ℝ × ℝ ↦ (p.1 + d) / Real.sqrt ((p.1 + d) ^ 2 + p.2 ^ 2)) (x.re, quatRho x) :=
      (contDiffAt_fst.add contDiffAt_const).div (ContDiffAt.sqrt hsum_cd hpos.ne') hs_pos.ne'
    have hlt1 : |(x.re + d) / Real.sqrt ((x.re + d) ^ 2 + quatRho x ^ 2)| < 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_lt_one hs_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have hne1 : (x.re + d) / Real.sqrt ((x.re + d) ^ 2 + quatRho x ^ 2) ≠ -1 := by
      linarith [(abs_lt.mp hlt1).1]
    have hne2 : (x.re + d) / Real.sqrt ((x.re + d) ^ 2 + quatRho x ^ 2) ≠ 1 := by
      linarith [(abs_lt.mp hlt1).2]
    have harc_cd : ContDiffAt ℝ 2
        (Real.arccos ∘ fun p : ℝ × ℝ ↦ (p.1 + d) / Real.sqrt ((p.1 + d) ^ 2 + p.2 ^ 2))
        (x.re, quatRho x) :=
      ContDiffAt.comp (x.re, quatRho x) (Real.contDiffAt_arccos (n := 2) hne1 hne2) hquot
    have hgHat_cd : ContDiffAt ℝ 2 (Function.uncurry (moebiusGHat a d)) (x.re, quatRho x) :=
      harc_cd.neg.add (contDiffAt_const.mul contDiffAt_snd)
    exact ⟨hx, hg_cd, hgHat_cd⟩
  · have hprim := isRadiallyHolomorphicPrimitiveOn_moebiusPotential (a := a) (b := a * d - 1)
      (d := d) (by ring)
    have hslice (x : ℍ) (h0 : 0 < quatRho x) :
        ((fun t : ℝ ↦ fueterLift (moebiusG a d) (moebiusGHat a d) ((t : ℍ) + x.im)) =
          fun t : ℝ ↦ moebiusPotential a d ((t : ℍ) + x.im)) ∧
        ((fun r : ℝ ↦ fueterLift (moebiusG a d) (moebiusGHat a d)
            (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩)) =ᶠ[𝓝 (quatRho x)]
          fun r : ℝ ↦ moebiusPotential a d (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩)) := by
      refine ⟨funext fun t ↦ (moebiusPotential_eq_fueterLift a d
          (by simpa [quatRho_def] using h0)).symm, ?_⟩
      filter_upwards [Ioi_mem_nhds h0] with r (hr : 0 < r)
      have hI := quatUnitIm_mem_imaginaryUnitSphere h0
      refine (moebiusPotential_eq_fueterLift a d ?_).symm
      rw [quatRho_def, Quaternion.im_sliceEmbed hI, norm_smul, Real.norm_of_nonneg hr.le,
        hI.2, mul_one]
      exact hr
    refine ⟨fun x hxΛ ↦ ?_, fun x hxΛ ↦ hprim.2.1 x (hρ x hxΛ), fun x hxΛ ↦ ?_⟩
    · have h0 := hρ x hxΛ
      have hG := hprim.1 x h0
      obtain ⟨hft, hfr⟩ := hslice x h0
      refine ⟨h0, hft ▸ hG.2.1, hG.2.2.1.congr_of_eventuallyEq hfr, ?_⟩
      rw [radialCauchyRiemann_def, quatPartialX0_def, quatPartialRho_def, hft, hfr.deriv_eq,
        ← quatPartialX0_def, ← quatPartialRho_def, ← radialCauchyRiemann_def, hG.2.2.2]
    · obtain ⟨hft, hfr⟩ := hslice x (hρ x hxΛ)
      rw [radialDeriv_def, quatPartialX0_def, quatPartialRho_def, hft, hfr.deriv_eq,
        ← quatPartialX0_def, ← quatPartialRho_def, ← radialDeriv_def]
      exact hprim.2.2 x (hρ x hxΛ)

/-- Instantiation of `IsRadiallyHolomorphicPotentialOn` for the Möbius potential on the
simply connected open upper half-space $\{x \in \mathbb{H} \mid x_3 > 0\}$. -/
theorem isRadiallyHolomorphicPotentialOn_moebius_upperHalf (a d : ℝ) :
    IsRadiallyHolomorphicPotentialOn (moebiusG a d) (moebiusGHat a d) {x : ℍ | 0 < x.imK} := by
  have hopen : IsOpen {x : ℍ | 0 < x.imK} := isOpen_lt continuous_const Quaternion.continuous_imK
  have hconv : Convex ℝ {x : ℍ | 0 < x.imK} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul,
      smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      simpa [hv1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)
  have hne : ({x : ℍ | 0 < x.imK} : Set ℍ).Nonempty := ⟨⟨0, 0, 0, 1⟩, by simp⟩
  have hcon : ContractibleSpace {x : ℍ | 0 < x.imK} := hconv.contractibleSpace hne
  have hsc : IsSimplyConnected {x : ℍ | 0 < x.imK} := SimplyConnectedSpace.ofContractible _
  refine isRadiallyHolomorphicPotentialOn_moebius a d hopen hsc fun x (hx : 0 < x.imK) ↦ ?_
  rw [quatRho_eq_sqrt]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_pos_of_pos hx])

/-- Scalar potential $h(x) = -\frac{1}{2}\ln((x_0 + d)^2 + \rho(x)^2) + a x_0$ of the Möbius
Example in $\mathbb{R}^4$. -/
noncomputable def moebiusScalarPotential (a d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -(2⁻¹ : ℝ) * Real.log ((x 0 + d) ^ 2 + cylRho x ^ 2) + a * x 0

/-- Gradient meridional vector field $\vec V = \mathrm{grad}\,h$ of the Möbius Example. -/
noncomputable def moebiusField (a d : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  gradient (moebiusScalarPotential a d) x

/-- Longitudinal meridional component $V_0(x_0, \rho) = -\frac{x_0 + d}{(x_0 + d)^2 + \rho^2} + a$
of the Möbius Example. -/
noncomputable def moebiusV0 (a d x₀ ρ : ℝ) : ℝ :=
  -(x₀ + d) / ((x₀ + d) ^ 2 + ρ ^ 2) + a

/-- Radial meridional component $V_\rho(x_0, \rho) = -\frac{\rho}{(x_0 + d)^2 + \rho^2}$ of the
Möbius Example. -/
noncomputable def moebiusVRho (d x₀ ρ : ℝ) : ℝ :=
  -ρ / ((x₀ + d) ^ 2 + ρ ^ 2)

private lemma moebius_denom_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (d : ℝ) :
    0 < (x 0 + d) ^ 2 + cylRho x ^ 2 := by nlinarith

private lemma continuous_cylRho : Continuous cylRho := by
  have heq : cylRho = fun y : EuclideanSpace ℝ (Fin 4) ↦
      Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := funext cylRho_def
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2) |>.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)).sqrt

private lemma hasFDerivAt_moebius_denom (d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (y 0 + d) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
      ((2 * (x 0 + d)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
        (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 + d) ^ 2)
      ((2 * (x 0 + d)) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    refine (((hasFDerivAt_coord 0 x).add_const d).pow 2).congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
    ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    simpa [mul_comm, pow_one] using (hasFDerivAt_coord 1 x).pow 2
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2 ^ 2)
      ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
    simpa [mul_comm, pow_one] using (hasFDerivAt_coord 2 x).pow 2
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3 ^ 2)
      ((2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
    simpa [mul_comm, pow_one] using (hasFDerivAt_coord 3 x).pow 2
  exact (((h0.add h1).add h2).add h3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Explicit Cartesian coordinates of `moebiusField a d x` wherever $\rho(x) > 0$. -/
theorem moebiusField_apply (a d : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    (moebiusField a d x 0 = -(x 0 + d) / ((x 0 + d) ^ 2 + cylRho x ^ 2) + a) ∧
    (∀ m : Fin 4, m ≠ 0 → moebiusField a d x m = -x m / ((x 0 + d) ^ 2 + cylRho x ^ 2)) := by
  let D : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (y 0 + d) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  have hD_eq : ∀ y, D y = (y 0 + d) ^ 2 + cylRho y ^ 2 := fun y ↦ by
    dsimp only [D]; rw [cylRho_sq]; ring
  have hD_pos : 0 < D x := by rw [hD_eq]; exact moebius_denom_pos hx d
  have hlog := (Real.hasDerivAt_log hD_pos.ne').comp_hasFDerivAt x (hasFDerivAt_moebius_denom d x)
  have hpot := ((hlog.const_mul (-(2⁻¹ : ℝ))).add
    ((hasFDerivAt_coord 0 x).const_mul a)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        change moebiusScalarPotential a d y = -(2⁻¹ : ℝ) * Real.log (D y) + a * y 0
        rw [moebiusScalarPotential, hD_eq])
  have hcomp : ∀ i : Fin 4, moebiusField a d x i =
      -(x i + if i = 0 then d else 0) / D x + if i = 0 then a else 0 := fun i ↦ by
    rw [moebiusField, ← partialDeriv_eq_gradient _ x i, partialDeriv_of_hasFDerivAt hpot i]
    fin_cases i <;>
      (simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; field_simp [hD_pos.ne']; ring)
  rw [← hD_eq]
  exact ⟨by simpa using hcomp 0, fun m hm ↦ by simpa [hm] using hcomp m⟩

/-- Meridional representation of `moebiusField a d x` for $\rho(x) > 0$. -/
theorem moebiusField_eq_fueterMeridField (a d : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) :
    moebiusField a d x = fueterMeridField (moebiusV0 a d) (moebiusVRho d) x := by
  obtain ⟨h0, hm⟩ := moebiusField_apply a d hx
  ext i
  fin_cases i
  · change moebiusField a d x 0 = fueterMeridField (moebiusV0 a d) (moebiusVRho d) x 0
    rw [h0, fueterMeridField_zero, moebiusV0]
  · change moebiusField a d x 1 = fueterMeridField (moebiusV0 a d) (moebiusVRho d) x 1
    rw [hm 1 (by decide), fueterMeridField_one, moebiusVRho]; field_simp [hx.ne']
  · change moebiusField a d x 2 = fueterMeridField (moebiusV0 a d) (moebiusVRho d) x 2
    rw [hm 2 (by decide), fueterMeridField_two, moebiusVRho]; field_simp [hx.ne']
  · change moebiusField a d x 3 = fueterMeridField (moebiusV0 a d) (moebiusVRho d) x 3
    rw [hm 3 (by decide), fueterMeridField_three, moebiusVRho]; field_simp [hx.ne']

/-- Longitudinal partial derivative $\partial V_\rho / \partial x_0 =
\frac{2 \rho (x_0 + d)}{((x_0 + d)^2 + \rho^2)^2}$ in the Möbius Example. -/
theorem meridPartialX0_moebiusVRho (d : ℝ) {x₀ ρ : ℝ} (hρ : 0 < ρ) :
    meridPartialX0 (moebiusVRho d) x₀ ρ =
      2 * ρ * (x₀ + d) / ((x₀ + d) ^ 2 + ρ ^ 2) ^ 2 := by
  have hpos : 0 < (x₀ + d) ^ 2 + ρ ^ 2 := by nlinarith
  have hden : HasDerivAt (fun t : ℝ ↦ (t + d) ^ 2 + ρ ^ 2) (2 * (x₀ + d)) x₀ := by
    simpa [pow_one, mul_comm] using (((hasDerivAt_id' x₀).add_const d).pow 2).add_const (ρ ^ 2)
  have hd : HasDerivAt (fun t : ℝ ↦ (-ρ) / ((t + d) ^ 2 + ρ ^ 2))
      (2 * ρ * (x₀ + d) / ((x₀ + d) ^ 2 + ρ ^ 2) ^ 2) x₀ :=
    (((hasDerivAt_const x₀ (-ρ)).div hden hpos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  simpa [meridPartialX0_def, moebiusVRho] using hd.deriv

/-- Radial partial derivative $\partial V_\rho / \partial \rho =
\frac{-(x_0 + d)^2 + \rho^2}{((x_0 + d)^2 + \rho^2)^2}$ in the Möbius Example. -/
theorem meridPartialRho_moebiusVRho (d : ℝ) {x₀ ρ : ℝ} (hρ : 0 < ρ) :
    meridPartialRho (moebiusVRho d) x₀ ρ =
      (-(x₀ + d) ^ 2 + ρ ^ 2) / ((x₀ + d) ^ 2 + ρ ^ 2) ^ 2 := by
  have hpos : 0 < (x₀ + d) ^ 2 + ρ ^ 2 := by nlinarith
  have hden : HasDerivAt (fun r : ℝ ↦ (x₀ + d) ^ 2 + r ^ 2) (2 * ρ) ρ := by
    simpa [pow_one, mul_comm] using ((hasDerivAt_id' ρ).pow 2).const_add ((x₀ + d) ^ 2)
  have hd : HasDerivAt (fun r : ℝ ↦ (-r) / ((x₀ + d) ^ 2 + r ^ 2))
      ((-(x₀ + d) ^ 2 + ρ ^ 2) / ((x₀ + d) ^ 2 + ρ ^ 2) ^ 2) ρ :=
    (((hasDerivAt_id' ρ).neg.div hden hpos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  simpa [meridPartialRho_def, moebiusVRho] using hd.deriv

/-- The Möbius meridional vector field satisfies `\label{2-axial-isotropic-system-4}`
(`IsAlphaAxialFieldAt 2`) everywhere on $\{\rho > 0\}$. -/
theorem isAlphaAxialFieldAt_two_moebiusField (a d : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) :
    IsAlphaAxialFieldAt 2 (moebiusField a d) x := by
  have h_open : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < cylRho y} :=
    isOpen_lt continuous_const continuous_cylRho
  have hev : moebiusField a d =ᶠ[𝓝 x] fueterMeridField (moebiusV0 a d) (moebiusVRho d) := by
    filter_upwards [h_open.mem_nhds hx] with y hy using moebiusField_eq_fueterMeridField a d hy
  have hpos : 0 < (x 0 + d) ^ 2 + cylRho x ^ 2 := moebius_denom_pos hx d
  have hden_cd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.1 + d) ^ 2 + p.2 ^ 2) (x 0, cylRho x) :=
    ((contDiffAt_fst.add contDiffAt_const).pow 2).add (contDiffAt_snd.pow 2)
  have hV₀_diff : DifferentiableAt ℝ (Function.uncurry (moebiusV0 a d)) (x 0, cylRho x) :=
    ((((contDiffAt_fst.add contDiffAt_const).neg.div hden_cd hpos.ne').add
      contDiffAt_const).differentiableAt (by simp))
  have hVρ_diff : DifferentiableAt ℝ (Function.uncurry (moebiusVRho d)) (x 0, cylRho x) :=
    ((contDiffAt_snd.neg.div hden_cd hpos.ne').differentiableAt (by simp))
  have hV0_x : meridPartialX0 (moebiusV0 a d) (x 0) (cylRho x) =
      ((x 0 + d) ^ 2 - cylRho x ^ 2) / ((x 0 + d) ^ 2 + cylRho x ^ 2) ^ 2 := by
    have hden : HasDerivAt (fun t : ℝ ↦ (t + d) ^ 2 + cylRho x ^ 2) (2 * (x 0 + d)) (x 0) := by
      simpa [pow_one, mul_comm] using
        (((hasDerivAt_id' (x 0)).add_const d).pow 2).add_const (cylRho x ^ 2)
    have hd : HasDerivAt (fun t : ℝ ↦ -(t + d) / ((t + d) ^ 2 + cylRho x ^ 2) + a)
        (((x 0 + d) ^ 2 - cylRho x ^ 2) / ((x 0 + d) ^ 2 + cylRho x ^ 2) ^ 2) (x 0) :=
      (((((hasDerivAt_id' (x 0)).add_const d).neg.div hden hpos.ne').add_const
        a).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    simpa [meridPartialX0_def, moebiusV0] using hd.deriv
  have hV0_r : meridPartialRho (moebiusV0 a d) (x 0) (cylRho x) =
      2 * cylRho x * (x 0 + d) / ((x 0 + d) ^ 2 + cylRho x ^ 2) ^ 2 := by
    have hden : HasDerivAt (fun r : ℝ ↦ (x 0 + d) ^ 2 + r ^ 2) (2 * cylRho x) (cylRho x) := by
      simpa [pow_one, mul_comm] using ((hasDerivAt_id' (cylRho x)).pow 2).const_add ((x 0 + d) ^ 2)
    have hd : HasDerivAt (fun r : ℝ ↦ -(x 0 + d) / ((x 0 + d) ^ 2 + r ^ 2) + a)
        (2 * cylRho x * (x 0 + d) / ((x 0 + d) ^ 2 + cylRho x ^ 2) ^ 2) (cylRho x) :=
      ((((hasDerivAt_const (cylRho x) (-(x 0 + d))).div hden hpos.ne').add_const
        a).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    simpa [meridPartialRho_def, moebiusV0] using hd.deriv
  have hsys : IsMeridVecSystemAt (moebiusV0 a d) (moebiusVRho d) (x 0) (cylRho x) := by
    change meridPartialX0 (moebiusV0 a d) (x 0) (cylRho x) +
        meridPartialRho (moebiusVRho d) (x 0) (cylRho x) = 0 ∧
      meridPartialRho (moebiusV0 a d) (x 0) (cylRho x) =
        meridPartialX0 (moebiusVRho d) (x 0) (cylRho x)
    rw [hV0_x, hV0_r, meridPartialX0_moebiusVRho d hx, meridPartialRho_moebiusVRho d hx]
    exact ⟨by ring, rfl⟩
  have hax := (isAlphaAxialFieldAt_two_fueterMeridField_iff hx hV₀_diff hVρ_diff).mpr hsys
  have hpd : ∀ l m : Fin 4,
      partialDeriv (fun y ↦ moebiusField a d y l) m x =
        partialDeriv (fun y ↦ fueterMeridField (moebiusV0 a d) (moebiusVRho d) y l) m x := by
    intro l m; rw [partialDeriv_def, partialDeriv_def]
    have hfl : (fun y ↦ moebiusField a d y l) =ᶠ[𝓝 x]
        fun y ↦ fueterMeridField (moebiusV0 a d) (moebiusVRho d) y l :=
      hev.mono fun y hy ↦ congrArg (fun u ↦ u l) hy
    rw [hfl.fderiv_eq]
  have hdiv : divergence (moebiusField a d) x =
      divergence (fueterMeridField (moebiusV0 a d) (moebiusVRho d)) x := by
    rw [divergence_def, divergence_def]
    exact Finset.sum_congr rfl fun i _ ↦ hpd i i
  refine ⟨?_, fun l m ↦ ?_⟩
  · change (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence (moebiusField a d) x -
      2 * (x 1 * moebiusField a d x 1 + x 2 * moebiusField a d x 2 +
        x 3 * moebiusField a d x 3) = 0
    rw [hdiv, hev.self_of_nhds]; exact hax.1
  · rw [hpd l m, hpd m l]; exact hax.2 l m

/-- Explicit $4 \times 4$ Jacobian matrix of the Möbius potential meridional field
`moebiusField`. -/
noncomputable def moebiusJacobianMatrix (d : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let denom := ((x 0 + d) ^ 2 + cylRho x ^ 2) ^ 2
  Matrix.of fun l m ↦
    if l = 0 then (if m = 0 then ((x 0 + d) ^ 2 - cylRho x ^ 2) / denom
      else 2 * (x 0 + d) * x m / denom)
    else if m = 0 then 2 * (x 0 + d) * x l / denom
    else if l = m then (-(x 0 + d) ^ 2 - cylRho x ^ 2 + 2 * x l ^ 2) / denom
    else 2 * x l * x m / denom

/-- On $\{\rho > 0\}$, the Jacobian matrix of `moebiusField a d` equals
`moebiusJacobianMatrix d x` (`\label{Jacobian-merid-4-Moebius}`). -/
theorem jacobianMatrix_moebiusField_eq (a d : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) :
    jacobianMatrix (moebiusField a d) x = moebiusJacobianMatrix d x := by
  have h_open : IsOpen {y : EuclideanSpace ℝ (Fin 4) | 0 < cylRho y} :=
    isOpen_lt continuous_const continuous_cylRho
  let D : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (y 0 + d) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  have hD_eq : ∀ y, D y = (y 0 + d) ^ 2 + cylRho y ^ 2 := fun y ↦ by
    dsimp only [D]; rw [cylRho_sq]; ring
  have hD_pos : 0 < D x := by rw [hD_eq]; exact moebius_denom_pos hx d
  have hD_inv := (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt x (hasFDerivAt_moebius_denom d x)
  ext l m
  rw [jacobianMatrix_def, Matrix.of_apply]
  have hfl : (fun y ↦ moebiusField a d y l) =ᶠ[𝓝 x]
      fun y ↦ -(y l + if l = 0 then d else 0) * (D y)⁻¹ + if l = 0 then a else 0 := by
    filter_upwards [h_open.mem_nhds hx] with y hy
    obtain ⟨h0, hm⟩ := moebiusField_apply a d hy
    rw [hD_eq]
    by_cases hl : l = 0
    · subst hl; simpa [div_eq_mul_inv] using h0
    · simpa [hl, div_eq_mul_inv] using hm l hl
  have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ -(y l + if l = 0 then d else 0))
      (-EuclideanSpace.proj (𝕜 := ℝ) l) x := ((hasFDerivAt_coord l x).add_const _).neg
  have hq : HasFDerivAt (fun y ↦ moebiusField a d y l) _ x :=
    ((hnum.mul hD_inv).add_const (if l = 0 then a else 0)).congr_of_eventuallyEq hfl
  have hD_ne : (x 0 + d) ^ 2 + cylRho x ^ 2 ≠ 0 := (moebius_denom_pos hx d).ne'
  rw [partialDeriv_of_hasFDerivAt hq m, moebiusJacobianMatrix, Matrix.of_apply]
  fin_cases l <;> fin_cases m
  all_goals
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      PiLp.single_apply, Function.comp_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hD_eq]
    field_simp [hD_ne]
    rw [cylRho_sq]
    ring

/-- Characteristic polynomial of the Möbius Jacobian matrix `\label{Jacobian-merid-4-Moebius}`:
$P(\lambda) = (\lambda + D^{-1})^3 (\lambda - D^{-1})$ where $D = (x_0 + d)^2 + \rho^2$. -/
theorem charpoly_moebiusField (a d : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    (jacobianMatrix (moebiusField a d) x).charpoly =
      (Polynomial.X - Polynomial.C (-1 / ((x 0 + d) ^ 2 + cylRho x ^ 2))) ^ 3 *
        (Polynomial.X - Polynomial.C (1 / ((x 0 + d) ^ 2 + cylRho x ^ 2))) := by
  rw [jacobianMatrix_moebiusField_eq a d hx]
  let M := moebiusJacobianMatrix d x
  have hsymm : M.IsSymm := by
    ext l m
    simp only [Matrix.transpose_apply, M, moebiusJacobianMatrix, Matrix.of_apply]
    by_cases hl : l = 0 <;> by_cases hm : m = 0 <;> by_cases hlm : l = m <;>
      simp [hl, hm, hlm, eq_comm, mul_comm, mul_left_comm, mul_assoc]
  set D : ℝ := (x 0 + d) ^ 2 + cylRho x ^ 2
  have hD_ne : D ≠ 0 := (moebius_denom_pos hx d).ne'
  have h2 : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := cylRho_sq x
  have hD_eq : D = (x 0 + d) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by dsimp only [D]; rw [h2]; ring
  let v : Fin 4 → ℝ := fun i ↦ if i = 0 then x 0 + d else x i
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l m ↦
    2 * v l * v m - if l = m then D else 0
  have hM_eq : ∀ l m : Fin 4, M l m = N l m / D ^ 2 := by
    intro l m
    fin_cases l <;> fin_cases m <;>
      simp only [M, N, v, moebiusJacobianMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, D] <;>
      (congr 1; ring)
  have hS : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = D := by
    simp only [v, Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [hD_eq]
  have hM1 : principalInvariant1 M = principalInvariant1 N / D ^ 2 := by
    rw [principalInvariant1_def, principalInvariant1_def]; simp only [hM_eq]; ring
  have hM2 : principalInvariant2 M = principalInvariant2 N / D ^ 4 := by
    rw [principalInvariant2_def, principalInvariant2_def]; simp only [hM_eq]; ring
  have hM3 : principalInvariant3 M = principalInvariant3 N / D ^ 6 := by
    rw [principalInvariant3_def, principalInvariant3_def]; simp only [hM_eq]; ring
  have hM4 : principalInvariant4 M = principalInvariant4 N / D ^ 8 := by
    rw [principalInvariant4_def, principalInvariant4_def]; simp only [hM_eq]; ring
  have hN1 : principalInvariant1 N = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - 4 * D := by
    rw [principalInvariant1_def]; simp only [N, Matrix.of_apply, ↓reduceIte]; ring
  have hN2 : principalInvariant2 N =
      6 * D ^ 2 - 6 * D * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    rw [principalInvariant2_def]; simp only [N, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; ring
  have hN3 : principalInvariant3 N =
      6 * D ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - 4 * D ^ 3 := by
    rw [principalInvariant3_def]; simp only [N, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; ring
  have hN4 : principalInvariant4 N =
      D ^ 4 - 2 * D ^ 3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    rw [principalInvariant4_def]; simp only [N, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; ring
  have hI1 : principalInvariant1 M = -2 / D := by
    rw [hM1, hN1, hS]; field_simp [hD_ne]; ring
  have hI2 : principalInvariant2 M = 0 := by
    rw [hM2, hN2, hS]; ring
  have hI3 : principalInvariant3 M = 2 / D ^ 3 := by
    rw [hM3, hN3, hS]; field_simp [hD_ne]; ring
  have hI4 : principalInvariant4 M = -1 / D ^ 4 := by
    rw [hM4, hN4, hS]; field_simp [hD_ne]; ring
  change M.charpoly = _
  rw [charpoly_eq_principalInvariants hsymm, hI1, hI2, hI3, hI4]
  apply Polynomial.funext; intro t
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  change t ^ 4 - (-2 / D) * t ^ 3 + 0 * t ^ 2 - 2 / D ^ 3 * t + -1 / D ^ 4 =
    (t - -1 / D) ^ 3 * (t - 1 / D)
  field_simp [hD_ne]; ring

/-- Eigenvalues of the Möbius Jacobian matrix (`\lambda_{0,1} = -1/((x_0+d)^2+\rho^2)` and
`\lambda_{2,3} = \pm 1/((x_0+d)^2+\rho^2)`). -/
theorem eigenvalues_moebiusField_iff (a d : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (t : ℝ) :
    (jacobianMatrix (moebiusField a d) x).charpoly.IsRoot t ↔
      t = -1 / ((x 0 + d) ^ 2 + cylRho x ^ 2) ∨ t = 1 / ((x 0 + d) ^ 2 + cylRho x ^ 2) := by
  rw [Polynomial.IsRoot, charpoly_moebiusField a d hx]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]

/-- The degenerate set of the Möbius Jacobian matrix `\label{Jacobian-merid-4-Moebius}` on
$\{\rho > 0\}$ is empty. -/
theorem degenerateSet_moebiusField_eq_empty (a d : ℝ) :
    degenerateSet (moebiusField a d) {x | 0 < cylRho x} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hdet⟩ ↦ ?_
  have hroot : (jacobianMatrix (moebiusField a d) x).charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hzero : Matrix.scalar (Fin 4) (0 : ℝ) - jacobianMatrix (moebiusField a d) x =
        -jacobianMatrix (moebiusField a d) x := by simp
    rw [hzero, Matrix.det_neg, Fintype.card_fin, neg_one_pow_mul_eq_zero_iff]
    exact hdet
  rw [eigenvalues_moebiusField_iff a d hx 0] at hroot
  have hpos : 0 < (x 0 + d) ^ 2 + cylRho x ^ 2 := moebius_denom_pos hx d
  rcases hroot with h1 | h2
  · linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos]
  · linarith [div_pos one_pos hpos]

end Papers.arxiv_2111_01580
