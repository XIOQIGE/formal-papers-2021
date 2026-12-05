module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, "A Null Infinity Layer for
   Wave Scattering", arXiv:2111.14217, https://arxiv.org/abs/2111.14217, DOI:
   https://doi.org/10.1137/25m1760404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14217.CylinderHelmholtz
public import Papers.arxiv_2111_14217.NullInfinityCompactification
public import Papers.arxiv_2111_14217.NullInfinityLayer

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.IntegerOrder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Cylinder Scattering in Null Infinity Compactification and Null Infinity Layer Coordinates

Formalization of two-dimensional polar compactified Helmholtz operators and sound-soft circular
cylinder wave scattering in rational null infinity compactification (NIC) and null infinity layer
(NIL) coordinates from Anıl Zenginoğlu, *A Null Infinity Layer for Wave Scattering*
(`arXiv:2111.14217`, `helmholtz.tex`, lines 400–455 & Figure 5),
verified under standard Lean axioms.

## Main declarations

* 2D polar compactified operators and pullback (`polarCompactRescale`, `polarCompact2DOp`,
  `polarNIC2DOp`, `polarCompact2DOp_eq_polarNIC2DOp`, `polarCompact2DOp_polarCompactRescale`,
  `contDiffAt_cylinderScattered_radius`).
* NIC cylinder scattering representation with $K = 1$ (`cylinderNICBoundaryData`, `cylinderNIC`,
  `cylinderNIC_eq_polarCompactRescale`, `nicInvMap_mem_Ioo`, `cylinderNIC_at_boundary`,
  `polarNIC2DOp_cylinderNIC`, `tendsto_cylinderNIC_one`).
* NIL cylinder scattering representation, interior identity, interface $C^2$ regularity, layer
  PDE, null-infinity limit, and concrete numerical-example instantiation (`nilBoost`,
  `cylinderNIL`, `cylinderNILUnscaled`, `cylinderNIL_eq_polarCompactRescale`,
  `cylinderNILUnscaled_eq_cylinderScattered_of_le`,
  `cylinderNIL_eq_sqrt_mul_cylinderScattered_of_le`, `cylinderNILUnscaled_at_boundary`,
  `cylinderNIL_at_boundary`, `contDiffAt_cylinderNILUnscaled_interface`,
  `contDiffAt_cylinderNIL_interface`, `polarCompact2DOp_cylinderNIL`,
  `tendsto_cylinderNIL_outer`, `softSound_cylinder_scattering_summary`).

## Source correspondence

* `helmholtz.tex`, Sec. 5.1.2 ("Example 3: Scattering of incoming
  waves", lines 400–455), `\eqref{eq:hyp_2d}`, `\eqref{eq:dirichlet}`, `\eqref{eq:soft_soln}`, and
  Figure 5.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Complex Filter Real Set Topology
open scoped ContDiff

/-! ### 1. 2D Polar Compactified Helmholtz Operators and Pullback Identity -/

/-- Two-dimensional polar fall-off, phase, and spatial compactification rescaling
$u(\rho, \theta) = \sqrt{g(\rho)}\, e^{-i k h(\rho)}\, U(g(\rho), \theta)$. -/
def polarCompactRescale (k : ℝ) (g h : ℝ → ℝ) (U : ℝ → ℝ → ℂ) (ρ θ : ℝ) : ℂ :=
  (Real.sqrt (g ρ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * U (g ρ) θ

theorem polarCompactRescale_def (k : ℝ) (g h : ℝ → ℝ) (U : ℝ → ℝ → ℂ) :
    polarCompactRescale k g h U = fun (ρ : ℝ) (θ : ℝ) ↦
      (Real.sqrt (g ρ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * U (g ρ) θ := by rfl

@[simp]
theorem polarCompactRescale_apply (k : ℝ) (g h : ℝ → ℝ) (U : ℝ → ℝ → ℂ) (ρ θ : ℝ) :
    polarCompactRescale k g h U ρ θ =
      (Real.sqrt (g ρ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * U (g ρ) θ := by rfl

/-- General two-dimensional compactified polar Helmholtz operator in coordinates $(\rho, \theta)$
with radial map $r = g(\rho)$, inverse Jacobian $G = (g')^{-1}$, and boost $H = G h'$. -/
def polarCompact2DOp (k : ℝ) (g G H : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (ρ θ : ℝ) : ℂ :=
  (G ρ : ℂ) * deriv (deriv (fun s ↦ u s θ)) ρ +
    (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv (fun s ↦ u s θ) ρ +
    (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * deriv (deriv (fun φ ↦ u ρ φ)) θ +
    ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) +
      (1 / 4 : ℂ) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
      Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u ρ θ

theorem polarCompact2DOp_def (k : ℝ) (g G H : ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    polarCompact2DOp k g G H u = fun (ρ : ℝ) (θ : ℝ) ↦
      (G ρ : ℂ) * deriv (deriv (fun s ↦ u s θ)) ρ +
        (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv (fun s ↦ u s θ) ρ +
        (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * deriv (deriv (fun φ ↦ u ρ φ)) θ +
        ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) +
          (1 / 4 : ℂ) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
          Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u ρ θ := by rfl

@[simp]
theorem polarCompact2DOp_apply (k : ℝ) (g G H : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (ρ θ : ℝ) :
    polarCompact2DOp k g G H u ρ θ =
      (G ρ : ℂ) * deriv (deriv (fun s ↦ u s θ)) ρ +
        (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv (fun s ↦ u s θ) ρ +
        (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) * deriv (deriv (fun φ ↦ u ρ φ)) θ +
        ((k : ℂ) ^ 2 * ((1 - (H ρ : ℂ) ^ 2) / (G ρ : ℂ)) +
          (1 / 4 : ℂ) * (1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) +
          Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * u ρ θ := by rfl

/-- Specific two-dimensional rational hyperboloidal Helmholtz operator in polar coordinates
$(\rho, \theta)$ before angular Fourier projection. -/
def polarNIC2DOp (k K : ℝ) (u : ℝ → ℝ → ℂ) (ρ θ : ℝ) : ℂ :=
  (nicOmega ρ : ℂ) ^ 2 * deriv (deriv (fun s ↦ u s θ)) ρ -
    2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
      deriv (fun s ↦ u s θ) ρ +
    (1 / (ρ : ℂ) ^ 2) * deriv (deriv (fun φ ↦ u ρ φ)) θ +
    ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) + 1 / (4 * (ρ : ℂ) ^ 2) +
      2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ θ

theorem polarNIC2DOp_def (k K : ℝ) (u : ℝ → ℝ → ℂ) :
    polarNIC2DOp k K u = fun (ρ : ℝ) (θ : ℝ) ↦
      (nicOmega ρ : ℂ) ^ 2 * deriv (deriv (fun s ↦ u s θ)) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv (fun s ↦ u s θ) ρ +
        (1 / (ρ : ℂ) ^ 2) * deriv (deriv (fun φ ↦ u ρ φ)) θ +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) +
          1 / (4 * (ρ : ℂ) ^ 2) +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ θ := by rfl

@[simp]
theorem polarNIC2DOp_apply (k K : ℝ) (u : ℝ → ℝ → ℂ) (ρ θ : ℝ) :
    polarNIC2DOp k K u ρ θ =
      (nicOmega ρ : ℂ) ^ 2 * deriv (deriv (fun s ↦ u s θ)) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv (fun s ↦ u s θ) ρ +
        (1 / (ρ : ℂ) ^ 2) * deriv (deriv (fun φ ↦ u ρ φ)) θ +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) +
          1 / (4 * (ρ : ℂ) ^ 2) +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ θ := by rfl

/-- Specialization of `polarCompact2DOp` to the rational hyperboloidal coordinate family
`(nicMap, nicMetricFactor, nicBoost K)` on `(0, 1)` for `K ≠ 0`. -/
theorem polarCompact2DOp_eq_polarNIC2DOp (k : ℝ) {K : ℝ} (hK : K ≠ 0) (u : ℝ → ℝ → ℂ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (θ : ℝ) :
    polarCompact2DOp k nicMap nicMetricFactor (nicBoost K) u ρ θ = polarNIC2DOp k K u ρ θ := by
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
  have h1c : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hρ.2.ne.symm : 1 - ρ ≠ 0)
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - ρ) ^ (2 - 1) * (0 - 1)) ρ :=
    ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).pow 2
  have hdG : deriv nicMetricFactor ρ = -2 * (1 - ρ) := by rw [nicMetricFactor_def, hd1.deriv]; ring
  have hdH : deriv (nicBoost K) ρ = 2 * (1 - ρ) / K := by
    have hfun : nicBoost K = fun s : ℝ ↦ 1 - (1 - s) ^ 2 * K⁻¹ := by ext s; simp [div_eq_mul_inv]
    rw [hfun, ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hd1.mul_const K⁻¹)).deriv]; ring
  rw [polarCompact2DOp_apply, polarNIC2DOp_apply, hdG, hdH]
  simp only [nicMetricFactor_apply, nicMap_apply, nicBoost_apply, nicOmega_apply]
  push_cast; field_simp [hρ0, h1c, hKc]; ring

private lemma contDiffAt_ofReal_sqrt {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (Real.sqrt t : ℂ)) r :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp r
    (Real.contDiffAt_rpow_const_of_ne hr (p := 1 / 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [Real.sqrt_eq_rpow])

private lemma hasDerivAt_ofReal_rpow_polar (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ p : ℝ) : ℂ)) (((p * t ^ (p - 1) : ℝ)) : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))

private lemma hasDerivAt_phaseExp_polar (k : ℝ) {h : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (h s : ℂ)))
      ((-Complex.I * (k : ℂ) * ((deriv h t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (h t : ℂ))) t := by
  simpa [mul_comm] using (hh.hasDerivAt.ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp

private lemma hasDerivAt_comp_real_complex_polar {w : ℝ → ℂ} {g : ℝ → ℝ} {s : ℝ}
    (hw : DifferentiableAt ℝ w (g s)) (hg : DifferentiableAt ℝ g s) :
    HasDerivAt (fun t ↦ w (g t)) (((deriv g s : ℝ) : ℂ) * deriv w (g s)) s := by
  simpa [Function.comp_def, Complex.real_smul] using
    (hw.hasFDerivAt.comp s hg.hasFDerivAt).hasDerivAt

private lemma sqrt_mul_radial_second_deriv {f : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffAt ℝ 2 f r) :
    deriv (deriv (fun t ↦ (Real.sqrt t : ℂ) * f t)) r +
        (1 / (4 * (r : ℂ) ^ 2)) * ((Real.sqrt r : ℂ) * f r) =
      (Real.sqrt r : ℂ) * (deriv (deriv f) r + (1 / (r : ℂ)) * deriv f r) := by
  let α : ℝ := 1 / 2
  have hf_diff : DifferentiableAt ℝ f r := hf.differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (deriv f) r :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : (fun t ↦ (Real.sqrt t : ℂ) * f t) = fun t ↦ ((t ^ α : ℝ) : ℂ) * f t :=
    funext fun t ↦ by simp [α, Real.sqrt_eq_rpow]
  have hd1_ev : deriv (fun t ↦ ((t ^ α : ℝ) : ℂ) * f t) =ᶠ[𝓝 r] fun t ↦
      (((α * t ^ (α - 1) : ℝ)) : ℂ) * f t + ((t ^ α : ℝ) : ℂ) * deriv f t := by
    filter_upwards [Ioi_mem_nhds hr,
      (hf.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)] with t ht hft
    exact ((hasDerivAt_ofReal_rpow_polar α ht).fun_mul hft.hasDerivAt).deriv
  have hd2 : deriv (deriv (fun t ↦ ((t ^ α : ℝ) : ℂ) * f t)) r =
      (((α * ((α - 1) * r ^ (α - 1 - 1)) : ℝ)) : ℂ) * f r +
        2 * (((α * r ^ (α - 1) : ℝ)) : ℂ) * deriv f r + ((r ^ α : ℝ) : ℂ) * deriv (deriv f) r := by
    rw [hd1_ev.deriv_eq]
    have hp1 : HasDerivAt (fun t : ℝ ↦ (((α * t ^ (α - 1) : ℝ)) : ℂ))
        (((α * ((α - 1) * r ^ (α - 1 - 1)) : ℝ)) : ℂ) r := by
      simpa [Complex.ofReal_mul] using (hasDerivAt_ofReal_rpow_polar (α - 1) hr).const_mul (α : ℂ)
    rw [((hp1.fun_mul hf_diff.hasDerivAt).fun_add
      ((hasDerivAt_ofReal_rpow_polar α hr).fun_mul hdf_diff.hasDerivAt)).deriv]; ring
  have hpow1 : r ^ (α - 1) = Real.sqrt r / r := by
    rw [Real.rpow_sub hr, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpow2 : r ^ (α - 1 - 1) = Real.sqrt r / r ^ 2 := by
    rw [sub_sub, Real.rpow_sub hr, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
  rw [hfun, hd2, hpow1, hpow2, show r ^ α = Real.sqrt r from (Real.sqrt_eq_rpow r).symm]
  simp only [α]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring

/-- Pullback/conjugation identity for `polarCompact2DOp` applied to `polarCompactRescale`. -/
theorem polarCompact2DOp_polarCompactRescale (k : ℝ) {g G h H : ℝ → ℝ} {U : ℝ → ℝ → ℂ}
    {ρ : ℝ} (θ : ℝ) (hg_pos : 0 < g ρ) (hdg_pos : 0 < deriv g ρ)
    (hG : G =ᶠ[𝓝 ρ] fun s ↦ (deriv g s)⁻¹) (hH : H =ᶠ[𝓝 ρ] fun s ↦ G s * deriv h s)
    (hg : ContDiffAt ℝ 2 g ρ) (hh : ContDiffAt ℝ 2 h ρ)
    (hU_rad : ContDiffAt ℝ 2 (fun r ↦ U r θ) (g ρ)) :
    polarCompact2DOp k g G H (polarCompactRescale k g h U) ρ θ =
      (1 / (G ρ : ℂ)) * (Real.sqrt (g ρ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) * polarHelmholtz2DOp k U (g ρ) θ := by
  let w : ℝ → ℂ := fun r ↦ (Real.sqrt r : ℂ) * U r θ
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (k : ℂ) * (h s : ℂ))
  let u₀ : ℝ → ℂ := fun s ↦ polarCompactRescale k g h U s θ
  have hw_cd : ContDiffAt ℝ 2 w (g ρ) := (contDiffAt_ofReal_sqrt hg_pos.ne').mul hU_rad
  have hdg_cd : ContDiffAt ℝ 1 (deriv g) ρ := hg.derivWithin (m := 1) (by norm_num)
  have hG_cd : ContDiffAt ℝ 1 G ρ := (hdg_cd.inv hdg_pos.ne').congr_of_eventuallyEq hG
  have hH_cd : ContDiffAt ℝ 1 H ρ :=
    (hG_cd.mul (hh.derivWithin (m := 1) (by norm_num))).congr_of_eventuallyEq hH
  have hu_eq : u₀ = fun s ↦ E s * w (g s) := funext fun s ↦ by
    simp only [u₀, E, w, polarCompactRescale_apply]; ring
  have hu_cd : ContDiffAt ℝ 2 u₀ ρ := hu_eq ▸
    (Complex.contDiff_exp.contDiffAt.comp ρ
      (contDiff_const.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ hh))).mul
      (hw_cd.comp ρ hg)
  have hG_ne : (G ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [hG.self_of_nhds]; positivity)
  have hg_ne : (g ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  have hflux_ev : (fun s ↦ (G s : ℂ) * deriv u₀ s + Complex.I * (k : ℂ) * (H s : ℂ) * u₀ s)
      =ᶠ[𝓝 ρ] fun s ↦ E s * deriv w (g s) := by
    filter_upwards [hG, hH, hdg_cd.continuousAt.eventually (Ioi_mem_nhds hdg_pos),
      (hg.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num),
      (hh.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num),
      hg.continuousAt.eventually ((hw_cd.eventually (by simp)).mono fun r hr ↦
        hr.differentiableAt (by norm_num))] with s hGs hHs hdgs hgs hhs hws
    have hdu_s : deriv u₀ s = (-Complex.I * (k : ℂ) * ((deriv h s : ℝ) : ℂ)) * E s * w (g s) +
        E s * (((deriv g s : ℝ) : ℂ) * deriv w (g s)) := by
      rw [hu_eq]
      exact ((hasDerivAt_phaseExp_polar k hhs).fun_mul
        (hasDerivAt_comp_real_complex_polar hws hgs)).deriv
    have hGs_mul : (G s : ℂ) * ((deriv g s : ℝ) : ℂ) = 1 := by
      rw [hGs, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hdgs.ne')]
    rw [hdu_s, hu_eq, hHs]; push_cast
    linear_combination (E s * deriv w (g s)) * hGs_mul
  have hflux_at := hflux_ev.self_of_nhds
  have hflux_deriv : ((deriv G ρ : ℝ) : ℂ) * deriv u₀ ρ + (G ρ : ℂ) * deriv (deriv u₀) ρ +
      Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ) * u₀ ρ +
      Complex.I * (k : ℂ) * (H ρ : ℂ) * deriv u₀ ρ =
      (-Complex.I * (k : ℂ) * ((deriv h ρ : ℝ) : ℂ)) *
        ((G ρ : ℂ) * deriv u₀ ρ + Complex.I * (k : ℂ) * (H ρ : ℂ) * u₀ ρ) +
      E ρ * (((deriv g ρ : ℝ) : ℂ) * deriv (deriv w) (g ρ)) := by
    have hL := ((hG_cd.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp.fun_mul
      ((hu_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).fun_add
      (((hH_cd.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp.const_mul
        (Complex.I * (k : ℂ))).fun_mul (hu_cd.differentiableAt (by norm_num)).hasDerivAt)
    have hR := (hasDerivAt_phaseExp_polar k (hh.differentiableAt (by norm_num))).fun_mul
      (hasDerivAt_comp_real_complex_polar
        ((hw_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        (hg.differentiableAt (by norm_num)))
    have hd_eq := hL.deriv.symm.trans (hflux_ev.deriv_eq.trans hR.deriv)
    dsimp only [E] at hflux_at ⊢
    linear_combination hd_eq + (-Complex.I * (k : ℂ) * ((deriv h ρ : ℝ) : ℂ)) * hflux_at.symm
  rw [show ((deriv h ρ : ℝ) : ℂ) = (H ρ : ℂ) / (G ρ : ℂ) by
      rw [hH.self_of_nhds, Complex.ofReal_mul, mul_div_cancel_left₀ _ hG_ne],
    show ((deriv g ρ : ℝ) : ℂ) = 1 / (G ρ : ℂ) by
      rw [hG.self_of_nhds, Complex.ofReal_inv, one_div, inv_inv],
    congrFun hu_eq ρ] at hflux_deriv
  have hmain : (G ρ : ℂ) * deriv (deriv u₀) ρ +
      (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv u₀ ρ =
      ((k : ℂ) ^ 2 * ((H ρ : ℂ) ^ 2 / (G ρ : ℂ)) -
        Complex.I * (k : ℂ) * ((deriv H ρ : ℝ) : ℂ)) * (E ρ * w (g ρ)) +
      (1 / (G ρ : ℂ)) * E ρ * deriv (deriv w) (g ρ) := by
    field_simp [hG_ne] at hflux_deriv ⊢
    linear_combination hflux_deriv - ((k : ℂ) ^ 2 * (H ρ : ℂ) ^ 2 * E ρ * w (g ρ)) * Complex.I_sq
  have hang : deriv (deriv (fun φ ↦ polarCompactRescale k g h U ρ φ)) θ =
      ((Real.sqrt (g ρ) : ℂ) * E ρ) * deriv (deriv (fun φ ↦ U (g ρ) φ)) θ := by
    have h1 : deriv (fun φ ↦ polarCompactRescale k g h U ρ φ) =
        fun φ ↦ ((Real.sqrt (g ρ) : ℂ) * E ρ) * deriv (fun ψ ↦ U (g ρ) ψ) φ :=
      funext fun φ ↦ by dsimp only [E]; simp_rw [polarCompactRescale_apply, deriv_const_mul_field]
    rw [h1, deriv_const_mul_field]
  have hw_dd : deriv (deriv w) (g ρ) =
      (Real.sqrt (g ρ) : ℂ) * (deriv (deriv (fun t ↦ U t θ)) (g ρ) +
        (1 / (g ρ : ℂ)) * deriv (fun t ↦ U t θ) (g ρ)) - (1 / (4 * (g ρ : ℂ) ^ 2)) * w (g ρ) := by
    have hrad := sqrt_mul_radial_second_deriv hg_pos hU_rad
    dsimp only [w] at hrad ⊢; linear_combination hrad
  rw [polarCompact2DOp_apply, polarHelmholtz2DOp_def, hang]
  change (G ρ : ℂ) * deriv (deriv u₀) ρ +
    (((deriv G ρ : ℝ) : ℂ) + 2 * Complex.I * (k : ℂ) * (H ρ : ℂ)) * deriv u₀ ρ + _ + _ * u₀ ρ = _
  rw [add_assoc ((G ρ : ℂ) * _) _, ← add_assoc, hmain, congrFun hu_eq ρ, hw_dd]
  dsimp only [w, E]; field_simp [hG_ne, hg_ne]; ring

private lemma exists_compact_cylinder_majorant {k R₀ a b : ℝ} (ha : R₀ ≤ a) (hk : 0 < k)
    (θ : ℝ) (q : ℕ) {g : ℤ → ℝ → ℂ} (hsym : ∀ m x, g (-m) x = (-1 : ℂ) ^ m * g m x)
    (hcont₀ : ContinuousOn (g 0) (Set.Icc (k * a) (k * b)))
    (hpos : ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, k * R₀ ≤ x →
      ‖(Real.besselJ m (k * R₀) : ℂ) * g m x / Complex.hankelH1Int m (k * R₀)‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ)) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ t ∈ Set.Icc a b,
      ‖cylinderCoeff k R₀ m * ((k : ℂ) ^ q * g m (k * t)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ u m := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀
  obtain ⟨C, _, A, _, hgpos⟩ := hpos
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then ‖cylinderCoeff k R₀ 0‖ * max B₀ 0 else C * A ^ n / ((n - 1).factorial : ℝ)
  have hf_sum : Summable f := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ by dsimp [f]; positivity)
      (fun j ↦ by dsimp [f]; exact le_of_eq (by rw [pow_succ]; ring))
      ((Real.summable_pow_div_factorial A).mul_left (C * A))
  refine ⟨fun m : ℤ ↦ k ^ q * f m.natAbs,
    ((summable_int_iff_summable_nat_and_neg).mpr
      ⟨by simpa using hf_sum, by simpa using hf_sum⟩).mul_left (k ^ q), fun m t ht ↦ ?_⟩
  have hkt_mem : k * t ∈ Set.Icc (k * a) (k * b) :=
    ⟨mul_le_mul_of_nonneg_left ht.1 hk.le, mul_le_mul_of_nonneg_left ht.2 hk.le⟩
  have hkt_ge : k * R₀ ≤ k * t := mul_le_mul_of_nonneg_left (ha.trans ht.1) hk.le
  have hexp1 : ‖Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp1, mul_one, mul_left_comm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hk.le]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk.le q)
  by_cases hm : m = 0
  · subst hm; simp only [Int.natAbs_zero, f, ↓reduceIte, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hB₀ (k * t) hkt_mem).trans (le_max_left _ _)) (norm_nonneg _)
  · set n : ℕ := m.natAbs
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm)
    have hn_eq : ‖cylinderCoeff k R₀ n * g n (k * t)‖ =
        ‖(Real.besselJ n (k * R₀) : ℂ) * g n (k * t) / Complex.hankelH1Int n (k * R₀)‖ := by
      rw [cylinderCoeff_def, Int.cast_natCast,
        show -(Complex.I ^ (n : ℤ)) * (Real.besselJ (n : ℝ) (k * R₀) : ℂ) /
            Complex.hankelH1Int n (k * R₀) * g n (k * t) =
          -(Complex.I ^ (n : ℤ)) * ((Real.besselJ (n : ℝ) (k * R₀) : ℂ) * g n (k * t) /
            Complex.hankelH1Int n (k * R₀)) by ring,
        norm_mul, norm_neg, norm_zpow, Complex.norm_I, one_zpow, one_mul]
    have hnorm_eq : ‖cylinderCoeff k R₀ m * g m (k * t)‖ =
        ‖(Real.besselJ n (k * R₀) : ℂ) * g n (k * t) / Complex.hankelH1Int n (k * R₀)‖ := by
      rcases Int.natAbs_eq m with h | h
      · rw [h, hn_eq]
      · have hsq : (-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) ^ (n : ℤ) = 1 := by
          rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_zpow]
        rw [h, cylinderCoeff_neg, hsym,
          show ((-1 : ℂ) ^ (n : ℤ) * cylinderCoeff k R₀ n) * ((-1 : ℂ) ^ (n : ℤ) * g n (k * t)) =
            ((-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) ^ (n : ℤ)) * (cylinderCoeff k R₀ n * g n (k * t)) by
            ring, hsq, one_mul, hn_eq]
    change ‖cylinderCoeff k R₀ m * g m (k * t)‖ ≤ f n
    rw [hnorm_eq]; dsimp [f]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)]
    exact hgpos n hn (k * t) hkt_ge

/-- Radial $C^2$ regularity of `cylinderScattered k R₀` on the exterior domain `R₀ < r`. -/
theorem contDiffAt_cylinderScattered_radius {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hr : R₀ < r) (θ : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ cylinderScattered k R₀ t θ) r := by
  let r₁ : ℝ := (R₀ + r) / 2
  let r₂ : ℝ := r + 1
  have hr₁ : R₀ < r₁ := by dsimp [r₁]; linarith
  have hr_mem : r ∈ Set.Ioo r₁ r₂ := ⟨by dsimp [r₁]; linarith, by dsimp [r₂]; linarith⟩
  have hx₀ : 0 < k * R₀ := mul_pos hk hR₀
  set E : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  have hsym₁ (m : ℤ) (x : ℝ) :
      deriv (Complex.hankelH1Int (-m)) x = (-1 : ℂ) ^ m * deriv (Complex.hankelH1Int m) x := by
    rw [funext (Complex.hankelH1Int_neg_int m), deriv_const_mul_field]
  have hsym₂ (m : ℤ) (x : ℝ) : deriv (deriv (Complex.hankelH1Int (-m))) x =
      (-1 : ℂ) ^ m * deriv (deriv (Complex.hankelH1Int m)) x := by
    rw [funext (hsym₁ m), deriv_const_mul_field]
  have hcd_m (m : ℤ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 3 (Complex.hankelH1Int m) x :=
    (Complex.contDiffAt_hankelH1Int m hx).of_le (by simp)
  obtain ⟨u₁, hu₁, hbd₁⟩ := exists_compact_cylinder_majorant (b := r₂)
    (g := fun m x ↦ deriv (Complex.hankelH1Int m) x) hr₁.le hk θ 1 hsym₁
    (fun x hx ↦ ((hcd_m 0 (lt_of_lt_of_le (mul_pos hk (hR₀.trans hr₁)) hx.1)).derivWithin
      (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
    (Complex.exists_norm_besselJ_mul_deriv_hankelH1Int_div_le hx₀)
  obtain ⟨u₂, hu₂, hbd₂⟩ := exists_compact_cylinder_majorant (b := r₂)
    (g := fun m x ↦ deriv (deriv (Complex.hankelH1Int m)) x) hr₁.le hk θ 2 hsym₂
    (fun x hx ↦ (((hcd_m 0 (lt_of_lt_of_le (mul_pos hk (hR₀.trans hr₁)) hx.1)).derivWithin
      (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
    (Complex.exists_norm_besselJ_mul_deriv_deriv_hankelH1Int_div_le hx₀)
  have hd_mode₁ (m : ℤ) {y : ℝ} (hy : y ∈ Set.Ioo r₁ r₂) :
      HasDerivAt (fun t ↦ cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * t) * E m)
        (cylinderCoeff k R₀ m * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * y)) * E m) y := by
    have hky : 0 < k * y := mul_pos hk ((hR₀.trans hr₁).trans hy.1)
    have hh : HasDerivAt (fun t : ℝ ↦ Complex.hankelH1Int m (k * t))
        ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * y)) y := by
      simpa [Function.comp_def, Complex.real_smul] using
        ((hcd_m m hky).differentiableAt (by norm_num)).hasDerivAt.scomp y
          ((hasDerivAt_id y).const_mul k |>.congr_deriv (mul_one k))
    exact (hh.const_mul (cylinderCoeff k R₀ m)).mul_const (E m)
  have hd_mode₂ (m : ℤ) {y : ℝ} (hy : y ∈ Set.Ioo r₁ r₂) :
      HasDerivAt (fun t ↦ cylinderCoeff k R₀ m *
          ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * t)) * E m)
        (cylinderCoeff k R₀ m *
          ((k : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * y)) * E m) y := by
    have hky : 0 < k * y := mul_pos hk ((hR₀.trans hr₁).trans hy.1)
    have hdh := ((hcd_m m hky).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun t : ℝ ↦ deriv (Complex.hankelH1Int m) (k * t))
        ((k : ℂ) * deriv (deriv (Complex.hankelH1Int m)) (k * y)) y := by
      simpa [Function.comp_def, Complex.real_smul] using
        hdh.hasDerivAt.scomp y ((hasDerivAt_id y).const_mul k |>.congr_deriv (mul_one k))
    exact ((h1.const_mul (k : ℂ) |>.congr_deriv (by ring)).const_mul
      (cylinderCoeff k R₀ m)).mul_const (E m)
  have hbd₁' (m : ℤ) (z : ℝ) (hz : z ∈ Set.Icc r₁ r₂) :
      ‖cylinderCoeff k R₀ m * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * z)) * E m‖ ≤ u₁ m := by
    simpa [pow_one] using hbd₁ m z hz
  have hdiff₀ : DifferentiableOn ℝ (fun t ↦ cylinderScattered k R₀ t θ) (Set.Ioo r₁ r₂) := by
    intro y hy
    rw [funext fun t ↦ cylinderScattered_def k R₀ t θ]
    exact (hasDerivAt_tsum_of_isPreconnected hu₁ isOpen_Ioo isPreconnected_Ioo
      (fun m _ hz ↦ hd_mode₁ m hz) (fun m z hz ↦ hbd₁' m z ⟨hz.1.le, hz.2.le⟩) hr_mem
      (summable_cylinderScattered hk hR₀ (hr₁.trans hr_mem.1).le θ)
      hy).differentiableAt.differentiableWithinAt
  have hdiff₁ : DifferentiableOn ℝ (deriv (fun t ↦ cylinderScattered k R₀ t θ))
      (Set.Ioo r₁ r₂) := by
    intro y hy
    have hev : deriv (fun t ↦ cylinderScattered k R₀ t θ) =ᶠ[𝓝 y] fun z ↦
        ∑' m : ℤ, cylinderCoeff k R₀ m * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * z)) * E m :=
      by filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
           using deriv_cylinderScattered_radius hk hR₀ (hr₁.trans hz.1) θ
    exact ((hasDerivAt_tsum_of_isPreconnected hu₂ isOpen_Ioo isPreconnected_Ioo
      (fun m _ hz ↦ hd_mode₂ m hz) (fun m z hz ↦ hbd₂ m z ⟨hz.1.le, hz.2.le⟩) hr_mem
      (.of_norm_bounded hu₁ fun m ↦ hbd₁' m r ⟨hr_mem.1.le, hr_mem.2.le⟩)
      hy).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  have hcont₂ : ContinuousOn (deriv (deriv (fun t ↦ cylinderScattered k R₀ t θ)))
      (Set.Ioo r₁ r₂) := by
    refine (continuousOn_tsum (s := Set.Ioo r₁ r₂) (fun m y hy ↦ ?_) hu₂
      (fun m y hy ↦ hbd₂ m y ⟨hy.1.le, hy.2.le⟩)).congr
      fun y hy ↦ deriv_deriv_cylinderScattered_radius hk hR₀ (hr₁.trans hy.1) θ
    have hky : 0 < k * y := mul_pos hk ((hR₀.trans hr₁).trans hy.1)
    have hdd := (((hcd_m m hky).derivWithin (m := 2) (by norm_num)).derivWithin
      (m := 1) (by norm_num)).continuousAt
    exact ((continuousAt_const.mul (continuousAt_const.mul
      (hdd.comp (continuous_const.mul continuous_id).continuousAt))).mul
      continuousAt_const).continuousWithinAt
  have hcd₂ : ContDiffOn ℝ 2 (fun t ↦ cylinderScattered k R₀ t θ) (Set.Ioo r₁ r₂) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hdiff₀, fun h ↦ by simp at h, ?_⟩
    rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hdiff₁, fun h ↦ by simp at h, contDiffOn_zero.mpr hcont₂⟩
  exact hcd₂.contDiffAt (isOpen_Ioo.mem_nhds hr_mem)

/-! ### 2. NIC Cylinder Scattering Representation (`K = 1`) -/

/-- Transformed sound-soft Dirichlet boundary data at $\rho_0 = g^{-1}(R_0)$ in NIC coordinates. -/
def cylinderNICBoundaryData (k R₀ θ : ℝ) : ℂ :=
  (Real.sqrt R₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * ((R₀ - nicInvMap R₀ : ℝ) : ℂ)) *
    (-incidentPlaneWave2D k R₀ θ)

theorem cylinderNICBoundaryData_def (k R₀ : ℝ) :
    cylinderNICBoundaryData k R₀ = fun (θ : ℝ) ↦
      (Real.sqrt R₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * ((R₀ - nicInvMap R₀ : ℝ) : ℂ)) *
        (-incidentPlaneWave2D k R₀ θ) := by rfl

@[simp]
theorem cylinderNICBoundaryData_apply (k R₀ θ : ℝ) :
    cylinderNICBoundaryData k R₀ θ =
      (Real.sqrt R₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * ((R₀ - nicInvMap R₀ : ℝ) : ℂ)) *
        (-incidentPlaneWave2D k R₀ θ) := by rfl

/-- Transformed sound-soft circular cylinder scattered field in NIC coordinates with $K = 1$. -/
def cylinderNIC (k R₀ ρ θ : ℝ) : ℂ :=
  (Real.sqrt (nicMap ρ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) *
    ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nicMap ρ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

theorem cylinderNIC_def (k R₀ : ℝ) :
    cylinderNIC k R₀ = fun (ρ : ℝ) (θ : ℝ) ↦
      (Real.sqrt (nicMap ρ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) *
        ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nicMap ρ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

@[simp]
theorem cylinderNIC_apply (k R₀ ρ θ : ℝ) :
    cylinderNIC k R₀ ρ θ =
      (Real.sqrt (nicMap ρ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) *
        ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nicMap ρ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

/-- Identity between `cylinderNIC` and `polarCompactRescale` with `nicMap` and `nicHeight 1`
applied to `cylinderScattered k R₀`. -/
theorem cylinderNIC_eq_polarCompactRescale (k R₀ ρ θ : ℝ) :
    cylinderNIC k R₀ ρ θ =
      polarCompactRescale k nicMap (nicHeight 1) (cylinderScattered k R₀) ρ θ := by
  rw [cylinderNIC_apply, polarCompactRescale_apply,
    cylinderScattered_eq_scaledSeries k R₀ (nicMap ρ) θ, nicHeight_apply, div_one]
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((nicMap ρ - ρ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (nicMap ρ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination -(Real.sqrt (nicMap ρ) : ℂ) *
    (∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nicMap ρ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) * hexp

/-- For `0 < R₀`, the compactified obstacle radius `nicInvMap R₀ = R₀ / (1 + R₀)` lies strictly in
`(0, 1)`. -/
theorem nicInvMap_mem_Ioo {R₀ : ℝ} (hR₀ : 0 < R₀) : nicInvMap R₀ ∈ Set.Ioo 0 1 := by
  rw [nicInvMap_apply]
  exact ⟨div_pos hR₀ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Sound-soft Dirichlet boundary condition in NIC coordinates at `ρ₀ = nicInvMap R₀`. -/
theorem cylinderNIC_at_boundary {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (θ : ℝ) :
    cylinderNIC k R₀ (nicInvMap R₀) θ = cylinderNICBoundaryData k R₀ θ := by
  rw [cylinderNIC_eq_polarCompactRescale, polarCompactRescale_apply, cylinderNICBoundaryData_apply,
    nicHeight_apply, div_one, nicMap_nicInvMap (by linarith : R₀ ≠ -1),
    cylinderScattered_at_boundary hk hR₀ θ]

private lemma lt_nicMap_of_mem_Ioo {R₀ ρ : ℝ} (hR₀ : 0 < R₀)
    (hρ : ρ ∈ Set.Ioo (nicInvMap R₀) 1) : R₀ < nicMap ρ := by
  have hlt : R₀ / (1 + R₀) < ρ := by simpa [nicInvMap_apply] using hρ.1
  have hmul : R₀ < ρ * (1 + R₀) := (div_lt_iff₀ (by linarith : 0 < 1 + R₀)).mp hlt
  rw [nicMap_apply, lt_div_iff₀ (sub_pos.mpr hρ.2)]; linarith

/-- In NIC coordinates (`K = 1`), `cylinderNIC k R₀` satisfies the homogeneous 2D hyperboloidal
Helmholtz equation `polarNIC2DOp k 1` on `ρ ∈ (nicInvMap R₀, 1)`. -/
theorem polarNIC2DOp_cylinderNIC {k R₀ ρ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hρ : ρ ∈ Set.Ioo (nicInvMap R₀) 1) (θ : ℝ) :
    polarNIC2DOp k 1 (cylinderNIC k R₀) ρ θ = 0 := by
  have hρ01 : ρ ∈ Set.Ioo 0 1 := ⟨(nicInvMap_mem_Ioo hR₀).1.trans hρ.1, hρ.2⟩
  have hR₀_lt : R₀ < nicMap ρ := lt_nicMap_of_mem_Ioo hR₀ hρ
  have hg_pos : 0 < nicMap ρ := hR₀.trans hR₀_lt
  have hdg_pos : 0 < deriv nicMap ρ := by
    rw [(hasDerivAt_nicMap hρ01.2.ne).deriv]; exact inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hρ01.2))
  have hG : nicMetricFactor =ᶠ[𝓝 ρ] fun s ↦ (deriv nicMap s)⁻¹ := by
    filter_upwards [Iio_mem_nhds hρ01.2] with _ hs
      using (deriv_nicMap_inv_eq_nicMetricFactor hs.ne).symm
  have hH : nicBoost 1 =ᶠ[𝓝 ρ] fun s ↦ nicMetricFactor s * deriv (nicHeight 1) s := by
    filter_upwards [Iio_mem_nhds hρ01.2] with _ hs
      using (nicMetricFactor_mul_deriv_nicHeight_eq_nicBoost 1 hs.ne).symm
  have hg_cd : ContDiffAt ℝ 2 nicMap ρ := by
    rw [nicMap_def]
    exact contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr hρ01.2.ne.symm)
  have hh_cd : ContDiffAt ℝ 2 (nicHeight 1) ρ := by
    rw [nicHeight_def]; exact hg_cd.sub (contDiffAt_id.div_const 1)
  rw [← polarCompact2DOp_eq_polarNIC2DOp k one_ne_zero _ hρ01 θ,
    show cylinderNIC k R₀ = polarCompactRescale k nicMap (nicHeight 1) (cylinderScattered k R₀)
      from funext₂ (cylinderNIC_eq_polarCompactRescale k R₀),
    polarCompact2DOp_polarCompactRescale k θ hg_pos hdg_pos hG hH hg_cd hh_cd
      (contDiffAt_cylinderScattered_radius hk hR₀ hR₀_lt θ),
    polarHelmholtz2DOp_cylinderScattered hk hR₀ hR₀_lt θ, mul_zero]

/-- Direct extraction of the far-field pattern at null infinity $\rho \to 1^-$ in NIC coordinates
(`K = 1`). -/
theorem tendsto_cylinderNIC_one {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (θ : ℝ) :
    Filter.Tendsto (fun ρ ↦ cylinderNIC k R₀ ρ θ) (nhdsWithin 1 (Set.Iio 1))
      (nhds (Complex.exp (Complex.I * (k : ℂ)) * cylinderFarField k R₀ θ)) := by
  have hexp : Filter.Tendsto (fun ρ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.exp (Complex.I * (k : ℂ)))) := by
    simpa using (by fun_prop :
      ContinuousAt (fun ρ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ))) 1).tendsto.mono_left
      nhdsWithin_le_nhds
  exact (hexp.mul ((tendsto_sqrt_mul_scaledCylinderSeries hk hR₀ θ).comp
    tendsto_nicMap_atTop)).congr fun ρ ↦ by
      rw [cylinderNIC_apply]; dsimp only [Function.comp_apply]; ring

/-! ### 3. NIL Cylinder Scattering Representation, Interior Agreement & Interface Matching -/

/-- Null infinity layer boost profile $H(\rho) = G(\rho) h'(\rho)$. -/
def nilBoost (R S : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  nilMetricFactor R S n ρ * deriv (nilHeight R S n) ρ

theorem nilBoost_def (R S : ℝ) (n : ℕ) :
    nilBoost R S n = fun ρ ↦ nilMetricFactor R S n ρ * deriv (nilHeight R S n) ρ := by rfl

@[simp]
theorem nilBoost_apply (R S : ℝ) (n : ℕ) (ρ : ℝ) :
    nilBoost R S n ρ = nilMetricFactor R S n ρ * deriv (nilHeight R S n) ρ := by rfl

/-- Transformed sound-soft circular cylinder scattered field in NIL coordinates with spatial layer
map `r = nilMap R S n` and `K = 1`. -/
def cylinderNIL (k R₀ R S : ℝ) (n : ℕ) (ρ θ : ℝ) : ℂ :=
  (Real.sqrt (nilMap R S n ρ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) *
    ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nilMap R S n ρ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

theorem cylinderNIL_def (k R₀ R S : ℝ) (n : ℕ) :
    cylinderNIL k R₀ R S n = fun (ρ : ℝ) (θ : ℝ) ↦
      (Real.sqrt (nilMap R S n ρ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) *
        ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nilMap R S n ρ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

@[simp]
theorem cylinderNIL_apply (k R₀ R S : ℝ) (n : ℕ) (ρ θ : ℝ) :
    cylinderNIL k R₀ R S n ρ θ =
      (Real.sqrt (nilMap R S n ρ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) *
        ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nilMap R S n ρ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

/-- Phase-rescaled (radially unscaled) NIL cylinder scattered field
$e^{-i k h(\rho)} U(g(\rho), \theta)$, which agrees identically with $U(\rho, \theta)$ on the
interior domain $\rho \le R$. -/
def cylinderNILUnscaled (k R₀ R S : ℝ) (n : ℕ) (ρ θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (nilHeight R S n ρ : ℂ)) *
    cylinderScattered k R₀ (nilMap R S n ρ) θ

theorem cylinderNILUnscaled_def (k R₀ R S : ℝ) (n : ℕ) :
    cylinderNILUnscaled k R₀ R S n = fun (ρ : ℝ) (θ : ℝ) ↦
      Complex.exp (-Complex.I * (k : ℂ) * (nilHeight R S n ρ : ℂ)) *
        cylinderScattered k R₀ (nilMap R S n ρ) θ := by rfl

@[simp]
theorem cylinderNILUnscaled_apply (k R₀ R S : ℝ) (n : ℕ) (ρ θ : ℝ) :
    cylinderNILUnscaled k R₀ R S n ρ θ =
      Complex.exp (-Complex.I * (k : ℂ) * (nilHeight R S n ρ : ℂ)) *
        cylinderScattered k R₀ (nilMap R S n ρ) θ := by rfl

/-- Identity between `cylinderNIL` and `polarCompactRescale` with `(nilMap R S n, nilHeight R S n)`
applied to `cylinderScattered k R₀`. -/
theorem cylinderNIL_eq_polarCompactRescale (k R₀ R S : ℝ) (n : ℕ) (ρ θ : ℝ) :
    cylinderNIL k R₀ R S n ρ θ =
      polarCompactRescale k (nilMap R S n) (nilHeight R S n) (cylinderScattered k R₀) ρ θ := by
  rw [cylinderNIL_apply, polarCompactRescale_apply,
    cylinderScattered_eq_scaledSeries k R₀ (nilMap R S n ρ) θ, nilHeight_def]
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((nilMap R S n ρ - ρ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (nilMap R S n ρ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination -(Real.sqrt (nilMap R S n ρ) : ℂ) *
    (∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * nilMap R S n ρ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) * hexp

theorem cylinderNIL_eq_sqrt_mul_cylinderNILUnscaled (k R₀ R S : ℝ) (n : ℕ) (ρ θ : ℝ) :
    cylinderNIL k R₀ R S n ρ θ =
      (Real.sqrt (nilMap R S n ρ) : ℂ) * cylinderNILUnscaled k R₀ R S n ρ θ := by
  rw [cylinderNIL_eq_polarCompactRescale, polarCompactRescale_apply, cylinderNILUnscaled_apply,
    mul_assoc]

private lemma nilMap_of_le_polar {R S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ≤ R) :
    nilMap R S n ρ = ρ := by
  rcases lt_or_eq_of_le hρ with hlt | hEq
  · exact nilMap_of_lt hlt
  · rw [hEq, nilMap_at_interface R S hn]

/-- On the interior domain `ρ ≤ R` (`1 ≤ n`), `cylinderNILUnscaled` agrees identically with the
standard-coordinate scattered field `cylinderScattered`. -/
theorem cylinderNILUnscaled_eq_cylinderScattered_of_le (k R₀ : ℝ) {R S : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ≤ R) (θ : ℝ) :
    cylinderNILUnscaled k R₀ R S n ρ θ = cylinderScattered k R₀ ρ θ := by
  rw [cylinderNILUnscaled_apply, nilHeight_of_le hn hρ, nilMap_of_le_polar hn hρ]; simp

/-- On the interior domain `ρ ≤ R` (`1 ≤ n`), `cylinderNIL` reduces to
`√ρ * cylinderScattered k R₀ ρ θ`. -/
theorem cylinderNIL_eq_sqrt_mul_cylinderScattered_of_le (k R₀ : ℝ) {R S : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ≤ R) (θ : ℝ) :
    cylinderNIL k R₀ R S n ρ θ = (Real.sqrt ρ : ℂ) * cylinderScattered k R₀ ρ θ := by
  rw [cylinderNIL_eq_sqrt_mul_cylinderNILUnscaled,
    cylinderNILUnscaled_eq_cylinderScattered_of_le k R₀ hn hρ θ, nilMap_of_le_polar hn hρ]

/-- Sound-soft Dirichlet boundary condition for `cylinderNILUnscaled` at `ρ = R₀` when
`R₀ ≤ R`. -/
theorem cylinderNILUnscaled_at_boundary {k R₀ R S : ℝ} {n : ℕ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hR : R₀ ≤ R) (hn : 1 ≤ n) (θ : ℝ) :
    cylinderNILUnscaled k R₀ R S n R₀ θ = -incidentPlaneWave2D k R₀ θ := by
  rw [cylinderNILUnscaled_eq_cylinderScattered_of_le k R₀ hn hR θ,
    cylinderScattered_at_boundary hk hR₀ θ]

/-- Sound-soft Dirichlet boundary condition for `cylinderNIL` at `ρ = R₀` when `R₀ ≤ R`. -/
theorem cylinderNIL_at_boundary {k R₀ R S : ℝ} {n : ℕ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hR : R₀ ≤ R) (hn : 1 ≤ n) (θ : ℝ) :
    cylinderNIL k R₀ R S n R₀ θ = -(Real.sqrt R₀ : ℂ) * incidentPlaneWave2D k R₀ θ := by
  rw [cylinderNIL_eq_sqrt_mul_cylinderScattered_of_le k R₀ hn hR θ,
    cylinderScattered_at_boundary hk hR₀ θ]; ring

/-- Interface $C^2$ regularity of `cylinderNILUnscaled` across `ρ = R` when `2 ≤ n`. -/
theorem contDiffAt_cylinderNILUnscaled_interface {k R₀ R S : ℝ} {n : ℕ} (hk : 0 < k)
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hRS : R < S) (hn : 2 ≤ n) (θ : ℝ) :
    ContDiffAt ℝ 2 (fun ρ ↦ cylinderNILUnscaled k R₀ R S n ρ θ) R := by
  have hn1 : 1 ≤ n := by lia
  have hg : ContDiffAt ℝ 2 (nilMap R S n) R :=
    (contDiffAt_nilMap_interface hRS hn1).of_le (Nat.cast_le.mpr hn)
  have hh : ContDiffAt ℝ 2 (nilHeight R S n) R := by
    rw [funext (nilHeight_def R S n)]; exact hg.sub contDiffAt_id
  have hphase : ContDiffAt ℝ 2
      (fun ρ ↦ Complex.exp (-Complex.I * (k : ℂ) * (nilHeight R S n ρ : ℂ))) R :=
    Complex.contDiff_exp.contDiffAt.comp R
      (contDiff_const.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp R hh))
  have hU : ContDiffAt ℝ 2 (fun r ↦ cylinderScattered k R₀ r θ) (nilMap R S n R) := by
    rw [nilMap_at_interface R S hn1]; exact contDiffAt_cylinderScattered_radius hk hR₀ hR θ
  exact hphase.mul (hU.comp R hg)

/-- Interface $C^2$ regularity of `cylinderNIL` across `ρ = R` when `2 ≤ n`. -/
theorem contDiffAt_cylinderNIL_interface {k R₀ R S : ℝ} {n : ℕ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hR : R₀ < R) (hRS : R < S) (hn : 2 ≤ n) (θ : ℝ) :
    ContDiffAt ℝ 2 (fun ρ ↦ cylinderNIL k R₀ R S n ρ θ) R := by
  have hn1 : 1 ≤ n := by lia
  have hg : ContDiffAt ℝ 2 (nilMap R S n) R :=
    (contDiffAt_nilMap_interface hRS hn1).of_le (Nat.cast_le.mpr hn)
  have hgR_ne : nilMap R S n R ≠ 0 := by
    rw [nilMap_at_interface R S hn1]; exact (hR₀.trans hR).ne'
  rw [funext fun ρ ↦ cylinderNIL_eq_sqrt_mul_cylinderNILUnscaled k R₀ R S n ρ θ]
  exact ((contDiffAt_ofReal_sqrt hgR_ne).comp R hg).mul
    (contDiffAt_cylinderNILUnscaled_interface hk hR₀ hR hRS hn θ)

private lemma nilMetricFactor_eq_inv_deriv_of_mem_Ioo {R S : ℝ} (hRS : R < S) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo R S) :
    nilMetricFactor R S n s = (deriv (nilMap R S n) s)⁻¹ := by
  have hd_has := hasDerivAt_nilMap_of_mem_Ioo hRS hn hs
  have hd_gt : 1 < deriv (nilMap R S n) s := one_lt_deriv_nilMap_of_mem_Ioo hRS hn hs
  have hh_deriv : deriv (nilHeight R S n) s = deriv (nilMap R S n) s - 1 := by
    rw [funext (nilHeight_def R S n)]
    exact (hd_has.differentiableAt.hasDerivAt.sub (hasDerivAt_id s)).deriv
  apply mul_right_cancel₀ (by rw [hh_deriv]; linarith : deriv (nilHeight R S n) s ≠ 0)
  rw [nilMetricFactor_mul_deriv_nilHeight hRS hn hs, hh_deriv, mul_sub,
    inv_mul_cancel₀ (zero_lt_one.trans hd_gt).ne', mul_one, hd_has.deriv, inv_div]

/-- Inside the null infinity layer `ρ ∈ (R, S)`, `cylinderNIL` satisfies the homogeneous
compactified 2D polar Helmholtz PDE `polarCompact2DOp`. -/
theorem polarCompact2DOp_cylinderNIL {k R₀ R S ρ : ℝ} {n : ℕ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hR : R₀ ≤ R) (hRS : R < S) (hn : 1 ≤ n) (hρ : ρ ∈ Set.Ioo R S) (θ : ℝ) :
    polarCompact2DOp k (nilMap R S n) (nilMetricFactor R S n) (nilBoost R S n)
      (cylinderNIL k R₀ R S n) ρ θ = 0 := by
  have hR_lt : R < nilMap R S n ρ := by
    simpa [nilMap_at_interface R S hn] using
      strictMonoOn_nilMap hRS hn ⟨le_rfl, hRS⟩ ⟨hρ.1.le, hρ.2⟩ hρ.1
  have hR₀_lt : R₀ < nilMap R S n ρ := hR.trans_lt hR_lt
  have hg_pos : 0 < nilMap R S n ρ := hR₀.trans hR₀_lt
  have hdg_pos : 0 < deriv (nilMap R S n) ρ :=
    zero_lt_one.trans (one_lt_deriv_nilMap_of_mem_Ioo hRS hn hρ)
  have hG : nilMetricFactor R S n =ᶠ[𝓝 ρ] fun s ↦ (deriv (nilMap R S n) s)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with _ hs
      using nilMetricFactor_eq_inv_deriv_of_mem_Ioo hRS hn hs
  have hH : nilBoost R S n =ᶠ[𝓝 ρ] fun s ↦ nilMetricFactor R S n s * deriv (nilHeight R S n) s :=
    Filter.Eventually.of_forall (nilBoost_apply R S n)
  have hg_cd : ContDiffAt ℝ 2 (nilMap R S n) ρ :=
    ((contDiffOn_nilMap_Ioo hRS hn).contDiffAt (isOpen_Ioo.mem_nhds hρ)).of_le le_top
  have hh_cd : ContDiffAt ℝ 2 (nilHeight R S n) ρ := by
    rw [funext (nilHeight_def R S n)]; exact hg_cd.sub contDiffAt_id
  rw [show cylinderNIL k R₀ R S n =
      polarCompactRescale k (nilMap R S n) (nilHeight R S n) (cylinderScattered k R₀)
      from funext₂ (cylinderNIL_eq_polarCompactRescale k R₀ R S n),
    polarCompact2DOp_polarCompactRescale k θ hg_pos hdg_pos hG hH hg_cd hh_cd
      (contDiffAt_cylinderScattered_radius hk hR₀ hR₀_lt θ),
    polarHelmholtz2DOp_cylinderScattered hk hR₀ hR₀_lt θ, mul_zero]

/-- Direct extraction of the far-field pattern at the outer layer boundary $\rho \to S^-$ in NIL
coordinates. -/
theorem tendsto_cylinderNIL_outer {k R₀ R S : ℝ} {n : ℕ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hRS : R < S) (hn : 1 ≤ n) (θ : ℝ) :
    Filter.Tendsto (fun ρ ↦ cylinderNIL k R₀ R S n ρ θ) (nhdsWithin S (Set.Iio S))
      (nhds (Complex.exp (Complex.I * (k : ℂ) * (S : ℂ)) * cylinderFarField k R₀ θ)) := by
  have hexp : Filter.Tendsto (fun ρ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)))
      (nhdsWithin S (Set.Iio S)) (nhds (Complex.exp (Complex.I * (k : ℂ) * (S : ℂ)))) :=
    (by fun_prop :
      ContinuousAt (fun ρ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ))) S).tendsto.mono_left
      nhdsWithin_le_nhds
  exact (hexp.mul ((tendsto_sqrt_mul_scaledCylinderSeries hk hR₀ θ).comp
    (tendsto_nilMap_atTop hRS hn))).congr fun ρ ↦ by
      rw [cylinderNIL_apply]; dsimp only [Function.comp_apply]; ring

/-- Concrete non-vacuity and domain summary for $k = 40$, $R_0 = 1$, $R = 2$, $S = 11 / 5$, and
$n = 2$, jointly verifying:
(1) the NIC inner boundary $\rho_0 = g^{-1}(1) = 1/2$,
(2) exact interior agreement of `cylinderNILUnscaled` with `cylinderScattered` on $[1, 2]$,
(3) $C^2$ interface regularity across $\rho = 2$,
(4) homogeneous NIC and NIL PDE satisfaction on $(1/2, 1)$ and $(2, 11/5)$, and
(5) null-infinity far-field limits as $\rho \to 1^-$ and $\rho \to (11/5)^-$. -/
theorem softSound_cylinder_scattering_summary (θ : ℝ) :
    nicInvMap 1 = 1 / 2 ∧
      (∀ ρ ∈ Set.Icc (1 : ℝ) 2,
        cylinderNILUnscaled 40 1 2 (11 / 5) 2 ρ θ = cylinderScattered 40 1 ρ θ) ∧
      ContDiffAt ℝ 2 (fun ρ ↦ cylinderNIL 40 1 2 (11 / 5) 2 ρ θ) 2 ∧
      ContDiffAt ℝ 2 (fun ρ ↦ cylinderNILUnscaled 40 1 2 (11 / 5) 2 ρ θ) 2 ∧
      (∀ ρ ∈ Set.Ioo (1 / 2 : ℝ) 1, polarNIC2DOp 40 1 (cylinderNIC 40 1) ρ θ = 0) ∧
      (∀ ρ ∈ Set.Ioo (2 : ℝ) (11 / 5),
        polarCompact2DOp 40 (nilMap 2 (11 / 5) 2) (nilMetricFactor 2 (11 / 5) 2)
          (nilBoost 2 (11 / 5) 2) (cylinderNIL 40 1 2 (11 / 5) 2) ρ θ = 0) ∧
      Filter.Tendsto (fun ρ ↦ cylinderNIC 40 1 ρ θ) (nhdsWithin 1 (Set.Iio 1))
        (nhds (Complex.exp (Complex.I * (40 : ℂ)) * cylinderFarField 40 1 θ)) ∧
      Filter.Tendsto (fun ρ ↦ cylinderNIL 40 1 2 (11 / 5) 2 ρ θ)
        (nhdsWithin (11 / 5) (Set.Iio (11 / 5)))
        (nhds (Complex.exp (Complex.I * (40 : ℂ) * (11 / 5 : ℂ)) *
          cylinderFarField 40 1 θ)) := by
  have hinv : nicInvMap 1 = 1 / 2 := by rw [nicInvMap_apply]; norm_num
  have hcNIC : Filter.Tendsto (fun ρ ↦ cylinderNIC 40 1 ρ θ) (nhdsWithin 1 (Set.Iio 1))
      (nhds (Complex.exp (Complex.I * (40 : ℂ)) * cylinderFarField 40 1 θ)) := by
    simpa using tendsto_cylinderNIC_one (k := 40) (R₀ := 1) (by norm_num) one_pos θ
  have hcNIL : Filter.Tendsto (fun ρ ↦ cylinderNIL 40 1 2 (11 / 5) 2 ρ θ)
      (nhdsWithin (11 / 5) (Set.Iio (11 / 5)))
      (nhds (Complex.exp (Complex.I * (40 : ℂ) * (11 / 5 : ℂ)) * cylinderFarField 40 1 θ)) := by
    simpa using tendsto_cylinderNIL_outer (k := 40) (R₀ := 1) (R := 2) (S := 11 / 5) (n := 2)
      (by norm_num) one_pos (by norm_num) (by decide) θ
  exact ⟨hinv,
    fun ρ hρ ↦ cylinderNILUnscaled_eq_cylinderScattered_of_le 40 1 (by decide) hρ.2 θ,
    contDiffAt_cylinderNIL_interface (by norm_num) one_pos one_lt_two (by norm_num) le_rfl θ,
    contDiffAt_cylinderNILUnscaled_interface (by norm_num) one_pos one_lt_two (by norm_num)
      le_rfl θ,
    fun ρ hρ ↦ polarNIC2DOp_cylinderNIC (by norm_num) one_pos (by rwa [hinv]) θ,
    fun ρ hρ ↦ polarCompact2DOp_cylinderNIL (by norm_num) one_pos one_le_two (by norm_num)
      (by decide) hρ θ,
    hcNIC, hcNIL⟩

end Papers.arxiv_2111_14217
end
