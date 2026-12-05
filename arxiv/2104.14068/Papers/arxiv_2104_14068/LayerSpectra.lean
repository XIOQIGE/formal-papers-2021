module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalLayerPotential
public import Papers.arxiv_2104_14068.Defs
public import Papers.arxiv_2104_14068.SphericalBessel

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Screened Laplace Layer Operator Spectra and Evaluation Formulas

Off-surface PDE `(Δ - λ²) φ = 0` and far-field decay, Funk–Hecke radial reduction, unconditional
proof of `thm:LayerSpec` (`SL_λ`, `DL_λ` off and on `S²`), `lemma:spectra` (`SL_λ`, `DL_λ⁺`,
`DL_λ⁻` and double-layer jump), Appendix B normal-derivative formulas (`SL'_λ`, `DL'_λ`), complex
lift to `paperHarmonicOnSphere n m` / `paperSphericalHarmonic n m θ φ`, and radius-`R` scaling
evaluation formulas for `arXiv:2104.14068v1`.

## Source correspondence

* `background.tex` (``, ``, ``,
  ``, ``): PDE/decay, spectra, and evaluation formulas.
* `Discretization.tex` (lines 77–84): exterior and surface normal derivative formulas.
* `Appendix.tex` (``, ``, lines 1–122):
  derivation of `SL_λ`, `DL_λ`, `SL'_λ`, `DL'_λ` eigenvalues.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Off-Surface Smoothness, PDE `(Δ - λ²) = 0`, and Far-Field Decay -/

section OffSurfacePDE

private noncomputable def greenRadial (lam s : ℝ) : ℝ :=
  Real.exp (-lam * Real.sqrt s) / (4 * Real.pi * Real.sqrt s)

private noncomputable def dlRadial (lam s : ℝ) : ℝ :=
  Real.exp (-lam * Real.sqrt s) / (4 * Real.pi) * (lam / s + s ^ (-(3 / 2 : ℝ)))

private lemma contDiffAt_greenRadial (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (greenRadial lam) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have hsq : ContDiffAt ℝ ∞ Real.sqrt s := contDiffAt_id.sqrt hs0
  have hexp : ContDiffAt ℝ ∞ (fun t ↦ Real.exp (-lam * Real.sqrt t)) s :=
    (contDiffAt_const.mul hsq).exp
  exact hexp.div (contDiffAt_const.mul hsq) (by positivity)

private lemma hasDerivAt_greenRadial (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (greenRadial lam) (-(1 / 2 : ℝ) * dlRadial lam s) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := (hasDerivAt_id s).sqrt hs0
  have hexp : HasDerivAt (fun t ↦ Real.exp (-lam * Real.sqrt t))
      (Real.exp (-lam * Real.sqrt s) * (-lam / (2 * Real.sqrt s))) s := by
    refine ((hsq.const_mul (-lam)).exp).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t ↦ 4 * Real.pi * Real.sqrt t)
      (4 * Real.pi / (2 * Real.sqrt s)) s := by
    refine (hsq.const_mul (4 * Real.pi)).congr_deriv ?_
    ring
  have hdiv := hexp.div hden (by positivity)
  refine hdiv.congr_deriv ?_
  have hr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h32 : s ^ (-(3 / 2 : ℝ)) = s⁻¹ * (Real.sqrt s)⁻¹ := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    norm_num
  dsimp only [dlRadial]
  rw [h32]
  field_simp [Real.pi_ne_zero, hs0, hr]
  rw [Real.sq_sqrt hs.le]
  ring

private lemma hasDerivAt_dlRadial (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (dlRadial lam)
      (-(1 / 2 : ℝ) * (Real.exp (-lam * Real.sqrt s) / (4 * Real.pi)) *
        (lam ^ 2 * s ^ (-(3 / 2 : ℝ)) + 3 * lam / s ^ 2 + 3 * s ^ (-(5 / 2 : ℝ)))) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := (hasDerivAt_id s).sqrt hs0
  have hexp : HasDerivAt (fun t ↦ Real.exp (-lam * Real.sqrt t) / (4 * Real.pi))
      (Real.exp (-lam * Real.sqrt s) / (4 * Real.pi) * (-lam / (2 * Real.sqrt s))) s := by
    refine (((hsq.const_mul (-lam)).exp).div_const _).congr_deriv ?_
    ring
  have hpow1 : HasDerivAt (fun t : ℝ ↦ lam / t) (-lam / s ^ 2) s := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hs0).const_mul lam).congr_deriv (by ring)
  have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) s := by
    simpa [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num] using
      Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs0)
  refine (hexp.mul (hpow1.add hpow2)).congr_deriv ?_
  have hr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h12 : s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le]
  have h32 : s ^ (-(3 / 2 : ℝ)) = s⁻¹ * (Real.sqrt s)⁻¹ := by
    rw [← Real.rpow_neg_one, ← h12, ← Real.rpow_add hs]; norm_num
  have h52 : s ^ (-(5 / 2 : ℝ)) = (s ^ 2)⁻¹ * (Real.sqrt s)⁻¹ := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← h12, ← Real.rpow_add hs]; norm_num
  simp only [Pi.add_apply]
  rw [h32, h52]
  field_simp [Real.pi_ne_zero, hs0, hr]
  ring_nf
  rw [Real.sq_sqrt hs.le]
  ring

private lemma contDiffAt_dlRadial (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (dlRadial lam) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have hsq : ContDiffAt ℝ ∞ Real.sqrt s := contDiffAt_id.sqrt hs0
  have hexp : ContDiffAt ℝ ∞ (fun t ↦ Real.exp (-lam * Real.sqrt t) / (4 * Real.pi)) s :=
    ((contDiffAt_const.mul hsq).exp).div_const _
  have hid : ContDiffAt ℝ ∞ (id : ℝ → ℝ) s := contDiffAt_id
  have hrat : ContDiffAt ℝ ∞ (fun t : ℝ ↦ lam / t + t ^ (-(3 / 2 : ℝ))) s :=
    (contDiffAt_const.div contDiffAt_id hs0).add (hid.rpow_const_of_ne hs0)
  exact hexp.mul hrat

private lemma screenedGreen_eq_comp (lam : ℝ) (y w : ℝ³) :
    screenedGreen lam w y = greenRadial lam (‖w - y‖ ^ 2) := by
  rw [screenedGreen_def, greenRadial, Real.sqrt_sq (norm_nonneg _)]

private lemma screenedDLKernel_eq_mul_inner (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y) (νy : ℝ³) :
    screenedDLKernel lam x y νy = dlRadial lam (‖x - y‖ ^ 2) * ⟪νy, x - y⟫_ℝ := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h32 : (‖x - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) = ‖x - y‖⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  rw [screenedDLKernel_def, dlRadial, Real.sqrt_sq (norm_nonneg _), h32]
  field_simp [Real.pi_ne_zero, hr.ne']

private lemma screenedSL'Kernel_eq_fderiv_screenedGreen (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y)
    (νx : ℝ³) :
    screenedSL'Kernel lam x y νx = fderiv ℝ (fun w ↦ screenedGreen lam w y) x νx := by
  have hs : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hq : HasFDerivAt (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • (x - y))) x :=
    (TauCeti.hasGradientAt_norm_sq_sub y x).hasFDerivAt
  have hcomp := (hasDerivAt_greenRadial lam hs).comp_hasFDerivAt x hq
  have heq : (greenRadial lam ∘ fun w : ℝ³ ↦ ‖w - y‖ ^ 2) = fun w ↦ screenedGreen lam w y :=
    (funext (screenedGreen_eq_comp lam y)).symm
  rw [heq] at hcomp
  rw [hcomp.fderiv]
  simp only [smul_apply, toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hin : ⟪x - y, νx⟫_ℝ = ⟪νx, x - y⟫_ℝ := real_inner_comm _ _
  rw [hin, show -(1 / 2 : ℝ) * dlRadial lam (‖x - y‖ ^ 2) * (2 * ⟪νx, x - y⟫_ℝ) =
      -(dlRadial lam (‖x - y‖ ^ 2) * ⟪νx, x - y⟫_ℝ) by ring,
    ← screenedDLKernel_eq_mul_inner lam hxy νx, screenedDLKernel_def, screenedSL'Kernel_def]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  field_simp [Real.pi_ne_zero, hr.ne']
  ring

private lemma screenedDLKernel_eq_neg_fderiv_screenedGreen (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y)
    (νy : ℝ³) :
    screenedDLKernel lam x y νy = -(fderiv ℝ (fun w ↦ screenedGreen lam w y) x νy) := by
  rw [← screenedSL'Kernel_eq_fderiv_screenedGreen lam hxy νy, screenedSL'Kernel_def,
    screenedDLKernel_def]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  field_simp [Real.pi_ne_zero, hr.ne']
  ring

private lemma screenedDL'Kernel_eq_fderiv_screenedDLKernel (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y)
    (νx νy : ℝ³) :
    screenedDL'Kernel lam x y νx νy = fderiv ℝ (fun w ↦ screenedDLKernel lam w y νy) x νx := by
  have hs : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hq : HasFDerivAt (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • (x - y))) x :=
    (TauCeti.hasGradientAt_norm_sq_sub y x).hasFDerivAt
  have hdl : HasFDerivAt (fun w ↦ dlRadial lam (‖w - y‖ ^ 2))
      ((-(1 / 2 : ℝ) * (Real.exp (-lam * Real.sqrt (‖x - y‖ ^ 2)) / (4 * Real.pi)) *
        (lam ^ 2 * (‖x - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) + 3 * lam / (‖x - y‖ ^ 2) ^ 2 +
          3 * (‖x - y‖ ^ 2) ^ (-(5 / 2 : ℝ)))) •
        toDual ℝ ℝ³ ((2 : ℝ) • (x - y))) x := by
    simpa only [Function.comp_def] using (hasDerivAt_dlRadial lam hs).comp_hasFDerivAt x hq
  have hlin : HasFDerivAt (fun w : ℝ³ ↦ ⟪νy, w - y⟫_ℝ) (innerSL ℝ νy) x := by
    have h1 : (fun w : ℝ³ ↦ ⟪νy, w - y⟫_ℝ) = fun w ↦ innerSL ℝ νy w - ⟪νy, y⟫_ℝ := by
      ext w; simp [inner_sub_right]
    rw [h1]
    exact (innerSL ℝ νy).hasFDerivAt.sub_const _
  have hprod := hdl.mul hlin
  change HasFDerivAt (fun w ↦ dlRadial lam (‖w - y‖ ^ 2) * ⟪νy, w - y⟫_ℝ) _ x at hprod
  have hev : (fun w ↦ screenedDLKernel lam w y νy) =ᶠ[𝓝 x]
      fun w ↦ dlRadial lam (‖w - y‖ ^ 2) * ⟪νy, w - y⟫_ℝ := by
    filter_upwards [(isOpen_ne (x := y)).mem_nhds hxy] with w hw
    exact screenedDLKernel_eq_mul_inner lam hw νy
  rw [(hprod.congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, toDual_apply_apply,
    real_inner_smul_left]
  have hin : ⟪x - y, νx⟫_ℝ = ⟪νx, x - y⟫_ℝ := real_inner_comm _ _
  have hin2 : ⟪νx, νy⟫_ℝ = ⟪νy, νx⟫_ℝ := real_inner_comm _ _
  rw [hin]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h32 : (‖x - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) = ‖x - y‖⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  have h52 : (‖x - y‖ ^ 2) ^ (-(5 / 2 : ℝ)) = ‖x - y‖⁻¹ ^ 5 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-(5 / 2 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  simp only [dlRadial, Real.sqrt_sq (norm_nonneg _), h32, h52, screenedDL'Kernel_def]
  rw [hin2]
  field_simp [Real.pi_ne_zero, hr.ne']
  ring

/-- Smoothness of the screened Laplace Green's function `w ↦ G_λ(w, y)` away from `y`. -/
theorem contDiffAt_screenedGreen (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun w ↦ screenedGreen lam w y) x := by
  have hs : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) x :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ |>.contDiffAt
  have heq : (fun w ↦ screenedGreen lam w y) = greenRadial lam ∘ fun w ↦ ‖w - y‖ ^ 2 :=
    funext (screenedGreen_eq_comp lam y)
  rw [heq]
  exact (contDiffAt_greenRadial lam hs).comp x hq

/-- Pointwise screened Laplace PDE `(Δ - λ²) G_λ(·, y) = 0` away from `y`. -/
theorem laplacian_screenedGreen (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y) :
    Δ (fun w ↦ screenedGreen lam w y) x = lam ^ 2 * screenedGreen lam x y := by
  have hs : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hq : ContDiffAt ℝ 2 (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) x :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ |>.contDiffAt).of_le le_top
  have heq : (fun w ↦ screenedGreen lam w y) = greenRadial lam ∘ fun w ↦ ‖w - y‖ ^ 2 :=
    funext (screenedGreen_eq_comp lam y)
  have hcd : ContDiffAt ℝ 2 (greenRadial lam) (‖x - y‖ ^ 2) :=
    (contDiffAt_greenRadial lam hs).of_le (by simp)
  have hcomp := ContDiffAt.laplacian_comp (q := fun w : ℝ³ ↦ ‖w - y‖ ^ 2) hcd hq
  have hgrad : ‖∇ (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) x‖ ^ 2 = 4 * ‖x - y‖ ^ 2 := by
    rw [TauCeti.gradient_norm_sq_sub y x, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    norm_num
  have hlapq : Δ (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) x = 6 := by
    have htr := TauCeti.laplacian_comp_add_right (fun w : ℝ³ ↦ ‖w‖ ^ 2) (-y)
    have hfun : (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) = fun w ↦ ‖w + -y‖ ^ 2 := by
      ext w; rw [sub_eq_add_neg]
    rw [hfun, htr]
    dsimp only
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hd1 : deriv (greenRadial lam) (‖x - y‖ ^ 2) = -(1 / 2 : ℝ) * dlRadial lam (‖x - y‖ ^ 2) :=
    (hasDerivAt_greenRadial lam hs).deriv
  have hd2 : deriv (deriv (greenRadial lam)) (‖x - y‖ ^ 2) =
      (1 / 4 : ℝ) * (Real.exp (-lam * ‖x - y‖) / (4 * Real.pi)) *
        (lam ^ 2 * ‖x - y‖⁻¹ ^ 3 + 3 * lam * ‖x - y‖⁻¹ ^ 4 + 3 * ‖x - y‖⁻¹ ^ 5) := by
    have hev : deriv (greenRadial lam) =ᶠ[𝓝 (‖x - y‖ ^ 2)]
        fun s ↦ -(1 / 2 : ℝ) * dlRadial lam s := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with s hs'
      exact (hasDerivAt_greenRadial lam hs').deriv
    have hd := ((hasDerivAt_dlRadial lam hs).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq hev
    rw [hd.deriv]
    have h32 : (‖x - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) = ‖x - y‖⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
    have h52 : (‖x - y‖ ^ 2) ^ (-(5 / 2 : ℝ)) = ‖x - y‖⁻¹ ^ 5 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (-(5 / 2 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
    rw [Real.sqrt_sq (norm_nonneg _), h32, h52]
    have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    field_simp [Real.pi_ne_zero, hr.ne']
    ring
  rw [heq, hcomp, hgrad, hlapq, hd1, hd2]
  have h32 : (‖x - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) = ‖x - y‖⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  simp only [dlRadial, Real.sqrt_sq (norm_nonneg _), h32, screenedGreen_def]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  field_simp [Real.pi_ne_zero, hr.ne']
  ring

private def offDiagPairs : Set (ℝ³ × ℝ³) := {p : ℝ³ × ℝ³ | p.1 ≠ p.2}

private lemma isOpen_offDiagPairs : IsOpen offDiagPairs := by
  rw [show offDiagPairs = (fun p : ℝ³ × ℝ³ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℝ³) from by
    ext p; simp [offDiagPairs, sub_ne_zero]]
  exact isOpen_ne.preimage (continuous_fst.sub continuous_snd)

private lemma contDiffOn_screenedGreen_prod (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ screenedGreen lam p.1 p.2) offDiagPairs := by
  have heq : (fun p : ℝ³ × ℝ³ ↦ screenedGreen lam p.1 p.2) =
      fun p ↦ greenRadial lam (‖p.1 - p.2‖ ^ 2) :=
    funext fun p ↦ screenedGreen_eq_comp lam p.2 p.1
  rw [heq]
  refine isOpen_offDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
  have hs : 0 < ‖p.1 - p.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ 2) p :=
    ((contDiff_fst.sub contDiff_snd).norm_sq ℝ).contDiffAt
  exact (contDiffAt_greenRadial lam hs).comp p hq

/-- Smoothness of `w ↦ screenedDLKernel lam w y νy` away from `y`. -/
theorem contDiffAt_screenedDLKernel (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y) (νy : ℝ³) :
    ContDiffAt ℝ ∞ (fun w ↦ screenedDLKernel lam w y νy) x := by
  have hs : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ ‖w - y‖ ^ 2) x :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hev : (fun w ↦ screenedDLKernel lam w y νy) =ᶠ[𝓝 x]
      fun w ↦ dlRadial lam (‖w - y‖ ^ 2) * ⟪νy, w - y⟫_ℝ := by
    filter_upwards [(isOpen_ne (x := y)).mem_nhds hxy] with w hw
    exact screenedDLKernel_eq_mul_inner lam hw νy
  have hlin : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ ⟪νy, w - y⟫_ℝ) x :=
    ((innerSL ℝ νy).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hdl : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ dlRadial lam (‖w - y‖ ^ 2)) x := by
    change ContDiffAt ℝ ∞ (dlRadial lam ∘ fun w : ℝ³ ↦ ‖w - y‖ ^ 2) x
    exact (contDiffAt_dlRadial lam hs).comp x hq
  exact (hdl.mul hlin).congr_of_eventuallyEq hev

/-- Pointwise screened Laplace PDE `(Δ - λ²) (w ↦ screenedDLKernel lam w y νy) x = 0`
away from `y`. -/
theorem laplacian_screenedDLKernel (lam : ℝ) {x y : ℝ³} (hxy : x ≠ y) (νy : ℝ³) :
    Δ (fun w ↦ screenedDLKernel lam w y νy) x = lam ^ 2 * screenedDLKernel lam x y νy := by
  let g : ℝ³ → ℝ := fun w ↦ screenedGreen lam w y
  have hU : IsOpen ({y}ᶜ : Set ℝ³) := isOpen_ne
  have hg4 : ContDiffAt ℝ 4 g x := (contDiffAt_screenedGreen lam hxy).of_le (by simp)
  have hpde : Δ g =ᶠ[𝓝 x] fun w ↦ lam ^ 2 * g w := by
    filter_upwards [hU.mem_nhds hxy] with w hw
    exact laplacian_screenedGreen lam hw
  have hf_lap : fderiv ℝ (Δ g) x νy = lam ^ 2 * fderiv ℝ g x νy := by
    have hΔ_eq : Δ g = fun w ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ g) w) :=
      funext (TauCeti.laplacian_eq_traceL g)
    have hΔ_diff : DifferentiableAt ℝ (Δ g) x := by
      rw [hΔ_eq]
      exact TauCeti.traceL.differentiableAt.comp x
        (((hg4.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero)
    have hg_d : DifferentiableAt ℝ g x := hg4.differentiableAt (by norm_num)
    have heq := (hΔ_diff.hasFDerivAt.congr_of_eventuallyEq hpde.symm).fderiv.symm.trans
      ((hg_d.hasFDerivAt.const_mul (lam ^ 2)).fderiv)
    have h := congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L νy) heq
    simpa [smul_apply] using h
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcomm : fderiv ℝ (Δ g) x νy = Δ (fun w ↦ fderiv ℝ g w νy) x := by
    have hl_eq : Δ g =ᶠ[𝓝 x]
        fun w ↦ ∑ i : Fin 3, fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w (b i) := by
      filter_upwards [hU.mem_nhds hxy] with w hw
      have hdw : DifferentiableAt ℝ (fderiv ℝ g) w :=
        (((contDiffAt_screenedGreen lam hw).fderiv_right (m := 1) (by simp)).differentiableAt
          one_ne_zero)
      exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdw
    have hder_sum :
        fderiv ℝ (fun w ↦ ∑ i : Fin 3, fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w (b i)) x =
        ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w (b i)) x := by
      refine fderiv_fun_sum fun i _ ↦ ?_
      have hcd1 : ContDiffAt ℝ 2 (fun u ↦ fderiv ℝ g u (b i)) x :=
        ((hg4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const).of_le (by norm_num)
      exact ((hcd1.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    rw [hl_eq.fderiv_eq, hder_sum, sum_apply]
    have hdw_v : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ fderiv ℝ g w νy)) x := by
      have hcd1 : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ g w νy) x :=
        ((hg4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const).of_le (by norm_num)
      exact (hcd1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdw_v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg3 : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ 3 g w :=
      ((contDiffAt_screenedGreen lam hxy).of_le (by simp)).eventually (by simp)
    have hcd_bi : ContDiffAt ℝ 2 (fun u ↦ fderiv ℝ g u (b i)) x :=
      ((hg4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const).of_le (by norm_num)
    have hd_f : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ fderiv ℝ g u (b i))) x :=
      (hcd_bi.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w (b i)) x νy =
        fderiv ℝ (fderiv ℝ (fun u ↦ fderiv ℝ g u (b i))) x νy (b i) := by
      rw [fderiv_clm_apply hd_f (differentiableAt_const _)]; simp
    have hsym_bi := (hcd_bi.isSymmSndFDerivAt (by simp)).eq νy (b i)
    have hcd_all : (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w νy) =ᶠ[𝓝 x]
        fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u νy) w (b i) := by
      filter_upwards [hg3] with w hw
      have hw2 : ContDiffAt ℝ 2 g w := hw.of_le (by norm_num)
      have hd_gw : DifferentiableAt ℝ (fderiv ℝ g) w :=
        ((hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hA : fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w νy =
          fderiv ℝ (fderiv ℝ g) w νy (b i) := by
        rw [fderiv_clm_apply hd_gw (differentiableAt_const _)]; simp
      have hB : fderiv ℝ (fun u ↦ fderiv ℝ g u νy) w (b i) =
          fderiv ℝ (fderiv ℝ g) w (b i) νy := by
        rw [fderiv_clm_apply hd_gw (differentiableAt_const _)]; simp
      rw [hA, hB, (hw2.isSymmSndFDerivAt (by simp)).eq νy (b i)]
    have h2 : fderiv ℝ (fderiv ℝ (fun u ↦ fderiv ℝ g u (b i))) x (b i) νy =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ g u (b i)) w νy) x (b i) := by
      rw [fderiv_clm_apply hd_f (differentiableAt_const _)]; simp
    rw [h1, hsym_bi, h2, hcd_all.fderiv_eq]
  have hev_dl : (fun w ↦ screenedDLKernel lam w y νy) =ᶠ[𝓝 x] fun w ↦ -(fderiv ℝ g w νy) := by
    filter_upwards [hU.mem_nhds hxy] with w hw
    exact screenedDLKernel_eq_neg_fderiv_screenedGreen lam hw νy
  rw [(InnerProductSpace.laplacian_congr_nhds hev_dl).eq_of_nhds,
    show (fun w ↦ -(fderiv ℝ g w νy)) = -(fun w ↦ fderiv ℝ g w νy) from rfl,
    InnerProductSpace.laplacian_neg]
  change -(Δ (fun w ↦ fderiv ℝ g w νy) x) = _
  rw [← hcomm, hf_lap, screenedDLKernel_eq_neg_fderiv_screenedGreen lam hxy νy]
  ring

private def sphereParamMap (c : ℝ³) (r : ℝ) (z : S²) : ℝ³ := c + r • (z : ℝ³)

private lemma continuous_sphereParamMap (c : ℝ³) (r : ℝ) :
    Continuous (sphereParamMap c r) :=
  continuous_const.add (continuous_subtype_val.const_smul r)

private lemma sphereParamMap_mem_sphere (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (z : S²) :
    sphereParamMap c r z ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, sphereParamMap, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private lemma integrable_density_toSphere {c : ℝ³} {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    Integrable (fun z : S² ↦ μ (sphereParamMap c r z)) (volume : Measure ℝ³).toSphere :=
  (hμ.comp_continuous (continuous_sphereParamMap c r)
    (sphereParamMap_mem_sphere c hr)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma sphereIntegral_congr_sphere_local {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c₀ : ℝ³} {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {f₁ f₂ : ℝ³ → F}
    (hf : ∀ x ∈ Metric.sphere c₀ r₀, f₁ x = f₂ x) :
    sphereIntegral c₀ r₀ f₁ = sphereIntegral c₀ r₀ f₂ := by
  rw [sphereIntegral_def, sphereIntegral_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ hf _ ?_)
  exact sphereParamMap_mem_sphere c₀ hr₀ z

private lemma contDiffOn_screenedDL_prod (lam : ℝ) (c : ℝ³) (r : ℝ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ³ × ℝ³ ↦ screenedDLKernel lam p.1 p.2 (particleNormal c r p.2))
      offDiagPairs := by
  have hdl : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ dlRadial lam (‖p.1 - p.2‖ ^ 2)) offDiagPairs := by
    refine isOpen_offDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
    have hs : 0 < ‖p.1 - p.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
    have hq : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ 2) p :=
      ((contDiff_fst.sub contDiff_snd).norm_sq ℝ).contDiffAt
    exact (contDiffAt_dlRadial lam hs).comp p hq
  have hlin : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ ⟪particleNormal c r p.2, p.1 - p.2⟫_ℝ) := by
    have hn : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ ↦ r⁻¹ • (p.2 - c)) :=
      (contDiff_snd.sub contDiff_const).const_smul r⁻¹
    simpa [particleNormal_def] using hn.inner ℝ (contDiff_fst.sub contDiff_snd)
  exact (hdl.mul hlin.contDiffOn).congr fun p (hp : p.1 ≠ p.2) ↦
    screenedDLKernel_eq_mul_inner lam hp (particleNormal c r p.2)

private lemma contDiffOn_sphereIntegral_of_offDiag {K : ℝ³ × ℝ³ → ℝ}
    (hK : ContDiffOn ℝ ∞ K offDiagPairs) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    ContDiffOn ℝ ∞ (fun x ↦ sphereIntegral c r (fun y ↦ K (x, y) * μ y))
      (Metric.sphere c r)ᶜ := by
  have heq : (fun x ↦ sphereIntegral c r (fun y ↦ K (x, y) * μ y)) =
      fun x ↦ r ^ 2 * ∫ z : S², μ (sphereParamMap c r z) • K (x, sphereParamMap c r z)
        ∂(volume : Measure ℝ³).toSphere := by
    ext x
    rw [sphereIntegral_def, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [smul_eq_mul, mul_comm, sphereParamMap]
  rw [heq]
  refine contDiffOn_const.mul (TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (integrable_density_toSphere hr hμ) (continuous_sphereParamMap c r) isOpen_offDiagPairs hK
    fun x hx z hEq ↦ ?_)
  change x = sphereParamMap c r z at hEq
  exact hx (hEq ▸ sphereParamMap_mem_sphere c hr z)

private lemma fderiv_sphereIntegral_of_offDiag {K : ℝ³ × ℝ³ → ℝ}
    (hK : ContDiffOn ℝ ∞ K offDiagPairs) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c r)) {x : ℝ³} (hx : x ∉ Metric.sphere c r) (νx : ℝ³) :
    DifferentiableAt ℝ (fun w ↦ sphereIntegral c r (fun y ↦ K (w, y) * μ y)) x ∧
      fderiv ℝ (fun w ↦ sphereIntegral c r (fun y ↦ K (w, y) * μ y)) x νx =
        sphereIntegral c r (fun y ↦ fderiv ℝ (fun w ↦ K (w, y)) x νx * μ y) := by
  let g : S² → ℝ := fun z ↦ μ (sphereParamMap c r z)
  let ι : S² → ℝ³ := sphereParamMap c r
  have hg : Integrable g (volume : Measure ℝ³).toSphere := integrable_density_toSphere hr hμ
  have hι : Continuous ι := continuous_sphereParamMap c r
  have hmem : ∀ z : S², (x, ι z) ∈ offDiagPairs := fun z hEq ↦ by
    change x = sphereParamMap c r z at hEq
    exact hx (hEq ▸ sphereParamMap_mem_sphere c hr z)
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hι isOpen_offDiagPairs
    (hK.of_le (by simp)) hmem
  have heq : (fun w ↦ sphereIntegral c r (fun y ↦ K (w, y) * μ y)) =
      fun w ↦ r ^ 2 * ∫ z : S², g z • K (w, ι z) ∂(volume : Measure ℝ³).toSphere := by
    ext w
    rw [sphereIntegral_def, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [g, ι, sphereParamMap, smul_eq_mul, mul_comm]
  rw [heq]
  have hfd_sc := hfd.const_mul (r ^ 2)
  refine ⟨hfd_sc.differentiableAt, ?_⟩
  rw [hfd_sc.fderiv, smul_apply, smul_eq_mul]
  let ev : (ℝ³ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ νx
  have hD : ContinuousOn (fun p : ℝ³ × ℝ³ ↦ fderiv ℝ (fun w ↦ K (w, p.2)) p.1) offDiagPairs :=
    ((hK.of_le (by simp)).fderiv_partial_of_isOpen (m := 0) isOpen_offDiagPairs).continuousOn
  have hint : Integrable (fun z : S² ↦ g z • fderiv ℝ (fun w ↦ K (w, ι z)) x)
      (volume : Measure ℝ³).toSphere :=
    TauCeti.integrable_smul_of_continuousOn hg hι hD hmem
  have hev_eq : (∫ z : S², g z • fderiv ℝ (fun w ↦ K (w, ι z)) x
      ∂(volume : Measure ℝ³).toSphere) νx =
      ev (∫ z : S², g z • fderiv ℝ (fun w ↦ K (w, ι z)) x
        ∂(volume : Measure ℝ³).toSphere) := rfl
  rw [hev_eq, ← ev.integral_comp_comm hint, sphereIntegral_def, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [ev, g, ι, sphereParamMap, smul_eq_mul, mul_comm]

private lemma laplacian_sphereIntegral_of_offDiag (lam : ℝ) {K : ℝ³ × ℝ³ → ℝ}
    (hK : ContDiffOn ℝ ∞ K offDiagPairs)
    (hKpde : ∀ x y : ℝ³, x ≠ y → Δ (fun w ↦ K (w, y)) x = lam ^ 2 * K (x, y))
    (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (Metric.sphere c r))
    {x : ℝ³} (hx : x ∉ Metric.sphere c r) :
    Δ (fun w ↦ sphereIntegral c r (fun y ↦ K (w, y) * μ y)) x =
      lam ^ 2 * sphereIntegral c r (fun y ↦ K (x, y) * μ y) := by
  let g : S² → ℝ := fun z ↦ μ (sphereParamMap c r z)
  let ι : S² → ℝ³ := sphereParamMap c r
  let D : ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (fun w ↦ K (w, p.2)) p.1
  let D2 : ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (fun w ↦ D (w, p.2)) p.1
  have hg : Integrable g (volume : Measure ℝ³).toSphere := integrable_density_toSphere hr hμ
  have hι : Continuous ι := continuous_sphereParamMap c r
  have hD_cd : ContDiffOn ℝ ∞ D offDiagPairs := by
    have hK' : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) K offDiagPairs := by simpa using hK
    exact hK'.fderiv_partial_of_isOpen isOpen_offDiagPairs
  have hD2_cont : ContinuousOn D2 offDiagPairs :=
    ((hD_cd.of_le (by simp)).fderiv_partial_of_isOpen (m := 0) isOpen_offDiagPairs).continuousOn
  have hmem : ∀ w ∉ Metric.sphere c r, ∀ z : S², (w, ι z) ∈ offDiagPairs := fun w hw z hEq ↦ by
    change w = sphereParamMap c r z at hEq
    exact hw (hEq ▸ sphereParamMap_mem_sphere c hr z)
  have hf_nhds : fderiv ℝ (fun w ↦ ∫ z : S², g z • K (w, ι z) ∂(volume : Measure ℝ³).toSphere)
      =ᶠ[𝓝 x] fun w ↦ ∫ z : S², g z • D (w, ι z) ∂(volume : Measure ℝ³).toSphere := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hx] with w hw
    exact (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hι isOpen_offDiagPairs
      (hK.of_le (by simp)) (hmem w hw)).fderiv
  have hd2 := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hι isOpen_offDiagPairs
    (hD_cd.of_le (by simp)) (hmem x hx)
  have hf2 : fderiv ℝ (fderiv ℝ (fun w ↦
      ∫ z : S², g z • K (w, ι z) ∂(volume : Measure ℝ³).toSphere)) x =
      ∫ z : S², g z • D2 (x, ι z) ∂(volume : Measure ℝ³).toSphere := by
    rw [hf_nhds.fderiv_eq, hd2.fderiv]
  have hint2 : Integrable (fun z : S² ↦ g z • D2 (x, ι z)) (volume : Measure ℝ³).toSphere :=
    TauCeti.integrable_smul_of_continuousOn hg hι hD2_cont (hmem x hx)
  have hlap_I : Δ (fun w ↦ ∫ z : S², g z • K (w, ι z) ∂(volume : Measure ℝ³).toSphere) x =
      lam ^ 2 * ∫ z : S², g z • K (x, ι z) ∂(volume : Measure ℝ³).toSphere := by
    rw [TauCeti.laplacian_eq_traceL, hf2, ← TauCeti.traceL.integral_comp_comm hint2,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hsm : (TauCeti.traceL : (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ) →L[ℝ] ℝ) (g z • D2 (x, ι z)) =
        g z * TauCeti.traceL (D2 (x, ι z)) := by
      rw [(TauCeti.traceL : (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ) →L[ℝ] ℝ).map_smul, smul_eq_mul]
    dsimp only
    rw [hsm]
    have hxy : x ≠ ι z := hmem x hx z
    have hΔz : TauCeti.traceL (D2 (x, ι z)) = Δ (fun w ↦ K (w, ι z)) x := by
      rw [TauCeti.laplacian_eq_traceL]
    rw [hΔz, hKpde x (ι z) hxy]
    simp [smul_eq_mul, mul_left_comm]
  have heq : (fun w ↦ sphereIntegral c r (fun y ↦ K (w, y) * μ y)) =
      (r ^ 2) • fun w ↦ ∫ z : S², g z • K (w, ι z) ∂(volume : Measure ℝ³).toSphere := by
    ext w
    rw [Pi.smul_apply, smul_eq_mul, sphereIntegral_def, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [g, ι, sphereParamMap, smul_eq_mul, mul_comm]
  have hcd_I : ContDiffAt ℝ 2 (fun w ↦
      ∫ z : S², g z • K (w, ι z) ∂(volume : Measure ℝ³).toSphere) x :=
    ((TauCeti.contDiffOn_integral_smul_of_contDiffOn hg hι isOpen_offDiagPairs hK
      (fun w hw z ↦ hmem w hw z)).contDiffAt
      (isClosed_sphere.isOpen_compl.mem_nhds hx)).of_le (by simp)
  rw [heq, InnerProductSpace.laplacian_smul (r ^ 2) hcd_I, smul_eq_mul, hlap_I,
    sphereIntegral_def, smul_eq_mul]
  have hI_eq : (∫ z : S², g z • K (x, ι z) ∂(volume : Measure ℝ³).toSphere) =
      ∫ z : S², K (x, c + r • (z : ℝ³)) * μ (c + r • (z : ℝ³))
        ∂(volume : Measure ℝ³).toSphere :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp [g, ι, sphereParamMap, smul_eq_mul, mul_comm])
  rw [hI_eq]; ring

/-- Off-surface `C^∞` smoothness of `sphereSL lam c r σ` on `(Metric.sphere c r)ᶜ`. -/
theorem contDiffOn_sphereSL (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere c r)) :
    ContDiffOn ℝ ∞ (sphereSL lam c r σ) (Metric.sphere c r)ᶜ := by
  have heq : sphereSL lam c r σ =
      fun x ↦ sphereIntegral c r (fun y ↦ screenedGreen lam x y * σ y) :=
    funext (sphereSL_def lam c r σ)
  rw [heq]
  exact contDiffOn_sphereIntegral_of_offDiag (contDiffOn_screenedGreen_prod lam) c hr hσ

/-- Off-surface `C^∞` smoothness of `sphereDL lam c r μ` on `(Metric.sphere c r)ᶜ`. -/
theorem contDiffOn_sphereDL (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    ContDiffOn ℝ ∞ (sphereDL lam c r μ) (Metric.sphere c r)ᶜ := by
  have heq : sphereDL lam c r μ = fun x ↦
      sphereIntegral c r (fun y ↦ screenedDLKernel lam x y (particleNormal c r y) * μ y) :=
    funext (sphereDL_def lam c r μ)
  rw [heq]
  exact contDiffOn_sphereIntegral_of_offDiag (contDiffOn_screenedDL_prod lam c r) c hr hμ

/-- Directional derivative of `sphereSL lam c r σ` away from `S(c, r)` equals `sphereSL'`. -/
theorem fderiv_sphereSL (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere c r)) {x : ℝ³} (hx : x ∉ Metric.sphere c r) (νx : ℝ³) :
    DifferentiableAt ℝ (sphereSL lam c r σ) x ∧
      fderiv ℝ (sphereSL lam c r σ) x νx = sphereSL' lam c r σ x νx := by
  have heq : sphereSL lam c r σ =
      fun w ↦ sphereIntegral c r (fun y ↦ screenedGreen lam w y * σ y) :=
    funext (sphereSL_def lam c r σ)
  rw [heq]
  obtain ⟨hd, hfd⟩ :=
    fderiv_sphereIntegral_of_offDiag (contDiffOn_screenedGreen_prod lam) c hr hσ hx νx
  refine ⟨hd, hfd.trans ?_⟩
  rw [sphereSL'_def]
  refine sphereIntegral_congr_sphere_local hr fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  rw [← screenedSL'Kernel_eq_fderiv_screenedGreen lam hxy νx]

/-- Directional derivative of `sphereDL lam c r μ` away from `S(c, r)` equals `sphereDL'`. -/
theorem fderiv_sphereDL (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c r)) {x : ℝ³} (hx : x ∉ Metric.sphere c r) (νx : ℝ³) :
    DifferentiableAt ℝ (sphereDL lam c r μ) x ∧
      fderiv ℝ (sphereDL lam c r μ) x νx = sphereDL' lam c r μ x νx := by
  have heq : sphereDL lam c r μ = fun w ↦
      sphereIntegral c r (fun y ↦ screenedDLKernel lam w y (particleNormal c r y) * μ y) :=
    funext (sphereDL_def lam c r μ)
  rw [heq]
  obtain ⟨hd, hfd⟩ :=
    fderiv_sphereIntegral_of_offDiag (contDiffOn_screenedDL_prod lam c r) c hr hμ hx νx
  refine ⟨hd, hfd.trans ?_⟩
  rw [sphereDL'_def]
  refine sphereIntegral_congr_sphere_local hr fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  rw [← screenedDL'Kernel_eq_fderiv_screenedDLKernel lam hxy νx (particleNormal c r y)]

/-- Off-surface screened Laplace PDE `(Δ - λ²) (sphereSL lam c r σ) = 0`. -/
theorem laplacian_sphereSL (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere c r)) {x : ℝ³} (hx : x ∉ Metric.sphere c r) :
    Δ (sphereSL lam c r σ) x = lam ^ 2 * sphereSL lam c r σ x := by
  have heq : sphereSL lam c r σ =
      fun w ↦ sphereIntegral c r (fun y ↦ screenedGreen lam w y * σ y) :=
    funext (sphereSL_def lam c r σ)
  rw [heq]
  exact laplacian_sphereIntegral_of_offDiag lam
    (K := fun p : ℝ³ × ℝ³ ↦ screenedGreen lam p.1 p.2)
    (contDiffOn_screenedGreen_prod lam)
    (fun _ _ hxy ↦ laplacian_screenedGreen lam hxy) c hr hσ hx

/-- Off-surface screened Laplace PDE `(Δ - λ²) (sphereDL lam c r μ) = 0`. -/
theorem laplacian_sphereDL (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ}
    (hμ : ContinuousOn μ (Metric.sphere c r)) {x : ℝ³} (hx : x ∉ Metric.sphere c r) :
    Δ (sphereDL lam c r μ) x = lam ^ 2 * sphereDL lam c r μ x := by
  have heq : sphereDL lam c r μ = fun w ↦
      sphereIntegral c r (fun y ↦ screenedDLKernel lam w y (particleNormal c r y) * μ y) :=
    funext (sphereDL_def lam c r μ)
  rw [heq]
  exact laplacian_sphereIntegral_of_offDiag lam
    (K := fun p : ℝ³ × ℝ³ ↦ screenedDLKernel lam p.1 p.2 (particleNormal c r p.2))
    (contDiffOn_screenedDL_prod lam c r)
    (fun _ y hxy ↦ laplacian_screenedDLKernel lam hxy (particleNormal c r y)) c hr hμ hx

/-- Off-surface `C^∞` smoothness of `particlesSL lam c r σ` on `Γᶜ`. -/
theorem contDiffOn_particlesSL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {σ : ℝ³ → ℝ} (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i))) :
    ContDiffOn ℝ ∞ (particlesSL lam c r σ) (unionSurfaces c r)ᶜ := by
  have heq : particlesSL lam c r σ = fun x ↦ ∑ i : Fin M, sphereSL lam (c i) (r i) σ x :=
    funext (particlesSL_def lam c r σ)
  rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ?_
  refine (contDiffOn_sphereSL lam (c i) (hr i) (by simpa [particleSurface_def] using hσ i)).mono ?_
  intro x hx hxi
  exact hx (by rw [unionSurfaces_def]; exact Set.mem_iUnion.mpr ⟨i, by rwa [particleSurface_def]⟩)

/-- Off-surface `C^∞` smoothness of `particlesDL lam c r μ` on `Γᶜ`. -/
theorem contDiffOn_particlesDL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {μ : ℝ³ → ℝ} (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) :
    ContDiffOn ℝ ∞ (particlesDL lam c r μ) (unionSurfaces c r)ᶜ := by
  have heq : particlesDL lam c r μ = fun x ↦ ∑ i : Fin M, sphereDL lam (c i) (r i) μ x :=
    funext (particlesDL_def lam c r μ)
  rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ?_
  refine (contDiffOn_sphereDL lam (c i) (hr i) (by simpa [particleSurface_def] using hμ i)).mono ?_
  intro x hx hxi
  exact hx (by rw [unionSurfaces_def]; exact Set.mem_iUnion.mpr ⟨i, by rwa [particleSurface_def]⟩)

/-- Directional derivative of `particlesSL lam c r σ` away from `Γ` equals `particlesSL'`. -/
theorem fderiv_particlesSL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {σ : ℝ³ → ℝ} (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i)))
    {x : ℝ³} (hx : x ∉ unionSurfaces c r) (νx : ℝ³) :
    DifferentiableAt ℝ (particlesSL lam c r σ) x ∧
      fderiv ℝ (particlesSL lam c r σ) x νx = particlesSL' lam c r σ x νx := by
  have hnot : ∀ i : Fin M, x ∉ Metric.sphere (c i) (r i) := fun i hi ↦
    hx (by rw [unionSurfaces_def]; exact Set.mem_iUnion.mpr ⟨i, by rwa [particleSurface_def]⟩)
  have hcomp : ∀ i : Fin M, DifferentiableAt ℝ (sphereSL lam (c i) (r i) σ) x ∧
      fderiv ℝ (sphereSL lam (c i) (r i) σ) x νx = sphereSL' lam (c i) (r i) σ x νx := fun i ↦
    fderiv_sphereSL lam (c i) (hr i) (by simpa [particleSurface_def] using hσ i) (hnot i) νx
  have heq : particlesSL lam c r σ = fun w ↦ ∑ i : Fin M, sphereSL lam (c i) (r i) σ w :=
    funext (particlesSL_def lam c r σ)
  rw [heq]
  refine ⟨DifferentiableAt.fun_sum fun i _ ↦ (hcomp i).1, ?_⟩
  rw [fderiv_fun_sum fun i _ ↦ (hcomp i).1, sum_apply, particlesSL'_def]
  exact Finset.sum_congr rfl fun i _ ↦ (hcomp i).2

/-- Directional derivative of `particlesDL lam c r μ` away from `Γ` equals `particlesDL'`. -/
theorem fderiv_particlesDL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {μ : ℝ³ → ℝ} (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    {x : ℝ³} (hx : x ∉ unionSurfaces c r) (νx : ℝ³) :
    DifferentiableAt ℝ (particlesDL lam c r μ) x ∧
      fderiv ℝ (particlesDL lam c r μ) x νx = particlesDL' lam c r μ x νx := by
  have hnot : ∀ i : Fin M, x ∉ Metric.sphere (c i) (r i) := fun i hi ↦
    hx (by rw [unionSurfaces_def]; exact Set.mem_iUnion.mpr ⟨i, by rwa [particleSurface_def]⟩)
  have hcomp : ∀ i : Fin M, DifferentiableAt ℝ (sphereDL lam (c i) (r i) μ) x ∧
      fderiv ℝ (sphereDL lam (c i) (r i) μ) x νx = sphereDL' lam (c i) (r i) μ x νx := fun i ↦
    fderiv_sphereDL lam (c i) (hr i) (by simpa [particleSurface_def] using hμ i) (hnot i) νx
  have heq : particlesDL lam c r μ = fun w ↦ ∑ i : Fin M, sphereDL lam (c i) (r i) μ w :=
    funext (particlesDL_def lam c r μ)
  rw [heq]
  refine ⟨DifferentiableAt.fun_sum fun i _ ↦ (hcomp i).1, ?_⟩
  rw [fderiv_fun_sum fun i _ ↦ (hcomp i).1, sum_apply, particlesDL'_def]
  exact Finset.sum_congr rfl fun i _ ↦ (hcomp i).2

private lemma laplacian_fin_sum {M : ℕ} (f : Fin M → ℝ³ → ℝ) (x : ℝ³)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun w ↦ ∑ i : Fin M, f i w) x = ∑ i : Fin M, Δ (f i) x := by
  induction M with
  | zero => simp
  | succ k ih =>
      simp_rw [Fin.sum_univ_succ]
      have hcd : ContDiffAt ℝ 2 (fun w ↦ ∑ i : Fin k, f i.succ w) x :=
        ContDiffAt.sum fun (i : Fin k) _ ↦ hf i.succ
      rw [show (fun w ↦ f 0 w + ∑ i : Fin k, f i.succ w) =
          (f 0) + (fun w ↦ ∑ i : Fin k, f i.succ w) from rfl,
        ContDiffAt.laplacian_add (hf 0) hcd, ih (fun i ↦ f i.succ) fun i ↦ hf i.succ]

/-- Off-surface PDE `(Δ - λ²) (particlesSL lam c r σ) = 0` (`background.tex:121`). -/
theorem laplacian_particlesSL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {σ : ℝ³ → ℝ} (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i)))
    {x : ℝ³} (hx : x ∉ unionSurfaces c r) :
    Δ (particlesSL lam c r σ) x = lam ^ 2 * particlesSL lam c r σ x := by
  have hnot : ∀ i : Fin M, x ∉ Metric.sphere (c i) (r i) := fun i hi ↦
    hx (by rw [unionSurfaces_def]; exact Set.mem_iUnion.mpr ⟨i, by rwa [particleSurface_def]⟩)
  have hσs : ∀ i : Fin M, ContinuousOn σ (Metric.sphere (c i) (r i)) := fun i ↦ by
    simpa [particleSurface_def] using hσ i
  have hcd : ∀ i : Fin M, ContDiffAt ℝ 2 (sphereSL lam (c i) (r i) σ) x := fun i ↦
    ((contDiffOn_sphereSL lam (c i) (hr i) (hσs i)).contDiffAt
      (isClosed_sphere.isOpen_compl.mem_nhds (hnot i))).of_le (by simp)
  have heq : particlesSL lam c r σ = fun w ↦ ∑ i : Fin M, sphereSL lam (c i) (r i) σ w :=
    funext (particlesSL_def lam c r σ)
  rw [heq, laplacian_fin_sum _ x hcd]
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ laplacian_sphereSL lam (c i) (hr i) (hσs i) (hnot i)

/-- Off-surface PDE `(Δ - λ²) (particlesDL lam c r μ) = 0` (`background.tex:121`). -/
theorem laplacian_particlesDL {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {μ : ℝ³ → ℝ} (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    {x : ℝ³} (hx : x ∉ unionSurfaces c r) :
    Δ (particlesDL lam c r μ) x = lam ^ 2 * particlesDL lam c r μ x := by
  have hnot : ∀ i : Fin M, x ∉ Metric.sphere (c i) (r i) := fun i hi ↦
    hx (by rw [unionSurfaces_def]; exact Set.mem_iUnion.mpr ⟨i, by rwa [particleSurface_def]⟩)
  have hμs : ∀ i : Fin M, ContinuousOn μ (Metric.sphere (c i) (r i)) := fun i ↦ by
    simpa [particleSurface_def] using hμ i
  have hcd : ∀ i : Fin M, ContDiffAt ℝ 2 (sphereDL lam (c i) (r i) μ) x := fun i ↦
    ((contDiffOn_sphereDL lam (c i) (hr i) (hμs i)).contDiffAt
      (isClosed_sphere.isOpen_compl.mem_nhds (hnot i))).of_le (by simp)
  have heq : particlesDL lam c r μ = fun w ↦ ∑ i : Fin M, sphereDL lam (c i) (r i) μ w :=
    funext (particlesDL_def lam c r μ)
  rw [heq, laplacian_fin_sum _ x hcd]
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ laplacian_sphereDL lam (c i) (hr i) (hμs i) (hnot i)

/-- Exterior domain containment `exteriorDomain c r rInf ⊆ (unionSurfaces c r)ᶜ`. -/
theorem exteriorDomain_subset_compl_unionSurfaces {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (rInf : Option ℝ) : exteriorDomain c r rInf ⊆ (unionSurfaces c r)ᶜ := by
  intro x hx hmem
  rw [unionSurfaces_def, Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [particleSurface_def] at hi
  rw [exteriorDomain_def, Set.mem_sdiff, Set.mem_iUnion] at hx
  exact hx.2 ⟨i, Metric.sphere_subset_closedBall hi⟩

private lemma norm_sub_ge_half_norm {c : ℝ³} {r : ℝ} {x y : ℝ³}
    (hy : y ∈ Metric.sphere c r) (hx : 2 * (‖c‖ + r) + 1 ≤ ‖x‖) : ‖x‖ / 2 ≤ ‖x - y‖ := by
  have hy_bd : ‖y‖ ≤ ‖c‖ + r := by
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - c) + c‖ := by abel_nf
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ = r + ‖c‖ := by rw [hy]
      _ = ‖c‖ + r := add_comm _ _
  have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith [le_abs_self (‖x‖ - ‖y‖)]
  linarith

/-- Far-field decay `sphereSL lam c r σ x → 0` as `‖x‖ → ∞` for `0 ≤ lam`. -/
theorem tendsto_sphereSL_cocompact {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r)
    {σ : ℝ³ → ℝ} (hσ : ContinuousOn σ (Metric.sphere c r)) :
    Tendsto (sphereSL lam c r σ) (Filter.cocompact ℝ³) (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_sphere c r |>.exists_bound_of_continuousOn hσ
  have hc_mem : (sphereParamMap c r ⟨EuclideanSpace.single 0 1, by simp⟩) ∈ Metric.sphere c r :=
    sphereParamMap_mem_sphere c hr _
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB _ hc_mem)
  set K : ℝ := r ^ 2 * ((volume : Measure ℝ³).toSphere.real univ * (B / (2 * Real.pi)))
  have hlim : Tendsto (fun x : ℝ³ ↦ K * ‖x‖⁻¹) (Filter.cocompact ℝ³) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ³))).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * (‖c‖ + r) + 1)] with x hx
  have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg c]
  have hpt : ∀ z : S², ‖screenedGreen lam x (sphereParamMap c r z) * σ (sphereParamMap c r z)‖ ≤
      B / (2 * Real.pi) * ‖x‖⁻¹ := fun z ↦ by
    have hz := sphereParamMap_mem_sphere c hr z
    have hdist : ‖x‖ / 2 ≤ ‖x - sphereParamMap c r z‖ := norm_sub_ge_half_norm hz hx
    have hdist_pos : 0 < ‖x - sphereParamMap c r z‖ := by linarith
    have hexp : Real.exp (-lam * ‖x - sphereParamMap c r z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hσz : ‖σ (sphereParamMap c r z)‖ ≤ B := hB _ hz
    have hG_nonneg : 0 ≤ 1 / (2 * Real.pi) * ‖x‖⁻¹ := by positivity
    have hG : ‖screenedGreen lam x (sphereParamMap c r z)‖ ≤ 1 / (2 * Real.pi) * ‖x‖⁻¹ := by
      rw [screenedGreen_def, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
      calc Real.exp (-lam * ‖x - sphereParamMap c r z‖) / (4 * Real.pi * ‖x - sphereParamMap c r z‖)
          ≤ 1 / (4 * Real.pi * (‖x‖ / 2)) := by gcongr
        _ = 1 / (2 * Real.pi) * ‖x‖⁻¹ := by
            field_simp [Real.pi_ne_zero, hx_pos.ne']; norm_num
    calc ‖screenedGreen lam x (sphereParamMap c r z) * σ (sphereParamMap c r z)‖
        = ‖screenedGreen lam x (sphereParamMap c r z)‖ * ‖σ (sphereParamMap c r z)‖ := norm_mul _ _
      _ ≤ (1 / (2 * Real.pi) * ‖x‖⁻¹) * B :=
          mul_le_mul hG hσz (norm_nonneg _) hG_nonneg
      _ = B / (2 * Real.pi) * ‖x‖⁻¹ := by ring
  rw [sphereSL_def, sphereIntegral_def, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg r)]
  calc r ^ 2 * |∫ z : S², screenedGreen lam x (c + r • (z : ℝ³)) * σ (c + r • (z : ℝ³))
          ∂(volume : Measure ℝ³).toSphere|
      ≤ r ^ 2 * ((volume : Measure ℝ³).toSphere.real univ * (B / (2 * Real.pi) * ‖x‖⁻¹)) := by
        gcongr
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦ ?_)).trans_eq
          (mul_comm _ _)
        simpa [sphereParamMap] using hpt z
    _ = K * ‖x‖⁻¹ := by dsimp [K]; ring

/-- Far-field decay `sphereDL lam c r μ x → 0` as `‖x‖ → ∞` for `0 ≤ lam`. -/
theorem tendsto_sphereDL_cocompact {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r)
    {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (Metric.sphere c r)) :
    Tendsto (sphereDL lam c r μ) (Filter.cocompact ℝ³) (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_sphere c r |>.exists_bound_of_continuousOn hμ
  have hc_mem : (sphereParamMap c r ⟨EuclideanSpace.single 0 1, by simp⟩) ∈ Metric.sphere c r :=
    sphereParamMap_mem_sphere c hr _
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB _ hc_mem)
  set N : ℝ := if r = 0 then 0 else 1
  have hN_nonneg : 0 ≤ N := by dsimp [N]; split_ifs <;> norm_num
  set K : ℝ := r ^ 2 * ((volume : Measure ℝ³).toSphere.real univ * (N * B / Real.pi))
  have hlim : Tendsto (fun x : ℝ³ ↦ K * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2))
      (Filter.cocompact ℝ³) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ³ ↦ lam * ‖x‖⁻¹) (Filter.cocompact ℝ³) (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ³))).const_mul
        lam
    have h2 : Tendsto (fun x : ℝ³ ↦ ‖x‖⁻¹ ^ 2) (Filter.cocompact ℝ³) (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_norm_cocompact_atTop (E := ℝ³))).pow 2)
    simpa using (h1.add h2).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * (‖c‖ + r) + 1)] with x hx
  have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg c]
  have hpt : ∀ z : S²,
      ‖screenedDLKernel lam x (sphereParamMap c r z) (particleNormal c r (sphereParamMap c r z)) *
        μ (sphereParamMap c r z)‖ ≤ N * B / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := fun z ↦ by
    have hz := sphereParamMap_mem_sphere c hr z
    have hdist : ‖x‖ / 2 ≤ ‖x - sphereParamMap c r z‖ := norm_sub_ge_half_norm hz hx
    have hdist_pos : 0 < ‖x - sphereParamMap c r z‖ := by linarith
    have hν : ‖particleNormal c r (sphereParamMap c r z)‖ ≤ N := by
      rw [particleNormal_def, sphereParamMap, add_sub_cancel_left]
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [N]
      · simp only [N, hr_pos.ne', ↓reduceIte]
        rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, norm_eq_of_mem_sphere z]
    have hcs : |⟪particleNormal c r (sphereParamMap c r z), x - sphereParamMap c r z⟫_ℝ| ≤
        N * ‖x - sphereParamMap c r z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
    have hexp : Real.exp (-lam * ‖x - sphereParamMap c r z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hdl_nonneg : 0 ≤ N / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := by positivity
    have hdl : ‖screenedDLKernel lam x (sphereParamMap c r z)
        (particleNormal c r (sphereParamMap c r z))‖ ≤
        N / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := by
      rw [screenedDLKernel_def, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos (mul_pos (by positivity) hdist_pos),
        abs_of_nonneg (add_nonneg (div_nonneg hlam hdist_pos.le)
          (div_nonneg one_pos.le (sq_nonneg _)))]
      calc (Real.exp (-lam * ‖x - sphereParamMap c r z‖) *
              |⟪particleNormal c r (sphereParamMap c r z), x - sphereParamMap c r z⟫_ℝ|) /
              (4 * Real.pi * ‖x - sphereParamMap c r z‖) *
            (lam / ‖x - sphereParamMap c r z‖ + 1 / ‖x - sphereParamMap c r z‖ ^ 2)
          ≤ ((1 * (N * ‖x - sphereParamMap c r z‖)) / (4 * Real.pi * ‖x - sphereParamMap c r z‖)) *
              (lam / (‖x‖ / 2) + 1 / (‖x‖ / 2) ^ 2) := by
            gcongr
        _ = (N / (4 * Real.pi)) * (2 * lam * ‖x‖⁻¹ + 4 * ‖x‖⁻¹ ^ 2) := by
            field_simp [Real.pi_ne_zero, hdist_pos.ne', hx_pos.ne']; ring
        _ ≤ N / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := by
            have hle : (N / (4 * Real.pi)) * (2 * lam * ‖x‖⁻¹ + 4 * ‖x‖⁻¹ ^ 2) =
                N / Real.pi * (lam / 2 * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := by
              field_simp [Real.pi_ne_zero]; ring
            rw [hle]; gcongr; linarith
    calc ‖screenedDLKernel lam x (sphereParamMap c r z)
          (particleNormal c r (sphereParamMap c r z)) * μ (sphereParamMap c r z)‖
        = ‖screenedDLKernel lam x (sphereParamMap c r z)
            (particleNormal c r (sphereParamMap c r z))‖ * ‖μ (sphereParamMap c r z)‖ :=
          norm_mul _ _
      _ ≤ (N / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2)) * B :=
          mul_le_mul hdl (hB _ hz) (norm_nonneg _) hdl_nonneg
      _ = N * B / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := by ring
  rw [sphereDL_def, sphereIntegral_def, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg r)]
  calc r ^ 2 * |∫ z : S², screenedDLKernel lam x (c + r • (z : ℝ³))
          (particleNormal c r (c + r • (z : ℝ³))) * μ (c + r • (z : ℝ³))
          ∂(volume : Measure ℝ³).toSphere|
      ≤ r ^ 2 * ((volume : Measure ℝ³).toSphere.real univ *
          (N * B / Real.pi * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2))) := by
        gcongr
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦ ?_)).trans_eq
          (mul_comm _ _)
        simpa [sphereParamMap] using hpt z
    _ = K * (lam * ‖x‖⁻¹ + ‖x‖⁻¹ ^ 2) := by dsimp [K]; ring

private lemma tendsto_fin_sum_zero {M : ℕ} {f : Fin M → ℝ³ → ℝ}
    (hf : ∀ i, Tendsto (f i) (Filter.cocompact ℝ³) (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i : Fin M, f i x) (Filter.cocompact ℝ³) (𝓝 0) := by
  induction M with
  | zero => simp
  | succ k ih =>
      simp_rw [Fin.sum_univ_succ]
      simpa using (hf 0).add (ih fun i ↦ hf i.succ)

/-- Far-field decay `particlesSL lam c r σ x → 0` as `‖x‖ → ∞` for `0 ≤ lam`
(`eqn:freespace`). -/
theorem tendsto_particlesSL_cocompact {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (c : Fin M → ℝ³)
    {r : Fin M → ℝ} (hr : ∀ i, 0 ≤ r i) {σ : ℝ³ → ℝ}
    (hσ : ∀ i, ContinuousOn σ (particleSurface (c i) (r i))) :
    Tendsto (particlesSL lam c r σ) (Filter.cocompact ℝ³) (𝓝 0) := by
  have heq : particlesSL lam c r σ = fun x ↦ ∑ i : Fin M, sphereSL lam (c i) (r i) σ x :=
    funext (particlesSL_def lam c r σ)
  rw [heq]
  exact tendsto_fin_sum_zero fun i ↦
    tendsto_sphereSL_cocompact hlam (c i) (hr i) (by simpa [particleSurface_def] using hσ i)

/-- Far-field decay `particlesDL lam c r μ x → 0` as `‖x‖ → ∞` for `0 ≤ lam`
(`eqn:freespace`). -/
theorem tendsto_particlesDL_cocompact {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (c : Fin M → ℝ³)
    {r : Fin M → ℝ} (hr : ∀ i, 0 ≤ r i) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) :
    Tendsto (particlesDL lam c r μ) (Filter.cocompact ℝ³) (𝓝 0) := by
  have heq : particlesDL lam c r μ = fun x ↦ ∑ i : Fin M, sphereDL lam (c i) (r i) μ x :=
    funext (particlesDL_def lam c r μ)
  rw [heq]
  exact tendsto_fin_sum_zero fun i ↦
    tendsto_sphereDL_cocompact hlam (c i) (hr i) (by simpa [particleSurface_def] using hμ i)

end OffSurfacePDE

end Papers.arxiv_2104_14068

end
