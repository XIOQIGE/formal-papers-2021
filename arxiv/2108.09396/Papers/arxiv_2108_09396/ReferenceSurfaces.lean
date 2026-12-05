module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reference Cell and Endothelium Surface Geometries (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the smooth parametric reference geometries for the
Evans–Fung biconcave red blood cell, ellipsoidal platelet, and flat/bumpy endothelium walls from
Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson, *Immersed boundary simulations
of cell-cell interactions in whole blood* (`arXiv:2108.09396`, `cell-energies.tex` and
`whole-blood.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

- `rbcProfile`, `rbcHalfThickness`, `rbcRefSurface`, `contDiff_rbcRefSurface`,
  `rbcRefSurface_axisymmetric`, `rbcRefSurface_equatorial_symm`, `rbcHalfThickness_pi_div_two`,
  `rbcHalfThickness_pi_div_six`, `rbcHalfThickness_pi_div_two_lt_pi_div_six`,
  `normalCross_rbcRefSurface_equator`, `normalCross_rbcRefSurface_ne_zero_of_equator`.
- `plateletRefSurface`, `plateletRefSurface_ellipsoid_eq`, `contDiff_plateletRefSurface`,
  `firstFundForm_plateletRefSurface`, `surfaceAreaElement_plateletRefSurface`,
  `surfaceAreaElement_plateletRefSurface_of_pos`, `surfaceAreaElement_plateletRefSurface_pos`.
- `endoRefSurface`, `flatEndoHeight`, `bumpyEndoHeight`, `flatEndoSurface`, `bumpyEndoSurface`,
  `contDiff_flatEndoSurface`, `contDiff_bumpyEndoSurface`, `normalCross_endoRefSurface_ne_zero`,
  `bumpyEndoHeight_bounds`, `bumpyEndoHeight_zero_zero`, `bumpyEndoHeight_pi_pi`,
  `bumpyEndoHeight_add_two_pi_left`, `bumpyEndoHeight_add_two_pi_right`,
  `bumpyEndoHeight_mean_eq_one`.

## Source correspondence

- `cell-energies.tex`: Evans–Fung RBC
  and ellipsoidal platelet reference surfaces.
- `whole-blood.tex`: flat and bumpy
  endothelium walls and mean height preservation.

## Formalization Notes

None.
-/

@[expose] public section

open Function Matrix WithLp
open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_09396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Shared calculus helpers for `ℝ² → ℝ³` parametric surfaces -/

section ParametricHelpers

private def coordProj (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private lemma coordProj_apply (i : Fin 2) (q : ℝ²) : coordProj i q = q i := rfl

private lemma hasFDerivAt_coord_comp {f : ℝ → ℝ} {f' : ℝ} (i : Fin 2) (p : ℝ²)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q i)) (f' • coordProj i) p :=
  hf.comp_hasFDerivAt p ((coordProj i).hasFDerivAt (x := p))

private lemma contDiff_coord_comp {f : ℝ → ℝ} (i : Fin 2) (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun q : ℝ² ↦ f (q i)) :=
  hf.comp (coordProj i).contDiff

private lemma contDiff_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) := by
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) =
      fun q ↦ f₀ q • e0 + f₁ q • e1 + f₂ q • e2 := by
    funext q; ext k; fin_cases k <;> simp [e0, e1, e2]
  rw [hfun]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private lemma paramTangent_toLp3 {f₀ f₁ f₂ : ℝ² → ℝ}
    {df₀ df₁ df₂ : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (h₀ : HasFDerivAt f₀ df₀ p) (h₁ : HasFDerivAt f₁ df₁ p)
    (h₂ : HasFDerivAt f₂ df₂ p) (i : Fin 2) :
    ParametricSurface.paramTangent (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) p i =
      toLp 2 ![df₀ (EuclideanSpace.single i 1),
        df₁ (EuclideanSpace.single i 1),
        df₂ (EuclideanSpace.single i 1)] := by
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) =
      fun q ↦ f₀ q • e0 + f₁ q • e1 + f₂ q • e2 := by
    funext q; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hf := ((h₀.smul_const e0).fun_add (h₁.smul_const e1)).fun_add (h₂.smul_const e2)
  rw [ParametricSurface.paramTangent_def, hfun, hf.fderiv]
  ext k; fin_cases k <;> simp [e0, e1, e2]

end ParametricHelpers

/-! ### Evans–Fung RBC reference surface -/

section RBCSurface

/-- Evans–Fung radial thickness profile `z(r) = 0.105 + r² - 0.56 r⁴`. -/
def rbcProfile (r : ℝ) : ℝ :=
  0.105 + r ^ 2 - 0.56 * r ^ 4

/-- Vertical half-thickness `rbcProfile (cos φ) * sin φ` of the dimensionless Evans–Fung RBC. -/
def rbcHalfThickness (φ : ℝ) : ℝ :=
  rbcProfile (Real.cos φ) * Real.sin φ

/-- Evans–Fung reference RBC surface `ℝ² → ℝ³` with radius `R₀`. -/
def rbcRefSurface (R₀ : ℝ) (p : ℝ²) : ℝ³ :=
  R₀ • toLp 2 ![Real.cos (p 0) * Real.cos (p 1), Real.sin (p 0) * Real.cos (p 1),
    rbcHalfThickness (p 1)]

@[simp]
theorem rbcRefSurface_apply_zero (R₀ : ℝ) (p : ℝ²) :
    rbcRefSurface R₀ p 0 = R₀ * (Real.cos (p 0) * Real.cos (p 1)) := rfl

@[simp]
theorem rbcRefSurface_apply_one (R₀ : ℝ) (p : ℝ²) :
    rbcRefSurface R₀ p 1 = R₀ * (Real.sin (p 0) * Real.cos (p 1)) := rfl

@[simp]
theorem rbcRefSurface_apply_two (R₀ : ℝ) (p : ℝ²) :
    rbcRefSurface R₀ p 2 = R₀ * rbcHalfThickness (p 1) := rfl

/-- The Evans–Fung RBC reference surface `rbcRefSurface R₀` is `C^⊤` smooth on `ℝ²`. -/
theorem contDiff_rbcRefSurface (R₀ : ℝ) : ContDiff ℝ ⊤ (rbcRefSurface R₀) := by
  have hprof : ContDiff ℝ ⊤ rbcProfile :=
    (contDiff_const.add (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 4))
  have hthick : ContDiff ℝ ⊤ rbcHalfThickness :=
    (hprof.comp Real.contDiff_cos).mul Real.contDiff_sin
  have hbase : ContDiff ℝ ⊤ (fun q : ℝ² ↦ toLp 2 ![Real.cos (q 0) * Real.cos (q 1),
      Real.sin (q 0) * Real.cos (q 1), rbcHalfThickness (q 1)]) :=
    contDiff_toLp3
      ((contDiff_coord_comp 0 Real.contDiff_cos).mul (contDiff_coord_comp 1 Real.contDiff_cos))
      ((contDiff_coord_comp 0 Real.contDiff_sin).mul (contDiff_coord_comp 1 Real.contDiff_cos))
      (contDiff_coord_comp 1 hthick)
  exact (contDiff_const (c := R₀)).smul hbase

/-- **Axisymmetry of the RBC surface** under `ParametricSurface.rotationZ`. -/
theorem rbcRefSurface_axisymmetric (R₀ α : ℝ) (p : ℝ²) :
    rbcRefSurface R₀ (p + toLp 2 ![α, 0]) =
      ParametricSurface.rotationZ α (rbcRefSurface R₀ p) := by
  ext k
  fin_cases k
  · change R₀ * (Real.cos (p 0 + α) * Real.cos (p 1 + 0)) =
        Real.cos α * (R₀ * (Real.cos (p 0) * Real.cos (p 1))) -
          Real.sin α * (R₀ * (Real.sin (p 0) * Real.cos (p 1)))
    rw [add_zero, Real.cos_add]
    ring
  · change R₀ * (Real.sin (p 0 + α) * Real.cos (p 1 + 0)) =
        Real.sin α * (R₀ * (Real.cos (p 0) * Real.cos (p 1))) +
          Real.cos α * (R₀ * (Real.sin (p 0) * Real.cos (p 1)))
    rw [add_zero, Real.sin_add]
    ring
  · change R₀ * rbcHalfThickness (p 1 + 0) = R₀ * rbcHalfThickness (p 1)
    rw [add_zero]

/-- **Equatorial reflection symmetry** `z(θ, -φ) = -z(θ, φ)` of `rbcRefSurface R₀`. -/
theorem rbcRefSurface_equatorial_symm (R₀ : ℝ) (p : ℝ²) :
    rbcRefSurface R₀ (toLp 2 ![p 0, -p 1]) 2 = -(rbcRefSurface R₀ p 2) := by
  simp only [rbcRefSurface_apply_two, rbcHalfThickness, rbcProfile, cons_val_one,
    cons_val_fin_one, Real.cos_neg, Real.sin_neg]
  ring

/-- At the pole `φ = π / 2`, the dimensionless RBC half-thickness equals `0.105`. -/
theorem rbcHalfThickness_pi_div_two : rbcHalfThickness (Real.pi / 2) = 0.105 := by
  rw [rbcHalfThickness, rbcProfile, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- At latitude `φ = π / 6`, the dimensionless RBC half-thickness equals `0.27`. -/
theorem rbcHalfThickness_pi_div_six : rbcHalfThickness (Real.pi / 6) = 0.27 := by
  rw [rbcHalfThickness, rbcProfile, Real.sin_pi_div_six,
    show Real.cos (Real.pi / 6) ^ 4 = (Real.cos (Real.pi / 6) ^ 2) ^ 2 by ring,
    Real.sq_cos_pi_div_six]
  norm_num

/-- **Biconcavity theorem.** The polar half-thickness (`0.105`) is strictly smaller than the
outer-rim half-thickness (`0.27`). -/
theorem rbcHalfThickness_pi_div_two_lt_pi_div_six :
    rbcHalfThickness (Real.pi / 2) < rbcHalfThickness (Real.pi / 6) := by
  rw [rbcHalfThickness_pi_div_two, rbcHalfThickness_pi_div_six]
  norm_num

private lemma hasDerivAt_rbcHalfThickness_zero :
    HasDerivAt rbcHalfThickness 0.545 0 := by
  have hcos : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
  have hprof :=
    ((hasDerivAt_const (Real.cos 0) 0.105).fun_add
      ((hasDerivAt_id' (Real.cos 0)).fun_pow 2)).fun_sub
      (((hasDerivAt_id' (Real.cos 0)).fun_pow 4).const_mul 0.56)
  have hcomp := hprof.comp 0 hcos
  have htot := hcomp.fun_mul (Real.hasDerivAt_sin 0)
  refine htot.congr_deriv ?_
  change (0 + 2 * Real.cos 0 ^ 1 * 1 - 0.56 * (4 * Real.cos 0 ^ 3 * 1)) * (-Real.sin 0) *
      Real.sin 0 +
      (0.105 + Real.cos 0 ^ 2 - 0.56 * Real.cos 0 ^ 4) * Real.cos 0 = 0.545
  rw [Real.cos_zero, Real.sin_zero]
  norm_num

private lemma paramTangent_rbcRefSurface_equator (R₀ : ℝ) {p : ℝ²} (hp : p 1 = 0)
    (i : Fin 2) :
    ParametricSurface.paramTangent (rbcRefSurface R₀) p i =
      if i = 0 then toLp 2 ![-R₀ * Real.sin (p 0), R₀ * Real.cos (p 0), 0]
      else toLp 2 ![0, 0, 0.545 * R₀] := by
  have h0 : HasFDerivAt (fun q : ℝ² ↦ R₀ * (Real.cos (q 0) * Real.cos (q 1)))
      ((R₀ * (-Real.sin (p 0) * Real.cos (p 1))) • coordProj 0 +
        (R₀ * (Real.cos (p 0) * -Real.sin (p 1))) • coordProj 1) p := by
    have ha := hasFDerivAt_coord_comp 0 p (Real.hasDerivAt_cos (p 0))
    have hb := hasFDerivAt_coord_comp 1 p (Real.hasDerivAt_cos (p 1))
    refine ((ha.mul hb).const_smul R₀).congr_fderiv ?_
    ext v; simp [coordProj_apply]; ring
  have h1 : HasFDerivAt (fun q : ℝ² ↦ R₀ * (Real.sin (q 0) * Real.cos (q 1)))
      ((R₀ * (Real.cos (p 0) * Real.cos (p 1))) • coordProj 0 +
        (R₀ * (Real.sin (p 0) * -Real.sin (p 1))) • coordProj 1) p := by
    have ha := hasFDerivAt_coord_comp 0 p (Real.hasDerivAt_sin (p 0))
    have hb := hasFDerivAt_coord_comp 1 p (Real.hasDerivAt_cos (p 1))
    refine ((ha.mul hb).const_smul R₀).congr_fderiv ?_
    ext v; simp [coordProj_apply]; ring
  have h2 : HasFDerivAt (fun q : ℝ² ↦ R₀ * rbcHalfThickness (q 1))
      ((R₀ * 0.545) • coordProj 1) p := by
    have hd : HasDerivAt rbcHalfThickness 0.545 (p 1) := by
      rw [hp]; exact hasDerivAt_rbcHalfThickness_zero
    refine ((hasFDerivAt_coord_comp 1 p hd).const_smul R₀).congr_fderiv ?_
    ext v; simp [coordProj_apply]; ring
  have heq : rbcRefSurface R₀ = fun q : ℝ² ↦ toLp 2 ![R₀ * (Real.cos (q 0) * Real.cos (q 1)),
      R₀ * (Real.sin (q 0) * Real.cos (q 1)), R₀ * rbcHalfThickness (q 1)] := by
    funext q; ext k; fin_cases k <;> simp
  rw [heq, paramTangent_toLp3 h0 h1 h2 i]
  fin_cases i
  · ext k; fin_cases k <;> simp [coordProj_apply, hp]
  · ext k; fin_cases k
    · simp [coordProj_apply, hp]
    · simp [coordProj_apply, hp]
    · simp [coordProj_apply, hp]; ring

/-- Exact cross-product normal vector of `rbcRefSurface R₀` at any equatorial point `p 1 = 0`. -/
theorem normalCross_rbcRefSurface_equator (R₀ : ℝ) {p : ℝ²} (hp : p 1 = 0) :
    ParametricSurface.normalCross (rbcRefSurface R₀) p =
      toLp 2 ![0.545 * R₀ ^ 2 * Real.cos (p 0), 0.545 * R₀ ^ 2 * Real.sin (p 0), 0] := by
  rw [ParametricSurface.normalCross_def, paramTangent_rbcRefSurface_equator R₀ hp 0,
    paramTangent_rbcRefSurface_equator R₀ hp 1]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- **Equatorial regularity of the RBC surface.** For `R₀ ≠ 0`, `normalCross` is nonzero along
the equator `p 1 = 0`. -/
theorem normalCross_rbcRefSurface_ne_zero_of_equator {R₀ : ℝ} (hR : R₀ ≠ 0) {p : ℝ²}
    (hp : p 1 = 0) :
    ParametricSurface.normalCross (rbcRefSurface R₀) p ≠ 0 := by
  intro hzero
  have h0 := congrArg (fun x : ℝ³ ↦ x 0) hzero
  have h1 := congrArg (fun x : ℝ³ ↦ x 1) hzero
  rw [normalCross_rbcRefSurface_equator R₀ hp] at h0 h1
  simp only [cons_val_zero, cons_val_one, PiLp.zero_apply] at h0 h1
  have hsum : (0.545 * R₀ ^ 2) ^ 2 = 0 := by
    have hsq : (0.545 * R₀ ^ 2 * Real.cos (p 0)) ^ 2 +
        (0.545 * R₀ ^ 2 * Real.sin (p 0)) ^ 2 = 0 := by rw [h0, h1]; norm_num
    nlinarith [Real.cos_sq_add_sin_sq (p 0)]
  exact (show (0.545 * R₀ ^ 2 : ℝ) ≠ 0 by positivity) (sq_eq_zero_iff.mp hsum)

end RBCSurface

/-! ### Ellipsoidal platelet reference surface -/

section PlateletSurface

/-- Ellipsoidal reference platelet surface `ℝ² → ℝ³` with semi-axes `a` and `c`:
`(θ, φ) ↦ (a cos θ cos φ, a sin θ cos φ, c sin φ)`. -/
def plateletRefSurface (a c : ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![a * Real.cos (p 0) * Real.cos (p 1), a * Real.sin (p 0) * Real.cos (p 1),
    c * Real.sin (p 1)]

@[simp]
theorem plateletRefSurface_apply_zero (a c : ℝ) (p : ℝ²) :
    plateletRefSurface a c p 0 = a * Real.cos (p 0) * Real.cos (p 1) := rfl

@[simp]
theorem plateletRefSurface_apply_one (a c : ℝ) (p : ℝ²) :
    plateletRefSurface a c p 1 = a * Real.sin (p 0) * Real.cos (p 1) := rfl

@[simp]
theorem plateletRefSurface_apply_two (a c : ℝ) (p : ℝ²) :
    plateletRefSurface a c p 2 = c * Real.sin (p 1) := rfl

/-- The ellipsoidal platelet surface `plateletRefSurface a c` is `C^⊤` smooth on `ℝ²`. -/
theorem contDiff_plateletRefSurface (a c : ℝ) : ContDiff ℝ ⊤ (plateletRefSurface a c) :=
  contDiff_toLp3
    ((contDiff_const.mul (contDiff_coord_comp 0 Real.contDiff_cos)).mul
      (contDiff_coord_comp 1 Real.contDiff_cos))
    ((contDiff_const.mul (contDiff_coord_comp 0 Real.contDiff_sin)).mul
      (contDiff_coord_comp 1 Real.contDiff_cos))
    (contDiff_const.mul (contDiff_coord_comp 1 Real.contDiff_sin))

/-- **Implicit ellipsoid equation** `(x / a)² + (y / a)² + (z / c)² = 1` for `a ≠ 0`, `c ≠ 0`. -/
theorem plateletRefSurface_ellipsoid_eq {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (p : ℝ²) :
    (plateletRefSurface a c p 0 / a) ^ 2 + (plateletRefSurface a c p 1 / a) ^ 2 +
      (plateletRefSurface a c p 2 / c) ^ 2 = 1 := by
  simp only [plateletRefSurface_apply_zero, plateletRefSurface_apply_one,
    plateletRefSurface_apply_two]
  field_simp [ha, hc]
  nlinarith [Real.cos_sq_add_sin_sq (p 0), Real.cos_sq_add_sin_sq (p 1)]

private lemma paramTangent_plateletRefSurface (a c : ℝ) (p : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent (plateletRefSurface a c) p i =
      if i = 0 then
        toLp 2 ![-a * Real.sin (p 0) * Real.cos (p 1), a * Real.cos (p 0) * Real.cos (p 1), 0]
      else
        toLp 2 ![-a * Real.cos (p 0) * Real.sin (p 1), -a * Real.sin (p 0) * Real.sin (p 1),
          c * Real.cos (p 1)] := by
  have h0 : HasFDerivAt (fun q : ℝ² ↦ a * Real.cos (q 0) * Real.cos (q 1))
      ((-a * Real.sin (p 0) * Real.cos (p 1)) • coordProj 0 +
        (-a * Real.cos (p 0) * Real.sin (p 1)) • coordProj 1) p := by
    have ha := (hasFDerivAt_coord_comp 0 p (Real.hasDerivAt_cos (p 0))).const_mul a
    have hb := hasFDerivAt_coord_comp 1 p (Real.hasDerivAt_cos (p 1))
    refine (ha.mul hb).congr_fderiv ?_
    ext v; simp [coordProj_apply]; ring
  have h1 : HasFDerivAt (fun q : ℝ² ↦ a * Real.sin (q 0) * Real.cos (q 1))
      ((a * Real.cos (p 0) * Real.cos (p 1)) • coordProj 0 +
        (-a * Real.sin (p 0) * Real.sin (p 1)) • coordProj 1) p := by
    have ha := (hasFDerivAt_coord_comp 0 p (Real.hasDerivAt_sin (p 0))).const_mul a
    have hb := hasFDerivAt_coord_comp 1 p (Real.hasDerivAt_cos (p 1))
    refine (ha.mul hb).congr_fderiv ?_
    ext v; simp [coordProj_apply]; ring
  have h2 : HasFDerivAt (fun q : ℝ² ↦ c * Real.sin (q 1))
      ((c * Real.cos (p 1)) • coordProj 1) p := by
    refine ((hasFDerivAt_coord_comp 1 p (Real.hasDerivAt_sin (p 1))).const_mul c).congr_fderiv ?_
    ext v; simp [coordProj_apply]; ring
  change ParametricSurface.paramTangent (fun q : ℝ² ↦ toLp 2 ![a * Real.cos (q 0) * Real.cos (q 1),
      a * Real.sin (q 0) * Real.cos (q 1), c * Real.sin (q 1)]) p i = _
  rw [paramTangent_toLp3 h0 h1 h2 i]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [coordProj_apply]

/-- **First fundamental form of the ellipsoidal platelet**:
`I = diag(a² cos² φ, a² sin² φ + c² cos² φ)`. -/
theorem firstFundForm_plateletRefSurface (a c : ℝ) (p : ℝ²) :
    ParametricSurface.firstFundForm (plateletRefSurface a c) p =
      Matrix.diagonal ![a ^ 2 * Real.cos (p 1) ^ 2,
        a ^ 2 * Real.sin (p 1) ^ 2 + c ^ 2 * Real.cos (p 1) ^ 2] := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply, paramTangent_plateletRefSurface,
    paramTangent_plateletRefSurface]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      Fin.isValue]
  · nlinarith [Real.cos_sq_add_sin_sq (p 0)]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq (p 0)]

/-- Exact surface area element of `plateletRefSurface a c`. -/
theorem surfaceAreaElement_plateletRefSurface (a c : ℝ) (p : ℝ²) :
    ParametricSurface.surfaceAreaElement (plateletRefSurface a c) p =
      |a * Real.cos (p 1)| *
        Real.sqrt (a ^ 2 * Real.sin (p 1) ^ 2 + c ^ 2 * Real.cos (p 1) ^ 2) := by
  rw [ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm,
    firstFundForm_plateletRefSurface, Matrix.det_diagonal, Fin.prod_univ_two]
  have hsq : a ^ 2 * Real.cos (p 1) ^ 2 = (a * Real.cos (p 1)) ^ 2 := by ring
  rw [cons_val_zero, cons_val_one, cons_val_fin_one, hsq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Surface area element of `plateletRefSurface a c` for `0 < a` and `0 < cos (p 1)`:
`a * cos φ * √(a² sin² φ + c² cos² φ)`. -/
theorem surfaceAreaElement_plateletRefSurface_of_pos {a : ℝ} (c : ℝ) (ha : 0 < a) {p : ℝ²}
    (hcos : 0 < Real.cos (p 1)) :
    ParametricSurface.surfaceAreaElement (plateletRefSurface a c) p =
      a * Real.cos (p 1) *
        Real.sqrt (a ^ 2 * Real.sin (p 1) ^ 2 + c ^ 2 * Real.cos (p 1) ^ 2) := by
  rw [surfaceAreaElement_plateletRefSurface, abs_of_pos (mul_pos ha hcos)]

/-- Strict positivity of `surfaceAreaElement (plateletRefSurface a c) p` for `0 < a`, `0 < c`,
and `0 < cos (p 1)`. -/
theorem surfaceAreaElement_plateletRefSurface_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {p : ℝ²}
    (hcos : 0 < Real.cos (p 1)) :
    0 < ParametricSurface.surfaceAreaElement (plateletRefSurface a c) p := by
  rw [surfaceAreaElement_plateletRefSurface_of_pos c ha hcos]
  have hrad : 0 < a ^ 2 * Real.sin (p 1) ^ 2 + c ^ 2 * Real.cos (p 1) ^ 2 := by positivity
  positivity

end PlateletSurface

/-! ### Flat and bumpy endothelium reference surfaces -/

section EndotheliumSurfaces

/-- General endothelium reference surface `(θ, φ) ↦ (L θ / (2π), y θ φ, L φ / (2π))`. -/
def endoRefSurface (L : ℝ) (y : ℝ → ℝ → ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![L * (p 0 / (2 * Real.pi)), y (p 0) (p 1), L * (p 1 / (2 * Real.pi))]

/-- Constant height `1 μm` of the flat endothelium wall (`whole-blood.tex`). -/
def flatEndoHeight (_ _ : ℝ) : ℝ := 1

/-- Height profile `y(θ, φ) = 0.75 + cos²(θ - φ) sin²(φ / 2)` of the bumpy endothelium wall. -/
def bumpyEndoHeight (θ φ : ℝ) : ℝ :=
  0.75 + (Real.cos (θ - φ)) ^ 2 * (Real.sin (φ / 2)) ^ 2

/-- Defining formula for `bumpyEndoHeight`. -/
theorem bumpyEndoHeight_def (θ φ : ℝ) :
    bumpyEndoHeight θ φ = 0.75 + (Real.cos (θ - φ)) ^ 2 * (Real.sin (φ / 2)) ^ 2 := rfl

/-- Flat endothelium reference surface on the `16 μm × 16 μm` periodic domain. -/
def flatEndoSurface (p : ℝ²) : ℝ³ :=
  endoRefSurface 16 flatEndoHeight p

/-- Bumpy endothelium reference surface on the `16 μm × 16 μm` periodic domain. -/
def bumpyEndoSurface (p : ℝ²) : ℝ³ :=
  endoRefSurface 16 bumpyEndoHeight p

/-- The flat endothelium surface `flatEndoSurface` is `C^⊤` smooth on `ℝ²`. -/
theorem contDiff_flatEndoSurface : ContDiff ℝ ⊤ flatEndoSurface :=
  contDiff_toLp3
    (contDiff_const.mul ((coordProj 0).contDiff.div_const (2 * Real.pi)))
    contDiff_const
    (contDiff_const.mul ((coordProj 1).contDiff.div_const (2 * Real.pi)))

/-- The bumpy endothelium surface `bumpyEndoSurface` is `C^⊤` smooth on `ℝ²`. -/
theorem contDiff_bumpyEndoSurface : ContDiff ℝ ⊤ bumpyEndoSurface := by
  have hcos : ContDiff ℝ ⊤ (fun q : ℝ² ↦ Real.cos (q 0 - q 1)) :=
    Real.contDiff_cos.comp ((coordProj 0).contDiff.sub (coordProj 1).contDiff)
  have hsin : ContDiff ℝ ⊤ (fun q : ℝ² ↦ Real.sin (q 1 / 2)) :=
    Real.contDiff_sin.comp ((coordProj 1).contDiff.div_const 2)
  have hy : ContDiff ℝ ⊤ (fun q : ℝ² ↦ bumpyEndoHeight (q 0) (q 1)) :=
    contDiff_const.add ((hcos.pow 2).mul (hsin.pow 2))
  exact contDiff_toLp3
    (contDiff_const.mul ((coordProj 0).contDiff.div_const (2 * Real.pi)))
    hy
    (contDiff_const.mul ((coordProj 1).contDiff.div_const (2 * Real.pi)))

/-- **Global regularity of endothelium parametrizations.** For `L ≠ 0` and differentiable
`q ↦ y (q 0) (q 1)` at `p`, `normalCross (endoRefSurface L y) p ≠ 0`. -/
theorem normalCross_endoRefSurface_ne_zero {L : ℝ} (hL : L ≠ 0) {y : ℝ → ℝ → ℝ} {p : ℝ²}
    (hy : DifferentiableAt ℝ (fun q : ℝ² ↦ y (q 0) (q 1)) p) :
    ParametricSurface.normalCross (endoRefSurface L y) p ≠ 0 := by
  have h0 : HasFDerivAt (fun q : ℝ² ↦ L * (q 0 / (2 * Real.pi)))
      ((L / (2 * Real.pi)) • coordProj 0) p := by
    have hd : HasDerivAt (fun t : ℝ ↦ L * (t / (2 * Real.pi))) (L * (1 / (2 * Real.pi))) (p 0) :=
      ((hasDerivAt_id (p 0)).div_const (2 * Real.pi)).const_mul L
    refine (hasFDerivAt_coord_comp 0 p hd).congr_fderiv ?_
    ext v; simp only [smul_apply, coordProj_apply, smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun q : ℝ² ↦ L * (q 1 / (2 * Real.pi)))
      ((L / (2 * Real.pi)) • coordProj 1) p := by
    have hd : HasDerivAt (fun t : ℝ ↦ L * (t / (2 * Real.pi))) (L * (1 / (2 * Real.pi))) (p 1) :=
      ((hasDerivAt_id (p 1)).div_const (2 * Real.pi)).const_mul L
    refine (hasFDerivAt_coord_comp 1 p hd).congr_fderiv ?_
    ext v; simp only [smul_apply, coordProj_apply, smul_eq_mul]; ring
  have hnc1 : ParametricSurface.normalCross (endoRefSurface L y) p 1 =
      -(L / (2 * Real.pi)) ^ 2 := by
    change ParametricSurface.normalCross (fun q : ℝ² ↦ toLp 2 ![
      L * (q 0 / (2 * Real.pi)), y (q 0) (q 1), L * (q 1 / (2 * Real.pi))]) p 1 = _
    rw [ParametricSurface.normalCross_def,
      paramTangent_toLp3 h0 hy.hasFDerivAt h2 0,
      paramTangent_toLp3 h0 hy.hasFDerivAt h2 1]
    simp [cross_apply, coordProj_apply]; ring
  intro hzero
  have h1 := congrArg (fun x : ℝ³ ↦ x 1) hzero
  rw [hnc1] at h1
  simp only [PiLp.zero_apply] at h1
  have hdiv : L / (2 * Real.pi) ≠ 0 := div_ne_zero hL (by positivity)
  exact (neg_ne_zero.mpr (pow_ne_zero 2 hdiv)) h1

/-- Height bounds `0.75 ≤ bumpyEndoHeight θ φ ≤ 1.75` (clearance `0.75`, prominence `1`). -/
theorem bumpyEndoHeight_bounds (θ φ : ℝ) :
    0.75 ≤ bumpyEndoHeight θ φ ∧ bumpyEndoHeight θ φ ≤ 1.75 := by
  rw [bumpyEndoHeight_def]
  have hcos : Real.cos (θ - φ) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (θ - φ), sq_nonneg (Real.sin (θ - φ))]
  have hsin : Real.sin (φ / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (φ / 2), sq_nonneg (Real.cos (φ / 2))]
  have hprod_le : Real.cos (θ - φ) ^ 2 * Real.sin (φ / 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.cos (θ - φ)), sq_nonneg (Real.sin (φ / 2))]
  have hprod_nonneg : 0 ≤ Real.cos (θ - φ) ^ 2 * Real.sin (φ / 2) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Minimum height `0.75` of the bumpy endothelium is attained at `(0, 0)`. -/
theorem bumpyEndoHeight_zero_zero : bumpyEndoHeight 0 0 = 0.75 := by
  simp [bumpyEndoHeight_def]

/-- Maximum height `1.75` of the bumpy endothelium is attained at `(π, π)`. -/
theorem bumpyEndoHeight_pi_pi : bumpyEndoHeight Real.pi Real.pi = 1.75 := by
  rw [bumpyEndoHeight_def, sub_self, Real.cos_zero, Real.sin_pi_div_two]
  norm_num

/-- `2π`-periodicity of `bumpyEndoHeight` in `θ`. -/
theorem bumpyEndoHeight_add_two_pi_left (θ φ : ℝ) :
    bumpyEndoHeight (θ + 2 * Real.pi) φ = bumpyEndoHeight θ φ := by
  simp only [bumpyEndoHeight_def, show θ + 2 * Real.pi - φ = (θ - φ) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- `2π`-periodicity of `bumpyEndoHeight` in `φ`. -/
theorem bumpyEndoHeight_add_two_pi_right (θ φ : ℝ) :
    bumpyEndoHeight θ (φ + 2 * Real.pi) = bumpyEndoHeight θ φ := by
  have hcos : Real.cos (θ - (φ + 2 * Real.pi)) = Real.cos (θ - φ) := by
    rw [show θ - (φ + 2 * Real.pi) = (θ - φ) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  have hsin : Real.sin ((φ + 2 * Real.pi) / 2) = -Real.sin (φ / 2) := by
    rw [show (φ + 2 * Real.pi) / 2 = φ / 2 + Real.pi by ring, Real.sin_add_pi]
  simp only [bumpyEndoHeight_def, hcos, hsin, neg_sq]

private lemma bumpyEndoHeight_integral_theta (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), bumpyEndoHeight θ φ =
      1.5 * Real.pi + Real.pi * Real.sin (φ / 2) ^ 2 := by
  let a : ℝ := 0.75 + (1 / 2 : ℝ) * Real.sin (φ / 2) ^ 2
  let b : ℝ := (1 / 2 : ℝ) * Real.sin (φ / 2) ^ 2
  let F : ℝ → ℝ := fun θ ↦ a * θ + (b / 2) * Real.sin (2 * θ - 2 * φ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (bumpyEndoHeight θ φ) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 2 * φ) (2 * 1) θ :=
      ((hasDerivAt_id' θ).const_mul 2).sub_const (2 * φ)
    have hsin := (Real.hasDerivAt_sin (2 * θ - 2 * φ)).comp θ hlin
    have hF := ((hasDerivAt_id' θ).const_mul a).fun_add (hsin.const_mul (b / 2))
    refine hF.congr_deriv ?_
    have hcos : Real.cos (θ - φ) ^ 2 = (1 + Real.cos (2 * θ - 2 * φ)) / 2 := by
      have h2 := Real.cos_two_mul (θ - φ)
      have h1 := Real.cos_sq_add_sin_sq (θ - φ)
      rw [show 2 * (θ - φ) = 2 * θ - 2 * φ by ring] at h2
      linarith
    change a * 1 + b / 2 * (Real.cos (2 * θ - 2 * φ) * (2 * 1)) = bumpyEndoHeight θ φ
    rw [bumpyEndoHeight_def, hcos]; dsimp only [a, b]; ring
  have hcont : Continuous (fun θ ↦ bumpyEndoHeight θ φ) :=
    continuous_const.add
      (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2).mul
        continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hper : Real.sin (2 * (2 * Real.pi) - 2 * φ) = Real.sin (2 * 0 - 2 * φ) := by
    rw [show 2 * (2 * Real.pi) - 2 * φ = ((2 * 0 - 2 * φ) + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  dsimp only [F]
  rw [hper]
  dsimp only [a, b]
  ring

/-- **Exact mean height theorem (bumpy endothelium).** The average height of `bumpyEndoHeight`
over `[0, 2π]²` equals `1`, matching the flat wall `y = 1` and preserving fluid volume and
hematocrit. -/
theorem bumpyEndoHeight_mean_eq_one :
    (1 / (4 * Real.pi ^ 2)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..(2 * Real.pi), bumpyEndoHeight θ φ = 1 := by
  simp_rw [bumpyEndoHeight_integral_theta]
  let G : ℝ → ℝ := fun φ ↦ 2 * Real.pi * φ - (Real.pi / 2) * Real.sin φ
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt G (1.5 * Real.pi + Real.pi * Real.sin (φ / 2) ^ 2) φ := fun φ _ ↦ by
    have hG := ((hasDerivAt_id' φ).const_mul (2 * Real.pi)).fun_sub
      ((Real.hasDerivAt_sin φ).const_mul (Real.pi / 2))
    refine hG.congr_deriv ?_
    have hsin : Real.sin (φ / 2) ^ 2 = (1 - Real.cos φ) / 2 := by
      have h2 := Real.cos_two_mul (φ / 2)
      have h1 := Real.cos_sq_add_sin_sq (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h2
      linarith
    change 2 * Real.pi * 1 - Real.pi / 2 * Real.cos φ =
      1.5 * Real.pi + Real.pi * Real.sin (φ / 2) ^ 2
    rw [hsin]; ring
  have hcont : Continuous (fun φ ↦ 1.5 * Real.pi + Real.pi * Real.sin (φ / 2) ^ 2) :=
    continuous_const.add
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  rw [Real.sin_two_pi, Real.sin_zero]
  field_simp [Real.pi_ne_zero]
  ring

end EndotheliumSurfaces

/-! ### 4. Surface Energy Functional (`cell-energies.tex`, Eq. (8)) -/

section SurfaceEnergyFunctional

/-- Total surface energy (or power) functional `E[X, U] = ∫_S W(ξ) dA(ξ)` integrating an energy
density `W` against the parametric area element `ParametricSurface.surfaceAreaElement X` over
parameter domain `S ⊆ ℝ²` (`cell-energies.tex`, line 8). -/
noncomputable def surfaceEnergyFunctional (S : Set ℝ²) (X : ℝ² → ℝ³) (W : ℝ² → ℝ) : ℝ :=
  ∫ ξ in S, W ξ * ParametricSurface.surfaceAreaElement X ξ

/-- Definitional expansion of `surfaceEnergyFunctional`. -/
theorem surfaceEnergyFunctional_def (S : Set ℝ²) (X : ℝ² → ℝ³) (W : ℝ² → ℝ) :
    surfaceEnergyFunctional S X W =
      ∫ ξ in S, W ξ * ParametricSurface.surfaceAreaElement X ξ := rfl

/-- Zero energy density yields zero total surface energy. -/
@[simp]
theorem surfaceEnergyFunctional_zero (S : Set ℝ²) (X : ℝ² → ℝ³) :
    surfaceEnergyFunctional S X 0 = 0 := by
  simp [surfaceEnergyFunctional_def]

/-- Nonnegativity of `surfaceEnergyFunctional` whenever `0 ≤ W` on measurable `S`. -/
theorem surfaceEnergyFunctional_nonneg {S : Set ℝ²} (hS : MeasurableSet S) {X : ℝ² → ℝ³}
    {W : ℝ² → ℝ} (hW : ∀ ξ ∈ S, 0 ≤ W ξ) : 0 ≤ surfaceEnergyFunctional S X W := by
  rw [surfaceEnergyFunctional_def]
  exact MeasureTheory.setIntegral_nonneg hS fun ξ hξ ↦
    mul_nonneg (hW ξ hξ) (ParametricSurface.surfaceAreaElement_nonneg X ξ)

/-- Additivity of `surfaceEnergyFunctional` for integrable energy densities. -/
theorem surfaceEnergyFunctional_add {S : Set ℝ²} {X : ℝ² → ℝ³} {W₁ W₂ : ℝ² → ℝ}
    (h₁ : MeasureTheory.IntegrableOn
      (fun ξ ↦ W₁ ξ * ParametricSurface.surfaceAreaElement X ξ) S)
    (h₂ : MeasureTheory.IntegrableOn
      (fun ξ ↦ W₂ ξ * ParametricSurface.surfaceAreaElement X ξ) S) :
    surfaceEnergyFunctional S X (fun ξ ↦ W₁ ξ + W₂ ξ) =
      surfaceEnergyFunctional S X W₁ + surfaceEnergyFunctional S X W₂ := by
  simp_rw [surfaceEnergyFunctional_def, add_mul]
  exact MeasureTheory.integral_add h₁ h₂

end SurfaceEnergyFunctional

end Papers.arxiv_2108_09396

end
