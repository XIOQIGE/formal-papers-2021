module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_07916.MinkowskiFrame
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Analysis.Green.Jordan

/-!
# Upper Half-Plane Chart, Hyperbolic Area, and Complex Turning-Angle Helpers

This module introduces the upper half-plane chart `hyp2ToUHP` and its inverse `uhpToMinkowski3`
for the hyperboloid `Hyp2`, establishes the induced conformal metric `‖z'‖ = z.im` and exact
geodesic curvature formula `geodesicCurv X s = angleDeriv (deriv z) s + (deriv z s).re / (z s).im`,
proves Green's-theorem area non-negativity in the upper half-plane, and supplies complex angle-lift
and tangent-bisector lemmas used by the 1-corner Hopf Umlaufsatz in
`Papers.«arxiv-2101.07916».GaussBonnetEmbedded`.

## Main declarations

- `Papers.«arxiv-2101.07916».hyp2ToUHP`, `Papers.«arxiv-2101.07916».uhpToMinkowski3`: upper
  half-plane projection and inverse on `Minkowski3`, with injectivity on `Hyp2`.
- `Papers.«arxiv-2101.07916».hyp2_fst_add_snd_zero_pos`,
  `Papers.«arxiv-2101.07916».hyp2ToUHP_im_pos`: positivity of `p₁ + p₂` and `z.im` on `Hyp2`.
- `Papers.«arxiv-2101.07916».uhpToMinkowski3_hyp2ToUHP`,
  `Papers.«arxiv-2101.07916».hyp2ToUHP_injOn_hyp2`: left-inverse and injectivity on `Hyp2`.
- `Papers.«arxiv-2101.07916».geodesicCurv_eq_uhp`,
  `Papers.«arxiv-2101.07916».jordanSign_mul_integral_re_deriv_div_im_nonneg`: UHP geodesic
  curvature formula and Green's-theorem hyperbolic area non-negativity.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 3 (L879–L886).

## Formalization notes

- None for the definitions and statements in this file.
-/

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

/-! ### Part 1: Upper Half-Plane Chart `hyp2ToUHP` and Differential Isometry -/

/-- Upper half-plane projection `z = (p₃ + i) / (p₁ + p₂)` of `p = (p₁, p₂, p₃) ∈ Minkowski3`. -/
def hyp2ToUHP (p : Minkowski3) : ℂ :=
  ((p.2 1 : ℂ) + Complex.I) / ((p.1 + p.2 0 : ℝ) : ℂ)

lemma hyp2ToUHP_def (p : Minkowski3) :
    hyp2ToUHP p = ((p.2 1 : ℂ) + Complex.I) / ((p.1 + p.2 0 : ℝ) : ℂ) := by rfl

@[simp]
theorem hyp2ToUHP_re (p : Minkowski3) :
    (hyp2ToUHP p).re = p.2 1 / (p.1 + p.2 0) := by
  rw [hyp2ToUHP_def, Complex.div_ofReal_re]; simp

@[simp]
theorem hyp2ToUHP_im (p : Minkowski3) :
    (hyp2ToUHP p).im = 1 / (p.1 + p.2 0) := by
  rw [hyp2ToUHP_def, Complex.div_ofReal_im]; simp

/-- Explicit inverse from the upper half-plane `{z : ℂ | 0 < z.im}` into `Minkowski3`. -/
def uhpToMinkowski3 (z : ℂ) : Minkowski3 :=
  mkMinkowski3 ((1 + z.re ^ 2 + z.im ^ 2) / (2 * z.im))
    ((1 - z.re ^ 2 - z.im ^ 2) / (2 * z.im)) (z.re / z.im)

lemma uhpToMinkowski3_def (z : ℂ) :
    uhpToMinkowski3 z =
      mkMinkowski3 ((1 + z.re ^ 2 + z.im ^ 2) / (2 * z.im))
        ((1 - z.re ^ 2 - z.im ^ 2) / (2 * z.im)) (z.re / z.im) := by rfl

/-- On the upper sheet `Hyp2`, `p₁ + p₂` is strictly positive. -/
theorem hyp2_fst_add_snd_zero_pos (p : Hyp2) :
    0 < (p : Minkowski3).1 + (p : Minkowski3).2 0 := by
  have hp1 : 0 < (p : Minkowski3).1 := (TauCeti.mem_hyperboloid.mp p.2).1
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  rw [lorentzForm_minkowski3] at hpp; nlinarith [sq_nonneg ((p : Minkowski3).2 1)]

/-- Every point of `Hyp2` maps into the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem hyp2ToUHP_im_pos (p : Hyp2) : 0 < (hyp2ToUHP (p : Minkowski3)).im := by
  rw [hyp2ToUHP_im]; exact one_div_pos.mpr (hyp2_fst_add_snd_zero_pos p)

/-- `uhpToMinkowski3` is a left inverse to `hyp2ToUHP` on `Hyp2`. -/
theorem uhpToMinkowski3_hyp2ToUHP (p : Hyp2) :
    uhpToMinkowski3 (hyp2ToUHP (p : Minkowski3)) = (p : Minkowski3) := by
  have hd : (p : Minkowski3).1 + (p : Minkowski3).2 0 ≠ 0 := (hyp2_fst_add_snd_zero_pos p).ne'
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  rw [lorentzForm_minkowski3] at hpp; rw [uhpToMinkowski3_def]
  apply minkowski3_ext <;>
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
      hyp2ToUHP_re, hyp2ToUHP_im] <;> field_simp [hd] <;> linarith

/-- `hyp2ToUHP` is injective on `Hyp2`. -/
theorem hyp2ToUHP_injOn_hyp2 {p q : Hyp2}
    (h : hyp2ToUHP (p : Minkowski3) = hyp2ToUHP (q : Minkowski3)) : p = q := by
  apply Subtype.ext; rw [← uhpToMinkowski3_hyp2ToUHP p, h, uhpToMinkowski3_hyp2ToUHP q]

/-- Differential of `hyp2ToUHP` at `p` evaluated on `v : Minkowski3`. -/
def uhpTangent (p v : Minkowski3) : ℂ :=
  let d := p.1 + p.2 0
  ⟨(v.2 1 * d - p.2 1 * (v.1 + v.2 0)) / d ^ 2, -(v.1 + v.2 0) / d ^ 2⟩

lemma uhpTangent_def (p v : Minkowski3) :
    uhpTangent p v =
      let d := p.1 + p.2 0
      ⟨(v.2 1 * d - p.2 1 * (v.1 + v.2 0)) / d ^ 2, -(v.1 + v.2 0) / d ^ 2⟩ := by rfl

lemma uhpTangent_re (p v : Minkowski3) :
    (uhpTangent p v).re =
      (v.2 1 * (p.1 + p.2 0) - p.2 1 * (v.1 + v.2 0)) / (p.1 + p.2 0) ^ 2 := by rfl

lemma uhpTangent_im (p v : Minkowski3) :
    (uhpTangent p v).im = -(v.1 + v.2 0) / (p.1 + p.2 0) ^ 2 := by rfl

private lemma uhpTangent_sub_smul (p v w : Minkowski3) (c : ℝ) :
    uhpTangent p (v - c • w) = uhpTangent p v - c • uhpTangent p w := by
  apply Complex.ext <;>
    simp only [uhpTangent_re, uhpTangent_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.snd_sub, PiLp.sub_apply,
      Prod.smul_snd, PiLp.smul_apply] <;> ring

/-- Derivative of `hyp2ToUHP ∘ u` along a differentiable `Minkowski3`-valued curve. -/
lemma hasDerivAt_hyp2ToUHP {u : ℝ → Minkowski3} {v : Minkowski3} {s : ℝ}
    (hu : HasDerivAt u v s) (hd : (u s).1 + (u s).2 0 ≠ 0) :
    HasDerivAt (fun r ↦ hyp2ToUHP (u r)) (uhpTangent (u s) v) s := by
  obtain ⟨hu0, hu1, hu2⟩ := hasDerivAt_minkowski3_iff.mp hu
  have hsum : HasDerivAt (fun r ↦ (u r).1 + (u r).2 0) (v.1 + v.2 0) s := hu0.add hu1
  have hre : HasDerivAt (fun r ↦ (hyp2ToUHP (u r)).re) (uhpTangent (u s) v).re s := by
    rw [show (fun r ↦ (hyp2ToUHP (u r)).re) = fun r ↦ (u r).2 1 / ((u r).1 + (u r).2 0) from
      funext fun r ↦ hyp2ToUHP_re (u r), uhpTangent_re]
    exact hu2.div hsum hd
  have him : HasDerivAt (fun r ↦ (hyp2ToUHP (u r)).im) (uhpTangent (u s) v).im s := by
    rw [show (fun r ↦ (hyp2ToUHP (u r)).im) = fun r ↦ ((u r).1 + (u r).2 0)⁻¹ from
      funext fun r ↦ by rw [hyp2ToUHP_im, one_div], uhpTangent_im]
    exact (hsum.inv hd).congr_deriv (by ring)
  exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hre).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s him).mul_const
      Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply,
          Complex.re_add_im])).congr_deriv
            (by simp only [Complex.ofRealCLM_apply, Complex.re_add_im])

private lemma norm_sq_uhpTangent_eq (p : Hyp2) {v : Minkowski3}
    (hpv : TauCeti.lorentzForm (p : Minkowski3) v = 0) :
    ‖uhpTangent (p : Minkowski3) v‖ ^ 2 =
      (hyp2ToUHP (p : Minkowski3)).im ^ 2 * TauCeti.lorentzForm v v := by
  have hd : (p : Minkowski3).1 + (p : Minkowski3).2 0 ≠ 0 := (hyp2_fst_add_snd_zero_pos p).ne'
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  rw [lorentzForm_minkowski3] at hpp hpv ⊢
  rw [show ‖uhpTangent (p : Minkowski3) v‖ ^ 2 =
      (uhpTangent (p : Minkowski3) v).re ^ 2 + (uhpTangent (p : Minkowski3) v).im ^ 2 by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring, uhpTangent_re, uhpTangent_im, hyp2ToUHP_im]
  field_simp [hd]
  set p0 := (p : Minkowski3).1; set p1 := (p : Minkowski3).2 0; set p2 := (p : Minkowski3).2 1
  linear_combination (v.1 + v.2 0) ^ 2 * hpp - 2 * (p0 + p1) * (v.1 + v.2 0) * hpv

/-- Injectivity of the differential `uhpTangent p` restricted to the tangent plane `T_p Hyp2`. -/
lemma uhpTangent_injective_on_tangent (p : Hyp2) {v w : Minkowski3} {c : ℝ}
    (hpv : TauCeti.lorentzForm (p : Minkowski3) v = 0)
    (hpw : TauCeti.lorentzForm (p : Minkowski3) w = 0)
    (heq : uhpTangent (p : Minkowski3) v = c • uhpTangent (p : Minkowski3) w) : v = c • w := by
  set u := v - c • w
  have hpu : TauCeti.lorentzForm (p : Minkowski3) u = 0 := by
    simp only [u, map_sub, map_smul, hpv, hpw, smul_zero, sub_zero]
  have hnorm0 : ‖uhpTangent (p : Minkowski3) u‖ ^ 2 = 0 := by simp [u, uhpTangent_sub_smul, heq]
  rw [norm_sq_uhpTangent_eq p hpu] at hnorm0
  have huu := (mul_eq_zero.mp hnorm0).resolve_left (sq_pos_of_pos (hyp2ToUHP_im_pos p)).ne'
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  rw [lorentzForm_minkowski3] at hpp hpu huu
  set p0 := (p : Minkowski3).1; set p1 := (p : Minkowski3).2 0; set p2 := (p : Minkowski3).2 1
  have hlag : (p0 ^ 2 - 1) * (u.2 0 ^ 2 + u.2 1 ^ 2) =
      (p0 * u.1) ^ 2 + (p1 * u.2 1 - p2 * u.2 0) ^ 2 := by
    linear_combination -(u.2 0 ^ 2 + u.2 1 ^ 2) * hpp +
      (p1 * u.2 0 + p2 * u.2 1 + p0 * u.1) * hpu
  have h0 : (p0 ^ 2 - 1) * (u.2 0 ^ 2 + u.2 1 ^ 2 - u.1 ^ 2) = 0 := by
    rw [show u.2 0 ^ 2 + u.2 1 ^ 2 - u.1 ^ 2 = 0 by linarith, mul_zero]
  have hu0 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg (p1 * u.2 1 - p2 * u.2 0)]
  have hu1 : u.2 0 = 0 := by nlinarith [sq_nonneg (u.2 0), sq_nonneg (u.2 1)]
  have hu2 : u.2 1 = 0 := by nlinarith [sq_nonneg (u.2 0), sq_nonneg (u.2 1)]
  exact sub_eq_zero.mp (minkowski3_ext hu0 hu1 hu2)

/-! ### Part 2: UHP Regularity, Speed, and Geodesic Curvature Identity -/

/-- The upper half-plane image of a `C²` arc-length curve on `Hyp2` is `C²` on `I`. -/
lemma contDiffOn_uhp_of_arcLength {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) : ContDiffOn ℝ 2 (fun s ↦ hyp2ToUHP (X s : Minkowski3)) I := by
  have h0 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.comp_contDiffOn
    hX.contDiffOn
  have h1 := ((EuclideanSpace.proj (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ ℝ _)).contDiff.comp_contDiffOn hX.contDiffOn
  have h2 := ((EuclideanSpace.proj (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ ℝ _)).contDiff.comp_contDiffOn hX.contDiffOn
  exact (((h0.add h1).inv fun s _ ↦ (hyp2_fst_add_snd_zero_pos (X s)).ne').smul
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn h2).add contDiffOn_const)).congr fun s _ ↦ by
      simp [hyp2ToUHP_def, Complex.real_smul, div_eq_inv_mul]; ring

/-- Arc-length parameterization in `Hyp2` gives Euclidean speed `‖z'(s)‖ = z(s).im` in UHP. -/
lemma norm_deriv_uhp_eq_im {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    ‖deriv (fun r ↦ hyp2ToUHP (X r : Minkowski3)) s‖ = (hyp2ToUHP (X s : Minkowski3)).im := by
  rw [(hasDerivAt_hyp2ToUHP (hX.hasDerivAt_val hs) (hyp2_fst_add_snd_zero_pos (X s)).ne').deriv]
  have hsq := norm_sq_uhpTangent_eq (X s) (hX.lorentzForm_self_tangentVec hs)
  rw [hX.lorentzForm_tangentVec_self hs, mul_one] at hsq
  nlinarith [norm_nonneg (uhpTangent (X s : Minkowski3) (tangentVec X s)), hyp2ToUHP_im_pos (X s)]

/-- Exact hyperbolic geodesic curvature identity in the upper half-plane model:
`geodesicCurv X s = angleDeriv (deriv z) s + (deriv z s).re / (z s).im`. -/
theorem geodesicCurv_eq_uhp {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) :
    let z : ℝ → ℂ := fun r ↦ hyp2ToUHP (X r : Minkowski3)
    geodesicCurv X s = TauCeti.angleDeriv (deriv z) s + (deriv z s).re / (z s).im := by
  intro z
  have hdz_ev : deriv z =ᶠ[𝓝 s] fun r ↦ uhpTangent (X r : Minkowski3) (tangentVec X r) :=
    Filter.mem_of_superset (hX.isOpen.mem_nhds hs) fun r hr ↦
      (hasDerivAt_hyp2ToUHP (hX.hasDerivAt_val hr) (hyp2_fst_add_snd_zero_pos (X r)).ne').deriv
  obtain ⟨hx0, hx1, hx2⟩ := hasDerivAt_minkowski3_iff.mp (hX.hasDerivAt_val hs)
  obtain ⟨ht0, ht1, ht2⟩ := hasDerivAt_minkowski3_iff.mp (hX.hasDerivAt_tangentVec hs)
  set p := (X s : Minkowski3); set T := tangentVec X s
  set T' := deriv (tangentVec X) s; set d := p.1 + p.2 0
  have hd_ne : d ≠ 0 := (hyp2_fst_add_snd_zero_pos (X s)).ne'
  have hd_deriv : HasDerivAt (fun r ↦ (X r : Minkowski3).1 + (X r : Minkowski3).2 0)
      (T.1 + T.2 0) s := hx0.add hx1
  have ht_sum : HasDerivAt (fun r ↦ (tangentVec X r).1 + (tangentVec X r).2 0)
      (T'.1 + T'.2 0) s := ht0.add ht1
  have hdd_sq : HasDerivAt (fun r ↦ ((X r : Minkowski3).1 + (X r : Minkowski3).2 0) ^ 2)
      (2 * d * (T.1 + T.2 0)) s :=
    (hd_deriv.pow 2).congr_deriv (by change 2 * d ^ (2 - 1) * (T.1 + T.2 0) = _; ring)
  set a₂ := ((T'.2 1 * d - p.2 1 * (T'.1 + T'.2 0)) * d ^ 2 -
      (T.2 1 * d - p.2 1 * (T.1 + T.2 0)) * (2 * d * (T.1 + T.2 0))) / (d ^ 2) ^ 2
  set b₂ := (-(T'.1 + T'.2 0) * d ^ 2 - -(T.1 + T.2 0) * (2 * d * (T.1 + T.2 0))) / (d ^ 2) ^ 2
  have hre_d : HasDerivAt (fun r ↦ (uhpTangent (X r : Minkowski3) (tangentVec X r)).re) a₂ s := by
    rw [show (fun r ↦ (uhpTangent (X r : Minkowski3) (tangentVec X r)).re) =
        fun r ↦ ((tangentVec X r).2 1 * ((X r : Minkowski3).1 + (X r : Minkowski3).2 0) -
          (X r : Minkowski3).2 1 * ((tangentVec X r).1 + (tangentVec X r).2 0)) /
          ((X r : Minkowski3).1 + (X r : Minkowski3).2 0) ^ 2 from funext fun _ ↦ uhpTangent_re _ _]
    exact (((ht2.mul hd_deriv).sub (hx2.mul ht_sum)).div hdd_sq
      (pow_ne_zero 2 hd_ne)).congr_deriv
      (by dsimp only [a₂, p, T, T', d, Pi.mul_apply, Pi.sub_apply]; ring)
  have him_d : HasDerivAt (fun r ↦ (uhpTangent (X r : Minkowski3) (tangentVec X r)).im) b₂ s := by
    rw [show (fun r ↦ (uhpTangent (X r : Minkowski3) (tangentVec X r)).im) =
        fun r ↦ -((tangentVec X r).1 + (tangentVec X r).2 0) /
          ((X r : Minkowski3).1 + (X r : Minkowski3).2 0) ^ 2 from funext fun _ ↦ uhpTangent_im _ _]
    exact (ht_sum.neg.div hdd_sq (pow_ne_zero 2 hd_ne)).congr_deriv
      (by dsimp only [b₂, p, T, T', d, Pi.neg_apply])
  have hdz2 : HasDerivAt (deriv z) (⟨a₂, b₂⟩ : ℂ) s :=
    (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hre_d).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s him_d).mul_const
        Complex.I)).congr_of_eventuallyEq (hdz_ev.mono fun r hr ↦ by
          simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply,
            Complex.re_add_im, hr])).congr_deriv (Complex.ext (by simp) (by simp))
  rw [TauCeti.angleDeriv_apply, norm_deriv_uhp_eq_im hX hs, hdz2.deriv, hdz_ev.self_of_nhds]
  have hfrenet := frenet_tangent_deriv hX hs
  have hT'_0 : T'.1 = geodesicCurv X s * -(p.2 0 * T.2 1 - p.2 1 * T.2 0) + p.1 := by
    simpa [T', p, T, normalVec_def, lorentzCross_eq_mkMinkowski3] using congrArg Prod.fst hfrenet
  have hT'_1 : T'.2 0 = geodesicCurv X s * (p.2 1 * T.1 - p.1 * T.2 1) + p.2 0 := by
    simpa [T', p, T, normalVec_def, lorentzCross_eq_mkMinkowski3] using
      congrArg (fun v : Minkowski3 ↦ v.2 0) hfrenet
  have hT'_2 : T'.2 1 = geodesicCurv X s * (p.1 * T.2 0 - p.2 0 * T.1) + p.2 1 := by
    simpa [T', p, T, normalVec_def, lorentzCross_eq_mkMinkowski3] using
      congrArg (fun v : Minkowski3 ↦ v.2 1) hfrenet
  have hpT := (lorentzForm_minkowski3 p T).symm.trans (hX.lorentzForm_self_tangentVec hs)
  have hTT := (lorentzForm_minkowski3 T T).symm.trans (hX.lorentzForm_tangentVec_self hs)
  have hconj_im : (starRingEnd ℂ (uhpTangent p T) * (⟨a₂, b₂⟩ : ℂ)).im =
      (uhpTangent p T).re * b₂ - (uhpTangent p T).im * a₂ := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [show (z s).im = 1 / d from hyp2ToUHP_im p, hconj_im, uhpTangent_re, uhpTangent_im]
  dsimp only [a₂, b₂]; rw [hT'_0, hT'_1, hT'_2]; dsimp only [d] at hd_ne ⊢; field_simp [hd_ne]
  linear_combination geodesicCurv X s * (p.1 + p.2 0) ^ 2 * (T.1 + T.2 0) * hpT -
    geodesicCurv X s * (p.1 + p.2 0) ^ 3 * hTT

/-! ### Part 3: Green's Theorem Area Non-Negativity in the Upper Half-Plane -/

/-- `C¹` regularity on an open neighborhood of `[a, b]` implies absolute continuity on `[a, b]`. -/
lemma contDiffOn_ac {γ : ℝ → ℂ} {J : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : IsOpen J) (hsub : Icc a b ⊆ J) (hγ : ContDiffOn ℝ 1 γ J) :
    AbsolutelyContinuousOnInterval γ a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hγ.continuousOn_deriv_of_isOpen hJ le_rfl).mono hsub)
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  exact (show LipschitzOnWith K γ (uIcc a b) from by
    rw [uIcc_of_le hab]
    exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hγ.differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds (hsub hx)))
      (fun x hx ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hC x hx).trans (le_max_left _ _))
      (convex_Icc a b)).absolutelyContinuousOnInterval

/-- If `(γ t).im ≥ c` on `[a, b]`, then `filledHull (γ '' uIcc a b) ⊆ {w : ℂ | c ≤ w.im}`. -/
lemma filledHull_im_ge {γ : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b)
    (hmin : ∀ t ∈ Icc a b, c ≤ (γ t).im) :
    filledHull (γ '' uIcc a b) ⊆ {w : ℂ | c ≤ w.im} := by
  refine (TauCeti.filledHull_subset_closedConvexHull (K := γ '' uIcc a b)
    ⟨γ a, a, left_mem_uIcc, rfl⟩).trans (closedConvexHull_min ?_ ?_
      (isClosed_le continuous_const Complex.continuous_im))
  · rintro _ ⟨t, ht, rfl⟩; rw [uIcc_of_le hab] at ht; exact hmin t ht
  · intro x hx y hy u v hu hv huv
    have hx' : c ≤ x.im := hx; have hy' : c ≤ y.im := hy
    change c ≤ (u • x + v • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have h1 : c = u * c + v * c := by rw [← add_mul, huv, one_mul]
    nlinarith

/-- Hyperbolic area non-negativity via Green's theorem (`P(z) = 1 / z.im`, `Q = 0`):
for a closed simple `C²` curve in the upper half-plane,
`0 ≤ (jordanSign γ₀ 0 L : ℝ) * ∫ t in 0..L, (deriv γ₀ t).re / (γ₀ t).im`. -/
theorem jordanSign_mul_integral_re_deriv_div_im_nonneg {γ₀ : ℝ → ℂ} {J : Set ℝ} {L : ℝ}
    (hL : 0 < L) (hJ : IsOpen J) (hsub : Icc 0 L ⊆ J) (hγ₀ : ContDiffOn ℝ 2 γ₀ J)
    (hclosed : γ₀ 0 = γ₀ L) (hinj : InjOn γ₀ (Ico 0 L))
    (him_pos : ∀ t ∈ Icc 0 L, 0 < (γ₀ t).im) :
    0 ≤ (TauCeti.Contour.jordanSign γ₀ 0 L : ℝ) *
      ∫ t in (0 : ℝ)..L, (deriv γ₀ t).re / (γ₀ t).im := by
  have hac := contDiffOn_ac hL.le hJ hsub (hγ₀.of_le (by norm_num))
  let U : Set ℂ := {w : ℂ | 0 < w.im}; let C : Set ℂ := γ₀ '' uIcc 0 L
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hC_compact : IsCompact C := isCompact_uIcc.image_of_continuousOn hac.continuousOn
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hw₀_min⟩ :=
    hC_compact.exists_isMinOn ⟨γ₀ 0, 0, left_mem_uIcc, rfl⟩ Complex.continuous_im.continuousOn
  rw [uIcc_of_le hL.le] at ht₀
  have hfill_sub : filledHull C ⊆ U :=
    (filledHull_im_ge hL.le fun t ht ↦
      hw₀_min ⟨t, uIcc_of_le hL.le ▸ ht, rfl⟩).trans fun _ hw ↦ (him_pos t₀ ht₀).trans_le hw
  let P : ℂ → ℝ := fun w ↦ (w.im)⁻¹; let Q : ℂ → ℝ := fun _ ↦ 0
  have hP_cd : ContDiffOn ℝ 1 P U := Complex.imCLM.contDiff.contDiffOn.inv fun _ hw ↦ ne_of_gt hw
  obtain ⟨_, _, hgreen⟩ :=
    TauCeti.Green.green_ac_jordan hL hac hclosed hinj hU_open hfill_sub hP_cd contDiffOn_const
  rw [show (∫ t in (0 : ℝ)..L, (deriv γ₀ t).re / (γ₀ t).im) =
      ∫ t in (0 : ℝ)..L, TauCeti.Green.circulationFun P Q γ₀ t from
    intervalIntegral.integral_congr fun _ _ ↦ by
      simp [TauCeti.Green.circulationFun, P, Q, div_eq_inv_mul], hgreen]
  set σ : ℝ := (TauCeti.Contour.jordanSign γ₀ 0 L : ℝ)
  have hσ_sq : σ * σ = 1 := by
    rcases hac.jordanSign_eq_one_or_neg_one hL hclosed hinj with h | h <;> simp [σ, h]
  rw [← mul_assoc, hσ_sq, one_mul]
  refine setIntegral_nonneg
    (IsClosed.isOpen_filledHull_sdiff hC_compact.isClosed).measurableSet fun z hz ↦ ?_
  rw [TauCeti.Green.curl_eq_deriv_slices
    ((hP_cd.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds (hfill_sub hz.1)))
    (differentiableAt_const 0)]
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) z.re - deriv (fun y : ℝ ↦ y⁻¹) z.im ≥ 0
  simp [inv_nonneg.mpr (sq_nonneg z.im)]

/-! ### Part 4: Complex Lifting, Angular Velocity Scaling, and Bisector Helpers -/

/-- Derivative of a shifted `C¹` curve `x ↦ f (x + d)` on an open interval `J`. -/
lemma deriv_comp_add_const {f : ℝ → ℂ} {J : Set ℝ} {d s : ℝ}
    (hJ : IsOpen J) (hf : ContDiffOn ℝ 1 f J) (hs : s + d ∈ J) :
    deriv (fun x ↦ f (x + d)) s = deriv f (s + d) := by
  have hc := ((hf.differentiableOn one_ne_zero).differentiableAt
    (hJ.mem_nhds hs)).hasDerivAt.scomp s ((hasDerivAt_id' s).add_const d)
  rw [one_smul] at hc; exact hc.deriv

/-- Rotation/scaling invariance of instantaneous angular velocity `TauCeti.angleDeriv`. -/
lemma angleDeriv_const_mul {u : ℂ} (hu : u ≠ 0) (w : ℝ → ℂ) (t : ℝ) :
    TauCeti.angleDeriv (fun r ↦ u * w r) t = TauCeti.angleDeriv w t := by
  have hd : deriv (fun r ↦ u * w r) t = u * deriv w t := by
    by_cases hdw : DifferentiableAt ℝ w t
    · exact ((ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt.comp_hasDerivAt t hdw.hasDerivAt).deriv
    · rw [deriv_zero_of_not_differentiableAt hdw, mul_zero]
      exact deriv_zero_of_not_differentiableAt fun hdu ↦
        hdw ((funext fun r ↦ by simp [hu] : w = fun r ↦ u⁻¹ * (u * w r)) ▸ hdu.const_mul u⁻¹)
  rw [TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply, hd, map_mul, norm_mul, mul_pow]
  have hu_sq : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [show (starRingEnd ℂ u * starRingEnd ℂ (w t) * (u * deriv w t)).im =
      ‖u‖ ^ 2 * (starRingEnd ℂ (w t) * deriv w t).im by
    rw [show starRingEnd ℂ u * starRingEnd ℂ (w t) * (u * deriv w t) =
        (starRingEnd ℂ u * u) * (starRingEnd ℂ (w t) * deriv w t) by ring,
      hu_sq, Complex.im_ofReal_mul]]
  by_cases hw : w t = 0
  · simp [hw]
  · field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)]

/-- Orientation-preserving scaling/rotation invariance of `TauCeti.Contour.jordanSign`. -/
lemma jordanSign_const_mul {u : ℂ} (hu : u ≠ 0) (γ : ℝ → ℂ) (a b : ℝ) :
    TauCeti.Contour.jordanSign (fun r ↦ u * γ r) a b = TauCeti.Contour.jordanSign γ a b := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u hu
  have himg : (fun r ↦ u * γ r) '' uIcc a b = e '' (γ '' uIcc a b) := by
    ext w; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨γ t, ⟨t, ht, rfl⟩, h⟩, fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h⟩⟩
  have hinside : filledHull ((fun r ↦ u * γ r) '' uIcc a b) \ ((fun r ↦ u * γ r) '' uIcc a b) =
      e '' (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by
    rw [himg, ← TauCeti.image_filledHull_homeomorph e (γ '' uIcc a b),
      ← Set.image_sdiff e.injective]
  have hP (c : ℂ) :
      ((filledHull ((fun r ↦ u * γ r) '' uIcc a b) \ ((fun r ↦ u * γ r) '' uIcc a b)).Nonempty ∧
          ∀ w ∈ filledHull ((fun r ↦ u * γ r) '' uIcc a b) \ ((fun r ↦ u * γ r) '' uIcc a b),
            TauCeti.Contour.windingNumber (fun r ↦ u * γ r) a b w = c) ↔
        ((filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).Nonempty ∧
          ∀ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
            TauCeti.Contour.windingNumber γ a b z = c) := by
    rw [hinside]
    refine and_congr Set.image_nonempty ⟨fun h z hz ↦ ?_, fun h _ ⟨z, hz, hw⟩ ↦ ?_⟩
    · simpa [e, TauCeti.Contour.windingNumber_const_mul hu] using h (e z) ⟨z, hz, rfl⟩
    · rw [← hw]; simpa [e, TauCeti.Contour.windingNumber_const_mul hu] using h z hz
  have hite : ∀ {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a b c d : ℤ},
      (p ↔ q) → a = c → b = d → @ite ℤ p dp a b = @ite ℤ q dq c d := by
    intro _ _ dp dq _ _ _ _ _ _ _; cases dp <;> cases dq <;> simp_all
  rw [TauCeti.Contour.jordanSign_def, TauCeti.Contour.jordanSign_def]
  exact hite (hP 1) rfl (hite (hP (-1)) rfl rfl)

lemma exp_I_im_eq_sin (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

lemma exp_I_re_eq_cos (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- Continuous real function starting at `0` with `0 ≤ sin (f t)` stays in `[0, π]`. -/
lemma mem_Icc_zero_pi_of_sin_nonneg' {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 = 0)
    (hsin : ∀ t ∈ Icc 0 T, 0 ≤ Real.sin (f t)) :
    ∀ t ∈ Icc 0 T, f t ∈ Icc 0 Real.pi := fun t ht ↦ by
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · push Not at hlt; set y := max (f t) (-Real.pi / 2)
    have hy : y < 0 := max_lt hlt (by linarith [Real.pi_pos])
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2))
      ⟨le_max_left _ _, by linarith⟩
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -y)
      (by linarith [Real.pi_pos, le_max_right (f t) (-Real.pi / 2)])
    rw [Real.sin_neg] at hpos; linarith [hfc ▸ hsin c ⟨hc.1, hc.2.trans ht.2⟩]
  · push Not at hgt; set y := min (f t) (3 * Real.pi / 2)
    have hy : Real.pi < y := lt_min hgt (by linarith [Real.pi_pos])
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2))
      ⟨by linarith [Real.pi_pos], min_le_left _ _⟩
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < y - Real.pi)
      (by linarith [Real.pi_pos, min_le_right (f t) (3 * Real.pi / 2)])
    have hsh : Real.sin y = -Real.sin (y - Real.pi) := by
      rw [← Real.sin_add_pi (y - Real.pi), sub_add_cancel]
    linarith [hfc ▸ hsin c ⟨hc.1, hc.2.trans ht.2⟩]

/-- Continuous real function starting at `0` with `exp (I * f t) = 1` vanishes on `[0, T]`. -/
lemma eq_zero_of_exp_I_eq_one {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 = 0)
    (h1 : ∀ t ∈ Icc 0 T, Complex.exp (Complex.I * (f t : ℂ)) = 1) :
    ∀ t ∈ Icc 0 T, f t = 0 := fun t ht ↦ by
  have hmem := mem_Icc_zero_pi_of_sin_nonneg' hf hf0 (fun s hs ↦ by
    have him := congrArg Complex.im (h1 s hs); rw [exp_I_im_eq_sin] at him; simp at him; linarith)
    t ht
  have hre := congrArg Complex.re (h1 t ht); rw [exp_I_re_eq_cos] at hre
  exact Real.injOn_cos hmem ⟨le_rfl, Real.pi_pos.le⟩ (by simpa using hre)

/-- Continuous angle lift `α : [0, 1]² → ℝ` for any continuous unit-circle map
satisfying `g (0, 0) = 1`. -/
lemma exists_angleLift_rect {g : ℝ × ℝ → ℂ}
    (hg_cont : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1))
    (hg_unit : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖g p‖ = 1) (hg0 : g (0, 0) = 1) :
    ∃ α : ℝ × ℝ → ℝ, ContinuousOn α (Icc 0 1 ×ˢ Icc 0 1) ∧ α (0, 0) = 0 ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Complex.exp (Complex.I * (α p : ℂ)) = g p := by
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNr : (0 : ℝ) < N := (div_pos zero_lt_one hδ).trans hN
  have hN_inv : 1 / (N : ℝ) < δ := by rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hδ] at hN; linarith
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun k p ↦ (((k : ℝ) / N) * p.1, ((k : ℝ) / N) * p.2)
  have hstep_mem : ∀ k ≤ N, ∀ p ∈ R, step k p ∈ R := fun k hk p hp ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hNr.le
    have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hk)
    exact ⟨⟨mul_nonneg hk0 hp.1.1, (mul_le_of_le_one_left hp.1.1 hk1).trans hp.1.2⟩,
      ⟨mul_nonneg hk0 hp.2.1, (mul_le_of_le_one_left hp.2.1 hk1).trans hp.2.2⟩⟩
  let ratio : ℕ → ℝ × ℝ → ℂ := fun k p ↦ starRingEnd ℂ (g (step k p)) * g (step (k + 1) p)
  have hratio_slit : ∀ k < N, ∀ p ∈ R, ratio k p ∈ Complex.slitPlane := fun k hk p hp ↦ by
    have hd1 : ∀ x ∈ Icc (0 : ℝ) 1, |((k + 1 : ℕ) : ℝ) / N * x - (k : ℝ) / N * x| ≤ 1 / N :=
      fun x hx ↦ by
        rw [show ((k + 1 : ℕ) : ℝ) / N * x - (k : ℝ) / N * x = x / N by
          push_cast; field_simp [hNr.ne']; ring, abs_of_nonneg (div_nonneg hx.1 hNr.le)]
        exact div_le_div_of_nonneg_right hx.2 hNr.le
    have hunit := hg_unit _ (hstep_mem k hk.le p hp)
    have hconj : starRingEnd ℂ (g (step k p)) * g (step k p) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
    have hnorm_sub : ‖ratio k p - 1‖ < 1 := by
      rw [show ratio k p - 1 = starRingEnd ℂ (g (step k p)) * (g (step (k + 1) p) - g (step k p))
        by dsimp only [ratio]; rw [mul_sub, hconj], norm_mul, RCLike.norm_conj, hunit, one_mul,
        ← dist_eq_norm]
      exact hδ_uc _ (hstep_mem (k + 1) hk p hp) _ (hstep_mem k hk.le p hp)
        (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact (max_le (hd1 p.1 hp.1) (hd1 p.2 hp.2)).trans_lt hN_inv)
    have h1 := (Complex.abs_re_le_norm (ratio k p - 1)).trans_lt hnorm_sub
    simp only [Complex.sub_re, Complex.one_re] at h1
    exact Or.inl (by linarith [(abs_lt.mp h1).1])
  refine ⟨fun p ↦ ∑ k ∈ Finset.range N, Complex.arg (ratio k p), ?_,
    Finset.sum_eq_zero fun k _ ↦ by simp [ratio, step, hg0], fun p hp ↦ ?_⟩
  · have hsum : ∀ m ≤ N,
        ContinuousOn (fun p ↦ ∑ k ∈ Finset.range m, Complex.arg (ratio k p)) R := fun m hm ↦ by
      induction m with
      | zero => simpa using continuousOn_const (c := (0 : ℝ)) (s := R)
      | succ m ih =>
        have hsc (n : ℕ) : Continuous (step n) := by fun_prop
        have hrc : ContinuousOn (ratio m) R :=
          (Complex.continuous_conj.comp_continuousOn (hg_cont.comp (hsc m).continuousOn
            fun p hp ↦ hstep_mem m (Nat.le_of_succ_le hm) p hp)).mul
            (hg_cont.comp (hsc (m + 1)).continuousOn fun p hp ↦ hstep_mem (m + 1) hm p hp)
        rw [show (fun p ↦ ∑ k ∈ Finset.range (m + 1), Complex.arg (ratio k p)) =
            fun p ↦ (∑ k ∈ Finset.range m, Complex.arg (ratio k p)) + Complex.arg (ratio m p) from
          funext fun p ↦ Finset.sum_range_succ _ m]
        exact (ih (Nat.le_of_succ_le hm)).add fun p hp ↦
          (Complex.continuousAt_arg (hratio_slit m hm p hp)).comp_continuousWithinAt (hrc p hp)
    exact hsum N le_rfl
  · have hprod : Complex.exp (Complex.I * ((∑ k ∈ Finset.range N, Complex.arg (ratio k p) : ℝ) : ℂ))
        = ∏ k ∈ Finset.range N, ratio k p := by
      push_cast; rw [Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkN := Finset.mem_range.mp hk
      have h := Complex.norm_mul_exp_arg_mul_I (ratio k p)
      have hu : ‖ratio k p‖ = 1 := by
        simp only [ratio, norm_mul, RCLike.norm_conj, hg_unit _ (hstep_mem k hkN.le p hp),
          hg_unit _ (hstep_mem (k + 1) hkN p hp), mul_one]
      rw [hu, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
    have htel : ∀ m ≤ N,
        (∏ k ∈ Finset.range m, ratio k p) = starRingEnd ℂ (g (0, 0)) * g (step m p) := fun m hm ↦ by
      induction m with
      | zero => simp [step, hg0]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
        have hcm : g (step m p) * starRingEnd ℂ (g (step m p)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hg_unit _ (hstep_mem m (Nat.le_of_succ_le hm) p hp)]; norm_num
        dsimp only [ratio]; linear_combination starRingEnd ℂ (g (0, 0)) * g (step (m + 1) p) * hcm
    rw [hprod, htel N le_rfl, show step N p = p by ext <;> simp [step, div_self hNr.ne'],
      hg0, map_one, one_mul]

/-- If `cos (f u - θ₀) ≥ δ₀ > 0` along `[a, b]`, then `|f b - f a| ≤ π - 2 arcsin δ₀`. -/
lemma abs_sub_le_of_cos_ge {f : ℝ → ℝ} {a b θ₀ δ₀ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1)
    (hcos : ∀ u ∈ Icc a b, δ₀ ≤ Real.cos (f u - θ₀)) :
    |f b - f a| ≤ Real.pi - 2 * Real.arcsin δ₀ := by
  let k : ℤ := round ((f a - θ₀) / (2 * Real.pi)); let s : ℝ := (k : ℝ) * (2 * Real.pi)
  have hdiff_bd : |f a - θ₀ - s| ≤ Real.pi := by
    rw [show f a - θ₀ - s = ((f a - θ₀) / (2 * Real.pi) - (k : ℝ)) * (2 * Real.pi) by
      dsimp only [s]; field_simp [Real.two_pi_pos.ne'], abs_mul, abs_of_pos Real.two_pi_pos]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round ((f a - θ₀) / (2 * Real.pi)))
      Real.two_pi_pos.le, Real.two_pi_pos]
  let α : ℝ := Real.arccos δ₀; let g : ℝ → ℝ := fun u ↦ |f u - θ₀ - s|
  have hα_nonneg : 0 ≤ α := Real.arccos_nonneg _
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hδ₀
  have hcos_α : Real.cos α = δ₀ := Real.cos_arccos (by linarith) hδ₁
  have hg_cos : ∀ u ∈ Icc a b, δ₀ ≤ Real.cos (g u) := fun u hu ↦ by
    dsimp only [g]; rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi (f u - θ₀) k]; exact hcos u hu
  have hg_a : g a ≤ α := by_contra fun hlt ↦ by
    push Not at hlt
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hα_nonneg hdiff_bd hlt,
      hg_cos a (left_mem_Icc.mpr hab)]
  have h_in_band : ∀ u ∈ Icc a b, g u ≤ α := fun u hu ↦ by_contra fun hu_gt ↦ by
    push Not at hu_gt; let M : ℝ := min (g u) ((α + Real.pi) / 2)
    have hM_gt : α < M := lt_min hu_gt (by linarith [Real.pi_pos, hα_lt])
    have hM_le : M ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos, hα_lt])
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hu.1
      (((hf.sub continuousOn_const).sub continuousOn_const).abs.mono (Icc_subset_Icc le_rfl hu.2))
      ⟨hg_a.trans hM_gt.le, min_le_left _ _⟩
    have h1 : Real.cos (g c) < δ₀ := by
      rw [show g c = M from hgc, ← hcos_α]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hα_nonneg hM_le hM_gt
    linarith [hg_cos c ⟨hc.1, hc.2.trans hu.2⟩]
  have hfb := h_in_band b (right_mem_Icc.mpr hab)
  have hsub_le : |f b - f a| ≤ 2 * α := by
    rw [show f b - f a = (f b - θ₀ - s) - (f a - θ₀ - s) by ring]
    exact (abs_sub _ _).trans (by linarith [hfb, hg_a])
  linarith [Real.arccos_eq_pi_div_two_sub_arcsin δ₀]

/-- Normalization of a nonzero complex vector has unit norm. -/
lemma unit_smul_norm {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Lipschitz-type bound on normalized unit vectors `‖w‖⁻¹ • w - ‖v‖⁻¹ • v`. -/
lemma unit_smul_sub_le {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖(‖w‖⁻¹ : ℝ) • w - (‖v‖⁻¹ : ℝ) • v‖ ≤ 2 * ‖w - v‖ / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [show (‖w‖⁻¹ : ℝ) • w - (‖v‖⁻¹ : ℝ) • v =
      (‖v‖⁻¹ : ℝ) • (w - v) + ((‖v‖ - ‖w‖) / (‖v‖ * ‖w‖) : ℝ) • w by
    simp only [Complex.real_smul]; push_cast; field_simp [hv_pos.ne', hw_pos.ne']; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (inv_pos.mpr hv_pos), abs_of_pos (mul_pos hv_pos hw_pos)]
  have hrev : |‖v‖ - ‖w‖| ≤ ‖w - v‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  have h2 : |‖v‖ - ‖w‖| / (‖v‖ * ‖w‖) * ‖w‖ ≤ ‖w - v‖ / ‖v‖ := by
    rw [show |‖v‖ - ‖w‖| / (‖v‖ * ‖w‖) * ‖w‖ = |‖v‖ - ‖w‖| / ‖v‖ by
      field_simp [hv_pos.ne', hw_pos.ne']]
    exact div_le_div_of_nonneg_right hrev hv_pos.le
  linarith [show ‖v‖⁻¹ * ‖w - v‖ + ‖w - v‖ / ‖v‖ = 2 * ‖w - v‖ / ‖v‖ by ring]

/-- Unit angle bisector `b` having equal strictly positive inner product with non-anti-parallel
nonzero vectors `v₁, v₂ ∈ ℂ`. -/
lemma bisector_exists {v₁ v₂ : ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hcorner : ∀ c : ℝ, c ≤ 0 → v₂ ≠ c • v₁) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ 0 < (starRingEnd ℂ b * ((‖v₁‖⁻¹ : ℝ) • v₁)).re ∧
      (starRingEnd ℂ b * ((‖v₁‖⁻¹ : ℝ) • v₁)).re ≤ 1 ∧
      (starRingEnd ℂ b * ((‖v₂‖⁻¹ : ℝ) • v₂)).re =
        (starRingEnd ℂ b * ((‖v₁‖⁻¹ : ℝ) • v₁)).re := by
  let e₁ : ℂ := (‖v₁‖⁻¹ : ℝ) • v₁; let e₂ : ℂ := (‖v₂‖⁻¹ : ℝ) • v₂
  have he₁ : ‖e₁‖ = 1 := unit_smul_norm hv₁; have he₂ : ‖e₂‖ = 1 := unit_smul_norm hv₂
  have hb_ne : e₁ + e₂ ≠ 0 := fun h0 ↦ hcorner (-‖v₂‖ / ‖v₁‖)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (norm_nonneg _)) (by
      have h2 := congrArg (fun z : ℂ ↦ (‖v₂‖ : ℝ) • z) (eq_neg_of_add_eq_zero_right h0)
      dsimp only [e₁, e₂] at h2
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv₂), one_smul, smul_neg, smul_smul,
        ← neg_smul] at h2
      simpa [div_eq_mul_inv, neg_mul] using h2)
  let b : ℂ := (‖e₁ + e₂‖⁻¹ : ℝ) • (e₁ + e₂); have hb_norm : ‖b‖ = 1 := unit_smul_norm hb_ne
  have he1sq : (starRingEnd ℂ e₁ * e₁).re = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he₁]; simp
  have he2sq : (starRingEnd ℂ e₂ * e₂).re = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he₂]; simp
  have h12 : (starRingEnd ℂ (e₁ + e₂) * e₂).re = (starRingEnd ℂ (e₁ + e₂) * e₁).re := by
    have hs : (starRingEnd ℂ e₂ * e₁).re = (starRingEnd ℂ e₁ * e₂).re := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp only [map_add, add_mul, Complex.add_re, he1sq, he2sq, hs]; ring
  have hsum_pos : 0 < (starRingEnd ℂ (e₁ + e₂) * e₁).re := by
    have hsq : (starRingEnd ℂ (e₁ + e₂) * (e₁ + e₂)).re = ‖e₁ + e₂‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [mul_add, Complex.add_re, h12] at hsq
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hb_ne)]
  refine ⟨b, hb_norm, ?_, ?_, ?_⟩
  · simp only [b, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hb_ne)) hsum_pos
  · exact (abs_le.mp ((Complex.abs_re_le_norm (starRingEnd ℂ b * e₁)).trans_eq
      (by rw [norm_mul, RCLike.norm_conj, hb_norm, he₁, mul_one]))).2
  · change (starRingEnd ℂ b * e₂).re = (starRingEnd ℂ b * e₁).re
    simp only [b, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.re_ofReal_mul, h12]

end

end Papers.arxiv_2101_07916
