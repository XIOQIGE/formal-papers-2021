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

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.RadonTransform.BesselZero
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.IntegerOrder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2D Cylinder Helmholtz Scattering in Standard Coordinates

Formalization of two-dimensional cylindrical wave modes and sound-soft circular cylinder scattering
in standard polar coordinates from Anıl Zenginoğlu, *A Null Infinity Layer for Wave Scattering*
(`arXiv:2111.14217`, `helmholtz.tex`, lines 371–381 and 400–418),
verified under standard Lean axioms.

## Main declarations

* `polarPoint2D`, `polarHelmholtz2DOp`, `scaledHankelH1`: planar polar coordinates, 2D polar
  Helmholtz operator, exponentially scaled Hankel function (`exists_norm_scaledHankelH1_sub_le`,
  `tendsto_sqrt_mul_scaledHankelH1`), single-mode PDE (`polarHelmholtz2DOp_hankelMode`), and
  single-mode 2D Sommerfeld limit (`tendsto_sqrt_mul_sommerfeld_hankelMode`).
* `incidentPlaneWave2D`: horizontal plane wave $e^{i k r \cos\theta}$
  (`incidentPlaneWave2D_eq_cartesian`, `polarHelmholtz2DOp_incidentPlaneWave2D`) and failure of
  the 2D Sommerfeld condition along $\theta = \pi$
  (`norm_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi`,
  `tendsto_norm_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi`,
  `not_tendsto_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi`).
* `cylinderCoeff`, `cylinderScattered`, `cylinderFarField`: sound-soft cylinder modal coefficients
  (`cylinderCoeff_eq_fourierIntegral`, `cylinderCoeff_neg`, `cylinderCoeff_mul_hankelH1Int_neg`,
  `erratum_cylinderCoeff_index_counterexample`), series convergence (`summable_cylinderScattered`,
  `summable_scaledCylinderSeries`, `summable_cylinderFarField`), Dirichlet boundary condition
  (`cylinderScattered_at_boundary`), exterior 2D polar Helmholtz PDE
  (`polarHelmholtz2DOp_cylinderScattered`), 2D Sommerfeld radiation condition
  (`tendsto_sqrt_mul_sommerfeld_cylinderScattered`), and scaled far-field limit
  (`cylinderScattered_eq_scaledSeries`, `tendsto_sqrt_mul_scaledCylinderSeries`).

## Source correspondence

* `helmholtz.tex`, Subsection 5.1.1 (lines 371–381,
  `\eqref{eq:hankel_soln}`) and Subsection 5.1.2 (lines 400–418, `\eqref{eq:dirichlet}`, Fourier
  expansion for $c_m$, and standard-coordinate scattered series).

## Formalization Notes

* `helmholtz.tex`, line 411: the closed-form modal scattering coefficient prints a mismatched
  denominator index $- i^m J_m(k R_0) / H_j^{(1)}(k R_0)$ instead of
  $- i^m J_m(k R_0) / H_m^{(1)}(k R_0)$ (`cylinderCoeff`). Formalized and refuted at $k = 1$,
  $R_0 = 1$, $m = 0$, $j = 1$ in `erratum_cylinderCoeff_index_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff

/-! ### Polar Coordinates, Polar Helmholtz Operator, and Scaled Hankel Modes -/

/-- Planar point `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)` for polar `(r, θ)`. -/
def polarPoint2D (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]

theorem polarPoint2D_def (r θ : ℝ) :
    polarPoint2D r θ = !₂[r * Real.cos θ, r * Real.sin θ] := by rfl

@[simp] theorem polarPoint2D_zero (r θ : ℝ) : polarPoint2D r θ 0 = r * Real.cos θ := by
  simp [polarPoint2D]

@[simp] theorem polarPoint2D_one (r θ : ℝ) : polarPoint2D r θ 1 = r * Real.sin θ := by
  simp [polarPoint2D]

@[simp] theorem polarPoint2D_zero_radius (θ : ℝ) : polarPoint2D 0 θ = 0 := by
  ext i; fin_cases i <;> simp [polarPoint2D]

@[simp] theorem norm_polarPoint2D_eq_abs (r θ : ℝ) : ‖polarPoint2D r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, polarPoint2D_zero, polarPoint2D_one, Real.norm_eq_abs,
    sq_abs]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

/-- For `0 ≤ r`, the Euclidean norm of `polarPoint2D r θ` equals `r`. -/
theorem norm_polarPoint2D {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint2D r θ‖ = r := by
  rw [norm_polarPoint2D_eq_abs, abs_of_nonneg hr]

/-- Two-dimensional Helmholtz differential operator in polar coordinates `(r, θ)`. -/
def polarHelmholtz2DOp (k : ℝ) (U : ℝ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  deriv (deriv (fun t ↦ U t θ)) r + (1 / (r : ℂ)) * deriv (fun t ↦ U t θ) r +
    (1 / (r : ℂ) ^ 2) * deriv (deriv (fun φ ↦ U r φ)) θ + (k : ℂ) ^ 2 * U r θ

theorem polarHelmholtz2DOp_def (k : ℝ) (U : ℝ → ℝ → ℂ) (r θ : ℝ) :
    polarHelmholtz2DOp k U r θ =
      deriv (deriv (fun t ↦ U t θ)) r + (1 / (r : ℂ)) * deriv (fun t ↦ U t θ) r +
        (1 / (r : ℂ) ^ 2) * deriv (deriv (fun φ ↦ U r φ)) θ + (k : ℂ) ^ 2 * U r θ := by rfl

@[simp] theorem polarHelmholtz2DOp_zero_fun (k r θ : ℝ) :
    polarHelmholtz2DOp k (fun _ _ ↦ 0) r θ = 0 := by simp [polarHelmholtz2DOp]

/-- Exponentially scaled outgoing Hankel function `H̄_m^{(1)}(z) = exp(-i z) H_m^{(1)}(z)`. -/
def scaledHankelH1 (m : ℤ) (z : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (z : ℂ)) * Complex.hankelH1Int m z

theorem scaledHankelH1_def (m : ℤ) (z : ℝ) :
    scaledHankelH1 m z = Complex.exp (-Complex.I * (z : ℂ)) * Complex.hankelH1Int m z := by rfl

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private lemma norm_exp_neg_I_mul_real (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-x)

@[simp] theorem exp_I_mul_scaledHankelH1 (m : ℤ) (z : ℝ) :
    Complex.exp (Complex.I * (z : ℂ)) * scaledHankelH1 m z = Complex.hankelH1Int m z := by
  rw [scaledHankelH1, ← mul_assoc, ← Complex.exp_add,
    show Complex.I * (z : ℂ) + -Complex.I * (z : ℂ) = 0 by ring, Complex.exp_zero, one_mul]

@[simp] theorem scaledHankelH1_neg_int (m : ℤ) (z : ℝ) :
    scaledHankelH1 (-m) z = (-1 : ℂ) ^ m * scaledHankelH1 m z := by
  rw [scaledHankelH1, Complex.hankelH1Int_neg_int, scaledHankelH1, mul_left_comm]

@[simp] theorem norm_scaledHankelH1 (m : ℤ) (z : ℝ) :
    ‖scaledHankelH1 m z‖ = ‖Complex.hankelH1Int m z‖ := by
  rw [scaledHankelH1, norm_mul, norm_exp_neg_I_mul_real, one_mul]

theorem scaledHankelH1_ne_zero (m : ℤ) {z : ℝ} (hz : 0 < z) : scaledHankelH1 m z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.hankelH1Int_ne_zero m hz)

/-- Large-argument `O(z^{-3/2})` asymptotic error bound for `scaledHankelH1 m z` on `1 ≤ z`. -/
theorem exists_norm_scaledHankelH1_sub_le (m : ℤ) :
    ∃ C ≥ 0, ∀ z : ℝ, 1 ≤ z →
      ‖scaledHankelH1 m z -
        (Real.sqrt (2 / (Real.pi * z)) : ℂ) *
          Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ))‖ ≤
        C * z ^ (-(3 / 2 : ℝ)) :=
  Complex.exists_norm_exp_neg_I_mul_hankelH1Int_sub_le m

private lemma tendsto_zero_of_sqrt_mul_rpow_bound {f : ℝ → ℂ} {k : ℝ} (C : ℝ) (hk : 0 < k)
    (hbd : ∀ r : ℝ, 1 / k ≤ r → ‖f r‖ ≤ Real.sqrt r * (C * (k * r) ^ (-(3 / 2 : ℝ)))) :
    Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (((tendsto_rpow_neg_atTop one_pos).const_mul (C * k ^ (-(3 / 2 : ℝ)))).trans_eq (by simp))
  filter_upwards [Filter.eventually_ge_atTop (1 / k)] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos one_pos hk) hr
  refine (hbd r hr).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hk.le hr_pos.le,
    show r ^ (1 / 2 : ℝ) * (C * (k ^ (-(3 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)))) =
      C * k ^ (-(3 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) by ring,
    ← Real.rpow_add hr_pos]; norm_num

/-- Scaled far-field limit of a single Hankel mode as `r → ∞`. -/
theorem tendsto_sqrt_mul_scaledHankelH1 {k : ℝ} (hk : 0 < k) (m : ℤ) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt r : ℂ) * scaledHankelH1 m (k * r)) atTop
      (𝓝 ((Real.sqrt (2 / (Real.pi * k)) : ℂ) *
        Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)))) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_scaledHankelH1_sub_le m
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_sqrt_mul_rpow_bound C hk fun r hr ↦ ?_
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos one_pos hk) hr
  have hkr_one : 1 ≤ k * r := by
    calc (1 : ℝ) = k * (1 / k) := by field_simp [hk.ne']
      _ ≤ k * r := mul_le_mul_of_nonneg_left hr hk.le
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt (2 / (Real.pi * (k * r))) : ℂ) =
      (Real.sqrt (2 / (Real.pi * k)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hr_pos.le]
    congr 2; field_simp [hk.ne', hr_pos.ne', Real.pi_ne_zero]
  rw [← hsq, mul_assoc (Real.sqrt r : ℂ), ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  exact mul_le_mul_of_nonneg_left (hbd (k * r) hkr_one) (Real.sqrt_nonneg r)

private lemma hasDerivAt_cexp_I_mul_real (α : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := by
  simpa [mul_comm] using
    ((Complex.hasDerivAt_exp (α * (t : ℂ))).comp (t : ℂ) (hasDerivAt_const_mul α)).comp_ofReal

private lemma hasDerivAt_hankelH1Int_deriv (m : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (Complex.hankelH1Int m)) (deriv (deriv (Complex.hankelH1Int m)) x) x := by
  have heq : deriv (Complex.hankelH1Int m) =ᶠ[𝓝 x] fun y : ℝ ↦
      -Complex.hankelH1Int (m + 1) y + ((m : ℂ) / (y : ℂ)) * Complex.hankelH1Int m y := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx] with y hy using Complex.deriv_hankelH1Int m hy
  have h2 : DifferentiableAt ℝ (fun y : ℝ ↦ (m : ℂ) / (y : ℂ)) x := by
    simpa [div_eq_mul_inv] using
      (Complex.ofRealCLM.differentiableAt.inv (Complex.ofReal_ne_zero.mpr hx.ne')).const_mul
        (m : ℂ)
  exact (((Complex.hasDerivAt_hankelH1Int (m + 1) hx).differentiableAt.neg.add
    (h2.mul (Complex.hasDerivAt_hankelH1Int m hx).differentiableAt)).congr_of_eventuallyEq
      heq).hasDerivAt

private lemma hasDerivAt_hankelH1Int_mul_radius (m : ℤ) {k r : ℝ} (hkr : 0 < k * r) :
    HasDerivAt (fun t : ℝ ↦ Complex.hankelH1Int m (k * t))
      ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * r)) r := by
  have h2 : HasDerivAt (fun t : ℝ ↦ k * t) k r := by simpa using (hasDerivAt_id r).const_mul k
  simpa [Function.comp_def, Complex.real_smul] using
    (Complex.hasDerivAt_hankelH1Int m hkr).differentiableAt.hasDerivAt.scomp r h2

private lemma hasDerivAt_deriv_hankelH1Int_mul_radius (m : ℤ) {k r : ℝ} (hkr : 0 < k * r) :
    HasDerivAt (fun t : ℝ ↦ (k : ℂ) * deriv (Complex.hankelH1Int m) (k * t))
      ((k : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * r)) r := by
  have h2 : HasDerivAt (fun t : ℝ ↦ k * t) k r := by simpa using (hasDerivAt_id r).const_mul k
  have h3 : HasDerivAt (fun t : ℝ ↦ deriv (Complex.hankelH1Int m) (k * t))
      ((k : ℂ) * deriv (deriv (Complex.hankelH1Int m)) (k * r)) r := by
    simpa [Function.comp_def, Complex.real_smul] using
      (hasDerivAt_hankelH1Int_deriv m hkr).scomp r h2
  simpa [sq, mul_assoc] using h3.const_mul (k : ℂ)

private lemma hankel_bessel_mode_cancel {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (m : ℤ) (w E : ℂ) :
    w * ((k : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * r)) * E +
      1 / (r : ℂ) * (w * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * r)) * E) +
      1 / (r : ℂ) ^ 2 * (-(m : ℂ) ^ 2 * (w * Complex.hankelH1Int m (k * r)) * E) +
      (k : ℂ) ^ 2 * (w * Complex.hankelH1Int m (k * r) * E) = 0 := by
  have hode := Complex.sq_mul_deriv_deriv_hankelH1Int_add m (mul_pos hk hr)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.ofReal_mul] at hode
  calc _ = (((k : ℂ) * (r : ℂ)) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * r) +
        ((k : ℂ) * (r : ℂ)) * deriv (Complex.hankelH1Int m) (k * r) +
        (((k : ℂ) * (r : ℂ)) ^ 2 - (m : ℂ) ^ 2) * Complex.hankelH1Int m (k * r)) *
        (w * E / (r : ℂ) ^ 2) := by field_simp [hr0]; ring
    _ = 0 := by rw [hode, zero_mul]

/-- Every angular Hankel mode `(r, θ) ↦ H_m^{(1)}(k r) exp(i m θ)` satisfies the homogeneous 2D
polar Helmholtz equation on `0 < r` (`0 < k`). -/
theorem polarHelmholtz2DOp_hankelMode {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (m : ℤ) (θ : ℝ) :
    polarHelmholtz2DOp k
      (fun t φ ↦ Complex.hankelH1Int m (k * t) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)))
      r θ = 0 := by
  set E : ℂ := Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  have hkr : 0 < k * r := mul_pos hk hr
  have hdr_ev : deriv (fun t ↦ Complex.hankelH1Int m (k * t) * E) =ᶠ[𝓝 r]
      fun t ↦ ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * t)) * E := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hr] with t ht
      using ((hasDerivAt_hankelH1Int_mul_radius m (mul_pos hk ht)).mul_const E).deriv
  have hdθ2 : deriv (deriv (fun φ : ℝ ↦ Complex.hankelH1Int m (k * r) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)))) θ =
      -(m : ℂ) ^ 2 * Complex.hankelH1Int m (k * r) * E := by
    rw [show deriv (fun φ : ℝ ↦ Complex.hankelH1Int m (k * r) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) = fun φ : ℝ ↦
        Complex.hankelH1Int m (k * r) *
          (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) from
      funext fun φ ↦ ((hasDerivAt_cexp_I_mul_real (Complex.I * (m : ℂ)) φ).const_mul _).deriv,
      (((hasDerivAt_cexp_I_mul_real (Complex.I * (m : ℂ)) θ).const_mul
        (Complex.I * (m : ℂ))).const_mul (Complex.hankelH1Int m (k * r))).deriv]
    change Complex.hankelH1Int m (k * r) * (Complex.I * (m : ℂ) * (Complex.I * (m : ℂ) * E)) = _
    linear_combination (m : ℂ) ^ 2 * Complex.hankelH1Int m (k * r) * E * Complex.I_sq
  rw [polarHelmholtz2DOp_def,
    (((hasDerivAt_deriv_hankelH1Int_mul_radius m hkr).mul_const E).congr_of_eventuallyEq
      hdr_ev).deriv, ((hasDerivAt_hankelH1Int_mul_radius m hkr).mul_const E).deriv, hdθ2]
  simpa only [one_mul] using hankel_bessel_mode_cancel hk hr m 1 E

private lemma exists_norm_deriv_hankelH1Int_sub_I_mul_le (m : ℤ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖deriv (Complex.hankelH1Int m) x - Complex.I * Complex.hankelH1Int m x‖ ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := Complex.exists_norm_hankelH1Int_sub_le m
  obtain ⟨C₁, _, hbd₁⟩ := Complex.exists_norm_hankelH1Int_sub_le (m + 1)
  refine ⟨C₁ + C₀ + |(m : ℝ)| * (C₀ + Real.sqrt (2 / Real.pi)), by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
  set A₀ : ℂ := (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
    Complex.exp (Complex.I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))
  set A₁ : ℂ := (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
    Complex.exp (Complex.I * ((x - ((m + 1 : ℤ) : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))
  have hA₁ : A₁ = -Complex.I * A₀ := by
    have hpi : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    dsimp [A₀, A₁]
    rw [show Complex.I * ((x - ((m + 1 : ℤ) : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) =
      Complex.I * ((x - (m : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) +
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, hpi]; ring
  have hnormA₀ : ‖A₀‖ = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
    dsimp [A₀]; rw [norm_mul, norm_exp_I_mul_real, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx_pos.le]
  have hH₀ : ‖Complex.hankelH1Int m x‖ ≤
      (C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-(1 / 2 : ℝ)) := by
    have hrp := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2))
    have h1 := (norm_add_le (Complex.hankelH1Int m x - A₀) A₀).trans
      (add_le_add (hbd₀ x hx) hnormA₀.le)
    rw [sub_add_cancel] at h1; nlinarith [mul_le_mul_of_nonneg_left hrp hC₀]
  have hterm3 : ‖((m : ℂ) / (x : ℂ)) * Complex.hankelH1Int m x‖ ≤
      |(m : ℝ)| * (C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-(3 / 2 : ℝ)) := by
    rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (mul_le_mul_of_nonneg_left hH₀ (by positivity)).trans_eq
      (by rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc |(m : ℝ)|,
            mul_left_comm (x ^ (-1 : ℝ)), ← Real.rpow_add hx_pos]; norm_num; ring)
  rw [show deriv (Complex.hankelH1Int m) x - Complex.I * Complex.hankelH1Int m x =
    -(Complex.hankelH1Int (m + 1) x - A₁) - Complex.I * (Complex.hankelH1Int m x - A₀) +
      ((m : ℂ) / (x : ℂ)) * Complex.hankelH1Int m x by
    rw [Complex.deriv_hankelH1Int m hx_pos, hA₁]; ring]
  have h12 : ‖-(Complex.hankelH1Int (m + 1) x - A₁) - Complex.I * (Complex.hankelH1Int m x - A₀)‖ ≤
      C₁ * x ^ (-(3 / 2 : ℝ)) + C₀ * x ^ (-(3 / 2 : ℝ)) :=
    ((norm_sub_le _ _).trans_eq (by rw [norm_neg, norm_mul, Complex.norm_I, one_mul])).trans
      (add_le_add (hbd₁ x hx) (hbd₀ x hx))
  exact (norm_add_le _ _).trans ((add_le_add h12 hterm3).trans_eq (by ring))

/-- Outgoing 2D Sommerfeld radiation condition for each Hankel mode `r ↦ H_m^{(1)}(k r)`. -/
theorem tendsto_sqrt_mul_sommerfeld_hankelMode {k : ℝ} (hk : 0 < k) (m : ℤ) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt r : ℂ) *
      (deriv (fun t : ℝ ↦ Complex.hankelH1Int m (k * t)) r -
        Complex.I * (k : ℂ) * Complex.hankelH1Int m (k * r))) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_deriv_hankelH1Int_sub_I_mul_le m
  refine tendsto_zero_of_sqrt_mul_rpow_bound (k * C) hk fun r hr ↦ ?_
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos one_pos hk) hr
  have hkr_one : 1 ≤ k * r := by
    calc (1 : ℝ) = k * (1 / k) := by field_simp [hk.ne']
      _ ≤ k * r := mul_le_mul_of_nonneg_left hr hk.le
  rw [(hasDerivAt_hankelH1Int_mul_radius m (mul_pos hk hr_pos)).deriv,
    show (k : ℂ) * deriv (Complex.hankelH1Int m) (k * r) -
        Complex.I * (k : ℂ) * Complex.hankelH1Int m (k * r) =
      (k : ℂ) * (deriv (Complex.hankelH1Int m) (k * r) -
        Complex.I * Complex.hankelH1Int m (k * r)) by ring,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.norm_of_nonneg hk.le, mul_assoc k C]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hbd (k * r) hkr_one) hk.le) (Real.sqrt_nonneg r)

/-! ### Incident Plane Wave in 2D and Failure of the 2D Sommerfeld Condition -/

/-- Horizontal two-dimensional incident plane wave `exp(i k r cos θ)` in polar coordinates. -/
def incidentPlaneWave2D (k r θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (Real.cos θ : ℂ))

theorem incidentPlaneWave2D_def (k r θ : ℝ) :
    incidentPlaneWave2D k r θ =
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ) * (Real.cos θ : ℂ)) := by rfl

@[simp] theorem norm_incidentPlaneWave2D (k r θ : ℝ) : ‖incidentPlaneWave2D k r θ‖ = 1 := by
  rw [incidentPlaneWave2D, show Complex.I * (k : ℂ) * (r : ℂ) * (Real.cos θ : ℂ) =
    Complex.I * ((k * r * Real.cos θ : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul_real _

@[simp] theorem incidentPlaneWave2D_zero_radius (k θ : ℝ) : incidentPlaneWave2D k 0 θ = 1 := by
  simp [incidentPlaneWave2D]

@[simp] theorem incidentPlaneWave2D_zero_angle (k r : ℝ) :
    incidentPlaneWave2D k r 0 = Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by
  simp [incidentPlaneWave2D]

@[simp] theorem incidentPlaneWave2D_pi (k r : ℝ) :
    incidentPlaneWave2D k r Real.pi = Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) := by
  simp [incidentPlaneWave2D]

@[simp] theorem incidentPlaneWave2D_neg_angle (k r θ : ℝ) :
    incidentPlaneWave2D k r (-θ) = incidentPlaneWave2D k r θ := by simp [incidentPlaneWave2D]

@[simp] theorem incidentPlaneWave2D_add_two_pi (k r θ : ℝ) :
    incidentPlaneWave2D k r (θ + 2 * Real.pi) = incidentPlaneWave2D k r θ := by
  simp [incidentPlaneWave2D]

/-- Cartesian coordinate form `incidentPlaneWave2D k r θ = exp(i k x)` at
`x = polarPoint2D r θ 0`. -/
theorem incidentPlaneWave2D_eq_cartesian (k r θ : ℝ) :
    incidentPlaneWave2D k r θ =
      Complex.exp (Complex.I * (k : ℂ) * ((polarPoint2D r θ 0 : ℝ) : ℂ)) := by
  rw [polarPoint2D_zero, incidentPlaneWave2D_def]; congr 1; push_cast; ring

/-- On `0 < r`, `incidentPlaneWave2D k` satisfies the homogeneous 2D polar Helmholtz equation. -/
theorem polarHelmholtz2DOp_incidentPlaneWave2D {k r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarHelmholtz2DOp k (incidentPlaneWave2D k) r θ = 0 := by
  have hdr_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ incidentPlaneWave2D k s θ)
      (Complex.I * (k : ℂ) * (Real.cos θ : ℂ) * incidentPlaneWave2D k t θ) t := fun t ↦ by
    simpa [incidentPlaneWave2D, mul_assoc, mul_left_comm, mul_comm] using
      hasDerivAt_cexp_I_mul_real (Complex.I * (k : ℂ) * (Real.cos θ : ℂ)) t
  have hdr2 : deriv (deriv (fun t : ℝ ↦ incidentPlaneWave2D k t θ)) r =
      -(k : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * incidentPlaneWave2D k r θ := by
    rw [funext fun t ↦ (hdr_at t).deriv,
      ((hdr_at r).const_mul (Complex.I * (k : ℂ) * (Real.cos θ : ℂ))).deriv]
    linear_combination (k : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * incidentPlaneWave2D k r θ * Complex.I_sq
  have hdθ_at : ∀ φ : ℝ, HasDerivAt (fun ψ : ℝ ↦ incidentPlaneWave2D k r ψ)
      ((-Complex.I * (k : ℂ) * (r : ℂ) * (Real.sin φ : ℂ)) * incidentPlaneWave2D k r φ) φ :=
    fun φ ↦ ((by simpa using (Real.hasDerivAt_cos φ).ofReal_comp :
      HasDerivAt (fun ψ : ℝ ↦ (Real.cos ψ : ℂ)) (-(Real.sin φ : ℂ)) φ).const_mul
        (Complex.I * (k : ℂ) * (r : ℂ))).cexp.congr_deriv (by rw [← incidentPlaneWave2D_def]; ring)
  have hdθ2 : deriv (deriv (fun ψ : ℝ ↦ incidentPlaneWave2D k r ψ)) θ =
      ((-Complex.I * (k : ℂ) * (r : ℂ) * (Real.cos θ : ℂ)) -
        (k : ℂ) ^ 2 * (r : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) * incidentPlaneWave2D k r θ := by
    rw [funext fun φ ↦ (hdθ_at φ).deriv, (((by simpa using (Real.hasDerivAt_sin θ).ofReal_comp :
      HasDerivAt (fun φ : ℝ ↦ (Real.sin φ : ℂ)) (Real.cos θ : ℂ) θ).const_mul
        (-Complex.I * (k : ℂ) * (r : ℂ))).fun_mul (hdθ_at θ)).deriv]
    linear_combination (k : ℂ) ^ 2 * (r : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 *
      incidentPlaneWave2D k r θ * Complex.I_sq
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [polarHelmholtz2DOp_def, hdr2, (hdr_at r).deriv, hdθ2]
  calc _ = (k : ℂ) ^ 2 * (1 - ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2)) *
          incidentPlaneWave2D k r θ := by field_simp [hr0]; ring
    _ = 0 := by rw [hsc]; ring

/-- Along `θ = π` (`0 < k`), the `√r`-weighted 2D Sommerfeld residual of `incidentPlaneWave2D k`
has norm `2 * k * √r`. -/
theorem norm_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi {k : ℝ} (hk : 0 < k) (r : ℝ) :
    ‖(Real.sqrt r : ℂ) *
      (deriv (fun t ↦ incidentPlaneWave2D k t Real.pi) r -
        Complex.I * (k : ℂ) * incidentPlaneWave2D k r Real.pi)‖ = 2 * k * Real.sqrt r := by
  have hd : deriv (fun t : ℝ ↦ incidentPlaneWave2D k t Real.pi) r =
      -Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) := by
    simp only [incidentPlaneWave2D_pi]
    exact (hasDerivAt_cexp_I_mul_real (-Complex.I * (k : ℂ)) r).deriv
  rw [hd, incidentPlaneWave2D_pi,
    show -Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) -
        Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) =
      -(2 : ℂ) * Complex.I * (k : ℂ) * Complex.exp (-Complex.I * ((k * r : ℝ) : ℂ)) by
        rw [Complex.ofReal_mul, ← mul_assoc]; ring,
    norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg r), norm_neg, Complex.norm_ofNat, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg hk.le, norm_exp_neg_I_mul_real]
  ring

/-- Along `θ = π` (`0 < k`), the `√r`-weighted 2D Sommerfeld residual norm diverges to `+∞`. -/
theorem tendsto_norm_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ ‖(Real.sqrt r : ℂ) *
      (deriv (fun t ↦ incidentPlaneWave2D k t Real.pi) r -
        Complex.I * (k : ℂ) * incidentPlaneWave2D k r Real.pi)‖) atTop atTop := by
  simpa only [norm_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi hk] using
    Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity : 0 < 2 * k)

/-- The incident plane wave `incidentPlaneWave2D k` (`0 < k`) fails the 2D Sommerfeld condition. -/
theorem not_tendsto_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi {k : ℝ} (hk : 0 < k) :
    ¬ Tendsto (fun r : ℝ ↦ (Real.sqrt r : ℂ) *
      (deriv (fun t ↦ incidentPlaneWave2D k t Real.pi) r -
        Complex.I * (k : ℂ) * incidentPlaneWave2D k r Real.pi)) atTop (𝓝 0) := fun h0 ↦
  not_tendsto_nhds_of_tendsto_atTop
    (tendsto_norm_sqrt_mul_sommerfeld_incidentPlaneWave2D_pi hk) 0 (by simpa using h0.norm)

/-! ### Sound-Soft Circular Cylinder Scattering Series, PDE, Boundary Condition & Far Field -/

/-- Modal scattering coefficient `c_m = -i^m J_m(k R₀) / H_m^{(1)}(k R₀)` for a sound-soft
circle. -/
def cylinderCoeff (k R₀ : ℝ) (m : ℤ) : ℂ :=
  -(Complex.I ^ m) * (Real.besselJ m (k * R₀) : ℂ) / Complex.hankelH1Int m (k * R₀)

theorem cylinderCoeff_def (k R₀ : ℝ) (m : ℤ) :
    cylinderCoeff k R₀ m =
      -(Complex.I ^ m) * (Real.besselJ m (k * R₀) : ℂ) / Complex.hankelH1Int m (k * R₀) := by rfl

private lemma I_zpow_neg (m : ℤ) : Complex.I ^ (-m) = (-1 : ℂ) ^ m * Complex.I ^ m := by
  rw [zpow_neg, ← inv_zpow, Complex.inv_I, show (-Complex.I : ℂ) = (-1 : ℂ) * Complex.I by ring,
    mul_zpow]

private lemma neg_one_zpow_mul_self (m : ℤ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_zpow]

@[simp] theorem cylinderCoeff_neg (k R₀ : ℝ) (m : ℤ) :
    cylinderCoeff k R₀ (-m) = (-1 : ℂ) ^ m * cylinderCoeff k R₀ m := by
  rw [cylinderCoeff_def, cylinderCoeff_def, I_zpow_neg, Real.besselJ_neg_int, Complex.ofReal_mul,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one, Complex.hankelH1Int_neg_int]
  have hnum : -((-1 : ℂ) ^ m * Complex.I ^ m) * ((-1 : ℂ) ^ m * (Real.besselJ m (k * R₀) : ℂ)) =
      -(Complex.I ^ m) * (Real.besselJ m (k * R₀) : ℂ) := by
    linear_combination -(Complex.I ^ m) * (Real.besselJ m (k * R₀) : ℂ) * neg_one_zpow_mul_self m
  rw [hnum, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((-1 : ℂ) ^ m), ← inv_zpow,
    show (-1 : ℂ)⁻¹ = -1 by norm_num, mul_comm _ ((-1 : ℂ) ^ m), mul_div_assoc]

/-- Product reflection symmetry `c_{-m} H_{-m}^{(1)}(k r) = c_m H_m^{(1)}(k r)`. -/
theorem cylinderCoeff_mul_hankelH1Int_neg (k R₀ r : ℝ) (m : ℤ) :
    cylinderCoeff k R₀ (-m) * Complex.hankelH1Int (-m) (k * r) =
      cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) := by
  rw [cylinderCoeff_neg, Complex.hankelH1Int_neg_int]
  linear_combination cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) * neg_one_zpow_mul_self m

/-- Product reflection symmetry `c_{-m} H̄_{-m}^{(1)}(k r) = c_m H̄_m^{(1)}(k r)`. -/
theorem cylinderCoeff_mul_scaledHankelH1_neg (k R₀ r : ℝ) (m : ℤ) :
    cylinderCoeff k R₀ (-m) * scaledHankelH1 (-m) (k * r) =
      cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) := by
  rw [cylinderCoeff_neg, scaledHankelH1_neg_int]
  linear_combination cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) * neg_one_zpow_mul_self m

/-- At `r = R₀` (`0 < k`, `0 < R₀`), `c_m H_m^{(1)}(k R₀) = -i^m J_m(k R₀)`. -/
theorem cylinderCoeff_mul_hankelH1Int_at_boundary {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (m : ℤ) :
    cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * R₀) =
      -(Complex.I ^ m) * (Real.besselJ m (k * R₀) : ℂ) :=
  div_mul_cancel₀ _ (Complex.hankelH1Int_ne_zero m (mul_pos hk hR₀))

/-- Fourier integral representation of `cylinderCoeff k R₀ m` (`0 < k`, `0 < R₀`) over `[-π, π]`. -/
theorem cylinderCoeff_eq_fourierIntegral {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (m : ℤ) :
    cylinderCoeff k R₀ m =
      (1 / Complex.hankelH1Int m (k * R₀)) *
        ((1 / (2 * (Real.pi : ℂ))) *
          ∫ θ in (-Real.pi)..Real.pi,
            -incidentPlaneWave2D k R₀ θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by
  have hH : Complex.hankelH1Int m (k * R₀) ≠ 0 := Complex.hankelH1Int_ne_zero m (mul_pos hk hR₀)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint : ∫ θ in (-Real.pi)..Real.pi,
      incidentPlaneWave2D k R₀ θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I ^ m * (Real.besselJ m (k * R₀) : ℂ) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun θ : ℝ ↦ incidentPlaneWave2D k R₀ θ *
          Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ)))
      simp only [neg_neg] at hcomp; rw [← hcomp]
      have heq : (fun θ : ℝ ↦ incidentPlaneWave2D k R₀ (-θ) *
          Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * ((-θ : ℝ) : ℂ))) =
          fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
        ext θ; rw [incidentPlaneWave2D_neg_angle, incidentPlaneWave2D_def, mul_comm]
        congr 2 <;> (push_cast; ring)
      rw [heq, Real.integral_jacobiAnger_neg_pi_to_pi n (k * R₀), zpow_natCast, Int.cast_natCast]
    · have heq : (fun θ : ℝ ↦ incidentPlaneWave2D k R₀ θ *
          Complex.exp (-Complex.I * ((- (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
          fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
        ext θ; rw [incidentPlaneWave2D_def, mul_comm]; congr 2 <;> (push_cast; ring)
      rw [heq, Real.integral_jacobiAnger_neg_pi_to_pi n (k * R₀), I_zpow_neg, Real.besselJ_neg_int,
        Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
        Complex.ofReal_one]
      have h1 := neg_one_zpow_mul_self (n : ℤ); simp only [zpow_natCast] at h1 ⊢
      linear_combination -2 * (Real.pi : ℂ) * Complex.I ^ n *
        (Real.besselJ (n : ℝ) (k * R₀) : ℂ) * h1
  apply mul_right_cancel₀ hH
  rw [cylinderCoeff_mul_hankelH1Int_at_boundary hk hR₀ m,
    show (fun θ : ℝ ↦ -incidentPlaneWave2D k R₀ θ *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ -(incidentPlaneWave2D k R₀ θ *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) by ext θ; ring,
    intervalIntegral.integral_neg, hint]
  field_simp [hH, hpi]

/-- Outgoing scattered wave `U(r, θ) = ∑_{m ∈ ℤ} c_m H_m^{(1)}(k r) exp(i m θ)`. -/
def cylinderScattered (k R₀ r θ : ℝ) : ℂ :=
  ∑' m : ℤ, cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
    Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

theorem cylinderScattered_def (k R₀ r θ : ℝ) :
    cylinderScattered k R₀ r θ =
      ∑' m : ℤ, cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

/-- Far-field pattern of `cylinderScattered k R₀` as `r → ∞`. -/
def cylinderFarField (k R₀ θ : ℝ) : ℂ :=
  (Real.sqrt (2 / (Real.pi * k)) : ℂ) *
    ∑' m : ℤ, cylinderCoeff k R₀ m *
      Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

theorem cylinderFarField_def (k R₀ θ : ℝ) :
    cylinderFarField k R₀ θ =
      (Real.sqrt (2 / (Real.pi * k)) : ℂ) *
        ∑' m : ℤ, cylinderCoeff k R₀ m *
          Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

private lemma exp_I_mul_add_two_pi (m : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [show Complex.I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (m : ℂ) * (θ : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

@[simp] theorem cylinderScattered_add_two_pi (k R₀ r θ : ℝ) :
    cylinderScattered k R₀ r (θ + 2 * Real.pi) = cylinderScattered k R₀ r θ := by
  simp only [cylinderScattered_def, exp_I_mul_add_two_pi]

@[simp] theorem cylinderScattered_neg_angle (k R₀ r θ : ℝ) :
    cylinderScattered k R₀ r (-θ) = cylinderScattered k R₀ r θ := by
  rw [cylinderScattered_def, cylinderScattered_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, cylinderCoeff_mul_hankelH1Int_neg]; congr 2; push_cast; ring

@[simp] theorem cylinderFarField_add_two_pi (k R₀ θ : ℝ) :
    cylinderFarField k R₀ (θ + 2 * Real.pi) = cylinderFarField k R₀ θ := by
  simp only [cylinderFarField_def, exp_I_mul_add_two_pi]

@[simp] theorem cylinderFarField_neg_angle (k R₀ θ : ℝ) :
    cylinderFarField k R₀ (-θ) = cylinderFarField k R₀ θ := by
  rw [cylinderFarField_def, cylinderFarField_def, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, cylinderCoeff_neg]
  have hphase : Complex.exp (-Complex.I * ((((-m : ℤ) : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ m *
        Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) := by
    rw [show -Complex.I * ((((-m : ℤ) : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ) =
        (m : ℂ) * ((Real.pi : ℂ) * Complex.I) +
          (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hphase, show Complex.I * ((-m : ℤ) : ℂ) * ((-θ : ℝ) : ℂ) =
      Complex.I * (m : ℂ) * (θ : ℂ) by push_cast; ring]
  linear_combination cylinderCoeff k R₀ m *
    Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * neg_one_zpow_mul_self m

/-- Factoring out `exp(i k r)` expresses `cylinderScattered` via `scaledHankelH1`. -/
theorem cylinderScattered_eq_scaledSeries (k R₀ r θ : ℝ) :
    cylinderScattered k R₀ r θ =
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [cylinderScattered_def, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  rw [show Complex.I * (k : ℂ) * (r : ℂ) = Complex.I * ((k * r : ℝ) : ℂ) by push_cast; ring,
    show Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) *
        (cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      cylinderCoeff k R₀ m * (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) *
        scaledHankelH1 m (k * r)) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) by ring,
    exp_I_mul_scaledHankelH1]

private lemma exists_sqrt_mul_norm_hankelH1Int_le_of_ge (n : ℤ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M ≥ 0, ∀ x : ℝ, x₀ ≤ x → Real.sqrt x * ‖Complex.hankelH1Int n x‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x : ℝ ↦ Real.sqrt x * ‖Complex.hankelH1Int n x‖) (s := Icc x₀ (max x₀ 1))
    fun x hx ↦ (Real.continuous_sqrt.continuousAt.mul
      (Complex.contDiffAt_hankelH1Int n (lt_of_lt_of_le hx₀ hx.1)).continuousAt.norm
        ).continuousWithinAt
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_hankelH1Int_sub_le n
  refine ⟨max (max M₁ 0) (Real.sqrt (2 / Real.pi) + C), by positivity, fun x hx ↦ ?_⟩
  rcases le_total x (max x₀ 1) with hle | hge
  · exact (Real.le_norm_self _).trans
      ((hM₁ x ⟨hx, hle⟩).trans ((le_max_left M₁ 0).trans (le_max_left _ _)))
  · have hx1 : 1 ≤ x := (le_max_right x₀ 1).trans hge
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx1
    set A : ℂ := (Real.sqrt (2 / (Real.pi * x)) : ℂ) *
      Complex.exp (Complex.I * ((x - (n : ℝ) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ))
    have hA : Real.sqrt x * ‖A‖ = Real.sqrt (2 / Real.pi) := by
      dsimp [A]; rw [norm_mul, norm_exp_I_mul_real, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul hx_pos.le]
      congr 1; field_simp [hx_pos.ne', Real.pi_ne_zero]
    have h1 : x ^ (-1 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-1 : ℝ) ≤ 0)
    have hleC : Real.sqrt x * (C * x ^ (-(3 / 2 : ℝ))) ≤ C := by
      have hrp : Real.sqrt x * (C * x ^ (-(3 / 2 : ℝ))) = C * x ^ (-1 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show x ^ (1 / 2 : ℝ) * (C * x ^ (-(3 / 2 : ℝ))) =
          C * (x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) by ring, ← Real.rpow_add hx_pos]; norm_num
      linarith [mul_le_mul_of_nonneg_left h1 hC]
    have hH : ‖Complex.hankelH1Int n x‖ ≤ ‖A‖ + C * x ^ (-(3 / 2 : ℝ)) := by
      simpa using (norm_add_le A (Complex.hankelH1Int n x - A)).trans
        (add_le_add_right (hbd x hx1) _)
    exact ((mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg x)).trans_eq (mul_add _ _ _)).trans
      ((add_le_add hA.le hleC).trans (le_max_right _ _))

private lemma exists_summable_cylinder_majorant {k R₀ : ℝ} {g : ℤ → ℝ → ℂ} (p : ℕ)
    (hsym : ∀ m x, g (-m) x = (-1 : ℂ) ^ m * g m x)
    (h0 : ∃ B₀ ≥ 0, ∀ x : ℝ, k * R₀ ≤ x → ‖g 0 x‖ ≤ B₀)
    (hpos : ∃ C ≥ 0, ∃ A ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, k * R₀ ≤ x →
      ‖(Real.besselJ m (k * R₀) : ℂ) * g m x / Complex.hankelH1Int m (k * R₀)‖ ≤
        C * A ^ m / ((m - 1).factorial : ℝ)) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ x : ℝ, k * R₀ ≤ x →
      |(m : ℝ)| ^ p * ‖cylinderCoeff k R₀ m * g m x‖ ≤ u m := by
  obtain ⟨B₀, _, hg0⟩ := h0; obtain ⟨C, hC, A, hA, hgpos⟩ := hpos
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then (0 : ℝ) ^ p * (‖cylinderCoeff k R₀ 0‖ * B₀)
    else (n : ℝ) ^ p * (C * A ^ n / ((n - 1).factorial : ℝ))
  have hf_sum : Summable f := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ by dsimp [f]; positivity) (fun j ↦ ?_)
      ((Real.summable_pow_div_factorial ((2 : ℝ) ^ p * A)).mul_left (C * A))
    dsimp [f]
    have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
    have hjp : ((j + 1 : ℕ) : ℝ) ^ p ≤ ((2 : ℝ) ^ p) ^ j :=
      (pow_le_pow_left₀ (by positivity) hj p).trans_eq (by rw [← pow_mul, mul_comm, pow_mul])
    exact (mul_le_mul_of_nonneg_right hjp (by positivity)).trans_eq
      (by rw [pow_succ, mul_pow]; ring)
  refine ⟨fun m : ℤ ↦ f m.natAbs, (summable_int_iff_summable_nat_and_neg).mpr
    ⟨by simpa using hf_sum, by simpa using hf_sum⟩, fun m x hx ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; simp only [Int.natAbs_zero, Int.cast_zero, abs_zero, f, ite_true, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hg0 x hx) (norm_nonneg _)) (by positivity)
  · set n : ℕ := m.natAbs
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm)
    have habs : |(m : ℝ)| = (n : ℝ) := by
      rcases Int.natAbs_eq m with h | h <;> (rw [h]; simp [n])
    have hn_eq : ‖cylinderCoeff k R₀ n * g n x‖ =
        ‖(Real.besselJ n (k * R₀) : ℂ) * g n x / Complex.hankelH1Int n (k * R₀)‖ := by
      rw [cylinderCoeff_def, Int.cast_natCast,
        show -(Complex.I ^ (n : ℤ)) * (Real.besselJ (n : ℝ) (k * R₀) : ℂ) /
            Complex.hankelH1Int n (k * R₀) * g n x =
          -(Complex.I ^ (n : ℤ)) * ((Real.besselJ (n : ℝ) (k * R₀) : ℂ) * g n x /
            Complex.hankelH1Int n (k * R₀)) by ring,
        norm_mul, norm_neg, norm_zpow, Complex.norm_I, one_zpow, one_mul]
    have hnorm_eq : ‖cylinderCoeff k R₀ m * g m x‖ =
        ‖(Real.besselJ n (k * R₀) : ℂ) * g n x / Complex.hankelH1Int n (k * R₀)‖ := by
      rcases Int.natAbs_eq m with h | h
      · rw [h, hn_eq]
      · rw [h, cylinderCoeff_neg, hsym,
          show ((-1 : ℂ) ^ (n : ℤ) * cylinderCoeff k R₀ n) * ((-1 : ℂ) ^ (n : ℤ) * g n x) =
            ((-1 : ℂ) ^ (n : ℤ) * (-1 : ℂ) ^ (n : ℤ)) * (cylinderCoeff k R₀ n * g n x) by ring,
          neg_one_zpow_mul_self, one_mul, hn_eq]
    change |(m : ℝ)| ^ p * ‖cylinderCoeff k R₀ m * g m x‖ ≤ f n
    rw [habs, hnorm_eq]; dsimp [f]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)]
    exact mul_le_mul_of_nonneg_left (hgpos n hn x hx) (by positivity)

private lemma deriv_hankelH1Int_neg_int (m : ℤ) (x : ℝ) :
    deriv (Complex.hankelH1Int (-m)) x = (-1 : ℂ) ^ m * deriv (Complex.hankelH1Int m) x := by
  rw [show Complex.hankelH1Int (-m) = fun y ↦ (-1 : ℂ) ^ m * Complex.hankelH1Int m y from
    funext (Complex.hankelH1Int_neg_int m), deriv_const_mul_field]

private lemma exists_majorant_sqrt_hankel {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (p : ℕ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ x : ℝ, k * R₀ ≤ x →
      |(m : ℝ)| ^ p * (Real.sqrt x * ‖cylinderCoeff k R₀ m * Complex.hankelH1Int m x‖) ≤ u m := by
  have hx₀ : 0 < k * R₀ := mul_pos hk hR₀
  obtain ⟨M₀, hM₀, hbd₀⟩ := exists_sqrt_mul_norm_hankelH1Int_le_of_ge 0 hx₀
  obtain ⟨C, hC, A, hA, hpos⟩ := Complex.exists_sqrt_mul_norm_besselJ_mul_hankelH1Int_div_le hx₀
  obtain ⟨u, hu, hle⟩ := exists_summable_cylinder_majorant (k := k) (R₀ := R₀)
    (g := fun m x ↦ (Real.sqrt x : ℂ) * Complex.hankelH1Int m x) p
    (fun m x ↦ by rw [Complex.hankelH1Int_neg_int, mul_left_comm])
    ⟨M₀, hM₀, fun x hx ↦ by
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hbd₀ x hx⟩
    ⟨C, hC, A, hA, fun m hm x hx ↦ by
      simpa [mul_left_comm (Real.besselJ (m : ℝ) (k * R₀) : ℂ) (Real.sqrt x : ℂ), mul_div_assoc,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hpos m hm x hx⟩
  exact ⟨u, hu, fun m x hx ↦ by
    simpa [mul_left_comm (cylinderCoeff k R₀ m) (Real.sqrt x : ℂ), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hle m x hx⟩

private lemma exists_majorant_hankel {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (p : ℕ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ x : ℝ, k * R₀ ≤ x →
      |(m : ℝ)| ^ p * ‖cylinderCoeff k R₀ m * Complex.hankelH1Int m x‖ ≤ u m := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_sqrt_hankel hk hR₀ p
  refine ⟨fun m ↦ u m / Real.sqrt (k * R₀), hu.div_const _, fun m x hx ↦ ?_⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hk hR₀)), mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx)
      (norm_nonneg (cylinderCoeff k R₀ m * Complex.hankelH1Int m x))).trans_eq (mul_comm _ _))
    (by positivity)).trans (hbd m x hx)

private lemma exists_majorant_sqrt_deriv_hankel {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ x : ℝ, k * R₀ ≤ x →
      Real.sqrt x * ‖cylinderCoeff k R₀ m * deriv (Complex.hankelH1Int m) x‖ ≤ u m := by
  have hx₀ : 0 < k * R₀ := mul_pos hk hR₀
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_sqrt_mul_norm_hankelH1Int_le_of_ge 1 hx₀
  obtain ⟨C, hC, A, hA, hpos⟩ :=
    Complex.exists_sqrt_mul_norm_besselJ_mul_deriv_hankelH1Int_div_le hx₀
  obtain ⟨u, hu, hle⟩ := exists_summable_cylinder_majorant (k := k) (R₀ := R₀)
    (g := fun m x ↦ (Real.sqrt x : ℂ) * deriv (Complex.hankelH1Int m) x) 0
    (fun m x ↦ by rw [deriv_hankelH1Int_neg_int, mul_left_comm])
    ⟨M₁, hM₁, fun x hx ↦ by
      rw [Complex.deriv_hankelH1Int 0 (lt_of_lt_of_le hx₀ hx)]
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hbd₁ x hx⟩
    ⟨C, hC, A, hA, fun m hm x hx ↦ by
      simpa [mul_left_comm (Real.besselJ (m : ℝ) (k * R₀) : ℂ) (Real.sqrt x : ℂ), mul_div_assoc,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hpos m hm x hx⟩
  exact ⟨u, hu, fun m x hx ↦ by
    simpa [mul_left_comm (cylinderCoeff k R₀ m) (Real.sqrt x : ℂ), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hle m x hx⟩

private lemma exists_majorant_deriv_hankel {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ x : ℝ, k * R₀ ≤ x →
      ‖cylinderCoeff k R₀ m * deriv (Complex.hankelH1Int m) x‖ ≤ u m := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_sqrt_deriv_hankel hk hR₀
  refine ⟨fun m ↦ u m / Real.sqrt (k * R₀), hu.div_const _, fun m x hx ↦ ?_⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hk hR₀)), mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (norm_nonneg _)).trans (hbd m x hx)

private lemma exists_majorant_deriv_deriv_hankel {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ m : ℤ, ∀ x : ℝ, k * R₀ ≤ x →
      ‖cylinderCoeff k R₀ m * deriv (deriv (Complex.hankelH1Int m)) x‖ ≤ u m := by
  have hx₀ : 0 < k * R₀ := mul_pos hk hR₀
  obtain ⟨M₀, hM₀, hbd₀⟩ := exists_sqrt_mul_norm_hankelH1Int_le_of_ge 0 hx₀
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_sqrt_mul_norm_hankelH1Int_le_of_ge 1 hx₀
  obtain ⟨u, hu, hle⟩ := exists_summable_cylinder_majorant (k := k) (R₀ := R₀)
    (g := fun m x ↦ deriv (deriv (Complex.hankelH1Int m)) x) 0
    (fun m x ↦ by
      rw [show deriv (Complex.hankelH1Int (-m)) =
        fun y ↦ (-1 : ℂ) ^ m * deriv (Complex.hankelH1Int m) y from
        funext (deriv_hankelH1Int_neg_int m), deriv_const_mul_field])
    ⟨(M₁ / (k * R₀) + M₀) / Real.sqrt (k * R₀), by positivity, fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hode := Complex.sq_mul_deriv_deriv_hankelH1Int_add 0 hx_pos
      rw [Complex.deriv_hankelH1Int 0 hx_pos, zero_add] at hode
      have hdd : deriv (deriv (Complex.hankelH1Int 0)) x =
          Complex.hankelH1Int 1 x / (x : ℂ) - Complex.hankelH1Int 0 x := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hx0)
        simp only [Int.cast_zero, zero_div, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
          at hode
        calc (x : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) x
            = (x : ℂ) * Complex.hankelH1Int 1 x - (x : ℂ) ^ 2 * Complex.hankelH1Int 0 x := by
                linear_combination hode
          _ = (x : ℂ) ^ 2 * (Complex.hankelH1Int 1 x / (x : ℂ) - Complex.hankelH1Int 0 x) := by
                field_simp [hx0]
      rw [hdd, le_div_iff₀ (Real.sqrt_pos.mpr hx₀), mul_comm]
      refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (norm_nonneg _)).trans ?_
      refine ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg x)).trans_eq
        (mul_add _ _ _)).trans (add_le_add ?_ (hbd₀ x hx))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, ← mul_div_assoc]
      exact div_le_div₀ hM₁ (hbd₁ x hx) hx₀ hx⟩
    (Complex.exists_norm_besselJ_mul_deriv_deriv_hankelH1Int_div_le hx₀)
  exact ⟨u, hu, fun m x hx ↦ by simpa using hle m x hx⟩

private lemma norm_exp_I_int_angle (m : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (m : ℂ) * (θ : ℂ) = Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul_real _

/-- Absolute summability of `cylinderScattered` on `R₀ ≤ r` (`0 < k`, `0 < R₀`). -/
theorem summable_cylinderScattered {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    (θ : ℝ) :
    Summable fun m : ℤ ↦ cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_hankel hk hR₀ 0
  refine .of_norm_bounded hu fun m ↦ ?_
  rw [norm_mul, norm_exp_I_int_angle, mul_one]
  simpa using hbd m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)

/-- Summability of the scaled cylinder scattering series on `R₀ ≤ r` (`0 < k`, `0 < R₀`). -/
theorem summable_scaledCylinderSeries {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    (θ : ℝ) :
    Summable fun m : ℤ ↦ cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_hankel hk hR₀ 0
  refine .of_norm_bounded hu fun m ↦ ?_
  rw [norm_mul, norm_exp_I_int_angle, mul_one, norm_mul, norm_scaledHankelH1, ← norm_mul]
  simpa using hbd m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)

private lemma summable_deriv_radius_modes {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    (θ : ℝ) :
    Summable fun m : ℤ ↦ cylinderCoeff k R₀ m * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * r)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_deriv_hankel hk hR₀
  refine .of_norm_bounded (hu.mul_left k) fun m ↦ ?_
  rw [norm_mul, norm_exp_I_int_angle, mul_one, mul_left_comm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hk.le]
  exact mul_le_mul_of_nonneg_left (hbd m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)) hk.le

/-- Dirichlet boundary condition `cylinderScattered k R₀ R₀ θ = -incidentPlaneWave2D k R₀ θ`. -/
theorem cylinderScattered_at_boundary {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (θ : ℝ) :
    cylinderScattered k R₀ R₀ θ = -incidentPlaneWave2D k R₀ θ := by
  have hjac := (Complex.hasSum_jacobiAnger ((k * R₀ : ℝ) : ℂ) (θ + Real.pi / 2)).neg
  rw [show -Complex.exp (Complex.I * ((k * R₀ : ℝ) : ℂ) *
      (Real.sin (θ + Real.pi / 2) : ℂ)) = -incidentPlaneWave2D k R₀ θ by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, incidentPlaneWave2D_def]
    congr 2; push_cast; ring] at hjac
  rw [cylinderScattered_def]; refine (hjac.congr_fun fun m ↦ ?_).tsum_eq
  rw [cylinderCoeff_mul_hankelH1Int_at_boundary hk hR₀ m, Real.ofReal_besselJ_intCast,
    show Complex.I * (m : ℂ) * ((θ + Real.pi / 2 : ℝ) : ℂ) =
      (m : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) + Complex.I * (m : ℂ) * (θ : ℂ) by
        push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]; ring

/-- Term-by-term first radial derivative of `cylinderScattered` on `R₀ < r` (`0 < k`, `0 < R₀`). -/
theorem deriv_cylinderScattered_radius {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (hr : R₀ < r)
    (θ : ℝ) :
    deriv (fun t ↦ cylinderScattered k R₀ t θ) r =
      ∑' m : ℤ, cylinderCoeff k R₀ m * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * r)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_deriv_hankel hk hR₀
  refine (show HasDerivAt (fun t ↦ ∑' m : ℤ, cylinderCoeff k R₀ m *
      Complex.hankelH1Int m (k * t) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
      (∑' m : ℤ, cylinderCoeff k R₀ m * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * r)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) r from
    hasDerivAt_tsum_of_isPreconnected (hu.mul_left k) isOpen_Ioi isPreconnected_Ioi
      (fun m y hy ↦ (((hasDerivAt_hankelH1Int_mul_radius m
        (mul_pos hk (hR₀.trans hy))).const_mul (cylinderCoeff k R₀ m)).mul_const _))
      (fun m y hy ↦ ?_) hr (summable_cylinderScattered hk hR₀ hr.le θ) hr).deriv
  rw [norm_mul, norm_exp_I_int_angle, mul_one, mul_left_comm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hk.le]
  exact mul_le_mul_of_nonneg_left (hbd m (k * y) (mul_le_mul_of_nonneg_left hy.le hk.le)) hk.le

/-- Term-by-term second radial derivative of `cylinderScattered` on `R₀ < r` (`0 < k`, `0 < R₀`). -/
theorem deriv_deriv_cylinderScattered_radius {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hr : R₀ < r) (θ : ℝ) :
    deriv (deriv (fun t ↦ cylinderScattered k R₀ t θ)) r =
      ∑' m : ℤ, cylinderCoeff k R₀ m *
        ((k : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * r)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u₂, hu₂, hbd₂⟩ := exists_majorant_deriv_deriv_hankel hk hR₀
  have hd2 : HasDerivAt (fun y ↦ ∑' m : ℤ, cylinderCoeff k R₀ m *
      ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * y)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
      (∑' m : ℤ, cylinderCoeff k R₀ m *
        ((k : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * r)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) r :=
    hasDerivAt_tsum_of_isPreconnected (hu₂.mul_left (k ^ 2)) isOpen_Ioi isPreconnected_Ioi
      (fun m y hy ↦ (((hasDerivAt_deriv_hankelH1Int_mul_radius m
        (mul_pos hk (hR₀.trans hy))).const_mul (cylinderCoeff k R₀ m)).mul_const _))
      (fun m y hy ↦ by
        rw [norm_mul, norm_exp_I_int_angle, mul_one, mul_left_comm, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hk.le]
        exact mul_le_mul_of_nonneg_left
          (hbd₂ m (k * y) (mul_le_mul_of_nonneg_left hy.le hk.le)) (by positivity))
      hr (summable_deriv_radius_modes hk hR₀ hr.le θ) hr
  refine (hd2.congr_of_eventuallyEq ?_).deriv
  filter_upwards [IsOpen.mem_nhds isOpen_Ioi hr] with y hy
    using deriv_cylinderScattered_radius hk hR₀ hy θ

/-- Term-by-term first angular derivative of `cylinderScattered` on `R₀ ≤ r` (`0 < k`, `0 < R₀`). -/
theorem deriv_cylinderScattered_angle {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (hr : R₀ ≤ r)
    (θ : ℝ) :
    deriv (fun φ ↦ cylinderScattered k R₀ r φ) θ =
      ∑' m : ℤ, cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
        (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
  obtain ⟨u₁, hu₁, hbd₁⟩ := exists_majorant_hankel hk hR₀ 1
  refine (show HasDerivAt (fun φ : ℝ ↦ ∑' m : ℤ, cylinderCoeff k R₀ m *
      Complex.hankelH1Int m (k * r) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)))
      (∑' m : ℤ, cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
        (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) θ from
    hasDerivAt_tsum hu₁ (fun m φ ↦ (hasDerivAt_cexp_I_mul_real _ φ).const_mul _)
      (fun m φ ↦ ?_) (summable_cylinderScattered hk hR₀ hr 0) θ).deriv
  rw [norm_mul (cylinderCoeff _ _ _ * _), norm_mul (Complex.I * _), norm_exp_I_int_angle, mul_one,
    norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_intCast, mul_comm]
  simpa using hbd₁ m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)

/-- Term-by-term second angular derivative of `cylinderScattered` on `R₀ ≤ r`
(`0 < k`, `0 < R₀`). -/
theorem deriv_deriv_cylinderScattered_angle {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hr : R₀ ≤ r) (θ : ℝ) :
    deriv (deriv (fun φ ↦ cylinderScattered k R₀ r φ)) θ =
      ∑' m : ℤ, -(m : ℂ) ^ 2 * (cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u₁, hu₁, hbd₁⟩ := exists_majorant_hankel hk hR₀ 1
  obtain ⟨u₂, hu₂, hbd₂⟩ := exists_majorant_hankel hk hR₀ 2
  have hsum1 : Summable fun m : ℤ ↦ cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
      (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * ((0 : ℝ) : ℂ))) :=
    .of_norm_bounded hu₁ fun m ↦ by
      rw [norm_mul (cylinderCoeff _ _ _ * _), norm_mul (Complex.I * _), norm_exp_I_int_angle,
        mul_one, norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_intCast, mul_comm]
      simpa using hbd₁ m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)
  have hd_mode (m : ℤ) (φ : ℝ) :
      HasDerivAt (fun ψ : ℝ ↦ cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r) *
          (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ))))
        (-(m : ℂ) ^ 2 * (cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r)) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) φ :=
    (((hasDerivAt_cexp_I_mul_real (Complex.I * (m : ℂ)) φ).const_mul
      (Complex.I * (m : ℂ))).const_mul
        (cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r))).congr_deriv
      (by linear_combination (m : ℂ) ^ 2 *
            (cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r)) *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * Complex.I_sq)
  rw [funext (deriv_cylinderScattered_angle hk hR₀ hr)]
  refine (hasDerivAt_tsum hu₂ hd_mode (fun m φ ↦ ?_) hsum1 θ).deriv
  rw [norm_mul, norm_exp_I_int_angle, mul_one, norm_mul, norm_neg, norm_pow, Complex.norm_intCast]
  exact hbd₂ m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)

/-- Exterior 2D polar Helmholtz PDE for `cylinderScattered k R₀` on `R₀ < r` (`0 < k`, `0 < R₀`). -/
theorem polarHelmholtz2DOp_cylinderScattered {k R₀ r : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (hr : R₀ < r) (θ : ℝ) :
    polarHelmholtz2DOp k (cylinderScattered k R₀) r θ = 0 := by
  obtain ⟨u₂, hu₂, hbd₂⟩ := exists_majorant_deriv_deriv_hankel hk hR₀
  obtain ⟨uθ, huθ, hbdθ⟩ := exists_majorant_hankel hk hR₀ 2
  have hs₀ := summable_cylinderScattered hk hR₀ hr.le θ
  have hs₁ := summable_deriv_radius_modes hk hR₀ hr.le θ
  have hs₂ : Summable fun m : ℤ ↦ cylinderCoeff k R₀ m *
      ((k : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int m)) (k * r)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
    .of_norm_bounded (hu₂.mul_left (k ^ 2)) fun m ↦ by
      rw [norm_mul, norm_exp_I_int_angle, mul_one, mul_left_comm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hk.le]
      exact mul_le_mul_of_nonneg_left
        (hbd₂ m (k * r) (mul_le_mul_of_nonneg_left hr.le hk.le)) (by positivity)
  have hsθ : Summable fun m : ℤ ↦ -(m : ℂ) ^ 2 *
      (cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
    .of_norm_bounded huθ fun m ↦ by
      rw [norm_mul, norm_exp_I_int_angle, mul_one, norm_mul, norm_neg, norm_pow,
        Complex.norm_intCast]
      exact hbdθ m (k * r) (mul_le_mul_of_nonneg_left hr.le hk.le)
  rw [polarHelmholtz2DOp_def, deriv_deriv_cylinderScattered_radius hk hR₀ hr θ,
    deriv_cylinderScattered_radius hk hR₀ hr θ,
    deriv_deriv_cylinderScattered_angle hk hR₀ hr.le θ, cylinderScattered_def,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← hs₂.tsum_add (hs₁.mul_left _),
    ← (hs₂.add (hs₁.mul_left _)).tsum_add (hsθ.mul_left _),
    ← ((hs₂.add (hs₁.mul_left _)).add (hsθ.mul_left _)).tsum_add (hs₀.mul_left _)]
  simp only [hankel_bessel_mode_cancel hk (hR₀.trans hr), tsum_zero]

/-- Outgoing 2D Sommerfeld radiation condition for `cylinderScattered k R₀` as `r → ∞`. -/
theorem tendsto_sqrt_mul_sommerfeld_cylinderScattered {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀)
    (θ : ℝ) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt r : ℂ) *
      (deriv (fun t ↦ cylinderScattered k R₀ t θ) r -
        Complex.I * (k : ℂ) * cylinderScattered k R₀ r θ)) atTop (𝓝 0) := by
  obtain ⟨u₀, hu₀, hbd₀⟩ := exists_majorant_sqrt_hankel hk hR₀ 0
  obtain ⟨u₁, hu₁, hbd₁⟩ := exists_majorant_sqrt_deriv_hankel hk hR₀
  have hdom : Tendsto (fun r : ℝ ↦ ∑' m : ℤ, cylinderCoeff k R₀ m *
      ((Real.sqrt r : ℂ) * (deriv (fun t ↦ Complex.hankelH1Int m (k * t)) r -
        Complex.I * (k : ℂ) * Complex.hankelH1Int m (k * r))) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) atTop (𝓝 (∑' _ : ℤ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence ((hu₁.add hu₀).mul_left (Real.sqrt k))
      (fun m ↦ by
        simpa using ((tendsto_sqrt_mul_sommerfeld_hankelMode hk m).const_mul
          (cylinderCoeff k R₀ m)).mul_const (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) ?_
    filter_upwards [Filter.eventually_gt_atTop R₀] with r hr m
    have hkr_ge : k * R₀ ≤ k * r := mul_le_mul_of_nonneg_left hr.le hk.le
    rw [(hasDerivAt_hankelH1Int_mul_radius m (mul_pos hk (hR₀.trans hr))).deriv, norm_mul,
      norm_exp_I_int_angle, mul_one,
      show cylinderCoeff k R₀ m *
          ((Real.sqrt r : ℂ) * ((k : ℂ) * deriv (Complex.hankelH1Int m) (k * r) -
            Complex.I * (k : ℂ) * Complex.hankelH1Int m (k * r))) =
        (Real.sqrt r : ℂ) * (k : ℂ) *
          (cylinderCoeff k R₀ m * deriv (Complex.hankelH1Int m) (k * r) -
            Complex.I * (cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r))) by ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.norm_of_nonneg hk.le]
    have hsq : Real.sqrt r * k = Real.sqrt k * Real.sqrt (k * r) := by
      rw [Real.sqrt_mul hk.le r, ← mul_assoc]; nth_rw 1 [← Real.mul_self_sqrt hk.le]; ring
    rw [hsq, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg k)
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq
      (by rw [norm_mul Complex.I, Complex.norm_I, one_mul]))
      (Real.sqrt_nonneg _)).trans ((mul_add _ _ _).trans_le
      (add_le_add (hbd₁ m (k * r) hkr_ge) (by simpa using hbd₀ m (k * r) hkr_ge)))
  rw [tsum_zero] at hdom; refine hdom.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop R₀] with r hr
  rw [deriv_cylinderScattered_radius hk hR₀ hr θ, cylinderScattered_def, ← tsum_mul_left,
    ← (summable_deriv_radius_modes hk hR₀ hr.le θ).tsum_sub
      ((summable_cylinderScattered hk hR₀ hr.le θ).mul_left _), ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [(hasDerivAt_hankelH1Int_mul_radius m (mul_pos hk (hR₀.trans hr))).deriv]; ring

/-- Scaled far-field limit of the cylinder scattering series as `r → ∞`. -/
theorem tendsto_sqrt_mul_scaledCylinderSeries {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (θ : ℝ) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt r : ℂ) *
      ∑' m : ℤ, cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) atTop (𝓝 (cylinderFarField k R₀ θ)) := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_sqrt_hankel hk hR₀ 0
  have hdom : Tendsto (fun r : ℝ ↦ ∑' m : ℤ, (Real.sqrt r : ℂ) *
      (cylinderCoeff k R₀ m * scaledHankelH1 m (k * r) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) atTop
      (𝓝 (∑' m : ℤ, (Real.sqrt (2 / (Real.pi * k)) : ℂ) *
        (cylinderCoeff k R₀ m *
          Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))))) := by
    refine tendsto_tsum_of_dominated_convergence (hu.div_const (Real.sqrt k)) (fun m ↦ ?_) ?_
    · exact (((tendsto_sqrt_mul_scaledHankelH1 hk m).const_mul
        (cylinderCoeff k R₀ m)).mul_const (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))).congr'
        (Filter.Eventually.of_forall fun _ ↦ by ring) |>.trans_eq (congrArg 𝓝 (by ring))
    · filter_upwards [Filter.eventually_ge_atTop R₀] with r hr m
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), norm_mul,
        norm_exp_I_int_angle, mul_one, norm_mul, norm_scaledHankelH1, ← norm_mul,
        le_div_iff₀ (Real.sqrt_pos.mpr hk),
        show Real.sqrt r * ‖cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r)‖ * Real.sqrt k =
          (Real.sqrt k * Real.sqrt r) *
            ‖cylinderCoeff k R₀ m * Complex.hankelH1Int m (k * r)‖ by ring,
        ← Real.sqrt_mul hk.le r]
      simpa using hbd m (k * r) (mul_le_mul_of_nonneg_left hr hk.le)
  simpa only [tsum_mul_left, cylinderFarField_def] using hdom

/-- Summability of the modal series defining `cylinderFarField k R₀ θ` (`0 < k`, `0 < R₀`). -/
theorem summable_cylinderFarField {k R₀ : ℝ} (hk : 0 < k) (hR₀ : 0 < R₀) (θ : ℝ) :
    Summable fun m : ℤ ↦ cylinderCoeff k R₀ m *
      Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  obtain ⟨u, hu, hbd⟩ := exists_majorant_sqrt_hankel hk hR₀ 0
  have hc : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine .of_norm_bounded (hu.div_const (Real.sqrt (2 / Real.pi))) fun m ↦ ?_
  rw [norm_mul, norm_exp_I_int_angle, mul_one, norm_mul, norm_exp_neg_I_mul_real, mul_one,
    le_div_iff₀ hc, mul_comm]
  have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x * ‖Complex.hankelH1Int m x‖) atTop
      (𝓝 (Real.sqrt (2 / Real.pi))) := by
    refine ((tendsto_sqrt_mul_scaledHankelH1 one_pos m).norm.congr fun x ↦ ?_).trans_eq ?_
    · rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x),
        norm_scaledHankelH1]
    · rw [mul_one, norm_mul, norm_exp_neg_I_mul_real, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg (2 / Real.pi))]
  have h1' : Tendsto (fun x : ℝ ↦ Real.sqrt x *
      ‖cylinderCoeff k R₀ m * Complex.hankelH1Int m x‖) atTop
      (𝓝 (Real.sqrt (2 / Real.pi) * ‖cylinderCoeff k R₀ m‖)) :=
    (h1.mul_const ‖cylinderCoeff k R₀ m‖).congr fun x ↦ by rw [norm_mul]; ring
  exact le_of_tendsto h1'
    (Filter.eventually_ge_atTop (k * R₀) |>.mono fun x hx ↦ by simpa using hbd m x hx)

/-- At $k = 1$, $R_0 = 1$, $m = 0$, and $j = 1$, the modal coefficient `cylinderCoeff 1 1 0`
(equal to the $m = 0$ Fourier boundary integral) differs from the mismatched-index quotient
$- i^0 J_0(1) / H_1^{(1)}(1)$. -/
theorem erratum_cylinderCoeff_index_counterexample :
    cylinderCoeff 1 1 0 ≠
        -(Complex.I ^ (0 : ℤ)) * (Real.besselJ (0 : ℤ) (1 * 1) : ℂ) /
          Complex.hankelH1Int 1 (1 * 1) ∧
      (1 / Complex.hankelH1Int 0 (1 * 1)) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ θ in (-Real.pi)..Real.pi,
              -incidentPlaneWave2D 1 1 θ * Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ))) ≠
        -(Complex.I ^ (0 : ℤ)) * (Real.besselJ (0 : ℤ) (1 * 1) : ℂ) /
          Complex.hankelH1Int 1 (1 * 1) := by
  have hJ0_pos : 0 < Real.besselJ 0 1 := by
    have hcont : ContinuousOn (Real.besselJ 0) (Icc 0 1) :=
      (by simpa using Real.continuous_besselJ_natCast 0 : Continuous (Real.besselJ 0)).continuousOn
    obtain ⟨c, ⟨hc0, hc1⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope (Real.besselJ 0) (fun x ↦ -Real.besselJ 1 x) zero_lt_one hcont
        fun x _ ↦ Real.hasDerivAt_besselJ_zero x
    have hbd := Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 1) hc0
    rw [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at hbd
    rw [Real.besselJ_zero_zero, sub_zero, div_one] at hslope
    linarith [le_abs_self (Real.besselJ 1 c), hc1]
  have hH_ne : Complex.hankelH1Int 0 1 ≠ Complex.hankelH1Int 1 1 := fun hEq ↦ by
    have hre : Real.besselJ (0 : ℤ) 1 = Real.besselJ (1 : ℤ) 1 := by
      simpa only [Complex.re_hankelH1Int] using congrArg Complex.re hEq
    have him : Real.besselYInt 0 1 = Real.besselYInt 1 1 := by
      simpa only [Complex.im_hankelH1Int] using congrArg Complex.im hEq
    have hW := Real.besselJ_add_one_mul_besselYInt_sub 0 one_pos
    simp only [zero_add] at hW
    rw [← hre, ← him, sub_self] at hW
    linarith [div_pos two_pos (mul_pos Real.pi_pos one_pos)]
  have hmain : cylinderCoeff 1 1 0 ≠
      -(Complex.I ^ (0 : ℤ)) * (Real.besselJ (0 : ℤ) (1 * 1) : ℂ) /
        Complex.hankelH1Int 1 (1 * 1) := by
    rw [cylinderCoeff_def]
    simp only [mul_one, zpow_zero, neg_one_mul]
    intro hEq
    have hJ0_c : -(Real.besselJ (0 : ℤ) 1 : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by simpa using hJ0_pos.ne'))
    have hH0 := Complex.hankelH1Int_ne_zero 0 one_pos
    have hH1 := Complex.hankelH1Int_ne_zero 1 one_pos
    rw [div_eq_div_iff hH0 hH1] at hEq
    exact hH_ne (mul_left_cancel₀ hJ0_c hEq).symm
  exact ⟨hmain, cylinderCoeff_eq_fourierIntegral one_pos one_pos 0 ▸ hmain⟩

end Papers.arxiv_2111_14217
end
