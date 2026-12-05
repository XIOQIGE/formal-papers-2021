module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Batygin, Yuri Batygin, "Chaotic
   dynamics driven by particle-core interactions", arXiv:2111.09843 (v1),
   https://arxiv.org/abs/2111.09843, DOI: https://doi.org/10.1063/5.0056306. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09843.CorePulsation
public import Papers.arxiv_2111_09843.GaussianChaos
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.ActionAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Beam Particle Model, Variational Equations, and MEGNO

Formalizes the Gaussian-beam radial electromagnetic field, the smooth and exponential-integral
forms of the Gaussian particle Hamiltonian, its action-angle transformation, Hamilton's equations
under `TauCeti.stdSymplecticForm`, the sixth-order error bound against
`gaussianQuarticHamiltonian`, direct cycle averaging along `coreAnharmonicSolution`, the
linearized variational equations, and the MEGNO chaos indicator formulas under standard Lean axioms.

## Main Definitions

- `Papers.arxiv_2111_09843.gaussianField`: radial electromagnetic field of a Gaussian beam.
- `Papers.arxiv_2111_09843.gaussianParticlePotential`: smooth Gaussian radial potential.
- `Papers.arxiv_2111_09843.gaussianParticleHamiltonian`: Gaussian-beam particle Hamiltonian.
- `Papers.arxiv_2111_09843.coreAnharmonicRadius`: anharmonic pulsating core radius.
- `Papers.arxiv_2111_09843.gaussianAveragedHamiltonian`: cycle-averaged particle Hamiltonian.
- `Papers.arxiv_2111_09843.gaussianRadialSecondDeriv`: radial second derivative at `r = 1`.
- `Papers.arxiv_2111_09843.gaussianVariationalMatrix`: linearized variational Jacobian matrix.
- `Papers.arxiv_2111_09843.megno`, `Papers.arxiv_2111_09843.megnoAvg`: MEGNO indicators.
-/

public section

namespace Papers.arxiv_2111_09843

open scoped InnerProductSpace Topology
open Filter MeasureTheory

/-! ## Gaussian Beam Radial Field -/

/-- Radial electromagnetic field `Λ` of a Gaussian-distributed beam core of radius `r`. -/
noncomputable def gaussianField (b r u : ℝ) : ℝ :=
  (1 / u) * (b / (1 + b)) * (1 - Real.exp (-2 * u ^ 2 / r ^ 2))

/-- Defining equation for `gaussianField`. -/
theorem gaussianField_def : gaussianField = fun b r u ↦
    (1 / u) * (b / (1 + b)) * (1 - Real.exp (-2 * u ^ 2 / r ^ 2)) := by rfl

/-- Evaluation lemma for `gaussianField`. -/
@[simp] theorem gaussianField_apply (b r u : ℝ) :
    gaussianField b r u = (1 / u) * (b / (1 + b)) * (1 - Real.exp (-2 * u ^ 2 / r ^ 2)) := by rfl

/-- Totalized value of `gaussianField` at the origin `u = 0`. -/
theorem gaussianField_zero (b r : ℝ) : gaussianField b r 0 = 0 := by simp

/-- Evaluation of `gaussianField b r u` for nonzero `u`. -/
theorem gaussianField_apply_ne_zero (b r : ℝ) {u : ℝ} (hu : u ≠ 0) :
    gaussianField b r u = (b / (1 + b)) * (1 - Real.exp (-2 * u ^ 2 / r ^ 2)) / u := by
  rw [gaussianField_apply]; field_simp [hu]

/-- Strict positivity of `gaussianField b r u` for `b > 0`, `r > 0`, and `u > 0`. -/
theorem gaussianField_pos_of_pos {b r u : ℝ} (hb : 0 < b) (hr : 0 < r) (hu : 0 < u) :
    0 < gaussianField b r u := by
  have h1b : 0 < 1 + b := by linarith
  have hdiff : 0 < 1 - Real.exp (-2 * u ^ 2 / r ^ 2) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hu])
      (sq_pos_of_pos hr)))
  rw [gaussianField_apply]; positivity

/-- Outer-field upper bound `gaussianField b r u < (b / (1 + b)) / u` for `b, r, u > 0`. -/
theorem gaussianField_lt_outer {b r u : ℝ} (hb : 0 < b) (_hr : 0 < r) (hu : 0 < u) :
    gaussianField b r u < (b / (1 + b)) / u := by
  have h1b : 0 < 1 + b := by linarith
  have hpref : 0 < (1 / u) * (b / (1 + b)) := by positivity
  rw [gaussianField_apply]
  exact (mul_lt_mul_of_pos_left (sub_lt_self 1 (Real.exp_pos _)) hpref).trans_eq (by ring)

/-- Exact exponential deviation from the `1 / u` asymptote for `u ≠ 0`, `b ≥ 0`, `r > 0`. -/
theorem gaussianField_sub_outer_le {b r u : ℝ} (hb : 0 ≤ b) (_hr : 0 < r) (hu : u ≠ 0) :
    |gaussianField b r u - (b / (1 + b)) / u| =
      (b / (1 + b)) / |u| * Real.exp (-2 * u ^ 2 / r ^ 2) := by
  have hb_nonneg : 0 ≤ b / (1 + b) := div_nonneg hb (by linarith)
  rw [show gaussianField b r u - (b / (1 + b)) / u =
      -((b / (1 + b)) / u * Real.exp (-2 * u ^ 2 / r ^ 2)) by
      rw [gaussianField_apply]; field_simp [hu]; ring,
    abs_neg, abs_mul, abs_div, abs_of_nonneg hb_nonneg, abs_of_pos (Real.exp_pos _)]

/-- Derivative of `gaussianField b r` at `u = 0` equals `2 * b / ((1 + b) * r ^ 2)` for `r ≠ 0`. -/
theorem hasDerivAt_gaussianField_zero (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (gaussianField b r) (2 * b / ((1 + b) * r ^ 2)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let g : ℝ → ℝ := fun u ↦ -2 * u ^ 2 / r ^ 2
  have hg_tend : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [g] using ((show Continuous g by dsimp [g]; fun_prop).continuousAt
         (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) ↦
         div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) (pow_ne_zero 2 hr)⟩
  have hexp_slope : Tendsto (fun u ↦ slope Real.exp 0 (g u)) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope.comp hg_tend; rw [Real.exp_zero] at h; exact h
  have hmul := hexp_slope.const_mul ((b / (1 + b)) * (2 / r ^ 2))
  rw [mul_one, show (b / (1 + b)) * (2 / r ^ 2) = 2 * b / ((1 + b) * r ^ 2) by
    by_cases h1b : 1 + b = 0 <;> [simp [h1b]; field_simp [h1b, hr]]] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  have hgu : g u ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) (pow_ne_zero 2 hr)
  simp only [slope_def_field, sub_zero, gaussianField_apply, Real.exp_zero, g]
  field_simp [hu, hr]; ring

/-- Continuity of `gaussianField b r` at `u = 0` expressed as a filter limit for `r ≠ 0`. -/
theorem tendsto_gaussianField_zero (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (gaussianField b r) (𝓝 0) (𝓝 0) := by
  simpa [gaussianField_zero] using (hasDerivAt_gaussianField_zero b hr).continuousAt.tendsto

/-- Global continuity of `gaussianField b r` on `ℝ` for `r ≠ 0`. -/
theorem continuous_gaussianField (b : ℝ) {r : ℝ} (hr : r ≠ 0) : Continuous (gaussianField b r) := by
  rw [continuous_iff_continuousAt]; intro u
  by_cases hu : u = 0
  · subst hu; exact (hasDerivAt_gaussianField_zero b hr).continuousAt
  · exact (show ContinuousAt
      (fun x ↦ (1 / x) * (b / (1 + b)) * (1 - Real.exp (-2 * x ^ 2 / r ^ 2))) u by
        fun_prop (disch := exact hu)).congr (Eventually.of_forall fun _ ↦ rfl)

private theorem exp_neg_sub_quad_nonpos {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - (1 - t + t ^ 2 / 2) ≤ 0 := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2)
  have hderiv : ∀ s, HasDerivAt h (-Real.exp (-s) + (1 - s)) s := fun s ↦
    ((by simpa using ((hasDerivAt_neg s).exp).congr_deriv (by ring) :
        HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-s)) s).sub
      ((((hasDerivAt_id s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
        (by ring : -(1 : ℝ) + (2 : ℝ) * s ^ (2 - 1) / 2 = -(1 - s)))).congr_deriv (by ring)
  exact by
    simpa [h] using (antitone_of_hasDerivAt_nonpos hderiv fun s ↦ by
      change -Real.exp (-s) + (1 - s) ≤ 0; linarith [Real.add_one_le_exp (-s)]) ht

private theorem exp_neg_sub_cubic_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hderiv : ∀ s, HasDerivAt f (-(Real.exp (-s) - (1 - s + s ^ 2 / 2))) s := fun s ↦
    ((by simpa using ((hasDerivAt_neg s).exp).congr_deriv (by ring) :
        HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-s)) s).sub
      (((((hasDerivAt_id s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)).sub
        ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by ring :
          -(1 : ℝ) + (2 : ℝ) * s ^ (2 - 1) / 2 - (3 : ℝ) * s ^ (3 - 1) / 6 =
            -1 + s - s ^ 2 / 2))).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ (hderiv s).hasDerivWithinAt)
    (fun s hs ↦ by linarith [exp_neg_sub_quad_nonpos (Set.mem_Ici.mp (interior_subset hs))])
  simpa [f] using hmono (Set.mem_Ici.mpr le_rfl) ht ht

/-- Fifth-order remainder bound for the cubic polynomial approximation to `gaussianField b r`. -/
theorem gaussianField_cubic_approx_bound {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) :
    ∃ C > 0, ∀ u : ℝ, |u| ≤ r →
      |gaussianField b r u - (b / (1 + b)) * (2 * u / r ^ 2 - 2 * u ^ 3 / r ^ 4)| ≤
        C * |u| ^ 5 := by
  have hb_le : b / (1 + b) ≤ 1 := (div_le_one (by linarith : 0 < 1 + b)).mpr (by linarith)
  have hb_nonneg : 0 ≤ b / (1 + b) := by positivity
  refine ⟨4 / (3 * r ^ 6), by positivity, fun u _ ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp
  · set t : ℝ := 2 * u ^ 2 / r ^ 2; have ht : 0 ≤ t := by positivity
    have hrem : |1 - Real.exp (-t) - (t - t ^ 2 / 2)| ≤ t ^ 3 / 6 := by
      rw [abs_of_nonneg (by linarith [exp_neg_sub_quad_nonpos ht])]
      linarith [exp_neg_sub_cubic_nonneg ht]
    have hid : gaussianField b r u - (b / (1 + b)) * (2 * u / r ^ 2 - 2 * u ^ 3 / r ^ 4) =
        (b / (1 + b)) / u * (1 - Real.exp (-t) - (t - t ^ 2 / 2)) := by
      rw [gaussianField_apply]; dsimp only [t]; field_simp [hu, hr.ne']
    rw [hid, abs_mul, abs_div, abs_of_nonneg hb_nonneg]
    calc (b / (1 + b)) / |u| * |1 - Real.exp (-t) - (t - t ^ 2 / 2)|
        ≤ 1 / |u| * (t ^ 3 / 6) := by gcongr
      _ = 1 / |u| * (4 / (3 * r ^ 6) * |u| ^ 6) := by
          rw [show t ^ 3 / 6 = 4 / (3 * r ^ 6) * |u| ^ 6 by dsimp only [t]; rw [← sq_abs u]; ring]
      _ = 4 / (3 * r ^ 6) * |u| ^ 5 := by have hau : |u| ≠ 0 := abs_ne_zero.mpr hu; field_simp [hau]

/-! ## Gaussian Beam Particle Hamiltonian and Exponential Integral Identities -/

/-- Smooth radial potential of a Gaussian beam defined everywhere via `Real.expIntegralSeries`. -/
noncomputable def gaussianParticlePotential (b r u : ℝ) : ℝ :=
  (b / (1 + b)) * ((Real.eulerMascheroniConstant + Real.log (2 / r ^ 2)) / 2 +
    Real.expIntegralSeries (-2 * u ^ 2 / r ^ 2) / 2)

/-- Defining equation for `gaussianParticlePotential`. -/
theorem gaussianParticlePotential_def : gaussianParticlePotential = fun b r u ↦
    (b / (1 + b)) * ((Real.eulerMascheroniConstant + Real.log (2 / r ^ 2)) / 2 +
      Real.expIntegralSeries (-2 * u ^ 2 / r ^ 2) / 2) := by rfl

/-- Evaluation lemma for `gaussianParticlePotential`. -/
@[simp] theorem gaussianParticlePotential_apply (b r u : ℝ) :
    gaussianParticlePotential b r u =
      (b / (1 + b)) * ((Real.eulerMascheroniConstant + Real.log (2 / r ^ 2)) / 2 +
        Real.expIntegralSeries (-2 * u ^ 2 / r ^ 2) / 2) := by rfl

/-- Value of `gaussianParticlePotential` at `u = 0`. -/
theorem gaussianParticlePotential_zero (b r : ℝ) :
    gaussianParticlePotential b r 0 =
      (b / (1 + b)) * ((Real.eulerMascheroniConstant + Real.log (2 / r ^ 2)) / 2) := by simp

/-- Particle Hamiltonian in a Gaussian beam of radius `r` and space-charge parameter `b`. -/
noncomputable def gaussianParticleHamiltonian (b r : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + z.1 ^ 2 / 2 + gaussianParticlePotential b r z.1

/-- Defining equation for `gaussianParticleHamiltonian`. -/
theorem gaussianParticleHamiltonian_def : gaussianParticleHamiltonian = fun b r z ↦
    z.2 ^ 2 / 2 + z.1 ^ 2 / 2 + gaussianParticlePotential b r z.1 := by rfl

/-- Evaluation lemma for `gaussianParticleHamiltonian`. -/
@[simp] theorem gaussianParticleHamiltonian_apply (b r : ℝ) (z : ℝ × ℝ) :
    gaussianParticleHamiltonian b r z =
      z.2 ^ 2 / 2 + z.1 ^ 2 / 2 + gaussianParticlePotential b r z.1 := by rfl

/-- Equivalence of `gaussianParticlePotential` with `Real.cauchyExpIntegral` for
`r ≠ 0`, `u ≠ 0`. -/
theorem gaussianParticlePotential_eq_cauchyExpIntegral (b : ℝ) {r u : ℝ} (hr : r ≠ 0)
    (hu : u ≠ 0) :
    gaussianParticlePotential b r u =
      (b / (1 + b)) * (Real.cauchyExpIntegral (-2 * u ^ 2 / r ^ 2) / 2 - Real.log |u|) := by
  have harg : -2 * u ^ 2 / r ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) (pow_ne_zero 2 hr)
  have hlog : Real.log |-2 * u ^ 2 / r ^ 2| = Real.log (2 / r ^ 2) + 2 * Real.log |u| := by
    have hr2 : 0 < 2 / r ^ 2 := div_pos (by norm_num) (sq_pos_iff.mpr hr)
    have hu2 : 0 < u ^ 2 := sq_pos_iff.mpr hu
    rw [show -2 * u ^ 2 / r ^ 2 = -(2 / r ^ 2 * u ^ 2) by ring, abs_neg,
      abs_of_pos (mul_pos hr2 hu2), Real.log_mul hr2.ne' hu2.ne', ← sq_abs u,
      Real.log_pow, Nat.cast_ofNat]
  rw [gaussianParticlePotential_apply, Real.cauchyExpIntegral_of_ne_zero harg, hlog]; ring

/-- Equivalence of `gaussianParticlePotential` with `Real.cauchyExpIntegral` for
`r ≠ 0`, `u > 0`. -/
theorem gaussianParticlePotential_eq_cauchyExpIntegral_of_pos (b : ℝ) {r u : ℝ} (hr : r ≠ 0)
    (hu : 0 < u) :
    gaussianParticlePotential b r u =
      (b / (1 + b)) * (Real.cauchyExpIntegral (-2 * u ^ 2 / r ^ 2) / 2 - Real.log u) := by
  rw [gaussianParticlePotential_eq_cauchyExpIntegral b hr hu.ne', abs_of_pos hu]

/-- Equivalence of `gaussianParticlePotential` with `Real.expIntegralE1` for
`r ≠ 0`, `u ≠ 0`. -/
theorem gaussianParticlePotential_eq_expIntegralE1 (b : ℝ) {r u : ℝ} (hr : r ≠ 0) (hu : u ≠ 0) :
    gaussianParticlePotential b r u =
      (b / (1 + b)) * (-Real.expIntegralE1 (2 * u ^ 2 / r ^ 2) / 2 - Real.log |u|) := by
  rw [gaussianParticlePotential_eq_cauchyExpIntegral b hr hu,
    show -2 * u ^ 2 / r ^ 2 = -(2 * u ^ 2 / r ^ 2) by ring,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity)]

/-- Literal exponential-integral form of `gaussianParticleHamiltonian b r (u, p_u) + T`. -/
theorem gaussianParticleHamiltonian_eq_literal_Ei (b : ℝ) {r u : ℝ} (p_u T : ℝ)
    (hr : r ≠ 0) (hu : u ≠ 0) :
    gaussianParticleHamiltonian b r (u, p_u) + T =
      p_u ^ 2 / 2 + u ^ 2 / 2 + T +
        (b / (1 + b)) * (Real.cauchyExpIntegral (-2 * u ^ 2 / r ^ 2) / 2 - Real.log |u|) := by
  rw [gaussianParticleHamiltonian_apply, gaussianParticlePotential_eq_cauchyExpIntegral b hr hu]
  dsimp only; ring

/-- Action-angle substitution into the extended Gaussian-beam particle Hamiltonian. -/
theorem gaussianParticleHamiltonian_actionAngle_eq (b : ℝ) {r φ Φ ξ Ξ : ℝ} (hΦ : 0 < Φ)
    (hr : r ≠ 0) (hsin : Real.sin (φ + coreOmega b * ξ / 2) ≠ 0) :
    gaussianParticleHamiltonian b r
        (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)) +
        (Ξ - coreOmega b / 2 * Φ) =
      (1 - coreOmega b / 2) * Φ + Ξ -
        b * Real.log |Real.sqrt (2 * Φ) * Real.sin (φ + coreOmega b * ξ / 2)| / (1 + b) +
        b / (2 * (1 + b)) *
          Real.cauchyExpIntegral (-4 * Φ * Real.sin (φ + coreOmega b * ξ / 2) ^ 2 / r ^ 2) := by
  set θ : ℝ := φ + coreOmega b * ξ / 2
  have hu_ne : Real.sqrt (2 * Φ) * Real.sin θ ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' hsin
  have hosc : (TauCeti.oscillatorActionAngle 1 1 (θ, Φ)).2 ^ 2 / 2 +
      (TauCeti.oscillatorActionAngle 1 1 (θ, Φ)).1 ^ 2 / 2 = Φ := by
    have hH := TauCeti.oscillatorHamiltonian_oscillatorActionAngle one_pos one_pos
      (y := (θ, Φ)) hΦ.le
    rw [TauCeti.oscillatorHamiltonian_apply] at hH; simpa [one_mul, mul_one, div_one] using hH
  have hfst : (TauCeti.oscillatorActionAngle 1 1 (θ, Φ)).1 = Real.sqrt (2 * Φ) * Real.sin θ := by
    simp [TauCeti.oscillatorActionAngle_apply]
  have harg : -2 * (Real.sqrt (2 * Φ) * Real.sin θ) ^ 2 / r ^ 2 =
      -4 * Φ * Real.sin θ ^ 2 / r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [gaussianParticleHamiltonian_apply, hosc, hfst,
    gaussianParticlePotential_eq_cauchyExpIntegral b hr hu_ne, harg]
  by_cases h1b : 1 + b = 0 <;> [simp [h1b]; (field_simp [h1b]; ring)]

/-- Everywhere-valid derivative of `gaussianParticlePotential b r` for `r ≠ 0`. -/
theorem hasDerivAt_gaussianParticlePotential (b : ℝ) {r : ℝ} (hr : r ≠ 0) (u : ℝ) :
    HasDerivAt (gaussianParticlePotential b r) (-gaussianField b r u) u := by
  have hcomp := (Real.differentiable_expIntegralSeries (-2 * u ^ 2 / r ^ 2)).hasDerivAt.comp u
    ((((hasDerivAt_pow 2 u).const_mul (-2 : ℝ)).div_const (r ^ 2)).congr_deriv
      (by ring : -2 * ((2 : ℝ) * u ^ (2 - 1)) / r ^ 2 = -4 * u / r ^ 2))
  have hpot := (((hcomp.div_const 2).const_add
    ((Real.eulerMascheroniConstant + Real.log (2 / r ^ 2)) / 2)).const_mul (b / (1 + b)))
  refine (hpot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [gaussianParticlePotential_apply, Function.comp_apply])).congr_deriv ?_
  by_cases hu : u = 0
  · subst hu; simp
  · have hmul := Real.mul_deriv_expIntegralSeries (-2 * u ^ 2 / r ^ 2)
    have hderiv : deriv Real.expIntegralSeries (-2 * u ^ 2 / r ^ 2) =
        (Real.exp (-2 * u ^ 2 / r ^ 2) - 1) / (-2 * u ^ 2 / r ^ 2) :=
      eq_div_of_mul_eq (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))
        (pow_ne_zero 2 hr)) (by linarith)
    rw [gaussianField_apply, hderiv]; field_simp [hu, hr]; ring

/-- Fréchet derivative of `gaussianParticleHamiltonian b r` on all of `ℝ × ℝ` for `r ≠ 0`. -/
theorem hasFDerivAt_gaussianParticleHamiltonian (b : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ × ℝ) :
    HasFDerivAt (gaussianParticleHamiltonian b r)
      ((innerSL ℝ (z.1 - gaussianField b r z.1)).coprod (innerSL ℝ z.2)) z := by
  have hx : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + gaussianParticlePotential b r x)
      (z.1 - gaussianField b r z.1) z.1 :=
    ((((hasDerivAt_pow 2 z.1).div_const 2).congr_deriv (by ring)).fun_add
      (hasDerivAt_gaussianParticlePotential b hr z.1)).congr_deriv (by ring)
  have hsum := ((((hasDerivAt_pow 2 z.2).div_const 2).congr_deriv (by ring :
    (2 : ℝ) * z.2 ^ (2 - 1) / 2 = z.2)).hasFDerivAt.comp z hasFDerivAt_snd).add
    (hx.hasFDerivAt.comp z hasFDerivAt_fst)
  rw [show ((fun y : ℝ ↦ y ^ 2 / 2) ∘ Prod.snd +
      (fun x : ℝ ↦ x ^ 2 / 2 + gaussianParticlePotential b r x) ∘ Prod.fst) =
      gaussianParticleHamiltonian b r from
    funext fun w ↦ by simp only [gaussianParticleHamiltonian_apply, Pi.add_apply,
      Function.comp_apply]; ring] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_)
  simp [mul_comm]; ring

/-- Hamilton's equations for `gaussianParticleHamiltonian b r` under `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_gaussianParticleHamiltonian (b : ℝ) {r : ℝ} (hr : r ≠ 0)
    (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianParticleHamiltonian b r) z =
      (z.2, -z.1 + gaussianField b r z.1) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_gaussianParticleHamiltonian b hr z)]
  exact Prod.ext rfl (by dsimp; ring)

/-- Sixth-order remainder bound between `gaussianParticleHamiltonian` (shifted to vanish at `u = 0`)
and `gaussianQuarticHamiltonian` on `|z.1| ≤ r`. -/
theorem gaussianParticleHamiltonian_sub_quartic_bound {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) :
    ∃ C > 0, ∀ z : ℝ × ℝ, |z.1| ≤ r →
      |(gaussianParticleHamiltonian b r z - gaussianParticlePotential b r 0) -
        gaussianQuarticHamiltonian b r z| ≤ C * z.1 ^ 6 := by
  obtain ⟨C, hC, hbound⟩ := gaussianField_cubic_approx_bound hb hr
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ (gaussianParticlePotential b r u - gaussianParticlePotential b r 0) +
    (b / (1 + b)) * (u ^ 2 / r ^ 2 - u ^ 4 / (2 * r ^ 4))
  have hderiv : ∀ t, HasDerivAt g
      (-(gaussianField b r t - (b / (1 + b)) * (2 * t / r ^ 2 - 2 * t ^ 3 / r ^ 4))) t := by
    intro t
    have h2 := ((hasDerivAt_pow 2 t).div_const (r ^ 2)).congr_deriv (by ring :
      (2 : ℝ) * t ^ (2 - 1) / r ^ 2 = 2 * t / r ^ 2)
    have h4 := ((hasDerivAt_pow 4 t).div_const (2 * r ^ 4)).congr_deriv (by ring :
      (4 : ℝ) * t ^ (4 - 1) / (2 * r ^ 4) = 2 * t ^ 3 / r ^ 4)
    exact (((hasDerivAt_gaussianParticlePotential b hr.ne' t).sub_const
      (gaussianParticlePotential b r 0)).fun_add
        ((h2.fun_sub h4).const_mul (b / (1 + b)))).congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      calc |gaussianField b r t - (b / (1 + b)) * (2 * t / r ^ 2 - 2 * t ^ 3 / r ^ 4)|
          ≤ C * |t| ^ 5 := hbound t ((abs_le.mpr ⟨ht.1, ht.2⟩).trans hz)
        _ ≤ C * |z.1| ^ 5 := by have := abs_le.mpr ⟨ht.1, ht.2⟩; gcongr)
    (convex_Icc (-|z.1|) |z.1|)
    ⟨by linarith [abs_nonneg z.1], abs_nonneg z.1⟩ ⟨neg_abs_le z.1, le_abs_self z.1⟩
  rw [show (gaussianParticleHamiltonian b r z - gaussianParticlePotential b r 0) -
      gaussianQuarticHamiltonian b r z = g z.1 by
    simp only [gaussianParticleHamiltonian_apply, gaussianQuarticHamiltonian_apply, g]; ring]
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |g z.1| ≤ C * |z.1| ^ 5 * |z.1| := hmvt
    _ = C * (|z.1| ^ 2) ^ 3 := by ring
    _ = C * z.1 ^ 6 := by rw [sq_abs]; ring

/-! ## Direct Cycle Averaging -/

/-- Anharmonic pulsating core radius `r(t) = 1 + ρ(t)` initialized at core minimum (`φ = π`). -/
noncomputable def coreAnharmonicRadius (b Δ t : ℝ) : ℝ :=
  1 + coreAnharmonicSolution b Δ Real.pi t

/-- Defining equation for `coreAnharmonicRadius`. -/
theorem coreAnharmonicRadius_def :
    coreAnharmonicRadius = fun b Δ t ↦ 1 + coreAnharmonicSolution b Δ Real.pi t := by rfl

/-- Evaluation lemma for `coreAnharmonicRadius`. -/
@[simp] theorem coreAnharmonicRadius_apply (b Δ t : ℝ) :
    coreAnharmonicRadius b Δ t = 1 + coreAnharmonicSolution b Δ Real.pi t := by rfl

/-- Strict positivity of `coreAnharmonicRadius b Δ t` for `b ≥ 0` and `|Δ| ≤ 0.4`. -/
theorem coreAnharmonicRadius_pos {b Δ : ℝ} (_hb : 0 ≤ b) (hΔ : |Δ| ≤ 0.4) (t : ℝ) :
    0 < coreAnharmonicRadius b Δ t := by
  have hpert : 0 ≤ anharmonicPerturb b Δ Real.pi t := by
    rw [anharmonicPerturb_apply]
    have hcos : Real.cos (2 * (coreOmega b * t + Real.pi)) ≤ 1 := Real.cos_le_one _
    rw [show Δ ^ 2 / (2 * coreOmega b ^ 2) -
        Δ ^ 2 / (6 * coreOmega b ^ 2) * Real.cos (2 * (coreOmega b * t + Real.pi)) =
        Δ ^ 2 / (6 * coreOmega b ^ 2) * (3 - Real.cos (2 * (coreOmega b * t + Real.pi))) by ring]
    exact mul_nonneg (by positivity) (by linarith)
  have hlin : -|Δ| ≤ Δ * Real.cos (coreOmega b * t + Real.pi) :=
    (abs_le.mp ((abs_mul Δ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg Δ) (Real.abs_cos_le_one _)))).1
  rw [coreAnharmonicRadius_apply, coreAnharmonicSolution_apply]
  have hnonneg : 0 ≤ coreZeta b ^ 2 * anharmonicPerturb b Δ Real.pi t :=
    mul_nonneg (sq_nonneg _) hpert
  linarith [abs_le.mp hΔ]

/-- Direct cycle-averaged Gaussian particle Hamiltonian over one radial pulsation period. -/
noncomputable def gaussianAveragedHamiltonian (b Δ φ Φ : ℝ) : ℝ :=
  (coreOmega b / (2 * Real.pi)) *
    ∫ ξ in (0 : ℝ)..(2 * Real.pi / coreOmega b),
      (gaussianParticleHamiltonian b (coreAnharmonicRadius b Δ ξ)
          (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)) -
        (coreOmega b / 2) * Φ)

/-- Defining equation for `gaussianAveragedHamiltonian`. -/
theorem gaussianAveragedHamiltonian_def : gaussianAveragedHamiltonian = fun b Δ φ Φ ↦
    (coreOmega b / (2 * Real.pi)) *
      ∫ ξ in (0 : ℝ)..(2 * Real.pi / coreOmega b),
        (gaussianParticleHamiltonian b (coreAnharmonicRadius b Δ ξ)
            (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)) -
          (coreOmega b / 2) * Φ) := by rfl

/-- Evaluation lemma for `gaussianAveragedHamiltonian`. -/
@[simp] theorem gaussianAveragedHamiltonian_apply (b Δ φ Φ : ℝ) :
    gaussianAveragedHamiltonian b Δ φ Φ =
      (coreOmega b / (2 * Real.pi)) *
        ∫ ξ in (0 : ℝ)..(2 * Real.pi / coreOmega b),
          (gaussianParticleHamiltonian b (coreAnharmonicRadius b Δ ξ)
              (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)) -
            (coreOmega b / 2) * Φ) := by rfl

/-- Interval integrability of the cycle-averaging integrand for `b ≥ 0`, `|Δ| ≤ 0.4`, `Φ ≥ 0`. -/
theorem intervalIntegrable_gaussianAveragedIntegrand {b Δ : ℝ} (hb : 0 ≤ b) (hΔ : |Δ| ≤ 0.4)
    (φ : ℝ) {Φ : ℝ} (hΦ : 0 ≤ Φ) :
    IntervalIntegrable
      (fun ξ ↦ gaussianParticleHamiltonian b (coreAnharmonicRadius b Δ ξ)
          (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)) -
        (coreOmega b / 2) * Φ)
      volume 0 (2 * Real.pi / coreOmega b) := by
  let rf : ℝ → ℝ := coreAnharmonicRadius b Δ
  let uf : ℝ → ℝ := fun ξ ↦ Real.sqrt (2 * Φ) * Real.sin (φ + coreOmega b * ξ / 2)
  have hcr : Continuous rf := by
    simp only [rf, coreAnharmonicRadius_def, coreAnharmonicSolution_def, anharmonicPerturb_def]
    fun_prop
  have hr_ne : ∀ ξ : ℝ, rf ξ ≠ 0 := fun ξ ↦ (coreAnharmonicRadius_pos hb hΔ ξ).ne'
  have hclog : Continuous (fun ξ ↦ Real.log (2 / (rf ξ) ^ 2)) :=
    Continuous.log (continuous_const.div (hcr.pow 2) fun ξ ↦ pow_ne_zero 2 (hr_ne ξ))
      fun ξ ↦ div_ne_zero (by norm_num) (pow_ne_zero 2 (hr_ne ξ))
  have hcS : Continuous (fun ξ ↦ Real.expIntegralSeries (-2 * (uf ξ) ^ 2 / (rf ξ) ^ 2)) :=
    Real.differentiable_expIntegralSeries.continuous.comp
      ((continuous_const.mul ((continuous_const.mul (by fun_prop)).pow 2)).div (hcr.pow 2)
        fun ξ ↦ pow_ne_zero 2 (hr_ne ξ))
  have hcont : Continuous (fun ξ ↦ (1 - coreOmega b / 2) * Φ + (b / (1 + b)) *
      ((Real.eulerMascheroniConstant + Real.log (2 / (rf ξ) ^ 2)) / 2 +
        Real.expIntegralSeries (-2 * (uf ξ) ^ 2 / (rf ξ) ^ 2) / 2)) :=
    continuous_const.add (continuous_const.mul ((continuous_const.add hclog).div_const 2 |>.add
      (hcS.div_const 2)))
  refine (hcont.intervalIntegrable 0 (2 * Real.pi / coreOmega b)).congr fun ξ _ ↦ ?_
  have hosc : (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)).2 ^ 2 / 2 +
      (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)).1 ^ 2 / 2 = Φ := by
    have hH := TauCeti.oscillatorHamiltonian_oscillatorActionAngle one_pos one_pos
      (y := (φ + coreOmega b * ξ / 2, Φ)) hΦ
    rw [TauCeti.oscillatorHamiltonian_apply] at hH; simpa [one_mul, mul_one, div_one] using hH
  rw [gaussianParticleHamiltonian_apply, hosc, show
      (TauCeti.oscillatorActionAngle 1 1 (φ + coreOmega b * ξ / 2, Φ)).1 = uf ξ by
    simp [uf, TauCeti.oscillatorActionAngle_apply], gaussianParticlePotential_apply]
  dsimp only [rf, uf]; ring

/-! ## Linearized Variational Equations and MEGNO -/

/-- Radial second partial derivative `∂²H_p/∂u²` of the `r = 1` Gaussian Hamiltonian at `u ≠ 0`. -/
noncomputable def gaussianRadialSecondDeriv (b u : ℝ) : ℝ :=
  1 + (b / (1 + b)) * (Real.exp (-2 * u ^ 2) * (Real.exp (2 * u ^ 2) - 4 * u ^ 2 - 1) / u ^ 2)

/-- Defining equation for `gaussianRadialSecondDeriv`. -/
theorem gaussianRadialSecondDeriv_def : gaussianRadialSecondDeriv = fun b u ↦
    1 + (b / (1 + b)) *
      (Real.exp (-2 * u ^ 2) * (Real.exp (2 * u ^ 2) - 4 * u ^ 2 - 1) / u ^ 2) := by rfl

/-- Evaluation lemma for `gaussianRadialSecondDeriv`. -/
@[simp] theorem gaussianRadialSecondDeriv_apply (b u : ℝ) :
    gaussianRadialSecondDeriv b u =
      1 + (b / (1 + b)) *
        (Real.exp (-2 * u ^ 2) * (Real.exp (2 * u ^ 2) - 4 * u ^ 2 - 1) / u ^ 2) := by rfl

/-- Radial derivative of `x ↦ x - gaussianField b 1 x` at `u ≠ 0`. -/
theorem hasDerivAt_gaussianForce (b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x ↦ x - gaussianField b 1 x) (gaussianRadialSecondDeriv b u) u := by
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-2 * x ^ 2))
      (4 * u * Real.exp (-2 * u ^ 2)) u :=
    ((((hasDerivAt_pow 2 u).const_mul (-2 : ℝ)).congr_deriv
      (by ring : -2 * ((2 : ℝ) * u ^ (2 - 1)) = -4 * u)).exp.const_sub 1).congr_deriv (by ring)
  have hsub := (hasDerivAt_id' u).fun_sub
    ((hexp.fun_mul (hasDerivAt_inv hu)).const_mul (b / (1 + b)))
  have hev : (fun x : ℝ ↦ x - b / (1 + b) * ((1 - Real.exp (-2 * x ^ 2)) * x⁻¹)) =
      fun x ↦ x - gaussianField b 1 x := by
    funext x; simp only [gaussianField_apply, one_pow, div_one]; ring
  rw [hev] at hsub
  refine hsub.congr_deriv ?_
  rw [gaussianRadialSecondDeriv_apply, show (-2 * u ^ 2 : ℝ) = -(2 * u ^ 2) by ring, Real.exp_neg]
  field_simp [hu, Real.exp_ne_zero (2 * u ^ 2)]; ring

/-- Radial derivative of `x ↦ x - gaussianField b 1 x` at `u = 0`. -/
theorem hasDerivAt_gaussianForce_zero (b : ℝ) :
    HasDerivAt (fun x ↦ x - gaussianField b 1 x) (1 - 2 * b / (1 + b)) 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).fun_sub (hasDerivAt_gaussianField_zero b one_ne_zero)

/-- Linearized variational Jacobian matrix of Hamilton's equations for `r = 1`. -/
noncomputable def gaussianVariationalMatrix (b u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else (if j = 0 then
      -(if u = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b u) else 0)

/-- Defining equation for `gaussianVariationalMatrix`. -/
theorem gaussianVariationalMatrix_def : gaussianVariationalMatrix = fun b u ↦
    Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then 1 else 0)
      else (if j = 0 then
        -(if u = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b u) else 0) := by rfl

/-- Evaluation lemma for `gaussianVariationalMatrix`. -/
@[simp] theorem gaussianVariationalMatrix_apply (b u : ℝ) (i j : Fin 2) :
    gaussianVariationalMatrix b u i j =
      if i = 0 then (if j = 1 then 1 else 0)
      else (if j = 0 then
        -(if u = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b u) else 0) := by rfl

/-- Action of the Fréchet derivative of the Hamiltonian vector field of
`gaussianParticleHamiltonian b 1` at `(u, p_u)` on variational displacements `(δu, δp_u)`. -/
theorem hasFDerivAt_hamiltonianVectorField_gaussianParticleHamiltonian (b u p_u : ℝ) :
    let D : ℝ := if u = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b u
    HasFDerivAt
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianParticleHamiltonian b 1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(D • ContinuousLinearMap.fst ℝ ℝ ℝ))) (u, p_u) := by
  intro D
  have hd : HasDerivAt (fun x ↦ x - gaussianField b 1 x) D u := by
    by_cases hu : u = 0
    · subst hu; simpa [D] using hasDerivAt_gaussianForce_zero b
    · simpa [D, hu] using hasDerivAt_gaussianForce b hu
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ -(z.1 - gaussianField b 1 z.1))
      (-(D • ContinuousLinearMap.fst ℝ ℝ ℝ)) (u, p_u) :=
    ((hd.hasFDerivAt.comp (u, p_u)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, p_u)))).neg).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul, mul_comm])
  have hfun : (fun z : ℝ × ℝ ↦ (z.2, -(z.1 - gaussianField b 1 z.1))) =
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianParticleHamiltonian b 1) := funext fun z ↦ by
    rw [hamiltonianVectorField_gaussianParticleHamiltonian b one_ne_zero z]
    exact Prod.ext rfl (by ring)
  rw [← hfun]
  exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, p_u))).prodMk hfst

/-- Jacobian matrix of `hamiltonianVectorField (gaussianParticleHamiltonian b 1)` at `(u, p_u)`
equals `gaussianVariationalMatrix b u`. -/
theorem fderiv_hamiltonianVectorField_gaussianParticleHamiltonian (b u p_u : ℝ) :
    let e : Fin 2 → ℝ × ℝ := fun i ↦ if i = 0 then (1, 0) else (0, 1)
    let coord : Fin 2 → ℝ × ℝ → ℝ := fun i w ↦ if i = 0 then w.1 else w.2
    Matrix.of (fun i j ↦ coord i (fderiv ℝ
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianParticleHamiltonian b 1)) (u, p_u) (e j))) =
      gaussianVariationalMatrix b u := by
  intro e coord
  rw [(hasFDerivAt_hamiltonianVectorField_gaussianParticleHamiltonian b u p_u).fderiv]
  ext i j
  by_cases hu : u = 0 <;> fin_cases i <;> fin_cases j <;>
    simp [e, coord, hu, gaussianVariationalMatrix_apply]

/-- Mean Exponential Growth factor of Nearby Orbits (MEGNO) `Y(t)` of separation `ν`. -/
noncomputable def megno (ν : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / t) * ∫ s in (0 : ℝ)..t, (deriv ν s / ν s) * s

/-- Defining equation for `megno`. -/
theorem megno_def :
    megno = fun ν t ↦ (2 / t) * ∫ s in (0 : ℝ)..t, (deriv ν s / ν s) * s := by rfl

/-- Evaluation lemma for `megno`. -/
@[simp] theorem megno_apply (ν : ℝ → ℝ) (t : ℝ) :
    megno ν t = (2 / t) * ∫ s in (0 : ℝ)..t, (deriv ν s / ν s) * s := by rfl

/-- Running time-average `Ȳ(t)` of MEGNO for separation `ν`. -/
noncomputable def megnoAvg (ν : ℝ → ℝ) (t : ℝ) : ℝ := (1 / t) * ∫ s in (0 : ℝ)..t, megno ν s

/-- Defining equation for `megnoAvg`. -/
theorem megnoAvg_def : megnoAvg = fun ν t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, megno ν s := by rfl

/-- Evaluation lemma for `megnoAvg`. -/
@[simp] theorem megnoAvg_apply (ν : ℝ → ℝ) (t : ℝ) :
    megnoAvg ν t = (1 / t) * ∫ s in (0 : ℝ)..t, megno ν s := by rfl

private theorem megno_exp_deriv {ν : ℝ → ℝ} {ν₀ lam : ℝ} (hν₀ : 0 < ν₀)
    (hν : ∀ s, ν s = ν₀ * Real.exp (lam * s)) (x : ℝ) : deriv ν x / ν x = lam := by
  have hd : HasDerivAt ν (ν₀ * (lam * Real.exp (lam * x))) x := by
    rw [show ν = fun y ↦ ν₀ * Real.exp (lam * y) from funext hν]
    simpa [mul_comm, mul_assoc] using
      ((by simpa using (hasDerivAt_id x).const_mul lam :
        HasDerivAt (fun y : ℝ ↦ lam * y) lam x).exp).const_mul ν₀
  rw [hd.deriv, hν]; field_simp [hν₀.ne', Real.exp_ne_zero (lam * x)]

private theorem megno_exp_all {ν : ℝ → ℝ} {ν₀ lam : ℝ} (hν₀ : 0 < ν₀)
    (hν : ∀ s, ν s = ν₀ * Real.exp (lam * s)) (s : ℝ) : megno ν s = lam * s := by
  rw [megno_apply, show (fun x ↦ (deriv ν x / ν x) * x) = fun x ↦ lam * x from
    funext fun x ↦ by rw [megno_exp_deriv hν₀ hν x],
    intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
  by_cases hs : s = 0 <;> [simp [hs]; field_simp [hs]]

/-- For an exponentially diverging shadow separation `ν(s) = ν₀ exp(λ s)`, `Y(t) = λ t`. -/
theorem megno_exp {ν : ℝ → ℝ} {ν₀ lam t : ℝ} (hν₀ : 0 < ν₀) (ht : 0 < t)
    (hν : ∀ s, ν s = ν₀ * Real.exp (lam * s)) : megno ν t = lam * t := by
  rw [megno_apply, show (fun x ↦ (deriv ν x / ν x) * x) = fun x ↦ lam * x from
    funext fun x ↦ by rw [megno_exp_deriv hν₀ hν x],
    intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
  field_simp [ht.ne']

/-- For an exponentially diverging shadow separation `ν(s) = ν₀ exp(λ s)`, `Ȳ(t) = λ t / 2`. -/
theorem megnoAvg_exp {ν : ℝ → ℝ} {ν₀ lam t : ℝ} (hν₀ : 0 < ν₀) (ht : 0 < t)
    (hν : ∀ s, ν s = ν₀ * Real.exp (lam * s)) : megnoAvg ν t = lam * t / 2 := by
  rw [megnoAvg_apply, show (fun s ↦ megno ν s) = fun s ↦ lam * s from
    funext (megno_exp_all hν₀ hν),
    intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
  field_simp [ht.ne']

/-- For a linearly diverging regular separation `ν(s) = c s`, `Y(t) = 2` for all `t > 0`. -/
theorem megno_linear {ν : ℝ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hν : ∀ s, ν s = c * s) : megno ν t = 2 := by
  have hd : ∀ s, deriv ν s = c := fun s ↦ by rw [show ν = fun x ↦ c * x from funext hν]; simp
  have heq : Set.EqOn (fun s ↦ (deriv ν s / ν s) * s) (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 t) :=
    fun s hs ↦ by dsimp only; rw [hd s, hν s]; field_simp [hc.ne', hs.1.ne']
  rw [megno_apply, intervalIntegral.integral_of_le ht.le,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one]
  field_simp [ht.ne']

/-- For a linearly diverging regular separation `ν(s) = c s`, `Ȳ(t) = 2` for all `t > 0`. -/
theorem megnoAvg_linear {ν : ℝ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hν : ∀ s, ν s = c * s) : megnoAvg ν t = 2 := by
  rw [megnoAvg_apply, intervalIntegral.integral_of_le ht.le,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      (fun s hs ↦ megno_linear hc hs.1 hν : Set.EqOn (megno ν) (fun _ ↦ (2 : ℝ)) (Set.Ioc 0 t)),
    ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  field_simp [ht.ne']

end Papers.arxiv_2111_09843
