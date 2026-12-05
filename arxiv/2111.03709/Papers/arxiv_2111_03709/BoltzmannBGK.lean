module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.HyQMOMSystem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Smooth


/-!
# 1D1V Boltzmann–BGK Equation and HyQMOM–BGK System

Formalizes Sections 7.1–7.2 (`numerics_bgk.tex:1-124`) of Johnson, Rossmanith, and Vaughan
(`arXiv:2111.03709`):
1. 1D1V Boltzmann–BGK equation (`(7.1)`), Maxwellian moments (`(7.2)`), moment hierarchy, and
   collision invariants for `l ≤ 2`.
2. HyQMOM–BGK system (`(7.4)`–`(7.6)`), similarity identity, equilibrium characterization,
   definition of asymptotic preservation (`IsAsymptoticPreserving`), Chapman–Enskog identity
   `chapmanEnskog_bgk_heatFlux_coeff`, and errata disproofs for `numerics_bgk.tex:80` and
   `numerics_bgk.tex:94,98`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped Matrix Topology NNReal

namespace Papers.arxiv_2111_03709

/-! ### Private Helpers -/

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private lemma integrable_pow_mul_gaussianPDFReal'' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal μ v x) := by
  have hint := TauCeti.integrable_pow_gaussianReal μ v k
  rw [gaussianReal_of_var_ne_zero μ hv, integrable_withDensity_iff (measurable_gaussianPDF μ v)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  simp only [toReal_gaussianPDF] at hint
  exact (show (fun x ↦ x ^ k * gaussianPDFReal μ v x) =
    fun x ↦ gaussianPDFReal μ v x • x ^ k from funext fun x ↦ by rw [smul_eq_mul, mul_comm]) ▸
    hint

private lemma integral_pow_mul_gaussianPDFReal'' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    ∫ x : ℝ, x ^ k * gaussianPDFReal μ v x = ∫ x : ℝ, x ^ k ∂gaussianReal μ v := by
  rw [integral_gaussianReal_eq_integral_smul hv]; congr with x; rw [smul_eq_mul, mul_comm]

private lemma integrable_pow_mul_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hT : 0 < T) (k : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ k * maxwellianPDF ρ u T v) := by
  have hv_ne : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  simpa only [maxwellianPDF_def, mul_left_comm] using
    (integrable_pow_mul_gaussianPDFReal'' u hv_ne k).const_mul ρ

private lemma deriv_integral_mul_weight_bgk {g : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {z₀ : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 z₀)
    (hg_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun v ↦ w v * g z v))
    (hg_int : Integrable (fun v ↦ w v * g z₀ v))
    (hg'_meas : AEStronglyMeasurable (fun v ↦ w v * deriv (fun z ↦ g z v) z₀))
    {B : ℝ → ℝ} (hB_int : Integrable B)
    (hB : ∀ᵐ v, ∀ z ∈ U, ‖w v * deriv (fun ζ ↦ g ζ v) z‖ ≤ B v)
    (hdiff : ∀ z ∈ U, ∀ v : ℝ, DifferentiableAt ℝ (fun ζ ↦ g ζ v) z) :
    Integrable (fun v ↦ w v * deriv (fun z ↦ g z v) z₀) ∧
      deriv (fun z ↦ ∫ v, w v * g z v) z₀ = ∫ v, w v * deriv (fun z ↦ g z v) z₀ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z v ↦ w v * g z v) (F' := fun z v ↦ w v * deriv (fun ζ ↦ g ζ v) z)
    (bound := B) hU hg_meas hg_int hg'_meas hB hB_int
    (ae_of_all _ fun v z hz ↦ (hdiff z hz v).hasDerivAt.const_mul (w v))
  exact ⟨h.1, h.2.deriv⟩

/-! ### 1. 1D1V Boltzmann–BGK & Maxwellian Moments (`numerics_bgk.tex:16–35`) -/

section BoltzmannBGK

/-- Classical solution to the 1D1V Boltzmann–BGK equation
`∂_t f + v ∂_x f = (1 / ε)(M(f) - f)` on `(0, ∞) × ℝ²` (`(7.1)` in `numerics_bgk.tex:20`). -/
def IsClassicalBoltzmannBGK1DSolution (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x v : ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : ℝ,
    0 < densityFromDist (f t x) ∧ 0 < pressureFromDist (f t x) ∧
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
    deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x =
      (1 / ε) * (maxwellianPDF (densityFromDist (f t x)) (velocityFromDist (f t x))
        (temperatureFromDist (f t x)) v - f t x v)

theorem isClassicalBoltzmannBGK1DSolution_def (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalBoltzmannBGK1DSolution ε f =
      ((∀ t ≥ 0, ∀ x v : ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : ℝ,
        0 < densityFromDist (f t x) ∧ 0 < pressureFromDist (f t x) ∧
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x =
          (1 / ε) * (maxwellianPDF (densityFromDist (f t x)) (velocityFromDist (f t x))
            (temperatureFromDist (f t x)) v - f t x v)) := by rfl

@[simp, grind =] theorem isClassicalBoltzmannBGK1DSolution_iff (ε : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalBoltzmannBGK1DSolution ε f ↔
      (∀ t ≥ 0, ∀ x v : ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : ℝ,
        0 < densityFromDist (f t x) ∧ 0 < pressureFromDist (f t x) ∧
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x =
          (1 / ε) * (maxwellianPDF (densityFromDist (f t x)) (velocityFromDist (f t x))
            (temperatureFromDist (f t x)) v - f t x v) := by rfl

/-- Density of a Maxwellian `maxwellianPDF ρ u T` with `0 < T` equals `ρ`. -/
@[simp] theorem densityFromDist_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hT : 0 < T) :
    densityFromDist (maxwellianPDF ρ u T) = ρ := by
  have hv_ne : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  rw [densityFromDist_def]
  simp_rw [maxwellianPDF_def]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one u hv_ne, mul_one]

/-- Velocity of `maxwellianPDF ρ u T` with `ρ ≠ 0` and `0 < T` equals `u`. -/
@[simp] theorem velocityFromDist_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hρ : ρ ≠ 0) (hT : 0 < T) :
    velocityFromDist (maxwellianPDF ρ u T) = u := by
  have hv_ne : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  rw [velocityFromDist_def, densityFromDist_maxwellianPDF u hT]
  simp_rw [maxwellianPDF_def]
  have heq : (fun v : ℝ ↦ v * (ρ * gaussianPDFReal u T.toNNReal v)) =
      fun v ↦ ρ * (v ^ 1 * gaussianPDFReal u T.toNNReal v) := funext fun v ↦ by ring
  rw [heq, integral_const_mul, integral_pow_mul_gaussianPDFReal'' u hv_ne 1]
  simp_rw [pow_one, integral_id_gaussianReal]; field_simp [hρ]

/-- Pressure of `maxwellianPDF ρ u T` with `ρ ≠ 0` and `0 < T` equals `ρ * T`. -/
@[simp] theorem pressureFromDist_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hρ : ρ ≠ 0) (hT : 0 < T) :
    pressureFromDist (maxwellianPDF ρ u T) = ρ * T := by
  have hv_ne : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  have hv_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  rw [pressureFromDist_def, velocityFromDist_maxwellianPDF u hρ hT]
  simp_rw [maxwellianPDF_def]
  have heq : (fun v : ℝ ↦ (v - u) ^ 2 * (ρ * gaussianPDFReal u T.toNNReal v)) =
      fun v ↦ ρ * (gaussianPDFReal u T.toNNReal v • (v - u) ^ 2) :=
    funext fun v ↦ by rw [smul_eq_mul]; ring
  rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv_ne]
  have hcm2 := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal u T.toNNReal 1
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    pow_one, Nat.reduceSub, mul_one, hv_coe] at hcm2
  norm_num [Nat.doubleFactorial] at hcm2
  exact congrArg (ρ * ·) hcm2

/-- Heat flux of `maxwellianPDF ρ u T` (`0 < ρ, 0 < T`) vanishes. -/
@[simp] theorem heatFluxFromDist_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    heatFluxFromDist (maxwellianPDF ρ u T) = 0 := by
  have hdens : 0 < densityFromDist (maxwellianPDF ρ u T) := by
    rw [densityFromDist_maxwellianPDF u hT]; exact hρ
  have hpres : 0 < pressureFromDist (maxwellianPDF ρ u T) := by
    rw [pressureFromDist_maxwellianPDF u hρ.ne' hT]; exact mul_pos hρ hT
  have hm3 := normalizedMoment_eq_central (maxwellianPDF ρ u T) 3 hdens hpres
  rw [normalizedMoment_maxwellianPDF_three u hρ hT, ← heatFluxFromDist_def] at hm3
  have hs : Real.sqrt (temperatureFromDist (maxwellianPDF ρ u T)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hpres hdens)).ne'
  rcases mul_eq_zero.mp hm3.symm with hcoef | hzero
  · exfalso
    rcases mul_eq_zero.mp hcoef with h1 | h2
    · exact (inv_ne_zero hdens.ne') h1
    · exact (pow_ne_zero 3 (inv_ne_zero hs)) h2
  · exact hzero

/-- Modified kurtosis of `maxwellianPDF ρ u T` (`0 < ρ, 0 < T`) equals `2 * ρ * T ^ 2`. -/
@[simp] theorem kurtosisFromDist_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    kurtosisFromDist (maxwellianPDF ρ u T) = 2 * ρ * T ^ 2 := by
  have hdens : densityFromDist (maxwellianPDF ρ u T) = ρ :=
    densityFromDist_maxwellianPDF u hT
  have hvel : velocityFromDist (maxwellianPDF ρ u T) = u :=
    velocityFromDist_maxwellianPDF u hρ.ne' hT
  have hpres : pressureFromDist (maxwellianPDF ρ u T) = ρ * T :=
    pressureFromDist_maxwellianPDF u hρ.ne' hT
  have hheat : heatFluxFromDist (maxwellianPDF ρ u T) = 0 :=
    heatFluxFromDist_maxwellianPDF u hρ hT
  have hdens_pos : 0 < densityFromDist (maxwellianPDF ρ u T) := hdens.symm ▸ hρ
  have hpres_pos : 0 < pressureFromDist (maxwellianPDF ρ u T) := hpres.symm ▸ mul_pos hρ hT
  have hm4 := normalizedMoment_eq_central (maxwellianPDF ρ u T) 4 hdens_pos hpres_pos
  rw [normalizedMoment_maxwellianPDF_four u hρ hT] at hm4
  have htemp : temperatureFromDist (maxwellianPDF ρ u T) = T := by
    rw [temperatureFromDist_def, hdens, hpres]; field_simp [hρ.ne']
  have hsq : (Real.sqrt T)⁻¹ ^ 4 = (T ^ 2)⁻¹ := by
    rw [inv_pow, show (Real.sqrt T) ^ 4 = ((Real.sqrt T) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hT.le]
  rw [hdens, hvel, htemp, hsq] at hm4
  have hint4 : ∫ v : ℝ, (v - u) ^ 4 * maxwellianPDF ρ u T v = 3 * ρ * T ^ 2 := by
    have hmul : (ρ⁻¹ * (T ^ 2)⁻¹)⁻¹ * 3 =
        (ρ⁻¹ * (T ^ 2)⁻¹)⁻¹ * ((ρ⁻¹ * (T ^ 2)⁻¹) *
          ∫ v : ℝ, (v - u) ^ 4 * maxwellianPDF ρ u T v) := congrArg _ hm4
    field_simp [hρ.ne', hT.ne'] at hmul
    linarith
  rw [kurtosisFromDist_def, hdens, hvel, hpres, hheat, hint4]
  field_simp [hρ.ne', hT.ne']; ring

/-- Moments `0..4` of `maxwellianPDF ρ u T` match `primToCons ![ρ, u, ρ * T, 0, 2 * ρ * T ^ 2]`. -/
theorem maxwellianPDF_moments_eq_primToCons {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    (fun i : Fin 5 ↦ boltzmannMoment1D i (maxwellianPDF ρ u T)) =
      primToCons ![ρ, u, ρ * T, 0, 2 * ρ * T ^ 2] := by
  have hdens_pos : 0 < densityFromDist (maxwellianPDF ρ u T) := by
    rw [densityFromDist_maxwellianPDF u hT]; exact hρ
  have hpres_pos : 0 < pressureFromDist (maxwellianPDF ρ u T) := by
    rw [pressureFromDist_maxwellianPDF u hρ.ne' hT]; exact mul_pos hρ hT
  have hf_int : ∀ j ≤ 4, Integrable (fun v ↦ v ^ j * maxwellianPDF ρ u T v) :=
    fun j _ ↦ integrable_pow_mul_maxwellianPDF u hT j
  have hcp := consToPrim_boltzmannMoment1D_eq hf_int hdens_pos hpres_pos
  rw [densityFromDist_maxwellianPDF u hT, velocityFromDist_maxwellianPDF u hρ.ne' hT,
    pressureFromDist_maxwellianPDF u hρ.ne' hT, heatFluxFromDist_maxwellianPDF u hρ hT,
    kurtosisFromDist_maxwellianPDF u hρ hT] at hcp
  have hcons := primToCons_consToPrim
    (q := fun i : Fin 5 ↦ boltzmannMoment1D i (maxwellianPDF ρ u T))
    (by rw [densityOfCons_boltzmannMoment1D]; exact hdens_pos.ne')
    (by rw [pressureOfCons_boltzmannMoment1D (fun j hj ↦ hf_int j (by omega)) hdens_pos]
        exact hpres_pos.ne')
  rw [← hcons, hcp]

/-- **1D BGK moment hierarchy**: under local dominated differentiability under the integral
sign, a classical Boltzmann–BGK solution satisfies
`∂_t M_l(f) + ∂_x M_{l+1}(f) = (1 / ε) * (M_l(M(f)) - M_l(f))`. -/
theorem bgk_moment_hierarchy_1d {ε : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsClassicalBoltzmannBGK1DSolution ε f) (l : ℕ) {t x : ℝ} (ht : 0 < t)
    {Ut Ux : Set ℝ} (hUt : Ut ∈ 𝓝 t) (hUx : Ux ∈ 𝓝 x)
    (ht_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun v ↦ v ^ l * f s x v))
    (ht_int : Integrable (fun v ↦ v ^ l * f t x v))
    (ht'_meas : AEStronglyMeasurable (fun v ↦ v ^ l * deriv (fun s ↦ f s x v) t))
    {Bt : ℝ → ℝ} (hBt_int : Integrable Bt)
    (hBt : ∀ᵐ v, ∀ s ∈ Ut, ‖v ^ l * deriv (fun τ ↦ f τ x v) s‖ ≤ Bt v)
    (hx_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ v ^ (l + 1) * f t y v))
    (hx_int : Integrable (fun v ↦ v ^ (l + 1) * f t x v))
    (hx'_meas : AEStronglyMeasurable (fun v ↦ v ^ (l + 1) * deriv (fun y ↦ f t y v) x))
    {Bx : ℝ → ℝ} (hBx_int : Integrable Bx)
    (hBx : ∀ᵐ v, ∀ y ∈ Ux, ‖v ^ (l + 1) * deriv (fun z ↦ f t z v) y‖ ≤ Bx v) :
    deriv (fun s ↦ boltzmannMoment1D l (f s x)) t +
        deriv (fun y ↦ boltzmannMoment1D (l + 1) (f t y)) x =
      (1 / ε) * (boltzmannMoment1D l
        (maxwellianPDF (densityFromDist (f t x)) (velocityFromDist (f t x))
          (temperatureFromDist (f t x))) - boltzmannMoment1D l (f t x)) := by
  have hUt' : Ut ∩ Set.Ioi 0 ∈ 𝓝 t := Filter.inter_mem hUt (Ioi_mem_nhds ht)
  obtain ⟨hint_t, hdt⟩ := deriv_integral_mul_weight_bgk hUt' ht_meas ht_int ht'_meas
    hBt_int (hBt.mono fun v hv s hs ↦ hv s hs.1) (fun s hs v ↦ (hf.2 s hs.2 x v).2.2.1)
  obtain ⟨hint_x, hdx⟩ := deriv_integral_mul_weight_bgk hUx hx_meas hx_int hx'_meas
    hBx_int hBx (fun y _ v ↦ (hf.2 t ht y v).2.2.2.1)
  have hdens := (hf.2 t ht x 0).1
  have hpres := (hf.2 t ht x 0).2.1
  have htemp : 0 < temperatureFromDist (f t x) := div_pos hpres hdens
  have hm_int : Integrable (fun v ↦ v ^ l * maxwellianPDF (densityFromDist (f t x))
      (velocityFromDist (f t x)) (temperatureFromDist (f t x)) v) :=
    integrable_pow_mul_maxwellianPDF _ htemp l
  simp only [boltzmannMoment1D_def]
  rw [hdt, hdx, ← integral_add hint_t hint_x, ← integral_sub hm_int ht_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hpde := (hf.2 t ht x v).2.2.2.2
  calc v ^ l * deriv (fun s ↦ f s x v) t + v ^ (l + 1) * deriv (fun y ↦ f t y v) x
      = v ^ l * (deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x) := by
          rw [pow_succ]; ring
    _ = (1 / ε) * (v ^ l * maxwellianPDF (densityFromDist (f t x))
          (velocityFromDist (f t x)) (temperatureFromDist (f t x)) v - v ^ l * f t x v) := by
          rw [hpde]; ring

/-- **Collision invariants (`l ≤ 2`)**: the BGK Maxwellian matches moments `0, 1, 2` of `f`, so
the collision source vanishes for `l ≤ 2`. -/
theorem bgk_moment_collision_invariant {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 2, Integrable (fun v ↦ v ^ j * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f)
    {l : ℕ} (hl : l ≤ 2) :
    boltzmannMoment1D l
      (maxwellianPDF (densityFromDist f) (velocityFromDist f) (temperatureFromDist f)) -
        boltzmannMoment1D l f = 0 := by
  have hT : 0 < temperatureFromDist f := div_pos hp hρ
  have hm := maxwellianPDF_moments_eq_primToCons (velocityFromDist f) hρ hT
  have hm_l : boltzmannMoment1D l
      (maxwellianPDF (densityFromDist f) (velocityFromDist f) (temperatureFromDist f)) =
      primToCons ![densityFromDist f, velocityFromDist f, densityFromDist f * temperatureFromDist f,
        0, 2 * densityFromDist f * temperatureFromDist f ^ 2] ⟨l, by omega⟩ :=
    congrFun hm ⟨l, by omega⟩
  have hpres_eq : densityFromDist f * temperatureFromDist f = pressureFromDist f := by
    rw [temperatureFromDist_def]; field_simp [hρ.ne']
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · rw [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl] at hm_l
    rw [hm_l]; simp [primToCons_apply, boltzmannMoment1D_def, densityFromDist_def]
  · rw [show (⟨1, by omega⟩ : Fin 5) = 1 from rfl] at hm_l
    rw [hm_l]; simp only [primToCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      boltzmannMoment1D_def, pow_one, velocityFromDist_def]
    field_simp [hρ.ne']; ring
  · rw [show (⟨2, by omega⟩ : Fin 5) = 2 from rfl] at hm_l
    have hm2 : boltzmannMoment1D 2 f = densityFromDist f * velocityFromDist f ^ 2 +
        pressureFromDist f := by
      have hp_eq := pressureOfCons_boltzmannMoment1D hf_int hρ
      rw [pressureOfCons_apply, Fin.val_two, Fin.val_one, Fin.val_zero] at hp_eq
      rw [show boltzmannMoment1D 0 f = densityFromDist f by
            simp [boltzmannMoment1D_def, densityFromDist_def],
          show boltzmannMoment1D 1 f = densityFromDist f * velocityFromDist f by
            rw [boltzmannMoment1D_def, velocityFromDist_def]; simp_rw [pow_one]
            field_simp [hρ.ne']] at hp_eq
      have hsq : (densityFromDist f * velocityFromDist f) ^ 2 / densityFromDist f =
          densityFromDist f * velocityFromDist f ^ 2 := by field_simp [hρ.ne']
      rw [hsq] at hp_eq; linarith
    rw [hm_l]
    simp only [primToCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hpres_eq, hm2]
    ring

end BoltzmannBGK

/-! ### 2. HyQMOM–BGK System, Equilibrium, AP Definition, and Errata (`numerics_bgk.tex:38–124`) -/

section HyQMOMBGKSystem

/-- Conservative BGK source term `(7.5)` (`numerics_bgk.tex:54–58`). -/
def bgkConsSource (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, 0, 0, -heatFluxOfCons q,
    -kurtosisOfCons q + 2 * pressureOfCons q ^ 2 / densityOfCons q -
      (4 * pressureOfCons q * velocityOfCons q * heatFluxOfCons q + heatFluxOfCons q ^ 2) /
        pressureOfCons q]

theorem bgkConsSource_def (q : Fin 5 → ℝ) :
    bgkConsSource q = ![0, 0, 0, -heatFluxOfCons q,
      -kurtosisOfCons q + 2 * pressureOfCons q ^ 2 / densityOfCons q -
        (4 * pressureOfCons q * velocityOfCons q * heatFluxOfCons q + heatFluxOfCons q ^ 2) /
          pressureOfCons q] := by rfl

@[simp, grind =] theorem bgkConsSource_apply (q : Fin 5 → ℝ) (i : Fin 5) :
    bgkConsSource q i = ![0, 0, 0,
      -(q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2),
      -(q 2 ^ 3 - 2 * q 1 * q 2 * q 3 + q 0 * q 3 ^ 2 + q 1 ^ 2 * q 4 - q 0 * q 2 * q 4) /
          (q 1 ^ 2 - q 0 * q 2) +
        2 * (q 2 - q 1 ^ 2 / q 0) ^ 2 / q 0 -
        (4 * (q 2 - q 1 ^ 2 / q 0) * (q 1 / q 0) *
            (q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2) +
          (q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2) ^ 2) /
          (q 2 - q 1 ^ 2 / q 0)] i := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [bgkConsSource_def, heatFluxOfCons_apply, kurtosisOfCons_apply,
      pressureOfCons_apply, densityOfCons_apply, velocityOfCons_apply]
  ring

/-- Conservative BGK source `(7.5)` written directly in primitive coordinates `α`. -/
def bgkConsSourceOfPrim (α : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, 0, 0, -α 3, -α 4 + 2 * α 2 ^ 2 / α 0 - (4 * α 2 * α 1 * α 3 + α 3 ^ 2) / α 2]

theorem bgkConsSourceOfPrim_def (α : Fin 5 → ℝ) :
    bgkConsSourceOfPrim α =
      ![0, 0, 0, -α 3, -α 4 + 2 * α 2 ^ 2 / α 0 - (4 * α 2 * α 1 * α 3 + α 3 ^ 2) / α 2] := by
  rfl

@[simp, grind =] theorem bgkConsSourceOfPrim_apply (α : Fin 5 → ℝ) (i : Fin 5) :
    bgkConsSourceOfPrim α i =
      ![0, 0, 0, -α 3, -α 4 + 2 * α 2 ^ 2 / α 0 - (4 * α 2 * α 1 * α 3 + α 3 ^ 2) / α 2] i := by
  rfl

/-- Primitive BGK source term `(7.5)` (`numerics_bgk.tex:54–58`). -/
def bgkPrimSource (α : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, 0, 0, -α 3, -α 4 + 2 * α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2]

theorem bgkPrimSource_def (α : Fin 5 → ℝ) :
    bgkPrimSource α = ![0, 0, 0, -α 3, -α 4 + 2 * α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2] := by rfl

@[simp, grind =] theorem bgkPrimSource_apply (α : Fin 5 → ℝ) (i : Fin 5) :
    bgkPrimSource α i = ![0, 0, 0, -α 3, -α 4 + 2 * α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2] i := by rfl

/-- Evaluation of `bgkConsSource` on `primToCons α` matches `bgkConsSourceOfPrim α`. -/
theorem bgkConsSource_primToCons {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    bgkConsSource (primToCons α) = bgkConsSourceOfPrim α := by
  have hcp := consToPrim_primToCons hρ hp
  have hd : densityOfCons (primToCons α) = α 0 := congrFun hcp 0
  have hu : velocityOfCons (primToCons α) = α 1 := congrFun hcp 1
  have hpv : pressureOfCons (primToCons α) = α 2 := congrFun hcp 2
  have hh : heatFluxOfCons (primToCons α) = α 3 := congrFun hcp 3
  have hk : kurtosisOfCons (primToCons α) = α 4 := congrFun hcp 4
  ext i; rw [bgkConsSource_def, bgkConsSourceOfPrim_def, hd, hu, hpv, hh, hk]

/-- Conservative BGK source equals Maxwellian conservative moments minus `primToCons α`. -/
theorem bgkConsSource_eq_maxwellian_sub {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    bgkConsSource (primToCons α) =
      primToCons ![α 0, α 1, α 2, 0, 2 * α 2 ^ 2 / α 0] - primToCons α := by
  rw [bgkConsSource_primToCons hρ hp]
  ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [bgkConsSourceOfPrim_apply, primToCons_apply]
  field_simp [hρ, hp]; ring

/-- Moment difference `M_l(M(f)) - M_l(f)` agrees with `bgkConsSource` on `boltzmannMoment1D`. -/
theorem bgk_hyqmom_cons_source_eq_moment_diff {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 4, Integrable (fun v ↦ v ^ j * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    (fun i : Fin 5 ↦
        boltzmannMoment1D i (maxwellianPDF (densityFromDist f) (velocityFromDist f)
          (temperatureFromDist f)) - boltzmannMoment1D i f) =
      bgkConsSource (fun i : Fin 5 ↦ boltzmannMoment1D i f) := by
  set q : Fin 5 → ℝ := fun i ↦ boltzmannMoment1D i f
  have hT : 0 < temperatureFromDist f := div_pos hp hρ
  have hm := maxwellianPDF_moments_eq_primToCons (velocityFromDist f) hρ hT
  have hcp := consToPrim_boltzmannMoment1D_eq hf_int hρ hp
  have hd_q : densityOfCons q ≠ 0 := by rw [densityOfCons_boltzmannMoment1D]; exact hρ.ne'
  have hp_q : pressureOfCons q ≠ 0 := by
    rw [pressureOfCons_boltzmannMoment1D (fun j hj ↦ hf_int j (by omega)) hρ]; exact hp.ne'
  have hcons := primToCons_consToPrim hd_q hp_q
  have hpT : densityFromDist f * temperatureFromDist f = pressureFromDist f := by
    rw [temperatureFromDist_def]; field_simp [hρ.ne']
  have hTsq : 2 * densityFromDist f * temperatureFromDist f ^ 2 =
      2 * pressureFromDist f ^ 2 / densityFromDist f := by
    rw [temperatureFromDist_def]; field_simp [hρ.ne']
  have hprim_eq : ![densityFromDist f, velocityFromDist f,
      densityFromDist f * temperatureFromDist f, 0,
      2 * densityFromDist f * temperatureFromDist f ^ 2] =
      ![consToPrim q 0, consToPrim q 1, consToPrim q 2, 0,
        2 * consToPrim q 2 ^ 2 / consToPrim q 0] := by rw [hcp]; simp [hpT, hTsq]
  have hdiff : ∀ j : Fin 5,
      boltzmannMoment1D j (maxwellianPDF (densityFromDist f) (velocityFromDist f)
        (temperatureFromDist f)) - q j =
      (primToCons ![consToPrim q 0, consToPrim q 1, consToPrim q 2, 0,
        2 * consToPrim q 2 ^ 2 / consToPrim q 0] - primToCons (consToPrim q)) j := fun j ↦ by
    rw [congrFun hm j, hprim_eq, hcons]; rfl
  ext i
  change boltzmannMoment1D i (maxwellianPDF (densityFromDist f) (velocityFromDist f)
      (temperatureFromDist f)) - q i = bgkConsSource q i
  rw [hdiff i]
  conv_rhs => rw [← hcons]
  rw [bgkConsSource_eq_maxwellian_sub (by rw [hcp]; exact hρ.ne') (by rw [hcp]; exact hp.ne')]

/-- Similarity between primitive and conservative BGK sources:
`(∂q/∂α) *ᵥ S^{prim}(α) = S^{cons}(q(α))`. -/
theorem hyqmomPrimToConsJac_mulVec_bgkPrimSource {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    hyqmomPrimToConsJac α *ᵥ bgkPrimSource α = bgkConsSource (primToCons α) := by
  rw [bgkConsSource_primToCons hρ hp]
  ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hyqmomPrimToConsJac_apply,
      bgkPrimSource_apply, bgkConsSourceOfPrim_apply]
  field_simp [hρ, hp]; ring

/-- Maxwell–Boltzmann equilibrium characterization in primitive variables (`(7.6)`). -/
theorem bgkPrimSource_eq_zero_iff (α : Fin 5 → ℝ) :
    bgkPrimSource α = 0 ↔ α 3 = 0 ∧ α 4 = 2 * α 2 ^ 2 / α 0 := by
  constructor
  · intro h
    have h3 := congrFun h 3; have h4 := congrFun h 4
    simp only [bgkPrimSource_apply, Pi.zero_apply, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, neg_eq_zero] at h3 h4
    refine ⟨h3, ?_⟩; rw [h3] at h4; norm_num at h4; linarith
  · rintro ⟨h3, h4⟩
    ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp [bgkPrimSource_apply, h3, h4]

/-- Maxwell–Boltzmann equilibrium characterization in conservative variables (`(7.6)`). -/
theorem bgkConsSource_eq_zero_iff {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0) (hp : pressureOfCons q ≠ 0) :
    bgkConsSource q = 0 ↔
      heatFluxOfCons q = 0 ∧ kurtosisOfCons q = 2 * pressureOfCons q ^ 2 / densityOfCons q := by
  have hd : densityOfCons q ≠ 0 := by simpa [densityOfCons_apply] using hρ
  have hcons := primToCons_consToPrim hd hp
  have hα0 : consToPrim q 0 ≠ 0 := by simpa [consToPrim_apply] using hρ
  have hα2 : consToPrim q 2 ≠ 0 := by simpa [consToPrim_apply, pressureOfCons_apply] using hp
  nth_rw 1 [← hcons]
  rw [bgkConsSource_primToCons hα0 hα2]
  constructor
  · intro h
    have h3 := congrFun h 3; have h4 := congrFun h 4
    simp only [bgkConsSourceOfPrim_apply, Pi.zero_apply, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, neg_eq_zero,
      consToPrim_apply] at h3 h4
    have h3' : heatFluxOfCons q = 0 := by simpa [heatFluxOfCons_apply] using h3
    rw [h3] at h4; norm_num at h4
    refine ⟨h3', ?_⟩; rw [kurtosisOfCons_apply, pressureOfCons_apply, densityOfCons_apply]; linarith
  · rintro ⟨hh, hk⟩
    ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [bgkConsSourceOfPrim_apply, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons]
    · simp [consToPrim_apply, show heatFluxOfCons q = 0 from hh, ← heatFluxOfCons_apply]
    · have h3 : consToPrim q 3 = 0 := by simpa [consToPrim_apply, heatFluxOfCons_apply] using hh
      have h4 : consToPrim q 4 = 2 * consToPrim q 2 ^ 2 / consToPrim q 0 := by
        simpa [consToPrim_apply, kurtosisOfCons_apply, pressureOfCons_apply,
          densityOfCons_apply] using hk
      rw [h3, h4]; norm_num

/-- 1D compressible Euler conservative flux `[ρ u, ρ u² + p, ρ u³ + 3 p u]` (`(7.7)`). -/
def euler1dFlux (q3 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ρ := q3 0; let u := q3 1 / ρ; let p := q3 2 - q3 1 ^ 2 / ρ
  ![ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u]

theorem euler1dFlux_def (q3 : Fin 3 → ℝ) : euler1dFlux q3 =
    let ρ := q3 0; let u := q3 1 / ρ; let p := q3 2 - q3 1 ^ 2 / ρ
    ![ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u] := by rfl

@[simp, grind =] theorem euler1dFlux_apply (q3 : Fin 3 → ℝ) (i : Fin 3) :
    euler1dFlux q3 i =
      ![q3 0 * (q3 1 / q3 0), q3 0 * (q3 1 / q3 0) ^ 2 + (q3 2 - q3 1 ^ 2 / q3 0),
        q3 0 * (q3 1 / q3 0) ^ 3 + 3 * (q3 2 - q3 1 ^ 2 / q3 0) * (q3 1 / q3 0)] i := by rfl

/-- At equilibrium `α 3 = 0` (`h = 0`), the first three components of `hyqmomFlux (primToCons α)`
reduce to the 1D compressible Euler flux `euler1dFlux` (`(7.7)`). -/
theorem hyqmomFlux_equilibrium_eq_euler1dFlux {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hh : α 3 = 0)
    (j : Fin 3) :
    hyqmomFlux (primToCons α) ⟨j.1, by omega⟩ =
      euler1dFlux (fun k : Fin 3 ↦ primToCons α ⟨k.1, by omega⟩) j := by
  fin_cases j
  · change hyqmomFlux (primToCons α) 0 = _
    simp [hyqmomFlux_apply, primToCons_apply, euler1dFlux_apply]; field_simp [hρ]; simp
  · change hyqmomFlux (primToCons α) 1 = _
    simp [hyqmomFlux_apply, primToCons_apply, euler1dFlux_apply]; field_simp [hρ]; ring
  · change hyqmomFlux (primToCons α) 2 = _
    simp [hyqmomFlux_apply, primToCons_apply, euler1dFlux_apply, hh]; field_simp [hρ]; ring

/-- At equilibrium `bgkPrimSource α = 0`, components `3, 4` of `hyqmomFlux (primToCons α)` also
evaluate to the Maxwell–Boltzmann moments `M_4, M_5`. -/
theorem hyqmomFlux_equilibrium_high {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0)
    (hh : α 3 = 0) (hk : α 4 = 2 * α 2 ^ 2 / α 0) :
    hyqmomFlux (primToCons α) 3 = α 0 * α 1 ^ 4 + 6 * α 2 * α 1 ^ 2 + 3 * α 2 ^ 2 / α 0 ∧
      hyqmomFlux (primToCons α) 4 =
        α 0 * α 1 ^ 5 + 10 * α 2 * α 1 ^ 3 + 15 * α 2 ^ 2 * α 1 / α 0 := by
  constructor
  · simp [hyqmomFlux_apply, primToCons_apply, hh, hk]; field_simp [hρ, hp]; ring
  · simp [hyqmomFlux_apply, hyqmomClosureM5Cons_primToCons hρ hp, hyqmomClosureM5Prim_def,
      fourthCentralOfPrim_apply, hh, hk]
    field_simp [hρ, hp]; ring

/-- Asymptotic-preserving (AP) property (`(7.9)`, `numerics_bgk.tex:100–111`): commuting limits
`lim_{ε → 0⁺} lim_{(Δt, Δx) → (0⁺, 0⁺)} qNum Δt Δx ε =
lim_{(Δt, Δx) → (0⁺, 0⁺)} lim_{ε → 0⁺} qNum Δt Δx ε`. -/
def IsAsymptoticPreserving (qNum : ℝ → ℝ → ℝ → Fin 5 → ℝ) : Prop :=
  ∃ (qExact : ℝ → Fin 5 → ℝ) (qLim : ℝ → ℝ → Fin 5 → ℝ) (qEuler : Fin 5 → ℝ),
    (∀ ε > 0, Filter.Tendsto (fun p : ℝ × ℝ ↦ qNum p.1 p.2 ε)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (qExact ε))) ∧
    Filter.Tendsto qExact (nhdsWithin 0 (Set.Ioi 0)) (nhds qEuler) ∧
    (∀ dt > 0, ∀ dx > 0, Filter.Tendsto (fun ε : ℝ ↦ qNum dt dx ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (qLim dt dx))) ∧
    Filter.Tendsto (fun p : ℝ × ℝ ↦ qLim p.1 p.2)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds qEuler)

theorem isAsymptoticPreserving_def (qNum : ℝ → ℝ → ℝ → Fin 5 → ℝ) :
    IsAsymptoticPreserving qNum =
      (∃ (qExact : ℝ → Fin 5 → ℝ) (qLim : ℝ → ℝ → Fin 5 → ℝ) (qEuler : Fin 5 → ℝ),
        (∀ ε > 0, Filter.Tendsto (fun p : ℝ × ℝ ↦ qNum p.1 p.2 ε)
          (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (qExact ε))) ∧
        Filter.Tendsto qExact (nhdsWithin 0 (Set.Ioi 0)) (nhds qEuler) ∧
        (∀ dt > 0, ∀ dx > 0, Filter.Tendsto (fun ε : ℝ ↦ qNum dt dx ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (qLim dt dx))) ∧
        Filter.Tendsto (fun p : ℝ × ℝ ↦ qLim p.1 p.2)
          (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds qEuler)) := by rfl

@[simp, grind =] theorem isAsymptoticPreserving_iff (qNum : ℝ → ℝ → ℝ → Fin 5 → ℝ) :
    IsAsymptoticPreserving qNum ↔
      ∃ (qExact : ℝ → Fin 5 → ℝ) (qLim : ℝ → ℝ → Fin 5 → ℝ) (qEuler : Fin 5 → ℝ),
        (∀ ε > 0, Filter.Tendsto (fun p : ℝ × ℝ ↦ qNum p.1 p.2 ε)
          (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (qExact ε))) ∧
        Filter.Tendsto qExact (nhdsWithin 0 (Set.Ioi 0)) (nhds qEuler) ∧
        (∀ dt > 0, ∀ dx > 0, Filter.Tendsto (fun ε : ℝ ↦ qNum dt dx ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (qLim dt dx))) ∧
        Filter.Tendsto (fun p : ℝ × ℝ ↦ qLim p.1 p.2)
          (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds qEuler) := Iff.rfl

/-- **Source erratum 1 (`numerics_bgk.tex:80`)**: refutes the missing square in
`k ≡ 2 p / ρ`. On `maxwellianPDF 1 0 2` (`ρ = 1, p = 2`), `k = 8 ≠ 4 = 2 p / ρ`, and the
realizable state `![1, 0, 2, 0, 4]` has nonzero primitive and conservative BGK sources. -/
theorem counterexample_bgk_euler_kurtosis_typo :
    let αTypo : Fin 5 → ℝ := ![1, 0, 2, 0, 4]
    kurtosisFromDist (maxwellianPDF 1 0 2) = 8 ∧
      kurtosisFromDist (maxwellianPDF 1 0 2) ≠ 2 * (1 * 2) / 1 ∧
      IsRealizablePrim αTypo ∧ IsRealizableCons (primToCons αTypo) ∧
      bgkPrimSource αTypo 4 = 4 ∧ bgkPrimSource αTypo ≠ 0 ∧
      bgkConsSource (primToCons αTypo) 4 = 4 ∧ bgkConsSource (primToCons αTypo) ≠ 0 := by
  intro αTypo
  have hk_max : kurtosisFromDist (maxwellianPDF 1 0 2) = 8 := by
    rw [kurtosisFromDist_maxwellianPDF 0 (by norm_num) (by norm_num)]; norm_num
  have hprim : IsRealizablePrim αTypo := by rw [isRealizablePrim_iff]; norm_num [αTypo]
  have hcons : IsRealizableCons (primToCons αTypo) :=
    (isRealizableCons_primToCons_iff αTypo).mpr hprim
  have hps4 : bgkPrimSource αTypo 4 = 4 := by simp [bgkPrimSource_apply, αTypo]; norm_num
  have hcs4 : bgkConsSource (primToCons αTypo) 4 = 4 := by
    rw [bgkConsSource_primToCons (by norm_num [αTypo]) (by norm_num [αTypo])]
    simp [bgkConsSourceOfPrim_apply, αTypo]; norm_num
  refine ⟨hk_max, by rw [hk_max]; norm_num, hprim, hcons, hps4,
    fun h0 ↦ by have h4 := congrFun h0 4; rw [hps4] at h4; norm_num at h4,
    hcs4, fun h0 ↦ by have h4 := congrFun h0 4; rw [hcs4] at h4; norm_num at h4⟩

/-- General Chapman–Enskog heat-flux transport identity from HyQMOM–BGK:
`(B(α^{(0)}) α^{(0)}_x)_3 = 3 p (ρ p' - p ρ') / ρ² = 3 p T_x`. -/
theorem chapmanEnskog_bgk_heatFlux_coeff {ρ u p ρ' u' p' : ℝ} (hρ : ρ ≠ 0) (hp : p ≠ 0) :
    (hyqmomPrimMatrix ![ρ, u, p, 0, 2 * p ^ 2 / ρ] *ᵥ
      ![ρ', u', p', 0, 4 * p * p' / ρ - 2 * p ^ 2 * ρ' / ρ ^ 2]) 3 =
      3 * p * (ρ * p' - p * ρ') / ρ ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hyqmomPrimMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hρ, hp]; ring

/-- **Source erratum 2 (`numerics_bgk.tex:94,98`)**: refutes the `(3/2)` Navier–Stokes
Chapman–Enskog factor. On `α x = ![1, 0, 1 + x, 0, 2 (1 + x)²]` (`x > -1`), `h^{(1)} = -3 ε p T_x`,
so at `x = 0` with `ε ≠ 0` we have `h^{(1)}(0) = -3 ε ≠ -(3/2) ε` and `-∂_x h^{(1)}(0) = 3 ε ≠
(3/2) ε`. -/
theorem counterexample_bgk_navierStokes_factor {ε : ℝ} (hε : ε ≠ 0) :
    let α : ℝ → Fin 5 → ℝ := fun x ↦ ![1, 0, 1 + x, 0, 2 * (1 + x) ^ 2]
    let h1 : ℝ → ℝ := fun x ↦ -ε * (hyqmomPrimMatrix (α x) *ᵥ deriv α x) 3
    (∀ x > (-1 : ℝ), IsRealizablePrim (α x)) ∧
      (∀ x : ℝ, h1 x = -3 * ε * (1 + x)) ∧
      h1 0 = -3 * ε ∧ h1 0 ≠ -(3 / 2 : ℝ) * ε * (α 0 2) *
        deriv (fun x ↦ α x 2 / α x 0) 0 ∧
      -deriv h1 0 = 3 * ε ∧ -deriv h1 0 ≠ (3 / 2 : ℝ) * ε := by
  intro α h1
  have hd_comp : ∀ (x : ℝ) (i : Fin 5),
      HasDerivAt (fun t ↦ α t i) (![0, 0, 1, 0, 4 * (1 + x)] i) x := fun x i ↦ by
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact hasDerivAt_const x 1
    · exact hasDerivAt_const x 0
    · simpa [α, id_eq] using (hasDerivAt_id x).const_add (1 : ℝ)
    · exact hasDerivAt_const x 0
    · simpa [α, id_eq, mul_assoc] using
        (((hasDerivAt_id x).const_add (1 : ℝ)).pow 2).const_mul (2 : ℝ) |>.congr_deriv
          (by simp [id_eq]; ring)
  have hd_α : ∀ x : ℝ, deriv α x = ![0, 0, 1, 0, 4 * (1 + x)] := fun x ↦ by
    have hfd : fderiv ℝ α x =
        ContinuousLinearMap.pi fun i ↦ fderiv ℝ (fun t ↦ α t i) x :=
      fderiv_pi fun i ↦ (hd_comp x i).differentiableAt
    ext i
    have hev := congrFun (fderiv_eq_smul_deriv (f := α) (x := x) 1) i
    have hevi := fderiv_eq_smul_deriv (f := fun t ↦ α t i) (x := x) 1
    rw [one_smul] at hev hevi
    rw [← hev, hfd, ContinuousLinearMap.pi_apply, hevi, (hd_comp x i).deriv]
  have hh1 : ∀ x : ℝ, h1 x = -3 * ε * (1 + x) := fun x ↦ by
    dsimp only [h1]; rw [hd_α x]
    simp only [α, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hyqmomPrimMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hT0 : deriv (fun x ↦ α x 2 / α x 0) 0 = 1 := by
    rw [show (fun x ↦ α x 2 / α x 0) = fun x ↦ 1 + x from funext fun x ↦ by simp [α]]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).deriv
  have hdh1 : deriv h1 0 = -3 * ε := by
    rw [show h1 = fun x ↦ -3 * ε * (1 + x) from funext hh1]
    have hdx : HasDerivAt (fun x : ℝ ↦ -3 * ε * (1 + x)) (-3 * ε) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).const_mul (-3 * ε)
    exact hdx.deriv
  refine ⟨fun x hx ↦ ?_, hh1, ?_, ?_, ?_, ?_⟩
  · rw [isRealizablePrim_iff]
    have hx1 : 0 < 1 + x := by linarith
    exact ⟨by norm_num [α], hx1, by dsimp [α]; positivity⟩
  · rw [hh1 0]; ring
  · rw [hh1 0, hT0]; simp only [α, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    intro heq; apply hε; linarith
  · rw [hdh1]; ring
  · rw [hdh1]; intro heq; apply hε; linarith

end HyQMOMBGKSystem

end Papers.arxiv_2111_03709
