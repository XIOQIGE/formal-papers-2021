module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.FrameInvariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Wavenumber–Frequency Dispersion Relations in 1D Unbounded Nonlocal Solids

Unbounded 1D displacement-driven nonlocal elastodynamic operators (`l_-, l_+ → ∞`), plane-wave
dispersion relations (`Eqs. (34)–(36)`), normalization prefactor analysis (`Erratum 5A`), wave-speed
boundedness for nonnegative integrable kernels, and closed-form exponential-kernel dispersion,
decay, positive-definiteness, and phase velocity analysis (`Eq. (37a)`). Power-law dispersion
(`Eq. (37b)` and `Erratum 5B`) is developed in `Papers.arxiv_2104_05818.PowerLawDispersion`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: dispersion}`
  (`Main.tex:384–428`):
  - `\label{eq: 1D_GDE}`–`\label{eq: dispersion_step_1}` (`Main.tex:388–405`):
    `halfLineKernelIntegral`, `unboundedFrameMultiplier`, `unboundedNonlocalInt`,
    `unboundedNonlocalDeriv`, `unboundedNonlocalDualDeriv`, `planeWave`,
    `IsUnbounded1DElastodynamic`, `isUnbounded1DElastodynamic_planeWave_iff`,
    `repaired_dispersion_double_integral_eq`, `printed_dispersion_step1_eq_unnormalized`,
    `erratum_5A_expKernel_unnormalized_mismatch`, `wave_speed_sq_bound_of_nonneg_kernel`.
  - `\label{eq: dispersion_exp}` (`Main.tex:403–404`, `411`, `420–426`): `expKernel1D`,
    `expKernel1D_decay_and_positiveDefinite`,
    `isUnbounded1DElastodynamic_expKernel1D_planeWave_iff`, `expPhaseVelocity`,
    `expKernel1D_zero_attenuation`, `expPhaseVelocity_lt_classical`,
    `expPhaseVelocity_strictAnti_abs_k`, `tendsto_expPhaseVelocity_l0_nhdsGT_zero`,
    `tendsto_expPhaseVelocity_k_nhds_zero`.

## Formalization Notes

- **Erratum 5A** (`\label{eq: dispersion_step_1}`, `Main.tex:401`): the displayed dispersion
  relation omits the frame-invariance normalization prefactor `(2 I_κ)^{-2} = c_-^* c_+^*`,
  leaving physical units of velocity squared rather than frequency squared and disagreeing with the
  authors' own exponential-kernel dispersion relation (`\label{eq: dispersion_exp}`, `Main.tex:411`)
  by `(2 l₀)^2`.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Complex Filter MeasureTheory
open scoped Topology Interval

/-! ### Unbounded 1D Nonlocal Operators and General Plane-Wave Dispersion (`Eqs. (34)–(36)`) -/

section GeneralDispersion

/-- Half-line integral `I_κ = ∫_{r ∈ (0, ∞)} κ(r) dr` of a radial kernel profile `κ : ℝ → ℝ`. -/
noncomputable def halfLineKernelIntegral (κ : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), κ r
theorem halfLineKernelIntegral_def (κ : ℝ → ℝ) :
    halfLineKernelIntegral κ = ∫ r in Set.Ioi (0 : ℝ), κ r := by rfl

/-- Canonical unbounded frame-invariance multiplier `c_-^* = c_+^* = (2 I_κ)^{-1}` (`l_± → ∞`). -/
noncomputable def unboundedFrameMultiplier (κ : ℝ → ℝ) : ℝ :=
  (2 * halfLineKernelIntegral κ)⁻¹
theorem unboundedFrameMultiplier_def (κ : ℝ → ℝ) :
    unboundedFrameMultiplier κ = (2 * halfLineKernelIntegral κ)⁻¹ := by rfl

/-- Unbounded 1D nonlocal integral operator
`\tilde{I}_x φ(x) = (2 I_κ)^{-1} ∫_{-∞}^∞ κ(|x - x'|) φ(x') dx'` for `φ : ℝ → ℂ`. -/
noncomputable def unboundedNonlocalInt (κ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((unboundedFrameMultiplier κ : ℝ) : ℂ) * ∫ x' : ℝ, ((κ |x - x'| : ℝ) : ℂ) * φ x'
theorem unboundedNonlocalInt_def (κ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unboundedNonlocalInt κ φ x =
      ((unboundedFrameMultiplier κ : ℝ) : ℂ) * ∫ x' : ℝ, ((κ |x - x'| : ℝ) : ℂ) * φ x' := by rfl

/-- Unbounded 1D displacement-driven nonlocal derivative
`\overline{D}_x u(x) = \tilde{I}_x (u')(x)` for `u : ℝ → ℂ`. -/
noncomputable def unboundedNonlocalDeriv (κ : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  unboundedNonlocalInt κ (deriv u) x
theorem unboundedNonlocalDeriv_def (κ : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :
    unboundedNonlocalDeriv κ u x = unboundedNonlocalInt κ (deriv u) x := by rfl

/-- Unbounded 1D dual nonlocal derivative `\widetilde{D}_x φ(x) = d/dx [\tilde{I}_x φ](x)`. -/
noncomputable def unboundedNonlocalDualDeriv (κ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (unboundedNonlocalInt κ φ) x
theorem unboundedNonlocalDualDeriv_def (κ : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unboundedNonlocalDualDeriv κ φ x = deriv (unboundedNonlocalInt κ φ) x := by rfl

/-- Half-line cosine transform `∫_{r ∈ (0, ∞)} κ(r) cos(k r) dr`. -/
noncomputable def kernelCosTransform (κ : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), κ r * Real.cos (k * r)
theorem kernelCosTransform_def (κ : ℝ → ℝ) (k : ℝ) :
    kernelCosTransform κ k = ∫ r in Set.Ioi (0 : ℝ), κ r * Real.cos (k * r) := by rfl

/-- Plane-wave longitudinal displacement ansatz `u(x, t) = u₀ exp(i (k x - ω t))` (`Eq. (35)`). -/
noncomputable def planeWave (u₀ k ω : ℂ) (x t : ℝ) : ℂ :=
  u₀ * Complex.exp (Complex.I * (k * x - ω * t))
theorem planeWave_def (u₀ k ω : ℂ) (x t : ℝ) :
    planeWave u₀ k ω x t = u₀ * Complex.exp (Complex.I * (k * x - ω * t)) := by rfl
@[simp, grind =] theorem planeWave_apply (u₀ k ω : ℂ) (x t : ℝ) :
    planeWave u₀ k ω x t = u₀ * Complex.exp (Complex.I * (k * x - ω * t)) := by rfl

/-- Unbounded 1D nonlocal elastodynamic equation `E \widetilde{D}_x \overline{D}_x u = ρ ∂_t^2 u`
(`Eq. (34)`). -/
def IsUnbounded1DElastodynamic (E ρ : ℝ) (κ : ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    (E : ℂ) * unboundedNonlocalDualDeriv κ (unboundedNonlocalDeriv κ (fun y ↦ u y t)) x =
      (ρ : ℂ) * deriv (deriv (u x)) t
theorem isUnbounded1DElastodynamic_def (E ρ : ℝ) (κ : ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsUnbounded1DElastodynamic E ρ κ u ↔
      ∀ x t : ℝ,
        (E : ℂ) * unboundedNonlocalDualDeriv κ (unboundedNonlocalDeriv κ (fun y ↦ u y t)) x =
          (ρ : ℂ) * deriv (deriv (u x)) t := by rfl

private lemma integral_even_real {f : ℝ → ℝ} (hf : Integrable f) (heven : ∀ r : ℝ, f (-r) = f r) :
    (∫ r : ℝ, f r) = 2 * ∫ r in Set.Ioi (0 : ℝ), f r := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hf.integrableOn hf.integrableOn]
  have hneg : (∫ r in Set.Iic (0 : ℝ), f r) = ∫ r in Set.Ioi (0 : ℝ), f r := by
    have h1 := integral_comp_neg_Iic (0 : ℝ) (fun r ↦ f (-r))
    simp only [neg_neg, neg_zero] at h1
    rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ heven r
  rw [hneg, two_mul]

private lemma integral_odd_real {f : ℝ → ℝ} (hf : Integrable f) (hodd : ∀ r : ℝ, f (-r) = -f r) :
    (∫ r : ℝ, f r) = 0 := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hf.integrableOn hf.integrableOn]
  have hneg : (∫ r in Set.Iic (0 : ℝ), f r) = -(∫ r in Set.Ioi (0 : ℝ), f r) := by
    have h1 := integral_comp_neg_Iic (0 : ℝ) (fun r ↦ f (-r))
    simp only [neg_neg, neg_zero] at h1
    rw [h1, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ hodd r
  rw [hneg, neg_add_cancel]

/-- For an integrable radial kernel `κ(|r|)`, `∫_{-∞}^∞ κ(|r|) dr = 2 I_κ`. -/
theorem integral_kernel_abs_eq_two_mul_halfLineKernelIntegral {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) :
    (∫ r : ℝ, κ |r|) = 2 * halfLineKernelIntegral κ := by
  rw [integral_even_real hκ (fun r ↦ by rw [abs_neg]), halfLineKernelIntegral_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr]

/-- For an integrable radial kernel `κ(|r|)`,
`∫_{-∞}^∞ κ(|r|) cos(k r) dr = 2 ∫_0^∞ κ(r) cos(k r) dr`. -/
theorem integral_kernel_abs_mul_cos_eq_two_mul_kernelCosTransform {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (k : ℝ) :
    (∫ r : ℝ, κ |r| * Real.cos (k * r)) = 2 * kernelCosTransform κ k := by
  have hint : Integrable (fun r : ℝ ↦ κ |r| * Real.cos (k * r)) := by
    refine hκ.mono (hκ.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [integral_even_real hint (fun r ↦ by rw [abs_neg, mul_neg, Real.cos_neg]),
    kernelCosTransform_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr]

private lemma integral_kernel_abs_mul_sin_eq_zero {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (k : ℝ) :
    (∫ r : ℝ, κ |r| * Real.sin (k * r)) = 0 := by
  have hint : Integrable (fun r : ℝ ↦ κ |r| * Real.sin (k * r)) := by
    refine hκ.mono (hκ.aestronglyMeasurable.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  exact integral_odd_real hint (fun r ↦ by rw [abs_neg, mul_neg, Real.sin_neg, mul_neg])

/-- Complex Fourier transform of a symmetric radial kernel:
`∫_{-∞}^∞ κ(|r|) exp(-i k r) dr = 2 ∫_0^∞ κ(r) cos(k r) dr`. -/
theorem integral_kernel_abs_mul_exp_neg_I {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (k : ℝ) :
    (∫ r : ℝ, ((κ |r| : ℝ) : ℂ) * Complex.exp (-Complex.I * k * r)) =
      ((2 * kernelCosTransform κ k : ℝ) : ℂ) := by
  have hcos_int : Integrable (fun r : ℝ ↦ κ |r| * Real.cos (k * r)) := by
    refine hκ.mono (hκ.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun r : ℝ ↦ κ |r| * Real.sin (k * r)) := by
    refine hκ.mono (hκ.aestronglyMeasurable.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hfun : (fun r : ℝ ↦ ((κ |r| : ℝ) : ℂ) * Complex.exp (-Complex.I * k * r)) =
      fun r : ℝ ↦ ((κ |r| * Real.cos (k * r) : ℝ) : ℂ) -
        ((κ |r| * Real.sin (k * r) : ℝ) : ℂ) * Complex.I := funext fun r ↦ by
    have hexp : Complex.exp (-Complex.I * k * r) =
        (Real.cos (k * r) : ℂ) - (Real.sin (k * r) : ℂ) * Complex.I := by
      rw [show -Complex.I * (k : ℂ) * (r : ℂ) = (((-(k * r) : ℝ) : ℂ)) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hfun]
  have hsub : (∫ r : ℝ, ((κ |r| * Real.cos (k * r) : ℝ) : ℂ) -
        ((κ |r| * Real.sin (k * r) : ℝ) : ℂ) * Complex.I) =
      (∫ r : ℝ, ((κ |r| * Real.cos (k * r) : ℝ) : ℂ)) -
        ∫ r : ℝ, ((κ |r| * Real.sin (k * r) : ℝ) : ℂ) * Complex.I :=
    integral_sub hcos_int.ofReal (hsin_int.ofReal.mul_const Complex.I)
  rw [hsub, integral_mul_const]
  have hre_cos : (∫ r : ℝ, ((κ |r| * Real.cos (k * r) : ℝ) : ℂ)) =
      ((2 * kernelCosTransform κ k : ℝ) : ℂ) := by
    rw [← integral_kernel_abs_mul_cos_eq_two_mul_kernelCosTransform hκ k]
    exact integral_ofReal
  have hre_sin : (∫ r : ℝ, ((κ |r| * Real.sin (k * r) : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) := by
    rw [← integral_kernel_abs_mul_sin_eq_zero hκ k]
    exact integral_ofReal
  rw [hre_cos, hre_sin]
  simp

/-- Infinite-horizon limit (`L_-, L_+ → ∞`) connecting the finite-horizon 1D displacement-driven
operator `nonlocalPartDeriv` with canonical frame-invariance multipliers to the real part of
`unboundedNonlocalDeriv`. -/
theorem tendsto_nonlocalPartDeriv_atTop_unboundedNonlocalDeriv {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0)
    {u : ℝ → ℝ} (hu : ∀ s : ℝ, DifferentiableAt ℝ u s)
    {x : EuclideanSpace ℝ (Fin 1)}
    (huInt : Integrable (fun s : ℝ ↦ κ |x 0 - s| * deriv u s)) :
    let K1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y z ↦ κ |y 0 - z 0|
    let u1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ u (y 0)
    Tendsto
      (fun p : ℝ × ℝ ↦
        nonlocalPartDeriv K1 (fun _ ↦ p.1) (fun _ ↦ p.2)
          (frameInvMultiplierMinus K1 (fun _ ↦ p.1) 0)
          (frameInvMultiplierPlus K1 (fun _ ↦ p.2) 0) 0 u1 x)
      (atTop ×ˢ atTop)
      (𝓝 (unboundedNonlocalDeriv κ (fun s ↦ (u s : ℂ)) (x 0)).re) := by
  intro K1 u1
  have hκIoi : IntegrableOn κ (Set.Ioi (0 : ℝ)) :=
    hκ.integrableOn.congr_fun (fun r hr ↦ by dsimp only; rw [abs_of_pos hr]) measurableSet_Ioi
  have hLimM : Tendsto (fun L : ℝ ↦ ∫ s in (x 0 - L)..(x 0), K1 x (updateCoord x 0 s))
      atTop (𝓝 (halfLineKernelIntegral κ)) := by
    have hev : (fun L : ℝ ↦ ∫ s in (x 0 - L)..(x 0), K1 x (updateCoord x 0 s)) =ᶠ[atTop]
        fun L : ℝ ↦ ∫ r in (0 : ℝ)..L, κ r := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      simp only [K1, updateCoord_apply_same]
      rw [intervalIntegral.integral_comp_sub_left (fun r ↦ κ |r|) (x 0), sub_self, sub_sub_cancel]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
        rw [Set.uIoc_of_le hL] at hr; rw [abs_of_pos hr.1])
    rw [tendsto_congr' hev, halfLineKernelIntegral_def]
    exact intervalIntegral_tendsto_integral_Ioi 0 hκIoi tendsto_id
  have hLimP : Tendsto (fun L : ℝ ↦ ∫ s in (x 0)..(x 0 + L), K1 x (updateCoord x 0 s))
      atTop (𝓝 (halfLineKernelIntegral κ)) := by
    have hev : (fun L : ℝ ↦ ∫ s in (x 0)..(x 0 + L), K1 x (updateCoord x 0 s)) =ᶠ[atTop]
        fun L : ℝ ↦ ∫ r in (0 : ℝ)..L, κ r := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      simp only [K1, updateCoord_apply_same, abs_sub_comm (x 0)]
      rw [intervalIntegral.integral_comp_sub_right (fun r ↦ κ |r|) (x 0),
        sub_self, add_sub_cancel_left]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
        rw [Set.uIoc_of_le hL] at hr; rw [abs_of_pos hr.1])
    rw [tendsto_congr' hev, halfLineKernelIntegral_def]
    exact intervalIntegral_tendsto_integral_Ioi 0 hκIoi tendsto_id
  have hcM : Tendsto (fun p : ℝ × ℝ ↦ frameInvMultiplierMinus K1 (fun _ ↦ p.1) 0 x)
      (atTop ×ˢ atTop) (𝓝 (unboundedFrameMultiplier κ)) := by
    simp only [frameInvMultiplierMinus_def, unboundedFrameMultiplier_def]
    exact ((hLimM.comp tendsto_fst).const_mul 2).inv₀ (mul_ne_zero two_ne_zero hI)
  have hcP : Tendsto (fun p : ℝ × ℝ ↦ frameInvMultiplierPlus K1 (fun _ ↦ p.2) 0 x)
      (atTop ×ˢ atTop) (𝓝 (unboundedFrameMultiplier κ)) := by
    simp only [frameInvMultiplierPlus_def, unboundedFrameMultiplier_def]
    exact ((hLimP.comp tendsto_snd).const_mul 2).inv₀ (mul_ne_zero two_ne_zero hI)
  have hcd : ∀ s : ℝ, coordDeriv 0 u1 (updateCoord x 0 s) = deriv u s := fun s ↦ by
    have h1 : (fun t : ℝ ↦ u1 (updateCoord (updateCoord x 0 s) 0 t)) = u := funext fun t ↦ by
      simp [u1]
    rw [coordDeriv_def, h1, updateCoord_apply_same]
  have hIntM : Tendsto
      (fun p : ℝ × ℝ ↦ ∫ s in (x 0 - p.1)..(x 0),
        K1 x (updateCoord x 0 s) * coordDeriv 0 u1 (updateCoord x 0 s))
      (atTop ×ˢ atTop) (𝓝 (∫ s in Set.Iic (x 0), κ |x 0 - s| * deriv u s)) := by
    have heq : (fun p : ℝ × ℝ ↦ ∫ s in (x 0 - p.1)..(x 0),
          K1 x (updateCoord x 0 s) * coordDeriv 0 u1 (updateCoord x 0 s)) =
        fun p : ℝ × ℝ ↦ ∫ s in (x 0 - p.1)..(x 0), κ |x 0 - s| * deriv u s := funext fun p ↦ by
      simp only [K1, updateCoord_apply_same, hcd]
    rw [heq]
    have ha : Tendsto (fun p : ℝ × ℝ ↦ x 0 - p.1) (atTop ×ˢ atTop) atBot := by
      have hneg : Tendsto (fun p : ℝ × ℝ ↦ -p.1) (atTop ×ˢ atTop) atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_fst
      simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg
    exact intervalIntegral_tendsto_integral_Iic (x 0) huInt.integrableOn ha
  have hIntP : Tendsto
      (fun p : ℝ × ℝ ↦ ∫ s in (x 0)..(x 0 + p.2),
        K1 x (updateCoord x 0 s) * coordDeriv 0 u1 (updateCoord x 0 s))
      (atTop ×ˢ atTop) (𝓝 (∫ s in Set.Ioi (x 0), κ |x 0 - s| * deriv u s)) := by
    have heq : (fun p : ℝ × ℝ ↦ ∫ s in (x 0)..(x 0 + p.2),
          K1 x (updateCoord x 0 s) * coordDeriv 0 u1 (updateCoord x 0 s)) =
        fun p : ℝ × ℝ ↦ ∫ s in (x 0)..(x 0 + p.2), κ |x 0 - s| * deriv u s := funext fun p ↦ by
      simp only [K1, updateCoord_apply_same, hcd]
    rw [heq]
    exact intervalIntegral_tendsto_integral_Ioi (x 0) huInt.integrableOn
      (tendsto_const_nhds.add_atTop tendsto_snd)
  have hderivC : deriv (fun t : ℝ ↦ (u t : ℂ)) = fun s : ℝ ↦ ((deriv u s : ℝ) : ℂ) :=
    funext fun s ↦ ((hu s).hasDerivAt.ofReal_comp).deriv
  have hrhs : (unboundedNonlocalDeriv κ (fun s ↦ (u s : ℂ)) (x 0)).re =
      unboundedFrameMultiplier κ * (∫ s in Set.Iic (x 0), κ |x 0 - s| * deriv u s) +
        unboundedFrameMultiplier κ * (∫ s in Set.Ioi (x 0), κ |x 0 - s| * deriv u s) := by
    rw [unboundedNonlocalDeriv_def, unboundedNonlocalInt_def, hderivC]
    have hfun : (fun s : ℝ ↦ ((κ |x 0 - s| : ℝ) : ℂ) * ((deriv u s : ℝ) : ℂ)) =
        fun s : ℝ ↦ ((κ |x 0 - s| * deriv u s : ℝ) : ℂ) := funext fun s ↦ by
      rw [Complex.ofReal_mul]
    rw [hfun]
    have hintR : (∫ s : ℝ, ((κ |x 0 - s| * deriv u s : ℝ) : ℂ)) =
        ((∫ s : ℝ, κ |x 0 - s| * deriv u s : ℝ) : ℂ) := integral_ofReal
    rw [hintR, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← intervalIntegral.integral_Iic_add_Ioi (b := x 0) huInt.integrableOn huInt.integrableOn,
      mul_add]
  rw [hrhs]
  simp only [nonlocalPartDeriv_def]
  exact (hcM.mul hIntM).add (hcP.mul hIntP)

/-- Convolution of `κ(|x - x'|)` with `exp(i k x')` multiplies `exp(i k x)` by
`2 ∫_0^∞ κ(r) cos(k r) dr`. -/
theorem integral_kernel_abs_mul_exp_ik {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (k x : ℝ) :
    (∫ x' : ℝ, ((κ |x - x'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * x')) =
      ((2 * kernelCosTransform κ k : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
  let g : ℝ → ℂ := fun r ↦ ((κ |r| : ℝ) : ℂ) * Complex.exp (Complex.I * k * (x - r))
  have hsub : (∫ x' : ℝ, ((κ |x - x'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * x')) =
      ∫ r : ℝ, g r := by
    rw [← MeasureTheory.integral_sub_left_eq_self g volume x]
    refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
    dsimp only [g]
    congr 2
    push_cast
    ring
  have hg : g = fun r : ℝ ↦ Complex.exp (Complex.I * k * x) *
      (((κ |r| : ℝ) : ℂ) * Complex.exp (-Complex.I * k * r)) := funext fun r ↦ by
    dsimp only [g]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - (r : ℂ))) =
        Complex.exp (Complex.I * k * x) * Complex.exp (-Complex.I * k * r) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hsub, hg, integral_const_mul, integral_kernel_abs_mul_exp_neg_I hκ k, mul_comm]

/-- Action of `unboundedNonlocalInt κ` on `x' ↦ exp(i k x')`. -/
theorem unboundedNonlocalInt_exp_ik {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0) (k x : ℝ) :
    unboundedNonlocalInt κ (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x =
      ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) *
        Complex.exp (Complex.I * k * x) := by
  rw [unboundedNonlocalInt_def, integral_kernel_abs_mul_exp_ik hκ k x,
    unboundedFrameMultiplier_def, ← mul_assoc]
  congr 1; norm_cast; field_simp [hI]

private lemma deriv_exp_ik_spatial (k x : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x =
      Complex.I * k * Complex.exp (Complex.I * k * x) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * k) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * k))
  simpa [mul_comm] using (hd.cexp).deriv

private lemma unboundedNonlocalInt_const_mul (κ : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    unboundedNonlocalInt κ (fun s : ℝ ↦ c * φ s) x = c * unboundedNonlocalInt κ φ x := by
  rw [unboundedNonlocalInt_def, unboundedNonlocalInt_def]
  have hmul : (fun x' : ℝ ↦ ((κ |x - x'| : ℝ) : ℂ) * (c * φ x')) =
      fun x' : ℝ ↦ c * (((κ |x - x'| : ℝ) : ℂ) * φ x') := funext fun _ ↦ by ring
  rw [hmul, integral_const_mul]; ring

/-- Action of `\overline{D}_x` on `planeWave u₀ k ω (·) t`. -/
theorem unboundedNonlocalDeriv_planeWave {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0)
    (u₀ ω : ℂ) (k x t : ℝ) :
    unboundedNonlocalDeriv κ (fun s ↦ planeWave u₀ k ω s t) x =
      Complex.I * k * ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) *
        planeWave u₀ k ω x t := by
  have hfun : (fun s : ℝ ↦ planeWave u₀ k ω s t) =
      fun s : ℝ ↦ (u₀ * Complex.exp (-Complex.I * ω * t)) *
        Complex.exp (Complex.I * k * s) := funext fun s ↦ by
    rw [planeWave_apply, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hderiv : deriv (fun s : ℝ ↦ planeWave u₀ k ω s t) =
      fun s : ℝ ↦ (u₀ * Complex.exp (-Complex.I * ω * t) * (Complex.I * k)) *
        Complex.exp (Complex.I * k * s) := funext fun s ↦ by
    rw [hfun, deriv_const_mul_field, deriv_exp_ik_spatial]; ring
  rw [unboundedNonlocalDeriv_def, hderiv, unboundedNonlocalInt_const_mul,
    unboundedNonlocalInt_exp_ik hκ hI k x, planeWave_apply]
  have hexp : Complex.exp (-Complex.I * ω * (t : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc u₀ * Complex.exp (-Complex.I * ω * t) * (Complex.I * k) *
          (((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) *
            Complex.exp (Complex.I * k * x))
      = Complex.I * k * ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) *
          (u₀ * (Complex.exp (-Complex.I * ω * t) * Complex.exp (Complex.I * k * x))) := by ring
    _ = Complex.I * k * ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) *
          (u₀ * Complex.exp (Complex.I * (k * x - ω * t))) := by rw [hexp]

/-- Action of `\widetilde{D}_x \overline{D}_x` on `planeWave u₀ k ω (·) t`. -/
theorem unboundedNonlocalDualDeriv_unboundedNonlocalDeriv_planeWave {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0)
    (u₀ ω : ℂ) (k x t : ℝ) :
    unboundedNonlocalDualDeriv κ
        (unboundedNonlocalDeriv κ (fun s ↦ planeWave u₀ k ω s t)) x =
      -(k : ℂ) ^ 2 * ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 *
        planeWave u₀ k ω x t := by
  have h1 : unboundedNonlocalDeriv κ (fun s ↦ planeWave u₀ k ω s t) =
      fun y : ℝ ↦ (Complex.I * k *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) *
        u₀ * Complex.exp (-Complex.I * ω * t)) * Complex.exp (Complex.I * k * y) :=
    funext fun y ↦ by
      rw [unboundedNonlocalDeriv_planeWave hκ hI u₀ ω k y t, planeWave_apply]
      have hexp : Complex.exp (Complex.I * ((k : ℂ) * y - ω * t)) =
          Complex.exp (-Complex.I * ω * t) * Complex.exp (Complex.I * k * y) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
  have h2 : unboundedNonlocalInt κ
      (unboundedNonlocalDeriv κ (fun s ↦ planeWave u₀ k ω s t)) =
      fun y : ℝ ↦ (Complex.I * k *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 *
        u₀ * Complex.exp (-Complex.I * ω * t)) * Complex.exp (Complex.I * k * y) :=
    funext fun y ↦ by
      rw [h1, unboundedNonlocalInt_const_mul, unboundedNonlocalInt_exp_ik hκ hI k y]; ring
  rw [unboundedNonlocalDualDeriv_def, h2, deriv_const_mul_field, deriv_exp_ik_spatial,
    planeWave_apply]
  have hexp : Complex.exp (Complex.I * ((k : ℂ) * x - ω * t)) =
      Complex.exp (-Complex.I * ω * t) * Complex.exp (Complex.I * k * x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]
  calc (Complex.I * (k : ℂ) *
          ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 *
          u₀ * Complex.exp (-Complex.I * ω * t)) *
        (Complex.I * (k : ℂ) * Complex.exp (Complex.I * k * x))
      = Complex.I ^ 2 * (k : ℂ) ^ 2 *
          ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 *
          (u₀ * (Complex.exp (-Complex.I * ω * t) * Complex.exp (Complex.I * k * x))) := by ring
    _ = -(k : ℂ) ^ 2 * ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 *
          (u₀ * (Complex.exp (-Complex.I * ω * t) * Complex.exp (Complex.I * k * x))) := by
        rw [Complex.I_sq]; ring

/-- Second time derivative of `planeWave u₀ k ω x` equals `-ω ^ 2 * planeWave u₀ k ω x t`. -/
theorem deriv_deriv_planeWave_time (u₀ k ω : ℂ) (x t : ℝ) :
    deriv (deriv (planeWave u₀ k ω x)) t = -ω ^ 2 * planeWave u₀ k ω x t := by
  have hd1 : ∀ s : ℝ, deriv (planeWave u₀ k ω x) s =
      (-Complex.I * ω) * planeWave u₀ k ω x s := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (k * (x : ℂ) - ω * (τ : ℂ)))
        (-Complex.I * ω) s := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ω).const_sub
        (k * (x : ℂ))).const_mul Complex.I
    have hpw : planeWave u₀ k ω x =
        fun τ : ℝ ↦ u₀ * Complex.exp (Complex.I * (k * x - ω * τ)) :=
      funext fun τ ↦ planeWave_apply u₀ k ω x τ
    rw [hpw, deriv_const_mul_field, (h1.cexp).deriv]; ring
  rw [show deriv (planeWave u₀ k ω x) = fun s : ℝ ↦ (-Complex.I * ω) * planeWave u₀ k ω x s from
    funext hd1, deriv_const_mul_field, hd1 t]
  calc (-Complex.I * ω) * ((-Complex.I * ω) * planeWave u₀ k ω x t)
      = Complex.I ^ 2 * ω ^ 2 * planeWave u₀ k ω x t := by ring
    _ = -ω ^ 2 * planeWave u₀ k ω x t := by rw [Complex.I_sq]; ring

/-- General dispersion relation (`Eqs. (34)–(36)`): for `u₀ ≠ 0` and `ρ ≠ 0`,
`u(x, t) = u₀ exp(i (k x - ω t))` solves the 1D unbounded nonlocal elastodynamic PDE iff
`ω^2 = (E / ρ) k^2 (∫_0^∞ κ(r) cos(k r) dr / ∫_0^∞ κ(r) dr)^2`. -/
theorem isUnbounded1DElastodynamic_planeWave_iff {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0)
    {E ρ : ℝ} (hρ : ρ ≠ 0) {u₀ : ℂ} (hu₀ : u₀ ≠ 0) (k : ℝ) (ω : ℂ) :
    IsUnbounded1DElastodynamic E ρ κ (planeWave u₀ k ω) ↔
      ω ^ 2 = (E / ρ : ℂ) * (k : ℂ) ^ 2 *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 := by
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  constructor
  · intro hPDE
    have h0 := hPDE 0 0
    rw [unboundedNonlocalDualDeriv_unboundedNonlocalDeriv_planeWave hκ hI u₀ ω k 0 0,
      deriv_deriv_planeWave_time] at h0
    have hw : planeWave u₀ k ω 0 0 ≠ 0 := by simp [planeWave_apply, hu₀]
    have hcancel : (E : ℂ) * (-(k : ℂ) ^ 2 *
          ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2) =
        (ρ : ℂ) * (-ω ^ 2) :=
      mul_right_cancel₀ hw (by linear_combination h0)
    have hdiv : ((E : ℂ) * (k : ℂ) ^ 2 *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2) / (ρ : ℂ) = ω ^ 2 := by
      rw [div_eq_iff hρC]; linear_combination -hcancel
    rw [← hdiv]; ring
  · intro hdisp x t
    rw [unboundedNonlocalDualDeriv_unboundedNonlocalDeriv_planeWave hκ hI u₀ ω k x t,
      deriv_deriv_planeWave_time, hdisp]
    field_simp [hρC]

/-- Repaired double-integral form of `Eq. (36)` (`Main.tex:401`) including the canonical
frame-invariance normalization factor `(2 I_κ)^{-2} = c_-^* c_+^*`. -/
theorem repaired_dispersion_double_integral_eq {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0)
    (E ρ k x : ℝ) (ω : ℂ) :
    ω ^ 2 + (E / ρ : ℂ) * (Complex.I * k * Complex.exp (-Complex.I * k * x) *
        ((unboundedFrameMultiplier κ : ℝ) : ℂ) ^ 2) *
      deriv (fun y : ℝ ↦ ∫ x' : ℝ, ((κ |y - x'| : ℝ) : ℂ) *
        ∫ s' : ℝ, ((κ |x' - s'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * s')) x =
      ω ^ 2 - (E / ρ : ℂ) * (k : ℂ) ^ 2 *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 := by
  have hinner : (fun y : ℝ ↦ ∫ x' : ℝ, ((κ |y - x'| : ℝ) : ℂ) *
        ∫ s' : ℝ, ((κ |x' - s'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * s')) =
      fun y : ℝ ↦ ((2 * kernelCosTransform κ k : ℝ) : ℂ) ^ 2 *
        Complex.exp (Complex.I * k * y) := funext fun y ↦ by
    have h1 : (fun x' : ℝ ↦ ((κ |y - x'| : ℝ) : ℂ) *
          ∫ s' : ℝ, ((κ |x' - s'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * s')) =
        fun x' : ℝ ↦ ((2 * kernelCosTransform κ k : ℝ) : ℂ) *
          (((κ |y - x'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * x')) := funext fun x' ↦ by
      rw [integral_kernel_abs_mul_exp_ik hκ k x']; ring
    rw [h1, integral_const_mul, integral_kernel_abs_mul_exp_ik hκ k y]; ring
  rw [hinner, deriv_const_mul_field, deriv_exp_ik_spatial]
  have hexp : Complex.exp (-Complex.I * k * x) * Complex.exp (Complex.I * k * x) = 1 := by
    rw [← Complex.exp_add]; simp
  have hnorm : ((unboundedFrameMultiplier κ : ℝ) : ℂ) *
      ((2 * kernelCosTransform κ k : ℝ) : ℂ) =
      ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) := by
    rw [unboundedFrameMultiplier_def]; norm_cast; field_simp [hI]
  calc ω ^ 2 + (E / ρ : ℂ) * (Complex.I * k * Complex.exp (-Complex.I * k * x) *
          ((unboundedFrameMultiplier κ : ℝ) : ℂ) ^ 2) *
        (((2 * kernelCosTransform κ k : ℝ) : ℂ) ^ 2 *
          (Complex.I * k * Complex.exp (Complex.I * k * x)))
      = ω ^ 2 + (E / ρ : ℂ) * (Complex.I ^ 2 * (k : ℂ) ^ 2) *
          (Complex.exp (-Complex.I * k * x) * Complex.exp (Complex.I * k * x)) *
          (((unboundedFrameMultiplier κ : ℝ) : ℂ) *
            ((2 * kernelCosTransform κ k : ℝ) : ℂ)) ^ 2 := by ring
    _ = ω ^ 2 - (E / ρ : ℂ) * (k : ℂ) ^ 2 *
          ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.I_sq, hexp, hnorm]; ring

/-- **Erratum 5A** (`Main.tex:401`): the printed unnormalized double-integral term omits the
multiplier `(2 I_κ)^{-2}` and equals `(2 I_κ)^2` times the normalized dispersion term. -/
theorem printed_dispersion_step1_eq_unnormalized {κ : ℝ → ℝ}
    (hκ : Integrable (fun r : ℝ ↦ κ |r|)) (hI : halfLineKernelIntegral κ ≠ 0)
    (E ρ k x : ℝ) :
    Complex.I * k * Complex.exp (-Complex.I * k * x) * (E / ρ : ℂ) *
      deriv (fun y : ℝ ↦ ∫ x' : ℝ, ((κ |y - x'| : ℝ) : ℂ) *
        ∫ s' : ℝ, ((κ |x' - s'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * s')) x =
      -((2 * halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 * ((E / ρ : ℂ) * (k : ℂ) ^ 2 *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2) := by
  have hrep := repaired_dispersion_double_integral_eq hκ hI E ρ k x 0
  have hmul : ((2 * halfLineKernelIntegral κ : ℝ) : ℂ) *
      ((unboundedFrameMultiplier κ : ℝ) : ℂ) = 1 := by
    rw [unboundedFrameMultiplier_def]; norm_cast; exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero hI)
  set D := deriv (fun y : ℝ ↦ ∫ x' : ℝ, ((κ |y - x'| : ℝ) : ℂ) *
    ∫ s' : ℝ, ((κ |x' - s'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * s')) x
  have hrep' : (E / ρ : ℂ) * (Complex.I * k * Complex.exp (-Complex.I * k * x) *
      ((unboundedFrameMultiplier κ : ℝ) : ℂ) ^ 2) * D =
      -((E / ρ : ℂ) * (k : ℂ) ^ 2 *
        ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2) := by
    linear_combination hrep
  calc Complex.I * k * Complex.exp (-Complex.I * k * x) * (E / ρ : ℂ) * D
      = (((2 * halfLineKernelIntegral κ : ℝ) : ℂ) *
          ((unboundedFrameMultiplier κ : ℝ) : ℂ)) ^ 2 *
          (Complex.I * k * Complex.exp (-Complex.I * k * x) * (E / ρ : ℂ) * D) := by
        rw [hmul, one_pow, one_mul]
    _ = ((2 * halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 *
          ((E / ρ : ℂ) * (Complex.I * k * Complex.exp (-Complex.I * k * x) *
            ((unboundedFrameMultiplier κ : ℝ) : ℂ) ^ 2) * D) := by ring
    _ = -((2 * halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2 * ((E / ρ : ℂ) * (k : ℂ) ^ 2 *
          ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2) := by
        rw [hrep']; ring

/-- Boundedness of the cosine transform `|∫_0^∞ κ(r) cos(k r) dr| ≤ I_κ` for nonnegative
integrable kernels (`Main.tex:403–404`). -/
theorem abs_kernelCosTransform_le_halfLineKernelIntegral {κ : ℝ → ℝ}
    (hκ_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ κ r) (hκ_int : IntegrableOn κ (Set.Ioi (0 : ℝ)))
    (k : ℝ) :
    |kernelCosTransform κ k| ≤ halfLineKernelIntegral κ := by
  rw [kernelCosTransform_def, halfLineKernelIntegral_def]
  have hint : IntegrableOn (fun r : ℝ ↦ κ r * Real.cos (k * r)) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono hκ_int (hκ_int.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc |∫ r in Set.Ioi (0 : ℝ), κ r * Real.cos (k * r)|
      = ‖∫ r in Set.Ioi (0 : ℝ), κ r * Real.cos (k * r)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), ‖κ r * Real.cos (k * r)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), κ r := by
        refine setIntegral_mono_on hint.norm hκ_int measurableSet_Ioi fun r hr ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ_nn r hr)]
        exact mul_le_of_le_one_right (hκ_nn r hr) (Real.abs_cos_le_one _)

/-- Boundedness of the dispersion ratio `(ω / k)^2 ∈ [0, E / ρ]` for nonnegative integrable
kernels (`Main.tex:403–404`). -/
theorem wave_speed_sq_bound_of_nonneg_kernel {κ : ℝ → ℝ}
    (hκ_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ κ r) (hκ_int : IntegrableOn κ (Set.Ioi (0 : ℝ)))
    (hI : 0 < halfLineKernelIntegral κ) {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ)
    {k : ℝ} (hk : k ≠ 0) {ω : ℂ}
    (hdisp : ω ^ 2 = (E / ρ : ℂ) * (k : ℂ) ^ 2 *
      ((kernelCosTransform κ k / halfLineKernelIntegral κ : ℝ) : ℂ) ^ 2) :
    (ω / (k : ℂ)) ^ 2 = ((E / ρ *
      (kernelCosTransform κ k / halfLineKernelIntegral κ) ^ 2 : ℝ) : ℂ) ∧
    0 ≤ E / ρ * (kernelCosTransform κ k / halfLineKernelIntegral κ) ^ 2 ∧
    E / ρ * (kernelCosTransform κ k / halfLineKernelIntegral κ) ^ 2 ≤ E / ρ := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have heq : (ω / (k : ℂ)) ^ 2 = ((E / ρ *
      (kernelCosTransform κ k / halfLineKernelIntegral κ) ^ 2 : ℝ) : ℂ) := by
    rw [div_pow, hdisp]; push_cast; field_simp [hkC]
  have hsq_le : (kernelCosTransform κ k / halfLineKernelIntegral κ) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hI), sq_le_sq, abs_of_pos hI]
    exact abs_kernelCosTransform_le_halfLineKernelIntegral hκ_nn hκ_int k
  exact ⟨heq, mul_nonneg (div_nonneg hE hρ.le) (sq_nonneg _),
    mul_le_of_le_one_right (div_nonneg hE hρ.le) hsq_le⟩

end GeneralDispersion

/-! ### Exponential Kernel Dispersion Relation (`Eq. (37a)`, `Main.tex:411` & `420–426`) -/

section ExponentialDispersion

/-- 1D radial exponential kernel `κ_exp(r) = exp(-r / l₀)` (`l₀ > 0`). -/
noncomputable def expKernel1D (l₀ r : ℝ) : ℝ :=
  Real.exp (-r / l₀)
theorem expKernel1D_def (l₀ r : ℝ) :
    expKernel1D l₀ r = Real.exp (-r / l₀) := by rfl
@[simp, grind =] theorem expKernel1D_apply (l₀ r : ℝ) :
    expKernel1D l₀ r = Real.exp (-r / l₀) := by rfl

/-- Integrability of `r ↦ exp(-|r| / l₀)` on `ℝ` for `l₀ > 0`. -/
theorem integrable_expKernel1D_abs {l₀ : ℝ} (hl₀ : 0 < l₀) :
    Integrable (fun r : ℝ ↦ expKernel1D l₀ |r|) := by
  refine (TauCeti.integrable_exp_neg_mul_abs (inv_pos.mpr hl₀)).congr (ae_of_all _ fun r ↦ ?_)
  simp only [expKernel1D_apply]; congr 1; ring

/-- Half-line integral of the exponential kernel: `∫_0^∞ exp(-r / l₀) dr = l₀` (`l₀ > 0`). -/
theorem halfLineKernelIntegral_expKernel1D {l₀ : ℝ} (hl₀ : 0 < l₀) :
    halfLineKernelIntegral (expKernel1D l₀) = l₀ := by
  have htot := TauCeti.integral_exp_neg_mul_abs (inv_pos.mpr hl₀)
  have heq : (fun r : ℝ ↦ Real.exp (-(l₀⁻¹ * |r|))) = fun r : ℝ ↦ expKernel1D l₀ |r| :=
    funext fun r ↦ by simp only [expKernel1D_apply]; congr 1; ring
  rw [heq, integral_kernel_abs_eq_two_mul_halfLineKernelIntegral (integrable_expKernel1D_abs hl₀)]
    at htot
  have h2 : 2 * halfLineKernelIntegral (expKernel1D l₀) = 2 * l₀ := by
    rw [htot]; field_simp [hl₀.ne']
  linarith

/-- Two-sided complex Fourier transform of `exp(-|r| / l₀)`:
`∫_{-∞}^∞ exp(-|r| / l₀) exp(i k r) dr = 2 l₀ / (1 + k^2 l₀^2)` (`l₀ > 0`). -/
theorem integral_expKernel1D_abs_mul_exp_I {l₀ : ℝ} (hl₀ : 0 < l₀) (k : ℝ) :
    (∫ r : ℝ, ((expKernel1D l₀ |r| : ℝ) : ℂ) * Complex.exp (Complex.I * k * r)) =
      ((2 * l₀ / (1 + k ^ 2 * l₀ ^ 2) : ℝ) : ℂ) := by
  have h := TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs (inv_pos.mpr hl₀) k
  have heq : (fun x : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) *
        (Real.exp (-(l₀⁻¹ * |x|)) : ℂ)) =
      fun r : ℝ ↦ ((expKernel1D l₀ |r| : ℝ) : ℂ) * Complex.exp (Complex.I * k * r) :=
    funext fun r ↦ by
      have hdiv : -(l₀⁻¹ * |r|) = -|r| / l₀ := by field_simp [hl₀.ne']
      have hexp : Complex.exp ((k : ℂ) * r * Complex.I) = Complex.exp (Complex.I * k * r) := by
        congr 1; ring
      simp only [expKernel1D_apply, hdiv, hexp]
      ring
  rw [heq] at h; rw [h]; congr 1; field_simp [hl₀.ne']

/-- Half-line cosine transform of the exponential kernel:
`∫_0^∞ exp(-r / l₀) cos(k r) dr = l₀ / (1 + k^2 l₀^2)` (`l₀ > 0`). -/
theorem kernelCosTransform_expKernel1D {l₀ : ℝ} (hl₀ : 0 < l₀) (k : ℝ) :
    kernelCosTransform (expKernel1D l₀) k = l₀ / (1 + k ^ 2 * l₀ ^ 2) := by
  have h1 := integral_kernel_abs_mul_exp_neg_I (integrable_expKernel1D_abs hl₀) (-k)
  have h2 := integral_expKernel1D_abs_mul_exp_I hl₀ k
  have heq : (fun r : ℝ ↦ ((expKernel1D l₀ |r| : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (-k : ℝ) * r)) =
      fun r : ℝ ↦ ((expKernel1D l₀ |r| : ℝ) : ℂ) * Complex.exp (Complex.I * k * r) :=
    funext fun r ↦ by push_cast; ring_nf
  rw [heq, h2] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re, kernelCosTransform_def] at hre
  have hcos : (∫ r : ℝ in Set.Ioi (0 : ℝ), expKernel1D l₀ r * Real.cos (-k * r)) =
      ∫ r : ℝ in Set.Ioi (0 : ℝ), expKernel1D l₀ r * Real.cos (k * r) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [neg_mul, Real.cos_neg]
  rw [hcos, ← kernelCosTransform_def] at hre
  have hden : 1 + k ^ 2 * l₀ ^ 2 ≠ 0 := by positivity
  calc kernelCosTransform (expKernel1D l₀) k
      = (2 * kernelCosTransform (expKernel1D l₀) k) / 2 := by ring
    _ = (2 * l₀ / (1 + k ^ 2 * l₀ ^ 2)) / 2 := by rw [← hre]
    _ = l₀ / (1 + k ^ 2 * l₀ ^ 2) := by field_simp [hden]

/-- Spatial decay (`deriv (expKernel1D l₀) r < 0`) and Fourier positive-definiteness
(`0 < kernelCosTransform (expKernel1D l₀) k`) for `expKernel1D l₀` (`l₀ > 0`, `Main.tex:403–404`).
-/
theorem expKernel1D_decay_and_positiveDefinite {l₀ : ℝ} (hl₀ : 0 < l₀) :
    (∀ r : ℝ, deriv (expKernel1D l₀) r < 0) ∧
      ∀ k : ℝ, 0 < kernelCosTransform (expKernel1D l₀) k := by
  refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
  · have hd : HasDerivAt (expKernel1D l₀) (Real.exp (-r / l₀) * (-1 / l₀)) r := by
      have heq : expKernel1D l₀ = fun s : ℝ ↦ Real.exp (-s / l₀) :=
        funext fun s ↦ expKernel1D_apply l₀ s
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / l₀) (-1 / l₀) r :=
        (hasDerivAt_id r).neg.div_const l₀
      rw [heq]
      exact hlin.exp
    rw [hd.deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (by norm_num) hl₀)
  · rw [kernelCosTransform_expKernel1D hl₀ k]
    exact div_pos hl₀ (by positivity)

/-- Exponential-kernel dispersion relation (`Eq. (37a)`, `Main.tex:411`): for `l₀ > 0`, `u₀ ≠ 0`,
and `ρ ≠ 0`, `u(x, t) = u₀ exp(i (k x - ω t))` solves the 1D nonlocal elastodynamic PDE iff
`ω^2 = (E / ρ) k^2 / (1 + k^2 l₀^2)^2`. -/
theorem isUnbounded1DElastodynamic_expKernel1D_planeWave_iff {l₀ : ℝ} (hl₀ : 0 < l₀)
    {E ρ : ℝ} (hρ : ρ ≠ 0) {u₀ : ℂ} (hu₀ : u₀ ≠ 0) (k : ℝ) (ω : ℂ) :
    IsUnbounded1DElastodynamic E ρ (expKernel1D l₀) (planeWave u₀ k ω) ↔
      ω ^ 2 = ((E / ρ * k ^ 2 / (1 + k ^ 2 * l₀ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [isUnbounded1DElastodynamic_planeWave_iff (integrable_expKernel1D_abs hl₀)
    (by rw [halfLineKernelIntegral_expKernel1D hl₀]; exact hl₀.ne') hρ hu₀ k ω,
    kernelCosTransform_expKernel1D hl₀ k, halfLineKernelIntegral_expKernel1D hl₀]
  have hden : 1 + k ^ 2 * l₀ ^ 2 ≠ 0 := by positivity
  have hratio : (l₀ / (1 + k ^ 2 * l₀ ^ 2)) / l₀ = 1 / (1 + k ^ 2 * l₀ ^ 2) := by
    field_simp [hl₀.ne', hden]
  rw [hratio, show (E / ρ : ℂ) * (k : ℂ) ^ 2 * ((1 / (1 + k ^ 2 * l₀ ^ 2) : ℝ) : ℂ) ^ 2 =
      ((E / ρ * k ^ 2 / (1 + k ^ 2 * l₀ ^ 2) ^ 2 : ℝ) : ℂ) by
        norm_cast; field_simp]

/-- **Erratum 5A** concrete verification on the exponential kernel (`Main.tex:401` vs. `411`):
the printed unnormalized expression in `Eq. (36)` differs from `Eq. (37a)` by `(2 l₀)^2`, and in
particular fails at `l₀ = 1` (or any `l₀ > 0` with `2 l₀ ≠ 1`) when `E, ρ, k ≠ 0`. -/
theorem erratum_5A_expKernel_unnormalized_mismatch {l₀ : ℝ} (hl₀ : 0 < l₀)
    (E ρ k x : ℝ) (ω : ℂ) :
    ω ^ 2 + Complex.I * k * Complex.exp (-Complex.I * k * x) * (E / ρ : ℂ) *
      deriv (fun y : ℝ ↦ ∫ x' : ℝ, ((expKernel1D l₀ |y - x'| : ℝ) : ℂ) *
        ∫ s' : ℝ, ((expKernel1D l₀ |x' - s'| : ℝ) : ℂ) * Complex.exp (Complex.I * k * s')) x =
      ω ^ 2 - (((2 * l₀) ^ 2 * (E / ρ * k ^ 2 / (1 + k ^ 2 * l₀ ^ 2) ^ 2) : ℝ) : ℂ) := by
  have h := printed_dispersion_step1_eq_unnormalized (integrable_expKernel1D_abs hl₀)
    (by rw [halfLineKernelIntegral_expKernel1D hl₀]; exact hl₀.ne') E ρ k x
  rw [halfLineKernelIntegral_expKernel1D hl₀, kernelCosTransform_expKernel1D hl₀ k] at h
  have hden : 1 + k ^ 2 * l₀ ^ 2 ≠ 0 := by positivity
  have hratio : (l₀ / (1 + k ^ 2 * l₀ ^ 2)) / l₀ = 1 / (1 + k ^ 2 * l₀ ^ 2) := by
    field_simp [hl₀.ne', hden]
  rw [hratio, show -((2 * l₀ : ℝ) : ℂ) ^ 2 * ((E / ρ : ℂ) * (k : ℂ) ^ 2 *
      ((1 / (1 + k ^ 2 * l₀ ^ 2) : ℝ) : ℂ) ^ 2) =
      -(((2 * l₀) ^ 2 * (E / ρ * k ^ 2 / (1 + k ^ 2 * l₀ ^ 2) ^ 2) : ℝ) : ℂ) by
        norm_cast; field_simp] at h
  linear_combination h

/-- Phase velocity `c_p(k) = √(E / ρ) / (1 + k^2 l₀^2)` of the exponential-kernel nonlocal solid
(`Eq. (37a)`, `Main.tex:411`, `420–426`). -/
noncomputable def expPhaseVelocity (E ρ l₀ k : ℝ) : ℝ :=
  Real.sqrt (E / ρ) / (1 + k ^ 2 * l₀ ^ 2)
theorem expPhaseVelocity_def (E ρ l₀ k : ℝ) :
    expPhaseVelocity E ρ l₀ k = Real.sqrt (E / ρ) / (1 + k ^ 2 * l₀ ^ 2) := by rfl

/-- Squared phase velocity `(c_p(k))^2 = (E / ρ) (1 + k^2 l₀^2)^{-2}` for `0 ≤ E / ρ`. -/
theorem expPhaseVelocity_sq {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ) (l₀ k : ℝ) :
    (expPhaseVelocity E ρ l₀ k) ^ 2 = E / ρ * (1 / (1 + k ^ 2 * l₀ ^ 2)) ^ 2 := by
  rw [expPhaseVelocity_def, div_pow, Real.sq_sqrt (div_nonneg hE hρ.le)]; field_simp

/-- Strict positivity of `expPhaseVelocity` for `E > 0` and `ρ > 0`. -/
theorem expPhaseVelocity_pos {E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) (l₀ k : ℝ) :
    0 < expPhaseVelocity E ρ l₀ k :=
  div_pos (Real.sqrt_pos.mpr (div_pos hE hρ)) (by positivity)

/-- Zero attenuation (`Main.tex:420`): every frequency `ω` satisfying `Eq. (37a)` with `E, ρ > 0`
is purely real (`ω.im = 0`). -/
theorem expKernel1D_zero_attenuation {E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) (l₀ k : ℝ) {ω : ℂ}
    (hdisp : ω ^ 2 = ((E / ρ * k ^ 2 / (1 + k ^ 2 * l₀ ^ 2) ^ 2 : ℝ) : ℂ)) :
    ω.im = 0 := by
  have hval : E / ρ * k ^ 2 / (1 + k ^ 2 * l₀ ^ 2) ^ 2 =
      (expPhaseVelocity E ρ l₀ k * k) ^ 2 := by
    rw [mul_pow, expPhaseVelocity_sq hE.le hρ l₀ k]; field_simp
  have hsq : ω ^ 2 = ((expPhaseVelocity E ρ l₀ k * k : ℝ) : ℂ) ^ 2 := by
    rw [hdisp, hval, Complex.ofReal_pow]
  rcases mul_eq_zero.mp (by linear_combination hsq :
      (ω - ((expPhaseVelocity E ρ l₀ k * k : ℝ) : ℂ)) *
        (ω + ((expPhaseVelocity E ρ l₀ k * k : ℝ) : ℂ)) = 0) with h1 | h2
  · rw [sub_eq_zero.mp h1, Complex.ofReal_im]
  · rw [eq_neg_of_add_eq_zero_left h2, Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- Strict softening (`Main.tex:420`): for `E, ρ, l₀ > 0` and `k ≠ 0`, `c_p(k) < √(E / ρ)`. -/
theorem expPhaseVelocity_lt_classical {E ρ l₀ k : ℝ}
    (hE : 0 < E) (hρ : 0 < ρ) (hl₀ : 0 < l₀) (hk : k ≠ 0) :
    expPhaseVelocity E ρ l₀ k < Real.sqrt (E / ρ) :=
  div_lt_self (Real.sqrt_pos.mpr (div_pos hE hρ))
    (by have := mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_pos hl₀); linarith)

/-- Strict decrease of `expPhaseVelocity` with respect to wavenumber magnitude `|k|`. -/
theorem expPhaseVelocity_strictAnti_abs_k {E ρ l₀ k₁ k₂ : ℝ}
    (hE : 0 < E) (hρ : 0 < ρ) (hl₀ : 0 < l₀) (hk : |k₁| < |k₂|) :
    expPhaseVelocity E ρ l₀ k₂ < expPhaseVelocity E ρ l₀ k₁ := by
  have hsq : k₁ ^ 2 < k₂ ^ 2 := sq_lt_sq.mpr hk
  exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr (div_pos hE hρ)) (by positivity)
    (by nlinarith [sq_pos_of_pos hl₀])

/-- Strict decrease of `expPhaseVelocity` with respect to internal length scale `l₀ > 0`. -/
theorem expPhaseVelocity_strictAnti_l0 {E ρ l₁ l₂ k : ℝ}
    (hE : 0 < E) (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl : l₁ < l₂) (hk : k ≠ 0) :
    expPhaseVelocity E ρ l₂ k < expPhaseVelocity E ρ l₁ k := by
  have hsq : l₁ ^ 2 < l₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hl₁, abs_of_pos (hl₁.trans hl)])
  exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr (div_pos hE hρ)) (by positivity)
    (by nlinarith [sq_pos_of_ne_zero hk])

/-- Classical wave-speed recovery `c_p → √(E / ρ)` as `l₀ → 0⁺`. -/
theorem tendsto_expPhaseVelocity_l0_nhdsGT_zero (E ρ k : ℝ) :
    Tendsto (fun l₀ : ℝ ↦ expPhaseVelocity E ρ l₀ k) (𝓝[>] 0) (𝓝 (Real.sqrt (E / ρ))) := by
  have hcont : Continuous (fun l₀ : ℝ ↦ expPhaseVelocity E ρ l₀ k) := by
    simp only [expPhaseVelocity_def]
    exact continuous_const.div
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2))) (fun l₀ ↦ by positivity)
  simpa [expPhaseVelocity_def] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-- Classical wave-speed recovery `c_p → √(E / ρ)` as `k → 0`. -/
theorem tendsto_expPhaseVelocity_k_nhds_zero (E ρ l₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ expPhaseVelocity E ρ l₀ k) (𝓝 0) (𝓝 (Real.sqrt (E / ρ))) := by
  have hcont : Continuous (fun k : ℝ ↦ expPhaseVelocity E ρ l₀ k) := by
    simp only [expPhaseVelocity_def]
    exact continuous_const.div
      (continuous_const.add ((continuous_id.pow 2).mul continuous_const)) (fun k ↦ by positivity)
  simpa [expPhaseVelocity_def] using hcont.tendsto (0 : ℝ)

end ExponentialDispersion

end Papers.arxiv_2104_05818
