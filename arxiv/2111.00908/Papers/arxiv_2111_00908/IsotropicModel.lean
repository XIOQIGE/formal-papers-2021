module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2111_00908.MagnonPhononCoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Dimensional Isotropic Model, Spectral Functions, and Sum Rules

Spherical Brillouin-zone reduction (`\label{najsestnew6}`), isotropic magnon dispersion,
zero-temperature emission limit and continuum singular-locus support, Fock and renormalized
magnon spectral functions, exact Fock spectral sum rules, and Sec. IV.B clarifications for
Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`, Sec. IV.A and Sec. IV.B lines 654, 668, 670).
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».sphereRadiusOfBZVolume`,
  `volume_ball_sphereRadiusOfBZVolume`, `integral_ball_radial_fin_three`,
  `integral_ball_radial_fin_three_complex`: volume-matching spherical Brillouin-zone radius
  $K = (3\Omega_{\mathrm{BZ}} / (4\pi))^{1/3}$ and 3D radial integration formulas.
* `Papers.«arxiv-2111.00908».isotropicCouplingStrength`, `isotropicMagnonPhononCoupling`,
  `isotropicMagnonPhononCoupling_eq_retarded_ball`, `isotropicMagnonPhononCoupling_scale_sq`:
  isotropic coupling strength $\mathcal{A}$, reduced self-energy `\label{najsestnew6}`, exact
  derivation from `\label{najsestnew5}`, and quadratic scaling in $\mathcal{A}$.
* `Papers.«arxiv-2111.00908».modelMagnonDispersion`, `zeroTempIsotropicCoupling`,
  `tendsto_isotropicMagnonPhononCoupling_atTop`, `modelMagnonDispersion_image_Icc`,
  `zeroTemp_emission_pole_locus`, `absorption_pole_locus`, `finiteTemp_pole_locus_union`:
  model magnon dispersion, $T \to 0$ emission limit, and continuum pole intervals.
* `Papers.«arxiv-2111.00908».magnonSpectralFn`, `fockSpectralFn`, `totalSpectralFn`,
  `fockTotalSpectral`, `magnonSpectralFn_eq`, `integral_fockSpectralFn`,
  `integral_fockTotalSpectral`: retarded spectral functions, Lorentzian positivity, and sum rules.
* `Papers.«arxiv-2111.00908».errata_line654_resonance_mismatch`,
  `invertedSpinRetardedFockMagnon`, `errata_line668_inverted_spin_spectral_neg`,
  `errata_line670_bose_mul_fockTotalSpectral_neg`,
  `errata_line670_bose_mul_totalSpectralFn_neg`,
  `errata_line670_not_integrable_bose_mul_fockTotalSpectral`: resonance, spin-index, and
  regularization clarifications for Sec. IV.B.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. IV.A: spherical Brillouin-zone radius, isotropic coupling strength
  $\mathcal{A}$, radial coupling `\label{najsestnew6}`, and model parameters.
* `arXiv:2111.00908v1`, Sec. IV.B: scaling in $\mathcal{A}$, $T \to 0$ emission continuum
  $[0.05, 0.15]\,\mathrm{eV}$ vs finite-$T$ continuum $[-0.05, 0.15]\,\mathrm{eV}$, spectral
  functions $A^{\mathrm{M}}(k, \omega)$ and $A^{\mathrm{M}}(\omega)$, and formalization notes
  for lines 654, 668, and 670.
-/

public section

namespace Papers.arxiv_2111_00908

open Complex MeasureTheory Filter Metric Set
open scoped Topology Interval

/-! ### 1. 3D Spherical Brillouin Zone and Radial Reduction -/

/-- Radius $K = (3 \Omega_{\mathrm{BZ}} / (4\pi))^{1/3}$ of a 3D sphere having volume
$\Omega_{\mathrm{BZ}}$. -/
noncomputable def sphereRadiusOfBZVolume (ΩBZ : ℝ) : ℝ :=
  (3 * ΩBZ / (4 * Real.pi)) ^ ((1 : ℝ) / 3)

theorem sphereRadiusOfBZVolume_def (ΩBZ : ℝ) :
    sphereRadiusOfBZVolume ΩBZ = (3 * ΩBZ / (4 * Real.pi)) ^ ((1 : ℝ) / 3) :=
  (rfl)

@[simp]
theorem sphereRadiusOfBZVolume_apply (ΩBZ : ℝ) :
    sphereRadiusOfBZVolume ΩBZ = (3 * ΩBZ / (4 * Real.pi)) ^ ((1 : ℝ) / 3) :=
  (rfl)

/-- For $\Omega_{\mathrm{BZ}} \ge 0$, `sphereRadiusOfBZVolume ΩBZ` is nonnegative. -/
theorem sphereRadiusOfBZVolume_nonneg {ΩBZ : ℝ} (hΩ : 0 ≤ ΩBZ) :
    0 ≤ sphereRadiusOfBZVolume ΩBZ :=
  Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) hΩ) (by positivity)) _

/-- For $\Omega_{\mathrm{BZ}} > 0$, `sphereRadiusOfBZVolume ΩBZ` is strictly positive. -/
theorem sphereRadiusOfBZVolume_pos {ΩBZ : ℝ} (hΩ : 0 < ΩBZ) :
    0 < sphereRadiusOfBZVolume ΩBZ :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) hΩ) (by positivity)) _

/-- The volume of the open 3D Euclidean ball of radius `sphereRadiusOfBZVolume ΩBZ` equals
$\Omega_{\mathrm{BZ}}$ for $\Omega_{\mathrm{BZ}} > 0$. -/
theorem volume_ball_sphereRadiusOfBZVolume {ΩBZ : ℝ} (hΩ : 0 < ΩBZ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin 3)) (sphereRadiusOfBZVolume ΩBZ)) =
      ENNReal.ofReal ΩBZ := by
  have hK : 0 ≤ sphereRadiusOfBZVolume ΩBZ := sphereRadiusOfBZVolume_nonneg hΩ.le
  have hcube : sphereRadiusOfBZVolume ΩBZ ^ 3 = 3 * ΩBZ / (4 * Real.pi) := by
    rw [sphereRadiusOfBZVolume_apply, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (div_nonneg (mul_nonneg (by norm_num) hΩ.le) (by positivity))]
    norm_num
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hK, hcube,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num) hΩ.le) (by positivity))]
  congr 1
  field_simp [Real.pi_ne_zero]

private lemma three_mul_volume_ball_one_toReal :
    ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal) = 4 * Real.pi := by
  rw [finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

/-- On `EuclideanSpace ℝ (Fin 3)`, if a measurable radial function $q \mapsto f(\|q\|)$ is
integrable on `ball 0 K` ($K \ge 0$), then $r \mapsto 4\pi r^2 f(r)$ is interval-integrable on
$[0, K]$. -/
private lemma intervalIntegrable_radial_fin_three {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {K : ℝ} (hK : 0 ≤ K) {f : ℝ → E} (hf : Measurable f)
    (hint : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) ↦ f ‖q‖) (ball 0 K)) :
    IntervalIntegrable (fun r : ℝ ↦ 4 * Real.pi * r ^ 2 * ‖f r‖) volume 0 K := by
  let h : ℝ → ENNReal := Set.indicator (Set.Iio K) fun r ↦ ‖f r‖ₑ
  have hh : Measurable h := Measurable.indicator hf.eNorm measurableSet_Iio
  have hcomp := MeasureTheory.lintegral_comp_norm (V := EuclideanSpace ℝ (Fin 3)) hh
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ h ‖x‖) =
      (ball (0 : EuclideanSpace ℝ (Fin 3)) K).indicator (fun q ↦ ‖f ‖q‖‖ₑ) := by
    ext x
    dsimp only [h]
    by_cases hx : ‖x‖ < K
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hx),
        Set.indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (mt mem_ball_zero_iff.mp hx)]
  rw [heq, lintegral_indicator measurableSet_ball] at hcomp
  have hlt : ∫⁻ r in Ioi (0 : ℝ), h r * ENNReal.ofReal (r ^ (3 - 1)) < ⊤ := by
    have hfin : (∫⁻ q in ball (0 : EuclideanSpace ℝ (Fin 3)) K, ‖f ‖q‖‖ₑ) < ⊤ := hint.2
    rw [hcomp, finrank_euclideanSpace_fin, Nat.cast_ofNat, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_one, one_pow, one_mul] at hfin
    have hconst : ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (Real.pi * 4 / 3) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_contra! hge
    rw [top_le_iff.mp hge, ENNReal.mul_top hconst] at hfin
    exact lt_irrefl ⊤ hfin
  have hIoo : ∫⁻ r in Set.Ioo 0 K, ‖4 * Real.pi * r ^ 2 * ‖f r‖‖ₑ < ⊤ := by
    have hcongr : ∫⁻ r in Set.Ioo 0 K, ‖4 * Real.pi * r ^ 2 * ‖f r‖‖ₑ =
        ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), h r * ENNReal.ofReal (r ^ (3 - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hset : Ioi (0 : ℝ) ∩ Set.Iio K = Set.Ioo 0 K := rfl
      rw [← lintegral_indicator measurableSet_Ioo, ← hset,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr0 : 0 < r
      · by_cases hrK : r < K
        · simp only [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) ∩ Iio K from ⟨hr0, hrK⟩),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), h,
            Set.indicator_of_mem (Set.mem_Iio.mpr hrK), Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * r ^ 2 * ‖f r‖)]
          rw [show 4 * Real.pi * r ^ 2 * ‖f r‖ = 4 * Real.pi * (‖f r‖ * r ^ 2) by ring,
            ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) ∩ Iio K from fun h' ↦ hrK h'.2),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hr0)]
          dsimp only [h]
          rw [Set.indicator_of_notMem hrK, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) ∩ Iio K from fun h' ↦ hr0 h'.1),
          Set.indicator_of_notMem hr0]
    rw [hcongr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK]
  refine ⟨((by fun_prop : Measurable fun r : ℝ ↦ 4 * Real.pi * r ^ 2).mul
    hf.norm).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact hIoo

/-- Real spherical-shell integral identity on `EuclideanSpace ℝ (Fin 3)` over `ball 0 K` ($K \ge
0$). -/
theorem integral_ball_radial_fin_three {K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) ↦ f ‖q‖) (ball 0 K)) :
    ∫ q in ball (0 : EuclideanSpace ℝ (Fin 3)) K, f ‖q‖ =
      ∫ r in (0 : ℝ)..K, 4 * Real.pi * r ^ 2 * f r := by
  let h : ℝ → ℝ := (Set.Iio K).indicator f
  have hh_meas : Measurable h := Measurable.indicator hf measurableSet_Iio
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ h ‖x‖) =
      (ball (0 : EuclideanSpace ℝ (Fin 3)) K).indicator (fun q ↦ f ‖q‖) := by
    ext x
    dsimp only [h]
    by_cases hx : ‖x‖ < K
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hx),
        Set.indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (mt mem_ball_zero_iff.mp hx)]
  have hint_vol : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ h ‖x‖) volume := by
    rw [heq, integrable_indicator_iff measurableSet_ball]
    exact hint
  have hcomp := MeasureTheory.integral_comp_norm hh_meas hint_vol
  have hsub : Ioi (0 : ℝ) ∩ Set.Iio K = Set.Ioo 0 K := rfl
  have hind : (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) * h r) =
      (Set.Iio K).indicator (fun r : ℝ ↦ r ^ 2 * f r) := by
    ext r
    simp [h, Set.indicator_apply]
  rw [heq, integral_indicator measurableSet_ball, three_mul_volume_ball_one_toReal,
    hind, setIntegral_indicator measurableSet_Iio, hsub,
    ← MeasureTheory.integral_const_mul] at hcomp
  rw [hcomp, intervalIntegral.integral_of_le hK, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring

/-- Complex spherical-shell integral identity on `EuclideanSpace ℝ (Fin 3)` over `ball 0 K` ($K \ge
0$). -/
theorem integral_ball_radial_fin_three_complex {K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℂ} (hf : Measurable f)
    (hint : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) ↦ f ‖q‖) (ball 0 K)) :
    ∫ q in ball (0 : EuclideanSpace ℝ (Fin 3)) K, f ‖q‖ =
      ∫ r in (0 : ℝ)..K, ((4 * Real.pi * r ^ 2 : ℝ) : ℂ) * f r := by
  have hint_re : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) ↦ (f ‖q‖).re) (ball 0 K) :=
    Complex.reCLM.integrable_comp hint
  have hint_im : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) ↦ (f ‖q‖).im) (ball 0 K) :=
    Complex.imCLM.integrable_comp hint
  have hre := integral_ball_radial_fin_three hK (Complex.continuous_re.measurable.comp hf) hint_re
  have him := integral_ball_radial_fin_three hK (Complex.continuous_im.measurable.comp hf) hint_im
  simp only [Function.comp_def] at hre him
  have hnorm_int := intervalIntegrable_radial_fin_three hK hf hint
  have hint_rhs : IntervalIntegrable
      (fun r : ℝ ↦ ((4 * Real.pi * r ^ 2 : ℝ) : ℂ) * f r) volume 0 K := by
    refine hnorm_int.mono_fun ?_ ?_
    · rw [uIoc_of_le hK]
      exact (Measurable.mul (by fun_prop) hf).aestronglyMeasurable
    · refine ae_of_all _ fun r ↦ ?_
      dsimp only
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    simp only [Complex.reCLM_apply] at hre ⊢
    rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_rhs]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply] at him ⊢
    rw [him, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_rhs]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]

/-! ### 2. Isotropic Magnon-Phonon Coupling and Model Dispersion -/

/-- Effective magnon-phonon coupling strength $\mathcal{A} = |\mathcal{U}| \,
|\overline{\mathcal{G}}_\uparrow + \overline{\mathcal{G}}_\downarrow| \sqrt{\overline{g}^2}$
(`\label{najsestnew6}`). -/
noncomputable def isotropicCouplingStrength (U : ℝ) (Gbar : Spin → ℝ) (gbarSq : ℝ) : ℝ :=
  |U| * |Gbar spinUp + Gbar spinDown| * Real.sqrt gbarSq

theorem isotropicCouplingStrength_def (U : ℝ) (Gbar : Spin → ℝ) (gbarSq : ℝ) :
    isotropicCouplingStrength U Gbar gbarSq =
      |U| * |Gbar spinUp + Gbar spinDown| * Real.sqrt gbarSq :=
  (rfl)

@[simp]
theorem isotropicCouplingStrength_apply (U : ℝ) (Gbar : Spin → ℝ) (gbarSq : ℝ) :
    isotropicCouplingStrength U Gbar gbarSq =
      |U| * |Gbar spinUp + Gbar spinDown| * Real.sqrt gbarSq :=
  (rfl)

/-- `isotropicCouplingStrength` is nonnegative. -/
theorem isotropicCouplingStrength_nonneg (U : ℝ) (Gbar : Spin → ℝ) (gbarSq : ℝ) :
    0 ≤ isotropicCouplingStrength U Gbar gbarSq :=
  mul_nonneg (mul_nonneg (abs_nonneg U) (abs_nonneg _)) (Real.sqrt_nonneg gbarSq)

/-- Squared coupling identity $\mathcal{A}^2 = \mathcal{U}^2 (\overline{\mathcal{G}}_\uparrow +
\overline{\mathcal{G}}_\downarrow)^2 \overline{g}^2$ for $\overline{g}^2 \ge 0$. -/
theorem isotropicCouplingStrength_sq (U : ℝ) (Gbar : Spin → ℝ) {gbarSq : ℝ} (hg : 0 ≤ gbarSq) :
    isotropicCouplingStrength U Gbar gbarSq ^ 2 =
      U ^ 2 * (Gbar spinUp + Gbar spinDown) ^ 2 * gbarSq := by
  rw [isotropicCouplingStrength_apply, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hg]

/-- Retarded magnon-phonon coupling in the 3D isotropic spherical Brillouin-zone model
(`\label{najsestnew6}`). -/
noncomputable def isotropicMagnonPhononCoupling (K ΩBZ A β ωP : ℝ) (ωM : ℝ → ℝ)
    (ω η : ℝ) : ℂ :=
  ((A ^ 2 : ℝ) : ℂ) *
    ∫ q in (0 : ℝ)..K,
      ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) * retardedMagnonPhononKernel β ωP (ωM q) ω η

theorem isotropicMagnonPhononCoupling_def (K ΩBZ A β ωP : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    isotropicMagnonPhononCoupling K ΩBZ A β ωP ωM ω η =
      ((A ^ 2 : ℝ) : ℂ) *
        ∫ q in (0 : ℝ)..K,
          ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) *
            retardedMagnonPhononKernel β ωP (ωM q) ω η :=
  (rfl)

@[simp]
theorem isotropicMagnonPhononCoupling_apply (K ΩBZ A β ωP : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    isotropicMagnonPhononCoupling K ΩBZ A β ωP ωM ω η =
      ((A ^ 2 : ℝ) : ℂ) *
        ∫ q in (0 : ℝ)..K,
          ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) *
            retardedMagnonPhononKernel β ωP (ωM q) ω η :=
  (rfl)

/-- Quadratic scaling $\Delta_{\mathrm{MP}}^r(\mathcal{A}) = \mathcal{A}^2
\Delta_{\mathrm{MP}}^r(1)$ in the coupling strength $\mathcal{A}$ (Sec. IV.B). -/
theorem isotropicMagnonPhononCoupling_scale_sq (K ΩBZ A β ωP : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    isotropicMagnonPhononCoupling K ΩBZ A β ωP ωM ω η =
      ((A ^ 2 : ℝ) : ℂ) * isotropicMagnonPhononCoupling K ΩBZ 1 β ωP ωM ω η := by
  simp [isotropicMagnonPhononCoupling_apply]

private lemma measurable_retardedMagnonPhononKernel {β ωP : ℝ} {ωM : ℝ → ℝ}
    (hωM : Measurable ωM) (ω η : ℝ) :
    Measurable fun r : ℝ ↦ retardedMagnonPhononKernel β ωP (ωM r) ω η := by
  have hb : Measurable fun r : ℝ ↦ Real.boseDistribution β (ωM r) := by
    have hfun : (fun r : ℝ ↦ Real.boseDistribution β (ωM r)) =
        fun r ↦ (Real.exp (β * ωM r) - 1)⁻¹ := by
      ext r; exact Real.boseDistribution_apply β (ωM r)
    rw [hfun]
    exact (((Real.continuous_exp.measurable.comp (measurable_const.mul hωM)).sub
      measurable_const).inv)
  have hrew : (fun r : ℝ ↦ retardedMagnonPhononKernel β ωP (ωM r) ω η) =
      fun r ↦ ((Real.boseDistribution β ωP - Real.boseDistribution β (ωM r) : ℝ) : ℂ) /
          ((ω : ℂ) + (ωP : ℂ) - (ωM r : ℂ) + Complex.I * (η : ℂ)) +
        ((1 + Real.boseDistribution β ωP + Real.boseDistribution β (ωM r) : ℝ) : ℂ) /
          ((ω : ℂ) - (ωP : ℂ) - (ωM r : ℂ) + Complex.I * (η : ℂ)) := by
    ext r; exact retardedMagnonPhononKernel_def β ωP (ωM r) ω η
  rw [hrew]
  refine Measurable.add ?_ ?_
  · refine (Complex.continuous_ofReal.measurable.comp (measurable_const.sub hb)).div ?_
    exact ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp hωM)).add
      measurable_const)
  · refine (Complex.continuous_ofReal.measurable.comp (measurable_const.add hb)).div ?_
    exact ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp hωM)).add
      measurable_const)

/-- Exact derivation of `\label{najsestnew6}` from `retardedMagnonPhononCoupling`
(`\label{najsestnew5}`) on `EuclideanSpace ℝ (Fin 3)` restricted to `ball 0 K` when
$g^\sigma(q) = g_0(q)$, $\|g_0(q)\|^2 = \overline{g}^2$ on `ball 0 K`,
$\omega^{\mathrm{P}}(q) = \omega^{\mathrm{P}}$, and $\omega^{\mathrm{M}}(0 - q) =
\omega^{\mathrm{M}}(\|q\|)$. -/
theorem isotropicMagnonPhononCoupling_eq_retarded_ball {K : ℝ} (hK : 0 ≤ K) (ΩBZ U β : ℝ)
    (Gbar : Spin → ℝ) (g : Spin → EuclideanSpace ℝ (Fin 3) → ℂ)
    (g₀ : EuclideanSpace ℝ (Fin 3) → ℂ) {gbarSq : ℝ} (hgbar : 0 ≤ gbarSq)
    (hg : ∀ σ q, g σ q = g₀ q)
    (hgnorm : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) K, ‖g₀ q‖ ^ 2 = gbarSq)
    (ωP : ℝ) {ωM : ℝ → ℝ} (hωM : Measurable ωM) (ω η : ℝ)
    (hint : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) ↦
      retardedMagnonPhononKernel β ωP (ωM ‖q‖) ω η) (ball 0 K)) :
    retardedMagnonPhononCoupling (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) K))
        ΩBZ U β Gbar g (fun _ ↦ ωP) (fun q ↦ ωM ‖q‖) 0 ω η =
      isotropicMagnonPhononCoupling K ΩBZ
        (isotropicCouplingStrength U Gbar gbarSq) β ωP ωM ω η := by
  rw [retardedMagnonPhononCoupling_def, isotropicMagnonPhononCoupling_apply]
  let c : ℂ := (((Gbar spinUp + Gbar spinDown) ^ 2 * gbarSq : ℝ) : ℂ)
  have hcongr :
      ∫ q in ball (0 : EuclideanSpace ℝ (Fin 3)) K,
        ((‖(Gbar spinUp : ℂ) * g spinUp q + (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
          retardedMagnonPhononKernel β ωP (ωM ‖0 - q‖) ω η =
        ∫ q in ball (0 : EuclideanSpace ℝ (Fin 3)) K,
          c * retardedMagnonPhononKernel β ωP (ωM ‖q‖) ω η := by
    refine setIntegral_congr_fun measurableSet_ball fun q hq ↦ ?_
    rw [zero_sub, norm_neg, hg spinUp q, hg spinDown q]
    have hfac : (Gbar spinUp : ℂ) * g₀ q + (Gbar spinDown : ℂ) * g₀ q =
        ((Gbar spinUp + Gbar spinDown : ℝ) : ℂ) * g₀ q := by
      push_cast; ring
    rw [hfac, Complex.norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgnorm q hq]
  rw [hcongr, integral_const_mul,
    integral_ball_radial_fin_three_complex hK (measurable_retardedMagnonPhononKernel hωM ω η) hint,
    ← mul_assoc]
  have hpref : ((U : ℂ) ^ 2 / (ΩBZ : ℂ)) * c =
      ((isotropicCouplingStrength U Gbar gbarSq ^ 2 : ℝ) : ℂ) * (ΩBZ : ℂ)⁻¹ := by
    rw [isotropicCouplingStrength_sq U Gbar hgbar]
    simp only [c]
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [hpref, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun q _ ↦ ?_
  push_cast
  rw [div_eq_mul_inv]
  ring

/-- Model isotropic magnon dispersion
$\omega^{\mathrm{M}}_q = 0.1 \sin^2(q\pi / (2K))\,\mathrm{eV}$ (Sec. IV.A). -/
noncomputable def modelMagnonDispersion (K q : ℝ) : ℝ :=
  0.1 * (Real.sin (q * Real.pi / (2 * K))) ^ 2

theorem modelMagnonDispersion_def (K q : ℝ) :
    modelMagnonDispersion K q = 0.1 * (Real.sin (q * Real.pi / (2 * K))) ^ 2 :=
  (rfl)

@[simp]
theorem modelMagnonDispersion_apply (K q : ℝ) :
    modelMagnonDispersion K q = 0.1 * (Real.sin (q * Real.pi / (2 * K))) ^ 2 :=
  (rfl)

/-- `modelMagnonDispersion K` is continuous on `ℝ`. -/
theorem continuous_modelMagnonDispersion (K : ℝ) : Continuous (modelMagnonDispersion K) := by
  unfold modelMagnonDispersion
  fun_prop

/-- `modelMagnonDispersion K q` is nonnegative for all `K, q`. -/
theorem modelMagnonDispersion_nonneg (K q : ℝ) : 0 ≤ modelMagnonDispersion K q := by
  rw [modelMagnonDispersion_apply]
  positivity

/-- `modelMagnonDispersion K q` is bounded above by `0.1` for all `K, q`. -/
theorem modelMagnonDispersion_le (K q : ℝ) : modelMagnonDispersion K q ≤ 0.1 := by
  rw [modelMagnonDispersion_apply]
  have hsin : Real.sin (q * Real.pi / (2 * K)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  linarith

/-- At zero wavevector $q = 0$, `modelMagnonDispersion K 0 = 0`. -/
theorem modelMagnonDispersion_zero (K : ℝ) : modelMagnonDispersion K 0 = 0 := by
  simp [modelMagnonDispersion_apply]

/-- At the zone-boundary sphere radius $q = K \neq 0$, `modelMagnonDispersion K K = 0.1`. -/
theorem modelMagnonDispersion_at_radius {K : ℝ} (hK : K ≠ 0) :
    modelMagnonDispersion K K = 0.1 := by
  rw [modelMagnonDispersion_apply,
    show K * Real.pi / (2 * K) = Real.pi / 2 by field_simp [hK], Real.sin_pi_div_two]
  norm_num

/-- At the midpoint $q = K / 2$ ($K \neq 0$), `modelMagnonDispersion K (K / 2) = 0.05`. -/
theorem modelMagnonDispersion_at_midpoint {K : ℝ} (hK : K ≠ 0) :
    modelMagnonDispersion K (K / 2) = 0.05 := by
  rw [modelMagnonDispersion_apply,
    show (K / 2) * Real.pi / (2 * K) = Real.pi / 4 by field_simp [hK]; norm_num,
    Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- For $K > 0$, `modelMagnonDispersion K` is strictly increasing on $[0, K]$. -/
theorem strictMonoOn_modelMagnonDispersion {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (modelMagnonDispersion K) (Icc 0 K) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hθ₁_nonneg : 0 ≤ q₁ * Real.pi / (2 * K) := by positivity [hq₁.1]
  have hθ₁_lt : q₁ * Real.pi / (2 * K) < q₂ * Real.pi / (2 * K) := by
    gcongr
  have hθ₂_le : q₂ * Real.pi / (2 * K) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, hq₂.2]
  have hsin_nonneg : 0 ≤ Real.sin (q₁ * Real.pi / (2 * K)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_nonneg
      (hθ₁_lt.le.trans (hθ₂_le.trans (by linarith [Real.pi_pos])))
  have hsin_lt : Real.sin (q₁ * Real.pi / (2 * K)) < Real.sin (q₂ * Real.pi / (2 * K)) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hθ₁_lt.le.trans hθ₂_le⟩
      ⟨by linarith [Real.pi_pos, hθ₁_nonneg, hθ₁_lt], hθ₂_le⟩
      hθ₁_lt
  rw [modelMagnonDispersion_apply, modelMagnonDispersion_apply]
  have hsq : Real.sin (q₁ * Real.pi / (2 * K)) ^ 2 <
      Real.sin (q₂ * Real.pi / (2 * K)) ^ 2 := by nlinarith
  linarith

/-- For $K > 0$ and $q \in (0, K)$, `0 < modelMagnonDispersion K q`. -/
theorem modelMagnonDispersion_pos_of_mem_Ioo {K q : ℝ} (hK : 0 < K) (hq : q ∈ Ioo 0 K) :
    0 < modelMagnonDispersion K q := by
  have h := strictMonoOn_modelMagnonDispersion hK
    ⟨le_rfl, hK.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1
  rwa [modelMagnonDispersion_zero] at h

/-! ### 3. Zero-Temperature Emission Limit and Continuum Singular Locus -/

/-- Zero-temperature ($T \to 0$) pure phonon-emission isotropic magnon-phonon coupling. -/
noncomputable def zeroTempIsotropicCoupling (K ΩBZ A ωP : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) : ℂ :=
  ((A ^ 2 : ℝ) : ℂ) *
    ∫ q in (0 : ℝ)..K,
      ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) * zeroTempEmissionKernel ωP (ωM q) ω η

theorem zeroTempIsotropicCoupling_def (K ΩBZ A ωP : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    zeroTempIsotropicCoupling K ΩBZ A ωP ωM ω η =
      ((A ^ 2 : ℝ) : ℂ) *
        ∫ q in (0 : ℝ)..K,
          ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) * zeroTempEmissionKernel ωP (ωM q) ω η :=
  (rfl)

@[simp]
theorem zeroTempIsotropicCoupling_apply (K ΩBZ A ωP : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    zeroTempIsotropicCoupling K ΩBZ A ωP ωM ω η =
      ((A ^ 2 : ℝ) : ℂ) *
        ∫ q in (0 : ℝ)..K,
          ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) * zeroTempEmissionKernel ωP (ωM q) ω η :=
  (rfl)

private lemma norm_retardedMagnonPhononKernel_le {β ωP ωMq ω η : ℝ} (hβ : 1 ≤ β)
    (hωP : 0 < ωP) (hωM : 0 < ωMq) (hη : η ≠ 0) :
    ‖retardedMagnonPhononKernel β ωP ωMq ω η‖ ≤
      |η|⁻¹ * (1 + 2 * ωP⁻¹ + 2 * ωMq⁻¹) := by
  have hβpos : 0 < β := by linarith
  have hnP_pos : 0 ≤ Real.boseDistribution β ωP := (Real.boseDistribution_pos hβpos hωP).le
  have hnM_pos : 0 ≤ Real.boseDistribution β ωMq := (Real.boseDistribution_pos hβpos hωM).le
  have hnP_le : Real.boseDistribution β ωP ≤ ωP⁻¹ := by
    calc Real.boseDistribution β ωP
        ≤ (β * ωP)⁻¹ := Real.boseDistribution_le_inv_mul hβpos hωP
      _ ≤ (1 * ωP)⁻¹ := inv_anti₀ (by positivity : 0 < 1 * ωP) (by nlinarith)
      _ = ωP⁻¹ := by rw [one_mul]
  have hnM_le : Real.boseDistribution β ωMq ≤ ωMq⁻¹ := by
    calc Real.boseDistribution β ωMq
        ≤ (β * ωMq)⁻¹ := Real.boseDistribution_le_inv_mul hβpos hωM
      _ ≤ (1 * ωMq)⁻¹ := inv_anti₀ (by positivity : 0 < 1 * ωMq) (by nlinarith)
      _ = ωMq⁻¹ := by rw [one_mul]
  let D₁ : ℂ := (ω : ℂ) + (ωP : ℂ) - (ωMq : ℂ) + Complex.I * (η : ℂ)
  let D₂ : ℂ := (ω : ℂ) - (ωP : ℂ) - (ωMq : ℂ) + Complex.I * (η : ℂ)
  have hD₁ : |η| ≤ ‖D₁‖ := by
    simpa [D₁] using Complex.abs_im_le_norm D₁
  have hD₂ : |η| ≤ ‖D₂‖ := by
    simpa [D₂] using Complex.abs_im_le_norm D₂
  have hηpos : 0 < |η| := abs_pos.mpr hη
  rw [retardedMagnonPhononKernel_def]
  calc ‖((Real.boseDistribution β ωP - Real.boseDistribution β ωMq : ℝ) : ℂ) / D₁ +
          ((1 + Real.boseDistribution β ωP + Real.boseDistribution β ωMq : ℝ) : ℂ) / D₂‖
      ≤ ‖((Real.boseDistribution β ωP - Real.boseDistribution β ωMq : ℝ) : ℂ) / D₁‖ +
          ‖((1 + Real.boseDistribution β ωP + Real.boseDistribution β ωMq : ℝ) : ℂ) / D₂‖ :=
        norm_add_le _ _
    _ = |Real.boseDistribution β ωP - Real.boseDistribution β ωMq| / ‖D₁‖ +
          |1 + Real.boseDistribution β ωP + Real.boseDistribution β ωMq| / ‖D₂‖ := by
        simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (Real.boseDistribution β ωP + Real.boseDistribution β ωMq) / |η| +
          (1 + Real.boseDistribution β ωP + Real.boseDistribution β ωMq) / |η| := by
        gcongr
        · exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnP_pos, abs_of_nonneg hnM_pos])
        · rw [abs_of_nonneg (by linarith)]
    _ = |η|⁻¹ * (1 + 2 * Real.boseDistribution β ωP + 2 * Real.boseDistribution β ωMq) := by
        ring
    _ ≤ |η|⁻¹ * (1 + 2 * ωP⁻¹ + 2 * ωMq⁻¹) := by gcongr

/-- Zero-temperature ($T \to 0 \iff \beta \to +\infty$) limit of
`isotropicMagnonPhononCoupling` by dominated convergence for $\omega^{\mathrm{P}} > 0$,
$\eta \neq 0$, and positive dispersion $\omega^{\mathrm{M}}(q) > 0$ a.e. on $(0, K]$ with
$q^2 / \omega^{\mathrm{M}}(q)$ integrable on $(0, K]$. -/
theorem tendsto_isotropicMagnonPhononCoupling_atTop {K : ℝ} (hK : 0 ≤ K) (ΩBZ A : ℝ)
    {ωP : ℝ} (hωP : 0 < ωP) {ωM : ℝ → ℝ} (hωM : Measurable ωM)
    (hωM_pos : ∀ᵐ q ∂volume.restrict (Ioc 0 K), 0 < ωM q)
    (hωM_dom : IntegrableOn (fun q : ℝ ↦ q ^ 2 / ωM q) (Ioc 0 K))
    (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Tendsto (fun β ↦ isotropicMagnonPhononCoupling K ΩBZ A β ωP ωM ω η) atTop
      (nhds (zeroTempIsotropicCoupling K ΩBZ A ωP ωM ω η)) := by
  let F : ℝ → ℝ → ℂ := fun β q ↦
    ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) * retardedMagnonPhononKernel β ωP (ωM q) ω η
  let C₀ : ℝ := 4 * Real.pi / |ΩBZ| * |η|⁻¹
  let bound : ℝ → ℝ := fun q ↦ C₀ * ((1 + 2 * ωP⁻¹) * q ^ 2 + 2 * (q ^ 2 / ωM q))
  have hF_meas : ∀ᶠ β in atTop,
      AEStronglyMeasurable (F β) (volume.restrict (Ι 0 K)) :=
    Eventually.of_forall fun β ↦
      ((by fun_prop : Measurable fun q : ℝ ↦ ((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ)).mul
        (measurable_retardedMagnonPhononKernel hωM ω η)).aestronglyMeasurable
  have h_bound : ∀ᶠ β in atTop, ∀ᵐ q ∂volume, q ∈ Ι 0 K → ‖F β q‖ ≤ bound q := by
    refine eventually_atTop.mpr ⟨1, fun β hβ ↦ ?_⟩
    rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hωM_pos] with q hq
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hq_norm : |4 * Real.pi * q ^ 2 / ΩBZ| = (4 * Real.pi / |ΩBZ|) * q ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg q)]
      ring
    have hk := norm_retardedMagnonPhononKernel_le hβ hωP hq hη (ω := ω)
    calc |4 * Real.pi * q ^ 2 / ΩBZ| * ‖retardedMagnonPhononKernel β ωP (ωM q) ω η‖
        ≤ ((4 * Real.pi / |ΩBZ|) * q ^ 2) * (|η|⁻¹ * (1 + 2 * ωP⁻¹ + 2 * (ωM q)⁻¹)) := by
          rw [hq_norm]
          exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ = bound q := by simp only [bound, C₀, div_eq_mul_inv]; ring
  have h_dom_int : IntervalIntegrable bound volume 0 K := by
    have hsq : IntervalIntegrable (fun q : ℝ ↦ (1 + 2 * ωP⁻¹) * q ^ 2) volume 0 K :=
      ((continuous_pow 2).const_mul _).intervalIntegrable 0 K
    have hqω : IntervalIntegrable (fun q : ℝ ↦ 2 * (q ^ 2 / ωM q)) volume 0 K := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK]
      exact hωM_dom.const_mul 2
    exact (hsq.add hqω).const_mul C₀
  have h_lim : ∀ᵐ q ∂volume, q ∈ Ι 0 K →
      Tendsto (fun β ↦ F β q) atTop
        (nhds (((4 * Real.pi * q ^ 2 / ΩBZ : ℝ) : ℂ) * zeroTempEmissionKernel ωP (ωM q) ω η)) := by
    rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hωM_pos] with q hq
    exact (tendsto_retardedMagnonPhononKernel_atTop hωP hq ω η).const_mul _
  have hint := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound h_dom_int h_lim
  simpa only [isotropicMagnonPhononCoupling_apply, zeroTempIsotropicCoupling_apply] using
    hint.const_mul ((A ^ 2 : ℝ) : ℂ)

/-- Specialization of `tendsto_isotropicMagnonPhononCoupling_atTop` to `modelMagnonDispersion K`
($K > 0$). -/
theorem tendsto_isotropicMagnonPhononCoupling_model_atTop {K : ℝ} (hK : 0 < K) (ΩBZ A : ℝ)
    {ωP : ℝ} (hωP : 0 < ωP) (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Tendsto (fun β ↦
        isotropicMagnonPhononCoupling K ΩBZ A β ωP (modelMagnonDispersion K) ω η)
      atTop
      (nhds (zeroTempIsotropicCoupling K ΩBZ A ωP (modelMagnonDispersion K) ω η)) := by
  have hωM_pos : ∀ᵐ q ∂volume.restrict (Ioc 0 K), 0 < modelMagnonDispersion K q := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦ ?_
    have hθ_pos : 0 < q * Real.pi / (2 * K) := by positivity [hq.1]
    have hθ_le : q * Real.pi / (2 * K) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, hq.2]
    have hsin : 0 < Real.sin (q * Real.pi / (2 * K)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos]))
    rw [modelMagnonDispersion_apply]
    positivity
  have hωM_dom : IntegrableOn (fun q : ℝ ↦ q ^ 2 / modelMagnonDispersion K q) (Ioc 0 K) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ ↦ q ^ 2 / modelMagnonDispersion K q)
        (volume.restrict (Ioc 0 K)) :=
      ((continuous_pow 2).measurable.div
        (continuous_modelMagnonDispersion K).measurable).aestronglyMeasurable
    refine (integrableOn_const (C := 10 * K ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦ ?_
    have hθ_nonneg : 0 ≤ q * Real.pi / (2 * K) := by positivity [hq.1.le]
    have hθ_le : q * Real.pi / (2 * K) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, hq.2]
    have hsin_lb : q / K ≤ Real.sin (q * Real.pi / (2 * K)) := by
      have h := Real.mul_le_sin hθ_nonneg hθ_le
      have heq : 2 / Real.pi * (q * Real.pi / (2 * K)) = q / K := by
        field_simp [Real.pi_ne_zero, hK.ne']
      linarith
    have hdisp_lb : 0.1 * (q / K) ^ 2 ≤ modelMagnonDispersion K q := by
      rw [modelMagnonDispersion_apply]
      have hqK : 0 ≤ q / K := div_nonneg hq.1.le hK.le
      nlinarith [sq_nonneg (Real.sin (q * Real.pi / (2 * K)) - q / K)]
    have hdisp_pos : 0 < 0.1 * (q / K) ^ 2 := by positivity [hq.1]
    have hbound : q ^ 2 / modelMagnonDispersion K q ≤ 10 * K ^ 2 := by
      calc q ^ 2 / modelMagnonDispersion K q
          ≤ q ^ 2 / (0.1 * (q / K) ^ 2) := by gcongr
        _ = 10 * K ^ 2 := by field_simp [hq.1.ne', hK.ne']; norm_num
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg q) (modelMagnonDispersion_nonneg K q))]
    exact hbound
  exact tendsto_isotropicMagnonPhononCoupling_atTop hK.le ΩBZ A hωP
    (continuous_modelMagnonDispersion K).measurable hωM_pos hωM_dom ω hη

/-- Exact range of `modelMagnonDispersion K` on $[0, K]$ ($K > 0$): it maps $[0, K]$ onto
$[0, 0.1]$. -/
theorem modelMagnonDispersion_image_Icc {K : ℝ} (hK : 0 < K) :
    modelMagnonDispersion K '' Icc 0 K = Icc 0 0.1 := by
  apply Subset.antisymm
  · rintro y ⟨q, _, rfl⟩
    exact ⟨modelMagnonDispersion_nonneg K q, modelMagnonDispersion_le K q⟩
  · intro y hy
    have hivt := intermediate_value_Icc hK.le (continuous_modelMagnonDispersion K).continuousOn
    rw [modelMagnonDispersion_zero, modelMagnonDispersion_at_radius hK.ne'] at hivt
    exact hivt hy

/-- Zero-temperature emission pole locus (Sec. IV.B, L668): for $\omega^{\mathrm{P}} = 0.05$ and
$K > 0$, the resonant frequencies $\omega = 0.05 + \omega^{\mathrm{M}}_q$ span $[0.05, 0.15]$. -/
theorem zeroTemp_emission_pole_locus {K : ℝ} (hK : 0 < K) :
    (fun q : ℝ ↦ (0.05 : ℝ) + modelMagnonDispersion K q) '' Icc 0 K = Icc 0.05 0.15 := by
  ext ω
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h0 := modelMagnonDispersion_nonneg K q
    have h1 := modelMagnonDispersion_le K q
    exact ⟨by linarith, by linarith⟩
  · intro hω
    have hy : ω - 0.05 ∈ Icc 0 0.1 := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    rw [← modelMagnonDispersion_image_Icc hK] at hy
    rcases hy with ⟨q, hq, hqm⟩
    exact ⟨q, hq, by linarith⟩

/-- Finite-temperature phonon-absorption pole locus (Sec. IV.B, L668): for
$\omega^{\mathrm{P}} = 0.05$ and $K > 0$, the resonant frequencies
$\omega = \omega^{\mathrm{M}}_q - 0.05$ span $[-0.05, 0.05]$. -/
theorem absorption_pole_locus {K : ℝ} (hK : 0 < K) :
    (fun q : ℝ ↦ modelMagnonDispersion K q - (0.05 : ℝ)) '' Icc 0 K = Icc (-0.05) 0.05 := by
  ext ω
  constructor
  · rintro ⟨q, _, rfl⟩
    have h0 := modelMagnonDispersion_nonneg K q
    have h1 := modelMagnonDispersion_le K q
    exact ⟨by linarith, by linarith⟩
  · intro hω
    have hy : ω + 0.05 ∈ Icc 0 0.1 := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    rw [← modelMagnonDispersion_image_Icc hK] at hy
    rcases hy with ⟨q, hq, hqm⟩
    exact ⟨q, hq, by linarith⟩

/-- Combined finite-temperature singular locus (Sec. IV.B, L668): the union of absorption poles
$[-0.05, 0.05]$ and emission poles $[0.05, 0.15]$ equals $[-0.05, 0.15]$. -/
theorem finiteTemp_pole_locus_union {K : ℝ} (hK : 0 < K) :
    ((fun q : ℝ ↦ modelMagnonDispersion K q - (0.05 : ℝ)) '' Icc 0 K) ∪
        ((fun q : ℝ ↦ (0.05 : ℝ) + modelMagnonDispersion K q) '' Icc 0 K) =
      Icc (-0.05) 0.15 := by
  rw [absorption_pole_locus hK, zeroTemp_emission_pole_locus hK]
  ext ω
  simp only [mem_union, mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases le_or_gt ω 0.05 with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h.le, h2⟩

/-! ### 4. Spectral Functions, Positivity, and Exact Fock Sum Rules -/

/-- Retarded renormalized magnon spectral function
$A^{\mathrm{M}}(\omega^{\mathrm{M}}, \omega) = -\frac{1}{\pi} \mathrm{Im}\,
\mathcal{R}^{r\,\downarrow\uparrow}_{\downarrow\uparrow}(\omega)$ (Sec. IV.B). -/
noncomputable def magnonSpectralFn (ωM : ℝ) (Δr : ℂ) (ω η : ℝ) : ℝ :=
  -(1 / Real.pi) * (retardedRenormMagnon ωM Δr ω η).im

theorem magnonSpectralFn_def (ωM : ℝ) (Δr : ℂ) (ω η : ℝ) :
    magnonSpectralFn ωM Δr ω η = -(1 / Real.pi) * (retardedRenormMagnon ωM Δr ω η).im :=
  (rfl)

@[simp]
theorem magnonSpectralFn_apply (ωM : ℝ) (Δr : ℂ) (ω η : ℝ) :
    magnonSpectralFn ωM Δr ω η = -(1 / Real.pi) * (retardedRenormMagnon ωM Δr ω η).im :=
  (rfl)

/-- Retarded bare Fock magnon spectral function ($\Delta^r = 0$). -/
noncomputable def fockSpectralFn (ωM ω η : ℝ) : ℝ :=
  magnonSpectralFn ωM 0 ω η

theorem fockSpectralFn_def (ωM ω η : ℝ) :
    fockSpectralFn ωM ω η = magnonSpectralFn ωM 0 ω η :=
  (rfl)

@[simp]
theorem fockSpectralFn_apply (ωM ω η : ℝ) :
    fockSpectralFn ωM ω η = magnonSpectralFn ωM 0 ω η :=
  (rfl)

/-- Momentum-integrated total renormalized magnon spectral function
$A^{\mathrm{M}}(\omega) = \int_0^K \frac{4\pi k^2\, dk}{\Omega_{\mathrm{BZ}}}\,
A^{\mathrm{M}}(k, \omega)$ (Sec. IV.B). -/
noncomputable def totalSpectralFn (K ΩBZ : ℝ) (ωM : ℝ → ℝ) (Δr : ℂ) (ω η : ℝ) : ℝ :=
  ∫ k in (0 : ℝ)..K, (4 * Real.pi * k ^ 2 / ΩBZ) * magnonSpectralFn (ωM k) Δr ω η

theorem totalSpectralFn_def (K ΩBZ : ℝ) (ωM : ℝ → ℝ) (Δr : ℂ) (ω η : ℝ) :
    totalSpectralFn K ΩBZ ωM Δr ω η =
      ∫ k in (0 : ℝ)..K, (4 * Real.pi * k ^ 2 / ΩBZ) * magnonSpectralFn (ωM k) Δr ω η :=
  (rfl)

@[simp]
theorem totalSpectralFn_apply (K ΩBZ : ℝ) (ωM : ℝ → ℝ) (Δr : ℂ) (ω η : ℝ) :
    totalSpectralFn K ΩBZ ωM Δr ω η =
      ∫ k in (0 : ℝ)..K, (4 * Real.pi * k ^ 2 / ΩBZ) * magnonSpectralFn (ωM k) Δr ω η :=
  (rfl)

/-- Momentum-integrated total Fock magnon spectral function ($\Delta^r = 0$). -/
noncomputable def fockTotalSpectral (K ΩBZ : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) : ℝ :=
  totalSpectralFn K ΩBZ ωM 0 ω η

theorem fockTotalSpectral_def (K ΩBZ : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    fockTotalSpectral K ΩBZ ωM ω η = totalSpectralFn K ΩBZ ωM 0 ω η :=
  (rfl)

@[simp]
theorem fockTotalSpectral_apply (K ΩBZ : ℝ) (ωM : ℝ → ℝ) (ω η : ℝ) :
    fockTotalSpectral K ΩBZ ωM ω η = totalSpectralFn K ΩBZ ωM 0 ω η :=
  (rfl)

/-- Exact Lorentzian formula for `magnonSpectralFn` when $\eta > 0$. -/
theorem magnonSpectralFn_eq (ωM : ℝ) (Δr : ℂ) (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    magnonSpectralFn ωM Δr ω η =
      (1 / Real.pi) * ((η - Δr.im) / ((ω - ωM - Δr.re) ^ 2 + (η - Δr.im) ^ 2)) := by
  rw [magnonSpectralFn_apply, retardedRenormMagnon_eq_inv_of_pos ωM Δr ω hη, Complex.inv_im,
    Complex.normSq_apply]
  have him : ((ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) - Δr).im = η - Δr.im := by simp
  have hre : ((ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) - Δr).re = ω - ωM - Δr.re := by simp
  rw [him, hre]
  ring

/-- Exact Lorentzian formula for `fockSpectralFn` when $\eta > 0$. -/
theorem fockSpectralFn_eq (ωM ω : ℝ) {η : ℝ} (hη : 0 < η) :
    fockSpectralFn ωM ω η = (1 / Real.pi) * (η / ((ω - ωM) ^ 2 + η ^ 2)) := by
  rw [fockSpectralFn_apply, magnonSpectralFn_eq ωM 0 ω hη]
  simp

/-- Strict positivity of `magnonSpectralFn` whenever $\mathrm{Im}\,\Delta^r < \eta$ and
$\eta > 0$. -/
theorem magnonSpectralFn_pos_of_im_lt (ωM : ℝ) {Δr : ℂ} (ω : ℝ) {η : ℝ} (hη : 0 < η)
    (hγ : Δr.im < η) :
    0 < magnonSpectralFn ωM Δr ω η := by
  rw [magnonSpectralFn_eq ωM Δr ω hη]
  have hpos : 0 < η - Δr.im := sub_pos.mpr hγ
  positivity

/-- Strict positivity of `magnonSpectralFn` under causal damping $\mathrm{Im}\,\Delta^r \le 0$ and
$\eta > 0$. -/
theorem magnonSpectralFn_pos_of_im_le (ωM : ℝ) {Δr : ℂ} (ω : ℝ) {η : ℝ} (hη : 0 < η)
    (hγ : Δr.im ≤ 0) :
    0 < magnonSpectralFn ωM Δr ω η :=
  magnonSpectralFn_pos_of_im_lt ωM ω hη (hγ.trans_lt hη)

/-- Strict positivity of `fockSpectralFn` for $\eta > 0$. -/
theorem fockSpectralFn_pos (ωM ω : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < fockSpectralFn ωM ω η :=
  magnonSpectralFn_pos_of_im_le ωM ω hη (by simp)

private lemma intervalIntegrable_totalSpectralFn {K ΩBZ : ℝ} (hK : 0 ≤ K) {ωM : ℝ → ℝ}
    (hωM : ContinuousOn ωM (Icc 0 K)) {Δr : ℂ} (ω : ℝ) {η : ℝ} (hη : 0 < η)
    (hγ : Δr.im < η) :
    IntervalIntegrable
      (fun k : ℝ ↦ (4 * Real.pi * k ^ 2 / ΩBZ) * magnonSpectralFn (ωM k) Δr ω η)
      volume 0 K := by
  have heq : EqOn
      (fun k : ℝ ↦ (4 * Real.pi * k ^ 2 / ΩBZ) * magnonSpectralFn (ωM k) Δr ω η)
      (fun k : ℝ ↦ (4 * Real.pi * k ^ 2 / ΩBZ) *
        ((1 / Real.pi) * ((η - Δr.im) / ((ω - ωM k - Δr.re) ^ 2 + (η - Δr.im) ^ 2))))
      (Icc 0 K) := fun k _ ↦ by
    dsimp only
    rw [magnonSpectralFn_eq (ωM k) Δr ω hη]
  have hcont : ContinuousOn
      (fun k : ℝ ↦ (4 * Real.pi * k ^ 2 / ΩBZ) *
        ((1 / Real.pi) * ((η - Δr.im) / ((ω - ωM k - Δr.re) ^ 2 + (η - Δr.im) ^ 2))))
      (Icc 0 K) := by
    refine (ContinuousOn.div_const (continuousOn_const.mul (continuousOn_pow 2)) ΩBZ).mul ?_
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun k _ ↦ ?_)
    · exact ((continuousOn_const.sub hωM).sub continuousOn_const).pow 2 |>.add continuousOn_const
    · have hpos : 0 < η - Δr.im := sub_pos.mpr hγ
      positivity
  exact (hcont.congr heq).intervalIntegrable_of_Icc hK

/-- Strict positivity of `totalSpectralFn` for $K > 0$, $\Omega_{\mathrm{BZ}} > 0$, $\eta > 0$,
$\mathrm{Im}\,\Delta^r < \eta$, and continuous $\omega^{\mathrm{M}}$ on $[0, K]$. -/
theorem totalSpectralFn_pos_of_im_lt {K ΩBZ : ℝ} (hK : 0 < K) (hΩ : 0 < ΩBZ) {ωM : ℝ → ℝ}
    (hωM : ContinuousOn ωM (Icc 0 K)) {Δr : ℂ} (ω : ℝ) {η : ℝ} (hη : 0 < η)
    (hγ : Δr.im < η) :
    0 < totalSpectralFn K ΩBZ ωM Δr ω η := by
  rw [totalSpectralFn_apply]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_totalSpectralFn hK.le hωM ω hη hγ) (fun k hk ↦ ?_) hK
  exact mul_pos (div_pos (mul_pos (by positivity) (sq_pos_of_pos hk.1)) hΩ)
    (magnonSpectralFn_pos_of_im_lt (ωM k) ω hη hγ)

/-- Strict positivity of `totalSpectralFn` under causal damping $\mathrm{Im}\,\Delta^r \le 0$. -/
theorem totalSpectralFn_pos_of_im_le {K ΩBZ : ℝ} (hK : 0 < K) (hΩ : 0 < ΩBZ) {ωM : ℝ → ℝ}
    (hωM : ContinuousOn ωM (Icc 0 K)) {Δr : ℂ} (ω : ℝ) {η : ℝ} (hη : 0 < η)
    (hγ : Δr.im ≤ 0) :
    0 < totalSpectralFn K ΩBZ ωM Δr ω η :=
  totalSpectralFn_pos_of_im_lt hK hΩ hωM ω hη (hγ.trans_lt hη)

/-- Strict positivity of `fockTotalSpectral` for $K > 0$, $\Omega_{\mathrm{BZ}} > 0$,
$\eta > 0$, and continuous $\omega^{\mathrm{M}}$ on $[0, K]$. -/
theorem fockTotalSpectral_pos {K ΩBZ : ℝ} (hK : 0 < K) (hΩ : 0 < ΩBZ) {ωM : ℝ → ℝ}
    (hωM : ContinuousOn ωM (Icc 0 K)) (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < fockTotalSpectral K ΩBZ ωM ω η :=
  totalSpectralFn_pos_of_im_le hK hΩ hωM ω hη (by simp)

private lemma fockSpectralFn_eq_lorentzian (ωM ω : ℝ) {η : ℝ} (hη : 0 < η) :
    fockSpectralFn ωM ω η = (1 / (Real.pi * η)) * (1 + (η⁻¹ * (ω - ωM)) ^ 2)⁻¹ := by
  rw [fockSpectralFn_eq ωM ω hη]
  have hden1 : (ω - ωM) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (η⁻¹ * (ω - ωM)) ^ 2 ≠ 0 := by positivity
  field_simp [hη.ne', Real.pi_ne_zero, hden1, hden2]
  ring

/-- Integrability of `fockSpectralFn` over $\omega \in \mathbb{R}$ for $\eta > 0$. -/
theorem integrable_fockSpectralFn (ωM : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun ω : ℝ ↦ fockSpectralFn ωM ω η) := by
  have heq : (fun ω : ℝ ↦ fockSpectralFn ωM ω η) =
      fun ω : ℝ ↦ (1 / (Real.pi * η)) * (1 + (η⁻¹ * (ω - ωM)) ^ 2)⁻¹ :=
    funext fun ω ↦ fockSpectralFn_eq_lorentzian ωM ω hη
  rw [heq]
  exact ((integrable_inv_one_add_mul_sq (inv_ne_zero hη.ne')).comp_sub_right ωM).const_mul _

/-- Exact Fock spectral sum rule $\int_{\mathbb{R}} A^{\mathrm{FM}}(\omega^{\mathrm{M}}, \omega)\,
d\omega = 1$ for any $\omega^{\mathrm{M}} \in \mathbb{R}$ and $\eta > 0$. -/
theorem integral_fockSpectralFn (ωM : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ ω : ℝ, fockSpectralFn ωM ω η = 1 := by
  have heq : (fun ω : ℝ ↦ fockSpectralFn ωM ω η) =
      fun ω : ℝ ↦ (1 / (Real.pi * η)) * (1 + (η⁻¹ * (ω - ωM)) ^ 2)⁻¹ :=
    funext fun ω ↦ fockSpectralFn_eq_lorentzian ωM ω hη
  rw [heq, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun ω : ℝ ↦ (1 + (η⁻¹ * ω) ^ 2)⁻¹) ωM,
    integral_univ_inv_one_add_mul_sq η⁻¹, abs_of_pos (inv_pos.mpr hη)]
  field_simp [Real.pi_ne_zero, hη.ne']

private lemma integrable_uncurry_fockTotal {K ΩBZ : ℝ} (hΩ : 0 < ΩBZ)
    {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Icc 0 K)) {η : ℝ} (hη : 0 < η) :
    Integrable
      (Function.uncurry fun ω k : ℝ ↦ (4 * Real.pi * k ^ 2 / ΩBZ) * fockSpectralFn (ωM k) ω η)
      (volume.prod (volume.restrict (Ioc 0 K))) := by
  let F : ℝ → ℝ → ℝ := fun ω k ↦ (4 * Real.pi * k ^ 2 / ΩBZ) * fockSpectralFn (ωM k) ω η
  have hF_eq : Set.EqOn (Function.uncurry F)
      (fun z : ℝ × ℝ ↦ (4 * Real.pi * z.2 ^ 2 / ΩBZ) *
        ((1 / Real.pi) * (η / ((z.1 - ωM z.2) ^ 2 + η ^ 2))))
      (univ ×ˢ Ioc 0 K) := fun z _ ↦ by
    dsimp only [Function.uncurry, F]
    rw [fockSpectralFn_eq _ _ hη]
  have hF_cont : ContinuousOn
      (fun z : ℝ × ℝ ↦ (4 * Real.pi * z.2 ^ 2 / ΩBZ) *
        ((1 / Real.pi) * (η / ((z.1 - ωM z.2) ^ 2 + η ^ 2))))
      (univ ×ˢ Ioc 0 K) := by
    refine ((continuous_const.mul (continuous_snd.pow 2)).div_const ΩBZ).continuousOn.mul ?_
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun z _ ↦ by positivity)
    have hωM_snd : ContinuousOn (fun z : ℝ × ℝ ↦ ωM z.2) (univ ×ˢ Ioc 0 K) :=
      hωM.comp continuousOn_snd fun _ hz ↦ Ioc_subset_Icc_self hz.2
    exact ((continuousOn_fst.sub hωM_snd).pow 2).add continuousOn_const
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioc 0 K))) := by
    have hprod : (volume : Measure ℝ).prod (volume.restrict (Ioc 0 K)) =
        ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioc 0 K) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    exact (hF_cont.congr hF_eq).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
  rw [integrable_prod_iff' hmeas]
  refine ⟨Eventually.of_forall fun k ↦ ?_, ?_⟩
  · simpa only [Function.uncurry_apply_pair, F] using
      (integrable_fockSpectralFn (ωM k) hη).const_mul (4 * Real.pi * k ^ 2 / ΩBZ)
  have heq : EqOn
      (fun k : ℝ ↦ ∫ ω : ℝ, ‖F ω k‖)
      (fun k : ℝ ↦ 4 * Real.pi * k ^ 2 / ΩBZ) (Ioc 0 K) := fun k _ ↦ by
    have hnonneg : ∀ ω : ℝ, 0 ≤ F ω k := fun ω ↦
      mul_nonneg (by positivity) (fockSpectralFn_pos (ωM k) ω hη).le
    have hnorm : (fun ω : ℝ ↦ ‖F ω k‖) = fun ω : ℝ ↦ F ω k :=
      funext fun ω ↦ Real.norm_of_nonneg (hnonneg ω)
    dsimp only
    rw [hnorm]
    simp only [F, integral_const_mul, integral_fockSpectralFn (ωM k) hη, mul_one]
  have hint_poly : IntegrableOn (fun k : ℝ ↦ 4 * Real.pi * k ^ 2 / ΩBZ) (Ioc 0 K) :=
    ((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  exact hint_poly.congr_fun heq.symm measurableSet_Ioc

/-- Integrability of `fockTotalSpectral` over $\omega \in \mathbb{R}$. -/
theorem integrable_fockTotalSpectral {K ΩBZ : ℝ} (hK : 0 < K) (hΩ : 0 < ΩBZ) {ωM : ℝ → ℝ}
    (hωM : ContinuousOn ωM (Icc 0 K)) {η : ℝ} (hη : 0 < η) :
    Integrable (fun ω : ℝ ↦ fockTotalSpectral K ΩBZ ωM ω η) := by
  have heq : (fun ω : ℝ ↦ fockTotalSpectral K ΩBZ ωM ω η) =
      fun ω : ℝ ↦ ∫ k in Ioc 0 K,
        (4 * Real.pi * k ^ 2 / ΩBZ) * fockSpectralFn (ωM k) ω η := by
    ext ω
    simp only [fockTotalSpectral_apply, totalSpectralFn_apply, fockSpectralFn_apply,
      intervalIntegral.integral_of_le hK.le]
  rw [heq]
  exact (integrable_uncurry_fockTotal hΩ hωM hη).integral_prod_left

/-- Exact total Fock spectral sum rule $\int_{\mathbb{R}} A^{\mathrm{FM}}(\omega)\, d\omega = 1$
for continuous $\omega^{\mathrm{M}}$ on $[0, K]$ and $\Omega_{\mathrm{BZ}} = \frac{4\pi}{3} K^3$
(Sec. IV.B). -/
theorem integral_fockTotalSpectral {K ΩBZ : ℝ} (hK : 0 < K)
    (hΩ : ΩBZ = 4 * Real.pi / 3 * K ^ 3) {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Icc 0 K))
    {η : ℝ} (hη : 0 < η) :
    ∫ ω : ℝ, fockTotalSpectral K ΩBZ ωM ω η = 1 := by
  have hΩpos : 0 < ΩBZ := by rw [hΩ]; positivity
  have hint_prod := integrable_uncurry_fockTotal hΩpos hωM hη
  have heq : (fun ω : ℝ ↦ fockTotalSpectral K ΩBZ ωM ω η) =
      fun ω : ℝ ↦ ∫ k in Ioc 0 K,
        (4 * Real.pi * k ^ 2 / ΩBZ) * fockSpectralFn (ωM k) ω η := by
    ext ω
    simp only [fockTotalSpectral_apply, totalSpectralFn_apply, fockSpectralFn_apply,
      intervalIntegral.integral_of_le hK.le]
  rw [heq, integral_integral_swap hint_prod]
  have hinner :
      (∫ k in Ioc 0 K, ∫ ω : ℝ, (4 * Real.pi * k ^ 2 / ΩBZ) * fockSpectralFn (ωM k) ω η) =
        ∫ k in (0 : ℝ)..K, 4 * Real.pi * k ^ 2 / ΩBZ := by
    rw [intervalIntegral.integral_of_le hK.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun k _ ↦ ?_
    rw [integral_const_mul, integral_fockSpectralFn (ωM k) hη, mul_one]
  rw [hinner]
  simp_rw [div_eq_mul_inv, mul_comm (4 * Real.pi * _) ΩBZ⁻¹]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
  rw [hΩ]
  have hK3 : K ^ 3 ≠ 0 := (pow_pos hK 3).ne'
  field_simp [Real.pi_ne_zero, hK3]
  ring

/-- Continuity of `fockTotalSpectral` in frequency $\omega$ when $\omega^{\mathrm{M}}$ is
continuous on $[0, K]$. -/
theorem continuous_fockTotalSpectral {K ΩBZ : ℝ} (hK : 0 ≤ K) {ωM : ℝ → ℝ}
    (hωM : ContinuousOn ωM (Icc 0 K)) {η : ℝ} (hη : 0 < η) :
    Continuous (fun ω : ℝ ↦ fockTotalSpectral K ΩBZ ωM ω η) := by
  let F : ℝ → ℝ → ℝ := fun ω k ↦ (4 * Real.pi * k ^ 2 / ΩBZ) * fockSpectralFn (ωM k) ω η
  let bound : ℝ → ℝ := fun k ↦ |4 * Real.pi * k ^ 2 / ΩBZ| * ((1 / Real.pi) * η⁻¹)
  have hF_meas : ∀ ω, AEStronglyMeasurable (F ω) (volume.restrict (Ι 0 K)) := fun ω ↦
    (intervalIntegrable_totalSpectralFn hK hωM ω hη hη).aestronglyMeasurable_restrict_uIoc
  have h_bound : ∀ ω, ∀ᵐ k ∂volume, k ∈ Ι 0 K → ‖F ω k‖ ≤ bound k := fun ω ↦ by
    refine ae_of_all _ fun k _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hsp_pos : 0 < fockSpectralFn (ωM k) ω η := fockSpectralFn_pos (ωM k) ω hη
    have hsp_le : fockSpectralFn (ωM k) ω η ≤ (1 / Real.pi) * η⁻¹ := by
      rw [fockSpectralFn_eq (ωM k) ω hη]
      have hden : η ^ 2 ≤ (ω - ωM k) ^ 2 + η ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      calc (1 / Real.pi) * (η / ((ω - ωM k) ^ 2 + η ^ 2))
          ≤ (1 / Real.pi) * (η / η ^ 2) := by gcongr
        _ = (1 / Real.pi) * η⁻¹ := by field_simp [hη.ne']
    rw [abs_of_nonneg hsp_pos.le]
    exact mul_le_mul_of_nonneg_left hsp_le (abs_nonneg _)
  have hbound_int : IntervalIntegrable bound volume 0 K :=
    (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).abs.mul
      continuous_const).intervalIntegrable 0 K
  have h_cont : ∀ᵐ k ∂volume, k ∈ Ι 0 K → Continuous (fun ω ↦ F ω k) := by
    refine ae_of_all _ fun k _ ↦ ?_
    have heq : (fun ω : ℝ ↦ F ω k) = fun ω : ℝ ↦
        (4 * Real.pi * k ^ 2 / ΩBZ) * ((1 / Real.pi) * (η / ((ω - ωM k) ^ 2 + η ^ 2))) := by
      ext ω; simp only [F, fockSpectralFn_eq (ωM k) ω hη]
    rw [heq]
    exact continuous_const.mul (continuous_const.mul (continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun ω ↦ by positivity))
  simpa only [fockTotalSpectral_apply, totalSpectralFn_apply, fockSpectralFn_apply, F] using
    intervalIntegral.continuous_of_dominated_interval hF_meas h_bound hbound_int h_cont

/-! ### 5. Resonance, Spin-Index, and Regularization Clarifications (Sec. IV.B) -/

/-- **Sec. IV.B line 654 typographical note**: for $\omega^{\mathrm{P}} = 0.05$, the
phonon-absorption
resonance $\omega + \omega^{\mathrm{P}} - \omega^{\mathrm{M}} = 0$ at $\omega^{\mathrm{M}} = 0.01$
lies at $\omega = -0.04 \neq \pm 0.05$, whereas at the band peak `modelMagnonDispersion K K = 0.1`
($K \neq 0$) it lies at $+0.05$. -/
theorem errata_line654_resonance_mismatch {K : ℝ} (hK : K ≠ 0) (ω η : ℝ) :
    ((((ω : ℂ) + ((0.05 : ℝ) : ℂ) - ((0.01 : ℝ) : ℂ) + Complex.I * (η : ℂ)).re = 0) ↔
        ω = -0.04) ∧
      (-0.04 : ℝ) ≠ 0.05 ∧ (-0.04 : ℝ) ≠ -0.05 ∧
      ((((ω : ℂ) + ((0.05 : ℝ) : ℂ) - ((modelMagnonDispersion K K : ℝ) : ℂ) +
          Complex.I * (η : ℂ)).re = 0) ↔ ω = 0.05) := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    constructor <;> intro h <;> linarith
  · rw [modelMagnonDispersion_at_radius hK]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    constructor <;> intro h <;> linarith

/-- Inverted-spin retarded Fock magnon propagator $r^{r\,\uparrow\downarrow}_{\uparrow\downarrow}(
\omega) = r^{r\,\downarrow\uparrow}_{\downarrow\uparrow}(-\omega - i\eta) =
(-(\omega + i\eta) - \omega^{\mathrm{M}})^{-1}$ printed in Sec. IV.B line 668. -/
noncomputable def invertedSpinRetardedFockMagnon (ωM ω η : ℝ) : ℂ :=
  (-(((ω : ℂ) + Complex.I * (η : ℂ)) + (ωM : ℂ)))⁻¹

theorem invertedSpinRetardedFockMagnon_def (ωM ω η : ℝ) :
    invertedSpinRetardedFockMagnon ωM ω η =
      (-(((ω : ℂ) + Complex.I * (η : ℂ)) + (ωM : ℂ)))⁻¹ :=
  (rfl)

@[simp]
theorem invertedSpinRetardedFockMagnon_apply (ωM ω η : ℝ) :
    invertedSpinRetardedFockMagnon ωM ω η =
      (-(((ω : ℂ) + Complex.I * (η : ℂ)) + (ωM : ℂ)))⁻¹ :=
  (rfl)

/-- **Sec. IV.B line 668 spin-index convention note**: evaluating $-\frac{1}{\pi}\mathrm{Im}\,
r^{r\,\uparrow\downarrow}_{\uparrow\downarrow}(\omega)$ with the inverted spin indices printed at
line 668 yields a strictly negative Lorentzian for every $\eta > 0$, peaking in magnitude at
$-\omega^{\mathrm{M}}$ rather than $+\omega^{\mathrm{M}}$. -/
theorem errata_line668_inverted_spin_spectral_neg (ωM ω : ℝ) {η : ℝ} (hη : 0 < η) :
    -(1 / Real.pi) * (invertedSpinRetardedFockMagnon ωM ω η).im =
        -(1 / Real.pi) * (η / ((ω + ωM) ^ 2 + η ^ 2)) ∧
      -(1 / Real.pi) * (invertedSpinRetardedFockMagnon ωM ω η).im < 0 ∧
      (∀ ω' : ℝ, ω' ≠ -ωM →
        |-(1 / Real.pi) * (invertedSpinRetardedFockMagnon ωM ω' η).im| <
          |-(1 / Real.pi) * (invertedSpinRetardedFockMagnon ωM (-ωM) η).im|) := by
  have hformula : ∀ u : ℝ,
      -(1 / Real.pi) * (invertedSpinRetardedFockMagnon ωM u η).im =
        -(1 / Real.pi) * (η / ((u + ωM) ^ 2 + η ^ 2)) := fun u ↦ by
    rw [invertedSpinRetardedFockMagnon_apply, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  refine ⟨hformula ω, ?_, ?_⟩
  · rw [hformula ω]
    have hpos : 0 < (1 / Real.pi) * (η / ((ω + ωM) ^ 2 + η ^ 2)) := by positivity
    linarith
  · intro ω' hne
    rw [hformula ω', hformula (-ωM)]
    have hsq : 0 < (ω' + ωM) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hne (by linarith))
    have hden : η ^ 2 < (ω' + ωM) ^ 2 + η ^ 2 := by linarith
    have hlhs : -(1 / Real.pi) * (η / ((ω' + ωM) ^ 2 + η ^ 2)) < 0 := by
      have hpos : 0 < (1 / Real.pi) * (η / ((ω' + ωM) ^ 2 + η ^ 2)) := by positivity
      linarith
    have hrhs : -(1 / Real.pi) * (η / ((-ωM + ωM) ^ 2 + η ^ 2)) < 0 := by
      have hpos : 0 < (1 / Real.pi) * (η / ((-ωM + ωM) ^ 2 + η ^ 2)) := by positivity
      linarith
    rw [abs_of_neg hlhs, abs_of_neg hrhs]
    have hfrac : η / ((ω' + ωM) ^ 2 + η ^ 2) < η / ((-ωM + ωM) ^ 2 + η ^ 2) := by
      rw [neg_add_cancel, zero_pow two_ne_zero, zero_add]
      exact div_lt_div_of_pos_left hη (by positivity) hden
    nlinarith [Real.pi_pos, one_div_pos.mpr Real.pi_pos]

/-- **Sec. IV.B line 670 regularization note (sign)**: for all $\beta > 0, \eta > 0, K > 0,
\Omega_{\mathrm{BZ}} > 0$, continuous $\omega^{\mathrm{M}}$ on $[0, K]$, and every $\omega < 0$,
the Bose-weighted Fock spectrum $n_B^\beta(\omega) A^{\mathrm{FM}}(\omega)$ is strictly negative,
showing that positivity holds only after restricting to positive frequencies $\omega > 0$ in the
$\eta \to 0^+$ limit. -/
theorem errata_line670_bose_mul_fockTotalSpectral_neg {β η K ΩBZ ω : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hK : 0 < K) (hΩ : 0 < ΩBZ) (hω : ω < 0)
    {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Icc 0 K)) :
    Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η < 0 :=
  mul_neg_of_neg_of_pos (Real.boseDistribution_neg_of_neg hβ hω)
    (fockTotalSpectral_pos hK hΩ hωM ω hη)

/-- **Sec. IV.B line 670 regularization note (renormalized sign)**: for any self-energy $\Delta^r$
satisfying $\mathrm{Im}\,\Delta^r(\omega) < \eta$ (in particular $\mathrm{Im}\,\Delta^r(\omega)
\le 0$) and every $\omega < 0$, $n_B^\beta(\omega) A^{\mathrm{M}}(\omega) < 0$. -/
theorem errata_line670_bose_mul_totalSpectralFn_neg {β η K ΩBZ ω : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hK : 0 < K) (hΩ : 0 < ΩBZ) (hω : ω < 0)
    {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Icc 0 K))
    (Δr : ℝ → ℂ) (hγ : (Δr ω).im < η) :
    Real.boseDistribution β ω * totalSpectralFn K ΩBZ ωM (Δr ω) ω η < 0 :=
  mul_neg_of_neg_of_pos (Real.boseDistribution_neg_of_neg hβ hω)
    (totalSpectralFn_pos_of_im_lt hK hΩ hωM ω hη hγ)

/-- **Sec. IV.B line 670 regularization note (non-integrability)**: for all $\beta > 0, \eta > 0,
K > 0, \Omega_{\mathrm{BZ}} > 0$ and continuous $\omega^{\mathrm{M}}$ on $[0, K]$, the product
$n_B^\beta(\omega) A^{\mathrm{FM}}(\omega)$ has a non-integrable $1/\omega$ singularity at $0^+$,
so it is neither integrable on $(0, \infty)$ nor on $\mathbb{R}$. -/
theorem errata_line670_not_integrable_bose_mul_fockTotalSpectral {β η K ΩBZ : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hK : 0 < K) (hΩ : 0 < ΩBZ)
    {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Icc 0 K)) :
    ¬ IntegrableOn
        (fun ω : ℝ ↦ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η) (Ioi 0) ∧
      ¬ Integrable
        (fun ω : ℝ ↦ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η) := by
  set A₀ : ℝ := fockTotalSpectral K ΩBZ ωM 0 η
  have hA₀ : 0 < A₀ := fockTotalSpectral_pos hK hΩ hωM 0 hη
  have hcont : ContinuousAt (fun ω : ℝ ↦ fockTotalSpectral K ΩBZ ωM ω η) 0 :=
    (continuous_fockTotalSpectral hK.le hωM hη).continuousAt
  have hnhds : ∀ᶠ ω in 𝓝 (0 : ℝ), A₀ / 2 ≤ fockTotalSpectral K ΩBZ ωM ω η :=
    ((tendsto_order.1 hcont).1 (A₀ / 2) (by linarith)).mono fun _ h ↦ h.le
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδpos, hδ⟩
  let δ₁ : ℝ := min δ (1 / (2 * β))
  have hδ₁pos : 0 < δ₁ := lt_min hδpos (by positivity)
  let c : ℝ := (2 * β)⁻¹ * (A₀ / 2)
  have hc : 0 < c := by positivity
  have hnot_oi : ¬ IntegrableOn
      (fun ω : ℝ ↦ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η) (Ioi 0) := by
    intro hint
    have hint_oo : IntegrableOn
        (fun ω : ℝ ↦ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η)
        (Ioo 0 δ₁) :=
      hint.mono_set Ioo_subset_Ioi_self
    have hlower : ∀ ω ∈ Ioo 0 δ₁,
        ‖c * ω⁻¹‖ ≤ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η := by
      intro ω hω
      have hω_ball : ω ∈ ball (0 : ℝ) δ := by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hω.1.le]
        exact hω.2.trans_le (min_le_left _ _)
      have hA_lb : A₀ / 2 ≤ fockTotalSpectral K ΩBZ ωM ω η := hδ hω_ball
      have hβω_le : β * ω ≤ 1 / 2 := by
        have h1 : ω < 1 / (2 * β) := hω.2.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at h1
        linarith
      have hexp_pos : 0 < Real.exp (β * ω) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hω.1))
      have hexp_ub : Real.exp (β * ω) - 1 ≤ 2 * β * ω := by
        have h1sub : 1 - β * ω ≤ Real.exp (-(β * ω)) := by
          linarith [Real.add_one_le_exp (-(β * ω))]
        have h1sub_pos : 0 < 1 - β * ω := by linarith
        rw [Real.exp_neg] at h1sub
        have hexp_le_inv : Real.exp (β * ω) ≤ (1 - β * ω)⁻¹ := by
          rw [← inv_inv (Real.exp (β * ω))]
          exact inv_anti₀ h1sub_pos h1sub
        have hrat : (1 - β * ω)⁻¹ - 1 = (β * ω) / (1 - β * ω) := by
          field_simp [h1sub_pos.ne']
          ring
        have hrat_le : (β * ω) / (1 - β * ω) ≤ 2 * β * ω := by
          rw [div_le_iff₀ h1sub_pos]
          nlinarith [mul_nonneg hβ.le hω.1.le]
        linarith
      have hbose_lb : (2 * β)⁻¹ * ω⁻¹ ≤ Real.boseDistribution β ω := by
        rw [Real.boseDistribution_apply]
        calc (2 * β)⁻¹ * ω⁻¹ = (2 * β * ω)⁻¹ := by ring
          _ ≤ (Real.exp (β * ω) - 1)⁻¹ := inv_anti₀ hexp_pos hexp_ub
      have hprod_lb : c * ω⁻¹ ≤ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η := by
        calc c * ω⁻¹ = ((2 * β)⁻¹ * ω⁻¹) * (A₀ / 2) := by simp only [c]; ring
          _ ≤ Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η :=
              mul_le_mul hbose_lb hA_lb (by positivity) (Real.boseDistribution_pos hβ hω.1).le
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hω.1.le))]
      exact hprod_lb
    have hint_inv_mul : IntegrableOn (fun ω : ℝ ↦ c * ω⁻¹) (Ioo 0 δ₁) :=
      hint_oo.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioo).mono hlower)
    have hint_inv : IntegrableOn (fun ω : ℝ ↦ ω⁻¹) (Ioo 0 δ₁) := by
      change Integrable (fun ω : ℝ ↦ ω⁻¹) (volume.restrict (Ioo 0 δ₁))
      simpa only [inv_mul_cancel_left₀ hc.ne'] using hint_inv_mul.const_mul c⁻¹
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hδ₁pos.le,
      _root_.intervalIntegrable_inv_iff] at hint_inv
    rcases hint_inv with heq0 | hnotmem
    · exact hδ₁pos.ne' heq0.symm
    · exact hnotmem left_mem_uIcc
  exact ⟨hnot_oi, fun hint ↦ hnot_oi hint.integrableOn⟩

end Papers.arxiv_2111_00908
