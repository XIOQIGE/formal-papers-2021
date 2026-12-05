module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01121.PaleyWienerSampling

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Sampling and Non-Sampling Sets for `PW_{[0, β]}`

Under standard Lean axioms, this module formalizes Plancherel–Parseval identities on shifted
uniform lattices `x₀ + β⁻¹ ℤ` for `PW_{[0, β]}` (`arXiv:2104.01121v2`, Definition 2, ``),
shows that `ℤ` and `2⁻¹ ℤ` are sampling sets for `PW_{[0, 1]}`, proves that `ℤ` is not a sampling
set for `PW_{[0, 3/2]}`, and establishes the explicit sampling bounds `(1 - 2 / π, 2)` for
`(2⁻¹ ℤ) \ {0, 1/2}` on `PW_{[0, 1]}` (Remark, lines 335–336).

## Main declarations

- Lattice Parseval identity and uniform sampling sets (`Papers.arxiv_2104_01121`):
  `hasSum_sq_eval_add_div_int`, `isPaleyWienerSamplingSetWith_inv_mul_int`,
  `isPaleyWienerSamplingSetWith_int`, `isPaleyWienerSamplingSetWith_halfInt`.
- Non-sampling and punctured half-integer witnesses (`Papers.arxiv_2104_01121`):
  `not_isPaleyWienerSamplingSet_range_int_three_halves`,
  `isPaleyWienerSamplingSetWith_halfInt_diff_zero_half`.

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`):
- Definition 2 (``): `hasSum_sq_eval_add_div_int`,
  `isPaleyWienerSamplingSetWith_inv_mul_int`, `isPaleyWienerSamplingSetWith_int`,
  `isPaleyWienerSamplingSetWith_halfInt`.
- Remark (lines 335–336): `not_isPaleyWienerSamplingSet_range_int_three_halves`,
  `isPaleyWienerSamplingSetWith_halfInt_diff_zero_half`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace Papers.arxiv_2104_01121

/-! ### 1. Parseval Identity on `x₀ + β⁻¹ ℤ` and Uniform Sampling Sets -/

private theorem lp_two_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ t : α, ‖g t‖ ^ 2 ∂μ := by
  have h1 : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [L2.inner_def] at h1
  have h2 : (∫ a : α, ⟪g a, g a⟫_ℂ ∂μ) = ((∫ t : α, ‖g t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hpt : (fun a : α ↦ ⟪g a, g a⟫_ℂ) = fun t : α ↦ ((‖g t‖ ^ 2 : ℝ) : ℂ) := by
      ext t
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hpt]
    exact integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun t : α ↦ ‖g t‖ ^ 2)
  exact Complex.ofReal_inj.mp (h1.trans h2)

private theorem norm_exp_two_pi_I_real_mul (u : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

private theorem norm_exp_neg_pi_I_real_mul (u : ℝ) :
    ‖Complex.exp (-Real.pi * Complex.I * (u : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * Complex.I * (u : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

/-- Parseval identity on any shifted lattice `x₀ + β⁻¹ ℤ` in `PW_{[0, β]}` (`0 < β`):
`∑_{k ∈ ℤ} |f(x₀ + k / β)|² = β ‖f‖²`. -/
theorem hasSum_sq_eval_add_div_int {β : ℝ} (hβ : 0 < β) (x₀ : ℝ) (f : PaleyWienerIcc 0 β) :
    HasSum (fun k : ℤ ↦ ‖f ((x₀ + (k : ℝ) / β : ℝ) : ℂ)‖ ^ 2) (β * ‖f‖ ^ 2) := by
  let Ff : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f.toLp
  let g : ℝ → ℂ := fun ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x₀ : ℂ)) * Ff ξ
  have hg_norm_pt : ∀ ξ : ℝ, ‖g ξ‖ = ‖Ff ξ‖ := fun ξ ↦ by
    dsimp only [g]
    rw [norm_mul]
    have hexp : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((ξ * x₀ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul]
        ring
      rw [harg]
      exact norm_exp_two_pi_I_real_mul (ξ * x₀)
    rw [hexp, one_mul]
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc 0 β)) := by
    have haesm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 β)) :=
      ((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x₀ : ℂ))).aestronglyMeasurable).mul
        ((Lp.memLp Ff).restrict (Set.Ioc 0 β)).aestronglyMeasurable
    exact ((Lp.memLp Ff).restrict (Set.Ioc 0 β)).mono haesm
      (Filter.Eventually.of_forall fun ξ ↦ le_of_eq (hg_norm_pt ξ))
  have hparseval := hasSum_sq_fourierCoeffOn hβ hg_mem
  have hint_g : (∫ ξ in (0 : ℝ)..β, ‖g ξ‖ ^ 2) = ‖f‖ ^ 2 := by
    have hcongr : (∫ ξ in (0 : ℝ)..β, ‖g ξ‖ ^ 2) = ∫ ξ in (0 : ℝ)..β, ‖Ff ξ‖ ^ 2 :=
      intervalIntegral.integral_congr fun ξ _ ↦ by rw [hg_norm_pt ξ]
    rw [hcongr, intervalIntegral.integral_of_le hβ.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    have hae : (Set.Icc (0 : ℝ) β).indicator (fun ξ : ℝ ↦ ‖Ff ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : ℝ ↦ ‖Ff ξ‖ ^ 2 := by
      filter_upwards [Lp.isPaleyWienerOn_iff.mp f.isPaleyWienerOn_toLp] with ξ hξ
      change ξ ∉ Set.Icc (0 : ℝ) β → Ff ξ = 0 at hξ
      by_cases hm : ξ ∈ Set.Icc (0 : ℝ) β
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, hξ hm, norm_zero, sq, mul_zero]
    rw [integral_congr_ae hae, ← lp_two_norm_sq Ff]
    dsimp only [Ff]
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f.toLp, PaleyWienerIcc.norm_toLp]
  have hcoeff : ∀ k : ℤ,
      ‖f ((x₀ + (k : ℝ) / β : ℝ) : ℂ)‖ ^ 2 = β ^ 2 * ‖fourierCoeffOn hβ g (-k)‖ ^ 2 := by
    intro k
    have hc : fourierCoeffOn hβ g (-k) =
        ((1 / β : ℝ) : ℂ) * f ((x₀ + (k : ℝ) / β : ℝ) : ℂ) := by
      rw [fourierCoeffOn_eq_integral g (-k) hβ,
        apply_eq_intervalIntegral_zero_beta hβ f ((x₀ + (k : ℝ) / β : ℝ) : ℂ),
        sub_zero, neg_neg, Complex.real_smul]
      congr 1
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [smul_eq_mul, fourier_coe_apply]
      dsimp only [g, Ff]
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      have hexp :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ξ : ℂ) / (β : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ)) =
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((x₀ + (k : ℝ) / β : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hβc]
        ring
      calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ξ : ℂ) / (β : ℂ)) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ)) *
              (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ)
          = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ξ : ℂ) / (β : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x₀ : ℂ))) *
              (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ := by ring
        _ = Complex.exp
              (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((x₀ + (k : ℝ) / β : ℝ) : ℂ)) *
              (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ := by rw [hexp]
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hβne : β ≠ 0 := hβ.ne'
    field_simp [hβne]
  have hneg : HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hβ g (-k)‖ ^ 2) (β⁻¹ * ‖f‖ ^ 2) := by
    rw [sub_zero, smul_eq_mul, hint_g] at hparseval
    exact (Equiv.neg ℤ).hasSum_iff.mpr hparseval
  have hmul := hneg.mul_left (β ^ 2)
  have hrhs : β ^ 2 * (β⁻¹ * ‖f‖ ^ 2) = β * ‖f‖ ^ 2 := by
    have hβne : β ≠ 0 := hβ.ne'
    field_simp [hβne]
  rw [hrhs] at hmul
  convert hmul using 1
  ext k
  exact hcoeff k

private theorem inv_mul_int_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (fun k : ℤ ↦ (k : ℝ) / β) := by
  intro k₁ k₂ hk
  have h1 : (k₁ : ℝ) = (k₂ : ℝ) := (div_left_inj₀ hβ.ne').mp hk
  exact Int.cast_inj.mp h1

/-- For `0 < β`, `β⁻¹ ℤ` is a tight `(β, β)`-sampling set for `PW_{[0, β]}` (``). -/
theorem isPaleyWienerSamplingSetWith_inv_mul_int {β : ℝ} (hβ : 0 < β) :
    IsPaleyWienerSamplingSetWith β (Set.range (fun k : ℤ ↦ (k : ℝ) / β)) β β := by
  rw [isPaleyWienerSamplingSetWith_def]
  refine ⟨hβ, hβ, le_refl β, fun f ↦ ?_⟩
  let Λ : Set ℝ := Set.range (fun k : ℤ ↦ (k : ℝ) / β)
  let e : ℤ ≃ Λ := Equiv.ofInjective (fun k : ℤ ↦ (k : ℝ) / β) (inv_mul_int_injective hβ)
  have hbase : HasSum (fun k : ℤ ↦ ‖f (((k : ℝ) / β : ℝ) : ℂ)‖ ^ 2) (β * ‖f‖ ^ 2) := by
    simpa [zero_add] using hasSum_sq_eval_add_div_int hβ 0 f
  have hsum : HasSum (fun x : Λ ↦ ‖f (x : ℂ)‖ ^ 2) (β * ‖f‖ ^ 2) :=
    e.hasSum_iff.mp hbase
  exact ⟨hsum.summable, le_of_eq hsum.tsum_eq.symm, le_of_eq hsum.tsum_eq⟩

/-- `ℤ` is a tight `(1, 1)`-sampling set for `PW_{[0, 1]}`. -/
theorem isPaleyWienerSamplingSetWith_int :
    IsPaleyWienerSamplingSetWith 1 (Set.range (Int.cast : ℤ → ℝ)) 1 1 := by
  have hrange : Set.range (Int.cast : ℤ → ℝ) = Set.range (fun k : ℤ ↦ (k : ℝ) / 1) := by
    ext x
    simp
  rw [hrange]
  exact isPaleyWienerSamplingSetWith_inv_mul_int zero_lt_one

/-- `2⁻¹ ℤ` is a tight `(2, 2)`-sampling set for `PW_{[0, 1]}`. -/
theorem isPaleyWienerSamplingSetWith_halfInt :
    IsPaleyWienerSamplingSetWith 1 (Set.range (fun k : ℤ ↦ (k : ℝ) / 2)) 2 2 :=
  (isPaleyWienerSamplingSetWith_inv_mul_int (by norm_num : (0 : ℝ) < 2)).mono_bandwidth
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)

/-! ### 2. Non-Sampling of `ℤ` for `PW_{[0, 3/2]}` (Remark, lines 335–336) -/

private def nonSamplingStepFreq (ξ : ℝ) : ℂ :=
  (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ -
    (Set.Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ

private theorem memLp_nonSamplingStepFreq :
    MemLp nonSamplingStepFreq 2 (volume.restrict (Set.Icc (0 : ℝ) (3 / 2))) := by
  have hmeas : Measurable nonSamplingStepFreq :=
    (measurable_const.indicator measurableSet_Icc).sub
      (measurable_const.indicator measurableSet_Icc)
  have hfin : Fact (volume (Set.Icc (0 : ℝ) (3 / 2)) < ⊤) := ⟨measure_Icc_lt_top⟩
  refine MemLp.of_bound hmeas.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [nonSamplingStepFreq]
  have hb1 : ‖(Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖ ≤ 1 := by
    by_cases hm : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hm]
      norm_num
    · rw [Set.indicator_of_notMem hm]
      norm_num
  have hb2 : ‖(Set.Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖ ≤ 1 := by
    by_cases hm : ξ ∈ Set.Icc (1 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hm]
      norm_num
    · rw [Set.indicator_of_notMem hm]
      norm_num
  calc ‖(Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ -
        (Set.Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖
      ≤ ‖(Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖ +
          ‖(Set.Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hb1 hb2
    _ = 2 := by norm_num

private def nonSamplingWitnessThreeHalves : PaleyWienerIcc 0 (3 / 2 : ℝ) :=
  (PaleyWienerIcc.fourierEquiv 0 (3 / 2)).symm
    (memLp_nonSamplingStepFreq.toLp nonSamplingStepFreq)

private theorem norm_nonSamplingWitnessThreeHalves_sq :
    ‖nonSamplingWitnessThreeHalves‖ ^ 2 = 1 := by
  have hnorm : ‖nonSamplingWitnessThreeHalves‖ =
      ‖memLp_nonSamplingStepFreq.toLp nonSamplingStepFreq‖ := by
    dsimp only [nonSamplingWitnessThreeHalves]
    exact (PaleyWienerIcc.fourierEquiv 0 (3 / 2)).symm.norm_map _
  rw [hnorm, lp_two_norm_sq]
  have hae : (fun ξ : ℝ ↦ ‖(memLp_nonSamplingStepFreq.toLp nonSamplingStepFreq) ξ‖ ^ 2)
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) (3 / 2))]
      fun ξ : ℝ ↦ ‖nonSamplingStepFreq ξ‖ ^ 2 := by
    filter_upwards [memLp_nonSamplingStepFreq.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hint_all : IntervalIntegrable (fun ξ : ℝ ↦ ‖nonSamplingStepFreq ξ‖ ^ 2)
      volume 0 (3 / 2) := by
    have hmem2 : MemLp nonSamplingStepFreq 2 (volume.restrict (Set.Ioc (0 : ℝ) (3 / 2))) :=
      memLp_nonSamplingStepFreq.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hsq_int : Integrable (fun ξ : ℝ ↦ ‖nonSamplingStepFreq ξ‖ ^ 2)
        (volume.restrict (Set.Ioc (0 : ℝ) (3 / 2))) :=
      (hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr
      hsq_int
  have hsplit1 : (∫ ξ in (0 : ℝ)..(3 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) =
      (∫ ξ in (0 : ℝ)..(1 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) +
      (∫ ξ in (1 / 2 : ℝ)..(3 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have hsplit2 : (∫ ξ in (1 / 2 : ℝ)..(3 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) =
      (∫ ξ in (1 / 2 : ℝ)..1, ‖nonSamplingStepFreq ξ‖ ^ 2) +
      (∫ ξ in (1 : ℝ)..(3 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have h1 : (∫ ξ in (0 : ℝ)..(1 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) = 1 / 2 := by
    have hc : (∫ ξ in (0 : ℝ)..(1 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) =
        ∫ ξ in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun ξ hξ ↦ ?_
      dsimp only [nonSamplingStepFreq]
      have hm1 : ξ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hξ.1.le, hξ.2.le⟩
      have hm2 : ξ ∉ Set.Icc (1 : ℝ) (3 / 2) := fun hm ↦ by linarith [hξ.2, hm.1]
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
      norm_num
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h2 : (∫ ξ in (1 / 2 : ℝ)..1, ‖nonSamplingStepFreq ξ‖ ^ 2) = 0 := by
    have hc : (∫ ξ in (1 / 2 : ℝ)..1, ‖nonSamplingStepFreq ξ‖ ^ 2) =
        ∫ ξ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun ξ hξ ↦ ?_
      dsimp only [nonSamplingStepFreq]
      have hm1 : ξ ∉ Set.Icc (0 : ℝ) (1 / 2) := fun hm ↦ by linarith [hξ.1, hm.2]
      have hm2 : ξ ∉ Set.Icc (1 : ℝ) (3 / 2) := fun hm ↦ by linarith [hξ.2, hm.1]
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      norm_num
    rw [hc, intervalIntegral.integral_zero]
  have h3 : (∫ ξ in (1 : ℝ)..(3 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) = 1 / 2 := by
    have hc : (∫ ξ in (1 : ℝ)..(3 / 2), ‖nonSamplingStepFreq ξ‖ ^ 2) =
        ∫ ξ in (1 : ℝ)..(3 / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun ξ hξ ↦ ?_
      dsimp only [nonSamplingStepFreq]
      have hm1 : ξ ∉ Set.Icc (0 : ℝ) (1 / 2) := fun hm ↦ by linarith [hξ.1, hm.2]
      have hm2 : ξ ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨hξ.1.le, hξ.2.le⟩
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2]
      norm_num
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

private theorem nonSamplingWitnessThreeHalves_int_eq_zero (k : ℤ) :
    nonSamplingWitnessThreeHalves (k : ℂ) = 0 := by
  rw [apply_eq_intervalIntegral_zero_beta (by norm_num : (0 : ℝ) < 3 / 2)
    nonSamplingWitnessThreeHalves (k : ℂ)]
  have hF : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ nonSamplingWitnessThreeHalves.toLp) =ᵐ[
      volume.restrict (Set.Ioc (0 : ℝ) (3 / 2))] nonSamplingStepFreq := by
    have h1 := (PaleyWienerIcc.coeFn_fourierEquiv 0 (3 / 2) nonSamplingWitnessThreeHalves).symm
    have h2 : PaleyWienerIcc.fourierEquiv 0 (3 / 2) nonSamplingWitnessThreeHalves =
        memLp_nonSamplingStepFreq.toLp nonSamplingStepFreq := by
      dsimp only [nonSamplingWitnessThreeHalves]
      exact (PaleyWienerIcc.fourierEquiv 0 (3 / 2)).apply_symm_apply _
    rw [h2] at h1
    have hIcc : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ nonSamplingWitnessThreeHalves.toLp) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) (3 / 2))] nonSamplingStepFreq :=
      h1.trans memLp_nonSamplingStepFreq.coeFn_toLp
    exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hIcc
  let ψ : ℝ → ℂ := fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (k : ℂ))
  have hae_int : (∫ ξ in (0 : ℝ)..(3 / 2),
      ψ ξ * (Lp.fourierTransformₗᵢ ℝ ℂ nonSamplingWitnessThreeHalves.toLp) ξ) =
      ∫ ξ in (0 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    filter_upwards [hF] with ξ hξ
    rw [hξ]
  rw [hae_int]
  have hint_all : IntervalIntegrable (fun ξ : ℝ ↦ ψ ξ * nonSamplingStepFreq ξ)
      volume 0 (3 / 2) := by
    have hcont : Continuous ψ := by dsimp only [ψ]; fun_prop
    have haesm : AEStronglyMeasurable (fun ξ : ℝ ↦ ψ ξ * nonSamplingStepFreq ξ)
        (volume.restrict (Set.Icc (0 : ℝ) (3 / 2))) :=
      hcont.aestronglyMeasurable.mul memLp_nonSamplingStepFreq.aestronglyMeasurable
    have hfin : Fact (volume (Set.Icc (0 : ℝ) (3 / 2)) < ⊤) := ⟨measure_Icc_lt_top⟩
    have hmem2 : MemLp (fun ξ : ℝ ↦ ψ ξ * nonSamplingStepFreq ξ) 2
        (volume.restrict (Set.Icc (0 : ℝ) (3 / 2))) := by
      refine MemLp.of_bound haesm 2 (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [norm_mul]
      have hψ1 : ‖ψ ξ‖ = 1 := by
        dsimp only [ψ]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (k : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((ξ * (k : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [harg]
        exact norm_exp_two_pi_I_real_mul (ξ * (k : ℝ))
      have hb1 : ‖(Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖ ≤ 1 := by
        by_cases hm : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hm]
          norm_num
        · rw [Set.indicator_of_notMem hm]
          norm_num
      have hb2 : ‖(Set.Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) ξ‖ ≤ 1 := by
        by_cases hm : ξ ∈ Set.Icc (1 : ℝ) (3 / 2)
        · rw [Set.indicator_of_mem hm]
          norm_num
        · rw [Set.indicator_of_notMem hm]
          norm_num
      have hφ2 : ‖nonSamplingStepFreq ξ‖ ≤ 2 := by
        dsimp only [nonSamplingStepFreq]
        exact (norm_sub_le _ _).trans (by linarith)
      rw [hψ1, one_mul]
      exact hφ2
    have hint_icc : Integrable (fun ξ : ℝ ↦ ψ ξ * nonSamplingStepFreq ξ)
        (volume.restrict (Set.Icc (0 : ℝ) (3 / 2))) :=
      hmem2.integrable one_le_two
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr
      (IntegrableOn.mono_set hint_icc Set.Ioc_subset_Icc_self)
  have hsplit1 : (∫ ξ in (0 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ) =
      (∫ ξ in (0 : ℝ)..(1 / 2), ψ ξ * nonSamplingStepFreq ξ) +
      (∫ ξ in (1 / 2 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have hsplit2 : (∫ ξ in (1 / 2 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ) =
      (∫ ξ in (1 / 2 : ℝ)..1, ψ ξ * nonSamplingStepFreq ξ) +
      (∫ ξ in (1 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint_all.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have h1 : (∫ ξ in (0 : ℝ)..(1 / 2), ψ ξ * nonSamplingStepFreq ξ) =
      ∫ ξ in (0 : ℝ)..(1 / 2), ψ ξ := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun ξ hξ ↦ ?_
    dsimp only [nonSamplingStepFreq]
    have hm1 : ξ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hξ.1.le, hξ.2.le⟩
    have hm2 : ξ ∉ Set.Icc (1 : ℝ) (3 / 2) := fun hm ↦ by linarith [hξ.2, hm.1]
    rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, sub_zero, mul_one]
  have h2 : (∫ ξ in (1 / 2 : ℝ)..1, ψ ξ * nonSamplingStepFreq ξ) = 0 := by
    have hc : (∫ ξ in (1 / 2 : ℝ)..1, ψ ξ * nonSamplingStepFreq ξ) =
        ∫ ξ in (1 / 2 : ℝ)..1, (0 : ℂ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun ξ hξ ↦ ?_
      dsimp only [nonSamplingStepFreq]
      have hm1 : ξ ∉ Set.Icc (0 : ℝ) (1 / 2) := fun hm ↦ by linarith [hξ.1, hm.2]
      have hm2 : ξ ∉ Set.Icc (1 : ℝ) (3 / 2) := fun hm ↦ by linarith [hξ.2, hm.1]
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, sub_self, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  have h3 : (∫ ξ in (1 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ) =
      - ∫ ξ in (0 : ℝ)..(1 / 2), ψ ξ := by
    have hc : (∫ ξ in (1 : ℝ)..(3 / 2), ψ ξ * nonSamplingStepFreq ξ) =
        ∫ ξ in (1 : ℝ)..(3 / 2), (-ψ ξ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun ξ hξ ↦ ?_
      dsimp only [nonSamplingStepFreq]
      have hm1 : ξ ∉ Set.Icc (0 : ℝ) (1 / 2) := fun hm ↦ by linarith [hξ.1, hm.2]
      have hm2 : ξ ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨hξ.1.le, hξ.2.le⟩
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_sub, mul_neg_one]
    rw [hc, intervalIntegral.integral_neg]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right ψ (1 : ℝ) (a := 0) (b := 1 / 2)
    have h0 : (0 : ℝ) + 1 = 1 := by norm_num
    have h12 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [h0, h12] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    dsimp only [ψ]
    rw [Complex.ofReal_add, Complex.ofReal_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + 1) * (k : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (k : ℂ) +
          (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hsplit1, hsplit2, h1, h2, h3]
  ring

/-- `ℤ` is not a sampling set for `PW_{[0, 3/2]}` (Remark, lines 335–336). -/
theorem not_isPaleyWienerSamplingSet_range_int_three_halves :
    ¬ IsPaleyWienerSamplingSet (3 / 2 : ℝ) (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [isPaleyWienerSamplingSet_def]
  rintro ⟨A, B, hAB⟩
  rw [isPaleyWienerSamplingSetWith_def] at hAB
  obtain ⟨_, hA, _, hsamp⟩ := hAB
  obtain ⟨_, hlo, _⟩ := hsamp nonSamplingWitnessThreeHalves
  have hzero : ∀ x : Set.range (Int.cast : ℤ → ℝ),
      ‖nonSamplingWitnessThreeHalves (x : ℂ)‖ ^ 2 = 0 := by
    rintro ⟨_, k, rfl⟩
    rw [Complex.ofReal_intCast, nonSamplingWitnessThreeHalves_int_eq_zero, norm_zero, sq, mul_zero]
  simp_rw [hzero, tsum_zero] at hlo
  rw [norm_nonSamplingWitnessThreeHalves_sq, mul_one] at hlo
  linarith

/-! ### 3. Punctured Half-Integer Sampling Set `(2⁻¹ ℤ) \ {0, 1/2}` (Remark, lines 335–336) -/

private theorem gram_two_vectors_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e₁ e₂ g : H) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) :
    ‖⟪e₁, g⟫_ℂ‖ ^ 2 + ‖⟪e₂, g⟫_ℂ‖ ^ 2 ≤ (1 + ‖⟪e₁, e₂⟫_ℂ‖) * ‖g‖ ^ 2 := by
  set c₁ : ℂ := ⟪e₁, g⟫_ℂ
  set c₂ : ℂ := ⟪e₂, g⟫_ℂ
  set α : ℂ := ⟪e₁, e₂⟫_ℂ
  set S : ℝ := ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2
  by_cases hS : S = 0
  · rw [show S = 0 from hS]
    positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne (by dsimp only [S]; positivity) (Ne.symm hS)
    let v : H := c₁ • e₁ + c₂ • e₂
    have hinner_vg : ⟪v, g⟫_ℂ = (S : ℂ) := by
      dsimp only [v, S, c₁, c₂]
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      have h1 : starRingEnd ℂ ⟪e₁, g⟫_ℂ * ⟪e₁, g⟫_ℂ = ((‖⟪e₁, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]
        norm_cast
      have h2 : starRingEnd ℂ ⟪e₂, g⟫_ℂ * ⟪e₂, g⟫_ℂ = ((‖⟪e₂, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]
        norm_cast
      rw [h1, h2]
      push_cast
      rfl
    have hS_le_vg : S ≤ ‖v‖ * ‖g‖ := by
      have h1 : S = ‖⟪v, g⟫_ℂ‖ := by
        rw [hinner_vg, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      rw [h1]
      exact norm_inner_le_norm v g
    have hv_sq : ‖v‖ ^ 2 = S + 2 * (starRingEnd ℂ c₁ * c₂ * α).re := by
      have hvv : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he₁]
        norm_num
      have he₂₂ : ⟪e₂, e₂⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he₂]
        norm_num
      have he₂₁ : ⟪e₂, e₁⟫_ℂ = starRingEnd ℂ α := by
        dsimp only [α]
        exact (inner_conj_symm e₂ e₁).symm
      have hexp : ⟪v, v⟫_ℂ = (S : ℂ) +
          (starRingEnd ℂ c₁ * c₂ * α + starRingEnd ℂ (starRingEnd ℂ c₁ * c₂ * α)) := by
        dsimp only [v]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          he₁₁, he₂₂, he₂₁]
        have hc1 : starRingEnd ℂ c₁ * (c₁ * 1) = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_one, RCLike.conj_mul]
          norm_cast
        have hc2 : starRingEnd ℂ c₂ * (c₂ * 1) = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_one, RCLike.conj_mul]
          norm_cast
        have hcross : starRingEnd ℂ c₂ * (c₁ * starRingEnd ℂ α) =
            starRingEnd ℂ (starRingEnd ℂ c₁ * c₂ * α) := by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [hc1, hc2, hcross]
        dsimp only [S]
        push_cast
        ring
      rw [hexp, Complex.add_conj, ← Complex.ofReal_add] at hvv
      exact Complex.ofReal_inj.mp hvv
    have hre_le : (starRingEnd ℂ c₁ * c₂ * α).re ≤ ‖c₁‖ * ‖c₂‖ * ‖α‖ := by
      calc (starRingEnd ℂ c₁ * c₂ * α).re
          ≤ ‖starRingEnd ℂ c₁ * c₂ * α‖ := Complex.re_le_norm _
        _ = ‖c₁‖ * ‖c₂‖ * ‖α‖ := by simp
    have hamgm : 2 * ‖c₁‖ * ‖c₂‖ ≤ S := by
      dsimp only [S]
      nlinarith [sq_nonneg (‖c₁‖ - ‖c₂‖)]
    have hv_sq_le : ‖v‖ ^ 2 ≤ (1 + ‖α‖) * S := by
      have hmul : 2 * (‖c₁‖ * ‖c₂‖ * ‖α‖) ≤ S * ‖α‖ := by
        calc 2 * (‖c₁‖ * ‖c₂‖ * ‖α‖) = (2 * ‖c₁‖ * ‖c₂‖) * ‖α‖ := by ring
          _ ≤ S * ‖α‖ := mul_le_mul_of_nonneg_right hamgm (norm_nonneg α)
      linarith
    have hsq1 : S ^ 2 ≤ (‖v‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hS_le_vg 2
    have hsq2 : S ^ 2 ≤ ((1 + ‖α‖) * ‖g‖ ^ 2) * S := by
      calc S ^ 2 ≤ (‖v‖ * ‖g‖) ^ 2 := hsq1
        _ = ‖v‖ ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ 2
        _ ≤ ((1 + ‖α‖) * S) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right hv_sq_le (sq_nonneg ‖g‖)
        _ = ((1 + ‖α‖) * ‖g‖ ^ 2) * S := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq2) hS_pos

private theorem eval_zero_and_half_sq_le (f : PaleyWienerIcc 0 1) :
    ‖f 0‖ ^ 2 + ‖f ((1 / 2 : ℝ) : ℂ)‖ ^ 2 ≤ (1 + 2 / Real.pi) * ‖f‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : Fact (μ Set.univ < ⊤) := ⟨by simp [μ]⟩
  let φ₁ : ℝ → ℂ := fun _ ↦ 1
  let φ₂ : ℝ → ℂ := fun ξ ↦ Complex.exp (-Real.pi * Complex.I * (ξ : ℂ))
  have hφ₁_mem : MemLp φ₁ 2 μ :=
    MemLp.of_bound aestronglyMeasurable_const 1
      (Filter.Eventually.of_forall fun _ ↦ by norm_num [φ₁])
  have hφ₂_mem : MemLp φ₂ 2 μ :=
    MemLp.of_bound (by dsimp only [φ₂]; fun_prop) 1
      (Filter.Eventually.of_forall fun ξ ↦ le_of_eq (norm_exp_neg_pi_I_real_mul ξ))
  let e₁ : Lp ℂ 2 μ := hφ₁_mem.toLp φ₁
  let e₂ : Lp ℂ 2 μ := hφ₂_mem.toLp φ₂
  let g : Lp ℂ 2 μ := PaleyWienerIcc.fourierEquiv 0 1 f
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [lp_two_norm_sq]
      have hae : (fun ξ : ℝ ↦ ‖e₁ ξ‖ ^ 2) =ᵐ[μ] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [hφ₁_mem.coeFn_toLp] with ξ hξ
        rw [hξ]
        norm_num [φ₁]
      rw [integral_congr_ae hae, integral_const]
      simp [μ]
    nlinarith [norm_nonneg e₁]
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [lp_two_norm_sq]
      have hae : (fun ξ : ℝ ↦ ‖e₂ ξ‖ ^ 2) =ᵐ[μ] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [hφ₂_mem.coeFn_toLp] with ξ hξ
        rw [hξ, norm_exp_neg_pi_I_real_mul ξ]
        norm_num
      rw [integral_congr_ae hae, integral_const]
      simp [μ]
    nlinarith [norm_nonneg e₂]
  have hinner₁ : ⟪e₁, g⟫_ℂ = f 0 := by
    rw [L2.inner_def, apply_eq_intervalIntegral_zero_beta zero_lt_one f 0,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hφ₁_mem.coeFn_toLp, PaleyWienerIcc.coeFn_fourierEquiv 0 1 f] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, ← RCLike.star_def]
    simp [φ₁]
  have hinner₂ : ⟪e₂, g⟫_ℂ = f ((1 / 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, apply_eq_intervalIntegral_zero_beta zero_lt_one f ((1 / 2 : ℝ) : ℂ),
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hφ₂_mem.coeFn_toLp, PaleyWienerIcc.coeFn_fourierEquiv 0 1 f] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply]
    dsimp only [φ₂]
    rw [← Complex.exp_conj]
    have hstar : starRingEnd ℂ (-(Real.pi : ℂ) * Complex.I * (ξ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hstar, mul_comm]
  have hinner₁₂ : ‖⟪e₁, e₂⟫_ℂ‖ = 2 / Real.pi := by
    have heq : ⟪e₁, e₂⟫_ℂ = ∫ ξ in (0 : ℝ)..1, Complex.exp (-Real.pi * Complex.I * (ξ : ℂ)) := by
      rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hφ₁_mem.coeFn_toLp, hφ₂_mem.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, ← RCLike.star_def]
      simp [φ₁, φ₂]
    let F : ℝ → ℂ := fun ξ ↦
      (Complex.I / (Real.pi : ℂ)) * Complex.exp (-Real.pi * Complex.I * (ξ : ℂ))
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (-Real.pi * Complex.I * (ξ : ℂ))) ξ := by
      intro ξ _
      have hlin : HasDerivAt (fun x : ℝ ↦ -(Real.pi : ℂ) * Complex.I * (x : ℂ))
          (-(Real.pi : ℂ) * Complex.I * 1) ξ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (-(Real.pi : ℂ) * Complex.I)
      have hexp := (Complex.hasDerivAt_exp _).comp ξ hlin
      have hmul := hexp.const_mul (Complex.I / (Real.pi : ℂ))
      have hval : (Complex.I / (Real.pi : ℂ)) *
          (Complex.exp (-(Real.pi : ℂ) * Complex.I * (ξ : ℂ)) *
            (-(Real.pi : ℂ) * Complex.I * 1)) =
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        calc (Complex.I / (Real.pi : ℂ)) *
              (Complex.exp (-(Real.pi : ℂ) * Complex.I * (ξ : ℂ)) *
                (-(Real.pi : ℂ) * Complex.I * 1))
            = (-(Complex.I * Complex.I) * ((Real.pi : ℂ) / (Real.pi : ℂ))) *
                Complex.exp (-(Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by ring
          _ = Complex.exp (-(Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by
                rw [Complex.I_mul_I, div_self hpi]
                ring
      rwa [hval] at hmul
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ Complex.exp (-Real.pi * Complex.I * (ξ : ℂ)))
        volume 0 1 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (-Real.pi * Complex.I * (ξ : ℂ))).intervalIntegrable 0 1
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hF1 : Complex.exp (-(Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = -1 := by
      have harg : -(Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hF1, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hdiff : (Complex.I / (Real.pi : ℂ)) * (-1) - (Complex.I / (Real.pi : ℂ)) * 1 =
        (-2 : ℂ) * Complex.I / (Real.pi : ℂ) := by ring
    rw [hdiff, norm_div, norm_mul, Complex.norm_I, mul_one, norm_neg,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hgram := gram_two_vectors_bound e₁ e₂ g he₁_norm he₂_norm
  have hgnorm : ‖g‖ = ‖f‖ := (PaleyWienerIcc.fourierEquiv 0 1).norm_map f
  rw [hinner₁, hinner₂, hinner₁₂, hgnorm] at hgram
  exact hgram

/-- `(2⁻¹ ℤ) \ {0, 1/2}` is a `(1 - 2 / π, 2)`-sampling set for `PW_{[0, 1]}`
(Remark, lines 335–336). -/
theorem isPaleyWienerSamplingSetWith_halfInt_diff_zero_half :
    IsPaleyWienerSamplingSetWith 1
      ((Set.range (fun k : ℤ ↦ (k : ℝ) / 2)) \ {0, (1 / 2 : ℝ)}) (1 - 2 / Real.pi) 2 := by
  have htwo_lt_pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hA : 0 < 1 - 2 / Real.pi :=
    sub_pos.mpr ((div_lt_one Real.pi_pos).mpr htwo_lt_pi)
  have hAB : 1 - 2 / Real.pi ≤ 2 := by
    have hpos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
    linarith
  rw [isPaleyWienerSamplingSetWith_def]
  refine ⟨zero_lt_one, hA, hAB, fun f ↦ ?_⟩
  let f₂ : PaleyWienerIcc 0 2 := PaleyWienerIcc.castLE (le_refl 0) (by norm_num : (1 : ℝ) ≤ 2) f
  have hf₂_norm : ‖f₂‖ = ‖f‖ :=
    (PaleyWienerIcc.castLE (le_refl 0) (by norm_num : (1 : ℝ) ≤ 2)).norm_map f
  have hf₂_eval : ∀ z : ℂ, f₂ z = f z := fun z ↦ PaleyWienerIcc.castLE_apply _ _ f z
  let u : ℤ → ℝ := fun k ↦ ‖f (((k : ℝ) / 2 : ℝ) : ℂ)‖ ^ 2
  have hu_sum : HasSum u (2 * ‖f‖ ^ 2) := by
    have h1 := hasSum_sq_eval_add_div_int (by norm_num : (0 : ℝ) < 2) 0 f₂
    rw [hf₂_norm] at h1
    convert h1 using 1
    ext k
    simp [u, hf₂_eval]
  let S₀ : Finset ℤ := {0, 1}
  have hsplit := hu_sum.summable.sum_add_tsum_compl (s := S₀)
  rw [hu_sum.tsum_eq] at hsplit
  have hS₀_sum : (∑ k ∈ S₀, u k) = ‖f 0‖ ^ 2 + ‖f ((1 / 2 : ℝ) : ℂ)‖ ^ 2 := by
    dsimp only [S₀, u]
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    norm_num
  let Λ : Set ℝ := (Set.range (fun k : ℤ ↦ (k : ℝ) / 2)) \ {0, (1 / 2 : ℝ)}
  let e : {k : ℤ // k ∉ S₀} ≃ Λ :=
    { toFun := fun k ↦ ⟨(k.1 : ℝ) / 2, by
        refine ⟨⟨k.1, rfl⟩, ?_⟩
        have hne0 : k.1 ≠ 0 := fun h ↦ k.2 (by simp [S₀, h])
        have hne1 : k.1 ≠ 1 := fun h ↦ k.2 (by simp [S₀, h])
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, ?_⟩
        · intro h0
          have hk0 : (k.1 : ℝ) = 0 := by linarith
          exact hne0 (Int.cast_eq_zero.mp hk0)
        · intro h1
          have hk1 : (k.1 : ℝ) = 1 := by linarith
          exact hne1 (Int.cast_eq_one.mp hk1)⟩
      invFun := fun x ↦ ⟨x.2.1.choose, by
        have hx := x.2.1.choose_spec
        have hnot := x.2.2
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩
        · intro h0
          apply hnot
          left
          rw [← hx, h0]
          norm_num
        · intro h1
          apply hnot
          right
          rw [← hx, h1]
          norm_num⟩
      left_inv := fun k ↦ Subtype.ext (by
        have hspec := (⟨k.1, rfl⟩ : (k.1 : ℝ) / 2 ∈ Set.range (fun m : ℤ ↦ (m : ℝ) / 2)).choose_spec
        exact inv_mul_int_injective (by norm_num : (0 : ℝ) < 2) hspec)
      right_inv := fun x ↦ Subtype.ext x.2.1.choose_spec }
  have hsum_compl : Summable (fun k : {k : ℤ // k ∉ S₀} ↦ u k.1) :=
    hu_sum.summable.subtype _
  have hsum_Λ : Summable (fun x : Λ ↦ ‖f (x : ℂ)‖ ^ 2) :=
    e.summable_iff.mp hsum_compl
  have htsum_Λ : (∑' x : Λ, ‖f (x : ℂ)‖ ^ 2) = ∑' k : {k : ℤ // k ∉ S₀}, u k.1 :=
    (e.tsum_eq (fun x : Λ ↦ ‖f (x : ℂ)‖ ^ 2)).symm
  have htot : (‖f 0‖ ^ 2 + ‖f ((1 / 2 : ℝ) : ℂ)‖ ^ 2) + ∑' x : Λ, ‖f (x : ℂ)‖ ^ 2 =
      2 * ‖f‖ ^ 2 := by
    rw [← hS₀_sum, htsum_Λ]
    exact hsplit
  have h01_le := eval_zero_and_half_sq_le f
  have h01_nonneg : 0 ≤ ‖f 0‖ ^ 2 + ‖f ((1 / 2 : ℝ) : ℂ)‖ ^ 2 := by positivity
  refine ⟨hsum_Λ, ?_, ?_⟩
  · linarith
  · linarith

end Papers.arxiv_2104_01121
