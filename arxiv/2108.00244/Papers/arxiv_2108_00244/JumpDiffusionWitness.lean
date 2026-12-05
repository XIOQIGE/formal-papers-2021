module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Rozanova, Ilnar Manapov, "Mean field
   game equations with underlying jump-diffusion process", arXiv:2108.00244 (v1),
   https://arxiv.org/abs/2108.00244, DOI: https://doi.org/10.1063/5.0100745. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2108_00244.ExpectationODE
public import Papers.arxiv_2108_00244.HjbRiccati
public import Papers.arxiv_2108_00244.KffpCharacteristic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Law

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.CompoundPoisson.Support
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Non-Degenerate Jump-Diffusion Realizations for Sections 1 and 2

This module proves under standard Lean axioms that the jump-diffusion driver and affine SDE
solution predicates in `Papers.arxiv_2108_00244` are jointly inhabited on a genuine
non-degenerate object from the paper's domain (`A ≡ 1`, `B ≡ 2`, `C(t) = 4 (1 - t)`, `δ = 1`,
`λ = 1`, exponential jump density `expJumpDensity`, `T = 1`, `X₀ = 3`), realizing
`lemma1_hjb_quadratic_reduction`, `theorem1_jumpDiffusion_expectation`, and
`theorem2_expectation_ode_and_bvp`.

## Main declarations

* `Papers.arxiv_2108_00244.expJumpMeasure`,
  `Papers.arxiv_2108_00244.jumpMoment1_expJumpDensity`,
  `Papers.arxiv_2108_00244.jumpMoment2_expJumpDensity`: exponential jump probability measure on
  `ℝ` with first moment `1` and second moment `2`.
* `Papers.arxiv_2108_00244.JumpDiffusionSampleSpace`,
  `Papers.arxiv_2108_00244.jumpDiffusionMeasure`,
  `Papers.arxiv_2108_00244.canonJumpFiltration`,
  `Papers.arxiv_2108_00244.jumpDiffusionFiltration`,
  `Papers.arxiv_2108_00244.canonBrownian`, `Papers.arxiv_2108_00244.canonExpJump`,
  `Papers.arxiv_2108_00244.isJumpDiffusionDriver_canonExp`: non-degenerate filtered
  jump-diffusion driver `(W, J)` with unit jump rate `λ = 1` and exponential jump density.
* `Papers.arxiv_2108_00244.canonAffineJumpDiffusion`,
  `Papers.arxiv_2108_00244.solvesAffineJumpDiffusionSDE_canon`,
  `Papers.arxiv_2108_00244.theorem1_and_theorem2_nondegenerate_realization`: explicit solution to
  `dX_t = (2 X_t + 2) dt + dW_t + dJ_t`, `X₀ = 3` on `[0, 1]` jointly realizing
  `theorem1_jumpDiffusion_expectation`, `SatisfiesRiccatiSystem`, `SatisfiesHjbPde`, and
  `theorem2_expectation_ode_and_bvp`.

## Source correspondence

* Non-degenerate intended-domain realization of Sections 1.1 and 2.1
  (`lemma1_hjb_quadratic_reduction`, `theorem1_jumpDiffusion_expectation`,
  `theorem2_expectation_ode_and_bvp`) of Olga Rozanova and Ilnar Manapov, *"Mean field game
  equations with underlying jump-diffusion process"*, `arXiv:2108.00244v1`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2108_00244

/-! ### 1. Exponential Jump Measure and Moments -/

/-- Probability measure on `ℝ` with standard exponential jump density `expJumpDensity`. -/
noncomputable def expJumpMeasure : Measure ℝ :=
  volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z))

/-- Explicit defining formula for `expJumpMeasure`. -/
theorem expJumpMeasure_def :
    expJumpMeasure = volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z)) := rfl

/-- `expJumpMeasure` is a probability measure on `ℝ`. -/
noncomputable instance instIsProbabilityMeasureExpJumpMeasure :
    IsProbabilityMeasure expJumpMeasure := by
  rcases isJumpDensity_iff.mp example1_exp_positive_jumps.1 with ⟨_, hp_nn, hp_int, _⟩
  refine ⟨?_⟩
  rw [expJumpMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal example1_exp_positive_jumps.1.integrable
      (Filter.Eventually.of_forall hp_nn), hp_int, ENNReal.ofReal_one]

/-- First moment of `expJumpDensity` equals `1`. -/
theorem jumpMoment1_expJumpDensity : jumpMoment1 expJumpDensity = 1 := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ z * expJumpDensity z) =ᵐ[volume]
      fun z : ℝ ↦ z * expJumpDensity z := by
    filter_upwards [ae_eq_refl (fun z : ℝ ↦ z * expJumpDensity z)] with z _
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hn : ¬ (0 < z) := not_lt.mpr hz.le
      simp [expJumpDensity_def, hn, not_le.mpr hz]
    · simp
    · simp [hz]
  rw [jumpMoment1_def, ← integral_congr_ae hind, integral_indicator measurableSet_Ioi]
  have hcongr : Set.EqOn (fun z : ℝ ↦ z * expJumpDensity z)
      (fun z : ℝ ↦ Real.exp (-z) * z ^ ((2 : ℝ) - 1)) (Set.Ioi 0) := by
    intro z (hz : 0 < z)
    have hpow : z ^ ((2 : ℝ) - 1) = z := by
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h21, Real.rpow_one]
    simp only [expJumpDensity_def, hz.le, ↓reduceIte, hpow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hgam := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)
  change Real.Gamma 2 = ∫ x in Set.Ioi 0, Real.exp (-x) * x ^ ((2 : ℝ) - 1) at hgam
  have hgam2 : Real.Gamma (2 : ℝ) = Real.Gamma ((1 : ℕ) + 1) := by norm_num
  rw [← hgam, hgam2, Real.Gamma_nat_eq_factorial 1]
  norm_num

/-- Second moment of `expJumpDensity` equals `2`. -/
theorem jumpMoment2_expJumpDensity : jumpMoment2 expJumpDensity = 2 := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ z ^ 2 * expJumpDensity z) =ᵐ[volume]
      fun z : ℝ ↦ z ^ 2 * expJumpDensity z := by
    filter_upwards [ae_eq_refl (fun z : ℝ ↦ z ^ 2 * expJumpDensity z)] with z _
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hn : ¬ (0 < z) := not_lt.mpr hz.le
      simp [expJumpDensity_def, hn, not_le.mpr hz]
    · simp
    · simp [hz]
  rw [jumpMoment2_def, ← integral_congr_ae hind, integral_indicator measurableSet_Ioi]
  have hcongr : Set.EqOn (fun z : ℝ ↦ z ^ 2 * expJumpDensity z)
      (fun z : ℝ ↦ Real.exp (-z) * z ^ ((3 : ℝ) - 1)) (Set.Ioi 0) := by
    intro z (hz : 0 < z)
    have hpow : z ^ ((3 : ℝ) - 1) = z ^ 2 := by
      have h31 : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
      rw [h31, Real.rpow_natCast]
    simp only [expJumpDensity_def, hz.le, ↓reduceIte, hpow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hgam := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3)
  change Real.Gamma 3 = ∫ x in Set.Ioi 0, Real.exp (-x) * x ^ ((3 : ℝ) - 1) at hgam
  have hgam3 : Real.Gamma (3 : ℝ) = Real.Gamma ((2 : ℕ) + 1) := by norm_num
  rw [← hgam, hgam3, Real.Gamma_nat_eq_factorial 2]
  norm_num

private theorem expJumpMeasure_Iic_zero : expJumpMeasure (Set.Iic 0) = 0 := by
  rw [expJumpMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hae : (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z)) =ᵐ[volume.restrict (Set.Iic 0)]
      fun _ ↦ 0 := by
    have hIio : Set.Iio (0 : ℝ) =ᵐ[volume] Set.Iic (0 : ℝ) := Iio_ae_eq_Iic
    have hmem : ∀ᵐ z ∂volume.restrict (Set.Iic 0), z ∈ Set.Iio (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards [hIio] with z hz hle
      exact hz.mpr hle
    filter_upwards [hmem] with z (hz : z < 0)
    simp [expJumpDensity_def, not_le.mpr hz]
  rw [lintegral_congr_ae hae, lintegral_zero]

theorem isSubordinatorLevyMeasure_expJumpMeasure :
    IsSubordinatorLevyMeasure expJumpMeasure := by
  rw [isSubordinatorLevyMeasure_iff, isSpectrallyPositiveLevyMeasure_iff, isLevyMeasure_iff]
  refine ⟨⟨⟨?_, ?_⟩, expJumpMeasure_Iic_zero⟩, ?_⟩
  · exact measure_mono_null (Set.singleton_subset_iff.mpr (le_refl 0)) expJumpMeasure_Iic_zero
  · calc
      ∫⁻ x : ℝ, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂expJumpMeasure
          ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂expJumpMeasure :=
            lintegral_mono fun _ ↦ ENNReal.ofReal_le_one.mpr (min_le_right _ _)
      _ = expJumpMeasure Set.univ := lintegral_one
      _ = 1 := measure_univ
      _ < ∞ := ENNReal.one_lt_top
  · calc
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂expJumpMeasure
          ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ∂expJumpMeasure :=
            setLIntegral_mono' measurableSet_Ioo fun _ hx ↦ ENNReal.ofReal_le_one.mpr hx.2.le
      _ = expJumpMeasure (Set.Ioo 0 1) := setLIntegral_one _
      _ ≤ expJumpMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ < ∞ := ENNReal.one_lt_top

/-! ### 2. Compound Poisson Law of `prmSubordinator` and Non-Degenerate Driver -/

private theorem ae_nonneg_convolutionPower {μ : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) :
    ∀ᵐ x ∂(μ.convolutionPower n), 0 ≤ x := by
  induction n with
  | zero =>
      rw [Measure.convolutionPower_zero, ae_dirac_iff measurableSet_Ici]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        ae_map_iff measurable_add.aemeasurable measurableSet_Ici]
      filter_upwards [TauCeti.ae_of_ae_fst ih, TauCeti.ae_of_ae_snd hμ] with p hp1 hp2
      exact add_nonneg hp1 hp2

private theorem ae_nonneg_compoundPoissonMeasure {μ : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (r : ℝ≥0) :
    ∀ᵐ x ∂(TauCeti.Probability.compoundPoissonMeasure r μ), 0 ≤ x := by
  rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum, Measure.ae_sum_iff]
  intro n
  exact Measure.ae_smul_measure (ae_nonneg_convolutionPower hμ n) _

private theorem integral_bounded_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg0 : g 0 = 1)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hg_mul : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) = g x * g y) (n : ℕ) :
    ∫ x : ℝ, g x ∂(μ.convolutionPower n) = (∫ x : ℝ, g x ∂μ) ^ n := by
  induction n with
  | zero =>
      rw [Measure.convolutionPower_zero, integral_dirac, pow_zero, hg0]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        integral_map measurable_add.aemeasurable hg_cont.aestronglyMeasurable]
      have hae : (fun p : ℝ × ℝ ↦ g (p.1 + p.2)) =ᵐ[(μ.convolutionPower n).prod μ]
          fun p : ℝ × ℝ ↦ g p.1 * g p.2 := by
        filter_upwards [TauCeti.ae_of_ae_fst (ae_nonneg_convolutionPower hμ n),
          TauCeti.ae_of_ae_snd hμ] with p hp1 hp2
        exact hg_mul p.1 p.2 hp1 hp2
      rw [integral_congr_ae hae, integral_prod_mul g g, ih, pow_succ]

private theorem laplace_compoundPoissonMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (r : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℝ, Real.exp (-c * x) ∂(TauCeti.Probability.compoundPoissonMeasure r μ) =
      Real.exp (-(r : ℝ) * ∫ x : ℝ, (1 - Real.exp (-c * x)) ∂μ) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-c * max x 0)
  have hg_cont : Continuous g := by fun_prop
  have hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith [le_max_right x (0 : ℝ)]
  have hg0 : g 0 = 1 := by simp [g]
  have hg_ae : ∀ {ν : Measure ℝ}, (∀ᵐ x ∂ν, 0 ≤ x) →
      (fun x : ℝ ↦ Real.exp (-c * x)) =ᵐ[ν] g := fun hν ↦ by
    filter_upwards [hν] with x hx
    simp [g, max_eq_left hx]
  have hg_mul : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x * g y := fun x y hx hy ↦ by
    dsimp only [g]
    rw [max_eq_left (add_nonneg hx hy), max_eq_left hx, max_eq_left hy, ← Real.exp_add]
    congr 1
    ring
  have hcp_nn := ae_nonneg_compoundPoissonMeasure hμ r
  rw [integral_congr_ae (hg_ae hcp_nn)]
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  have hint_cp : Integrable g (TauCeti.Probability.compoundPoissonMeasure r μ) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  have hsum_cp := TauCeti.Probability.compoundPoissonMeasure_eq_sum r μ
  have hint_sum : Integrable g
      (Measure.sum fun n ↦ ENNReal.ofReal (w n) • μ.convolutionPower n) := by
    change Integrable g (Measure.sum fun n ↦ ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
      (Nat.factorial n : ℝ)) • μ.convolutionPower n)
    rwa [← hsum_cp]
  rw [hsum_cp]
  change (∫ x : ℝ, g x ∂(Measure.sum fun n ↦ ENNReal.ofReal (w n) • μ.convolutionPower n)) = _
  rw [integral_sum_measure hint_sum]
  set α : ℝ := ∫ x : ℝ, g x ∂μ
  have hterm : (fun n : ℕ ↦ ∫ x : ℝ, g x ∂(ENNReal.ofReal (w n) • μ.convolutionPower n)) =
      fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (((r : ℝ) * α) ^ n / (Nat.factorial n : ℝ)) := by
    ext n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn n), smul_eq_mul,
      integral_bounded_convolutionPower hg_cont hg0 hμ hg_mul n]
    dsimp only [w]
    ring
  rw [hterm, tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * α)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  have hint_gμ : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  have hα_sub : α - 1 = - ∫ x : ℝ, (1 - Real.exp (-c * x)) ∂μ := by
    have hα_eq : α = ∫ x : ℝ, Real.exp (-c * x) ∂μ := (integral_congr_ae (hg_ae hμ)).symm
    have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂μ := by simp
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-c * x)) μ :=
      hint_gμ.congr (hg_ae hμ).symm
    rw [hα_eq]
    nth_rw 1 [h1]
    rw [← integral_sub hint_exp (integrable_const 1), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  congr 1
  calc
    -(r : ℝ) + (r : ℝ) * α = (r : ℝ) * (α - 1) := by ring
    _ = -(r : ℝ) * ∫ x : ℝ, (1 - Real.exp (-c * x)) ∂μ := by rw [hα_sub]; ring

private theorem eq_of_laplace_nonneg {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : ∀ᵐ x ∂μ₁, 0 ≤ x) (h2 : ∀ᵐ x ∂μ₂, 0 ≤ x)
    (hlap : ∀ c : ℝ, 0 ≤ c → ∫ x : ℝ, Real.exp (-c * x) ∂μ₁ = ∫ x : ℝ, Real.exp (-c * x) ∂μ₂) :
    μ₁ = μ₂ := by
  have hmap_eq : μ₁.map Real.toNNReal = μ₂.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun c hc ↦ ?_
    have hm : Continuous (fun y : ℝ≥0 ↦ Real.exp (-c * (y : ℝ))) :=
      (continuous_const.mul NNReal.continuous_coe).rexp
    rw [integral_map continuous_real_toNNReal.aemeasurable hm.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.aemeasurable hm.aestronglyMeasurable]
    have hae : ∀ {ν : Measure ℝ}, (∀ᵐ x ∂ν, 0 ≤ x) →
        (fun x : ℝ ↦ Real.exp (-c * (x.toNNReal : ℝ))) =ᵐ[ν]
          fun x : ℝ ↦ Real.exp (-c * x) := fun hν ↦ by
      filter_upwards [hν] with x hx
      rw [Real.coe_toNNReal x hx]
    rw [integral_congr_ae (hae h1), integral_congr_ae (hae h2)]
    exact hlap c hc
  have hinv : ∀ {ν : Measure ℝ}, (∀ᵐ x ∂ν, 0 ≤ x) →
      (ν.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ν := fun {ν} hν ↦ by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hae : ((fun y : ℝ≥0 ↦ (y : ℝ)) ∘ Real.toNNReal) =ᵐ[ν] id := by
      filter_upwards [hν] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hae, Measure.map_id]
  calc
    μ₁ = (μ₁.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) := (hinv h1).symm
    _ = (μ₂.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) := by rw [hmap_eq]
    _ = μ₂ := hinv h2

private theorem hasLaw_prmSubordinator_expJumpMeasure {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (prmSubordinator expJumpMeasure t)
      (TauCeti.Probability.compoundPoissonMeasure t.toNNReal expJumpMeasure)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod expJumpMeasure).poissonLaw) := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_expJumpMeasure
  have hmeas : Measurable (prmSubordinator expJumpMeasure t) := hsub.1.measurable_eval ht
  have hIic_ae : ∀ᵐ x ∂expJumpMeasure, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun x (hx : ¬ 0 ≤ x) ↦ (not_le.mp hx).le) expJumpMeasure_Iic_zero
  refine ⟨hmeas.aemeasurable, eq_of_laplace_nonneg ?_
    (ae_nonneg_compoundPoissonMeasure hIic_ae t.toNNReal) fun c hc ↦ ?_⟩
  · rw [ae_map_iff hmeas.aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun ω ↦ hsub.nonneg ω ht
  · rw [integral_map hmeas.aemeasurable (by fun_prop),
      laplace_prmSubordinator isSubordinatorLevyMeasure_expJumpMeasure ht hc,
      laplace_compoundPoissonMeasure hIic_ae t.toNNReal hc, Real.coe_toNNReal t ht]
    congr 2
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hIoi_ae : ∀ᵐ x ∂expJumpMeasure, x ∈ Set.Ioi (0 : ℝ) := by
      change expJumpMeasure (Set.Ioi 0)ᶜ = 0
      rw [Set.compl_Ioi]
      exact expJumpMeasure_Iic_zero
    filter_upwards [hIoi_ae] with x hx
    rw [Set.indicator_of_mem hx]

/-- Product sample space `SingleWienerSpace × Measure (ℝ × ℝ)` supporting an independent pair of a
Brownian motion and a compound Poisson jump process. -/
abbrev JumpDiffusionSampleSpace : Type :=
  ProbabilityTheory.SingleWienerSpace × Measure (ℝ × ℝ)

/-- Canonical product probability measure on `JumpDiffusionSampleSpace`. -/
noncomputable def jumpDiffusionMeasure : Measure JumpDiffusionSampleSpace :=
  ProbabilityTheory.stdWienerInfinitePi.prod
    (((volume.restrict (Set.Ioi (0 : ℝ))).prod expJumpMeasure).poissonLaw)

/-- Explicit defining formula for `jumpDiffusionMeasure`. -/
theorem jumpDiffusionMeasure_def :
    jumpDiffusionMeasure =
      ProbabilityTheory.stdWienerInfinitePi.prod
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod expJumpMeasure).poissonLaw) := rfl

/-- `jumpDiffusionMeasure` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureJumpDiffusionMeasure :
    IsProbabilityMeasure jumpDiffusionMeasure := by
  rw [jumpDiffusionMeasure_def]
  infer_instance

/-- Canonical Brownian coordinate `W(t, (w, ω)) = gluedWienerProcess t w` on
`JumpDiffusionSampleSpace`. -/
noncomputable def canonBrownian (t : ℝ≥0) (ω : JumpDiffusionSampleSpace) : ℝ :=
  ProbabilityTheory.gluedWienerProcess t ω.1

/-- Explicit defining formula for `canonBrownian`. -/
theorem canonBrownian_def (t : ℝ≥0) (ω : JumpDiffusionSampleSpace) :
    canonBrownian t ω = ProbabilityTheory.gluedWienerProcess t ω.1 := rfl

/-- Canonical unit-rate exponential compound Poisson process
`J(t, (w, ω)) = prmSubordinator expJumpMeasure t ω` on `JumpDiffusionSampleSpace`. -/
noncomputable def canonExpJump (t : ℝ≥0) (ω : JumpDiffusionSampleSpace) : ℝ :=
  prmSubordinator expJumpMeasure (t : ℝ) ω.2

/-- Explicit defining formula for `canonExpJump`. -/
theorem canonExpJump_def (t : ℝ≥0) (ω : JumpDiffusionSampleSpace) :
    canonExpJump t ω = prmSubordinator expJumpMeasure (t : ℝ) ω.2 := rfl

/-- Natural filtration of the canonical compound Poisson jump coordinate on `Measure (ℝ × ℝ)`. -/
noncomputable def canonJumpFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure (ℝ × ℝ))) :=
  Filtration.natural (fun t : ℝ≥0 ↦ prmSubordinator expJumpMeasure (t : ℝ))
    fun t ↦
      ((isSubordinator_prmSubordinator
        isSubordinatorLevyMeasure_expJumpMeasure).1.measurable_eval
        (NNReal.coe_nonneg t)).stronglyMeasurable

/-- Joint natural filtration on `JumpDiffusionSampleSpace` generated by `canonBrownian` and
`canonExpJump`. -/
noncomputable def jumpDiffusionFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace JumpDiffusionSampleSpace) where
  seq s :=
    (ProbabilityTheory.singleWienerFiltration s).comap Prod.fst ⊔
      (canonJumpFiltration s).comap Prod.snd
  mono' _ _ hst :=
    sup_le_sup (MeasurableSpace.comap_mono (ProbabilityTheory.singleWienerFiltration.mono hst))
      (MeasurableSpace.comap_mono (canonJumpFiltration.mono hst))
  le' s :=
    sup_le
      ((MeasurableSpace.comap_mono (ProbabilityTheory.singleWienerFiltration.le s)).trans
        measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono (canonJumpFiltration.le s)).trans measurable_snd.comap_le)

private theorem indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (μ₁.prod μ₂) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have h1 : (μ₁.prod μ₂).map Prod.fst = μ₁ := Measure.fst_prod
  have h2 : (μ₁.prod μ₂).map Prod.snd = μ₂ := Measure.snd_prod
  have hid : (fun p : Ω₁ × Ω₂ ↦ (p.1, p.2)) = id := rfl
  rw [h1, h2, hid, Measure.map_id]

private theorem isPiSystem_prodRects_ms {Ω₁ Ω₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂} :
    IsPiSystem {s : Set (Ω₁ × Ω₂) |
      ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ×ˢ B} := by
  rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩

private theorem indep_comap_fst_sup_right {Ω₁ Ω₂ : Type*} {m₁ m₂ : MeasurableSpace Ω₁}
    {n₂ : MeasurableSpace Ω₂} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm₁ : m₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₁) (hn₂ : n₂ ≤ mΩ₂) (h : Indep m₁ m₂ μ₁) :
    Indep (m₁.comap Prod.fst) (m₂.comap Prod.fst ⊔ n₂.comap Prod.snd) (μ₁.prod μ₂) := by
  let S₂ : Set (Set (Ω₁ × Ω₂)) :=
    {s | ∃ A B, MeasurableSet[m₂] A ∧ MeasurableSet[n₂] B ∧ s = A ×ˢ B}
  have hle₁ : m₁.comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) :=
    (MeasurableSpace.comap_mono hm₁).trans measurable_fst.comap_le
  have hle₂ : m₂.comap Prod.fst ⊔ n₂.comap Prod.snd ≤
      (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) :=
    sup_le ((MeasurableSpace.comap_mono hm₂).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hn₂).trans measurable_snd.comap_le)
  have hgen₂ : m₂.comap Prod.fst ⊔ n₂.comap Prod.snd = MeasurableSpace.generateFrom S₂ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro s ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ⟨_, _⟩; simp⟩
    · rintro s ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ⟨_, _⟩; simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      have hprod : A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) := by ext ⟨_, _⟩; simp
      have hA' : MeasurableSet[m₂.comap Prod.fst ⊔ n₂.comap Prod.snd] (Prod.fst ⁻¹' A) :=
        (le_sup_left : m₂.comap Prod.fst ≤ m₂.comap Prod.fst ⊔ n₂.comap Prod.snd) _
          ⟨A, hA, rfl⟩
      have hB' : MeasurableSet[m₂.comap Prod.fst ⊔ n₂.comap Prod.snd] (Prod.snd ⁻¹' B) :=
        (le_sup_right : n₂.comap Prod.snd ≤ m₂.comap Prod.fst ⊔ n₂.comap Prod.snd) _
          ⟨B, hB, rfl⟩
      rw [hprod]
      exact hA'.inter hB'
  refine IndepSets.indep hle₁ hle₂
    (@MeasurableSpace.isPiSystem_measurableSet _ (m₁.comap Prod.fst)) isPiSystem_prodRects_ms
    (@MeasurableSpace.generateFrom_measurableSet _ (m₁.comap Prod.fst)).symm hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨C, hC, rfl⟩ ⟨A, B, hA, hB, rfl⟩
  have hinter : (Prod.fst ⁻¹' C) ∩ (A ×ˢ B) = (C ∩ A) ×ˢ B := by
    ext ⟨_, _⟩
    simp [and_assoc]
  have hpre : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' C = C ×ˢ (Set.univ : Set Ω₂) := by
    ext ⟨_, _⟩
    simp
  rw [hinter, hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, (@Indep_iff Ω₁ m₁ m₂ mΩ₁ μ₁).1 h C A hC hA]
  ring

private theorem indep_comap_snd_sup_left {Ω₁ Ω₂ : Type*} {n₁ : MeasurableSpace Ω₁}
    {m₁ m₂ : MeasurableSpace Ω₂} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hn₁ : n₁ ≤ mΩ₁) (hm₁ : m₁ ≤ mΩ₂) (hm₂ : m₂ ≤ mΩ₂) (h : Indep m₁ m₂ μ₂) :
    Indep (m₁.comap Prod.snd) (n₁.comap Prod.fst ⊔ m₂.comap Prod.snd) (μ₁.prod μ₂) := by
  let S₁ : Set (Set (Ω₁ × Ω₂)) :=
    {s | ∃ A B, MeasurableSet[n₁] A ∧ MeasurableSet[m₂] B ∧ s = A ×ˢ B}
  have hle₁ : m₁.comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) :=
    (MeasurableSpace.comap_mono hm₁).trans measurable_snd.comap_le
  have hle₂ : n₁.comap Prod.fst ⊔ m₂.comap Prod.snd ≤
      (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) :=
    sup_le ((MeasurableSpace.comap_mono hn₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hm₂).trans measurable_snd.comap_le)
  have hgen₂ : n₁.comap Prod.fst ⊔ m₂.comap Prod.snd = MeasurableSpace.generateFrom S₁ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro s ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ⟨_, _⟩; simp⟩
    · rintro s ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ⟨_, _⟩; simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      have hprod : A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) := by ext ⟨_, _⟩; simp
      have hA' : MeasurableSet[n₁.comap Prod.fst ⊔ m₂.comap Prod.snd] (Prod.fst ⁻¹' A) :=
        (le_sup_left : n₁.comap Prod.fst ≤ n₁.comap Prod.fst ⊔ m₂.comap Prod.snd) _
          ⟨A, hA, rfl⟩
      have hB' : MeasurableSet[n₁.comap Prod.fst ⊔ m₂.comap Prod.snd] (Prod.snd ⁻¹' B) :=
        (le_sup_right : m₂.comap Prod.snd ≤ n₁.comap Prod.fst ⊔ m₂.comap Prod.snd) _
          ⟨B, hB, rfl⟩
      rw [hprod]
      exact hA'.inter hB'
  refine IndepSets.indep hle₁ hle₂
    (@MeasurableSpace.isPiSystem_measurableSet _ (m₁.comap Prod.snd)) isPiSystem_prodRects_ms
    (@MeasurableSpace.generateFrom_measurableSet _ (m₁.comap Prod.snd)).symm hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨C, hC, rfl⟩ ⟨A, B, hA, hB, rfl⟩
  have hinter : (Prod.snd ⁻¹' C) ∩ (A ×ˢ B) = A ×ˢ (C ∩ B) := by
    ext ⟨_, _⟩
    simp [and_left_comm]
  have hpre : (Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' C = (Set.univ : Set Ω₁) ×ˢ C := by
    ext ⟨_, _⟩
    simp
  rw [hinter, hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, (@Indep_iff Ω₂ m₁ m₂ mΩ₂ μ₂).1 h C B hC hB, mul_left_comm]

/-- Non-degenerate jump-diffusion driver witness: `(canonBrownian, canonExpJump)` is an
`IsJumpDiffusionDriver` with unit jump intensity `lam = 1` and jump density `expJumpDensity`. -/
theorem isJumpDiffusionDriver_canonExp :
    IsJumpDiffusionDriver jumpDiffusionFiltration canonBrownian canonExpJump
      jumpDiffusionMeasure 1 expJumpDensity := by
  let P_W := ProbabilityTheory.stdWienerInfinitePi
  let P_Q := ((volume.restrict (Set.Ioi (0 : ℝ))).prod expJumpMeasure).poissonLaw
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_expJumpMeasure
  have hW_adapt : Adapted jumpDiffusionFiltration canonBrownian := fun t ↦ by
    have hm : Measurable[(ProbabilityTheory.singleWienerFiltration t).comap Prod.fst]
        (canonBrownian t) :=
      (ProbabilityTheory.isFilteredPreBrownianReal_singleGluedWiener.adapted t).comp
        (comap_measurable Prod.fst)
    exact hm.mono le_sup_left le_rfl
  have hW_zero : ∀ᵐ ω ∂jumpDiffusionMeasure, canonBrownian 0 ω = 0 :=
    Filter.Eventually.of_forall fun ω ↦ ProbabilityTheory.gluedWienerProcess_zero ω.1
  have hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (canonBrownian t - canonBrownian s) inferInstance)
        (jumpDiffusionFiltration s) jumpDiffusionMeasure := by
    intro s t hst
    have hsubW := ProbabilityTheory.isFilteredPreBrownianReal_singleGluedWiener.indep_sub hst
    have hm1 : MeasurableSpace.comap
        (ProbabilityTheory.gluedWienerProcess t - ProbabilityTheory.gluedWienerProcess s)
        inferInstance ≤
        (inferInstance : MeasurableSpace ProbabilityTheory.SingleWienerSpace) :=
      ((ProbabilityTheory.measurable_gluedWienerProcess t).sub
        (ProbabilityTheory.measurable_gluedWienerProcess s)).comap_le
    have hsup := indep_comap_fst_sup_right
      (μ₁ := P_W) (μ₂ := P_Q) hm1 (ProbabilityTheory.singleWienerFiltration.le s)
      (canonJumpFiltration.le s) hsubW
    have hcomap_eq :
        (MeasurableSpace.comap (ProbabilityTheory.gluedWienerProcess t -
          ProbabilityTheory.gluedWienerProcess s) inferInstance).comap Prod.fst =
        MeasurableSpace.comap (canonBrownian t - canonBrownian s) inferInstance := by
      rw [MeasurableSpace.comap_comp]
      rfl
    rwa [hcomap_eq] at hsup
  have hW_law : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw (canonBrownian t - canonBrownian s) (gaussianReal 0 (t - s)) jumpDiffusionMeasure := by
    intro s t hst
    have hlawW :=
      ProbabilityTheory.isFilteredPreBrownianReal_singleGluedWiener.toIsPreBrownianReal
        |>.hasLaw_sub_of_le hst
    have hcomp : (canonBrownian t - canonBrownian s) =
        (ProbabilityTheory.gluedWienerProcess t - ProbabilityTheory.gluedWienerProcess s) ∘
          Prod.fst := rfl
    rw [hcomp]
    exact hlawW.comp (measurePreserving_fst (μ := P_W) (ν := P_Q)).hasLaw
  have hW_filt : TauCeti.Probability.IsFilteredPreBrownianReal
      jumpDiffusionFiltration canonBrownian jumpDiffusionMeasure :=
    hW_adapt.isFilteredPreBrownianReal hW_zero hW_law hW_indep
  refine ⟨hW_filt, ?_, ?_, ?_, ?_⟩
  · intro t
    have hstr : StronglyMeasurable[canonJumpFiltration t]
        (prmSubordinator expJumpMeasure (t : ℝ)) :=
      Filtration.stronglyAdapted_natural
        (u := fun u : ℝ≥0 ↦ prmSubordinator expJumpMeasure (u : ℝ))
        (hum := fun u ↦
          (hsub.1.measurable_eval (NNReal.coe_nonneg u)).stronglyMeasurable) t
    have hm : Measurable[(canonJumpFiltration t).comap Prod.snd] (canonExpJump t) :=
      hstr.measurable.comp (comap_measurable Prod.snd)
    exact hm.mono le_sup_right le_rfl
  · exact Filter.Eventually.of_forall fun ω ↦ hsub.1.zero_apply ω.2
  · intro s t hst
    let Y : ℝ≥0 → Measure (ℝ × ℝ) → ℝ := fun u ω ↦ prmSubordinator expJumpMeasure (u : ℝ) ω
    have hY_meas : ∀ u : ℝ≥0, Measurable (Y u) := fun u ↦
      hsub.1.measurable_eval (NNReal.coe_nonneg u)
    have hY_indep_proc : IndepFun (fun ω (u : Set.Ici s) ↦ Y u ω - Y s ω)
        (fun ω (u : Set.Iic s) ↦ Y u ω) P_Q :=
      hsub.1.hasIndepIncrements.indepFun_future_past hY_meas
        (Filter.Eventually.of_forall hsub.1.zero_apply) s
    have hY_indep : Indep
        (MeasurableSpace.comap (fun ω ↦ Y t ω - Y s ω) inferInstance)
        (canonJumpFiltration s) P_Q := by
      have hcomp := hY_indep_proc.comp (measurable_pi_apply ⟨t, hst⟩) measurable_id
      rw [IndepFun_iff_Indep] at hcomp
      have hnat : canonJumpFiltration s =
          MeasurableSpace.comap (id ∘ fun ω (u : Set.Iic s) ↦ Y u ω) MeasurableSpace.pi := by
        dsimp only [canonJumpFiltration]
        rw [Function.id_comp]
        exact Filtration.natural_eq_comap
          (u := fun u : ℝ≥0 ↦ prmSubordinator expJumpMeasure (u : ℝ))
          (hum := fun u ↦ (hY_meas u).stronglyMeasurable) s
      rwa [← hnat] at hcomp
    have hm1 : MeasurableSpace.comap (fun ω ↦ Y t ω - Y s ω) inferInstance ≤
        (inferInstance : MeasurableSpace (Measure (ℝ × ℝ))) :=
      ((hY_meas t).sub (hY_meas s)).comap_le
    have hsup := indep_comap_snd_sup_left
      (μ₁ := P_W) (μ₂ := P_Q) (ProbabilityTheory.singleWienerFiltration.le s) hm1
      (canonJumpFiltration.le s) hY_indep
    have hcomap_eq :
        (MeasurableSpace.comap (fun ω ↦ Y t ω - Y s ω) inferInstance).comap Prod.snd =
        MeasurableSpace.comap (fun ω ↦ canonExpJump t ω - canonExpJump s ω) inferInstance := by
      rw [MeasurableSpace.comap_comp]
      rfl
    rwa [hcomap_eq] at hsup
  · intro s t hst
    have hid : IdentDistrib (fun ω ↦ prmSubordinator expJumpMeasure (t : ℝ) ω -
        prmSubordinator expJumpMeasure (s : ℝ) ω)
        (prmSubordinator expJumpMeasure ((t - s : ℝ≥0) : ℝ)) P_Q P_Q := by
      simpa [NNReal.coe_sub hst] using
        hsub.1.identDistrib_sub (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hst)
    have hlaw_diff : HasLaw (fun ω ↦ prmSubordinator expJumpMeasure (t : ℝ) ω -
        prmSubordinator expJumpMeasure (s : ℝ) ω)
        (TauCeti.Probability.compoundPoissonMeasure
          ((1 * ((t - s : ℝ≥0) : ℝ)).toNNReal) expJumpMeasure) P_Q := by
      have hbase := hasLaw_prmSubordinator_expJumpMeasure (NNReal.coe_nonneg (t - s))
      have hrw : ((1 * ((t - s : ℝ≥0) : ℝ)).toNNReal) = ((t - s : ℝ≥0) : ℝ).toNNReal := by
        simp
      rw [hrw]
      exact hid.symm.hasLaw hbase
    have hcomp : (fun ω : JumpDiffusionSampleSpace ↦ canonExpJump t ω - canonExpJump s ω) =
        (fun ω ↦ prmSubordinator expJumpMeasure (t : ℝ) ω -
          prmSubordinator expJumpMeasure (s : ℝ) ω) ∘ Prod.snd := rfl
    rw [hcomp, ← expJumpMeasure_def]
    exact hlaw_diff.comp (measurePreserving_snd (μ := P_W) (ν := P_Q)).hasLaw

/-! ### 3. Non-Degenerate Affine Jump-Diffusion SDE Solution (`A ≡ 1, B ≡ 2, δ = 1, λ = 1`) -/

/-- Explicit pathwise variation-of-constants solution `X t ω` to the affine jump-diffusion SDE
`dX_t = (2 * 1 * X_t + 2) dt + 1 * dW_t + dJ_t` with `X₀ = 3`. -/
noncomputable def canonAffineJumpDiffusion (t : ℝ≥0) (ω : JumpDiffusionSampleSpace) : ℝ :=
  3 * Real.exp (2 * (t : ℝ)) + (Real.exp (2 * (t : ℝ)) - 1) +
    (canonBrownian t ω + 2 * ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (2 * ((t : ℝ) - s)) * canonBrownian s.toNNReal ω) +
    (canonExpJump t ω + 2 * ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (2 * ((t : ℝ) - s)) * canonExpJump s.toNNReal ω)

/-- Explicit defining formula for `canonAffineJumpDiffusion`. -/
theorem canonAffineJumpDiffusion_def (t : ℝ≥0) (ω : JumpDiffusionSampleSpace) :
    canonAffineJumpDiffusion t ω =
      3 * Real.exp (2 * (t : ℝ)) + (Real.exp (2 * (t : ℝ)) - 1) +
        (canonBrownian t ω + 2 * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (2 * ((t : ℝ) - s)) * canonBrownian s.toNNReal ω) +
        (canonExpJump t ω + 2 * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (2 * ((t : ℝ) - s)) * canonExpJump s.toNNReal ω) := rfl

private theorem intervalIntegral_two_mul_exp_sub {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) :
    (∫ s in (0 : ℝ)..t, 2 * (f s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u)) =
      2 * ∫ u in (0 : ℝ)..t, Real.exp (2 * (t - u)) * f u := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 t ∧ p.2 ∈ Set.Ioc 0 p.1}
  let g : ℝ × ℝ → ℝ := fun p ↦ 4 * Real.exp (2 * (p.1 - p.2)) * f p.2
  have hS_meas : MeasurableSet S :=
    (measurable_fst measurableSet_Ioc).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have hf_on : IntegrableOn f (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf
  have hg_meas : AEStronglyMeasurable g (μ.prod μ) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        4 * Real.exp (2 * (p.1 - p.2))).aestronglyMeasurable.mul
      hf_on.aestronglyMeasurable.comp_snd)
  have hg_int : Integrable (S.indicator g) (μ.prod μ) := by
    refine ((hf_on.abs.const_mul (4 * Real.exp (2 * t))).comp_snd (μ := μ)).mono'
      (hg_meas.indicator hS_meas) ?_
    filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioc),
      TauCeti.ae_of_ae_snd (ae_restrict_mem measurableSet_Ioc)] with p _ _
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      dsimp only [g]
      have hexp : Real.exp (2 * (p.1 - p.2)) ≤ Real.exp (2 * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hp.1.2, hp.2.1])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) (abs_nonneg (f p.2))
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (by positivity) (abs_nonneg (f p.2))
  have hswap := MeasureTheory.integral_integral_swap (f := fun s u ↦ S.indicator g (s, u)) hg_int
  have hLHS : (∫ s : ℝ, ∫ u : ℝ, S.indicator g (s, u) ∂μ ∂μ) =
      ∫ s in (0 : ℝ)..t, 2 * (2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hind : (fun u : ℝ ↦ S.indicator g (s, u)) =
        (Set.Ioc (0 : ℝ) s).indicator (fun u ↦ 4 * Real.exp (2 * (s - u)) * f u) := by
      ext u
      by_cases hu : u ∈ Set.Ioc (0 : ℝ) s
      · have hmem : (s, u) ∈ S := ⟨hs, hu⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu]
      · have hnmem : (s, u) ∉ S := fun h ↦ hu h.2
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hu]
    have hμ_sub : μ.restrict (Set.Ioc 0 s) = volume.restrict (Set.Ioc 0 s) := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hs.2)]
    rw [hind, integral_indicator measurableSet_Ioc, hμ_sub,
      ← intervalIntegral.integral_of_le hs.1.le, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have hRHS : (∫ u : ℝ, ∫ s : ℝ, S.indicator g (s, u) ∂μ ∂μ) =
      (2 * ∫ u in (0 : ℝ)..t, Real.exp (2 * (t - u)) * f u) - ∫ u in (0 : ℝ)..t, 2 * f u := by
    have hinner : (fun u : ℝ ↦ ∫ s : ℝ, S.indicator g (s, u) ∂μ) =ᵐ[μ]
        fun u : ℝ ↦ 2 * Real.exp (2 * (t - u)) * f u - 2 * f u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hind : (fun s : ℝ ↦ S.indicator g (s, u)) =ᵐ[μ]
          (Set.Ioc u t).indicator (fun s ↦ 4 * Real.exp (2 * (s - u)) * f u) := by
        have hae_ne : ∀ᵐ s ∂μ, s ≠ u :=
          ae_restrict_of_ae (by
            rw [ae_iff]
            have hsub_u : {s : ℝ | ¬ s ≠ u} = {u} := by ext s; simp
            rw [hsub_u]
            exact measure_singleton u)
        filter_upwards [hae_ne] with s hs_ne
        by_cases hs : s ∈ Set.Ioc u t
        · have hmem : (s, u) ∈ S := ⟨⟨hu.1.trans hs.1, hs.2⟩, ⟨hu.1, hs.1.le⟩⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
        · have hnmem : (s, u) ∉ S := fun h ↦
            hs ⟨lt_of_le_of_ne h.2.2 hs_ne.symm, h.1.2⟩
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hs]
      have hμ_sub : μ.restrict (Set.Ioc u t) = volume.restrict (Set.Ioc u t) := by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left hu.1.le)]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc, hμ_sub,
        ← intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_mul_const]
      have hderiv : ∀ s ∈ Set.uIcc u t,
          HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (2 * (x - u)))
            (4 * Real.exp (2 * (s - u))) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (x - u)) 2 s := by
          simpa using ((hasDerivAt_id s).sub_const u).const_mul 2
        refine (hlin.exp.const_mul 2).congr_deriv ?_
        ring
      have hint_exp : IntervalIntegrable (fun s : ℝ ↦ 4 * Real.exp (2 * (s - u))) volume u t :=
        (by fun_prop : Continuous fun s : ℝ ↦ 4 * Real.exp (2 * (s - u))).intervalIntegrable u t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      ring
    rw [integral_congr_ae hinner, ← intervalIntegral.integral_of_le ht]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ 2 * Real.exp (2 * (t - u)) * f u) volume 0 t :=
      hf.continuousOn_mul (Continuous.continuousOn
        (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.exp (2 * (t - u))))
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ 2 * f u) volume 0 t := hf.const_mul 2
    rw [intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
    refine congrArg (· - ∫ u in (0 : ℝ)..t, 2 * f u) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    ring
  have hsum : (∫ s in (0 : ℝ)..t, 2 * (f s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u)) =
      (∫ s in (0 : ℝ)..t, 2 * f s) +
        ∫ s in (0 : ℝ)..t, 2 * (2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u) := by
    have h2 : IntervalIntegrable
        (fun s : ℝ ↦ 2 * (2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u)) volume 0 t := by
      have heq : (fun s : ℝ ↦ 2 * (2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u)) =
          fun s : ℝ ↦ 4 * Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, Real.exp (-2 * u) * f u := by
        ext s
        have hcongr : (∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u) =
            Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, Real.exp (-2 * u) * f u := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show 2 * (s - u) = 2 * s + -2 * u by ring, Real.exp_add, mul_assoc]
        rw [hcongr]
        ring
      rw [heq]
      have hf_int' : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-2 * u) * f u) volume 0 t :=
        hf.continuousOn_mul (Continuous.continuousOn
          (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-2 * u)))
      have hf_on' : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * u) * f u)
          (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le ht]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hf_int'
      exact ((by fun_prop : Continuous fun s : ℝ ↦ 4 * Real.exp (2 * s)).intervalIntegrable
        0 t).mul_continuousOn (intervalIntegral.continuousOn_primitive_interval hf_on')
    have hsplit : (fun s : ℝ ↦ 2 * (f s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u)) =
        fun s : ℝ ↦ 2 * f s + 2 * (2 * ∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * f u) := by
      ext s
      ring
    rw [hsplit, intervalIntegral.integral_add (hf.const_mul 2) h2]
  rw [hsum, ← hLHS, hswap, hRHS]
  ring

private theorem measurable_uncurry_of_continuous_left {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → Ω → ℝ} (hf_cont : ∀ ω, Continuous (f · ω)) (hf_meas : ∀ t, Measurable (f t)) :
    Measurable (fun q : ℝ × Ω ↦ f q.1 q.2) := by
  let g : ℕ → ℝ × Ω → ℝ := fun n q ↦
    f (((Int.floor (q.1 * ((n + 1 : ℕ) : ℝ)) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ)) q.2
  have hg_meas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    refine measurable_of_Iic fun y ↦ ?_
    have hset : g n ⁻¹' Set.Iic y =
        ⋃ k : ℤ, ({t : ℝ | Int.floor (t * ((n + 1 : ℕ) : ℝ)) = k} ×ˢ
          {ω : Ω | f ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) ω ≤ y}) := by
      ext ⟨t, ω⟩
      simp [g]
    rw [hset]
    refine MeasurableSet.iUnion fun k ↦ ?_
    exact (((Int.measurable_floor (R := ℝ)).comp (measurable_id.mul measurable_const))
      (measurableSet_singleton k)).prod ((hf_meas _) measurableSet_Iic)
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
  refine (hf_cont ω).continuousAt.tendsto.comp ?_
  have ht_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((Int.floor (t * ((n + 1 : ℕ) : ℝ)) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds t) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds
      (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
    · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hn]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast, sub_mul, inv_mul_cancel₀ (by positivity)]
      linarith [Int.lt_floor_add_one (t * ((n : ℝ) + 1))]
    · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hn]
      exact Int.floor_le _
  exact ht_lim

private theorem integrableOn_intervalIntegral_kernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → Ω → ℝ}
    (hf_meas : Measurable (fun q : ℝ × Ω ↦ f q.1 q.2))
    (hf_int : ∀ ω : Ω, ∀ t : ℝ, IntervalIntegrable (f · ω) volume 0 t)
    (hf_prod : IntegrableOn (fun q : ℝ × Ω ↦ f q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod P)) :
    IntegrableOn
      (fun q : ℝ × Ω ↦ ∫ s in (0 : ℝ)..q.1.toNNReal, Real.exp (2 * ((q.1.toNNReal : ℝ) - s)) *
        f s q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod P) := by
  let I : ℝ → Ω → ℝ := fun t ω ↦
    ∫ s in (0 : ℝ)..(max t 0), Real.exp (2 * (max t 0 - s)) * f s ω
  have hI_eq : ∀ q : ℝ × Ω,
      (∫ s in (0 : ℝ)..q.1.toNNReal, Real.exp (2 * ((q.1.toNNReal : ℝ) - s)) * f s q.2) =
        I q.1 q.2 := fun q ↦ by
    simp [I, Real.coe_toNNReal']
  have hI_cont : ∀ ω : Ω, Continuous (I · ω) := by
    intro ω
    have heq : (I · ω) = fun t : ℝ ↦
        Real.exp (2 * max t 0) * ∫ s in (0 : ℝ)..(max t 0), Real.exp (-2 * s) * f s ω := by
      ext t
      dsimp only [I]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show 2 * (max t 0 - s) = 2 * max t 0 + -2 * s by ring, Real.exp_add, mul_assoc]
    rw [heq]
    refine (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (2 * max t 0)).mul ?_
    exact (intervalIntegral.continuous_primitive (a := 0) fun a b ↦
      ((hf_int ω a).symm.trans (hf_int ω b)).continuousOn_mul (Continuous.continuousOn
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-2 * s)))).comp
      ((continuous_id (X := ℝ)).max continuous_const)
  have hI_meas : ∀ t : ℝ, Measurable (I t) := by
    intro t
    have heq : I t = fun ω : Ω ↦ ∫ s : ℝ,
        (Set.Ioc (0 : ℝ) (max t 0)).indicator
          (fun s' ↦ Real.exp (2 * (max t 0 - s')) * f s' ω) s := by
      ext ω
      dsimp only [I]
      rw [intervalIntegral.integral_of_le (le_max_right t 0), integral_indicator measurableSet_Ioc]
    rw [heq]
    have hm : Measurable (fun q : ℝ × Ω ↦
        (Set.Ioc (0 : ℝ) (max t 0)).indicator
          (fun s' ↦ Real.exp (2 * (max t 0 - s')) * f s' q.2) q.1) := by
      have hker : Measurable (fun q : ℝ × Ω ↦ Real.exp (2 * (max t 0 - q.1)) * f q.1 q.2) :=
        ((by fun_prop : Continuous fun s : ℝ ↦
            Real.exp (2 * (max t 0 - s))).measurable.comp measurable_fst).mul hf_meas
      have hset : MeasurableSet (Set.Ioc (0 : ℝ) (max t 0) ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have hind : (fun q : ℝ × Ω ↦
          (Set.Ioc (0 : ℝ) (max t 0)).indicator
            (fun s' ↦ Real.exp (2 * (max t 0 - s')) * f s' q.2) q.1) =
          (Set.Ioc (0 : ℝ) (max t 0) ×ˢ (Set.univ : Set Ω)).indicator
            (fun q : ℝ × Ω ↦ Real.exp (2 * (max t 0 - q.1)) * f q.1 q.2) := by
        ext ⟨s, ω⟩
        by_cases hs : s ∈ Set.Ioc (0 : ℝ) (max t 0)
        · simp [hs]
        · simp [hs]
      rw [hind]
      exact hker.indicator hset
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  have hI_joint : Measurable (fun q : ℝ × Ω ↦ I q.1 q.2) :=
    measurable_uncurry_of_continuous_left hI_cont hI_meas
  let M : Ω → ℝ := fun ω ↦ Real.exp 2 * ∫ s in Set.Ioc (0 : ℝ) 1, ‖f s ω‖
  have hf_on_Ioc : Integrable (fun q : ℝ × Ω ↦ f q.1 q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hf_prod
    exact hf_prod.mono_measure
      (Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) le_rfl)
  have hM_int : Integrable M P := by
    have hnorm := hf_on_Ioc.norm.swap.integral_prod_left
    exact hnorm.const_mul (Real.exp 2)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ((hM_int.comp_snd (μ := volume.restrict (Set.Icc (0 : ℝ) 1))).mono'
    hI_joint.aestronglyMeasurable ?_).congr (Filter.Eventually.of_forall fun q ↦ (hI_eq q).symm)
  filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Icc)] with q hq
  have ht : q.1 ∈ Set.Icc (0 : ℝ) 1 := hq
  have hmax : max q.1 0 = q.1 := max_eq_left ht.1
  dsimp only [I, M, Function.comp_apply]
  rw [hmax, intervalIntegral.integral_of_le ht.1]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hsub : Set.EqOn (fun s : ℝ ↦ ‖Real.exp (2 * (q.1 - s)) * f s q.2‖)
      (fun s : ℝ ↦ Real.exp (2 * (q.1 - s)) * ‖f s q.2‖) (Set.Ioc 0 q.1) := fun s _ ↦ by
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [setIntegral_congr_fun measurableSet_Ioc hsub]
  have hmono : (∫ s in Set.Ioc 0 q.1, Real.exp (2 * (q.1 - s)) * ‖f s q.2‖) ≤
      ∫ s in Set.Ioc 0 q.1, Real.exp 2 * ‖f s q.2‖ := by
    have hint1 : IntegrableOn (fun s : ℝ ↦ Real.exp (2 * (q.1 - s)) * ‖f s q.2‖)
        (Set.Ioc 0 q.1) volume :=
      ((hf_int q.2 q.1).norm.continuousOn_mul (Continuous.continuousOn
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (2 * (q.1 - s))))).1
    have hint2 : IntegrableOn (fun s : ℝ ↦ Real.exp 2 * ‖f s q.2‖) (Set.Ioc 0 q.1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hf_int q.2 q.1).norm).const_mul _
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hs.1, ht.2])) (norm_nonneg _)
  have hint_full : IntegrableOn (fun s : ℝ ↦ ‖f s q.2‖) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hf_int q.2 1).norm
  have hsub_set : (∫ s in Set.Ioc 0 q.1, ‖f s q.2‖) ≤ ∫ s in Set.Ioc 0 1, ‖f s q.2‖ :=
    setIntegral_mono_set hint_full (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Set.Ioc_subset_Ioc_right ht.2).eventuallySubset
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hsub_set (Real.exp_pos 2).le)

/-- Non-degenerate affine jump-diffusion SDE witness: `canonAffineJumpDiffusion` solves the SDE
`dX_t = (2 * 1 * X_t + 2) dt + 1 * dW_t + dJ_t` on `[0, 1]` with `X₀ = 3`. -/
theorem solvesAffineJumpDiffusionSDE_canon :
    SolvesAffineJumpDiffusionSDE canonBrownian canonExpJump jumpDiffusionMeasure 1
      (fun _ ↦ 1) (fun _ ↦ 2) 1 (fun _ ↦ 3) canonAffineJumpDiffusion := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_expJumpMeasure
  have hdriver := isJumpDiffusionDriver_canonExp
  have hW_int : ∀ ω : JumpDiffusionSampleSpace, ∀ t : ℝ,
      IntervalIntegrable (fun s : ℝ ↦ canonBrownian s.toNNReal ω) volume 0 t := fun ω t ↦
    ((ProbabilityTheory.continuous_gluedWienerProcess ω.1).comp
      continuous_real_toNNReal).intervalIntegrable 0 t
  have hJ_int : ∀ ω : JumpDiffusionSampleSpace, ∀ t : ℝ,
      IntervalIntegrable (fun s : ℝ ↦ canonExpJump s.toNNReal ω) volume 0 t := by
    intro ω t
    refine MonotoneOn.intervalIntegrable fun a _ b _ hab ↦ ?_
    exact hsub.monotoneOn ω.2 (Real.coe_toNNReal' a ▸ le_max_right a 0)
      (Real.coe_toNNReal' b ▸ le_max_right b 0) (Real.toNNReal_mono hab)
  have hW_joint : Measurable (fun q : ℝ × JumpDiffusionSampleSpace ↦
      canonBrownian q.1.toNNReal q.2) :=
    measurable_uncurry_of_continuous_left
      (fun (ω : JumpDiffusionSampleSpace) ↦
        (ProbabilityTheory.continuous_gluedWienerProcess ω.1).comp continuous_real_toNNReal)
      (fun t ↦ (ProbabilityTheory.measurable_gluedWienerProcess t.toNNReal).comp measurable_fst)
  have hJ_joint : Measurable (fun q : ℝ × JumpDiffusionSampleSpace ↦
      canonExpJump q.1.toNNReal q.2) := by
    have heq : (fun q : ℝ × JumpDiffusionSampleSpace ↦ canonExpJump q.1.toNNReal q.2) =
        (fun p : Measure (ℝ × ℝ) × ℝ ↦ prmSubordinator expJumpMeasure (max p.2 0) p.1) ∘
          fun q : ℝ × JumpDiffusionSampleSpace ↦ (q.2.2, q.1) := by
      ext q
      simp [canonExpJump_def, Real.coe_toNNReal']
    rw [heq]
    exact hsub.1.measurable_uncurry.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have hW_prod : IntegrableOn (fun q : ℝ × JumpDiffusionSampleSpace ↦
      canonBrownian q.1.toNNReal q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
      (volume.prod jumpDiffusionMeasure) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
      integrable_prod_iff hW_joint.aestronglyMeasurable]
    have hW_t : ∀ t : ℝ, Integrable (canonBrownian t.toNNReal) jumpDiffusionMeasure ∧
        ∫ ω, ‖canonBrownian t.toNNReal ω‖ ∂jumpDiffusionMeasure ≤
          2 * Real.exp ((t.toNNReal : ℝ) / 2) := by
      intro t
      have hlaw : HasLaw (canonBrownian t.toNNReal) (gaussianReal 0 t.toNNReal)
          jumpDiffusionMeasure := by
        have hsub0 := hdriver.brownian.toIsPreBrownianReal.hasLaw_sub_of_le
          (zero_le : (0 : ℝ≥0) ≤ t.toNNReal)
        rw [tsub_zero] at hsub0
        refine hsub0.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        change canonBrownian t.toNNReal ω = canonBrownian t.toNNReal ω - canonBrownian 0 ω
        simp only [canonBrownian_def, ProbabilityTheory.gluedWienerProcess_zero, sub_zero]
      have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 t.toNNReal) := by
        refine ((integrable_exp_mul_gaussianReal 1).add
          (integrable_exp_mul_gaussianReal (-1))).mono' (by fun_prop) ?_
        filter_upwards with x
        dsimp only [Pi.add_apply, id_eq]
        rw [Real.norm_eq_abs, one_mul, neg_one_mul]
        exact abs_le.mpr
          ⟨by linarith [Real.add_one_le_exp (-x), (Real.exp_pos x).le, (Real.exp_pos (-x)).le],
           by linarith [Real.add_one_le_exp x, (Real.exp_pos x).le, (Real.exp_pos (-x)).le]⟩
      have hint_W : Integrable (canonBrownian t.toNNReal) jumpDiffusionMeasure :=
        hlaw.integrable hint_id
      refine ⟨hint_W, ?_⟩
      rw [show (fun ω ↦ ‖canonBrownian t.toNNReal ω‖) = norm ∘ canonBrownian t.toNNReal from rfl,
        hlaw.integral_comp continuous_norm.aestronglyMeasurable]
      have hle : ∫ x : ℝ, ‖x‖ ∂(gaussianReal 0 t.toNNReal) ≤
          ∫ x : ℝ, (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 t.toNNReal) := by
        refine integral_mono hint_id.norm
          ((integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1)))
          fun x ↦ ?_
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, one_mul, neg_one_mul]
        exact abs_le.mpr
          ⟨by linarith [Real.add_one_le_exp (-x), (Real.exp_pos x).le, (Real.exp_pos (-x)).le],
           by linarith [Real.add_one_le_exp x, (Real.exp_pos x).le, (Real.exp_pos (-x)).le]⟩
      rw [integral_add (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))]
        at hle
      have hmgf1 : ∫ x : ℝ, Real.exp (1 * x) ∂(gaussianReal 0 t.toNNReal) =
          Real.exp ((t.toNNReal : ℝ) / 2) := by
        have h := congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := t.toNNReal)) 1
        dsimp only [mgf] at h
        simpa using h
      have hmgfm1 : ∫ x : ℝ, Real.exp ((-1) * x) ∂(gaussianReal 0 t.toNNReal) =
          Real.exp ((t.toNNReal : ℝ) / 2) := by
        have h := congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := t.toNNReal)) (-1)
        dsimp only [mgf] at h
        simpa using h
      linarith
    refine ⟨Filter.Eventually.of_forall fun t ↦ (hW_t t).1, ?_⟩
    have hm_int :
        Measurable (fun t : ℝ ↦ ∫ ω, ‖canonBrownian t.toNNReal ω‖ ∂jumpDiffusionMeasure) :=
      hW_joint.norm.stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound hm_int.aestronglyMeasurable (2 * Real.exp 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t (ht : t ∈ Set.Icc (0 : ℝ) 1)
    have hnn : 0 ≤ ∫ ω, ‖canonBrownian t.toNNReal ω‖ ∂jumpDiffusionMeasure :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hle_exp : Real.exp ((t.toNNReal : ℝ) / 2) ≤ Real.exp 1 := by
      rw [Real.coe_toNNReal t ht.1]
      exact Real.exp_le_exp.mpr (by linarith [ht.2])
    linarith [(hW_t t).2]
  have hJ1_int : Integrable (canonExpJump 1) jumpDiffusionMeasure := by
    have hlaw : HasLaw (fun ω ↦ canonExpJump 1 ω - canonExpJump 0 ω)
        (TauCeti.Probability.compoundPoissonMeasure ((1 * ((1 - 0 : ℝ≥0) : ℝ)).toNNReal)
          (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z))))
        jumpDiffusionMeasure := hdriver.jump_hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ 1)
    have hlaw' : HasLaw (canonExpJump 1)
        (TauCeti.Probability.compoundPoissonMeasure 1 expJumpMeasure) jumpDiffusionMeasure := by
      have h1 : HasLaw (canonExpJump 1)
          (TauCeti.Probability.compoundPoissonMeasure ((1 * ((1 - 0 : ℝ≥0) : ℝ)).toNNReal)
            (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z))))
          jumpDiffusionMeasure :=
        hlaw.congr (Filter.Eventually.of_forall fun ω ↦ by
          change canonExpJump 1 ω = canonExpJump 1 ω - canonExpJump 0 ω
          simp only [canonExpJump_def, NNReal.coe_zero, hsub.1.zero_apply, sub_zero])
      simpa [expJumpMeasure_def] using h1
    have hμ_int : Integrable (fun z : ℝ ↦ z) expJumpMeasure := by
      rw [expJumpMeasure_def, integrable_withDensity_iff
        (isJumpDensity_iff.mp example1_exp_positive_jumps.1).1.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine example1_exp_positive_jumps.1.integrable_mul_id.congr
        (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal ((isJumpDensity_iff.mp example1_exp_positive_jumps.1).2.1 z)]
    exact hlaw'.integrable (integral_compoundPoissonMeasure_id expJumpMeasure hμ_int 1).1
  have hJ_prod : IntegrableOn (fun q : ℝ × JumpDiffusionSampleSpace ↦
      canonExpJump q.1.toNNReal q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
      (volume.prod jumpDiffusionMeasure) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    refine (hJ1_int.comp_snd (μ := volume.restrict (Set.Icc (0 : ℝ) 1))).mono'
      hJ_joint.aestronglyMeasurable ?_
    filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Icc)] with q hq
    have ht : q.1 ∈ Set.Icc (0 : ℝ) 1 := hq
    have hnn : 0 ≤ canonExpJump q.1.toNNReal q.2 :=
      hsub.nonneg q.2.2 (NNReal.coe_nonneg _)
    have hle : canonExpJump q.1.toNNReal q.2 ≤ canonExpJump 1 q.2 :=
      hsub.monotoneOn q.2.2 (NNReal.coe_nonneg _) zero_le_one
        (NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hIW_prod := integrableOn_intervalIntegral_kernel hW_joint hW_int hW_prod
  have hIJ_prod := integrableOn_intervalIntegral_kernel hJ_joint hJ_int hJ_prod
  have hsde : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, ∀ᵐ ω ∂jumpDiffusionMeasure,
      canonAffineJumpDiffusion t ω =
        3 + (∫ s in (0 : ℝ)..(t : ℝ), 2 * 1 * canonAffineJumpDiffusion s.toNNReal ω + 2) +
          1 * canonBrownian t ω + canonExpJump t ω := by
    intro t _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
    let f₀ : ℝ → ℝ := fun s ↦ 2 * 1 * (3 * Real.exp (2 * s) + (Real.exp (2 * s) - 1)) + 2
    let fW : ℝ → ℝ := fun s ↦
      2 * (canonBrownian s.toNNReal ω + 2 * ∫ u in (0 : ℝ)..s,
        Real.exp (2 * (s - u)) * canonBrownian u.toNNReal ω)
    let fJ : ℝ → ℝ := fun s ↦
      2 * (canonExpJump s.toNNReal ω + 2 * ∫ u in (0 : ℝ)..s,
        Real.exp (2 * (s - u)) * canonExpJump u.toNNReal ω)
    have hf₀_int : IntervalIntegrable f₀ volume 0 (t : ℝ) :=
      (by fun_prop : Continuous f₀).intervalIntegrable 0 (t : ℝ)
    have hfW_int : IntervalIntegrable fW volume 0 (t : ℝ) := by
      have heq : fW = fun s ↦ 2 * canonBrownian s.toNNReal ω +
          4 * Real.exp (2 * s) *
            ∫ u in (0 : ℝ)..s, Real.exp (-2 * u) * canonBrownian u.toNNReal ω := by
        ext s
        have hc : (∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * canonBrownian u.toNNReal ω) =
            Real.exp (2 * s) *
              ∫ u in (0 : ℝ)..s, Real.exp (-2 * u) * canonBrownian u.toNNReal ω := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show 2 * (s - u) = 2 * s + -2 * u by ring, Real.exp_add, mul_assoc]
        dsimp only [fW]
        rw [hc]
        ring
      rw [heq]
      refine (hW_int ω (t : ℝ) |>.const_mul 2).add ?_
      have h_int : IntervalIntegrable (fun u ↦ Real.exp (-2 * u) * canonBrownian u.toNNReal ω)
          volume 0 (t : ℝ) :=
        (hW_int ω (t : ℝ)).continuousOn_mul (Continuous.continuousOn
          (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-2 * u)))
      have h_on : IntegrableOn (fun u ↦ Real.exp (-2 * u) * canonBrownian u.toNNReal ω)
          (Set.uIcc 0 (t : ℝ)) volume := by
        rw [Set.uIcc_of_le ht_nn]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nn).mp h_int
      exact ((by fun_prop : Continuous fun s : ℝ ↦ 4 * Real.exp (2 * s)).intervalIntegrable
        0 (t : ℝ)).mul_continuousOn (intervalIntegral.continuousOn_primitive_interval h_on)
    have hfJ_int : IntervalIntegrable fJ volume 0 (t : ℝ) := by
      have heq : fJ = fun s ↦ 2 * canonExpJump s.toNNReal ω +
          4 * Real.exp (2 * s) *
            ∫ u in (0 : ℝ)..s, Real.exp (-2 * u) * canonExpJump u.toNNReal ω := by
        ext s
        have hc : (∫ u in (0 : ℝ)..s, Real.exp (2 * (s - u)) * canonExpJump u.toNNReal ω) =
            Real.exp (2 * s) *
              ∫ u in (0 : ℝ)..s, Real.exp (-2 * u) * canonExpJump u.toNNReal ω := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show 2 * (s - u) = 2 * s + -2 * u by ring, Real.exp_add, mul_assoc]
        dsimp only [fJ]
        rw [hc]
        ring
      rw [heq]
      refine (hJ_int ω (t : ℝ) |>.const_mul 2).add ?_
      have h_int : IntervalIntegrable (fun u ↦ Real.exp (-2 * u) * canonExpJump u.toNNReal ω)
          volume 0 (t : ℝ) :=
        (hJ_int ω (t : ℝ)).continuousOn_mul (Continuous.continuousOn
          (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-2 * u)))
      have h_on : IntegrableOn (fun u ↦ Real.exp (-2 * u) * canonExpJump u.toNNReal ω)
          (Set.uIcc 0 (t : ℝ)) volume := by
        rw [Set.uIcc_of_le ht_nn]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nn).mp h_int
      exact ((by fun_prop : Continuous fun s : ℝ ↦ 4 * Real.exp (2 * s)).intervalIntegrable
        0 (t : ℝ)).mul_continuousOn (intervalIntegral.continuousOn_primitive_interval h_on)
    have hsplit : Set.EqOn (fun s : ℝ ↦ 2 * 1 * canonAffineJumpDiffusion s.toNNReal ω + 2)
        (fun s : ℝ ↦ f₀ s + fW s + fJ s) (Set.uIcc 0 (t : ℝ)) := by
      intro s hs
      have hs0 : 0 ≤ s := (Set.uIcc_of_le ht_nn ▸ hs).1
      dsimp only [f₀, fW, fJ, canonAffineJumpDiffusion]
      rw [Real.coe_toNNReal s hs0]
      ring
    have hf₀_eval : (∫ s in (0 : ℝ)..(t : ℝ), f₀ s) = 4 * Real.exp (2 * (t : ℝ)) - 4 := by
      have hcongr : f₀ = fun s : ℝ ↦ 8 * Real.exp (2 * s) := by
        ext s
        dsimp only [f₀]
        ring
      rw [hcongr]
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ 4 * Real.exp (2 * u)) (8 * Real.exp (2 * s)) s := fun s _ ↦ by
        refine (((hasDerivAt_id s).const_mul 2).exp.const_mul 4).congr_deriv ?_
        simpa only [id_eq] using by ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ 8 * Real.exp (2 * s)).intervalIntegrable 0 (t : ℝ))]
      simp only [mul_zero, Real.exp_zero]
      ring
    have hfW_eval : (∫ s in (0 : ℝ)..(t : ℝ), fW s) =
        2 * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (2 * ((t : ℝ) - u)) * canonBrownian u.toNNReal ω :=
      intervalIntegral_two_mul_exp_sub ht_nn (hW_int ω (t : ℝ))
    have hfJ_eval : (∫ s in (0 : ℝ)..(t : ℝ), fJ s) =
        2 * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (2 * ((t : ℝ) - u)) * canonExpJump u.toNNReal ω :=
      intervalIntegral_two_mul_exp_sub ht_nn (hJ_int ω (t : ℝ))
    rw [intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_add (hf₀_int.add hfW_int) hfJ_int,
      intervalIntegral.integral_add hf₀_int hfW_int, hf₀_eval, hfW_eval, hfJ_eval,
      canonAffineJumpDiffusion_def]
    ring
  have hint_prod : IntegrableOn
      (fun q : ℝ × JumpDiffusionSampleSpace ↦ 2 * 1 * canonAffineJumpDiffusion q.1.toNNReal q.2 + 2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod jumpDiffusionMeasure) := by
    have hdet : IntegrableOn
        (fun q : ℝ × JumpDiffusionSampleSpace ↦
          2 * (3 * Real.exp (2 * (q.1.toNNReal : ℝ)) + (Real.exp (2 * (q.1.toNNReal : ℝ)) - 1)) + 2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod jumpDiffusionMeasure) := by
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
      have hm_det : Measurable (fun q : ℝ × JumpDiffusionSampleSpace ↦
          2 * (3 * Real.exp (2 * (q.1.toNNReal : ℝ)) +
            (Real.exp (2 * (q.1.toNNReal : ℝ)) - 1)) + 2) :=
        ((by fun_prop : Continuous fun s : ℝ ↦
            2 * (3 * Real.exp (2 * ((s.toNNReal : ℝ))) +
              (Real.exp (2 * ((s.toNNReal : ℝ))) - 1)) + 2).measurable.comp measurable_fst)
      refine Integrable.of_bound hm_det.aestronglyMeasurable (8 * Real.exp 2) ?_
      filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Icc)] with q hq
      have ht : q.1 ∈ Set.Icc (0 : ℝ) 1 := hq
      have hrew : 2 * (3 * Real.exp (2 * (q.1.toNNReal : ℝ)) +
          (Real.exp (2 * (q.1.toNNReal : ℝ)) - 1)) + 2 =
          8 * Real.exp (2 * (q.1.toNNReal : ℝ)) := by ring
      rw [hrew, Real.norm_of_nonneg (by positivity), Real.coe_toNNReal q.1 ht.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (by positivity)
    have hsplit :
        (fun q : ℝ × JumpDiffusionSampleSpace ↦
          2 * 1 * canonAffineJumpDiffusion q.1.toNNReal q.2 + 2) =
        fun q : ℝ × JumpDiffusionSampleSpace ↦
          (2 * (3 * Real.exp (2 * (q.1.toNNReal : ℝ)) +
            (Real.exp (2 * (q.1.toNNReal : ℝ)) - 1)) + 2) +
          (2 * canonBrownian q.1.toNNReal q.2 +
            4 * ∫ s in (0 : ℝ)..q.1.toNNReal,
              Real.exp (2 * ((q.1.toNNReal : ℝ) - s)) * canonBrownian s.toNNReal q.2) +
          (2 * canonExpJump q.1.toNNReal q.2 +
            4 * ∫ s in (0 : ℝ)..q.1.toNNReal,
              Real.exp (2 * ((q.1.toNNReal : ℝ) - s)) * canonExpJump s.toNNReal q.2) := by
      ext q
      dsimp only [canonAffineJumpDiffusion]
      ring
    rw [hsplit]
    exact (hdet.add ((hW_prod.const_mul 2).add (hIW_prod.const_mul 4))).add
      ((hJ_prod.const_mul 2).add (hIJ_prod.const_mul 4))
  have hint_init : Integrable (fun _ : JumpDiffusionSampleSpace ↦ (3 : ℝ)) jumpDiffusionMeasure :=
    integrable_const 3
  have hint_eval : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      Integrable (canonAffineJumpDiffusion t) jumpDiffusionMeasure := by
    intro t ht
    have ht_coe : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht.2⟩
    have hW_eval : Integrable (canonBrownian t) jumpDiffusionMeasure := by
      have hlaw : HasLaw (canonBrownian t) (gaussianReal 0 t) jumpDiffusionMeasure := by
        have hsub0 := hdriver.brownian.toIsPreBrownianReal.hasLaw_sub_of_le
          (zero_le : (0 : ℝ≥0) ≤ t)
        rw [tsub_zero] at hsub0
        refine hsub0.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        change canonBrownian t ω = canonBrownian t ω - canonBrownian 0 ω
        simp only [canonBrownian_def, ProbabilityTheory.gluedWienerProcess_zero, sub_zero]
      refine hlaw.integrable (((integrable_exp_mul_gaussianReal 1).add
        (integrable_exp_mul_gaussianReal (-1))).mono' (by fun_prop) ?_)
      filter_upwards with x
      dsimp only [Pi.add_apply, id_eq]
      rw [Real.norm_eq_abs, one_mul, neg_one_mul]
      exact abs_le.mpr
        ⟨by linarith [Real.add_one_le_exp (-x), (Real.exp_pos x).le, (Real.exp_pos (-x)).le],
         by linarith [Real.add_one_le_exp x, (Real.exp_pos x).le, (Real.exp_pos (-x)).le]⟩
    have hJ_eval : Integrable (canonExpJump t) jumpDiffusionMeasure := by
      have hlaw : HasLaw (fun ω ↦ canonExpJump t ω - canonExpJump 0 ω)
          (TauCeti.Probability.compoundPoissonMeasure ((1 * ((t - 0 : ℝ≥0) : ℝ)).toNNReal)
            (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z))))
          jumpDiffusionMeasure := hdriver.jump_hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ t)
      have hlaw' : HasLaw (canonExpJump t)
          (TauCeti.Probability.compoundPoissonMeasure t expJumpMeasure) jumpDiffusionMeasure := by
        have h1 : HasLaw (canonExpJump t)
            (TauCeti.Probability.compoundPoissonMeasure ((1 * ((t - 0 : ℝ≥0) : ℝ)).toNNReal)
              (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (expJumpDensity z))))
            jumpDiffusionMeasure :=
          hlaw.congr (Filter.Eventually.of_forall fun ω ↦ by
            change canonExpJump t ω = canonExpJump t ω - canonExpJump 0 ω
            simp only [canonExpJump_def, NNReal.coe_zero, hsub.1.zero_apply, sub_zero])
        simpa [expJumpMeasure_def] using h1
      have hμ_int : Integrable (fun z : ℝ ↦ z) expJumpMeasure := by
        rw [expJumpMeasure_def, integrable_withDensity_iff
          (isJumpDensity_iff.mp example1_exp_positive_jumps.1).1.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine example1_exp_positive_jumps.1.integrable_mul_id.congr
          (Filter.Eventually.of_forall fun z ↦ ?_)
        simp [ENNReal.toReal_ofReal ((isJumpDensity_iff.mp example1_exp_positive_jumps.1).2.1 z)]
      exact hlaw'.integrable (integral_compoundPoissonMeasure_id expJumpMeasure hμ_int t).1
    have hIW_eval : Integrable (fun ω : JumpDiffusionSampleSpace ↦
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * ((t : ℝ) - s)) * canonBrownian s.toNNReal ω)
        jumpDiffusionMeasure := by
      have hprod_t : Integrable
          (fun q : ℝ × JumpDiffusionSampleSpace ↦ Real.exp (2 * ((t : ℝ) - q.1)) *
            canonBrownian q.1.toNNReal q.2)
          ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod jumpDiffusionMeasure) := by
        rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hW_prod
        have hsub_meas : (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod jumpDiffusionMeasure ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).prod jumpDiffusionMeasure :=
          Measure.prod_mono
            (Measure.restrict_mono
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht_coe.2)) le_rfl)
            le_rfl
        have hW_sub := hW_prod.mono_measure hsub_meas
        have hm_exp : AEStronglyMeasurable
            (fun q : ℝ × JumpDiffusionSampleSpace ↦ Real.exp (2 * ((t : ℝ) - q.1)))
            ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod jumpDiffusionMeasure) :=
          ((by fun_prop : Continuous fun s : ℝ ↦
              Real.exp (2 * ((t : ℝ) - s))).aestronglyMeasurable.comp_fst)
        refine (hW_sub.norm.const_mul (Real.exp 2)).mono'
          (hm_exp.mul hW_joint.aestronglyMeasurable) ?_
        filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioc)] with q hq
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hq.1, ht_coe.2])) (norm_nonneg _)
      have hint_right := hprod_t.integral_prod_right
      refine hint_right.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    have hIJ_eval : Integrable (fun ω : JumpDiffusionSampleSpace ↦
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * ((t : ℝ) - s)) * canonExpJump s.toNNReal ω)
        jumpDiffusionMeasure := by
      have hprod_t : Integrable
          (fun q : ℝ × JumpDiffusionSampleSpace ↦ Real.exp (2 * ((t : ℝ) - q.1)) *
            canonExpJump q.1.toNNReal q.2)
          ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod jumpDiffusionMeasure) := by
        rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hJ_prod
        have hsub_meas : (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod jumpDiffusionMeasure ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).prod jumpDiffusionMeasure :=
          Measure.prod_mono
            (Measure.restrict_mono
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht_coe.2)) le_rfl)
            le_rfl
        have hJ_sub := hJ_prod.mono_measure hsub_meas
        have hm_exp : AEStronglyMeasurable
            (fun q : ℝ × JumpDiffusionSampleSpace ↦ Real.exp (2 * ((t : ℝ) - q.1)))
            ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod jumpDiffusionMeasure) :=
          ((by fun_prop : Continuous fun s : ℝ ↦
              Real.exp (2 * ((t : ℝ) - s))).aestronglyMeasurable.comp_fst)
        refine (hJ_sub.norm.const_mul (Real.exp 2)).mono'
          (hm_exp.mul hJ_joint.aestronglyMeasurable) ?_
        filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioc)] with q hq
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hq.1, ht_coe.2])) (norm_nonneg _)
      have hint_right := hprod_t.integral_prod_right
      refine hint_right.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    have h_eq : canonAffineJumpDiffusion t = fun ω : JumpDiffusionSampleSpace ↦
        (3 * Real.exp (2 * (t : ℝ)) + (Real.exp (2 * (t : ℝ)) - 1)) +
          (canonBrownian t ω + 2 * ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (2 * ((t : ℝ) - s)) * canonBrownian s.toNNReal ω) +
          (canonExpJump t ω + 2 * ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (2 * ((t : ℝ) - s)) * canonExpJump s.toNNReal ω) := rfl
    rw [h_eq]
    exact ((integrable_const _).add (hW_eval.add (hIW_eval.const_mul 2))).add
      (hJ_eval.add (hIJ_eval.const_mul 2))
  exact ⟨hint_init, hint_eval, hint_prod, hsde⟩

/-- Joint intended-domain realization of `lemma1_hjb_quadratic_reduction`,
`theorem1_jumpDiffusion_expectation`, and `theorem2_expectation_ode_and_bvp` on a non-degenerate
jump-diffusion system with `A ≡ 1`, `B ≡ 2`, `C(t) = 4 (1 - t)`, `δ = 1`, `λ = 1`,
`p = expJumpDensity`, `T = 1`, and `X₀ = 3`. -/
theorem theorem1_and_theorem2_nondegenerate_realization :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → ℝ := fun _ ↦ 2
    let C : ℝ → ℝ := fun t ↦ 4 * (1 - t)
    let a : ℝ → ℝ := fun _ ↦ -2
    let b : ℝ → ℝ := fun _ ↦ -6
    let c : ℝ → ℝ := fun _ ↦ -3
    IsJumpDensity expJumpDensity ∧
    jumpMoment1 expJumpDensity = 1 ∧
    jumpMoment2 expJumpDensity = 2 ∧
    IsJumpDiffusionDriver jumpDiffusionFiltration canonBrownian canonExpJump
      jumpDiffusionMeasure 1 expJumpDensity ∧
    SolvesAffineJumpDiffusionSDE canonBrownian canonExpJump jumpDiffusionMeasure 1
      A B 1 (fun _ ↦ 3) canonAffineJumpDiffusion ∧
    SatisfiesRiccatiSystem 1 (jumpMoment1 expJumpDensity) (jumpMoment2 expJumpDensity) 1 1
      a b c 1 2 0 A B C ∧
    SatisfiesHjbPde 1 1 1 expJumpDensity (fun t x ↦ a t * x ^ 2 + b t * x + c t)
      (fun x ↦ 1 * x ^ 2 + 2 * x + 0) (fun t x ↦ A t * x ^ 2 + B t * x + C t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      ∫ ω, canonAffineJumpDiffusion t ω ∂jumpDiffusionMeasure =
        (9 / 2) * Real.exp (2 * (t : ℝ)) - 3 / 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      expectationTrajectory A B 1 (jumpMoment1 expJumpDensity) 3 t =
        (9 / 2) * Real.exp (2 * t) - 3 / 2) := by
  intro A B C a b c
  have hp := example1_exp_positive_jumps.1
  have hm1 := jumpMoment1_expJumpDensity
  have hm2 := jumpMoment2_expJumpDensity
  have hdriver := isJumpDiffusionDriver_canonExp
  have hsde := solvesAffineJumpDiffusionSDE_canon
  have hsys : SatisfiesRiccatiSystem 1 (jumpMoment1 expJumpDensity)
      (jumpMoment2 expJumpDensity) 1 1 a b c 1 2 0 A B C := by
    rw [satisfiesRiccatiSystem_iff]
    refine ⟨fun t _ ↦ ⟨?_, ?_, ?_⟩, rfl, rfl, by simp [C]⟩
    · refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr_deriv ?_
      dsimp only [A, a]
      norm_num
    · refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (2 : ℝ)).congr_deriv ?_
      dsimp only [A, B, b]
      rw [hm1]
      norm_num
    · have hC : HasDerivAt C (-4) t := by
        refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 4).congr_deriv ?_
        ring
      refine hC.hasDerivWithinAt.congr_deriv ?_
      dsimp only [A, B, c]
      rw [hm1, hm2]
      norm_num
  have hpde : SatisfiesHjbPde 1 1 1 expJumpDensity (fun t x ↦ a t * x ^ 2 + b t * x + c t)
      (fun x ↦ 1 * x ^ 2 + 2 * x + 0) (fun t x ↦ A t * x ^ 2 + B t * x + C t) :=
    (lemma1_hjb_quadratic_reduction zero_lt_one hp
      (fun _ _ ↦ differentiableAt_const 1) (fun _ _ ↦ differentiableAt_const 2)
      (fun t _ ↦
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 4).differentiableAt)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).mpr hsys
  have hexp_eval : ∀ t : ℝ,
      expectationTrajectory A B 1 (jumpMoment1 expJumpDensity) 3 t =
        (9 / 2) * Real.exp (2 * t) - 3 / 2 := by
    intro t
    rw [expectationTrajectory_def, hm1]
    have hA_int : (∫ τ in (0 : ℝ)..t, A τ) = t := by
      simp [A]
    have hinner : (∫ η in (0 : ℝ)..t, Real.exp (2 * ∫ τ in η..t, A τ) * (B η + 1 * 1)) =
        ∫ η in (0 : ℝ)..t, 3 * Real.exp (2 * (t - η)) := by
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      simp [A, B]
      ring
    have hd : ∀ η ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ -(3 / 2) * Real.exp (2 * (t - u)))
          (3 * Real.exp (2 * (t - η))) η := fun η _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (t - u)) (-2) η := by
        simpa using ((hasDerivAt_id η).const_sub t).const_mul 2
      refine (hlin.exp.const_mul (-(3 / 2))).congr_deriv ?_
      ring
    rw [hA_int, hinner, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]
    ring
  refine ⟨hp, hm1, hm2, hdriver, hsde, hsys, hpde, ?_, fun t _ ↦ hexp_eval t⟩
  intro t ht
  have hthm1 := theorem1_jumpDiffusion_expectation zero_le_one hp hdriver
    continuousOn_const continuousOn_const hsde ht
  have hinit : ∫ ω, (3 : ℝ) ∂jumpDiffusionMeasure = 3 := by simp
  rw [hthm1, hinit, hexp_eval (t : ℝ)]

end Papers.arxiv_2108_00244

end
