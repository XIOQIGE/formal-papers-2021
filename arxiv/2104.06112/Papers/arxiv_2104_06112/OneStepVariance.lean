module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06112.MedianAdjusted
public import Papers.arxiv_2104_06112.OneStepCLT

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2104_06112.BenchmarkVariance
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Variance of the One-Step Cauchy Estimator (Theorem 4.2)

This module proves Theorem 4.2 (`\label{main-var}`, asymptotic efficiency of the variance of
`oneStepEstimator` `Z_n`) for `arXiv:2104.06112v2` under standard Lean axioms, and re-exports both
`MedianAdjusted` and `OneStepCLT`:

* **Theorem 4.2 (`\label{main-var}`, lines 382–393 & 872–902)**: For **every** quasi-arithmetic
  generator `f` satisfying Eq. (4.5), proves eventual `L²` membership
  (`eventually_memLp_oneStepEstimator`), uniform integrability of `n ‖Z_n - θ‖²`
  (`exists_setIntegral_norm_oneStepEstimator_sub_sq_le`), and exact MSE and variance limits
  `lim_{n → ∞} n E[‖Z_n - θ‖²] = 4 Im(θ)²` (`tendsto_mul_mse_oneStepEstimator`) and
  `lim_{n → ∞} n Var(Z_n) = 4 Im(θ)²` (`tendsto_mul_complexVariance_oneStepEstimator`, hence
  `limsup ≤ 4 Im(θ)²` in `limsup_mul_complexVariance_oneStepEstimator_le`).
* **Unconditional benchmark Theorem 4.2 corollaries (lines 395–396)**: Discharges Eq. (4.5) via
  `ShiftedLogVariance` and `BenchmarkVariance` to obtain unconditional MSE and variance efficiency
  for `shiftedLogGen γ` (`γ ∈ closedUHP`), `cayleyGen β` (`β : ℍ`), and `shiftedInvGen γ` (`γ : ℍ`).

## Main declarations

* `Papers.«arxiv-2104.06112».eventually_memLp_oneStepEstimator`
* `Papers.«arxiv-2104.06112».exists_setIntegral_norm_oneStepEstimator_sub_sq_le`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_oneStepEstimator`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_oneStepEstimator`
* `Papers.«arxiv-2104.06112».limsup_mul_complexVariance_oneStepEstimator_le`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_oneStepEstimator_shiftedLogGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_oneStepEstimator_shiftedLogGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_oneStepEstimator_cayleyGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_oneStepEstimator_cayleyGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_oneStepEstimator_shiftedInvGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_oneStepEstimator_shiftedInvGen`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 349–398) & Section 6.3 (lines 872–903):
  Theorem 4.2 (`\label{main-var}`).

## Formalization notes

* None in this module (Eq. (4.3) and Erratum 2b live in `OneStepCLT.lean`, re-exported here).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real RealInnerProductSpace

private theorem exists_setIntegral_sq_norm_le_of_tendsto {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (htd : TendstoInDistribution V atTop Z (fun _ ↦ P) P')
    (hZ_Lp : MemLp Z 2 P')
    (hV_Lp : ∀ᶠ n in atTop, MemLp (V n) 2 P)
    (hmse : Tendsto (fun n : ℕ ↦ ∫ ω, ‖V n ω‖ ^ 2 ∂P) atTop (𝓝 (∫ ω', ‖Z ω'‖ ^ 2 ∂P')))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω in {ω | R ≤ ‖V n ω‖ ^ 2}, ‖V n ω‖ ^ 2 ∂P ≤ ε := by
  let μs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    (@Measure.toProbabilityMeasure _ _ (P.map (V n))
      ((Measure.isProbabilityMeasure_map_iff (htd.forall_aemeasurable n)).mpr
        inferInstance)).toFiniteMeasure
  let μlim : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) :=
    (@Measure.toProbabilityMeasure _ _ (P'.map Z)
      ((Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr
        inferInstance)).toFiniteMeasure
  have hμ_tend : Tendsto μs atTop (𝓝 μlim) := by
    have ht := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp htd.tendsto
    refine ht.congr' (Eventually.of_forall fun _ ↦ ?_)
    exact FiniteMeasure.toMeasure_injective rfl
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0 := fun x ↦ ‖x‖₊ ^ 2
  have hg_cont : Continuous g := continuous_nnNorm.pow 2
  have hg_enn_eq : ∀ x : EuclideanSpace ℝ (Fin 2), (g x : ℝ≥0∞) = ENNReal.ofReal (‖x‖ ^ 2) :=
    fun x ↦ by
      simp [g, ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm, eNorm_eq_nnNorm]
  have hZ_sq_int : Integrable (fun ω' ↦ ‖Z ω'‖ ^ 2) P' := by
    simpa [Real.rpow_two] using hZ_Lp.integrable_norm_rpow'
  have hg_lim_val :
      (∫⁻ x, (g x : ℝ≥0∞) ∂(μlim : Measure _)) = ENNReal.ofReal (∫ ω', ‖Z ω'‖ ^ 2 ∂P') := by
    have hcoe : (μlim : Measure _) = P'.map Z := rfl
    rw [hcoe, lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
      htd.aemeasurable_limit,
      ofReal_integral_eq_lintegral_ofReal hZ_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω' ↦ hg_enn_eq (Z ω')
  have hg_lim_ne_top : (∫⁻ x, (g x : ℝ≥0∞) ∂(μlim : Measure _)) ≠ ∞ := by
    rw [hg_lim_val]; exact ENNReal.ofReal_ne_top
  have hg_tend : Tendsto (fun n ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂(μs n : Measure _)) atTop
      (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(μlim : Measure _))) := by
    rw [hg_lim_val]
    refine (ENNReal.continuous_ofReal.tendsto _ |>.comp hmse).congr' ?_
    filter_upwards [hV_Lp] with n hVn
    have hcoe : (μs n : Measure _) = P.map (V n) := rfl
    have hV_sq_int : Integrable (fun ω ↦ ‖V n ω‖ ^ 2) P := by
      simpa [Real.rpow_two] using hVn.integrable_norm_rpow'
    dsimp only [Function.comp_apply]
    rw [hcoe, lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
      (htd.forall_aemeasurable n),
      ofReal_integral_eq_lintegral_ofReal hV_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ (hg_enn_eq (V n ω)).symm
  obtain ⟨R₀, hR₀⟩ := TauCeti.exists_setLIntegral_le_of_tendsto_lintegral hg_cont hμ_tend
    hg_lim_ne_top hg_tend (ENNReal.ofReal_pos.mpr hε)
  let R : ℝ := max (R₀ : ℝ) 1
  refine ⟨R, by positivity, ?_⟩
  filter_upwards [hV_Lp, hR₀] with n hVn hn_R₀
  have hV_sq_int : Integrable (fun ω ↦ ‖V n ω‖ ^ 2) P := by
    simpa [Real.rpow_two] using hVn.integrable_norm_rpow'
  have hcoe : (μs n : Measure _) = P.map (V n) := rfl
  have hmeas_S : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | R₀ ≤ g x} :=
    measurableSet_le measurable_const hg_cont.measurable
  have hset_eq : V n ⁻¹' {x | R₀ ≤ g x} = {ω | (R₀ : ℝ) ≤ ‖V n ω‖ ^ 2} := by
    ext ω; simp [g, ← NNReal.coe_le_coe]
  rw [hcoe, Measure.restrict_map_of_aemeasurable (htd.forall_aemeasurable n) hmeas_S,
    lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
      (htd.forall_aemeasurable n).restrict,
    hset_eq] at hn_R₀
  have hsub_set : {ω | R ≤ ‖V n ω‖ ^ 2} ⊆ {ω | (R₀ : ℝ) ≤ ‖V n ω‖ ^ 2} := fun _ hω ↦
    (le_max_left (R₀ : ℝ) 1).trans hω
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hV_sq_int.integrableOn.aestronglyMeasurable]
  have hle_lint : (∫⁻ ω in {ω | R ≤ ‖V n ω‖ ^ 2}, ENNReal.ofReal (‖V n ω‖ ^ 2) ∂P) ≤
      ENNReal.ofReal ε := by
    calc _ ≤ ∫⁻ ω in {ω | (R₀ : ℝ) ≤ ‖V n ω‖ ^ 2}, ENNReal.ofReal (‖V n ω‖ ^ 2) ∂P :=
          lintegral_mono_set hsub_set
      _ = ∫⁻ ω in {ω | (R₀ : ℝ) ≤ ‖V n ω‖ ^ 2}, (g (V n ω) : ℝ≥0∞) ∂P :=
          lintegral_congr fun ω ↦ (hg_enn_eq (V n ω)).symm
      _ ≤ ENNReal.ofReal ε := hn_R₀
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint).trans_eq
    (ENNReal.toReal_ofReal hε.le)

private theorem integral_eq_pos_sub_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℝ} (hh : Integrable h μ) :
    ∫ ω, h ω ∂μ =
      (∫⁻ ω, ENNReal.ofReal (max (h ω) 0) ∂μ).toReal -
        (∫⁻ ω, ENNReal.ofReal (max (-h ω) 0) ∂μ).toReal := by
  have hpos_int : Integrable (fun ω ↦ max (h ω) 0) μ := hh.pos_part
  have hneg_int : Integrable (fun ω ↦ max (-h ω) 0) μ := hh.neg.pos_part
  have hdecomp : h = fun ω ↦ max (h ω) 0 - max (-h ω) 0 := by
    ext ω
    rcases le_total 0 (h ω) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  conv_lhs => rw [hdecomp]
  rw [integral_sub hpos_int hneg_int,
    integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ max (h ω) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _) hpos_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ max (-h ω) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _) hneg_int.aestronglyMeasurable]

private theorem tendsto_integral_coord_of_sq_bound {ι Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {l : Filter ι} {P : ι → Measure Ω} [∀ k, IsProbabilityMeasure (P k)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ι → Ω → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (htd : TendstoInDistribution V l Z P P')
    (hZ_Lp : MemLp Z 2 P')
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hLp : ∀ᶠ k in l, MemLp (V k) 2 (P k))
    (hbnd : ∀ᶠ k in l, ∫ ω, ‖V k ω‖ ^ 2 ∂P k ≤ C)
    (i : Fin 2) :
    Tendsto (fun k ↦ ∫ ω, V k ω i ∂P k) l (𝓝 (∫ ω', Z ω' i ∂P')) := by
  let μs : ι → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    (@Measure.toProbabilityMeasure _ _ ((P k).map (V k))
      ((Measure.isProbabilityMeasure_map_iff (htd.forall_aemeasurable k)).mpr
        inferInstance)).toFiniteMeasure
  let μlim : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) :=
    (@Measure.toProbabilityMeasure _ _ (P'.map Z)
      ((Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr
        inferInstance)).toFiniteMeasure
  have hμ_tend : Tendsto μs l (𝓝 μlim) := by
    have ht := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp htd.tendsto
    refine ht.congr' (Eventually.of_forall fun _ ↦ ?_)
    exact FiniteMeasure.toMeasure_injective rfl
  let CNN : ℝ≥0 := ⟨C, hC_nn⟩
  have hhalf : ∀ sgn : ℝ, sgn ^ 2 ≤ 1 →
      Tendsto
        (fun k ↦ (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (max (sgn * x i) 0) ∂(μs k : Measure _)).toReal)
        l
        (𝓝 (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (max (sgn * x i) 0) ∂(μlim : Measure _)).toReal) := by
    intro sgn hsgn
    let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0 :=
      fun x ↦ ⟨max (sgn * x i) 0, le_max_right _ _⟩
    have hg_cont : Continuous g :=
      ((continuous_const.mul (PiLp.continuous_apply 2 _ i)).max continuous_const).subtype_mk _
    have hg_sq_le : ∀ x : EuclideanSpace ℝ (Fin 2), ((g x : ℝ) ^ 2) ≤ ‖x‖ ^ 2 := fun x ↦ by
      have hval : (g x : ℝ) = max (sgn * x i) 0 := rfl
      rw [hval]
      rcases le_total (sgn * x i) 0 with hle | hge
      · rw [max_eq_right hle, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hge, mul_pow]
        have hxi : x i ^ 2 ≤ ‖x‖ ^ 2 := by
          have := PiLp.norm_apply_le x i
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs (x i)]
          exact sq_le_sq' (by linarith [norm_nonneg x, abs_nonneg (x i)]) this
        nlinarith [sq_nonneg (x i)]
    have hsq_bnd : ∀ᶠ k in l, ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(μs k : Measure _) ≤ CNN := by
      filter_upwards [hLp, hbnd] with k hk_Lp hk_bnd
      have hcoe : (μs k : Measure _) = (P k).map (V k) := rfl
      have hk_sq_int : Integrable (fun ω ↦ ‖V k ω‖ ^ 2) (P k) := by
        simpa [Real.rpow_two] using hk_Lp.integrable_norm_rpow'
      rw [hcoe, lintegral_map' (hg_cont.measurable.coe_nnreal_ennreal.pow_const 2).aemeasurable
        (htd.forall_aemeasurable k)]
      calc ∫⁻ ω, (g (V k ω) : ℝ≥0∞) ^ 2 ∂P k
        _ ≤ ∫⁻ ω, ENNReal.ofReal (‖V k ω‖ ^ 2) ∂P k := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
          exact ENNReal.ofReal_le_ofReal (hg_sq_le (V k ω))
        _ = ENNReal.ofReal (∫ ω, ‖V k ω‖ ^ 2 ∂P k) :=
          (ofReal_integral_eq_lintegral_ofReal hk_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
        _ ≤ CNN := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk_bnd
    have ht_lint := TauCeti.tendsto_lintegral_of_sq_bound hg_cont hμ_tend hsq_bnd
    have hfin_lim : ∫⁻ x, (g x : ℝ≥0∞) ∂(μlim : Measure _) ≠ ∞ := by
      have hcoe : (μlim : Measure _) = P'.map Z := rfl
      rw [hcoe, lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
        htd.aemeasurable_limit]
      refine ne_top_of_le_ne_top (hZ_Lp.integrable one_le_two).norm.hasFiniteIntegral.ne ?_
      refine lintegral_mono fun ω' ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [g]
      refine max_le ?_ (norm_nonneg _)
      have hsgn_abs : |sgn| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsgn)
      calc sgn * Z ω' i ≤ |sgn * Z ω' i| := le_abs_self _
        _ = |sgn| * |Z ω' i| := abs_mul _ _
        _ ≤ 1 * ‖Z ω'‖ := mul_le_mul hsgn_abs
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω') i)
            (abs_nonneg _) zero_le_one
        _ = ‖Z ω'‖ := one_mul _
    have htoReal := (ENNReal.tendsto_toReal hfin_lim).comp ht_lint
    have heq_int : ∀ ν : Measure (EuclideanSpace ℝ (Fin 2)),
        (∫⁻ x, ENNReal.ofReal (max (sgn * x i) 0) ∂ν) = ∫⁻ x, (g x : ℝ≥0∞) ∂ν := fun ν ↦ by
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    simpa only [Function.comp_def, heq_int] using htoReal
  have hpos := hhalf 1 (by norm_num)
  have hneg := hhalf (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at hpos hneg
  have hdiff := hpos.sub hneg
  have hm_pos : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (max (x i) 0)) :=
    ((PiLp.continuous_apply 2 _ i).max continuous_const).measurable.ennreal_ofReal
  have hm_neg : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (max (-x i) 0)) :=
    ((PiLp.continuous_apply 2 _ i).neg.max continuous_const).measurable.ennreal_ofReal
  have hlim_eq :
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (max (x i) 0) ∂(μlim : Measure _)).toReal -
        (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (max (-x i) 0) ∂(μlim : Measure _)).toReal =
      ∫ ω', Z ω' i ∂P' := by
    have hcoe : (μlim : Measure _) = P'.map Z := rfl
    rw [hcoe, lintegral_map' hm_pos.aemeasurable htd.aemeasurable_limit,
      lintegral_map' hm_neg.aemeasurable htd.aemeasurable_limit]
    have hZ_i : Integrable (fun ω' ↦ Z ω' i) P' :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ_Lp).integrable one_le_two)
    exact (integral_eq_pos_sub_neg hZ_i).symm
  rw [hlim_eq] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [hLp] with k hk_Lp
  have hcoe : (μs k : Measure _) = (P k).map (V k) := rfl
  rw [hcoe, lintegral_map' hm_pos.aemeasurable (htd.forall_aemeasurable k),
    lintegral_map' hm_neg.aemeasurable (htd.forall_aemeasurable k)]
  have hVk_i : Integrable (fun ω ↦ V k ω i) (P k) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hk_Lp).integrable one_le_two)
  exact (integral_eq_pos_sub_neg hVk_i).symm

private theorem tendsto_mean_scaled_quasiArithEstimator_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P)
    (hvar : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2))) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, complexEquivEuclidean
        (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))) ∂P)
      atTop (𝓝 0) := by
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ)))
  let m : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ ∫ ω, W n ω ∂P
  let μY := ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)
  have hW_td := tendstoInDistribution_quasiArithEstimator (P' := μY) (Z := id) hf θ hint2
    hind hlaw ⟨aemeasurable_id, Measure.map_id⟩
  have hW_Lp : ∀ᶠ n in atTop, MemLp (W n) 2 P := by
    filter_upwards [hmem] with n hn
    exact complexEquivEuclidean.toContinuousLinearMap.comp_memLp'
      ((hn.sub (memLp_const (θ : ℂ))).const_mul ((n : ℝ).sqrt : ℂ))
  let Lvar : ℝ :=
    complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2
  have hLvar_nn : 0 ≤ Lvar := div_nonneg (complexVariance_nonneg _ _) (sq_nonneg _)
  have hvar_W : ∀ᶠ n in atTop, ∫ ω, ‖W n ω - m n‖ ^ 2 ∂P =
      (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P := by
    filter_upwards [hmem] with n hn
    let Zs : Ω → ℂ := fun ω ↦ ((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))
    have hZs_Lp : MemLp Zs 2 P := (hn.sub (memLp_const (θ : ℂ))).const_mul _
    have hm_eq : m n = complexEquivEuclidean (∫ ω, Zs ω ∂P) := by
      dsimp [m, W, Zs]
      exact complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm
        (hZs_Lp.integrable one_le_two)
    have h1 : (∫ ω, ‖W n ω - m n‖ ^ 2 ∂P) = ∫ ω, ‖Zs ω - ∫ ω', Zs ω' ∂P‖ ^ 2 ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      rw [hm_eq]; dsimp [W, Zs]
      rw [← map_sub, norm_complexEquivEuclidean]
    rw [h1, integral_norm_sub_sq_eq_complexVariance_add hZs_Lp (∫ ω', Zs ω' ∂P),
      sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    dsimp [Zs]
    rw [complexVariance_real_mul_sub hn (n : ℝ).sqrt (θ : ℂ), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hbnd_var : ∀ᶠ n in atTop, ∫ ω, ‖W n ω - m n‖ ^ 2 ∂P ≤ Lvar + 1 := by
    filter_upwards [hvar_W, hvar.eventually (gt_mem_nhds (lt_add_one Lvar))] with n hn1 hn2
    linarith
  obtain ⟨R1, _, hR1⟩ := exists_eventually_measureReal_sqrt_mul_norm_quasiArithEstimator_ge_lt
    hf θ hint2 hind hlaw (by norm_num : (0 : ℝ) < 1 / 3)
  let R2 : ℝ := Real.sqrt (3 * (Lvar + 1)) + 1
  have hR2_pos : 0 < R2 := by positivity
  have hm_bdd : ∀ᶠ n in atTop, ‖m n‖ ≤ R1 + R2 := by
    filter_upwards [hW_Lp, hbnd_var, hR1] with n hn_Lp hn_var hn_R1
    have hmarkov : P.real {ω | R2 ≤ ‖W n ω - m n‖} < 1 / 3 := by
      have hsub_m : MemLp (fun ω ↦ W n ω - m n) 2 P := hn_Lp.sub (memLp_const _)
      have hsq_int : Integrable (fun ω ↦ ‖W n ω - m n‖ ^ 2) P := by
        simpa [Real.rpow_two] using hsub_m.integrable_norm_rpow'
      have hcheb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        hsq_int (R2 ^ 2)
      have hset_eq : {ω | R2 ^ 2 ≤ ‖W n ω - m n‖ ^ 2} = {ω | R2 ≤ ‖W n ω - m n‖} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · intro h
          by_contra! hlt
          have := sq_lt_sq' (by linarith [norm_nonneg (W n ω - m n)]) hlt
          linarith
        · intro h
          exact sq_le_sq' (by linarith [hR2_pos]) h
      rw [hset_eq] at hcheb
      have hpos_R2sq : 0 < R2 ^ 2 := sq_pos_of_pos hR2_pos
      have hR2_gt : 3 * (Lvar + 1) < R2 ^ 2 := by
        have hsqrt_lt : Real.sqrt (3 * (Lvar + 1)) < R2 := lt_add_one _
        calc 3 * (Lvar + 1) = Real.sqrt (3 * (Lvar + 1)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ < R2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 * (Lvar + 1))]) hsqrt_lt
      calc P.real {ω | R2 ≤ ‖W n ω - m n‖}
        _ ≤ (∫ ω, ‖W n ω - m n‖ ^ 2 ∂P) / R2 ^ 2 := (le_div_iff₀' hpos_R2sq).mpr hcheb
        _ ≤ (Lvar + 1) / R2 ^ 2 := div_le_div_of_nonneg_right hn_var hpos_R2sq.le
        _ < 1 / 3 := by rw [div_lt_div_iff₀ hpos_R2sq three_pos]; linarith
    have hW_R1 : P.real {ω | R1 ≤ ‖W n ω‖} < 1 / 3 := by
      convert hn_R1 using 2; ext ω
      simp [W, norm_complexEquivEuclidean, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hex_good : ∃ ω : Ω, ‖W n ω‖ < R1 ∧ ‖W n ω - m n‖ < R2 := by
      by_contra! hall
      have hcov : (univ : Set Ω) ⊆ {ω | R1 ≤ ‖W n ω‖} ∪ {ω | R2 ≤ ‖W n ω - m n‖} := by
        intro ω _
        by_cases h1 : R1 ≤ ‖W n ω‖
        · exact Or.inl h1
        · exact Or.inr (hall ω (lt_of_not_ge h1))
      have huniv : (1 : ℝ) ≤ P.real ({ω | R1 ≤ ‖W n ω‖} ∪ {ω | R2 ≤ ‖W n ω - m n‖}) := by
        rw [← probReal_univ (μ := P)]; exact measureReal_mono hcov
      have hunion : P.real ({ω | R1 ≤ ‖W n ω‖} ∪ {ω | R2 ≤ ‖W n ω - m n‖}) ≤
          P.real {ω | R1 ≤ ‖W n ω‖} + P.real {ω | R2 ≤ ‖W n ω - m n‖} := by
        simp only [Measure.real]
        exact (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
          (measure_union_le _ _)).trans_eq
          (ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _))
      linarith
    rcases hex_good with ⟨ω, hω1, hω2⟩
    calc ‖m n‖ = ‖W n ω - (W n ω - m n)‖ := by abel_nf
      _ ≤ ‖W n ω‖ + ‖W n ω - m n‖ := norm_sub_le _ _
      _ ≤ R1 + R2 := by linarith
  by_contra hnot_tend
  rw [Metric.tendsto_nhds] at hnot_tend
  push Not at hnot_tend
  rcases hnot_tend with ⟨ε₀, hε₀_pos, hfreq⟩
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 (R1 + R2) \ Metric.ball 0 ε₀
  have hA_closed : IsClosed A := Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have hA_bdd : Bornology.IsBounded A :=
    Metric.isBounded_closedBall.subset Set.sdiff_subset
  have hfreq_A : ∃ᶠ n in atTop, m n ∈ A :=
    (hfreq.and_eventually hm_bdd).mono fun n ⟨h1, h2⟩ ↦
      ⟨by simpa [Metric.mem_closedBall] using h2, by
        simpa [Metric.mem_ball, not_lt] using
          (show ε₀ ≤ ‖m n‖ by simpa [dist_eq_norm, m, W] using h1)⟩
  obtain ⟨m_lim, hm_lim_cl, φ, hφ_mono, hφ_tend⟩ :=
    tendsto_subseq_of_frequently_bounded hA_bdd hfreq_A
  have hm_lim_A : m_lim ∈ A := hA_closed.closure_subset hm_lim_cl
  have hm_lim_ne : m_lim ≠ 0 := by
    intro h0
    exact hm_lim_A.2 (by simp [h0, Metric.mem_ball, hε₀_pos])
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hW_sub_td : TendstoInDistribution (fun k ω ↦ W (φ k) ω) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P) μY :=
    ⟨fun k ↦ hW_td.forall_aemeasurable (φ k), aemeasurable_id, hW_td.tendsto.comp hφ_atTop⟩
  have hm_inm : TendstoInMeasure P (fun k (_ : Ω) ↦ -m (φ k)) atTop (fun _ ↦ -m_lim) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hφ_tend.neg.eventually (Metric.ball_mem_nhds (-m_lim) hε))] with k hk
    have hlt : ‖-m (φ k) - -m_lim‖ < ε := by simpa [dist_eq_norm] using hk
    rw [Set.eq_empty_of_forall_notMem (s := {x : Ω | ε ≤ ‖-m (φ k) - -m_lim‖})
      fun _ hge ↦ not_lt_of_ge hge hlt, measureReal_empty]
  have hsub_td : TendstoInDistribution (fun k ω ↦ W (φ k) ω - m (φ k)) atTop
      (fun z ↦ z - m_lim) (fun _ ↦ P) μY := by
    have hadd := hW_sub_td.add_of_tendstoInMeasure_const hm_inm fun _ ↦ aemeasurable_const
    refine hadd.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · change W (φ k) ω + -m (φ k) = W (φ k) ω - m (φ k); abel
    · change z + -m_lim = z - m_lim; abel
  have hZ_Lp : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - m_lim) 2 μY :=
    IsGaussian.memLp_two_id.sub (memLp_const m_lim)
  have hV_Lp : ∀ᶠ k in atTop, MemLp (fun ω ↦ W (φ k) ω - m (φ k)) 2 P :=
    (hφ_atTop.eventually hW_Lp).mono fun k hk ↦ hk.sub (memLp_const _)
  have hV_bnd : ∀ᶠ k in atTop, ∫ ω, ‖W (φ k) ω - m (φ k)‖ ^ 2 ∂P ≤ Lvar + 1 :=
    hφ_atTop.eventually hbnd_var
  have hcoord_zero : ∀ i : Fin 2, m_lim i = 0 := fun i ↦ by
    have ht_i := tendsto_integral_coord_of_sq_bound hsub_td hZ_Lp (by positivity) hV_Lp hV_bnd i
    have hzero_k : ∀ᶠ k in atTop, (∫ ω, (W (φ k) ω - m (φ k)) i ∂P) = 0 := by
      filter_upwards [hφ_atTop.eventually hW_Lp] with k hk_Lp
      have hint_Wk : Integrable (W (φ k)) P := hk_Lp.integrable one_le_two
      have hproj_int : Integrable (fun ω ↦ W (φ k) ω i) P :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_Wk
      have hm_i : (m (φ k)) i = ∫ ω, W (φ k) ω i ∂P := by
        dsimp [m]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_Wk).symm
      change (∫ ω, (W (φ k) ω i - m (φ k) i) ∂P) = 0
      rw [integral_sub hproj_int (integrable_const _), integral_const, probReal_univ, one_smul,
        hm_i, sub_self]
    have hlim_val : (∫ z, (z - m_lim) i ∂μY) = -m_lim i := by
      have hproj_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) μY :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (IsGaussian.integrable_id (μ := μY))
      change (∫ z, (z i - m_lim i) ∂μY) = -m_lim i
      rw [integral_sub hproj_int (integrable_const _), integral_const, probReal_univ, one_smul]
      have hz0 : (∫ z : EuclideanSpace ℝ (Fin 2), z i ∂μY) = 0 := by
        have hc :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (IsGaussian.integrable_id (μ := μY))
        change (∫ z, z i ∂μY) = (∫ z, z ∂μY) i at hc
        rw [hc, ProbabilityTheory.integral_id_multivariateGaussian, PiLp.zero_apply]
      rw [hz0, zero_sub]
    have hneg_zero : -m_lim i = 0 := tendsto_nhds_unique (hlim_val ▸ ht_i)
      (tendsto_const_nhds.congr' (hzero_k.mono fun _ h ↦ h.symm))
    linarith
  exact hm_lim_ne (by ext i; exact hcoord_zero i)

private theorem exists_setIntegral_norm_quasiArith_scaled_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P)
    (hvar : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω in {ω | R ≤ (n : ℝ) * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2},
        (n : ℝ) * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P ≤ ε := by
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ)))
  let μY := ProbabilityTheory.multivariateGaussian 0 (quasiArithGaussianCov θ f)
  have hW_td := tendstoInDistribution_quasiArithEstimator (P' := μY) (Z := id) hf θ hint2
    hind hlaw ⟨aemeasurable_id, Measure.map_id⟩
  have hm_zero := tendsto_mean_scaled_quasiArithEstimator_zero hf θ hint2 hind hlaw hmem hvar
  let Lvar : ℝ :=
    complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2
  have hW_sq_eq : ∀ n : ℕ, ∀ ω : Ω,
      ‖W n ω‖ ^ 2 = (n : ℝ) * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2 := fun n ω ↦ by
    dsimp [W]
    rw [norm_complexEquivEuclidean, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hW_Lp : ∀ᶠ n in atTop, MemLp (W n) 2 P :=
    hmem.mono fun n hn ↦ complexEquivEuclidean.toContinuousLinearMap.comp_memLp'
      ((hn.sub (memLp_const (θ : ℂ))).const_mul _)
  have hmse_W : Tendsto (fun n : ℕ ↦ ∫ ω, ‖W n ω‖ ^ 2 ∂P) atTop
      (𝓝 (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂μY)) := by
    rw [integral_norm_sq_quasiArithGaussianCov hf θ hint2]
    have hlim : Tendsto (fun n : ℕ ↦
        (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P + ‖∫ ω, W n ω ∂P‖ ^ 2)
        atTop (𝓝 (Lvar + 0 ^ 2)) :=
      hvar.add (by simpa only [norm_zero] using hm_zero.norm.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hmem] with n hn
    let Zs : Ω → ℂ := fun ω ↦ ((n : ℝ).sqrt : ℂ) * (quasiArithEstimator U f X n ω - (θ : ℂ))
    have hZs_Lp : MemLp Zs 2 P := (hn.sub (memLp_const (θ : ℂ))).const_mul _
    have hmean_Zs : ∫ ω, W n ω ∂P = complexEquivEuclidean (∫ ω, Zs ω ∂P) :=
      complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm
        (hZs_Lp.integrable one_le_two)
    rw [hmean_Zs, norm_complexEquivEuclidean]
    have hdec := integral_norm_sub_sq_eq_complexVariance_add hZs_Lp 0
    simp only [sub_zero] at hdec
    rw [complexVariance_real_mul_sub hn (n : ℝ).sqrt (θ : ℂ), Real.sq_sqrt (Nat.cast_nonneg n)]
      at hdec
    have heq : (∫ ω, ‖W n ω‖ ^ 2 ∂P) = ∫ ω, ‖Zs ω‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [W, Zs]; rw [norm_complexEquivEuclidean])
    linarith
  obtain ⟨R, hR_pos, hR⟩ := exists_setIntegral_sq_norm_le_of_tendsto hW_td IsGaussian.memLp_two_id
    hW_Lp hmse_W hε
  refine ⟨R, hR_pos, hR.mono fun n hn ↦ ?_⟩
  simpa only [← hW_sq_eq] using hn

private theorem exists_setIntegral_norm_fisherStepSum_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (θ : ℍ)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω in {ω | R ≤ 4 * θ.im ^ 2 * (n : ℝ) *
          ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2},
        4 * θ.im ^ 2 * (n : ℝ) *
          ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2 ∂P ≤ ε := by
  let L : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    complexEquivEuclidean
      (((n : ℝ).sqrt : ℂ) *
        ((2 * (θ.im : ℂ) * Complex.I / (n : ℂ)) *
          ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ))
  let S_Z : Matrix (Fin 2) (Fin 2) ℝ := (2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hSZ_psd : S_Z.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  let μZ := ProbabilityTheory.multivariateGaussian 0 S_Z
  have hL_td := tendstoInDistribution_fisherStepSum (P' := μZ) (Z := id) θ hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have hL_sq_eq : ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
      ‖L n ω‖ ^ 2 =
        4 * θ.im ^ 2 * (n : ℝ) *
          ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2 := fun n hn ω ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp [L]
    rw [norm_complexEquivEuclidean, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one,
      Complex.norm_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have hsq : (n : ℝ).sqrt ^ 2 = n := Real.sq_sqrt hn_pos.le
    calc ((n : ℝ).sqrt * (2 * θ.im / (n : ℝ) * ‖∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖)) ^ 2
      _ = 4 * θ.im ^ 2 * (n : ℝ).sqrt ^ 2 *
          ((n : ℝ)⁻¹ * ‖∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖) ^ 2 := by ring
      _ = 4 * θ.im ^ 2 * (n : ℝ) *
          ((n : ℝ)⁻¹ * ‖∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖) ^ 2 := by rw [hsq]
  have hL_Lp : ∀ n : ℕ, MemLp (L n) 2 P := fun n ↦ by
    refine MemLp.of_bound (hL_td.forall_aemeasurable n).aestronglyMeasurable
      ((n : ℝ).sqrt * (2 * θ.im)) (ae_of_all _ fun ω ↦ ?_)
    dsimp [L]
    rw [norm_complexEquivEuclidean, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one,
      Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc 2 * θ.im / (n : ℝ) * ‖∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖
        _ ≤ 2 * θ.im / (n : ℝ) * ∑ j : Fin n, ‖cayleyKernel (X j ω : ℂ) θ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 2 * θ.im := by simp [norm_cayleyKernel_ofReal, hn_r.ne']
  have hlim_sq : (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂μZ) = 4 * θ.im ^ 2 := by
    have hdec := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      μZ IsGaussian.memLp_two_id 0
    simp only [μZ, sub_zero, ProbabilityTheory.integral_id_multivariateGaussian, norm_zero,
      zero_pow two_ne_zero, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hSZ_psd, S_Z, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at hdec
    linarith
  have hL_mse : ∀ n : ℕ, 1 ≤ n → (∫ ω, ‖L n ω‖ ^ 2 ∂P) = 4 * θ.im ^ 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let g : ℝ → ℂ := fun x ↦ 2 * (θ.im : ℂ) * Complex.I * cayleyKernel (x : ℂ) θ
    let gE : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ complexEquivEuclidean (g x)
    have hg_cont : Continuous g := by
      refine continuous_const.mul ?_
      have hc : Continuous (fun x : ℝ ↦
          ((x : ℂ) - (θ : ℂ)) / ((x : ℂ) - starRingEnd ℂ (θ : ℂ))) :=
        (Complex.continuous_ofReal.sub continuous_const).div
          (Complex.continuous_ofReal.sub continuous_const) fun x ↦ ofReal_sub_conj_ne_zero x θ
      exact hc.congr fun x ↦ (cayleyKernel_apply (x : ℂ) θ).symm
    have hgE_cont : Continuous gE := complexEquivEuclidean.continuous.comp hg_cont
    let Ustep : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ gE (X j ω)
    have hU_indep : iIndepFun Ustep P :=
      (hind.precomp Fin.val_injective).comp (fun _ ↦ gE) (fun _ ↦ hgE_cont.measurable)
    have hU_Lp : ∀ j : Fin n, MemLp (Ustep j) 2 P := fun j ↦
      MemLp.of_bound (hgE_cont.measurable.comp_aemeasurable
        (hlaw j).aemeasurable).aestronglyMeasurable (2 * θ.im)
        (ae_of_all _ fun ω ↦ by
          dsimp [Ustep, gE, g]
          rw [norm_complexEquivEuclidean, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one,
            norm_cayleyKernel_ofReal, mul_one])
    have hU_mean : ∀ j : Fin n, ∫ ω, Ustep j ω ∂P = 0 := fun j ↦ by
      have hmap := integral_map (φ := X j) (f := gE) (hlaw j).aemeasurable
        hgE_cont.aestronglyMeasurable
      rw [(hlaw j).map_eq] at hmap
      rw [← hmap]
      have hg_int : Integrable g (cauchyUHP θ) :=
        Integrable.of_bound hg_cont.aestronglyMeasurable (2 * θ.im)
          (ae_of_all _ fun x ↦ by
            dsimp [g]
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg θ.im_pos.le, Complex.norm_I, mul_one, norm_cayleyKernel_ofReal,
              mul_one])
      have hc := complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm hg_int
      change (∫ x : ℝ, gE x ∂cauchyUHP θ) =
        complexEquivEuclidean (∫ x : ℝ, g x ∂cauchyUHP θ) at hc
      dsimp [g] at hc
      rw [hc, integral_const_mul, integral_cayleyKernel_cauchyUHP, cayleyKernel_self, mul_zero,
        map_zero]
    have hL_eq : ∀ ω : Ω, L n ω = ((n : ℝ).sqrt)⁻¹ • ∑ j : Fin n, Ustep j ω := fun ω ↦ by
      dsimp [L, Ustep, gE, g]
      rw [← map_sum, ← Finset.mul_sum, ← map_smul, Complex.real_smul, Complex.ofReal_inv]
      congr 1
      have hsqrt_pos : 0 < (n : ℝ).sqrt := Real.sqrt_pos.mpr hn_pos
      have hsq : ((n : ℝ).sqrt : ℂ) ^ 2 = (n : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
      have hsqrt_c : ((n : ℝ).sqrt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      rw [← hsq]
      field_simp [hsqrt_c]
    have hnorm_pt : ∀ ω : Ω,
        ‖L n ω‖ ^ 2 = (n : ℝ)⁻¹ * ((∑ j : Fin n, Ustep j ω 0) ^ 2 +
          (∑ j : Fin n, Ustep j ω 1) ^ 2) := fun ω ↦ by
      rw [hL_eq ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_pt]
    rw [integral_const_mul]
    have hLp_coord : ∀ i : Fin 2, ∀ j : Fin n, MemLp (fun ω ↦ Ustep j ω i) 2 P := fun i j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hU_Lp j)
    have hcoord_var : ∀ i : Fin 2,
        (∫ ω, (∑ j : Fin n, Ustep j ω i) ^ 2 ∂P) = (n : ℝ) * (2 * θ.im ^ 2) := fun i ↦ by
      have hind_i : iIndepFun (fun j ω ↦ Ustep j ω i) P :=
        hU_indep.comp (fun _ v ↦ v i) (fun _ ↦ (PiLp.continuous_apply 2 _ i).measurable)
      have hLp_i : ∀ j ∈ (Finset.univ : Finset (Fin n)), MemLp (fun ω ↦ Ustep j ω i) 2 P :=
        fun j _ ↦ hLp_coord i j
      have hmean_i : ∀ j : Fin n, ∫ ω, Ustep j ω i ∂P = 0 := fun j ↦ by
        have hc :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm ((hU_Lp j).integrable one_le_two)
        change (∫ ω, Ustep j ω i ∂P) = (∫ ω, Ustep j ω ∂P) i at hc
        rw [hc, hU_mean j, PiLp.zero_apply]
      have hsum_Lp : MemLp (fun ω ↦ ∑ j : Fin n, Ustep j ω i) 2 P :=
        memLp_finsetSum Finset.univ hLp_i
      have hsum_mean : ∫ ω, (∑ j : Fin n, Ustep j ω i) ∂P = 0 := by
        rw [integral_finsetSum _ fun j _ ↦ (hLp_i j (Finset.mem_univ j)).integrable one_le_two]
        simp [hmean_i]
      have hvar_eq : ProbabilityTheory.variance (fun ω ↦ ∑ j : Fin n, Ustep j ω i) P =
          ∫ ω, (∑ j : Fin n, Ustep j ω i) ^ 2 ∂P := by
        rw [variance_eq_sub hsum_Lp, hsum_mean, zero_pow two_ne_zero, sub_zero]
        rfl
      rw [← hvar_eq]
      have hind_pw : Pairwise fun j k : Fin n ↦ IndepFun (fun ω ↦ Ustep j ω i)
          (fun ω ↦ Ustep k ω i) P := fun j k hjk ↦ hind_i.indepFun hjk
      have hv_sum := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n))) hLp_i
        fun j _ k _ hjk ↦ hind_pw hjk
      have hv_term : ∀ j : Fin n, ProbabilityTheory.variance (fun ω ↦ Ustep j ω i) P =
          2 * θ.im ^ 2 := fun j ↦ by
        have hlaw_j : HasLaw (Ustep j) ((cauchyUHP θ).map gE) P :=
          ⟨hgE_cont.measurable.comp_aemeasurable (hlaw j).aemeasurable, by
            change P.map (gE ∘ X j) = _
            rw [← AEMeasurable.map_map_of_aemeasurable hgE_cont.measurable.aemeasurable
              (hlaw j).aemeasurable, (hlaw j).map_eq]⟩
        have hcov_j := ProbabilityTheory.covMatrix_map_apply (hU_Lp j) i i
        rw [hlaw_j.map_eq, covMatrix_fisherStep θ] at hcov_j
        rw [← covariance_self ((hLp_i j (Finset.mem_univ j)).aestronglyMeasurable.aemeasurable)]
        simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] using hcov_j.symm
      calc ProbabilityTheory.variance (fun ω ↦ ∑ j : Fin n, Ustep j ω i) P
        _ = ProbabilityTheory.variance (∑ j : Fin n, fun ω ↦ Ustep j ω i) P := by
          congr 1; ext ω; simp [Finset.sum_apply]
        _ = ∑ j : Fin n, ProbabilityTheory.variance (fun ω ↦ Ustep j ω i) P := hv_sum
        _ = (n : ℝ) * (2 * θ.im ^ 2) := by simp [hv_term]
    have hsum_Lp0 : MemLp (fun ω ↦ ∑ j : Fin n, Ustep j ω 0) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ hLp_coord 0 j
    have hsum_Lp1 : MemLp (fun ω ↦ ∑ j : Fin n, Ustep j ω 1) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ hLp_coord 1 j
    rw [integral_add hsum_Lp0.integrable_sq hsum_Lp1.integrable_sq, hcoord_var 0, hcoord_var 1]
    field_simp [hn_pos.ne']
    ring
  have hmse : Tendsto (fun n : ℕ ↦ ∫ ω, ‖L n ω‖ ^ 2 ∂P) atTop
      (𝓝 (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂μZ)) := by
    rw [hlim_sq]
    exact tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hL_mse n hn).symm)
  obtain ⟨R, hR_pos, hR⟩ := exists_setIntegral_sq_norm_le_of_tendsto hL_td IsGaussian.memLp_two_id
    (Eventually.of_forall hL_Lp) hmse hε
  refine ⟨R, hR_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hR] with n hn hn_R
  simpa only [← hL_sq_eq n hn] using hn_R

/-- Eventual square-integrability `MemLp (oneStepEstimator U f X n) 2 P` whenever
`quasiArithEstimator U f X n` is eventually in `L²(P)`. -/
theorem eventually_memLp_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P) :
    ∀ᶠ n in atTop, MemLp (oneStepEstimator U f X n) 2 P := by
  filter_upwards [eventually_ge_atTop 1, hmem] with n hn hYn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hZm : AEMeasurable (oneStepEstimator U f X n) P :=
    aemeasurable_oneStepEstimator hf hX n
  have hsub_Lp : MemLp (fun ω ↦ oneStepEstimator U f X n ω - (θ : ℂ)) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm (hZm.sub_const _).aestronglyMeasurable]
    have hY_sq_int : Integrable (fun ω ↦ ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
      simpa [Real.rpow_two] using (hYn.sub (memLp_const (θ : ℂ))).integrable_norm_rpow'
    have hdom : Integrable (fun ω ↦ 242 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2 +
        8 * θ.im ^ 2) P :=
      (hY_sq_int.const_mul 242).add (integrable_const _)
    refine hdom.mono' (((hZm.sub_const _).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), oneStepEstimator_apply]
    have hpt := norm_oneStepFrom_sub_le θ hn (fun j : Fin n ↦ X j ω)
      (quasiArithEstimator U f X n ω)
    have hu_le : ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖
        _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖cayleyKernel (X j ω : ℂ) θ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 1 := by simp [norm_cayleyKernel_ofReal, hn_pos.ne']
    have hpt' : ‖oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) - (θ : ℂ)‖ ≤
        11 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ + 2 * θ.im := by
      have := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 * θ.im)
      linarith
    have hsq1 : (11 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ + 2 * θ.im) ^ 2 ≤
        242 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2 + 8 * θ.im ^ 2 := by
      nlinarith [sq_nonneg (11 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ - 2 * θ.im)]
    have hneg_le : -(11 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ + 2 * θ.im) ≤
        ‖oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) - (θ : ℂ)‖ := by
      have h1 : 0 ≤ ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ := norm_nonneg _
      have h2 : 0 ≤ ‖oneStepFrom (fun j : Fin n ↦ X j ω)
          (quasiArithEstimator U f X n ω) - (θ : ℂ)‖ := norm_nonneg _
      linarith [θ.im_pos]
    exact (sq_le_sq' hneg_le hpt').trans hsq1
  have hadd : (fun ω ↦ (oneStepEstimator U f X n ω - (θ : ℂ)) + (θ : ℂ)) =
      oneStepEstimator U f X n := by
    ext ω; ring
  rw [← hadd]
  exact hsub_Lp.add (memLp_const (θ : ℂ))

/-- **Uniform integrability of `n ‖oneStepEstimator U f X n - θ‖²` (Theorem 4.2 tail bound,
Section 6.3, lines 885–900; directly consumed by `CircularCauchy.lean`)**: for **every**
quasi-arithmetic generator `f` satisfying Eq. (4.5), the scaled squared errors
`(n : ℝ) * ‖Z_n - θ‖ ^ 2` have uniformly integrable tails. -/
theorem exists_setIntegral_norm_oneStepEstimator_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P)
    (hvar : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω in {ω | R ≤ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2},
        (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P ≤ ε := by
  obtain ⟨RY, hRY_pos, hRY⟩ := exists_setIntegral_norm_quasiArith_scaled_sq_le
    hf θ hint2 hind hlaw hmem hvar (by positivity : 0 < ε / 488)
  obtain ⟨RL, hRL_pos, hRL⟩ := exists_setIntegral_norm_fisherStepSum_sq_le
    θ hind hlaw (by positivity : 0 < ε / 488)
  let M : ℝ := max RY RL
  have hM_pos : 0 < M := lt_of_lt_of_le hRY_pos (le_max_left RY RL)
  let R : ℝ := 484 * M
  refine ⟨R, by positivity, ?_⟩
  have hZ_Lp := eventually_memLp_oneStepEstimator hf θ (fun j ↦ (hlaw j).aemeasurable) hmem
  filter_upwards [eventually_ge_atTop 1, hmem, hZ_Lp, hRY, hRL] with n hn hYn hZn hn_RY hn_RL
  let A : Ω → ℝ := fun ω ↦ (n : ℝ) * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2
  let B : Ω → ℝ := fun ω ↦
    4 * θ.im ^ 2 * (n : ℝ) * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2
  let Zsq : Ω → ℝ := fun ω ↦ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2
  have hA_nn : ∀ ω : Ω, 0 ≤ A ω := fun _ ↦ by positivity
  have hB_nn : ∀ ω : Ω, 0 ≤ B ω := fun _ ↦ by positivity
  have hpt : ∀ ω : Ω, Zsq ω ≤ 242 * A ω + 2 * B ω := fun ω ↦ by
    dsimp [Zsq, A, B]
    rw [oneStepEstimator_apply]
    have hb :=
      norm_oneStepFrom_sub_le θ hn (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω)
    have hsq :
        ‖oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) - (θ : ℂ)‖ ^ 2 ≤
          242 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2 +
            8 * θ.im ^ 2 * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2 := by
      have h1 : (11 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ +
          2 * θ.im * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖) ^ 2 ≤
          242 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2 +
            8 * θ.im ^ 2 * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2 := by
        nlinarith [sq_nonneg (11 * ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ -
          2 * θ.im * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖)]
      refine (sq_le_sq' ?_ hb).trans h1
      linarith [norm_nonneg (oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) -
        (θ : ℂ)), norm_nonneg (quasiArithEstimator U f X n ω - (θ : ℂ)), θ.im_pos,
        norm_nonneg ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ)]
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
    linarith
  let EZ : Set Ω := {ω | R ≤ Zsq ω}
  let EA : Set Ω := {ω | RY ≤ A ω}
  let EB : Set Ω := {ω | RL ≤ B ω}
  let EA' : Set Ω := {ω | M ≤ A ω}
  let EB' : Set Ω := {ω | M ≤ B ω}
  have hEA'_sub : EA' ⊆ EA := fun ω hω ↦ (le_max_left RY RL).trans hω
  have hEB'_sub : EB' ⊆ EB := fun ω hω ↦ (le_max_right RY RL).trans hω
  have hpt_ind : ∀ ω : Ω,
      EZ.indicator Zsq ω ≤ 244 * EA'.indicator A ω + 244 * EB'.indicator B ω := fun ω ↦ by
    by_cases hEZ : ω ∈ EZ
    · rw [Set.indicator_of_mem hEZ]
      have hR_le : 484 * M ≤ Zsq ω := hEZ
      by_cases hMA : M ≤ A ω
      · rw [Set.indicator_of_mem hMA]
        by_cases hMB : M ≤ B ω
        · rw [Set.indicator_of_mem hMB]
          linarith [hpt ω, hA_nn ω, hB_nn ω]
        · rw [Set.indicator_of_notMem hMB]
          have hB_lt : B ω < M := lt_of_not_ge hMB
          linarith [hpt ω, hA_nn ω, hB_nn ω]
      · rw [Set.indicator_of_notMem hMA]
        have hA_lt : A ω < M := lt_of_not_ge hMA
        have hMB : M ≤ B ω := by
          by_contra hnotB
          have hB_lt : B ω < M := lt_of_not_ge hnotB
          linarith [hpt ω]
        rw [Set.indicator_of_mem hMB]
        linarith [hpt ω, hA_nn ω, hB_nn ω]
    · rw [Set.indicator_of_notMem hEZ]
      have ha : 0 ≤ EA'.indicator A ω := Set.indicator_nonneg (fun u _ ↦ hA_nn u) ω
      have hb : 0 ≤ EB'.indicator B ω := Set.indicator_nonneg (fun u _ ↦ hB_nn u) ω
      linarith
  have hA_int : Integrable A P := by
    have h0 : Integrable (fun ω ↦ ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
      simpa [Real.rpow_two] using (hYn.sub (memLp_const (θ : ℂ))).integrable_norm_rpow'
    exact h0.const_mul (n : ℝ)
  have hB_int : Integrable B P := by
    refine Integrable.of_bound ?_ (4 * θ.im ^ 2 * (n : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    · have hcay_m : Measurable (fun x : ℝ ↦ cayleyKernel (x : ℂ) θ) := by
        have hc : Continuous (fun x : ℝ ↦
            ((x : ℂ) - (θ : ℂ)) / ((x : ℂ) - starRingEnd ℂ (θ : ℂ))) :=
          (Complex.continuous_ofReal.sub continuous_const).div
            (Complex.continuous_ofReal.sub continuous_const) fun x ↦ ofReal_sub_conj_ne_zero x θ
        exact (hc.congr fun x ↦ (cayleyKernel_apply (x : ℂ) θ).symm).measurable
      have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin n, cayleyKernel (X j.1 ω : ℂ) θ) P :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          hcay_m.comp_aemeasurable (hlaw j.1).aemeasurable
      exact (((hsum.const_mul _).norm.pow_const 2).const_mul _).aestronglyMeasurable
    · dsimp [B]
      rw [abs_of_nonneg (by positivity)]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hu_le : ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖
          _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖cayleyKernel (X j ω : ℂ) θ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = 1 := by simp [norm_cayleyKernel_ofReal, hn_pos.ne']
      have hu_sq : ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ)]
      calc 4 * θ.im ^ 2 * (n : ℝ) * ‖(n : ℂ)⁻¹ * ∑ j : Fin n, cayleyKernel (X j ω : ℂ) θ‖ ^ 2
        _ ≤ 4 * θ.im ^ 2 * (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = 4 * θ.im ^ 2 * (n : ℝ) := mul_one _
  have hZ_int : Integrable Zsq P := by
    have h0 : Integrable (fun ω ↦ ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
      simpa [Real.rpow_two] using (hZn.sub (memLp_const (θ : ℂ))).integrable_norm_rpow'
    exact h0.const_mul (n : ℝ)
  have hEZ_nm : NullMeasurableSet EZ P :=
    nullMeasurableSet_le aemeasurable_const hZ_int.aestronglyMeasurable.aemeasurable
  have hEA'_nm : NullMeasurableSet EA' P :=
    nullMeasurableSet_le aemeasurable_const hA_int.aestronglyMeasurable.aemeasurable
  have hEB'_nm : NullMeasurableSet EB' P :=
    nullMeasurableSet_le aemeasurable_const hB_int.aestronglyMeasurable.aemeasurable
  have hind_eq : ∀ {S : Set Ω} {f₀ : Ω → ℝ}, NullMeasurableSet S P →
      ∫ ω, S.indicator f₀ ω ∂P = ∫ ω in S, f₀ ω ∂P := by
    intro S f₀ ⟨T, hTm, hST⟩
    rw [integral_congr_ae (indicator_ae_eq_of_ae_eq_set hST), integral_indicator hTm,
      setIntegral_congr_set hST.symm]
  have hZ_ind_int : Integrable (EZ.indicator Zsq) P := hZ_int.indicator₀ hEZ_nm
  have hA_ind_int : Integrable (EA'.indicator A) P := hA_int.indicator₀ hEA'_nm
  have hB_ind_int : Integrable (EB'.indicator B) P := hB_int.indicator₀ hEB'_nm
  have hEA'_le : ∫ ω in EA', A ω ∂P ≤ ∫ ω in EA, A ω ∂P :=
    setIntegral_mono_set hA_int.integrableOn (ae_of_all _ hA_nn) hEA'_sub.eventuallySubset
  have hEB'_le : ∫ ω in EB', B ω ∂P ≤ ∫ ω in EB, B ω ∂P :=
    setIntegral_mono_set hB_int.integrableOn (ae_of_all _ hB_nn) hEB'_sub.eventuallySubset
  calc ∫ ω in EZ, Zsq ω ∂P
    _ = ∫ ω, EZ.indicator Zsq ω ∂P := (hind_eq hEZ_nm).symm
    _ ≤ ∫ ω, (244 * EA'.indicator A ω + 244 * EB'.indicator B ω) ∂P :=
      integral_mono hZ_ind_int ((hA_ind_int.const_mul 244).add (hB_ind_int.const_mul 244)) hpt_ind
    _ = 244 * ∫ ω in EA', A ω ∂P + 244 * ∫ ω in EB', B ω ∂P := by
      rw [integral_add (hA_ind_int.const_mul 244) (hB_ind_int.const_mul 244),
        integral_const_mul, integral_const_mul, hind_eq hEA'_nm, hind_eq hEB'_nm]
    _ ≤ 244 * ∫ ω in EA, A ω ∂P + 244 * ∫ ω in EB, B ω ∂P := by linarith
    _ ≤ 244 * (ε / 488) + 244 * (ε / 488) := by linarith
    _ = ε := by ring

/-- **Theorem 4.2 mean-square error limit (`\label{main-var}`, Section 4, lines 382–393, and
Section 6.3, lines 872–902)**: for **every** quasi-arithmetic generator `f` satisfying Eq. (4.5),
`lim_{n → ∞} n E[‖oneStepEstimator U f X n - θ‖²] = 4 * θ.im ^ 2`. -/
theorem tendsto_mul_mse_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P)
    (hvar : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ)))
  let S_Z : Matrix (Fin 2) (Fin 2) ℝ := (2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hSZ_psd : S_Z.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  let μZ := ProbabilityTheory.multivariateGaussian 0 S_Z
  have hV_td := tendstoInDistribution_oneStepEstimator (P' := μZ) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have hZ_Lp := eventually_memLp_oneStepEstimator hf θ (fun j ↦ (hlaw j).aemeasurable) hmem
  have hV_sq_eq : ∀ n : ℕ, ∀ ω : Ω,
      ‖V n ω‖ ^ 2 = (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 := fun n ω ↦ by
    dsimp [V]
    rw [norm_complexEquivEuclidean, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  let μs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    (@Measure.toProbabilityMeasure _ _ (P.map (V n))
      ((Measure.isProbabilityMeasure_map_iff (hV_td.forall_aemeasurable n)).mpr
        inferInstance)).toFiniteMeasure
  let μlim : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) :=
    (@Measure.toProbabilityMeasure _ _ μZ inferInstance).toFiniteMeasure
  have hμ_tend : Tendsto μs atTop (𝓝 μlim) := by
    have ht := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp hV_td.tendsto
    have hlim_id : (⟨μZ.map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
        ⟨μZ, inferInstance⟩ := Subtype.ext Measure.map_id
    rw [hlim_id] at ht
    exact ht.congr fun _ ↦ FiniteMeasure.toMeasure_injective rfl
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0 := fun x ↦ ‖x‖₊ ^ 2
  have hg_cont : Continuous g := continuous_nnNorm.pow 2
  have hg_enn_eq : ∀ x : EuclideanSpace ℝ (Fin 2), (g x : ℝ≥0∞) = ENNReal.ofReal (‖x‖ ^ 2) :=
    fun x ↦ by
      simp [g, ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm, eNorm_eq_nnNorm]
  have htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0,
      ∀ᶠ n in atTop, ∫⁻ x in {x | R ≤ g x}, g x ∂(μs n : Measure _) ≤ ε := by
    intro ε hε
    let δ : ℝ := (min ε 1).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_setIntegral_norm_oneStepEstimator_sub_sq_le
      hf θ hint2 hind hlaw hmem hvar hδ_pos
    let R : ℝ≥0 := ⟨R₀, hR₀_pos.le⟩
    refine ⟨R, ?_⟩
    filter_upwards [hZ_Lp, hR₀] with n hZn hn_R₀
    have hV_Lp : MemLp (V n) 2 P :=
      complexEquivEuclidean.toContinuousLinearMap.comp_memLp'
        ((hZn.sub (memLp_const (θ : ℂ))).const_mul _)
    have hsq_int : Integrable
        (fun ω ↦ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
      have h0 : Integrable (fun ω ↦ ‖V n ω‖ ^ 2) P := by
        simpa [Real.rpow_two] using hV_Lp.integrable_norm_rpow'
      simpa only [hV_sq_eq] using h0
    have hcoe : (μs n : Measure _) = P.map (V n) := rfl
    have hmeas_S : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | R ≤ g x} :=
      measurableSet_le measurable_const hg_cont.measurable
    have hset_eq : V n ⁻¹' {x | R ≤ g x} =
        {ω | R₀ ≤ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, ← NNReal.coe_le_coe]
      change R₀ ≤ ‖V n ω‖ ^ 2 ↔ _
      rw [hV_sq_eq]
    rw [hcoe, Measure.restrict_map_of_aemeasurable (hV_td.forall_aemeasurable n) hmeas_S,
      lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
        (hV_td.forall_aemeasurable n).restrict,
      hset_eq]
    have hlint_eq :
        (∫⁻ ω in {ω | R₀ ≤ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2},
          (g (V n ω) : ℝ≥0∞) ∂P) =
        ENNReal.ofReal
          (∫ ω in {ω | R₀ ≤ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2},
            (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int.integrableOn
        (ae_of_all _ fun _ ↦ by positivity)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← hV_sq_eq, hg_enn_eq]
    rw [hlint_eq]
    calc ENNReal.ofReal
          (∫ ω in {ω | R₀ ≤ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2},
            (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P)
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hn_R₀
      _ = min ε 1 := ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
      _ ≤ ε := min_le_left _ _
  have ht_lint := TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hg_cont hμ_tend htail
  have hlim_sq : (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂μZ) = 4 * θ.im ^ 2 := by
    have hdec := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      μZ IsGaussian.memLp_two_id 0
    simp only [μZ, sub_zero, ProbabilityTheory.integral_id_multivariateGaussian, norm_zero,
      zero_pow two_ne_zero, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hSZ_psd, S_Z, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at hdec
    linarith
  have hg_lim_val : (∫⁻ x, (g x : ℝ≥0∞) ∂(μlim : Measure _)) = ENNReal.ofReal (4 * θ.im ^ 2) := by
    have hcoe : (μlim : Measure _) = μZ := rfl
    have hZ_sq_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) μZ := by
      simpa [Real.rpow_two] using IsGaussian.memLp_two_id.integrable_norm_rpow'
    rw [hcoe, ← hlim_sq,
      ofReal_integral_eq_lintegral_ofReal hZ_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ hg_enn_eq x
  rw [hg_lim_val] at ht_lint
  have htoReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht_lint
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  refine htoReal.congr' ?_
  filter_upwards [hZ_Lp] with n hZn
  have hZ_sq_int : Integrable
      (fun ω ↦ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
    have h0 : Integrable (fun ω ↦ ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
      simpa [Real.rpow_two] using (hZn.sub (memLp_const (θ : ℂ))).integrable_norm_rpow'
    exact h0.const_mul (n : ℝ)
  have hcoe : (μs n : Measure _) = P.map (V n) := rfl
  dsimp only [Function.comp_apply]
  rw [hcoe, lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
    (hV_td.forall_aemeasurable n)]
  have hlint_eq :
      (∫⁻ ω, (g (V n ω) : ℝ≥0∞) ∂P) =
        ENNReal.ofReal ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) := by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hZ_sq_int (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← hV_sq_eq, hg_enn_eq]
  rw [hlint_eq, ENNReal.toReal_ofReal
    (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ sq_nonneg _))]

/-- **Theorem 4.2 exact asymptotic variance limit (`\label{main-var}`, Section 4, lines 382–393,
and Section 6.3, lines 872–902)**: for **every** quasi-arithmetic generator `f` satisfying
Eq. (4.5), `lim_{n → ∞} n * complexVariance (oneStepEstimator U f X n) P = 4 * θ.im ^ 2`. -/
theorem tendsto_mul_complexVariance_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P)
    (hvar : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance (oneStepEstimator U f X n) P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have hmse := tendsto_mul_mse_oneStepEstimator hf θ hint2 hind hlaw hmem hvar
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    complexEquivEuclidean (((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ)))
  let μZ := ProbabilityTheory.multivariateGaussian 0
    ((2 * θ.im ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hV_td := tendstoInDistribution_oneStepEstimator (P' := μZ) (Z := id) hf θ hint2 hind hlaw
    ⟨aemeasurable_id, Measure.map_id⟩
  have hZ_Lp := eventually_memLp_oneStepEstimator hf θ (fun j ↦ (hlaw j).aemeasurable) hmem
  have hV_Lp : ∀ᶠ n in atTop, MemLp (V n) 2 P :=
    hZ_Lp.mono fun n hZn ↦ complexEquivEuclidean.toContinuousLinearMap.comp_memLp'
      ((hZn.sub (memLp_const (θ : ℂ))).const_mul _)
  have hV_bnd : ∀ᶠ n in atTop, ∫ ω, ‖V n ω‖ ^ 2 ∂P ≤ 4 * θ.im ^ 2 + 1 := by
    filter_upwards [hmse.eventually (gt_mem_nhds (lt_add_one (4 * θ.im ^ 2)))] with n hn
    have heq : (∫ ω, ‖V n ω‖ ^ 2 ∂P) =
        (n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp [V]
      rw [norm_complexEquivEuclidean, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hcoord : ∀ i : Fin 2, Tendsto (fun n ↦ ∫ ω, V n ω i ∂P) atTop (𝓝 0) := fun i ↦ by
    have ht := tendsto_integral_coord_of_sq_bound hV_td IsGaussian.memLp_two_id (by positivity)
      hV_Lp hV_bnd i
    have hz0 : (∫ z : EuclideanSpace ℝ (Fin 2), z i ∂μZ) = 0 := by
      have hc :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (IsGaussian.integrable_id (μ := μZ))
      change (∫ z, z i ∂μZ) = (∫ z, z ∂μZ) i at hc
      rw [hc, ProbabilityTheory.integral_id_multivariateGaussian, PiLp.zero_apply]
    have hlim_eq : (∫ ω' : EuclideanSpace ℝ (Fin 2), id ω' i ∂μZ) = 0 := hz0
    rwa [hlim_eq] at ht
  have hmean_norm_sq : Tendsto (fun n : ℕ ↦ ‖∫ ω, V n ω ∂P‖ ^ 2) atTop (𝓝 0) := by
    have h0 := hcoord 0
    have h1 := hcoord 1
    have hsum : Tendsto (fun n : ℕ ↦ (∫ ω, V n ω 0 ∂P) ^ 2 + (∫ ω, V n ω 1 ∂P) ^ 2)
        atTop (𝓝 (0 ^ 2 + 0 ^ 2)) := (h0.pow 2).add (h1.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hV_Lp] with n hn_Lp
    have hint_Vn : Integrable (V n) P := hn_Lp.integrable one_le_two
    have hc0 : (∫ ω, V n ω ∂P) 0 = ∫ ω, V n ω 0 ∂P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm hint_Vn).symm
    have hc1 : (∫ ω, V n ω ∂P) 1 = ∫ ω, V n ω 1 ∂P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).integral_comp_comm hint_Vn).symm
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), hc0, hc1]
    simp [Real.norm_eq_abs, sq_abs]
  have hdiff := hmse.sub hmean_norm_sq
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [hZ_Lp] with n hZn
  let Zs : Ω → ℂ := fun ω ↦ ((n : ℝ).sqrt : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))
  have hZs_Lp : MemLp Zs 2 P := (hZn.sub (memLp_const (θ : ℂ))).const_mul _
  have hmean_Zs : ∫ ω, V n ω ∂P = complexEquivEuclidean (∫ ω, Zs ω ∂P) :=
    complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm (hZs_Lp.integrable one_le_two)
  rw [hmean_Zs, norm_complexEquivEuclidean]
  have hdec := integral_norm_sub_sq_eq_complexVariance_add hZs_Lp 0
  simp only [sub_zero] at hdec
  rw [complexVariance_real_mul_sub hZn (n : ℝ).sqrt (θ : ℂ), Real.sq_sqrt (Nat.cast_nonneg n)]
    at hdec
  have heq : (∫ ω, ‖Zs ω‖ ^ 2 ∂P) =
      (n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp [Zs]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith

/-- **Theorem 4.2 `limsup` inequality (`\label{main-var}`, line 389)**: for every quasi-arithmetic
generator `f` satisfying Eq. (4.5),
`limsup_{n → ∞} ((n : ℝ) * complexVariance (oneStepEstimator U f X n) P) ≤ 4 * θ.im ^ 2`. -/
theorem limsup_mul_complexVariance_oneStepEstimator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    (hmem : ∀ᶠ n in atTop, MemLp (quasiArithEstimator U f X n) 2 P)
    (hvar : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2))) :
    atTop.limsup (fun n : ℕ ↦ (n : ℝ) * complexVariance (oneStepEstimator U f X n) P) ≤
      4 * θ.im ^ 2 :=
  (tendsto_mul_complexVariance_oneStepEstimator hf θ hint2 hind hlaw hmem hvar).limsup_eq.le

/-- Unconditional Theorem 4.2 MSE efficiency (`lim_{n → ∞} n E[‖Z_n - θ‖²] = 4 Im(θ)²`) for the
shifted logarithm generator `shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem tendsto_mul_mse_oneStepEstimator_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℂ} (hγ : γ ∈ closedUHP) (θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * ∫ ω, ‖oneStepEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω - (θ : ℂ)‖ ^ 2
          ∂P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  exact tendsto_mul_mse_oneStepEstimator (isQuasiArithmeticGenerator_shiftedLogGen hγ) θ
    (integrable_norm_sq_shiftedLogGen hγ θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_shiftedLogGen hγ hind hlaw)
    (tendsto_mul_complexVariance_shiftedLogGen hγ hind hlaw)

/-- Unconditional Theorem 4.2 variance efficiency
(`lim_{n → ∞} n Var(Z_n) = 4 Im(θ)²`) for `shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem tendsto_mul_complexVariance_oneStepEstimator_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℂ} (hγ : γ ∈ closedUHP) (θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * complexVariance (oneStepEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n) P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  exact tendsto_mul_complexVariance_oneStepEstimator (isQuasiArithmeticGenerator_shiftedLogGen hγ)
    θ (integrable_norm_sq_shiftedLogGen hγ θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_shiftedLogGen hγ hind hlaw)
    (tendsto_mul_complexVariance_shiftedLogGen hγ hind hlaw)

/-- Unconditional Theorem 4.2 MSE efficiency (`lim_{n → ∞} n E[‖Z_n - θ‖²] = 4 Im(θ)²`) for the
Cayley generator `cayleyGen β` (`β : ℍ`). -/
theorem tendsto_mul_mse_oneStepEstimator_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          ∫ ω, ‖oneStepEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n ω - (θ : ℂ)‖ ^ 2
            ∂P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  exact tendsto_mul_mse_oneStepEstimator (isQuasiArithmeticGenerator_cayleyGen β) θ
    (integrable_norm_sq_cayleyGen β θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_cayleyGen β hind hlaw)
    (tendsto_mul_complexVariance_cayleyGen β hind hlaw)

/-- Unconditional Theorem 4.2 variance efficiency
(`lim_{n → ∞} n Var(Z_n) = 4 Im(θ)²`) for `cayleyGen β` (`β : ℍ`). -/
theorem tendsto_mul_complexVariance_oneStepEstimator_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          complexVariance
            (oneStepEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n) P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  exact tendsto_mul_complexVariance_oneStepEstimator (isQuasiArithmeticGenerator_cayleyGen β) θ
    (integrable_norm_sq_cayleyGen β θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_cayleyGen β hind hlaw)
    (tendsto_mul_complexVariance_cayleyGen β hind hlaw)

/-- Unconditional Theorem 4.2 MSE efficiency (`lim_{n → ∞} n E[‖Z_n - θ‖²] = 4 Im(θ)²`) for the
shifted reciprocal generator `shiftedInvGen γ` (`γ : ℍ`). -/
theorem tendsto_mul_mse_oneStepEstimator_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (γ θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          ∫ ω,
            ‖oneStepEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X n ω - (θ : ℂ)‖ ^
              2 ∂P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  exact tendsto_mul_mse_oneStepEstimator (isQuasiArithmeticGenerator_shiftedInvGen γ) θ
    (integrable_norm_sq_shiftedInvGen γ θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_shiftedInvGen γ hind hlaw)
    (tendsto_mul_complexVariance_shiftedInvGen γ hind hlaw)

/-- Unconditional Theorem 4.2 variance efficiency
(`lim_{n → ∞} n Var(Z_n) = 4 Im(θ)²`) for `shiftedInvGen γ` (`γ : ℍ`). -/
theorem tendsto_mul_complexVariance_oneStepEstimator_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (γ θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          complexVariance
            (oneStepEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X n) P)
      atTop (𝓝 (4 * θ.im ^ 2)) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  exact tendsto_mul_complexVariance_oneStepEstimator (isQuasiArithmeticGenerator_shiftedInvGen γ) θ
    (integrable_norm_sq_shiftedInvGen γ θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_shiftedInvGen γ hind hlaw)
    (tendsto_mul_complexVariance_shiftedInvGen γ hind hlaw)

end Papers.arxiv_2104_06112

