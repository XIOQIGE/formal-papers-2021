module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Bochner.LevyInversion
public import PaperLib.Probability.Independence.InfiniteConvolution.Basic
public import Papers.arxiv_2104_06807.OuterInterference

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Limiting Outer-Interference Probability Law and Stretched-Exponential Decay

Constructs the genuine limiting probability measure `outerInterferenceLaw p : Measure ℝ` for the
outer-cluster interference $P_{I_2}$ (`main.tex` Section III, Proposition 5, `\label{outside}`, and
Appendix E, `\label{proof_outside}`) via Lévy's continuity theorem for countable independent
convolutions (`MeasureTheory.infiniteConv`), and establishes stretched-exponential frequency decay,
$L^1(\mathbb{R})$ integrability of `outerInterferenceCFCorr p`, atomlessness
(`NullSingletonClass (outerInterferenceLaw p)`), and almost-sure nonnegativity
(`outerInterferenceLaw p (Set.Iio 0) = 0`).

## Main declarations

* `Papers.«arxiv-2104.06807».outerBandSliceLaw`, `Papers.«arxiv-2104.06807».outerBandLaw`,
  `Papers.«arxiv-2104.06807».outerInterferenceLaw`:
  unit-width annular compound-Poisson laws on $(r_1 + k, r_1 + k + 1]$, per-band infinite
  convolutions $P_{I_2, n}$, and the full outer-interference law $P_{I_2} = \sum_{n=1}^\infty
  P_{I_2, n}$.
* `Papers.«arxiv-2104.06807».isProbabilityMeasure_outerBandLaw`,
  `Papers.«arxiv-2104.06807».outerBandLaw_Iio_zero`,
  `Papers.«arxiv-2104.06807».charFun_outerBandLaw`:
  each per-band infinite convolution `outerBandLaw p n` is a probability measure on `ℝ` supported
  on `[0, ∞)` with characteristic function `exp (outerBandExponent p n t)` for $n \ge 1$.
* `Papers.«arxiv-2104.06807».isProbabilityMeasure_outerInterferenceLaw`,
  `Papers.«arxiv-2104.06807».charFun_outerInterferenceLaw`:
  `outerInterferenceLaw p` is a probability measure on `ℝ` whose characteristic function equals
  `outerInterferenceCFCorr p`.
* `Papers.«arxiv-2104.06807».outerInterferenceLaw_Iio_zero`,
  `Papers.«arxiv-2104.06807».outerInterferenceLaw_Iic_zero`:
  `outerInterferenceLaw p` assigns zero mass to `(-∞, 0)` and `(-∞, 0]`.
* `Papers.«arxiv-2104.06807».outerInterferenceDecayConst`,
  `Papers.«arxiv-2104.06807».outerInterferenceDecayConst_pos`,
  `Papers.«arxiv-2104.06807».norm_outerInterferenceCFCorr_le_exp_neg_rpow`,
  `Papers.«arxiv-2104.06807».integrable_outerInterferenceCFCorr`,
  `Papers.«arxiv-2104.06807».nullSingletonClass_outerInterferenceLaw`:
  strictly positive decay rate $c > 0$, stretched-exponential decay
  $|\phi_{P_{I_2}}^{\mathrm{corr}}(t)| \le \exp(-c |t|^{2/\alpha})$ for large $|t|$, global
  $L^1(\mathbb{R})$ integrability of `outerInterferenceCFCorr p`, and atomlessness of
  `outerInterferenceLaw p`.
* `Papers.«arxiv-2104.06807».norm_one_sub_outerInterferenceCFCorr_le`:
  Lipschitz bound `‖1 - outerInterferenceCFCorr p t‖ ≤ C * |t|` near $t = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Real Topology

/-! ### Support Nonnegativity Helpers -/

private lemma conv_Iio_zero_eq_zero {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    (μ ∗ ν) (Set.Iio 0) = 0 := by
  have haeμ : ∀ᵐ x ∂μ, 0 ≤ x :=
    ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) hμ)
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio,
    Measure.prod_apply (measurable_add measurableSet_Iio)]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (measurable_add measurableSet_Iio))).mpr ?_
  filter_upwards [haeμ] with x hx
  exact measure_mono_null (fun y hy ↦ show y < 0 by change x + y < 0 at hy; linarith) hν

private lemma convolutionPower_Iio_zero_eq_zero {μ : Measure ℝ} [SFinite μ]
    (hμ : μ (Set.Iio 0) = 0) :
    ∀ k : ℕ, μ.convolutionPower k (Set.Iio 0) = 0
  | 0 => by simp [Measure.convolutionPower_zero]
  | k + 1 => by
      rw [Measure.convolutionPower_succ]
      exact conv_Iio_zero_eq_zero (convolutionPower_Iio_zero_eq_zero hμ k) hμ

private lemma seqConv_Iio_zero_eq_zero {η : ℕ → Measure ℝ} [∀ k, SFinite (η k)]
    (hη : ∀ k, η k (Set.Iio 0) = 0) :
    ∀ N : ℕ, seqConv η N (Set.Iio 0) = 0
  | 0 => by simp [seqConv_zero]
  | N + 1 => by
      rw [seqConv_succ]
      exact conv_Iio_zero_eq_zero (seqConv_Iio_zero_eq_zero hη N) (hη N)

private lemma hasInfiniteConv_Iio_zero_eq_zero {η : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hconv : HasInfiniteConv η μ) (hη : ∀ k, η k (Set.Iio 0) = 0) :
    μ (Set.Iio 0) = 0 := by
  have hprob_η : ∀ k, IsProbabilityMeasure (η k) := hconv.isProbabilityMeasure_factor
  have hprob_μ : IsProbabilityMeasure μ := hconv.isProbabilityMeasure_limit
  let P : Measure (ℕ → ℝ) := Measure.infinitePi η
  have hlaw := hasLaw_limUnder_of_hasInfiniteConv (X := fun k (ω : ℕ → ℝ) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
    (fun k ↦ Measure.infinitePi_map_eval η k) hconv
  have hae_nn_coord : ∀ᵐ ω ∂P, ∀ k, 0 ≤ ω k := by
    rw [ae_all_iff]
    intro k
    have hk : ∀ᵐ x ∂P.map (fun ω : ℕ → ℝ ↦ ω k), 0 ≤ x := by
      rw [Measure.infinitePi_map_eval η k, ae_iff]
      have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by
        ext a
        simp
      rw [hset]
      exact hη k
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ici).mp hk
  have hae_conv := ae_exists_tendsto_of_hasInfiniteConv (X := fun k (ω : ℕ → ℝ) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
    (fun k ↦ Measure.infinitePi_map_eval η k) hconv
  have hae_nn : ∀ᵐ ω ∂P, 0 ≤ limUnder atTop (fun N ↦ ∑ k ∈ Finset.range N, ω k) := by
    filter_upwards [hae_nn_coord, hae_conv] with ω hω ⟨s, hs⟩
    rw [hs.limUnder_eq]
    exact ge_of_tendsto hs (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hω k)
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio]
  exact measure_mono_null (fun ω hω ↦ not_le.mpr hω) (ae_iff.mp hae_nn)

private lemma outerRRHInterfLaw_Iio_zero (p : CRANParameters) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    outerRRHInterfLaw p r n (Set.Iio 0) = 0 := by
  have _ : IsProbabilityMeasure (servingRRHCountTruncLaw p) :=
    isProbabilityMeasure_servingRRHCountTruncLaw p
  have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
    isProbabilityMeasure_outerUserInterfLaw hr
  have huser : outerUserInterfLaw p r (Set.Iio 0) = 0 := by
    rw [outerUserInterfLaw_def,
      Measure.bind_apply measurableSet_Iio Measurable.of_discrete.aemeasurable]
    refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr (ae_of_all _ fun m ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [outerUserInterfKernel_def]
    split_ifs with hm
    · simp
    · exact measure_mono_null Set.Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero _ _)
  rw [outerRRHInterfLaw_def]
  exact convolutionPower_Iio_zero_eq_zero huser n

/-! ### Unit-Width Annular Compound-Poisson Slices and Band Convolutions -/

/-- Inner radius $a_k = r_1 + k$ of the $k$-th unit-width outer annular shell. -/
def shellRadius (p : CRANParameters) (k : ℕ) : ℝ :=
  p.coopRadius + (k : ℝ)

/-- Definitional unfolding of `shellRadius`. -/
theorem shellRadius_def (p : CRANParameters) (k : ℕ) :
    shellRadius p k = p.coopRadius + (k : ℝ) := by rfl

private lemma shellRadius_pos (p : CRANParameters) (k : ℕ) : 0 < shellRadius p k := by
  rw [shellRadius_def]
  linarith [p.coopRadius_pos, Nat.cast_nonneg (α := ℝ) k]

private lemma shellRadius_lt_succ (p : CRANParameters) (k : ℕ) :
    shellRadius p k < shellRadius p (k + 1) := by
  rw [shellRadius_def, shellRadius_def]
  push_cast
  linarith


/-- Compound-Poisson shot-noise law on the $k$-th unit-width annular shell
$(r_1 + k, r_1 + k + 1]$ for the $n$-th thinned RRH band $\widetilde{\Psi}_{R, n}$. -/
def outerBandSliceLaw (p : CRANParameters) (n k : ℕ) : Measure ℝ :=
  let a := shellRadius p k
  let b := shellRadius p (k + 1)
  let rate : ℝ≥0 := (Real.pi * (b ^ 2 - a ^ 2) * thinnedRRHDensity p n).toNNReal
  let jumpLaw : Measure ℝ := (annulusRadialMeasure a b).bind
    (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
  TauCeti.Probability.compoundPoissonMeasure rate jumpLaw

/-- Definitional unfolding of `outerBandSliceLaw`. -/
theorem outerBandSliceLaw_def (p : CRANParameters) (n k : ℕ) :
    outerBandSliceLaw p n k =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.pi * (shellRadius p (k + 1) ^ 2 - shellRadius p k ^ 2) *
          thinnedRRHDensity p n).toNNReal
        ((annulusRadialMeasure (shellRadius p k) (shellRadius p (k + 1))).bind
          (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)) := by rfl

private lemma isProbabilityMeasure_if_pos_outerRRHInterfLaw (p : CRANParameters) (n : ℕ)
    (r : ℝ) :
    IsProbabilityMeasure (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) := by
  split_ifs with hr
  · have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
      isProbabilityMeasure_outerUserInterfLaw hr
    exact Measure.isProbabilityMeasure_convolutionPower _ n
  · infer_instance

private lemma isProbabilityMeasure_outerBandSliceLaw (p : CRANParameters) (n k : ℕ) :
    IsProbabilityMeasure (outerBandSliceLaw p n k) := by
  rw [outerBandSliceLaw_def]
  have ha := shellRadius_pos p k
  have hab := shellRadius_lt_succ p k
  have _ : IsProbabilityMeasure (annulusRadialMeasure (shellRadius p k) (shellRadius p (k + 1))) :=
    isProbabilityMeasure_annulusRadialMeasure ha.le hab
  have hK_meas := measurable_if_pos_outerRRHInterfLaw p n
  have _ : IsProbabilityMeasure
      ((annulusRadialMeasure (shellRadius p k) (shellRadius p (k + 1))).bind
        (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)) :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable
      (ae_of_all _ (isProbabilityMeasure_if_pos_outerRRHInterfLaw p n))
  infer_instance

private lemma outerBandSliceLaw_Iio_zero (p : CRANParameters) (n k : ℕ) :
    outerBandSliceLaw p n k (Set.Iio 0) = 0 := by
  rw [outerBandSliceLaw_def]
  let jumpLaw : Measure ℝ := (annulusRadialMeasure (shellRadius p k) (shellRadius p (k + 1))).bind
    (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
  have hK_meas := measurable_if_pos_outerRRHInterfLaw p n
  have ha := shellRadius_pos p k
  have hab := shellRadius_lt_succ p k
  have _ : IsProbabilityMeasure (annulusRadialMeasure (shellRadius p k) (shellRadius p (k + 1))) :=
    isProbabilityMeasure_annulusRadialMeasure ha.le hab
  have _ : IsProbabilityMeasure jumpLaw :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable
      (ae_of_all _ (isProbabilityMeasure_if_pos_outerRRHInterfLaw p n))
  have hjump_Iio : jumpLaw (Set.Iio 0) = 0 := by
    dsimp only [jumpLaw]
    rw [Measure.bind_apply measurableSet_Iio hK_meas.aemeasurable]
    refine (lintegral_eq_zero_iff
      ((Measure.measurable_coe measurableSet_Iio).comp hK_meas)).mpr (ae_of_all _ fun r ↦ ?_)
    dsimp only [Function.comp_apply, Pi.zero_apply]
    split_ifs with hr
    · exact outerRRHInterfLaw_Iio_zero p hr n
    · simp
  rw [TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum]
  refine tsum_eq_zero_iff.mpr fun m ↦ ?_
  rw [convolutionPower_Iio_zero_eq_zero hjump_Iio m, mul_zero]

private lemma charFun_outerBandSliceLaw (p : CRANParameters) (n k : ℕ) (t : ℝ) :
    charFun (outerBandSliceLaw p n k) t =
      Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
        ∫ r in shellRadius p k..shellRadius p (k + 1), outerBandIntegrand p n t r) := by
  let a := shellRadius p k
  let b := shellRadius p (k + 1)
  have ha : 0 < a := shellRadius_pos p k
  have hab : a < b := shellRadius_lt_succ p k
  have _ : IsProbabilityMeasure (annulusRadialMeasure a b) :=
    isProbabilityMeasure_annulusRadialMeasure ha.le hab
  have hK_meas := measurable_if_pos_outerRRHInterfLaw p n
  have hK_prob := isProbabilityMeasure_if_pos_outerRRHInterfLaw p n
  let jumpLaw : Measure ℝ := (annulusRadialMeasure a b).bind
    (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
  have _ : IsProbabilityMeasure jumpLaw :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable (ae_of_all _ hK_prob)
  have hae_Icc : ∀ᵐ r ∂annulusRadialMeasure a b, r ∈ Set.Icc a b := by
    change (annulusRadialMeasure a b) (Set.Icc a b)ᶜ = 0
    rw [annulusRadialMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self]
    simp
  have hjump_cf : charFun jumpLaw t =
      ∫ r in a..b, (outerUserInterfCFCorr p r t ^ n) * ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ) := by
    dsimp only [jumpLaw]
    rw [Measure.charFun_bind (annulusRadialMeasure a b) hK_meas.aemeasurable t]
    have hae_cf :
        (fun r : ℝ ↦ charFun (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) t) =ᵐ[
          annulusRadialMeasure a b]
        fun r : ℝ ↦ outerUserInterfCFCorr p r t ^ n := by
      filter_upwards [hae_Icc] with r hr_mem
      have hr_pos : 0 < r := ha.trans_le hr_mem.1
      rw [ite_eq_left hr_pos, charFun_outerRRHInterfLaw hr_pos n t]
    rw [integral_congr_ae hae_cf]
    exact integral_annulusRadialMeasure ha.le hab
  let rate : ℝ≥0 := (Real.pi * (b ^ 2 - a ^ 2) * thinnedRRHDensity p n).toNNReal
  rw [outerBandSliceLaw_def]
  change charFun (TauCeti.Probability.compoundPoissonMeasure rate jumpLaw) t =
    Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
      ∫ r in a..b, outerBandIntegrand p n t r)
  rw [TauCeti.Probability.charFun_compoundPoissonMeasure rate jumpLaw t, hjump_cf]
  congr 1
  have h1 : (1 : ℂ) = ∫ r in a..b, ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ) := by
    have hreal : ∫ r in a..b, annulusRadialPDF a b r = 1 :=
      intervalIntegral_annulusRadialPDF ha.le hab
    have hcongr : ∫ r in a..b, annulusRadialPDF a b r = ∫ r in a..b, 2 * r / (b ^ 2 - a ^ 2) := by
      refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hr_mem
      rw [annulusRadialPDF_def, ite_eq_left hr_mem]
    rw [hcongr] at hreal
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_one]
  have hpdf_cont : ContinuousOn (fun r : ℝ ↦ ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ))
      (Set.Icc a b) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    simp_rw [div_eq_mul_inv]
    exact (continuousOn_const.mul continuousOn_id).mul continuousOn_const
  have hint_cf : IntervalIntegrable
      (fun r : ℝ ↦ (outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    exact ((((continuousOn_outerUserInterfCFCorr p t).mono
      (fun r (hr_mem : r ∈ Set.Icc a b) ↦ ha.trans_le hr_mem.1)).pow n)).mul hpdf_cont
  have hint_one : IntervalIntegrable
      (fun r : ℝ ↦ ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    exact hpdf_cont
  have hsub : (∫ r in a..b, (outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) - 1 =
      -(∫ r in a..b, (1 - outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) := by
    calc (∫ r in a..b, (outerUserInterfCFCorr p r t ^ n) *
          ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) - 1
      _ = (∫ r in a..b, (outerUserInterfCFCorr p r t ^ n) *
            ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) -
          ∫ r in a..b, ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ) := by rw [← h1]
      _ = ∫ r in a..b, ((outerUserInterfCFCorr p r t ^ n) *
            ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ) -
            ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) :=
          (intervalIntegral.integral_sub hint_cf hint_one).symm
      _ = -(∫ r in a..b, (1 - outerUserInterfCFCorr p r t ^ n) *
            ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          ring_nf
  have harea : 0 < b ^ 2 - a ^ 2 := by nlinarith [ha, hab]
  have hden_ne : (b : ℂ) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast harea.ne'
  have hfactor : ∫ r in a..b, (1 - outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (b ^ 2 - a ^ 2) : ℝ) : ℂ) =
      ((2 / (b ^ 2 - a ^ 2) : ℝ) : ℂ) * ∫ r in a..b, outerBandIntegrand p n t r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [outerBandIntegrand_def]
    push_cast
    ring_nf
  have hrate : (rate : ℝ) = Real.pi * (b ^ 2 - a ^ 2) * thinnedRRHDensity p n :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg Real.pi_pos.le harea.le)
      (thinnedRRHDensity_nonneg p n))
  rw [hsub, hfactor, hrate]
  push_cast
  field_simp [hden_ne]

/-- Probability law on `ℝ` for the $n$-th thinned band's outer interference $P_{I_2, n}$
(`main.tex` eq. (42)), defined as the countable independent convolution of `outerBandSliceLaw`
across all unit-width shells $k \in \mathbb{N}$ (for $n \ge 1$, and $\delta_0$ at $n = 0$). -/
def outerBandLaw (p : CRANParameters) (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0 else infiniteConv (outerBandSliceLaw p n)

/-- Definitional unfolding of `outerBandLaw`. -/
theorem outerBandLaw_def (p : CRANParameters) (n : ℕ) :
    outerBandLaw p n =
      if n = 0 then Measure.dirac 0 else infiniteConv (outerBandSliceLaw p n) := by rfl

private lemma norm_outerBandExponent_le (p : CRANParameters) (n : ℕ) (t : ℝ) :
    ‖outerBandExponent p n t‖ ≤
      (2 * Real.pi * p.lambdaR * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) *
        (userCountPMF p n * (n : ℝ)) * |t| := by
  have hexp : 1 - p.pathLossExp < -1 := by linarith [p.two_lt_pathLossExp]
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (1 - p.pathLossExp)) (Set.Ioi p.coopRadius) :=
    integrableOn_Ioi_rpow_of_lt hexp p.coopRadius_pos
  have hint_bd : ‖∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r‖ ≤
      (n : ℝ) * |t| * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ (n : ℝ) * |t| * r ^ (1 - p.pathLossExp))
        (Set.Ioi p.coopRadius) := hint_rpow.const_mul ((n : ℝ) * |t|)
    calc ‖∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r‖
      _ ≤ ∫ r in Set.Ioi p.coopRadius, ‖outerBandIntegrand p n t r‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Set.Ioi p.coopRadius, (n : ℝ) * |t| * r ^ (1 - p.pathLossExp) := by
          refine setIntegral_mono_on (integrableOn_outerBandIntegrand p n t).norm hdom
            measurableSet_Ioi fun r hr ↦ ?_
          have hr_pos : 0 < r := p.coopRadius_pos.trans hr
          rw [outerBandIntegrand_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr_pos]
          calc ‖(1 : ℂ) - outerUserInterfCFCorr p r t ^ n‖ * r
            _ ≤ ((n : ℝ) * ‖(1 : ℂ) - outerUserInterfCFCorr p r t‖) * r :=
                mul_le_mul_of_nonneg_right
                  (norm_one_sub_pow_le (norm_outerUserInterfCFCorr_le_one hr_pos t) n) hr_pos.le
            _ ≤ ((n : ℝ) * (|t| * r ^ (-p.pathLossExp))) * r :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (norm_one_sub_outerUserInterfCFCorr_le hr_pos t)
                    (Nat.cast_nonneg n)) hr_pos.le
            _ = (n : ℝ) * |t| * (r ^ (-p.pathLossExp) * r) := by ring
            _ = (n : ℝ) * |t| * r ^ (1 - p.pathLossExp) := by
                congr 1
                have h1 : r ^ (-p.pathLossExp) * r ^ (1 : ℝ) = r ^ (-p.pathLossExp + 1) :=
                  (Real.rpow_add hr_pos (-p.pathLossExp) 1).symm
                rw [Real.rpow_one] at h1
                rw [h1]
                ring_nf
      _ = (n : ℝ) * |t| * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp) :=
          integral_const_mul _ _
  have hcoeff_nn : 0 ≤ 2 * Real.pi * thinnedRRHDensity p n :=
    mul_nonneg (by positivity) (thinnedRRHDensity_nonneg p n)
  rw [outerBandExponent_def, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hcoeff_nn]
  calc 2 * Real.pi * thinnedRRHDensity p n *
        ‖∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r‖
    _ ≤ 2 * Real.pi * thinnedRRHDensity p n *
          ((n : ℝ) * |t| * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) :=
        mul_le_mul_of_nonneg_left hint_bd hcoeff_nn
    _ = (2 * Real.pi * p.lambdaR * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) *
          (userCountPMF p n * (n : ℝ)) * |t| := by
        rw [thinnedRRHDensity_def]
        ring

private lemma continuousAt_exp_outerBandExponent_zero (p : CRANParameters) (n : ℕ) :
    ContinuousAt (fun t : ℝ ↦ Complex.exp (outerBandExponent p n t)) 0 := by
  have hexp0 : outerBandExponent p n 0 = 0 := by
    rw [outerBandExponent_def]
    have hint0 : ∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n 0 r = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [outerBandIntegrand_def, outerUserInterfCFCorr_zero (p.coopRadius_pos.trans hr),
        one_pow, sub_self, zero_mul]
    simp [hint0]
  have htend : Tendsto (fun t : ℝ ↦ outerBandExponent p n t) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun t ↦ norm_outerBandExponent_le p n t) ?_
    have h0 := (tendsto_const_nhds (x :=
        (2 * Real.pi * p.lambdaR * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) *
          (userCountPMF p n * (n : ℝ)))).mul
      ((continuous_abs (G := ℝ)).tendsto (0 : ℝ))
    simpa using h0
  rw [ContinuousAt, hexp0]
  exact (Complex.continuous_exp.tendsto 0).comp htend

private lemma tendsto_prod_charFun_outerBandSliceLaw (p : CRANParameters) (n : ℕ) (t : ℝ) :
    Tendsto (fun K : ℕ ↦ ∏ k ∈ Finset.range K, charFun (outerBandSliceLaw p n k) t)
      atTop (𝓝 (Complex.exp (outerBandExponent p n t))) := by
  have hprod_eq : ∀ K : ℕ,
      ∏ k ∈ Finset.range K, charFun (outerBandSliceLaw p n k) t =
        Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
          ∫ r in p.coopRadius..shellRadius p K, outerBandIntegrand p n t r) := by
    intro K
    induction K with
    | zero =>
        simp [shellRadius_def]
    | succ K ih =>
        rw [Finset.prod_range_succ, ih, charFun_outerBandSliceLaw, ← Complex.exp_add]
        congr 1
        have h0_le : p.coopRadius ≤ shellRadius p K := by
          rw [shellRadius_def]
          linarith [Nat.cast_nonneg (α := ℝ) K]
        have hK_le : shellRadius p K ≤ shellRadius p (K + 1) := (shellRadius_lt_succ p K).le
        have hint1 : IntervalIntegrable (outerBandIntegrand p n t) volume
            p.coopRadius (shellRadius p K) := by
          rcases eq_or_lt_of_le h0_le with h_eq | h_lt
          · rw [← h_eq]
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0_le]
            exact (integrableOn_outerBandIntegrand p n t).mono_set Set.Ioc_subset_Ioi_self
        have hint2 : IntervalIntegrable (outerBandIntegrand p n t) volume
            (shellRadius p K) (shellRadius p (K + 1)) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK_le]
          exact (integrableOn_outerBandIntegrand p n t).mono_set
            (fun r hr ↦ lt_of_le_of_lt h0_le hr.1)
        rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  simp_rw [hprod_eq]
  have hrad_top : Tendsto (fun K : ℕ ↦ shellRadius p K) atTop atTop := by
    simp_rw [shellRadius_def]
    exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hint_lim : Tendsto
      (fun K : ℕ ↦ ∫ r in p.coopRadius..shellRadius p K, outerBandIntegrand p n t r)
      atTop (𝓝 (∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r)) :=
    intervalIntegral_tendsto_integral_Ioi p.coopRadius
      (integrableOn_outerBandIntegrand p n t) hrad_top
  rw [outerBandExponent_def]
  exact (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hint_lim)

private lemma hasInfiniteConv_outerBandSliceLaw (p : CRANParameters) {n : ℕ} (hn : n ≠ 0) :
    HasInfiniteConv (outerBandSliceLaw p n) (outerBandLaw p n) ∧
      charFun (outerBandLaw p n) = fun t ↦ Complex.exp (outerBandExponent p n t) := by
  obtain ⟨μ, hconv, hcf⟩ := infiniteConvExists_of_tendsto_prod_charFun
    (fun k ↦ isProbabilityMeasure_outerBandSliceLaw p n k)
    (continuousAt_exp_outerBandExponent_zero p n)
    (tendsto_prod_charFun_outerBandSliceLaw p n)
  have heq : μ = outerBandLaw p n := by
    rw [outerBandLaw_def, ite_eq_right hn]
    exact hconv.eq_infiniteConv
  rw [← heq]
  exact ⟨hconv, hcf⟩

/-- `outerBandLaw p n` is a Borel probability measure on `ℝ` for every `n : ℕ`. -/
theorem isProbabilityMeasure_outerBandLaw (p : CRANParameters) (n : ℕ) :
    IsProbabilityMeasure (outerBandLaw p n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [outerBandLaw_def, ite_eq_left rfl]
    infer_instance
  · exact (hasInfiniteConv_outerBandSliceLaw p hn).1.isProbabilityMeasure_limit

/-- `outerBandLaw p n` is supported on `[0, ∞)` (`outerBandLaw p n (Set.Iio 0) = 0`). -/
theorem outerBandLaw_Iio_zero (p : CRANParameters) (n : ℕ) :
    outerBandLaw p n (Set.Iio 0) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [outerBandLaw_def]
  · exact hasInfiniteConv_Iio_zero_eq_zero (hasInfiniteConv_outerBandSliceLaw p hn).1
      (outerBandSliceLaw_Iio_zero p n)

/-- Characteristic function of `outerBandLaw p n` for every `n : ℕ` and `t : ℝ`. -/
theorem charFun_outerBandLaw (p : CRANParameters) (n : ℕ) (t : ℝ) :
    charFun (outerBandLaw p n) t =
      if n = 0 then 1 else Complex.exp (outerBandExponent p n t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [outerBandLaw_def]
  · rw [ite_eq_right hn]
    exact congrFun (hasInfiniteConv_outerBandSliceLaw p hn).2 t

/-! ### Full Limiting Outer-Interference Probability Law $P_{I_2}$ -/

/-- Genuine limiting probability law on `ℝ` for the aggregate outer interference
$P_{I_2} = \sum_{n=1}^\infty P_{I_2, n}$ (`main.tex` Proposition 5 and eq. (42)), constructed as
the countable independent convolution of `outerBandLaw p`. -/
def outerInterferenceLaw (p : CRANParameters) : Measure ℝ :=
  infiniteConv (outerBandLaw p)

/-- Definitional unfolding of `outerInterferenceLaw`. -/
theorem outerInterferenceLaw_def (p : CRANParameters) :
    outerInterferenceLaw p = infiniteConv (outerBandLaw p) := by rfl

/-- Lipschitz bound on the total outer-interference log-characteristic sum:
there exists $C(p) \ge 0$ (`outerInterferenceLipConst p`) such that
`‖∑' n, if n = 0 then 0 else outerBandExponent p n t‖ ≤ C(p) * |t|`. -/
def outerInterferenceLipConst (p : CRANParameters) : ℝ :=
  (2 * Real.pi * p.lambdaR * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) *
    p.userMeanCount

/-- Definitional unfolding of `outerInterferenceLipConst`. -/
theorem outerInterferenceLipConst_def (p : CRANParameters) :
    outerInterferenceLipConst p =
      (2 * Real.pi * p.lambdaR * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) *
        p.userMeanCount := by rfl

/-- Nonnegativity `0 ≤ outerInterferenceLipConst p` for every `p : CRANParameters`. -/
theorem outerInterferenceLipConst_nonneg (p : CRANParameters) :
    0 ≤ outerInterferenceLipConst p := by
  rw [outerInterferenceLipConst_def]
  have hint_nn : 0 ≤ ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      Real.rpow_nonneg (p.coopRadius_pos.trans hr).le _
  exact mul_nonneg (mul_nonneg (by positivity [p.lambdaR_pos]) hint_nn)
    (CRANParameters.userMeanCount_pos p).le

private lemma norm_tsum_outerBandExponent_le (p : CRANParameters) (t : ℝ) :
    ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else outerBandExponent p n t‖ ≤
      outerInterferenceLipConst p * |t| := by
  let C₀ : ℝ := 2 * Real.pi * p.lambdaR * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)
  have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else outerBandExponent p n t) := by
    refine (summable_outerBandExponent p t).congr_atTop ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  have hpoiss_hasSum : HasSum (fun n : ℕ ↦ userCountPMF p n * (n : ℝ)) p.userMeanCount := by
    have hs := TauCeti.Probability.hasSum_descFactorial_poissonMeasure p.userMeanCountNNReal 1
    rw [CRANParameters.coe_userMeanCountNNReal, pow_one] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [Nat.descFactorial_one, userCountPMF_def, poissonPMF_def]
    ring
  have hdom : Summable (fun n : ℕ ↦ C₀ * (userCountPMF p n * (n : ℝ)) * |t|) :=
    (hpoiss_hasSum.summable.mul_left C₀).mul_right |t|
  calc ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else outerBandExponent p n t‖
    _ ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else outerBandExponent p n t‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, C₀ * (userCountPMF p n * (n : ℝ)) * |t| := by
        refine hsum.norm.tsum_le_tsum (fun n ↦ ?_) hdom
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [ite_eq_right hn]
          exact norm_outerBandExponent_le p n t
    _ = outerInterferenceLipConst p * |t| := by
        simp_rw [mul_assoc C₀]
        rw [tsum_mul_left, tsum_mul_right, hpoiss_hasSum.tsum_eq, outerInterferenceLipConst_def]
        dsimp only [C₀]
        ring

/-- **Lipschitz bound near `t = 0` for `outerInterferenceCFCorr`**:
for all `t : ℝ`,
`‖1 - outerInterferenceCFCorr p t‖ ≤ 2 * (outerInterferenceLipConst p + 1) * |t|`. -/
theorem norm_one_sub_outerInterferenceCFCorr_le (p : CRANParameters) (t : ℝ) :
    ‖(1 : ℂ) - outerInterferenceCFCorr p t‖ ≤
      2 * (outerInterferenceLipConst p + 1) * |t| := by
  let L : ℝ := outerInterferenceLipConst p + 1
  have hL_pos : 0 < L := by linarith [outerInterferenceLipConst_nonneg p]
  by_cases ht : L * |t| ≤ 1
  · let z : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else outerBandExponent p n t
    have hz_le : ‖z‖ ≤ L * |t| := by
      have h1 := norm_tsum_outerBandExponent_le p t
      dsimp only [z, L]
      nlinarith [abs_nonneg t]
    have hz1 : ‖z‖ ≤ 1 := hz_le.trans ht
    rw [(outerInterferenceCFCorr_eq_cexp_tsum p t).2.1, norm_sub_rev]
    calc ‖Complex.exp z - 1‖
      _ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz1
      _ ≤ 2 * (L * |t|) := mul_le_mul_of_nonneg_left hz_le zero_le_two
      _ = 2 * L * |t| := by ring
  · have ht' : 1 < L * |t| := lt_of_not_ge ht
    calc ‖(1 : ℂ) - outerInterferenceCFCorr p t‖
      _ ≤ ‖(1 : ℂ)‖ + ‖outerInterferenceCFCorr p t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one]
          exact add_le_add_right (norm_outerInterferenceCFCorr_le_one p t) 1
      _ = 2 * 1 := by ring
      _ ≤ 2 * (L * |t|) := mul_le_mul_of_nonneg_left ht'.le zero_le_two
      _ = 2 * L * |t| := by ring

private lemma continuousAt_outerInterferenceCFCorr_zero (p : CRANParameters) :
    ContinuousAt (outerInterferenceCFCorr p) 0 := by
  rw [ContinuousAt, outerInterferenceCFCorr_zero]
  have hle : ∀ t : ℝ,
      ‖outerInterferenceCFCorr p t - 1‖ ≤ 2 * (outerInterferenceLipConst p + 1) * |t| := by
    intro t
    rw [norm_sub_rev]
    exact norm_one_sub_outerInterferenceCFCorr_le p t
  have htend : Tendsto (fun t : ℝ ↦ outerInterferenceCFCorr p t - 1) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall hle) ?_
    have h0 := (tendsto_const_nhds (x := 2 * (outerInterferenceLipConst p + 1))).mul
      ((continuous_abs (G := ℝ)).tendsto (0 : ℝ))
    simpa using h0
  simpa [tendsto_sub_nhds_zero_iff] using htend

private lemma hasInfiniteConv_outerBandLaw (p : CRANParameters) :
    HasInfiniteConv (outerBandLaw p) (outerInterferenceLaw p) ∧
      charFun (outerInterferenceLaw p) = outerInterferenceCFCorr p := by
  have htend_prod : ∀ t : ℝ,
      Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, charFun (outerBandLaw p n) t)
        atTop (𝓝 (outerInterferenceCFCorr p t)) := by
    intro t
    have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else outerBandExponent p n t) := by
      refine (summable_outerBandExponent p t).congr_atTop ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [hn]
    have hprod_eq : ∀ N : ℕ,
        ∏ n ∈ Finset.range N, charFun (outerBandLaw p n) t =
          Complex.exp (∑ n ∈ Finset.range N, if n = 0 then 0 else outerBandExponent p n t) := by
      intro N
      simp_rw [charFun_outerBandLaw]
      have hterm : ∀ n : ℕ,
          (if n = 0 then (1 : ℂ) else Complex.exp (outerBandExponent p n t)) =
            Complex.exp (if n = 0 then 0 else outerBandExponent p n t) := by
        intro n
        split_ifs <;> simp
      simp_rw [hterm, Complex.exp_sum]
    simp_rw [hprod_eq]
    rw [(outerInterferenceCFCorr_eq_cexp_tsum p t).2.1]
    exact (Complex.continuous_exp.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  obtain ⟨μ, hconv, hcf⟩ := infiniteConvExists_of_tendsto_prod_charFun
    (isProbabilityMeasure_outerBandLaw p)
    (continuousAt_outerInterferenceCFCorr_zero p)
    htend_prod
  have heq : μ = outerInterferenceLaw p := by
    rw [outerInterferenceLaw_def]
    exact hconv.eq_infiniteConv
  rw [← heq]
  exact ⟨hconv, hcf⟩

/-- `outerInterferenceLaw p` is a genuine Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_outerInterferenceLaw (p : CRANParameters) :
    IsProbabilityMeasure (outerInterferenceLaw p) :=
  (hasInfiniteConv_outerBandLaw p).1.isProbabilityMeasure_limit

/-- **Proposition 5 Measure-Level Realization (`main.tex` `\label{outside}`, eq. (19))**:
the characteristic function of `outerInterferenceLaw p` equals `outerInterferenceCFCorr p`. -/
theorem charFun_outerInterferenceLaw (p : CRANParameters) :
    charFun (outerInterferenceLaw p) = outerInterferenceCFCorr p :=
  (hasInfiniteConv_outerBandLaw p).2

/-- `outerInterferenceLaw p` is supported on `[0, ∞)` (`outerInterferenceLaw p (Set.Iio 0) = 0`). -/
theorem outerInterferenceLaw_Iio_zero (p : CRANParameters) :
    outerInterferenceLaw p (Set.Iio 0) = 0 :=
  hasInfiniteConv_Iio_zero_eq_zero (hasInfiniteConv_outerBandLaw p).1 (outerBandLaw_Iio_zero p)

/-! ### Stretched-Exponential Decay, $L^1(\mathbb{R})$ Integrability, and Atomlessness -/

/-- Strictly positive decay constant for `outerInterferenceCFCorr p` at high frequencies. -/
def outerInterferenceDecayConst (p : CRANParameters) : ℝ :=
  Real.pi * thinnedRRHDensity p 1 * servingRRHCountTruncPMF p 1 *
    (1 - (1 + (gammaScaleExact 1 p.numAntennas / 2 ^ p.pathLossExp) ^ 2) ^
      (-(gammaShapeExact 1 p.numAntennas / 2))) *
    (2 ^ (2 : ℝ) - 1)

/-- Definitional unfolding of `outerInterferenceDecayConst`. -/
theorem outerInterferenceDecayConst_def (p : CRANParameters) :
    outerInterferenceDecayConst p =
      Real.pi * thinnedRRHDensity p 1 * servingRRHCountTruncPMF p 1 *
        (1 - (1 + (gammaScaleExact 1 p.numAntennas / 2 ^ p.pathLossExp) ^ 2) ^
          (-(gammaShapeExact 1 p.numAntennas / 2))) *
        (2 ^ (2 : ℝ) - 1) := by rfl

/-- Strict positivity `0 < outerInterferenceDecayConst p` for every `p : CRANParameters`. -/
theorem outerInterferenceDecayConst_pos (p : CRANParameters) :
    0 < outerInterferenceDecayConst p := by
  rw [outerInterferenceDecayConst_def]
  have hthin : 0 < thinnedRRHDensity p 1 := by
    rw [thinnedRRHDensity_def, userCountPMF_def, poissonPMF_def]
    have hμ := CRANParameters.userMeanCount_pos p
    positivity [p.lambdaR_pos]
  have htrunc : 0 < servingRRHCountTruncPMF p 1 := by
    rw [servingRRHCountTruncPMF_def, zeroTruncPoissonPMF_def, ite_eq_right one_ne_zero]
    have hμ := CRANParameters.rrhMeanCount_pos p
    have hden : 0 < 1 - Real.exp (-p.rrhMeanCount) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ))
    positivity
  have hk : 0 < gammaShapeExact 1 p.numAntennas :=
    gammaShapeExact_pos le_rfl p.numAntennas_pos
  have hs : 0 < gammaScaleExact 1 p.numAntennas :=
    gammaScaleExact_pos le_rfl p.numAntennas_pos
  have hbase : 1 < 1 + (gammaScaleExact 1 p.numAntennas / 2 ^ p.pathLossExp) ^ 2 := by
    have hq : 0 < gammaScaleExact 1 p.numAntennas / 2 ^ p.pathLossExp :=
      div_pos hs (Real.rpow_pos_of_pos zero_lt_two _)
    linarith [sq_pos_of_pos hq]
  have hrpow_lt : (1 + (gammaScaleExact 1 p.numAntennas / 2 ^ p.pathLossExp) ^ 2) ^
      (-(gammaShapeExact 1 p.numAntennas / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hbase (by linarith)
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 : ℝ) - 1 := by norm_num
  exact mul_pos (mul_pos (mul_pos (mul_pos Real.pi_pos hthin) htrunc)
    (sub_pos.mpr hrpow_lt)) h2pow

private lemma norm_singleInterfUserCF_eq (k s α r t : ℝ) :
    ‖singleInterfUserCF k s α r t‖ =
      (1 + (t * (s * pathLossPower α r)) ^ 2) ^ (-(k / 2)) := by
  let u : ℝ := t * (s * pathLossPower α r)
  have hne : (1 : ℂ) - Complex.I * (u : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have harg : singleInterfUserCF k s α r t = (1 - Complex.I * (u : ℂ)) ^ (-(k : ℂ)) := by
    rw [singleInterfUserCF_def]
    dsimp only [u]
    push_cast
    ring_nf
  have hnorm_base : ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ = Real.sqrt (1 + u ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have hpos_u : 0 < 1 + u ^ 2 := by positivity
  rw [harg, Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero,
    sub_zero, Complex.log_re, hnorm_base, Real.sqrt_eq_rpow,
    Real.log_rpow hpos_u, Real.rpow_def_of_pos hpos_u]
  congr 1
  ring

/-- **Stretched-exponential high-frequency decay of `outerInterferenceCFCorr`**:
whenever `p.coopRadius ^ p.pathLossExp ≤ |t|`,
`‖outerInterferenceCFCorr p t‖ ≤ exp (-outerInterferenceDecayConst p * |t| ^ (2 / p.pathLossExp))`.
-/
theorem norm_outerInterferenceCFCorr_le_exp_neg_rpow (p : CRANParameters) {t : ℝ}
    (ht : p.coopRadius ^ p.pathLossExp ≤ |t|) :
    ‖outerInterferenceCFCorr p t‖ ≤
      Real.exp (-outerInterferenceDecayConst p * |t| ^ (2 / p.pathLossExp)) := by
  have hα_pos : 0 < p.pathLossExp := p.pathLossExp_pos
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.rpow_pos_of_pos p.coopRadius_pos _) ht
  let R₀ : ℝ := |t| ^ (1 / p.pathLossExp)
  have hR₀_ge : p.coopRadius ≤ R₀ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos p.coopRadius_pos _).le ht
      (div_nonneg zero_le_one hα_pos.le)
    rw [← Real.rpow_mul p.coopRadius_pos.le, mul_one_div_cancel hα_pos.ne',
      Real.rpow_one] at h1
    exact h1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le p.coopRadius_pos hR₀_ge
  let k₁ := gammaShapeExact 1 p.numAntennas
  let s₁ := gammaScaleExact 1 p.numAntennas
  have hk₁ : 0 < k₁ := gammaShapeExact_pos le_rfl p.numAntennas_pos
  have hs₁ : 0 < s₁ := gammaScaleExact_pos le_rfl p.numAntennas_pos
  let δ : ℝ := servingRRHCountTruncPMF p 1 *
    (1 - (1 + (s₁ / 2 ^ p.pathLossExp) ^ 2) ^ (-(k₁ / 2)))
  have hcf_re_le : ∀ r ∈ Set.Icc R₀ (2 * R₀),
      δ ≤ 1 - (outerUserInterfCFCorr p r t).re := by
    intro r hr_mem
    have hr_pos : 0 < r := hR₀_pos.trans_le hr_mem.1
    have hpmf_sum := (hasSum_servingRRHCountTruncPMF p).tsum_eq
    have hs_norm : Summable (fun m : ℕ ↦ ‖((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        singleInterfUserCF (gammaShapeExact m p.numAntennas)
          (gammaScaleExact m p.numAntennas) p.pathLossExp r t‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hasSum_servingRRHCountTruncPMF p).summable
      rcases eq_or_ne m 0 with rfl | hm
      · simp [servingRRHCountTruncPMF_def]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hpmf_nn : 0 ≤ servingRRHCountTruncPMF p m := by
          rw [servingRRHCountTruncPMF_def]
          exact zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpmf_nn]
        exact mul_le_of_le_one_right hpmf_nn
          (norm_singleInterfUserCF_le_one (gammaShapeExact_pos hm1 p.numAntennas_pos)
            (gammaScaleExact_pos hm1 p.numAntennas_pos) hr_pos t)
    have hnorm_sum_le :
        ‖outerUserInterfCFCorr p r t‖ ≤
          ∑' m : ℕ, if m = 1 then
            servingRRHCountTruncPMF p 1 * ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖
          else servingRRHCountTruncPMF p m := by
      have hdom : Summable (fun m : ℕ ↦ if m = 1 then
          servingRRHCountTruncPMF p 1 * ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖
        else servingRRHCountTruncPMF p m) := by
        refine (hasSum_servingRRHCountTruncPMF p).summable.congr_atTop ?_
        filter_upwards [eventually_ne_atTop 1] with m hm
        simp [hm]
      rw [outerUserInterfCFCorr_def]
      refine (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum (fun m ↦ ?_) hdom)
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [servingRRHCountTruncPMF_def]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hpmf_nn : 0 ≤ servingRRHCountTruncPMF p m := by
          rw [servingRRHCountTruncPMF_def]
          exact zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpmf_nn]
        split_ifs with heq1
        · subst heq1
          rfl
        · exact mul_le_of_le_one_right hpmf_nn
            (norm_singleInterfUserCF_le_one (gammaShapeExact_pos hm1 p.numAntennas_pos)
              (gammaScaleExact_pos hm1 p.numAntennas_pos) hr_pos t)
    have htsum_split :
        (∑' m : ℕ, if m = 1 then
            servingRRHCountTruncPMF p 1 * ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖
          else servingRRHCountTruncPMF p m) =
          1 - servingRRHCountTruncPMF p 1 *
            (1 - ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖) := by
      let f : ℕ → ℝ := fun m ↦ if m = 1 then
          servingRRHCountTruncPMF p 1 * ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖
        else servingRRHCountTruncPMF p m
      let d : ℕ → ℝ := fun m ↦ servingRRHCountTruncPMF p m - f m
      have hd_eq : d = fun m ↦ if m = 1 then
          servingRRHCountTruncPMF p 1 * (1 - ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖)
        else 0 := by
        ext m
        dsimp only [d, f]
        split_ifs with hm1
        · subst hm1
          ring
        · ring
      have hf_sum : Summable f := by
        refine (hasSum_servingRRHCountTruncPMF p).summable.congr_atTop ?_
        filter_upwards [eventually_ne_atTop 1] with m hm
        simp [f, hm]
      have hd_tsum : ∑' m : ℕ, d m =
          servingRRHCountTruncPMF p 1 * (1 - ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖) := by
        rw [hd_eq, tsum_ite_eq]
      have hsub_tsum := ((hasSum_servingRRHCountTruncPMF p).summable.tsum_sub hf_sum).symm
      change ∑' m : ℕ, f m = _
      linarith [hpmf_sum, hd_tsum, hsub_tsum]
    have h1_norm : ‖singleInterfUserCF k₁ s₁ p.pathLossExp r t‖ ≤
        (1 + (s₁ / 2 ^ p.pathLossExp) ^ 2) ^ (-(k₁ / 2)) := by
      rw [norm_singleInterfUserCF_eq]
      have hr_le : r ^ p.pathLossExp ≤ (2 * R₀) ^ p.pathLossExp :=
        Real.rpow_le_rpow hr_pos.le hr_mem.2 hα_pos.le
      have hR₀_pow : R₀ ^ p.pathLossExp = |t| := by
        dsimp only [R₀]
        rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      have h2R₀_pow : (2 * R₀) ^ p.pathLossExp = 2 ^ p.pathLossExp * |t| := by
        rw [Real.mul_rpow zero_le_two hR₀_pos.le, hR₀_pow]
      have hpl_ge : |t| * pathLossPower p.pathLossExp r ≥ 1 / 2 ^ p.pathLossExp := by
        rw [pathLossPower_def, Real.rpow_neg hr_pos.le]
        have hr_pow_pos : 0 < r ^ p.pathLossExp := Real.rpow_pos_of_pos hr_pos _
        have h2_pos : 0 < (2 : ℝ) ^ p.pathLossExp := Real.rpow_pos_of_pos zero_lt_two _
        rw [ge_iff_le, div_le_iff₀ h2_pos]
        calc 1 ≤ |t| * (2 ^ p.pathLossExp * |t|)⁻¹ * 2 ^ p.pathLossExp := by
              field_simp [ht_pos.ne', h2_pos.ne']
              exact le_rfl
          _ = |t| * ((2 * R₀) ^ p.pathLossExp)⁻¹ * 2 ^ p.pathLossExp := by rw [h2R₀_pow]
          _ ≤ |t| * (r ^ p.pathLossExp)⁻¹ * 2 ^ p.pathLossExp := by
              gcongr
      have hu_ge : s₁ / 2 ^ p.pathLossExp ≤ |t * (s₁ * pathLossPower p.pathLossExp r)| := by
        rw [abs_mul, abs_mul, abs_of_pos hs₁,
          abs_of_pos (pathLossPower_pos p.pathLossExp hr_pos)]
        calc s₁ / 2 ^ p.pathLossExp = s₁ * (1 / 2 ^ p.pathLossExp) := by ring
          _ ≤ s₁ * (|t| * pathLossPower p.pathLossExp r) :=
              mul_le_mul_of_nonneg_left hpl_ge hs₁.le
          _ = |t| * (s₁ * pathLossPower p.pathLossExp r) := by ring
      have hbase_le : 1 + (s₁ / 2 ^ p.pathLossExp) ^ 2 ≤
          1 + (t * (s₁ * pathLossPower p.pathLossExp r)) ^ 2 := by
        have hsq : (s₁ / 2 ^ p.pathLossExp) ^ 2 ≤
            |t * (s₁ * pathLossPower p.pathLossExp r)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hu_ge 2
        rw [sq_abs] at hsq
        linarith
      have hbase_pos : 0 < 1 + (s₁ / 2 ^ p.pathLossExp) ^ 2 := by positivity
      exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by linarith)
    have hre_le : (outerUserInterfCFCorr p r t).re ≤ ‖outerUserInterfCFCorr p r t‖ :=
      Complex.re_le_norm _
    have hpmf1_nn : 0 ≤ servingRRHCountTruncPMF p 1 := by
      rw [servingRRHCountTruncPMF_def]
      exact zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) 1
    dsimp only [δ]
    nlinarith [hre_le, hnorm_sum_le, htsum_split, mul_le_mul_of_nonneg_left h1_norm hpmf1_nn]
  have hint_re_ge :
      δ * (3 / 2 * R₀ ^ 2) ≤ (∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p 1 t r).re := by
    have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_outerBandIntegrand p 1 t)
    change δ * (3 / 2 * R₀ ^ 2) ≤ Complex.reCLM _
    rw [← hcomm]
    have hfn_nn : ∀ r ∈ Set.Ioi p.coopRadius,
        0 ≤ (Complex.reCLM (outerBandIntegrand p 1 t r)) := by
      intro r hr
      have hr_pos : 0 < r := p.coopRadius_pos.trans hr
      dsimp only [Complex.reCLM_apply]
      rw [outerBandIntegrand_def, pow_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.sub_re, Complex.one_re]
      exact mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans
        (norm_outerUserInterfCFCorr_le_one hr_pos t))) hr_pos.le
    have hsub_set : Set.Ioc R₀ (2 * R₀) ⊆ Set.Ioi p.coopRadius :=
      fun r hr ↦ lt_of_le_of_lt hR₀_ge hr.1
    have hint_real : IntegrableOn (fun r : ℝ ↦ Complex.reCLM (outerBandIntegrand p 1 t r))
        (Set.Ioi p.coopRadius) :=
      Complex.reCLM.integrable_comp (integrableOn_outerBandIntegrand p 1 t)
    have hmono_set : ∫ r in Set.Ioc R₀ (2 * R₀), Complex.reCLM (outerBandIntegrand p 1 t r) ≤
        ∫ r in Set.Ioi p.coopRadius, Complex.reCLM (outerBandIntegrand p 1 t r) :=
      setIntegral_mono_set hint_real (ae_restrict_of_forall_mem measurableSet_Ioi hfn_nn)
        (Eventually.of_forall hsub_set)
    have hlow_int : δ * (3 / 2 * R₀ ^ 2) ≤
        ∫ r in Set.Ioc R₀ (2 * R₀), Complex.reCLM (outerBandIntegrand p 1 t r) := by
      have hle_R : R₀ ≤ 2 * R₀ := by linarith
      have hint_lin : IntegrableOn (fun r : ℝ ↦ δ * r) (Set.Ioc R₀ (2 * R₀)) :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
      have hval_lin : ∫ r in Set.Ioc R₀ (2 * R₀), δ * r = δ * (3 / 2 * R₀ ^ 2) := by
        rw [← intervalIntegral.integral_of_le hle_R]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r : ℝ ↦ δ * (r ^ 2 / 2)) (f' := fun r : ℝ ↦ δ * r)
          (fun r _ ↦ by
            have hd := ((hasDerivAt_pow 2 r).div_const 2).const_mul δ
            refine hd.congr_deriv ?_
            simp)
          (Continuous.intervalIntegrable (by fun_prop) R₀ (2 * R₀))
        rw [hftc]
        ring
      rw [← hval_lin]
      refine setIntegral_mono_on hint_lin (hint_real.mono_set hsub_set) measurableSet_Ioc
        fun r hr ↦ ?_
      have hr_Icc : r ∈ Set.Icc R₀ (2 * R₀) := Set.Ioc_subset_Icc_self hr
      have hr_pos : 0 < r := hR₀_pos.trans hr.1
      dsimp only [Complex.reCLM_apply]
      rw [outerBandIntegrand_def, pow_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hcf_re_le r hr_Icc) hr_pos.le
    exact hlow_int.trans hmono_set
  have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else outerBandExponent p n t) := by
    refine (summable_outerBandExponent p t).congr_atTop ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  have hre_band_nonpos : ∀ n : ℕ,
      (if n = 0 then (0 : ℂ) else outerBandExponent p n t).re ≤ 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, outerBandExponent_def]
      have hcoeff_nn : 0 ≤ 2 * Real.pi * thinnedRRHDensity p n :=
        mul_nonneg (by positivity) (thinnedRRHDensity_nonneg p n)
      have hint_re_nn : 0 ≤ (∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r).re := by
        have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_outerBandIntegrand p n t)
        change (Complex.reCLM _) ≥ 0
        rw [← hcomm]
        refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
        have hr_pos : 0 < r := p.coopRadius_pos.trans hr
        dsimp only [Complex.reCLM_apply]
        rw [outerBandIntegrand_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.sub_re, Complex.one_re]
        have hpow_le : (outerUserInterfCFCorr p r t ^ n).re ≤ 1 := by
          calc (outerUserInterfCFCorr p r t ^ n).re
            _ ≤ ‖outerUserInterfCFCorr p r t ^ n‖ := Complex.re_le_norm _
            _ = ‖outerUserInterfCFCorr p r t‖ ^ n := norm_pow _ _
            _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _)
                (norm_outerUserInterfCFCorr_le_one hr_pos t) n
            _ = 1 := one_pow n
        exact mul_nonneg (sub_nonneg.mpr hpow_le) hr_pos.le
      rw [_root_.neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact neg_nonpos.mpr (mul_nonneg hcoeff_nn hint_re_nn)
  have hre_sum_le :
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else outerBandExponent p n t).re ≤
        (outerBandExponent p 1 t).re := by
    have hre_map := Complex.reCLM.map_tsum hsum
    change Complex.reCLM _ ≤ _
    rw [hre_map]
    have hs_re : Summable (fun n : ℕ ↦
        (if n = 0 then (0 : ℂ) else outerBandExponent p n t).re) :=
      Complex.reCLM.summable hsum
    have hneg_ge := hs_re.neg.sum_le_tsum ({1} : Finset ℕ)
      (fun n _ ↦ neg_nonneg.mpr (hre_band_nonpos n))
    rw [Finset.sum_singleton, tsum_neg] at hneg_ge
    dsimp only [Complex.reCLM_apply] at hneg_ge ⊢
    simp only [one_ne_zero, ite_false] at hneg_ge
    linarith
  have hR₀_sq : R₀ ^ 2 = |t| ^ (2 / p.pathLossExp) := by
    dsimp only [R₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    congr 1
    push_cast
    ring
  have hband1_re : (outerBandExponent p 1 t).re ≤
      -outerInterferenceDecayConst p * |t| ^ (2 / p.pathLossExp) := by
    rw [outerBandExponent_def, _root_.neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcoeff_nn : 0 ≤ 2 * Real.pi * thinnedRRHDensity p 1 :=
      mul_nonneg (by positivity) (thinnedRRHDensity_nonneg p 1)
    have hprod := mul_le_mul_of_nonneg_left hint_re_ge hcoeff_nn
    rw [hR₀_sq] at hprod
    have hconst_eq :
        2 * Real.pi * thinnedRRHDensity p 1 * (δ * (3 / 2 * |t| ^ (2 / p.pathLossExp))) =
          outerInterferenceDecayConst p * |t| ^ (2 / p.pathLossExp) := by
      dsimp only [outerInterferenceDecayConst, δ, k₁, s₁]
      have h2sq : (2 : ℝ) ^ (2 : ℝ) - 1 = 3 := by norm_num
      rw [h2sq]
      ring
    linarith
  rw [(outerInterferenceCFCorr_eq_cexp_tsum p t).2.1, Complex.norm_exp]
  exact Real.exp_le_exp.mpr (hre_sum_le.trans hband1_re)

/-- Global $L^1(\mathbb{R})$ integrability of `outerInterferenceCFCorr p`. -/
theorem integrable_outerInterferenceCFCorr (p : CRANParameters) :
    Integrable (outerInterferenceCFCorr p) := by
  have hcont : Continuous (outerInterferenceCFCorr p) := by
    have heq : outerInterferenceCFCorr p = charFun (outerInterferenceLaw p) :=
      (charFun_outerInterferenceLaw p).symm
    rw [heq]
    exact MeasureTheory.continuous_charFun
  let R : ℝ := max 1 (p.coopRadius ^ p.pathLossExp)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_coop : p.coopRadius ^ p.pathLossExp ≤ R := le_max_right _ _
  have hc := outerInterferenceDecayConst_pos p
  have hβ : 0 < 2 / p.pathLossExp := div_pos zero_lt_two p.pathLossExp_pos
  have hint_Ioi : IntegrableOn (outerInterferenceCFCorr p) (Set.Ioi R) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / (2 / p.pathLossExp))
    let β := 2 / p.pathLossExp
    have hdom : IntegrableOn
        (fun t : ℝ ↦ ((m.factorial : ℝ) / outerInterferenceDecayConst p ^ m) * t ^ (-2 : ℝ))
        (Set.Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (zero_lt_one.trans_le hR1)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_R : R < t := ht
    have ht1 : 1 ≤ t := hR1.trans ht_R.le
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have ht_abs : p.coopRadius ^ p.pathLossExp ≤ |t| := by
      rw [abs_of_pos ht_pos]
      exact hR_coop.trans ht_R.le
    have hcf_le := norm_outerInterferenceCFCorr_le_exp_neg_rpow p ht_abs
    rw [abs_of_pos ht_pos] at hcf_le
    have hx_nn : 0 ≤ outerInterferenceDecayConst p * t ^ β :=
      mul_nonneg hc.le (Real.rpow_nonneg ht_pos.le _)
    have hpow_le := Real.pow_div_factorial_le_exp (outerInterferenceDecayConst p * t ^ β) hx_nn m
    have hcm_pos : 0 < outerInterferenceDecayConst p ^ m := pow_pos hc m
    have ht_pow_pos : 0 < (t ^ β) ^ m := pow_pos (Real.rpow_pos_of_pos ht_pos β) m
    have hexp_le : Real.exp (-outerInterferenceDecayConst p * t ^ β) ≤
        ((m.factorial : ℝ) / outerInterferenceDecayConst p ^ m) * t ^ (-2 : ℝ) := by
      have hexp_inv : Real.exp (-outerInterferenceDecayConst p * t ^ β) =
          (Real.exp (outerInterferenceDecayConst p * t ^ β))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hexp_inv]
      have hpos_lhs : 0 < (outerInterferenceDecayConst p * t ^ β) ^ m / (m.factorial : ℝ) := by
        positivity [Nat.factorial_pos m]
      calc (Real.exp (outerInterferenceDecayConst p * t ^ β))⁻¹
        _ ≤ ((outerInterferenceDecayConst p * t ^ β) ^ m / (m.factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos_lhs hpow_le
        _ = ((m.factorial : ℝ) / outerInterferenceDecayConst p ^ m) * ((t ^ β) ^ m)⁻¹ := by
            rw [inv_div, mul_pow]
            field_simp [hcm_pos.ne', ht_pow_pos.ne']
        _ = ((m.factorial : ℝ) / outerInterferenceDecayConst p ^ m) * t ^ (-(β * (m : ℝ))) := by
            rw [← Real.rpow_natCast (t ^ β) m, ← Real.rpow_neg (Real.rpow_pos_of_pos ht_pos β).le,
              ← Real.rpow_mul ht_pos.le]
            ring_nf
        _ ≤ ((m.factorial : ℝ) / outerInterferenceDecayConst p ^ m) * t ^ (-2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 ?_)
              (div_nonneg (Nat.cast_nonneg _) hcm_pos.le)
            have h2 : 2 < β * (m : ℝ) := (div_lt_iff₀' hβ).mp hm
            linarith
    exact hcf_le.trans hexp_le
  have hint_Iio : IntegrableOn (outerInterferenceCFCorr p) (Set.Iio (-R)) := by
    have hneg_int : IntegrableOn (fun t : ℝ ↦ ‖outerInterferenceCFCorr p (-t)‖) (Set.Ioi R) :=
      IntegrableOn.congr_fun hint_Ioi.norm (fun t _ ↦ by
        have hcf_eq := (charFun_outerInterferenceLaw p).symm
        have h1 : outerInterferenceCFCorr p (-t) = star (outerInterferenceCFCorr p t) := by
          rw [hcf_eq]
          simp [charFun_neg]
        rw [h1, norm_star]) measurableSet_Ioi
    have hcomp :
        Integrable (fun t : ℝ ↦ (Set.Iio (-R)).indicator (outerInterferenceCFCorr p) t) := by
      have hind_pos : Integrable (fun t : ℝ ↦
          (Set.Ioi R).indicator (fun u ↦ outerInterferenceCFCorr p (-u)) t) := by
        rw [integrable_indicator_iff measurableSet_Ioi]
        exact hneg_int.mono' (hcont.comp continuous_neg).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ le_rfl)
      have hneg_comp := hind_pos.comp_neg
      refine hneg_comp.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only []
      by_cases ht : t < -R
      · have hpos : -t ∈ Set.Ioi R := by
          rw [Set.mem_Ioi]
          linarith
        have ht_mem : t ∈ Set.Iio (-R) := ht
        rw [Set.indicator_of_mem hpos, Set.indicator_of_mem ht_mem, neg_neg]
      · have hnot : -t ∉ Set.Ioi R := by
          rw [Set.mem_Ioi]
          linarith
        have ht_not : t ∉ Set.Iio (-R) := ht
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht_not]
    rwa [integrable_indicator_iff measurableSet_Iio] at hcomp
  have hint_mid : IntegrableOn (outerInterferenceCFCorr p) (Set.Icc (-R) R) :=
    hcont.integrableOn_Icc
  have hunion : Set.Iio (-R) ∪ Set.Icc (-R) R ∪ Set.Ioi R = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-R) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t R with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← hunion]
  exact (hint_Iio.union hint_mid).union hint_Ioi

/-- **Atomlessness of `outerInterferenceLaw p`**: because `charFun (outerInterferenceLaw p)` is
globally $L^1(\mathbb{R})$ (`integrable_outerInterferenceCFCorr`), `outerInterferenceLaw p` has no
point atoms (`NullSingletonClass`). -/
instance nullSingletonClass_outerInterferenceLaw (p : CRANParameters) :
    NullSingletonClass (outerInterferenceLaw p) := by
  refine MeasureTheory.nullSingletonClass_of_integrable_charFun (outerInterferenceLaw p) ?_
  rw [charFun_outerInterferenceLaw p]
  exact integrable_outerInterferenceCFCorr p

/-- `outerInterferenceLaw p` assigns zero measure to `(-∞, 0]`. -/
theorem outerInterferenceLaw_Iic_zero (p : CRANParameters) :
    outerInterferenceLaw p (Set.Iic 0) = 0 := by
  rw [← Set.Iio_union_right,
    measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton 0),
    outerInterferenceLaw_Iio_zero p, measure_singleton 0, add_zero]

end Papers.arxiv_2104_06807

end
