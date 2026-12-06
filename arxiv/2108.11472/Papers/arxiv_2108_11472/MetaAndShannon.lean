module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Baccelli, Sanket S. Kalamkar,
   "Bandwidth Allocation and Service Differentiation in D2D Wireless Networks", arXiv:2108.11472
   (v1), https://arxiv.org/abs/2108.11472, DOI:
   https://doi.org/10.1109/INFOCOM41043.2020.9155469. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2108_11472.BandwidthAllocation
public import Papers.arxiv_2108_11472.NetworkModel

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import Papers.arxiv_2108_11472.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Meta Distribution Moments (Theorem 2) and Shannon Throughput (Theorem 3)

Formalization of Sections IV-B and IV-C and Appendix C of Baccelli and Kalamkar
(`arXiv:2108.11472v1`): product form of $P_{\mathrm{s}}^{(k)}(\theta, \Phi)$ on finite point
configurations (`condSuccessProb_finset_eq_prod`), complex/real moments $M_b^{(k)}$ with polar
Jacobian $r$ (`theorem2_metaDistMoment_eq`) and $M_1^{(k)} = p_{\mathrm{s}}^{(k)}(\theta)$
(`metaDistMoment_one_eq_perTypeSuccessProb`), source erratum counterexample
(`erratum_Mb_k_missing_polar_jacobian`), Shannon throughput
(`theorem3_shannonThroughput_eq_expectation`), and Shannon throughput per Joule
(`eq10_perTypeShannonThroughputPerJoule_eq`, Remark 1).
-/

namespace Papers.arxiv_2108_11472

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal BigOperators

public section

noncomputable section

/-! ### Conditional Link Success Probability on Finite Configurations (Appendix C) -/

/-- Per-interferer conditional success factor
`∑_{i=1}^K p_i ∑_t p_{k,i}^{(t)} / (1 + θ (t / k) (ℓ(x) / ℓ(x₀)))`
appearing inside `condSuccessProb` (`Appendix C`, line 740). -/
def condSuccessFactor (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ)
    (θ : ℝ) (x : ℂ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
    ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
      net.scheme.overlapProb k i t / (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀))

theorem condSuccessFactor_def (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ)
    (θ : ℝ) (x : ℂ) :
    condSuccessFactor net ℓ x₀ k θ x =
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t /
            (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀)) := by rfl

private theorem measurable_condSuccessFactor (net : D2DNetworkParams) {ℓ : ℂ → ℝ}
    (hℓ : Measurable ℓ) (x₀ : ℂ) (k : ℕ) (θ : ℝ) :
    Measurable (condSuccessFactor net ℓ x₀ k θ) := by
  rw [funext (condSuccessFactor_def net ℓ x₀ k θ)]; fun_prop

private theorem exists_pos_typeProb_and_overlapProb (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    ∃ i₀ ∈ Finset.Icc 1 net.K, ∃ t₀ ∈ Finset.Icc (i₀ + k - net.K) (min k i₀),
      0 < net.typeProb.prob i₀ ∧ 0 < net.scheme.overlapProb k i₀ t₀ := by
  have hi_ex : ∃ i₀ ∈ Finset.Icc 1 net.K, 0 < net.typeProb.prob i₀ := by
    by_contra hall; push Not at hall
    linarith [net.typeProb.sum_eq_one, Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi)
      (net.typeProb.nonneg i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)]
  obtain ⟨i₀, hi₀, hpi₀⟩ := hi_ex
  have hi₀m := Finset.mem_Icc.mp hi₀
  have ht_ex : ∃ t₀ ∈ Finset.Icc (i₀ + k - net.K) (min k i₀),
      0 < net.scheme.overlapProb k i₀ t₀ := by
    by_contra hall; push Not at hall
    linarith [net.scheme.sum_eq_one hk1 hkK hi₀m.1 hi₀m.2, Finset.sum_eq_zero fun t ht ↦
      le_antisymm (hall t ht) (net.scheme.nonneg hk1 hkK hi₀m.1 hi₀m.2 t)]
  obtain ⟨t₀, ht₀, hpt₀⟩ := ht_ex
  exact ⟨i₀, hi₀, t₀, ht₀, hpi₀, hpt₀⟩

theorem condSuccessFactor_pos (net : D2DNetworkParams) {ℓ : ℂ → ℝ} {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ) {x : ℂ} (hℓx : 0 ≤ ℓ x) :
    0 < condSuccessFactor net ℓ x₀ k θ x := by
  rw [condSuccessFactor_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀, t₀, ht₀, hpi₀, hpt₀⟩ := exists_pos_typeProb_and_overlapProb net hk1 hkK
  have hi₀m := Finset.mem_Icc.mp hi₀
  let term : ℕ → ℝ := fun i ↦ net.typeProb.prob i *
    ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
      net.scheme.overlapProb k i t / (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀))
  refine lt_of_lt_of_le (mul_pos hpi₀ (lt_of_lt_of_le (div_pos hpt₀ (by positivity))
    (Finset.single_le_sum (fun t _ ↦
      div_nonneg (net.scheme.nonneg hk1 hkK hi₀m.1 hi₀m.2 t) (by positivity)) ht₀)))
    (Finset.single_le_sum (f := term) (fun i hi ↦ ?_) hi₀)
  have hm := Finset.mem_Icc.mp hi
  exact mul_nonneg (net.typeProb.nonneg i hm.1 hm.2) (Finset.sum_nonneg fun t _ ↦
    div_nonneg (net.scheme.nonneg hk1 hkK hm.1 hm.2 t) (by positivity))

theorem condSuccessFactor_le_one (net : D2DNetworkParams) {ℓ : ℂ → ℝ} {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ) {x : ℂ} (hℓx : 0 ≤ ℓ x) :
    condSuccessFactor net ℓ x₀ k θ x ≤ 1 := by
  conv_rhs => rw [← net.typeProb.sum_eq_one]
  rw [condSuccessFactor_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Finset.sum_le_sum fun i hi ↦ ?_; have hm := Finset.mem_Icc.mp hi
  conv_rhs => rw [← mul_one (net.typeProb.prob i), ← net.scheme.sum_eq_one hk1 hkK hm.1 hm.2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (net.typeProb.nonneg i hm.1 hm.2)
  have hpos : 0 ≤ θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀) := by positivity
  exact div_le_self (net.scheme.nonneg hk1 hkK hm.1 hm.2 t) (by linarith only [hpos])

private theorem one_sub_condSuccessFactor_eq (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (θ : ℝ) (x : ℂ) :
    1 - condSuccessFactor net ℓ x₀ k θ x =
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t *
            (1 - (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀))⁻¹) := by
  conv_lhs => rw [← net.typeProb.sum_eq_one]
  rw [condSuccessFactor_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; have hm := Finset.mem_Icc.mp hi
  conv_lhs => arg 1; rw [← mul_one (net.typeProb.prob i),
    ← net.scheme.sum_eq_one hk1 hkK hm.1 hm.2]
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [div_eq_mul_inv]; ring

private theorem one_sub_condSuccessFactor_le (net : D2DNetworkParams) {ℓ : ℂ → ℝ} {x₀ : ℂ}
    (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ) {x : ℂ} (hℓx : 0 ≤ ℓ x) :
    1 - condSuccessFactor net ℓ x₀ k θ x ≤ (θ / ℓ x₀) * ℓ x := by
  conv_rhs => rw [← one_mul ((θ / ℓ x₀) * ℓ x), ← net.typeProb.sum_eq_one, Finset.sum_mul]
  rw [one_sub_condSuccessFactor_eq net ℓ x₀ hk1 hkK θ x]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Finset.sum_le_sum fun i hi ↦ ?_; have hm := Finset.mem_Icc.mp hi
  conv_rhs => rw [← one_mul ((θ / ℓ x₀) * ℓ x), ← net.scheme.sum_eq_one hk1 hkK hm.1 hm.2,
    Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
    mul_le_mul_of_nonneg_left ?_ (net.scheme.nonneg hk1 hkK hm.1 hm.2 t))
    (net.typeProb.nonneg i hm.1 hm.2)
  have htk : (t : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr
    (by exact_mod_cast le_trans (Finset.mem_Icc.mp ht).2 (min_le_left k i))
  set a : ℝ := θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀)
  have ha0 : 0 ≤ a := by positivity
  have hden : 0 < 1 + a := by linarith only [ha0]
  have h1a : 1 - (1 + a)⁻¹ ≤ a := by
    rw [(by field_simp [hden.ne']; ring : 1 - (1 + a)⁻¹ = a / (1 + a))]
    exact div_le_self ha0 (by linarith only [ha0])
  exact h1a.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hθ htk)
    (by positivity)).trans_eq (by ring))

private theorem integrable_and_integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (φ : α → ℝ) (hint : ∀ i ∈ s, Integrable φ (μ i)) :
    Integrable φ (∑ i ∈ s, μ i) ∧ (∫ x, φ x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ x, φ x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have ha' := hint a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha'.add_measure ih1, (integral_add_measure ha' ih1).trans (by rw [ih2])⟩

private theorem expMeasure_one_ae_nonneg :
    ∀ᵐ h : ℝ ∂ProbabilityTheory.expMeasure 1, 0 ≤ h := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_iff]; refine measure_mono_null
    (show {h : ℝ | ¬0 ≤ h} ⊆ (Set.Ioi (0 : ℝ))ᶜ from fun h hh hpos ↦ hh (le_of_lt hpos)) ?_
  rw [MeasureTheory.prob_compl_eq_one_sub measurableSet_Ioi, expMeasure_one_Ioi le_rfl]; norm_num

private theorem integral_exp_neg_mul_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    (∫ h : ℝ, Real.exp (-(c * h)) ∂ProbabilityTheory.expMeasure 1) = (1 + c)⁻¹ := by
  change (∫ h : ℝ, Real.exp (-(c * h)) ∂volume.withDensity fun x ↦
    ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 1 x)) = (1 + c)⁻¹
  simp only [ENNReal.ofReal]; rw [integral_withDensity_eq_integral_smul
    (ProbabilityTheory.measurable_gammaPDFReal 1 1).real_toNNReal]
  have hcongr : (fun h : ℝ ↦
      Real.toNNReal (ProbabilityTheory.gammaPDFReal 1 1 h) • Real.exp (-(c * h))) =
      Set.indicator (Set.Ici 0) (fun h : ℝ ↦ h ^ ((1 : ℝ) - 1) * Real.exp (-((1 + c) * h))) := by
    ext h; simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _
      (ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one zero_lt_one h)]
    by_cases hh : 0 ≤ h
    · simp only [ProbabilityTheory.gammaPDFReal, hh, ↓reduceIte, Set.mem_Ici,
        Set.indicator_of_mem, Real.one_rpow, Real.Gamma_one, div_self one_ne_zero, one_mul,
        mul_assoc, ← Real.exp_add]; congr 2; ring
    · simp [ProbabilityTheory.gammaPDFReal, hh]
  rw [hcongr, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (by linarith)]; simp

private theorem integral_typeOverlapDiscreteMeasure_any (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (φ : ℕ × ℕ → ℝ) :
    (∫ p : ℕ × ℕ, φ p ∂typeOverlapDiscreteMeasure net k) =
      ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), net.scheme.overlapProb k i t * φ (i, t) := by
  rw [typeOverlapDiscreteMeasure_def, (integrable_and_integral_finset_sum_measure _ _ φ
    (fun _ _ ↦ (integrable_and_integral_finset_sum_measure _ _ φ fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).1)).2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; have hm := Finset.mem_Icc.mp hi
  rw [(integrable_and_integral_finset_sum_measure _ _ φ
    (fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg
    (net.typeProb.nonneg i hm.1 hm.2) (net.scheme.nonneg hk1 hkK hm.1 hm.2 t)),
    integral_dirac, smul_eq_mul, mul_assoc]

private theorem finset_sum_measure_apply_eq_zero {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) (h : ∀ i ∈ s, μ i A = 0) :
    (∑ i ∈ s, μ i) A = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, h a (Finset.mem_insert_self _ _), zero_add,
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)]

private theorem typeOverlapDiscreteMeasure_ae_le (net : D2DNetworkParams) (k : ℕ) :
    ∀ᵐ p : ℕ × ℕ ∂typeOverlapDiscreteMeasure net k, p.2 ≤ k := by
  rw [ae_iff, typeOverlapDiscreteMeasure_def]
  refine finset_sum_measure_apply_eq_zero _ _ _ fun i _ ↦
    finset_sum_measure_apply_eq_zero _ _ _ fun t ht ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp [le_trans (Finset.mem_Icc.mp ht).2 (min_le_left k i)]

private theorem integrable_of_integrable_min_pointConfig
    {Φ : Measure ℂ} (hΦ : Φ ∈ pointConfigSet) {g : ℂ → ℝ} (hg : Measurable g)
    (hg_ae : ∀ᵐ x ∂Φ, 0 ≤ g x) (hg_min : Integrable (fun x : ℂ ↦ min (g x) 1) Φ) :
    Integrable g Φ := by
  let e : ℕ → Option ℂ := pointConfigEnum ⟨Φ, hΦ⟩
  have hΦ_sum : Φ = Measure.sum fun n ↦ (e n).elim 0 Measure.dirac :=
    sum_pointConfigEnum ⟨Φ, hΦ⟩
  have he_nn : ∀ (n : ℕ) (x : ℂ), e n = some x → 0 ≤ g x := by
    intro n x hnx
    by_contra hlt
    have hm : MeasurableSet {z : ℂ | ¬0 ≤ g z} := (measurableSet_le measurable_const hg).compl
    have hnull : Φ {z : ℂ | ¬0 ≤ g z} = 0 := ae_iff.mp hg_ae
    rw [hΦ_sum, Measure.sum_apply _ hm] at hnull
    have h0 := tsum_eq_zero_iff.mp hnull n
    rw [hnx] at h0
    simp [hlt] at h0
  let b : ℕ → ℝ := fun n ↦ (e n).elim 0 (fun x ↦ min (g x) 1)
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ by
    cases hn : e n with
    | none => simp [b, hn]
    | some x => simp [b, hn, he_nn n x hn]
  have hmin_lt_top : ∫⁻ x, ENNReal.ofReal (min (g x) 1) ∂Φ < ∞ := by
    have hae_eq : (fun x : ℂ ↦ ENNReal.ofReal (min (g x) 1)) =ᵐ[Φ]
        fun x : ℂ ↦ ‖min (g x) 1‖ₑ := by
      filter_upwards [hg_ae] with x hx
      rw [Real.eNorm_of_nonneg (le_min hx zero_le_one)]
    rw [lintegral_congr_ae hae_eq]; exact hg_min.2
  have htsum_b : ∑' n : ℕ, ENNReal.ofReal (b n) =
      ∫⁻ x, ENNReal.ofReal (min (g x) 1) ∂Φ := by
    conv_rhs => rw [hΦ_sum, lintegral_sum_measure]
    refine tsum_congr fun n ↦ ?_
    cases hn : e n with
    | none => simp [b, hn]
    | some x => simp [b, hn]
  have htsum_b_lt : ∑' n : ℕ, ((b n).toNNReal : ℝ≥0∞) < ∞ := by
    change ∑' n : ℕ, ENNReal.ofReal (b n) < ∞; rw [htsum_b]; exact hmin_lt_top
  have hb_sum : Summable b := by
    have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_b_lt.ne
    simpa only [Real.coe_toNNReal _ (hb_nn _)] using NNReal.summable_coe.mpr hnn
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds 0) := hb_sum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb_tend (1 / 2) (by norm_num)
  let c : ℕ → ℝ := fun n ↦ (e n).elim 0 g
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ by
    cases hn : e n with
    | none => simp [c, hn]
    | some x => simp [c, hn, he_nn n x hn]
  have hcb : ∀ n ≥ N, c n = b n := by
    intro n hn
    have hdist : b n < 1 / 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nn n)] at this; exact this
    cases hn_eq : e n with
    | none => simp [c, b, hn_eq]
    | some x =>
      have hmin1 : min (g x) 1 < 1 := by
        have : b n = min (g x) 1 := by simp [b, hn_eq]
        linarith
      have hgx : g x < 1 := by rcases min_cases (g x) 1 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      simp [c, b, hn_eq, min_eq_left hgx.le]
  have hc_sum : Summable c := by
    rw [← summable_nat_add_iff N]
    exact ((summable_nat_add_iff N).mpr hb_sum).congr fun n ↦
      (hcb (n + N) (Nat.le_add_left N n)).symm
  have htsum_c_lt : ∑' n : ℕ, ENNReal.ofReal (c n) < ∞ := by
    have hnn : Summable fun n ↦ (c n).toNNReal :=
      NNReal.summable_coe.mp (hc_sum.congr fun n ↦ (Real.coe_toNNReal _ (hc_nn n)).symm)
    change ∑' n : ℕ, ((c n).toNNReal : ℝ≥0∞) < ∞
    rw [lt_top_iff_ne_top]; exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn
  have htsum_c_eq : ∑' n : ℕ, ENNReal.ofReal (c n) = ∫⁻ x, ‖g x‖ₑ ∂Φ := by
    have hae_eq : (fun x : ℂ ↦ ‖g x‖ₑ) =ᵐ[Φ] fun x : ℂ ↦ ENNReal.ofReal (g x) := by
      filter_upwards [hg_ae] with x hx; rw [Real.eNorm_of_nonneg hx]
    rw [lintegral_congr_ae hae_eq, hΦ_sum, lintegral_sum_measure]
    refine tsum_congr fun n ↦ ?_
    cases hn : e n with
    | none => simp [c, hn]
    | some x => simp [c, hn]
  exact ⟨hg.aestronglyMeasurable, by
    change (∫⁻ x, ‖g x‖ₑ ∂Φ) < ∞; rw [← htsum_c_eq]; exact htsum_c_lt⟩

/-- Appendix C (lines 726–741): averaging the conditional link success probability
`P_{\mathrm{s}}^{(k)}(\theta, \Phi) = \mathbb{P}(\mathsf{SIR}_o^{(k)} > \theta \mid \Phi)`
over desired-link Rayleigh fading `h₀ ~ Exp(1)` and independent interferer marks yields
`exp (∫ x, log (condSuccessFactor net ℓ x₀ k θ x) ∂Φ)` for any locally finite integer-valued
point configuration `Φ ∈ pointConfigSet`. -/
theorem condSuccessProb_eq_exp_integral_log (net : D2DNetworkParams)
    {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ) {Φ : Measure ℂ} (hΦ : Φ ∈ pointConfigSet)
    (hℓ_ae : ∀ᵐ x ∂Φ, 0 ≤ ℓ x)
    (hΦ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) Φ) :
    condSuccessProb net ℓ x₀ k θ Φ =
      Real.exp (∫ x, Real.log (condSuccessFactor net ℓ x₀ k θ x) ∂Φ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let μ_M : Measure (Measure MarkedInterferer) := condMarkingMeasure net k Φ
  have : IsProbabilityMeasure μ_M := isProbabilityMeasure_condMarkingMeasure net k hΦ
  let e : ℕ → Option ℂ := pointConfigEnum ⟨Φ, hΦ⟩
  have hΦ_sum : Φ = Measure.sum fun n ↦ (e n).elim 0 Measure.dirac :=
    sum_pointConfigEnum ⟨Φ, hΦ⟩
  have hμ_M_eq : μ_M = (condMarkKernel net k).optionalTupleMarking ℕ e :=
    condMarkingMeasure_of_mem net k hΦ
  have he_nonneg : ∀ (n : ℕ) (x : ℂ), e n = some x → 0 ≤ ℓ x := by
    intro n x hnx
    by_contra hlt
    have hm : MeasurableSet {z : ℂ | ¬0 ≤ ℓ z} := (measurableSet_le measurable_const hℓ_meas).compl
    have hnull : Φ {z : ℂ | ¬0 ≤ ℓ z} = 0 := ae_iff.mp hℓ_ae
    rw [hΦ_sum, Measure.sum_apply _ hm] at hnull
    have h0 := tsum_eq_zero_iff.mp hnull n
    rw [hnx] at h0; simp [hlt] at h0
  have hΦ_int_ℓ : Integrable ℓ Φ :=
    integrable_of_integrable_min_pointConfig hΦ hℓ_meas hℓ_ae hΦ_int
  have hbind : μ_M.bind id =
      Measure.sum fun n ↦ (e n).elim 0 fun x ↦
        (Measure.dirac x).prod (interfererMarkMeasure net k) := by
    rw [hμ_M_eq, Kernel.bind_optionalTupleMarking]
    congr 1; ext n
    cases hn : e n with
    | none => rfl
    | some x =>
      dsimp only [Option.elim]
      rw [Kernel.prod_apply, Kernel.id_apply, condMarkKernel_apply net hk1 hkK x]
  let B : Set MarkedInterferer :=
    {m : MarkedInterferer | m.2.2 < 0 ∨ ¬0 ≤ ℓ m.1 ∨ ¬m.2.1.2 ≤ k}
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {m : MarkedInterferer | m.2.2 < 0} :=
      measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const
    have h2 : MeasurableSet {m : MarkedInterferer | ¬0 ≤ ℓ m.1} :=
      (measurableSet_le measurable_const (hℓ_meas.comp measurable_fst)).compl
    have h3 : MeasurableSet {m : MarkedInterferer | ¬m.2.1.2 ≤ k} :=
      (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | ¬p.2 ≤ k}))
    exact h1.union (h2.union h3)
  have hbind_B : (μ_M.bind id) B = 0 := by
    rw [hbind, Measure.sum_apply _ hB_meas]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    cases hn : e n with
    | none => simp
    | some x =>
      have hx0 : 0 ≤ ℓ x := he_nonneg n x hn
      have hB1 : ((Measure.dirac x).prod (interfererMarkMeasure net k))
          {m : MarkedInterferer | m.2.2 < 0} = 0 := by
        rw [show {m : MarkedInterferer | m.2.2 < 0} =
            Set.univ ×ˢ (Set.univ ×ˢ Set.Iio (0 : ℝ)) by ext ⟨a, p, h⟩; simp,
          Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod]
        have hexp0 : ProbabilityTheory.expMeasure 1 (Set.Iio (0 : ℝ)) = 0 := by
          have hae := expMeasure_one_ae_nonneg; rw [ae_iff] at hae; simpa [Set.Iio] using hae
        simp [hexp0]
      have hB2 : ((Measure.dirac x).prod (interfererMarkMeasure net k))
          {m : MarkedInterferer | ¬0 ≤ ℓ m.1} = 0 := by
        have hs : MeasurableSet {a : ℂ | ¬0 ≤ ℓ a} :=
          (measurableSet_le measurable_const hℓ_meas).compl
        rw [show {m : MarkedInterferer | ¬0 ≤ ℓ m.1} =
            {a : ℂ | ¬0 ≤ ℓ a} ×ˢ Set.univ by ext ⟨a, z⟩; simp,
          Measure.prod_prod, Measure.dirac_apply' _ hs]
        simp [hx0]
      have hB3 : ((Measure.dirac x).prod (interfererMarkMeasure net k))
          {m : MarkedInterferer | ¬m.2.1.2 ≤ k} = 0 := by
        rw [show {m : MarkedInterferer | ¬m.2.1.2 ≤ k} =
            Set.univ ×ˢ ({p : ℕ × ℕ | ¬p.2 ≤ k} ×ˢ Set.univ) by ext ⟨a, p, h⟩; simp,
          Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod]
        have hle0 : typeOverlapDiscreteMeasure net k {p : ℕ × ℕ | ¬p.2 ≤ k} = 0 :=
          ae_iff.mp (typeOverlapDiscreteMeasure_ae_le net k)
        rw [hle0]; simp
      have hsub : B ⊆ {m : MarkedInterferer | m.2.2 < 0} ∪
          ({m : MarkedInterferer | ¬0 ≤ ℓ m.1} ∪ {m : MarkedInterferer | ¬m.2.1.2 ≤ k}) :=
        fun m hm ↦ hm
      dsimp only [Option.elim]
      exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
        rw [hB1, zero_add]; exact (measure_union_le _ _).trans (by rw [hB2, hB3, add_zero]))))
        bot_le
  have hae_M_valid : ∀ᵐ M ∂μ_M, ∀ᵐ m ∂M, 0 ≤ m.2.2 ∧ 0 ≤ ℓ m.1 ∧ m.2.1.2 ≤ k := by
    have hlint : ∫⁻ M, M B ∂μ_M = 0 := by
      change (∫⁻ M, id M B ∂μ_M) = 0
      rw [← Measure.bind_apply hB_meas aemeasurable_id]; exact hbind_B
    have hae0 := (lintegral_eq_zero_iff (Measure.measurable_coe hB_meas)).mp hlint
    filter_upwards [hae0] with M hMB
    rw [ae_iff]
    refine measure_mono_null (fun m hm ↦ ?_) hMB
    by_contra hnot
    exact hm (by simp only [B, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot; exact hnot)
  have hker_meas : Measurable fun m : MarkedInterferer ↦ interferenceKernel net.P ℓ m 0 := by
    simp_rw [interferenceKernel_def]
    have ht : Measurable fun m : MarkedInterferer ↦ (m.2.1.2 : ℝ) :=
      (Measurable.of_discrete (α := ℕ × ℕ) (f := fun p ↦ (p.2 : ℝ))).comp
        (measurable_fst.comp measurable_snd)
    exact ((ht.mul_const net.P).mul (measurable_snd.comp measurable_snd)).mul
      (hℓ_meas.comp measurable_fst)
  have hae_M_int : ∀ᵐ M ∂μ_M, Integrable (fun m ↦ interferenceKernel net.P ℓ m 0) M := by
    have hmark_eint : ∫⁻ z : InterfererMark, ENNReal.ofReal (max z.2 0)
        ∂interfererMarkMeasure net k = 1 := by
      rw [interfererMarkMeasure_def, lintegral_prod_symm _ (by fun_prop)]
      have hconst : ∀ y : ℝ,
          (∫⁻ x : ℕ × ℕ, ENNReal.ofReal (max (x, y).2 0) ∂typeOverlapDiscreteMeasure net k) =
            ENNReal.ofReal (max y 0) := fun y ↦ by
        dsimp only; rw [lintegral_const, measure_univ, mul_one]
      simp_rw [hconst]
      have hint_max : Integrable (fun b : ℝ ↦ max b 0) (ProbabilityTheory.expMeasure 1) := by
        refine (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).mono'
          (by fun_prop) (expMeasure_one_ae_nonneg.mono fun b hb ↦ ?_)
        rw [Real.norm_of_nonneg (le_max_right _ _), max_eq_left hb, pow_one]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_max
        (Filter.Eventually.of_forall fun b ↦ le_max_right _ _)]
      have heq1 : ∫ b : ℝ, max b 0 ∂ProbabilityTheory.expMeasure 1 = 1 := by
        calc ∫ b : ℝ, max b 0 ∂ProbabilityTheory.expMeasure 1
            = ∫ b : ℝ, b ∂ProbabilityTheory.expMeasure 1 :=
              integral_congr_ae (expMeasure_one_ae_nonneg.mono fun b hb ↦ max_eq_left hb)
          _ = 1 := by simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one]
      rw [heq1, ENNReal.ofReal_one]
    have hlint_lt : ∫⁻ M, (∫⁻ m, ‖interferenceKernel net.P ℓ m 0‖ₑ ∂M) ∂μ_M < ∞ := by
      change ∫⁻ M, (∫⁻ m, ‖interferenceKernel net.P ℓ m 0‖ₑ ∂id M) ∂μ_M < ∞
      rw [← Measure.lintegral_bind aemeasurable_id hker_meas.eNorm.aemeasurable,
        hbind, lintegral_sum_measure]
      have hterm_le : ∀ n : ℕ,
          (∫⁻ m, ‖interferenceKernel net.P ℓ m 0‖ₑ
            ∂((e n).elim 0 fun x ↦ (Measure.dirac x).prod (interfererMarkMeasure net k))) ≤
          ENNReal.ofReal ((k : ℝ) * net.P) * ((e n).elim 0 fun x ↦ ENNReal.ofReal (ℓ x)) := by
        intro n
        cases hn : e n with
        | none => simp
        | some x =>
          have hx0 : 0 ≤ ℓ x := he_nonneg n x hn
          dsimp only [Option.elim]
          rw [lintegral_prod _ hker_meas.eNorm.aemeasurable, lintegral_dirac' _ (by fun_prop)]
          have hae_z : ∀ᵐ z : InterfererMark ∂interfererMarkMeasure net k,
              ‖interferenceKernel net.P ℓ (x, z) 0‖ₑ ≤
                ENNReal.ofReal ((k : ℝ) * net.P) * ENNReal.ofReal (max z.2 0) *
                  ENNReal.ofReal (ℓ x) := by
            have hae_t : ∀ᵐ z : InterfererMark ∂interfererMarkMeasure net k, z.1.2 ≤ k := by
              rw [interfererMarkMeasure_def]
              exact Measure.quasiMeasurePreserving_fst.ae (typeOverlapDiscreteMeasure_ae_le net k)
            have hae_h : ∀ᵐ z : InterfererMark ∂interfererMarkMeasure net k, 0 ≤ z.2 := by
              rw [interfererMarkMeasure_def]
              exact Measure.quasiMeasurePreserving_snd.ae expMeasure_one_ae_nonneg
            filter_upwards [hae_t, hae_h] with z hzt hzh
            have hnn0 : 0 ≤ (z.1.2 : ℝ) * net.P * z.2 * ℓ x :=
              mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) net.hP.le) hzh) hx0
            rw [interferenceKernel_def, Real.eNorm_of_nonneg hnn0, max_eq_left hzh,
              ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) net.hP.le),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) net.hP.le) hzh)]
            refine ENNReal.ofReal_le_ofReal ?_
            have htk : (z.1.2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hzt
            gcongr; exact net.hP.le
          calc ∫⁻ z : InterfererMark, ‖interferenceKernel net.P ℓ (x, z) 0‖ₑ
                ∂interfererMarkMeasure net k
              ≤ ∫⁻ z : InterfererMark,
                  ENNReal.ofReal ((k : ℝ) * net.P) * ENNReal.ofReal (max z.2 0) *
                    ENNReal.ofReal (ℓ x) ∂interfererMarkMeasure net k :=
                lintegral_mono_ae hae_z
            _ = ∫⁻ z : InterfererMark,
                  (ENNReal.ofReal ((k : ℝ) * net.P) * ENNReal.ofReal (ℓ x)) *
                    ENNReal.ofReal (max z.2 0) ∂interfererMarkMeasure net k :=
                lintegral_congr fun z ↦ by ring
            _ = ENNReal.ofReal ((k : ℝ) * net.P) * ENNReal.ofReal (ℓ x) := by
                have hm_z : Measurable fun z : InterfererMark ↦ ENNReal.ofReal (max z.2 0) :=
                  ENNReal.measurable_ofReal.comp (measurable_snd.max measurable_const)
                rw [lintegral_const_mul _ hm_z, hmark_eint, mul_one]
      refine lt_of_le_of_lt (tsum_le_tsum hterm_le) ?_
      rw [ENNReal.tsum_mul_left]
      have htsum_ℓ : (∑' n : ℕ, (e n).elim 0 fun x ↦ ENNReal.ofReal (ℓ x)) =
          ∫⁻ x, ‖ℓ x‖ₑ ∂Φ := by
        have hae_eq : (fun x : ℂ ↦ ‖ℓ x‖ₑ) =ᵐ[Φ] fun x : ℂ ↦ ENNReal.ofReal (ℓ x) := by
          filter_upwards [hℓ_ae] with x hx; rw [Real.eNorm_of_nonneg hx]
        rw [lintegral_congr_ae hae_eq, hΦ_sum, lintegral_sum_measure]
        refine tsum_congr fun n ↦ ?_
        cases hn : e n with
        | none => simp
        | some x => simp
      rw [htsum_ℓ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΦ_int_ℓ.2
    filter_upwards [ae_lt_top (Measure.measurable_lintegral hker_meas.eNorm) hlint_lt.ne] with M hM
    exact ⟨hker_meas.aestronglyMeasurable, hM⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) * ℓ x₀ := mul_pos hk_pos hℓx₀
  let f : MarkedInterferer → ℝ := fun m ↦
    θ * (m.2.1.2 : ℝ) * max m.2.2 0 * max (ℓ m.1) 0 / ((k : ℝ) * ℓ x₀)
  have hf_meas : Measurable f := by
    have ht : Measurable fun m : MarkedInterferer ↦ (m.2.1.2 : ℝ) :=
      (Measurable.of_discrete (α := ℕ × ℕ) (f := fun p ↦ (p.2 : ℝ))).comp
        (measurable_fst.comp measurable_snd)
    exact ((((measurable_const.mul ht).mul
      ((measurable_snd.comp measurable_snd).max measurable_const)).mul
      ((hℓ_meas.comp measurable_fst).max measurable_const)).div_const _)
  have hf_nn : ∀ m : MarkedInterferer, 0 ≤ f m := fun m ↦ by
    dsimp only [f]
    have h1 : 0 ≤ (m.2.1.2 : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ max m.2.2 0 := le_max_right _ _
    have h3 : 0 ≤ max (ℓ m.1) 0 := le_max_right _ _
    positivity
  have hcond_eq_lint :
      ENNReal.ofReal (condSuccessProb net ℓ x₀ k θ Φ) =
        ∫⁻ M, (ENNReal.expNeg (∫⁻ m, ENNReal.ofReal (f m) ∂M) : ℝ≥0∞) ∂μ_M := by
    have htot_meas : Measurable (totalInterference id net.P ℓ) := by
      have htot_eq : totalInterference id net.P ℓ =
          fun M : Measure MarkedInterferer ↦ ∫ m, interferenceKernel net.P ℓ m 0 ∂M :=
        funext fun M ↦ by rw [totalInterference_def, ProbabilityTheory.shotNoise_def]; rfl
      rw [htot_eq]; exact measurable_integral_measure hker_meas
    have hae_tot_nn : ∀ᵐ M ∂μ_M, 0 ≤ totalInterference id net.P ℓ M := by
      filter_upwards [hae_M_valid] with M hM
      rw [totalInterference_def, ProbabilityTheory.shotNoise_def]
      refine MeasureTheory.integral_nonneg_of_ae (hM.mono fun m ⟨hm_h, hm_ℓ, _⟩ ↦ ?_)
      dsimp only; rw [interferenceKernel_def]
      have h1 : 0 ≤ (m.2.1.2 : ℝ) := Nat.cast_nonneg _; have hP : 0 ≤ net.P := net.hP.le; positivity
    let S : Set (Measure MarkedInterferer × ℝ) :=
      {p | ENNReal.ofReal θ < esir k net.P ℓ x₀ p.2 (totalInterference id net.P ℓ p.1)}
    let T : Set (Measure MarkedInterferer × ℝ) :=
      {p | θ * totalInterference id net.P ℓ p.1 / (net.P * ((k : ℝ) * ℓ x₀)) < p.2}
    have hmeas_T : MeasurableSet T :=
      measurableSet_lt ((measurable_const.mul (htot_meas.comp measurable_fst)).div_const _)
        measurable_snd
    have hae_ST : (S : Set (Measure MarkedInterferer × ℝ)) =ᵐ[
        μ_M.prod (ProbabilityTheory.expMeasure 1)] T := by
      have hae_fst : ∀ᵐ p : Measure MarkedInterferer × ℝ
          ∂(μ_M.prod (ProbabilityTheory.expMeasure 1)),
          0 ≤ totalInterference id net.P ℓ p.1 :=
        Measure.quasiMeasurePreserving_fst.ae hae_tot_nn
      filter_upwards [hae_fst] with ⟨M, h₀⟩ hM_nn
      change (ENNReal.ofReal θ < esir k net.P ℓ x₀ h₀ (totalInterference id net.P ℓ M)) ↔
        (θ * totalInterference id net.P ℓ M / (net.P * ((k : ℝ) * ℓ x₀)) < h₀)
      rw [esir_gt_ofReal_iff k net.P ℓ x₀ h₀ hM_nn hθ, signalPower_def]
      have hP : 0 < net.P := net.hP
      have hden2 : 0 < net.P * ((k : ℝ) * ℓ x₀) := mul_pos hP hden_pos
      rw [div_lt_iff₀ hden2]
      have heq_rhs : (k : ℝ) * net.P * h₀ * ℓ x₀ = h₀ * (net.P * ((k : ℝ) * ℓ x₀)) := by ring
      rw [heq_rhs]
    have hprod_S : (μ_M.prod (ProbabilityTheory.expMeasure 1)) S =
        ∫⁻ M, (ENNReal.expNeg (∫⁻ m, ENNReal.ofReal (f m) ∂M) : ℝ≥0∞) ∂μ_M := by
      rw [measure_congr hae_ST, MeasureTheory.Measure.prod_apply hmeas_T]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_tot_nn, hae_M_valid, hae_M_int] with M hM_nn hM_val hM_int
      have hpre : Prod.mk M ⁻¹' T =
          Set.Ioi (θ * totalInterference id net.P ℓ M / (net.P * ((k : ℝ) * ℓ x₀))) := by
        ext h₀; simp [T]
      have hP : 0 < net.P := net.hP
      rw [hpre, expMeasure_one_Ioi (div_nonneg (mul_nonneg hθ hM_nn) (mul_pos hP hden_pos).le)]
      have hf_eq : f =ᵐ[M] fun m ↦
          (θ / (net.P * ((k : ℝ) * ℓ x₀))) * interferenceKernel net.P ℓ m 0 := by
        filter_upwards [hM_val] with m ⟨hm_h, hm_ℓ, _⟩
        dsimp only [f]; rw [max_eq_left hm_h, max_eq_left hm_ℓ, interferenceKernel_def]
        field_simp [net.hP.ne', hden_pos.ne']
      have hf_int_M : Integrable f M := (hM_int.const_mul _).congr hf_eq.symm
      have hf_lint_eq : ∫⁻ m, ENNReal.ofReal (f m) ∂M =
          ENNReal.ofReal (θ * totalInterference id net.P ℓ M / (net.P * ((k : ℝ) * ℓ x₀))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf_int_M (Filter.Eventually.of_forall hf_nn)]
        congr 1
        rw [integral_congr_ae hf_eq, integral_const_mul, totalInterference_def,
          ProbabilityTheory.shotNoise_def]
        dsimp only [id]; ring
      rw [hf_lint_eq]
      change ENNReal.ofReal (Real.exp (-(θ * totalInterference id net.P ℓ M /
          (net.P * ((k : ℝ) * ℓ x₀))))) =
        (ENNReal.expNeg ((θ * totalInterference id net.P ℓ M /
          (net.P * ((k : ℝ) * ℓ x₀))).toNNReal : ℝ≥0∞) : ℝ≥0∞)
      rw [ENNReal.expNeg_coe,
        Real.coe_toNNReal _ (div_nonneg (mul_nonneg hθ hM_nn) (mul_pos hP hden_pos).le)]
      rfl
    rw [condSuccessProb_def]
    change ENNReal.ofReal ((μ_M.prod (ProbabilityTheory.expMeasure 1)) S).toReal = _
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hprod_S
  have hlhs_prod :
      (∏' n : ℕ, (e n).elim 1 fun x ↦
        ∫⁻ z : InterfererMark, (ENNReal.expNeg (ENNReal.ofReal (f (x, z))) : ℝ≥0∞)
          ∂condMarkKernel net k x) =
      ∏' n : ℕ, (e n).elim 1 fun x ↦ ENNReal.ofReal (condSuccessFactor net ℓ x₀ k θ x) := by
    refine tprod_congr fun n ↦ ?_
    cases hn : e n with
    | none => rfl
    | some x =>
      have hx0 : 0 ≤ ℓ x := he_nonneg n x hn
      dsimp only [Option.elim]
      rw [condMarkKernel_apply net hk1 hkK x]
      have hint_exp : Integrable (fun z : InterfererMark ↦ Real.exp (-f (x, z)))
          (interfererMarkMeasure net k) :=
        Integrable.of_bound (Measurable.aestronglyMeasurable
          ((hf_meas.comp (measurable_const.prodMk measurable_id)).neg.exp)) 1
          (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff,
              Right.neg_nonpos_iff]
            exact hf_nn (x, z))
      have heq_sub :
          (fun z : InterfererMark ↦ (ENNReal.expNeg (ENNReal.ofReal (f (x, z))) : ℝ≥0∞)) =
          fun z : InterfererMark ↦ ENNReal.ofReal (Real.exp (-f (x, z))) := by
        ext z
        change (ENNReal.expNeg ((f (x, z)).toNNReal : ℝ≥0∞) : ℝ≥0∞) =
          ENNReal.ofReal (Real.exp (-f (x, z)))
        rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (hf_nn (x, z))]; rfl
      rw [heq_sub, ← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      congr 1
      rw [interfererMarkMeasure_def, MeasureTheory.integral_prod _ (by
        rwa [← interfererMarkMeasure_def])]
      have hslice : ∀ p : ℕ × ℕ,
          (∫ h : ℝ, Real.exp (-f (x, (p, h))) ∂ProbabilityTheory.expMeasure 1) =
            (1 + θ * (p.2 : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹ := fun p ↦ by
        let c : ℝ := θ * (p.2 : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀)
        have hc : 0 ≤ c := by have h1 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _; positivity
        have hae : (fun h : ℝ ↦ Real.exp (-f (x, (p, h)))) =ᵐ[ProbabilityTheory.expMeasure 1]
            fun h : ℝ ↦ Real.exp (-(c * h)) :=
          expMeasure_one_ae_nonneg.mono fun h hh ↦ by
            dsimp only [f, c]; rw [max_eq_left hh, max_eq_left hx0]; congr 2; ring
        rw [integral_congr_ae hae, integral_exp_neg_mul_expMeasure_one hc]
      simp_rw [hslice, integral_typeOverlapDiscreteMeasure_any net hk1 hkK, condSuccessFactor_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [div_eq_mul_inv]; congr 1; congr 1; ring
  have hlhs_eq :
      ENNReal.ofReal (condSuccessProb net ℓ x₀ k θ Φ) =
        ∏' n : ℕ, (e n).elim 1 fun x ↦ ENNReal.ofReal (condSuccessFactor net ℓ x₀ k θ x) := by
    rw [hcond_eq_lint, hμ_M_eq]
    change (∫⁻ M, (ENNReal.expNeg (∫⁻ m, (ENNReal.ofReal ∘ f) m ∂M) : ℝ≥0∞)
        ∂((condMarkKernel net k).optionalTupleMarking ℕ e)) = _
    rw [Kernel.lintegral_expNeg_optionalTupleMarking _ e (ENNReal.measurable_ofReal.comp hf_meas)]
    exact hlhs_prod
  have hrhs_eq :
      ENNReal.ofReal (Real.exp (∫ x, Real.log (condSuccessFactor net ℓ x₀ k θ x) ∂Φ)) =
        ∏' n : ℕ, (e n).elim 1 fun x ↦ ENNReal.ofReal (condSuccessFactor net ℓ x₀ k θ x) := by
    let u : ℂ → ℝ := fun x ↦ -Real.log (condSuccessFactor net ℓ x₀ k θ x)
    have hu_meas : Measurable u :=
      (Real.measurable_log.comp (measurable_condSuccessFactor net hℓ_meas x₀ k θ)).neg
    have hu_ae : ∀ᵐ x ∂Φ, 0 ≤ u x := by
      filter_upwards [hℓ_ae] with x hx
      dsimp only [u]; rw [Right.nonneg_neg_iff]
      exact Real.log_nonpos (condSuccessFactor_pos net hℓx₀ hk1 hkK hθ hx).le
        (condSuccessFactor_le_one net hℓx₀ hk1 hkK hθ hx)
    have hu_min_int : Integrable (fun x : ℂ ↦ min (u x) 1) Φ := by
      refine (hΦ_int.const_mul (max 2 2 * max (θ / ℓ x₀) 1)).mono'
        ((hu_meas.min measurable_const).aestronglyMeasurable) ?_
      filter_upwards [hℓ_ae] with x hx
      have hpos := condSuccessFactor_pos net hℓx₀ hk1 hkK hθ hx
      have hle1 := condSuccessFactor_le_one net hℓx₀ hk1 hkK hθ hx
      have hu0 : 0 ≤ u x := by
        dsimp only [u]; rw [Right.nonneg_neg_iff]; exact Real.log_nonpos hpos.le hle1
      rw [Real.norm_of_nonneg (le_min hu0 zero_le_one)]
      have h2 : min (1 - condSuccessFactor net ℓ x₀ k θ x) 1 ≤ max (θ / ℓ x₀) 1 * min (ℓ x) 1 := by
        by_cases hℓ1 : ℓ x ≤ 1
        · rw [min_eq_left hℓ1]
          exact (min_le_left _ _).trans ((one_sub_condSuccessFactor_le net hℓx₀ hk1 hkK hθ hx).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
        · push Not at hℓ1; rw [min_eq_right hℓ1.le, mul_one]
          exact (min_le_right _ _).trans (le_max_right _ _)
      have hlog : min (u x) 1 ≤ max (2 * 1) 2 * min (1 - condSuccessFactor net ℓ x₀ k θ x) 1 := by
        dsimp only [u]
        have h1u0 : 0 ≤ 1 - condSuccessFactor net ℓ x₀ k θ x := by linarith
        rw [min_eq_left (by linarith : 1 - condSuccessFactor net ℓ x₀ k θ x ≤ 1)]
        by_cases hhalf : 1 / 2 ≤ condSuccessFactor net ℓ x₀ k θ x
        · have hle : Real.log (condSuccessFactor net ℓ x₀ k θ x)⁻¹ ≤
              (condSuccessFactor net ℓ x₀ k θ x)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          have hsub : (condSuccessFactor net ℓ x₀ k θ x)⁻¹ - 1 ≤
              2 * (1 - condSuccessFactor net ℓ x₀ k θ x) := by
            rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
          have hneg : -Real.log (condSuccessFactor net ℓ x₀ k θ x) ≤
              2 * (1 - condSuccessFactor net ℓ x₀ k θ x) := by
            linarith [Real.log_inv (condSuccessFactor net ℓ x₀ k θ x)]
          exact (min_le_left _ _).trans (hneg.trans
            (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ max (2 * 1) 2) h1u0))
        · push Not at hhalf
          exact (min_le_right _ _).trans ((by linarith : (1 : ℝ) ≤
            2 * (1 - condSuccessFactor net ℓ x₀ k θ x)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) h1u0))
      calc min (u x) 1 ≤ max (2 * 1) 2 * min (1 - condSuccessFactor net ℓ x₀ k θ x) 1 := hlog
        _ ≤ max 2 2 * (max (θ / ℓ x₀) 1 * min (ℓ x) 1) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = max 2 2 * max (θ / ℓ x₀) 1 * min (ℓ x) 1 := by ring
    have hu_int : Integrable u Φ :=
      integrable_of_integrable_min_pointConfig hΦ hu_meas hu_ae hu_min_int
    have hlog_eq : ∫ x, Real.log (condSuccessFactor net ℓ x₀ k θ x) ∂Φ = -∫ x, u x ∂Φ := by
      simp only [u, integral_neg, neg_neg]
    have hu_nn : 0 ≤ ∫ x, u x ∂Φ := integral_nonneg_of_ae hu_ae
    have hexp_coe : ENNReal.ofReal (Real.exp (-∫ x, u x ∂Φ)) =
        (ENNReal.expNeg (ENNReal.ofReal (∫ x, u x ∂Φ)) : ℝ≥0∞) := by
      change ENNReal.ofReal (Real.exp (-∫ x, u x ∂Φ)) =
        (ENNReal.expNeg ((∫ x, u x ∂Φ).toNNReal : ℝ≥0∞) : ℝ≥0∞)
      rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ hu_nn]; rfl
    rw [hlog_eq, hexp_coe, ofReal_integral_eq_lintegral_ofReal hu_int hu_ae]
    have hlint_sum : ∫⁻ x, ENNReal.ofReal (u x) ∂Φ =
        ∑' n : ℕ, (e n).elim 0 fun x ↦ ENNReal.ofReal (u x) := by
      rw [hΦ_sum, lintegral_sum_measure]
      refine tsum_congr fun n ↦ ?_
      cases hn : e n with
      | none => simp
      | some x => simp
    rw [hlint_sum, ENNReal.coe_expNeg_tsum]
    refine tprod_congr fun n ↦ ?_
    cases hn : e n with
    | none => simp
    | some x =>
      have hx0 : 0 ≤ ℓ x := he_nonneg n x hn
      have hpos := condSuccessFactor_pos net hℓx₀ hk1 hkK hθ hx0
      have hle1 := condSuccessFactor_le_one net hℓx₀ hk1 hkK hθ hx0
      have hux : 0 ≤ u x := by
        dsimp only [u]; rw [Right.nonneg_neg_iff]; exact Real.log_nonpos hpos.le hle1
      dsimp only [Option.elim]
      change (ENNReal.expNeg ((u x).toNNReal : ℝ≥0∞) : ℝ≥0∞) =
        ENNReal.ofReal (condSuccessFactor net ℓ x₀ k θ x)
      rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ hux]
      dsimp only [u]; rw [neg_neg, Real.exp_log hpos]; rfl
  have hcond_nn : 0 ≤ condSuccessProb net ℓ x₀ k θ Φ := by
    rw [condSuccessProb_def]; exact ENNReal.toReal_nonneg
  have hfinal := congrArg ENNReal.toReal (hlhs_eq.trans hrhs_eq.symm)
  rwa [ENNReal.toReal_ofReal hcond_nn, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hfinal

/-- Conditional link success probability on a finite interferer set `S` (Appendix C, line 740):
`P_{\mathrm{s}}^{(k)}(\theta, \sum_{x \in S} \delta_x) =
\prod_{x \in S} \sum_{i=1}^K p_i \sum_t p_{k,i}^{(t)} / (1 + \theta (t/k) (\ell(x)/\ell(x_0)))`. -/
theorem condSuccessProb_finset_eq_prod (net : D2DNetworkParams) {ℓ : ℂ → ℝ}
    (hℓ_meas : Measurable ℓ) (x₀ : ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ)
    (hℓx₀ : 0 < ℓ x₀) (S : Finset ℂ) (hℓ_nonneg : ∀ x ∈ S, 0 ≤ ℓ x) :
    condSuccessProb net ℓ x₀ k θ (∑ x ∈ S, Measure.dirac x) =
      ∏ x ∈ S, ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t / (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀)) := by
  let Φ : Measure ℂ := ∑ x ∈ S, Measure.dirac x
  have hΦ_fin : IsFiniteMeasure Φ := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Φ, Finset.sum_empty]; infer_instance
    | insert a s ha ih =>
      change IsFiniteMeasure (∑ x ∈ insert a s, Measure.dirac x)
      rw [Finset.sum_insert ha]
      have : IsFiniteMeasure (∑ x ∈ s, Measure.dirac x) := ih fun x hx ↦
        hℓ_nonneg x (Finset.mem_insert_of_mem hx)
      infer_instance
  have hΦ_mem : Φ ∈ pointConfigSet :=
    (mem_pointConfigSet_iff Φ).mpr
      ⟨inferInstance, Finset.isIntegerValued_sum S fun x _ ↦ Measure.isIntegerValued_dirac x⟩
  have hℓ_ae : ∀ᵐ x ∂Φ, 0 ≤ ℓ x := by
    have hm : MeasurableSet {a : ℂ | ¬0 ≤ ℓ a} := (measurableSet_le measurable_const hℓ_meas).compl
    rw [ae_iff]
    refine finset_sum_measure_apply_eq_zero S (fun x ↦ Measure.dirac x) _ fun x hx ↦ ?_
    rw [Measure.dirac_apply' _ hm]; simp [hℓ_nonneg x hx]
  have hΦ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) Φ :=
    (integrable_and_integral_finset_sum_measure S (fun x ↦ Measure.dirac x) _
      (fun _ _ ↦ integrable_dirac (by simp))).1
  rw [condSuccessProb_eq_exp_integral_log net hℓ_meas hℓx₀ hk1 hkK hθ hΦ_mem hℓ_ae hΦ_int]
  simp_rw [← condSuccessFactor_def net ℓ x₀ k θ]
  rw [(integrable_and_integral_finset_sum_measure S (fun x ↦ Measure.dirac x) _
    (fun _ _ ↦ integrable_dirac (by simp))).2]
  simp_rw [integral_dirac]; rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun x hx ↦
    Real.exp_log (condSuccessFactor_pos net hℓx₀ hk1 hkK hθ (hℓ_nonneg x hx))

/-! ### Complex and Real Meta Distribution Moments (Section IV-B, Theorem 2) -/

/-- Complex `b`-th moment `M_b^{(k)} = \mathbb{E}_o^![(P_{\mathrm{s}}^{(k)}(\theta, \Phi))^b]`
of the conditional link success probability for `b ∈ ℂ` (Section IV-B, line 363). -/
def metaDistMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : Ω → Measure ℂ) (Ps : Measure ℂ → ℝ) (b : ℂ) : ℂ :=
  ∫ ω, (Ps (Φ ω) : ℂ) ^ b ∂P

theorem metaDistMoment_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : Ω → Measure ℂ) (Ps : Measure ℂ → ℝ) (b : ℂ) :
    metaDistMoment P Φ Ps b = ∫ ω, (Ps (Φ ω) : ℂ) ^ b ∂P := by
  unfold metaDistMoment
  rfl

/-- Real `b`-th moment `M_b^{(k)} = \mathbb{E}_o^![(P_{\mathrm{s}}^{(k)}(\theta, \Phi))^b]`
of the conditional link success probability for `b ∈ ℝ` (Section IV-B, line 363). -/
def realMetaDistMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : Ω → Measure ℂ) (Ps : Measure ℂ → ℝ) (b : ℝ) : ℝ := ∫ ω, (Ps (Φ ω)) ^ b ∂P

theorem realMetaDistMoment_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : Ω → Measure ℂ) (Ps : Measure ℂ → ℝ) (b : ℝ) :
    realMetaDistMoment P Φ Ps b = ∫ ω, (Ps (Φ ω)) ^ b ∂P := by
  unfold realMetaDistMoment
  rfl

theorem metaDistMoment_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : Ω → Measure ℂ) (Ps : Measure ℂ → ℝ) (hnonneg : ∀ ω, 0 ≤ Ps (Φ ω)) (b : ℝ) :
    metaDistMoment P Φ Ps (b : ℂ) = ((realMetaDistMoment P Φ Ps b : ℝ) : ℂ) := by
  rw [metaDistMoment_def, realMetaDistMoment_def]
  simp_rw [← Complex.ofReal_cpow (hnonneg _)]; rw [integral_complex_ofReal]

private theorem min_neg_log_mul_le_min_one_sub {u c : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hc : 0 ≤ c) :
    min (-Real.log u * c) 1 ≤ max (2 * c) 2 * min (1 - u) 1 := by
  have h1u0 : 0 ≤ 1 - u := by linarith
  rw [min_eq_left (by linarith : 1 - u ≤ 1)]
  by_cases hhalf : 1 / 2 ≤ u
  · have hlog : -Real.log u ≤ 2 * (1 - u) := by
      have hle : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
      have hsub : u⁻¹ - 1 ≤ 2 * (1 - u) := by
        rw [inv_eq_one_div, div_sub_one hu0.ne', div_le_iff₀ hu0]; nlinarith
      linarith [Real.log_inv u]
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right hlog hc).trans
      (by rw [show 2 * (1 - u) * c = 2 * c * (1 - u) by ring]; gcongr; exact le_max_left _ _))
  · push Not at hhalf
    exact (min_le_right _ _).trans ((by linarith : (1 : ℝ) ≤ 2 * (1 - u)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h1u0))

private theorem integrable_min_condSuccessFactor_log_mul
    (net : D2DNetworkParams) {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x : ℂ, 0 ≤ ℓ x)
    (hℓ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume) {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun x : ℂ ↦ min (-Real.log (condSuccessFactor net ℓ x₀ k θ x) * c) 1)
      net.intensityMeasure := by
  rw [net.intensityMeasure_def]; refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  refine (hℓ_int.const_mul (max (2 * c) 2 * max (θ / ℓ x₀) 1)).mono'
    (((Real.measurable_log.comp (measurable_condSuccessFactor net hℓ_meas x₀ k θ)).neg.mul_const
      c).min measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpos := condSuccessFactor_pos net hℓx₀ hk1 hkK hθ (hℓ_nonneg x)
  have hle1 := condSuccessFactor_le_one net hℓx₀ hk1 hkK hθ (hℓ_nonneg x)
  rw [Real.norm_of_nonneg (le_min (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)) hc)
    zero_le_one)]
  have h2 : min (1 - condSuccessFactor net ℓ x₀ k θ x) 1 ≤ max (θ / ℓ x₀) 1 * min (ℓ x) 1 := by
    by_cases hℓ1 : ℓ x ≤ 1
    · rw [min_eq_left hℓ1]
      exact (min_le_left _ _).trans ((one_sub_condSuccessFactor_le net hℓx₀ hk1 hkK hθ
        (hℓ_nonneg x)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hℓ_nonneg x)))
    · push Not at hℓ1; rw [min_eq_right hℓ1.le, mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  exact (min_neg_log_mul_le_min_one_sub hpos hle1 hc).trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

private theorem metaDistMoment_campbell_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℂ} (net : D2DNetworkParams)
    {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x : ℂ, 0 ≤ ℓ x)
    (hℓ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume) {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ) {b : ℂ} (hb : 0 ≤ b.re)
    (hΦ : IsPoissonRandomMeasure P Φ net.intensityMeasure) :
    metaDistMoment P Φ (condSuccessProb net ℓ x₀ k θ) b =
      Complex.exp (∫ x, ((condSuccessFactor net ℓ x₀ k θ x : ℂ) ^ b - 1) ∂net.intensityMeasure) ∧
    Integrable (fun x : ℂ ↦ (condSuccessFactor net ℓ x₀ k θ x : ℂ) ^ b - 1) volume := by
  let G : ℂ → ℂ := fun x ↦ -((Real.log (condSuccessFactor net ℓ x₀ k θ x) : ℂ) * b)
  have hf_meas := measurable_condSuccessFactor net hℓ_meas x₀ k θ
  have hG_meas : Measurable G := by unfold G; fun_prop
  have hlog_nonpos : ∀ x : ℂ, Real.log (condSuccessFactor net ℓ x₀ k θ x) ≤ 0 := fun x ↦
    Real.log_nonpos (condSuccessFactor_pos net hℓx₀ hk1 hkK hθ (hℓ_nonneg x)).le
      (condSuccessFactor_le_one net hℓx₀ hk1 hkK hθ (hℓ_nonneg x))
  have hG_re : ∀ x : ℂ, 0 ≤ (G x).re := fun x ↦ by
    have := hlog_nonpos x
    simp only [G, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; nlinarith
  have hint_c : ∀ c : ℝ, 0 ≤ c →
      Integrable (fun x : ℂ ↦ min (-Real.log (condSuccessFactor net ℓ x₀ k θ x) * c) 1)
        net.intensityMeasure := fun c hc ↦
    integrable_min_condSuccessFactor_log_mul net hℓ_meas hℓ_nonneg hℓ_int hℓx₀ hk1 hkK hθ c hc
  have hG_int : Integrable (fun x ↦ min ‖G x‖ 1) net.intensityMeasure := by
    convert hint_c ‖b‖ (norm_nonneg b) using 2 with x
    simp only [G, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (hlog_nonpos x)]
  have hlog_int_min :
      Integrable (fun x : ℂ ↦ min |Real.log (condSuccessFactor net ℓ x₀ k θ x)| 1)
        net.intensityMeasure := by
    convert hint_c 1 zero_le_one using 2 with x; rw [abs_of_nonpos (hlog_nonpos x), mul_one]
  have hexp_G : ∀ x : ℂ,
      Complex.exp (-G x) - 1 = (condSuccessFactor net ℓ x₀ k θ x : ℂ) ^ b - 1 := fun x ↦ by
    have hpos := condSuccessFactor_pos net hℓx₀ hk1 hkK hθ (hℓ_nonneg x)
    rw [show -G x = Complex.log (condSuccessFactor net ℓ x₀ k θ x : ℂ) * b by
        simp only [G, neg_neg, Complex.ofReal_log hpos.le],
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')]
  have hlhs : metaDistMoment P Φ (condSuccessProb net ℓ x₀ k θ) b =
      ∫ ω, Complex.exp (-∫ x, G x ∂Φ ω) ∂P := by
    rw [metaDistMoment_def]
    have hΦ_iv : ∀ᵐ ω ∂P, (Φ ω).IsIntegerValued := by
      have := net.instIsFiniteMeasureOnCompactsIntensityMeasure
      exact hΦ.ae_isIntegerValued
    have hΦ_lf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Φ ω) := by
      have := net.instIsFiniteMeasureOnCompactsIntensityMeasure
      exact hΦ.ae_isLocallyFiniteMeasure
    have hℓ_min_Λ : Integrable (fun x : ℂ ↦ min (ℓ x) 1) net.intensityMeasure := by
      rw [net.intensityMeasure_def]; exact hℓ_int.smul_measure ENNReal.ofReal_ne_top
    have hΦ_int_min : ∀ᵐ ω ∂P, Integrable (fun x : ℂ ↦ min (ℓ x) 1) (Φ ω) := by
      refine hΦ.ae_integrable_of_integrable_min (hℓ_meas.min measurable_const) ?_
      refine hℓ_min_Λ.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      change min (ℓ x) 1 = min |min (ℓ x) 1| 1
      rw [abs_of_nonneg (le_min (hℓ_nonneg x) zero_le_one), min_eq_left (min_le_right _ _)]
    have hΦ_int_log :=
      hΦ.ae_integrable_of_integrable_min (Real.measurable_log.comp hf_meas) hlog_int_min
    refine integral_congr_ae
      ((hΦ_iv.and (hΦ_lf.and (hΦ_int_min.and hΦ_int_log))).mono fun ω
        ⟨hiv, hlf, hmin, _⟩ ↦ ?_)
    have hmem : Φ ω ∈ pointConfigSet :=
      (mem_pointConfigSet_iff (Φ ω)).mpr ⟨by have := hlf; infer_instance, hiv⟩
    dsimp only
    rw [condSuccessProb_eq_exp_integral_log net hℓ_meas hℓx₀ hk1 hkK hθ hmem
      (Filter.Eventually.of_forall hℓ_nonneg) hmin]
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    congr 1; rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [G])
  refine ⟨by rw [hlhs, hΦ.complex_campbell_eq hG_meas hG_re hG_int]; simp_rw [hexp_G], ?_⟩
  rw [net.intensityMeasure_def] at hG_int
  have hG_vol := (integrable_smul_measure (ENNReal.ofReal_pos.mpr net.hlam).ne'
    ENNReal.ofReal_ne_top).mp hG_int
  refine (integrable_one_sub_cexp_neg_of_integrable_min hG_meas hG_re hG_vol).neg.congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change -(1 - Complex.exp (-G x)) = (condSuccessFactor net ℓ x₀ k θ x : ℂ) ^ b - 1
  rw [← hexp_G x]; ring

private theorem integral_radial_complex_complex {H : ℝ → ℂ}
    (hH : Integrable (fun z : ℂ ↦ H ‖z‖) volume) :
    (∫ z : ℂ, H ‖z‖) = (2 * Real.pi : ℂ) * ∫ r in Set.Ioi (0 : ℝ), H r * (r : ℂ) := by
  rw [MeasureTheory.Integrable.integral_eq_integral_circleMap hH 0]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r • ∫ θ in -Real.pi..Real.pi, H ‖circleMap 0 r θ‖)
      (fun r : ℝ ↦ (2 * Real.pi : ℂ) * (H r * (r : ℂ))) (Set.Ioi (0 : ℝ)) := by
    intro r hr; rw [Set.mem_Ioi] at hr
    have hnorm : ∀ θ : ℝ, H ‖circleMap 0 r θ‖ = H r := fun θ ↦ by
      rw [norm_circleMap_zero, abs_of_pos hr]
    simp_rw [hnorm, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- **Theorem 2** (`thm:Mb_k` & Appendix C, corrected with polar Jacobian `r`):
for a homogeneous PPP `Φ` of intensity `net.intensityMeasure = ENNReal.ofReal net.lam • volume`
and radial path loss `ℓ x = g ‖x‖`, the complex `b`-th moment of the conditional link success
probability (`Re(b) ≥ 0`) is
`M_b^{(k)} = \exp\left(-2\pi\lambda \int_0^\infty \left[1 - \left(\sum_{i=1}^K p_i \sum_t
p_{k,i}^{(t)} / (1 + \theta (t/k)(g(r)/\ell(x_0)))\right)^b\right] r\,dr\right)`. -/
theorem theorem2_metaDistMoment_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure ℂ} (net : D2DNetworkParams)
    {ℓ : ℂ → ℝ} {g : ℝ → ℝ} (hℓ_rad : ∀ x : ℂ, ℓ x = g ‖x‖)
    (hg_meas : Measurable g) (hg_nonneg : ∀ r : ℝ, 0 ≤ g r)
    (hg_int : IntegrableOn (fun r : ℝ ↦ r * min (g r) 1) (Set.Ioi (0 : ℝ)))
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ) {b : ℂ} (hb : 0 ≤ b.re)
    (hΦ : IsPoissonRandomMeasure P Φ net.intensityMeasure) :
    metaDistMoment P Φ (condSuccessProb net ℓ x₀ k θ) b =
      Complex.exp (-2 * Real.pi * net.lam *
        ∫ r in Set.Ioi (0 : ℝ),
          (1 - ((∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
              net.scheme.overlapProb k i t /
                (1 + θ * ((t : ℝ) / (k : ℝ)) * (g r / ℓ x₀))) : ℂ) ^ b) * (r : ℂ)) := by
  have hℓ_eq : ℓ = fun x : ℂ ↦ g ‖x‖ := funext hℓ_rad
  obtain ⟨hcore, hint_vol⟩ := metaDistMoment_campbell_core net
    (hℓ_eq ▸ hg_meas.comp measurable_norm) (fun x ↦ hℓ_rad x ▸ hg_nonneg ‖x‖)
    (hℓ_eq ▸ integrable_radial_complex (hg_meas.min measurable_const) hg_int)
    hℓx₀ hk1 hkK hθ hb hΦ
  rw [hcore, net.intensityMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal net.hlam.le, Complex.real_smul]; congr 1
  let H : ℝ → ℂ := fun r ↦ 1 - ((∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
    ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
      net.scheme.overlapProb k i t /
        (1 + θ * ((t : ℝ) / (k : ℝ)) * (g r / ℓ x₀))) : ℂ) ^ b
  have hcongr : (fun x : ℂ ↦ (condSuccessFactor net ℓ x₀ k θ x : ℂ) ^ b - 1) =
      fun x : ℂ ↦ -H ‖x‖ := by
    ext x; dsimp only [H]; rw [condSuccessFactor_def, hℓ_rad x]; push_cast; ring
  rw [hcongr, integral_neg, integral_radial_complex_complex
    (hint_vol.neg.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hcongr]; simp))]
  ring

/-! ### First Moment Identity `M_1^{(k)} = p_s^{(k)}(\theta)` (Section III-B) -/

private theorem integrable_max_one_expMeasure_one :
    Integrable (fun h : ℝ ↦ max h 1) (ProbabilityTheory.expMeasure 1) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have h1 : Integrable (fun h : ℝ ↦ max h 0) (ProbabilityTheory.expMeasure 1) := by
    change Integrable (fun h : ℝ ↦ max h 0)
      (volume.withDensity (ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 1))
    rw [MeasureTheory.integrable_withDensity_iff
      (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 1))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun x : ℝ ↦
          max x 0 * ((ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 1) x).toReal) =
        Set.indicator (Set.Ioi 0) (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) by
        ext x; by_cases hx : 0 < x
        · simp [Function.comp_apply, ProbabilityTheory.gammaPDFReal, hx, hx.le,
            ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm, (by norm_num : (2 : ℝ) - 1 = 1)]
        · simp [Function.comp_apply, ProbabilityTheory.gammaPDFReal, hx,
            max_eq_right (not_lt.mp hx)],
      MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    exact Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  refine (h1.add (integrable_const 1)).mono' (by fun_prop) (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_right h 1))]
  exact max_le (le_add_of_le_of_nonneg (le_max_left h 0) zero_le_one)
    (le_add_of_nonneg_left (le_max_right h 0))

private theorem min_scaled_le {a u h l : ℝ} (_ha : 0 ≤ a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hh : 0 ≤ h) (hl : 0 ≤ l) :
    min (a * u * h * l) 1 ≤ max a 1 * (min l 1 * max h 1) := by
  by_cases hl1 : l ≤ 1
  · rw [min_eq_left hl1]
    exact (min_le_left _ _).trans (by
      calc a * u * h * l ≤ max a 1 * 1 * max h 1 * l := by gcongr <;> exact le_max_left _ _
        _ = max a 1 * (l * max h 1) := by ring)
  · push Not at hl1; rw [min_eq_right hl1.le, one_mul]
    exact (min_le_right _ _).trans
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))

private theorem ae_poisson_snd_snd_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer}
    (net : D2DNetworkParams) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    (hM : IsPoissonRandomMeasure P M (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    ∀ᵐ ω ∂P, ∀ᵐ m ∂(M ω), 0 ≤ m.2.2 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let N₀ : Set MarkedInterferer := {m : MarkedInterferer | m.2.2 < 0}
  have hN₀ : MeasurableSet N₀ :=
    measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const
  have hnull_neg : (net.intensityMeasure.prod (interfererMarkMeasure net k)) N₀ = 0 := by
    rw [show N₀ = Set.univ ×ˢ (Set.univ ×ˢ Set.Iio (0 : ℝ)) by ext m; simp [N₀],
      Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod]
    have hexp0 : ProbabilityTheory.expMeasure 1 (Set.Iio (0 : ℝ)) = 0 := by
      have hae := expMeasure_one_ae_nonneg; rw [ae_iff] at hae; simpa [Set.Iio] using hae
    simp [hexp0]
  have hlaw : HasLaw (fun ω ↦ ⌊(M ω N₀).toNNReal⌋₊) (poissonMeasure 0) P := by
    convert hM.hasLaw_natFloor hN₀ (by simp [hnull_neg]); simp [hnull_neg]
  have h0 : ∀ᵐ ω ∂P, ⌊(M ω N₀).toNNReal⌋₊ = 0 := by
    rw [ae_iff]
    have hmap : Measure.map (fun ω ↦ ⌊(M ω N₀).toNNReal⌋₊) P {n : ℕ | ¬n = 0} =
        P {ω | ¬⌊(M ω N₀).toNNReal⌋₊ = 0} :=
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl
    rw [← hmap, hlaw.map_eq, poissonMeasure_zero]; simp
  filter_upwards [hM.ae_natCast_natFloor_eq hN₀ (by simp [hnull_neg]), h0] with ω hω1 hω2
  have hmeas0 : M ω N₀ = 0 := by rw [← hω1, hω2]; simp
  rw [ae_iff]; convert hmeas0 using 2; ext m; simp [N₀]

/-- First moment identity (Section III-B, line 274):
`M_1^{(k)} = \mathbb{E}_o^![P_{\mathrm{s}}^{(k)}(\theta, \Phi)] = p_{\mathrm{s}}^{(k)}(\theta)`. -/
theorem metaDistMoment_one_eq_perTypeSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer}
    {Φ : Ω → Measure ℂ} (net : D2DNetworkParams) {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_nonneg : ∀ x : ℂ, 0 ≤ ℓ x) (hℓ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M (net.intensityMeasure.prod (interfererMarkMeasure net k)))
    (hΦ : IsPoissonRandomMeasure P Φ net.intensityMeasure) :
    metaDistMoment P Φ (condSuccessProb net ℓ x₀ k θ) 1 =
      (perTypeSuccessProb P M ℓ x₀ k θ : ℂ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hcore, _⟩ := metaDistMoment_campbell_core net hℓ_meas hℓ_nonneg hℓ_int
    hℓx₀ hk1 hkK hθ (by norm_num : (0 : ℝ) ≤ (1 : ℂ).re) hΦ
  have hmom : metaDistMoment P Φ (condSuccessProb net ℓ x₀ k θ) 1 =
      ((Real.exp (-∫ x, (1 - condSuccessFactor net ℓ x₀ k θ x) ∂net.intensityMeasure) : ℝ) :
        ℂ) := by
    rw [hcore, Complex.ofReal_exp]; congr 1
    simp_rw [show (fun x : ℂ ↦ (condSuccessFactor net ℓ x₀ k θ x : ℂ) ^ (1 : ℂ) - 1) =
        fun x : ℂ ↦ -((1 - condSuccessFactor net ℓ x₀ k θ x : ℝ) : ℂ) by
      ext x; simp only [Complex.cpow_one, Complex.ofReal_sub, Complex.ofReal_one]; ring]
    rw [integral_neg, integral_complex_ofReal, Complex.ofReal_neg]
  let fM : MarkedInterferer → ℝ :=
    fun m ↦ max (θ * normInterferenceKernel ℓ m 0 / ((k : ℝ) * ℓ x₀)) 0
  have hfM_meas : Measurable fM := by
    dsimp only [fM]; simp_rw [normInterferenceKernel_def]; fun_prop
  have hfM_nonneg : ∀ m : MarkedInterferer, 0 ≤ fM m := fun _ ↦ le_max_right _ _
  have hfM_eq : ∀ m : MarkedInterferer, 0 ≤ m.2.2 →
      fM m = (θ / ℓ x₀) * ((m.2.1.2 : ℝ) / (k : ℝ)) * m.2.2 * ℓ m.1 := fun m hm ↦ by
    dsimp only [fM]; rw [normInterferenceKernel_def, max_eq_left]; · ring
    · have := hℓ_nonneg m.1; positivity
  have hmark_int :
      Integrable (fun z : InterfererMark ↦ max z.2 1) (interfererMarkMeasure net k) := by
    rw [interfererMarkMeasure_def]
    simpa using (integrable_const (1 : ℝ)).mul_prod integrable_max_one_expMeasure_one
  have hae_mark : ∀ᵐ z : InterfererMark ∂
      ((typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1)),
      z.1.2 ≤ k ∧ 0 ≤ z.2 :=
    ((Measure.quasiMeasurePreserving_fst).ae (typeOverlapDiscreteMeasure_ae_le net k)).and
      ((Measure.quasiMeasurePreserving_snd).ae expMeasure_one_ae_nonneg)
  have hfM_int : Integrable (fun m : MarkedInterferer ↦ min |fM m| 1)
      (net.intensityMeasure.prod (interfererMarkMeasure net k)) := by
    have hbase : Integrable (fun x : ℂ ↦ min (ℓ x) 1) net.intensityMeasure := by
      rw [net.intensityMeasure_def]; exact hℓ_int.smul_measure ENNReal.ofReal_ne_top
    have hae_all : ∀ᵐ m : MarkedInterferer ∂
        (net.intensityMeasure.prod (interfererMarkMeasure net k)), m.2.1.2 ≤ k ∧ 0 ≤ m.2.2 := by
      rw [interfererMarkMeasure_def]; exact Measure.quasiMeasurePreserving_snd.ae hae_mark
    refine ((hbase.mul_prod hmark_int).const_mul (max (θ / ℓ x₀) 1)).mono' (by fun_prop) ?_
    filter_upwards [hae_all] with m ⟨hm_t, hm_h⟩
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one),
      abs_of_nonneg (hfM_nonneg _), hfM_eq m hm_h]
    exact min_scaled_le (by positivity) (by positivity)
      ((div_le_one hk_pos).mpr (by exact_mod_cast hm_t)) hm_h (hℓ_nonneg m.1)
  have hps : perTypeSuccessProb P M ℓ x₀ k θ =
      Real.exp (-∫ x, (1 - condSuccessFactor net ℓ x₀ k θ x) ∂net.intensityMeasure) := by
    rw [perTypeSuccessProb_def]
    have hcongr_P : (∫ ω, Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀))) ∂P) =
        ∫ ω, Real.exp (-∫ m, fM m ∂M ω) ∂P := by
      refine integral_congr_ae ((ae_poisson_snd_snd_nonneg net hk1 hkK hM).mono fun ω hω ↦ ?_)
      dsimp only; congr 2
      rw [normInterference_def, ProbabilityTheory.shotNoise_def,
        ← integral_const_mul, ← integral_div]
      refine integral_congr_ae (hω.mono fun m hm ↦ ?_)
      dsimp only; rw [hfM_eq m hm, normInterferenceKernel_def]; ring
    rw [hcongr_P, hM.laplace_eq_neg hfM_meas hfM_nonneg hfM_int]; congr 2
    rw [MeasureTheory.integral_prod _
      (integrable_one_sub_exp_neg_of_integrable_min hfM_meas hfM_nonneg hfM_int)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [interfererMarkMeasure_def] at hmark_int ⊢
    have hslice_int : Integrable (fun z : InterfererMark ↦ min |fM (x, z)| 1)
        ((typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1)) := by
      refine (hmark_int.const_mul (max (θ / ℓ x₀) 1 * min (ℓ x) 1)).mono'
        ((hfM_meas.comp measurable_prodMk_left).norm.min measurable_const).aestronglyMeasurable ?_
      filter_upwards [hae_mark] with z ⟨hz_t, hz_h⟩
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one),
        abs_of_nonneg (hfM_nonneg _), hfM_eq (x, z) hz_h]
      exact (min_scaled_le (by positivity) (by positivity)
        ((div_le_one hk_pos).mpr (by exact_mod_cast hz_t)) hz_h (hℓ_nonneg x)).trans_eq (by ring)
    rw [MeasureTheory.integral_prod (fun z : InterfererMark ↦ 1 - Real.exp (-fM (x, z)))
        (integrable_one_sub_exp_neg_of_integrable_min (hfM_meas.comp measurable_prodMk_left)
          (fun z ↦ hfM_nonneg (x, z)) hslice_int),
      integral_typeOverlapDiscreteMeasure_any net hk1 hkK,
      one_sub_condSuccessFactor_eq net ℓ x₀ hk1 hkK θ x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1
    have hc0 : 0 ≤ θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀) := by have := hℓ_nonneg x; positivity
    have hcongr_h :
        (∫ h : ℝ, (1 - Real.exp (-fM (x, ((i, t), h)))) ∂ProbabilityTheory.expMeasure 1) =
        ∫ h : ℝ, (1 - Real.exp (-(θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀) * h)))
          ∂ProbabilityTheory.expMeasure 1 :=
      integral_congr_ae (expMeasure_one_ae_nonneg.mono fun h hh ↦ by
        dsimp only; rw [hfM_eq (x, ((i, t), h)) hh]; congr 3; ring)
    have hint_exp :
        Integrable (fun h : ℝ ↦ Real.exp (-(θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀) * h)))
          (ProbabilityTheory.expMeasure 1) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (expMeasure_one_ae_nonneg.mono fun h hh ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith)
    rw [hcongr_h, integral_sub (integrable_const 1) hint_exp,
      integral_const, probReal_univ, one_smul, integral_exp_neg_mul_expMeasure_one hc0]
  rw [hmom, hps]

/-- Real first moment identity `M_1^{(k)} = p_{\mathrm{s}}^{(k)}(\theta)` (Section III-B). -/
theorem realMetaDistMoment_one_eq_perTypeSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer}
    {Φ : Ω → Measure ℂ} (net : D2DNetworkParams) {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_nonneg : ∀ x : ℂ, 0 ≤ ℓ x) (hℓ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M (net.intensityMeasure.prod (interfererMarkMeasure net k)))
    (hΦ : IsPoissonRandomMeasure P Φ net.intensityMeasure) :
    realMetaDistMoment P Φ (condSuccessProb net ℓ x₀ k θ) 1 = perTypeSuccessProb P M ℓ x₀ k θ := by
  apply Complex.ofReal_injective
  rw [← metaDistMoment_ofReal P Φ _
      (fun ω ↦ by rw [condSuccessProb_def]; exact ENNReal.toReal_nonneg) 1,
    Complex.ofReal_one]
  exact metaDistMoment_one_eq_perTypeSuccessProb net hℓ_meas hℓ_nonneg hℓ_int hℓx₀ hk1 hkK hθ hM hΦ

/-! ### Source Erratum Counterexample: Missing Polar Jacobian in Theorem 2 -/

/-- Counterexample network parameters `(K, α, R, λ, θ) = (1, 4, 1, 1, 1)` exhibiting the
missing polar Jacobian `r` in Theorem 2 (line 369) and Appendix C (line 744). -/
def erratumCounterexampleParams : D2DNetworkParams :=
  { K := 1, hK := by norm_num, lam := 1, hlam := by norm_num, R := 1, hR := by norm_num,
    alpha := 4, halpha := by norm_num, P := 1, hP := by norm_num,
    typeProb := TypePMF.dirac 1 1 le_rfl le_rfl, scheme := randomBAScheme 1 }

private theorem rpow_neg_four_eq_inv {r : ℝ} (hr : 0 < r) :
    r ^ (-4 : ℝ) = (r ^ (4 : ℝ))⁻¹ := by simp [Real.rpow_neg hr.le]

/-- Exact 1D radial integral WITH the polar Jacobian factor `r` for `(α, θ, R) = (4, 1, 1)`:
`∫ r in Ioi 0, (1 - (1 + r ^ (-4))⁻¹) * r = π / 4`. -/
theorem integral_Ioi_erratum_true :
    (∫ r in Set.Ioi (0 : ℝ), (1 - (1 + r ^ (-4 : ℝ))⁻¹) * r) = Real.pi / 4 := by
  have hcongr : Set.EqOn (fun r : ℝ ↦ (1 - (1 + r ^ (-4 : ℝ))⁻¹) * r)
      (fun r : ℝ ↦ r / (1 + r ^ (4 : ℝ))) (Set.Ioi (0 : ℝ)) := fun r hr ↦ by
    rw [Set.mem_Ioi] at hr; have hu : 0 < r ^ (4 : ℝ) := Real.rpow_pos_of_pos hr 4
    dsimp only; rw [rpow_neg_four_eq_inv hr]; field_simp [hu.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_r_div_const_add_rpow (by norm_num : (2 : ℝ) < 4) zero_lt_one,
    (by norm_num : (2 : ℝ) / 4 = 1 / 2)]
  norm_num [Real.Gamma_one_half_eq]
  rw [show (1 / 4 : ℝ) * Real.sqrt Real.pi * Real.sqrt Real.pi =
    (1 / 4 : ℝ) * (Real.sqrt Real.pi * Real.sqrt Real.pi) by ring,
    Real.mul_self_sqrt Real.pi_pos.le]; ring

/-- Exact 1D radial integral WITHOUT the polar Jacobian factor `r` (printed in Theorem 2,
line 369 & Appendix C, line 744) for `(α, θ, R) = (4, 1, 1)`:
`∫ r in Ioi 0, (1 - (1 + r ^ (-4))⁻¹) = π * √2 / 4`. -/
theorem integral_Ioi_erratum_printed :
    (∫ r in Set.Ioi (0 : ℝ), (1 - (1 + r ^ (-4 : ℝ))⁻¹)) = Real.pi * Real.sqrt 2 / 4 := by
  have hcongr : Set.EqOn (fun r : ℝ ↦ 1 - (1 + r ^ (-4 : ℝ))⁻¹)
      (fun r : ℝ ↦ (1 + r ^ (4 : ℝ))⁻¹) (Set.Ioi (0 : ℝ)) := fun r hr ↦ by
    rw [Set.mem_Ioi] at hr; have hu : 0 < r ^ (4 : ℝ) := Real.rpow_pos_of_pos hr 4
    dsimp only; rw [rpow_neg_four_eq_inv hr]; field_simp [hu.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ ((1 : ℝ) / 4 - 1) / (u + 1)) (by norm_num : (4 : ℝ) ≠ 0)
  rw [TauCeti.integral_rpow_div_add (1 / 4) 1 (by norm_num) (by norm_num) zero_lt_one,
    Real.one_rpow, one_mul, (by ring : Real.pi * (1 / 4 : ℝ) = Real.pi / 4),
    Real.sin_pi_div_four] at hsub
  have hcongr2 : Set.EqOn (fun r : ℝ ↦ (|(4 : ℝ)| * r ^ ((4 : ℝ) - 1)) •
      ((r ^ (4 : ℝ)) ^ ((1 : ℝ) / 4 - 1) / (r ^ (4 : ℝ) + 1)))
      (fun r : ℝ ↦ 4 * (1 + r ^ (4 : ℝ))⁻¹) (Set.Ioi (0 : ℝ)) := fun r hr ↦ by
    rw [Set.mem_Ioi] at hr; dsimp only
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4), smul_eq_mul, ← Real.rpow_mul hr.le,
      show 4 * r ^ ((4 : ℝ) - 1) * (r ^ (4 * ((1 : ℝ) / 4 - 1)) / (r ^ (4 : ℝ) + 1)) =
        4 * ((r ^ ((4 : ℝ) - 1) * r ^ (4 * ((1 : ℝ) / 4 - 1))) / (r ^ (4 : ℝ) + 1)) by ring,
      ← Real.rpow_add hr, (by norm_num : (4 : ℝ) - 1 + 4 * ((1 : ℝ) / 4 - 1) = 0),
      Real.rpow_zero, add_comm (1 : ℝ) (r ^ (4 : ℝ)), one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul] at hsub
  rw [show (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ (4 : ℝ))⁻¹) =
    (4 : ℝ)⁻¹ * (Real.pi / (Real.sqrt 2 / 2)) by rw [← hsub, inv_mul_cancel_left₀ (by norm_num)]]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; nlinarith

/-- **Source Erratum Counterexample** (Theorem 2, line 369 & Appendix C, line 744):
for `K = 1, α = 4, R = 1, λ = 1, θ = 1` and `b = 1`, the true formula with the polar Jacobian
`r` gives `M_1^{(1)} = p_{\mathrm{s}}^{(1)}(1) = \exp(-\pi^2 / 2)`, whereas the paper's printed
formula omitting `r` gives `\exp(-\pi^2 / \sqrt{2}) \neq \exp(-\pi^2 / 2)`. -/
theorem erratum_Mb_k_missing_polar_jacobian :
    let net := erratumCounterexampleParams
    Real.exp (-2 * Real.pi * net.lam * ∫ r in Set.Ioi (0 : ℝ), (1 - (1 + r ^ (-4 : ℝ))⁻¹) * r) =
      Real.exp (-Real.pi ^ 2 / 2) ∧
    Real.exp (-2 * Real.pi * net.lam * ∫ r in Set.Ioi (0 : ℝ), (1 - (1 + r ^ (-4 : ℝ))⁻¹)) =
      Real.exp (-Real.pi ^ 2 / Real.sqrt 2) ∧
    Real.exp (-Real.pi ^ 2 / Real.sqrt 2) ≠ Real.exp (-Real.pi ^ 2 / 2) := by
  dsimp only [erratumCounterexampleParams]
  rw [integral_Ioi_erratum_true, integral_Ioi_erratum_printed]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  refine ⟨by congr 1; ring, by congr 1; field_simp [hsq2_ne]; nlinarith, fun heq ↦ ?_⟩
  have h1 : ((-Real.pi ^ 2 / Real.sqrt 2) / (-Real.pi ^ 2))⁻¹ ^ 2 =
      ((-Real.pi ^ 2 / 2) / (-Real.pi ^ 2))⁻¹ ^ 2 := by rw [Real.exp_injective heq]
  field_simp [Real.pi_ne_zero, hsq2_ne] at h1; norm_num at h1

/-! ### Shannon Throughput (Theorem 3) and Shannon Throughput per Joule (Remark 1) -/

/-- **Theorem 3** (`eq:Shannon_throughput_no_joule`, Section IV-C):
conditioning on the typical transmitter being of type `k`, its Shannon throughput satisfies
`\mathcal{R}^{(k)} = \frac{k}{K} \mathbb{E}_o^![\log_2(1 + \mathsf{SIR}_o^{(k)})] =
\frac{k}{K} \int_0^\infty p_{\mathrm{s}}^{(k)}(2^y - 1)\,dy`. -/
theorem theorem3_shannonThroughput_eq_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Measure MarkedInterferer}
    (net : D2DNetworkParams) {ℓ : ℂ → ℝ} (hmeas_norm : Measurable (normInterference M ℓ))
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk : 1 ≤ k)
    (hI_pos : ∀ᵐ ω ∂P, 0 < normInterference M ℓ ω)
    (hint_shannon :
      IntegrableOn (fun y : ℝ ↦ perTypeSuccessProb P M ℓ x₀ k (2 ^ y - 1)) (Set.Ioi (0 : ℝ))) :
    ((k : ℝ) / (net.K : ℝ)) *
        ∫ p, Real.logb 2 (1 + sir k net.P ℓ x₀ p.2 (totalInterference M net.P ℓ p.1))
          ∂(P.prod (ProbabilityTheory.expMeasure 1)) =
      perTypeShannonThroughput net.K k (perTypeSuccessProb P M ℓ x₀) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Measure (Ω × ℝ) := P.prod (ProbabilityTheory.expMeasure 1)
  let Y : Ω × ℝ → ℝ :=
    fun p ↦ Real.logb 2 (1 + sir k net.P ℓ x₀ p.2 (totalInterference M net.P ℓ p.1))
  have hY_meas : Measurable Y := by
    rw [show Y = fun p : Ω × ℝ ↦
        Real.log (1 + ((k : ℝ) * p.2 * ℓ x₀) / normInterference M ℓ p.1) / Real.log 2 by
      ext ⟨ω, h₀⟩; dsimp only [Y]; rw [sir_eq_power_free M net.hP.ne' ℓ x₀ k h₀ ω, Real.logb]]
    exact (Real.measurable_log.comp (measurable_const.add (((measurable_const.mul
      measurable_snd).mul_const _).div (hmeas_norm.comp measurable_fst)))).div_const _
  have hae_h₀ : ∀ᵐ p : Ω × ℝ ∂μ, 0 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_snd).ae expMeasure_one_ae_nonneg
  have hae_I_pos : ∀ᵐ p : Ω × ℝ ∂μ, 0 < normInterference M ℓ p.1 :=
    (Measure.quasiMeasurePreserving_fst).ae hI_pos
  have hae_Y_nonneg : ∀ᵐ p : Ω × ℝ ∂μ, 0 ≤ Y p := by
    filter_upwards [hae_h₀, hae_I_pos] with ⟨ω, h₀⟩ hh₀ hIω
    dsimp only [Y]; rw [sir_eq_power_free M net.hP.ne' ℓ x₀ k h₀ ω]
    have : 0 ≤ ((k : ℝ) * h₀ * ℓ x₀) / normInterference M ℓ ω := by
      have := hIω.le; positivity
    exact Real.logb_nonneg one_lt_two (by linarith)
  have hslice : ∀ y ∈ Set.Ioi (0 : ℝ),
      μ {p : Ω × ℝ | y < Y p} = ENNReal.ofReal (perTypeSuccessProb P M ℓ x₀ k (2 ^ y - 1)) := by
    intro y hy; rw [Set.mem_Ioi] at hy
    have h2y_gt_one : (1 : ℝ) < (2 : ℝ) ^ y := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (one_lt_two : (1 : ℝ) < 2) hy
    let N : Set (Ω × ℝ) := {p : Ω × ℝ | 0 ≤ p.2 ∧ 0 < normInterference M ℓ p.1}
    have hN_meas : MeasurableSet N :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_const (hmeas_norm.comp measurable_fst))
    have hN_null : μ Nᶜ = 0 := by
      have hsub : Nᶜ ⊆ {p : Ω × ℝ | ¬0 ≤ p.2} ∪ {p : Ω × ℝ | ¬0 < normInterference M ℓ p.1} := by
        intro p hp; by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not]
          at hnot; exact hp hnot
      have h1 : μ {p : Ω × ℝ | ¬0 ≤ p.2} = 0 := ae_iff.mp hae_h₀
      have h2 : μ {p : Ω × ℝ | ¬0 < normInterference M ℓ p.1} = 0 := ae_iff.mp hae_I_pos
      exact le_antisymm
        ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])))
        bot_le
    have hmeas_eq : ∀ A : Set (Ω × ℝ), MeasurableSet A → μ A = μ (A ∩ N) := fun A hA ↦ by
      conv_lhs => rw [← Set.inter_union_sdiff A N]
      rw [measure_union disjoint_inf_sdiff (hA.diff hN_meas),
        measure_mono_null (show A \ N ⊆ Nᶜ from fun _ hx ↦ hx.2) hN_null, add_zero]
    have hset_inter : {p : Ω × ℝ | y < Y p} ∩ N =
        {p : Ω × ℝ | (2 : ℝ) ^ y - 1 <
          sir k net.P ℓ x₀ p.2 (totalInterference M net.P ℓ p.1)} ∩ N := by
      ext ⟨ω, h₀⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, N, Y]
      refine and_congr_left fun ⟨hh₀, hIω⟩ ↦ ?_
      have hsir0 : 0 ≤ sir k net.P ℓ x₀ h₀ (totalInterference M net.P ℓ ω) := by
        rw [sir_eq_power_free M net.hP.ne' ℓ x₀ k h₀ ω]; have := hIω.le; positivity
      conv_lhs => rw [show y = Real.logb 2 ((2 : ℝ) ^ y) from
        (Real.logb_rpow two_pos (by norm_num)).symm]
      rw [Real.logb_lt_logb_iff one_lt_two (Real.rpow_pos_of_pos two_pos y) (by linarith)]
      constructor <;> intro h <;> linarith
    have hA2 : MeasurableSet
        {p : Ω × ℝ | (2 : ℝ) ^ y - 1 < sir k net.P ℓ x₀ p.2 (totalInterference M net.P ℓ p.1)} := by
      rw [show {p : Ω × ℝ | (2 : ℝ) ^ y - 1 <
            sir k net.P ℓ x₀ p.2 (totalInterference M net.P ℓ p.1)} =
          {p : Ω × ℝ | (2 : ℝ) ^ y - 1 < ((k : ℝ) * p.2 * ℓ x₀) / normInterference M ℓ p.1} by
        ext ⟨ω, h₀⟩; simp only [Set.mem_ofPred_eq]; rw [sir_eq_power_free M net.hP.ne' ℓ x₀ k h₀ ω]]
      exact measurableSet_lt measurable_const (((measurable_const.mul measurable_snd).mul_const
        _).div (hmeas_norm.comp measurable_fst))
    rw [hmeas_eq _ (measurableSet_lt measurable_const hY_meas), hset_inter, ← hmeas_eq _ hA2]
    exact prod_expMeasure_sir_gt_eq_perTypeSuccessProb
      hmeas_norm net.hP hℓx₀ hk (by linarith) hI_pos
  have hlayer := lintegral_eq_lintegral_meas_lt μ hae_Y_nonneg hY_meas.aemeasurable
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hslice] at hlayer
  have hps0 : ∀ y : ℝ, 0 ≤ perTypeSuccessProb P M ℓ x₀ k (2 ^ y - 1) := fun y ↦ by
    rw [perTypeSuccessProb_def]; exact integral_nonneg fun _ ↦ Real.exp_nonneg _
  rw [perTypeShannonThroughput_def,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hae_Y_nonneg hY_meas.aestronglyMeasurable,
    hlayer, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_shannon
      (Filter.Eventually.of_forall hps0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ hps0 y)]

/-- Canonical Poisson-law witness for `ae_normInterference_pos` under Random BA and power-law
path loss (without restricting the sample space), directly feeding Definition 1 and Theorem 3. -/
theorem canonical_randomBA_powerLaw_ae_normInterference_pos (net : D2DNetworkParams)
    (hscheme : net.scheme = randomBAScheme net.K) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure MarkedInterferer),
      Measurable M ∧
      IsPoissonRandomMeasure P M (net.intensityMeasure.prod (interfererMarkMeasure net k)) ∧
      ∀ᵐ ω ∂P, 0 < normInterference M (powerLawPathLoss net.alpha) ω := by
  obtain ⟨Ω, _, P, _, M, hM_meas, hM⟩ := exists_markedPoissonProcess net hk1 hkK
  have hi_ex : ∃ i₀ ∈ Finset.Icc 1 net.K, 0 < net.typeProb.prob i₀ := by
    by_contra hall; push Not at hall
    linarith [net.typeProb.sum_eq_one, Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi)
      (net.typeProb.nonneg i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)]
  obtain ⟨i₀, hi₀, hpi₀⟩ := hi_ex
  have hi₀m := Finset.mem_Icc.mp hi₀
  have hpos_mark : ∃ i₀ ∈ Finset.Icc 1 net.K,
      ∃ t₀ ∈ Finset.Icc (i₀ + k - net.K) (min k i₀),
        1 ≤ t₀ ∧ 0 < net.typeProb.prob i₀ ∧ 0 < net.scheme.overlapProb k i₀ t₀ := by
    refine ⟨i₀, hi₀, min k i₀, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, le_min hk1 hi₀m.1,
      hpi₀, ?_⟩
    rw [hscheme, randomBAScheme_overlapProb, randomOverlapProb_def]
    simp only [le_rfl, ↓reduceIte]
    have hden_pos : (0 : ℝ) < (Nat.choose net.K i₀ : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hi₀m.2)
    have hnum_pos : (0 : ℝ) <
        (Nat.choose k (min k i₀) : ℝ) * (Nat.choose (net.K - k) (i₀ - min k i₀) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (min_le_left k i₀)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    exact div_pos hnum_pos hden_pos
  have hℓ_int : Integrable (fun x : ℂ ↦ min (powerLawPathLoss net.alpha x) 1) volume := by
    refine ((integrable_complex_powerLaw_kernel net.halpha zero_le_one).const_mul 2).mono'
      (((measurable_powerLawPathLoss net.alpha).min measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hℓx := powerLawPathLoss_nonneg net.alpha x
    rw [Real.norm_of_nonneg (le_min hℓx zero_le_one), powerLawPathLoss_def]
    have hpos : 0 ≤ ‖x‖ ^ (-net.alpha) := Real.rpow_nonneg (norm_nonneg x) _
    have h1 : 0 < 1 + 1 * ‖x‖ ^ (-net.alpha) := by linarith
    rw [show 1 - (1 + 1 * ‖x‖ ^ (-net.alpha))⁻¹ =
        ‖x‖ ^ (-net.alpha) / (1 + 1 * ‖x‖ ^ (-net.alpha)) by field_simp [h1.ne']; ring]
    by_cases hx1 : ‖x‖ ^ (-net.alpha) ≤ 1
    · rw [min_eq_left hx1]
      have hden : 1 + 1 * ‖x‖ ^ (-net.alpha) ≤ 2 := by linarith
      calc ‖x‖ ^ (-net.alpha) = 2 * (‖x‖ ^ (-net.alpha) / 2) := by ring
        _ ≤ 2 * (‖x‖ ^ (-net.alpha) / (1 + 1 * ‖x‖ ^ (-net.alpha))) := by gcongr
    · push Not at hx1
      rw [min_eq_right hx1.le, mul_div_assoc', le_div_iff₀ h1]
      linarith
  have hℓ_inf : (volume : Measure ℂ) {x : ℂ | 0 < powerLawPathLoss net.alpha x} = ∞ := by
    have hcompl : {x : ℂ | 0 < powerLawPathLoss net.alpha x}ᶜ = {0} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_lt]
      constructor
      · intro hx
        by_contra hne
        exact absurd (powerLawPathLoss_pos net.alpha hne) (not_lt.mpr hx)
      · rintro rfl
        rw [powerLawPathLoss_def, norm_zero, Real.zero_rpow (by linarith [net.halpha])]
    have h0_null : (volume : Measure ℂ) {0} = 0 := MeasureTheory.measure_singleton 0
    have hadd : (volume : Measure ℂ) {x : ℂ | 0 < powerLawPathLoss net.alpha x} +
        (volume : Measure ℂ) {0} = (volume : Measure ℂ) Set.univ := by
      rw [← hcompl, measure_add_measure_compl
        (measurableSet_lt measurable_const (measurable_powerLawPathLoss net.alpha))]
    have hvol_univ : (volume : Measure ℂ) Set.univ = ∞ := by
      have h : (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.univ)) =
          (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.univ) :=
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (MeasurableSet.univ.prod MeasurableSet.univ).nullMeasurableSet
      rw [Set.univ_prod_univ, Set.preimage_univ] at h
      rw [h, ← Set.univ_prod_univ, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_univ, ENNReal.top_mul_top]
    rw [h0_null, add_zero, hvol_univ] at hadd
    exact hadd
  exact ⟨Ω, inferInstance, P, inferInstance, M, hM_meas, hM,
    ae_normInterference_pos net hk1 hkK (measurable_powerLawPathLoss net.alpha)
      (powerLawPathLoss_nonneg net.alpha) hℓ_int hℓ_inf hpos_mark hM⟩

/-- **Equation `(19)`** (Section IV-C, line 401):
conditioning on the typical transmitter being of type `k`, its Shannon throughput per Joule is
`\mathcal{R}_J^{(k)} = \mathcal{R}^{(k)} / (k P) =
\frac{1}{K P} \int_0^\infty p_{\mathrm{s}}^{(k)}(2^y - 1)\,dy`. -/
theorem eq10_perTypeShannonThroughputPerJoule_eq (net : D2DNetworkParams) {k : ℕ} (hk : 1 ≤ k)
    (ps : ℕ → ℝ → ℝ) :
    perTypeShannonThroughputPerJoule net.K k net.P ps =
      ((net.K : ℝ) * net.P)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), ps k (2 ^ y - 1) := by
  rw [perTypeShannonThroughputPerJoule_def, perTypeShannonThroughput_def]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0), Nat.cast_ne_zero.mpr net.hK.ne', net.hP.ne']

/-- **Remark 1** (Section IV-C, line 404 & Eq. `(19)`):
normalizing `\mathcal{R}^{(k)}` by total spent power `k P` (Shannon throughput per Joule) cancels
the user-type factor `k` and equals `(K P)⁻¹` times the Shannon throughput per Hertz
`\mathcal{R}^{(k)} / (k / K)`. -/
theorem remark1_shannonPerJoule_eq_inv_KP_mul_perHertz (net : D2DNetworkParams)
    {k : ℕ} (hk : 1 ≤ k) (ps : ℕ → ℝ → ℝ) :
    perTypeShannonThroughputPerJoule net.K k net.P ps =
      ((net.K : ℝ) * net.P)⁻¹ *
        (perTypeShannonThroughput net.K k ps / ((k : ℝ) / (net.K : ℝ))) := by
  rw [perTypeShannonThroughputPerJoule_def, perTypeShannonThroughput_def]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0), Nat.cast_ne_zero.mpr net.hK.ne', net.hP.ne']

/-- Single-chunk specialization (`K = 1`) of Remark 1 (Section IV-C, line 404):
`\mathcal{R}_J^{(k)} = P^{-1} (\mathcal{R}^{(k)} / (k / K))`. -/
theorem remark1_shannonPerJoule_eq_inv_P_mul_perHertz (net : D2DNetworkParams) (hK1 : net.K = 1)
    {k : ℕ} (hk : 1 ≤ k) (ps : ℕ → ℝ → ℝ) :
    perTypeShannonThroughputPerJoule net.K k net.P ps =
      net.P⁻¹ * (perTypeShannonThroughput net.K k ps / ((k : ℝ) / (net.K : ℝ))) := by
  rw [remark1_shannonPerJoule_eq_inv_KP_mul_perHertz net hk ps, hK1]; simp

/-- Overall Shannon throughput per Joule `\mathcal{R}_J` expressed via Remark 1 as `(K P)⁻¹`
times the type-averaged Shannon throughput per Hertz (Section IV-C, line 404). -/
theorem overallShannonThroughputPerJoule_eq_inv_KP_mul_sum
    (net : D2DNetworkParams) (ps : ℕ → ℝ → ℝ) :
    overallShannonThroughputPerJoule net
        (fun k ↦ perTypeShannonThroughputPerJoule net.K k net.P ps) =
      ((net.K : ℝ) * net.P)⁻¹ * ∑ k ∈ Finset.Icc 1 net.K,
        net.typeProb.prob k * (perTypeShannonThroughput net.K k ps / ((k : ℝ) / (net.K : ℝ))) := by
  rw [overallShannonThroughputPerJoule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [remark1_shannonPerJoule_eq_inv_KP_mul_perHertz net (Finset.mem_Icc.mp hk).1 ps]; ring

end

end

end Papers.arxiv_2108_11472
