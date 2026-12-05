module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2109_02817.KernelBounds
public import Papers.arxiv_2109_02817.Power

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2109_02817.AsymptoticBounds
import Papers.arxiv_2109_02817.AsymptoticRates
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexamples and Necessity of Repaired Hypotheses in Theorem 5.1 (Part I)

Self-contained counterexamples showing why the first three repairs in our Theorem 5.1
(`\label{thQ2}`) formalization of Maller, Resnick, and Shemehsavar (`arXiv:2109.02817`) are
necessary (see `AsymptoticsCuspErratum.lean` for the fourth counterexample on local regularity
of $F$ at $2\tau_F - \tau_G$ in Case 2):
1. Observed right endpoint $\tau_H = \tau_G \ne \tau_F$ for $0 \le p < 1$ and $\tau_F < \tau_G$.
2. Boundary degeneracy at $p = 1$ in Theorem 5.1 Cases 2 and 3.
3. Spurious $1 - p \overline{G}(\tau_F)$ denominator in `nuAPaper` / `nuBPaper`.

## Main declarations

- `Papers.arxiv_2109_02817.erratum_rightEndpoint_obsMeasure_eq_tauG_ne_tauF`,
  `Papers.arxiv_2109_02817.erratum_rightEndpoint_obsMeasure_uniform_example`: Note 1.
- `Papers.arxiv_2109_02817.erratum_p_eq_one_denomFn_zero`,
  `Papers.arxiv_2109_02817.erratum_p_eq_one_followupStat_degenerate`: Note 2.
- `Papers.arxiv_2109_02817.erratum_nuAPaper_centering_diverges`: Note 3.

## Source correspondence

- Documents the repaired hypotheses and centering parameters for Theorem 5.1
  (Cases 2 and 3, ll. 1506–1534) of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### Shared Uniform, Sample-Event, and Joint-Law Helpers -/

section SharedHelpers

/-- Closed-form CDF of `uniformMeasure 0 b` on `[0, b]` for `0 < b`. -/
theorem cdf_uniform_zero_eq {b y : ℝ} (hb : 0 < b) (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    cdf (TauCeti.Probability.uniformMeasure 0 b) y = y / b := by
  rw [TauCeti.Probability.cdf_uniformMeasure hb y]
  split_ifs with h1 h2
  · rw [le_antisymm h1 hy0, zero_div]
  · rw [le_antisymm hyb h2, div_self hb.ne']
  · rw [sub_zero, sub_zero]

/-- Closed-form survival function of `uniformMeasure 0 b` on `[0, b]` for `0 < b`. -/
theorem survivalFun_uniform_zero_eq {b y : ℝ} (hb : 0 < b) (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    survivalFun (TauCeti.Probability.uniformMeasure 0 b) y = 1 - y / b := by
  rw [survivalFun_def, cdf_uniform_zero_eq hb hy0 hyb]

/-- Endpoint linear-tail limit for `uniformMeasure 0 b` (`0 < b`): `Ḡ(b - z) / z → 1 / b`. -/
theorem tendsto_survivalFun_uniform_zero_tail {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ survivalFun (TauCeti.Probability.uniformMeasure 0 b) (b - z) / z)
      (𝓝[>] 0) (𝓝 (1 / b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with z hz
  rw [survivalFun_uniform_zero_eq hb (by linarith [hz.2]) (by linarith [hz.1])]
  field_simp [hb.ne', hz.1.ne']; ring

private lemma integral_Ioc_uniform_zero_one_eqOn {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ioc 0 1)) :
    ∫ t in Set.Ioc (0 : ℝ) 1, f t ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hae : (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1] Set.univ := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with t ht
    simp [ht]
  rw [setIntegral_congr_fun measurableSet_Ioc hfg, setIntegral_congr_set hae, setIntegral_univ,
    TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]

private lemma integral_Ioi_uniform_zero_one_eqOn {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ioc 0 1)) :
    ∫ t in Set.Ioi (0 : ℝ), f t ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hae :
      (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1] Set.Ioc 0 1 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with t ht
    simp [ht, ht.1]
  rw [setIntegral_congr_set hae, integral_Ioc_uniform_zero_one_eqOn hfg]

private lemma uniform_zero_one_three_nuATrue (p : ℝ) :
    nuATrue (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 3) p 1 = p * (5 / 6) := by
  rw [nuATrue_def, integral_Ioc_uniform_zero_one_eqOn (g := fun y ↦ 1 - y / 3) (fun y hy ↦
    survivalFun_uniform_zero_eq (by norm_num) hy.1.le (by linarith [hy.2]))]
  have hint : ∫ y in (0 : ℝ)..1, (1 - y / 3) = 5 / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ u - u ^ 2 / 6) (f' := fun y : ℝ ↦ 1 - y / 3)
      (fun y _ ↦ (show (1 : ℝ) - 2 * y ^ 1 / 6 = 1 - y / 3 by ring) ▸
        (hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 6))
      ((continuous_const.sub (continuous_id.div_const 3)).intervalIntegrable 0 1)]
    norm_num
  rw [hint]

/-- Lower bound for `∫ y in Set.Ioc a b, survivalFun μG y ∂μF` when `c ≤ survivalFun μG y`. -/
theorem setIntegral_survivalFun_ge_const {μF μG : Measure ℝ} [IsFiniteMeasure μF]
    {a b c : ℝ} (hG : ∀ y ∈ Set.Ioc a b, c ≤ survivalFun μG y) :
    c * μF.real (Set.Ioc a b) ≤ ∫ y in Set.Ioc a b, survivalFun μG y ∂μF := by
  calc c * μF.real (Set.Ioc a b) = ∫ _ in Set.Ioc a b, c ∂μF := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μF _))
        (integrable_survivalFun_measure μF μG).integrableOn measurableSet_Ioc hG

/-- Upper bound `∫ y in Set.Ioc a b, survivalFun μG y ∂μF ≤ μF.real (Set.Ioc a b)`. -/
theorem setIntegral_survivalFun_le_real {μF μG : Measure ℝ} [IsFiniteMeasure μF]
    (a b : ℝ) : ∫ y in Set.Ioc a b, survivalFun μG y ∂μF ≤ μF.real (Set.Ioc a b) := by
  calc ∫ y in Set.Ioc a b, survivalFun μG y ∂μF
      ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) ∂μF := setIntegral_mono_on
        (integrable_survivalFun_measure μF μG).integrableOn
        (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc
        fun _ _ ↦ survivalFun_le_one μG _
    _ = μF.real (Set.Ioc a b) := by rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Sign equivalence between `√n * (Q_n - c) / √(c(1 - c)) ≤ 0` and `n Q_n ≤ n c`. -/
theorem standardized_le_zero_iff_followupCount_le {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ω : Fin n → (ℝ × Bool) × ℝ) :
    √(n : ℝ) * (followupStat ω - c) / √(c * (1 - c)) ≤ 0 ↔
      (followupCount ω : ℝ) ≤ (n : ℝ) * c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_n : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_c : 0 < √(c * (1 - c)) := Real.sqrt_pos.mpr (mul_pos hc0 (sub_pos.mpr hc1))
  rw [div_nonpos_iff, followupStat_def]
  refine ⟨?_, fun h ↦ Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hsq_n.le
    (sub_nonpos.mpr ((div_le_iff₀ hn_pos).mpr (by linarith))), hsq_c.le⟩⟩
  rintro (⟨_, h2⟩ | ⟨h1, _⟩)
  · exact (hsq_c.ne' (le_antisymm h2 hsq_c.le)).elim
  · linarith [(div_le_iff₀ hn_pos).mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right h1 hsq_n))]

private lemma binomial_real_Iic_eq_sum (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (q : unitInterval) :
    (binomial m q).real {k : ℕ | (k : ℝ) ≤ R} =
      ∑ k ∈ Finset.range (⌊R⌋₊ + 1), (binomial m q).real {k} := by
  have hset : ({k : ℕ | (k : ℝ) ≤ R} : Set ℕ) = ⋃ k ∈ Finset.range (⌊R⌋₊ + 1), ({k} : Set ℕ) := by
    ext k; simp [Nat.le_floor_iff hR]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (⌊R⌋₊ + 1)) : Set ℕ)
      (fun k : ℕ ↦ ({k} : Set ℕ)) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hset, measureReal_def, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl

/-- Two-piece disintegration lower bound on `P(n Q_n ≤ R)` over disjoint measurable regions `S₁`
and `S₂` of `jointMaxLawMeasure μF μG p n`. -/
theorem rect_two_piece_binomial_le (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 < n)
    {R c₁ c₂ : ℝ} (hR : 0 ≤ R) {S₁ S₂ : Set (ℝ × ℝ)}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂)
    (hc₁ : ∀ z ∈ S₁, c₁ ≤ (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real
      {k : ℕ | (k : ℝ) ≤ R})
    (hc₂ : ∀ z ∈ S₂, c₂ ≤ (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real
      {k : ℕ | (k : ℝ) ≤ R}) :
    c₁ * (jointMaxLawMeasure μF μG p n).real S₁ + c₂ * (jointMaxLawMeasure μF μG p n).real S₂ ≤
      (sampleMeasure n μF μG p).real {ω | (followupCount ω : ℝ) ≤ R} := by
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  let P_n := jointMaxLawMeasure μF μG p n
  let S := S₁ ∪ S₂
  let f (k : ℕ) (z : ℝ × ℝ) : ℝ := (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
  let g (z : ℝ × ℝ) : ℝ := (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k : ℕ | (k : ℝ) ≤ R}
  have hS : MeasurableSet S := hS₁.union hS₂
  have hfg : ∀ z : ℝ × ℝ, g z = ∑ k ∈ Finset.range (⌊R⌋₊ + 1), f k z :=
    fun z ↦ binomial_real_Iic_eq_sum (n - 2) hR _
  have hint (k : ℕ) : IntegrableOn (f k) S P_n := Integrable.integrableOn (Integrable.of_bound
    ((measurable_binomial_real_singleton (n - 2) k).comp
      (measurable_rhoUnit μF μG hp0 hp1)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  have hsum_int : IntegrableOn (fun z ↦ ∑ k ∈ Finset.range (⌊R⌋₊ + 1), f k z) S P_n ∧
      ∫ z in S, (∑ k ∈ Finset.range (⌊R⌋₊ + 1), f k z) ∂P_n =
        ∑ k ∈ Finset.range (⌊R⌋₊ + 1), ∫ z in S, f k z ∂P_n := by
    induction Finset.range (⌊R⌋₊ + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, (integral_add (hint a) ih.1).trans (congrArg _ ih.2)⟩
  have hf_int : IntegrableOn g S P_n := by simpa only [funext hfg] using hsum_int.1
  let E (k : ℕ) : Set (Fin n → (ℝ × Bool) × ℝ) :=
    {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
      0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧ followupCount ω = k}
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS).inter
      ((measurableSet_lt measurable_const measurable_sampleMaxUncensored).inter
        ((measurableSet_lt measurable_sampleMaxUncensored measurable_sampleMaxTime).inter
          (measurable_followupCount (measurableSet_singleton k))))
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range (⌊R⌋₊ + 1)) : Set ℕ) E :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.2.symm.trans h2.2.2.2)
  have hsub : (⋃ k ∈ Finset.range (⌊R⌋₊ + 1), E k) ⊆ {ω | (followupCount ω : ℝ) ≤ R} := by
    rintro ω hω; simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff] at hω
    rcases hω with ⟨k, hk, hEk⟩
    rw [Set.mem_ofPred_eq, hEk.2.2.2]; exact (Nat.le_floor_iff hR).mp hk
  have h1 : c₁ * P_n.real S₁ ≤ ∫ z in S₁, g z ∂P_n :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] : c₁ * P_n.real S₁ = _).trans_le
      (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        (hf_int.mono_set Set.subset_union_left) hS₁ hc₁)
  have h2 : c₂ * P_n.real S₂ ≤ ∫ z in S₂, g z ∂P_n :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] : c₂ * P_n.real S₂ = _).trans_le
      (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        (hf_int.mono_set Set.subset_union_right) hS₂ hc₂)
  have hu := setIntegral_union hdisj hS₂ (hf_int.mono_set Set.subset_union_left)
    (hf_int.mono_set Set.subset_union_right)
  calc c₁ * P_n.real S₁ + c₂ * P_n.real S₂ ≤ ∫ z in S, g z ∂P_n := by linarith
    _ = ∑ k ∈ Finset.range (⌊R⌋₊ + 1), ∫ z in S, f k z ∂P_n := by
        simpa only [funext hfg] using hsum_int.2
    _ = ∑ k ∈ Finset.range (⌊R⌋₊ + 1), (sampleMeasure n μF μG p).real (E k) :=
        Finset.sum_congr rfl fun k _ ↦
          (measureReal_followupCount_eq_of_mem μF μG hp0 hp1 hn hS).symm
    _ = (sampleMeasure n μF μG p).real (⋃ k ∈ Finset.range (⌊R⌋₊ + 1), E k) := by
        rw [measureReal_def, measure_biUnion_finset hE_disj (fun k _ ↦ hE_meas k),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
    _ ≤ (sampleMeasure n μF μG p).real {ω | (followupCount ω : ℝ) ≤ R} := measureReal_mono hsub

/-- Lower bound on `(jointMaxLawMeasure μF μG p n).real (Set.Ioc a τF ×ˢ Set.Ioc b τG)` in
terms of `denomFn`, `jFun`, and `obsCdf`. -/
theorem measureReal_jointMaxLawMeasure_Ioc_prod_ge (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τF τG : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) :
    denomFn μF μG p n - jFun μF μG p a ^ n - obsCdf μF μG p b ^ n ≤
      (jointMaxLawMeasure μF μG p n).real (Set.Ioc a τF ×ˢ Set.Ioc b τG) := by
  let P_n := jointMaxLawMeasure μF μG p n
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
  let U : Set (ℝ × ℝ) := {z | a < z.1 ∧ b < z.2}
  let S : Set (ℝ × ℝ) := Set.Ioc a τF ×ˢ Set.Ioc b τG
  have hU_meas : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hIoi_null {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
      (hr : rightEndpoint μ = (r : EReal)) : μ (Set.Ioi r) = 0 := by
    rw [← measureReal_eq_zero_iff, ← survivalFun_eq_measureReal_Ioi, survivalFun_def,
      (rightEndpoint_le_coe_iff μ).mp hr.le, sub_self]
  have hdiff_null : P_n (U \ S) = 0 :=
    measure_mono_null (t := (Set.Ioi τF ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi τG))
      (fun z ⟨⟨ha_lt, hb_lt⟩, hnot⟩ ↦ by
        simp only [S, Set.mem_prod, Set.mem_Ioc, not_and] at hnot
        exact if h1 : z.1 ≤ τF then Or.inr ⟨trivial, not_le.mp (hnot ⟨ha_lt, h1⟩ hb_lt)⟩
          else Or.inl ⟨not_le.mp h1, trivial⟩)
      (withDensity_absolutelyContinuous (μF.prod μG) _ (measure_union_null
        (by rw [Measure.prod_prod, hIoi_null hF, zero_mul])
        (by rw [Measure.prod_prod, hIoi_null hG, mul_zero])))
  have hUS_eq : P_n.real S = P_n.real U := by
    have hm : P_n U = P_n S := by
      rw [← Set.union_sdiff_cancel (s := S) (t := U) (fun z hz ↦ ⟨hz.1.1, hz.2.1⟩),
        measure_union disjoint_sdiff_self_right
          (hU_meas.diff (measurableSet_Ioc.prod measurableSet_Ioc)), hdiff_null, add_zero]
    simp only [measureReal_def, hm]
  have hcompl := measureReal_add_measureReal_compl (μ := P_n) hU_meas
  have htail := measureReal_jointMaxLawMeasure_compl_rect_le μF μG hp0 hp1 hn (x₀ := b) ha
  have huniv : P_n.real Set.univ = denomFn μF μG p n := by
    rw [show P_n = jointMaxLawMeasure μF μG p n from rfl,
      ← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn,
      map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
        MeasurableSet.univ, Set.preimage_univ, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter, denomFn_eq_measureReal_event μF μG hp0 hp1 n]
  dsimp only [P_n, U] at hUS_eq hcompl huniv
  linarith

/-- Convergence `denomFn μF μG p n → 1` whenever `0 < p < 1` and `τF < rightEndpoint μG`. -/
theorem tendsto_denomFn_one_of_lt_one (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τF : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hFG : (τF : EReal) < rightEndpoint μG) :
    Tendsto (denomFn μF μG p) atTop (𝓝 1) := by
  let r₁ : ℝ := ∫ z in Set.Ioi (0 : ℝ), improperSurvival μF p z ∂μG
  have hr₁_nn : 0 ≤ r₁ := setIntegral_nonneg measurableSet_Ioi fun z _ ↦
    improperSurvival_nonneg hp1.le z
  have hr₁_lt1 : r₁ < 1 := by
    have hpart := uncensoredIncrement_Ioi_add_censoredIncrement_Ioi μF μG hp0.le hp1.le
    have hnu_pos : 0 < nuATrue μF μG p τF := nuATrue_pos μF μG hp0 hF hFG
    have hnu_le : nuATrue μF μG p τF ≤ p * ∫ y in Set.Ioi (0 : ℝ), survivalFun μG y ∂μF := by
      rw [nuATrue_def]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (integrable_survivalFun_measure μF μG).integrableOn
        (ae_of_all _ fun y ↦ survivalFun_nonneg μG y) (Eventually.of_forall fun _ hy ↦ hy.1)) hp0.le
    dsimp [r₁]; linarith
  let r₂ : ℝ := obsCdf μF μG p τF
  have hr₂_nn : 0 ≤ r₂ := obsCdf_nonneg μF μG hp0.le τF
  have hr₂_lt1 : r₂ < 1 := by
    have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
    have hGpos := survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μG).mp hFG)
    dsimp [r₂]
    rw [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def, hcdfF, mul_one]
    linarith [mul_pos (sub_pos.mpr hp1) hGpos]
  have hnat_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) * r₂ ^ (n - 1)) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₂_nn hr₂_lt1).comp
      (tendsto_sub_atTop_nat 1)).add ((tendsto_self_mul_const_pow_of_lt_one hr₂_nn hr₂_lt1).comp
      (tendsto_sub_atTop_nat 1))
    rw [add_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hτF_nn : 0 ≤ τF := by
    have hpos : ((0 : ℝ) : EReal) < rightEndpoint μF := zero_lt_rightEndpoint μF
    rw [hF, EReal.coe_lt_coe_iff] at hpos; exact hpos.le
  have hIoiF : μF (Set.Ioi τF) = 0 := by
    rw [← measureReal_eq_zero_iff, ← survivalFun_eq_measureReal_Ioi, survivalFun_def,
      (rightEndpoint_le_coe_iff μF).mp hF.le, sub_self]
  have hae : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[μF] Set.Ioc 0 τF := ae_eq_set.mpr ⟨by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hτF_nn, Set.union_sdiff_left]
    exact measure_mono_null Set.sdiff_subset hIoiF,
    by
      have hss : Set.Ioc (0 : ℝ) τF \ Set.Ioi 0 = ∅ := Set.sdiff_eq_empty.mpr fun _ h ↦ h.1
      rw [hss, measure_empty]⟩
  have hterm2_le (n : ℕ) :
      (n : ℝ) * p * ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF ≤
        (n : ℝ) * r₂ ^ (n - 1) := by
    have hint_le : ∫ t in Set.Ioc (0 : ℝ) τF, obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF ≤
        r₂ ^ (n - 1) := by
      calc ∫ t in Set.Ioc (0 : ℝ) τF, obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF
          ≤ ∫ _ in Set.Ioc (0 : ℝ) τF, r₂ ^ (n - 1) ∂μF := setIntegral_mono_on
            (Integrable.integrableOn (Integrable.of_bound
              (((measurable_obsCdf μF μG hp0.le hp1.le).pow_const (n - 1)).mul
                (measurable_survivalFun μG)).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
                  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _)
                    (survivalFun_nonneg μG t))]
                  exact (mul_le_of_le_one_left (survivalFun_nonneg μG t) (pow_le_one₀
                    (obsCdf_nonneg μF μG hp0.le t) (obsCdf_le_one μF μG hp1.le t))).trans
                    (survivalFun_le_one μG t))))
            (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc fun t ht ↦
              (mul_le_of_le_one_right (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _)
                (survivalFun_le_one μG t)).trans (pow_le_pow_left₀
                  (obsCdf_nonneg μF μG hp0.le t) (monotone_obsCdf μF μG hp0.le hp1.le ht.2) _)
        _ = μF.real (Set.Ioc 0 τF) * r₂ ^ (n - 1) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ r₂ ^ (n - 1) := mul_le_of_le_one_left (pow_nonneg hr₂_nn _) measureReal_le_one
    rw [setIntegral_congr_set hae, mul_assoc]
    have hnn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) τF, obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF :=
      setIntegral_nonneg measurableSet_Ioc fun t _ ↦
        mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _) (survivalFun_nonneg μG t)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg n)
  have hterm2_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnat_pow
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0.le)
      (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _) (survivalFun_nonneg μG t)))
    hterm2_le
  rw [show denomFn μF μG p = fun n : ℕ ↦ 1 - r₁ ^ n - (n : ℝ) * p *
    ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF from
    funext (denomFn_def μF μG p)]
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_nn hr₁_lt1)).sub hterm2_lim

/-- Berry–Esseen lower bound on `(binomial (n - 2) q).real {k | (k : ℝ) ≤ R}`. -/
theorem binomial_cdf_lower_bound {n : ℕ} (hn : 4 ≤ n) {q : unitInterval}
    {q_lo v_lo : ℝ} (hq_lo_pos : 0 < q_lo) (hq_ge : q_lo ≤ (q : ℝ)) (hq_lt1 : (q : ℝ) < 1)
    (hv_pos : 0 < v_lo) (hv_le : v_lo ≤ q_lo * (1 - (q : ℝ))) {R z₀ : ℝ}
    (hz_pos : 0 ≤ z₀ → z₀ * √(n : ℝ) ≤ R - ((n - 2 : ℕ) : ℝ) * (q : ℝ))
    (hz_neg : z₀ < 0 → z₀ * √(((n - 2 : ℕ) : ℝ) * v_lo) ≤ R - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) :
    cdf (gaussianReal 0 1) z₀ - 27 / √(((n - 2 : ℕ) : ℝ) * v_lo) ≤
      (binomial (n - 2) q).real {k : ℕ | (k : ℝ) ≤ R} := by
  have hm_pos : 0 < n - 2 := by omega
  have hmR_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  have hq0 : 0 < (q : ℝ) := hq_lo_pos.trans_le hq_ge
  let σ : ℝ := √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos (mul_pos hmR_pos hq0) (sub_pos.mpr hq_lt1))
  have hσ_hi : σ ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by
    have hle : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := mod_cast Nat.sub_le n 2
    nlinarith [show (q : ℝ) * (1 - (q : ℝ)) ≤ 1 by nlinarith [q.2.1, q.2.2]])
  have hσ_lo : √(((n - 2 : ℕ) : ℝ) * v_lo) ≤ σ := Real.sqrt_le_sqrt (by
    have h1 := mul_le_mul_of_nonneg_left hq_ge hmR_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hv_le hmR_pos.le])
  let z' : ℝ := (R - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) / σ
  have hz'_eq : ((n - 2 : ℕ) : ℝ) * (q : ℝ) + z' * σ = R := by
    dsimp [z']; rw [div_mul_cancel₀ _ hσ_pos.ne']; ring
  have hBE := abs_binomial_real_sub_cdf_gaussianReal_le hm_pos hq0 hq_lt1 z'
  change |(binomial (n - 2) q).real
      {k : ℕ | (k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (q : ℝ) + z' * σ} -
    cdf (gaussianReal 0 1) z'| ≤ 27 / σ at hBE
  rw [hz'_eq] at hBE
  have hz'_ge : z₀ ≤ z' := by
    rw [le_div_iff₀ hσ_pos]
    rcases le_or_gt 0 z₀ with hnn | hlt
    · exact (mul_le_mul_of_nonneg_left hσ_hi hnn).trans (hz_pos hnn)
    · exact (mul_le_mul_of_nonpos_left hσ_lo hlt.le).trans (hz_neg hlt)
  have hcdf_mono := monotone_cdf (gaussianReal 0 1) hz'_ge
  have herr_le : 27 / σ ≤ 27 / √(((n - 2 : ℕ) : ℝ) * v_lo) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hmR_pos hv_pos)) hσ_lo
  linarith [(abs_sub_le_iff.mp hBE).2]

end SharedHelpers

/-! ### 1. Observed Right Endpoint $\tau_H = \tau_G \ne \tau_F$ When $0 \le p < 1$ (Erratum E1) -/

section ErratumRightEndpoint

/-- **Erratum E1 (general form)**: In Theorem 5.1 (`\label{thQ2}`, Cases 2 and 3, ll. 1506, 1525)
of `arXiv:2109.02817`, the text writes $\tau_H = \tau_F$ under $\tau_F < \tau_G$ and standing
assumption $0 < p \le 1$. Whenever $0 \le p < 1$ and $\tau_F < \tau_G$, immune individuals
contribute mass $(1 - p)\overline{G}(t) > 0$ on $(\tau_F, \tau_G)$, so the observed lifetime
distribution $H$ has right endpoint $\tau_H = \tau_G \ne \tau_F$. -/
theorem erratum_rightEndpoint_obsMeasure_eq_tauG_ne_tauF (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p τF : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hFG : (τF : EReal) < rightEndpoint μG) :
    rightEndpoint (obsMeasure μF μG p) = rightEndpoint μG ∧
      rightEndpoint (obsMeasure μF μG p) ≠ rightEndpoint μF ∧
      rightEndpoint (obsMeasure μF μG p) ≠ (τF : EReal) := by
  have hH := rightEndpoint_obsMeasure_of_lt_one μF μG hp0 hp1
  have hne : rightEndpoint (obsMeasure μF μG p) ≠ (τF : EReal) := (hFG.trans_eq hH.symm).ne'
  exact ⟨hH, hF ▸ hne, hne⟩

/-- **Erratum E1 (concrete witness)**: For $\mu_F = \mathrm{Uniform}[0, 1]$,
$\mu_G = \mathrm{Uniform}[0, 3]$, and $p = 1/2$, $\tau_F = 1 < 3 = \tau_G$ and
$\tau_H = \mathrm{rightEndpoint}(\mathrm{obsMeasure}\,\mu_F\,\mu_G\,(1/2)) = 3 \ne 1$. -/
theorem erratum_rightEndpoint_obsMeasure_uniform_example :
    IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure 0 1) ∧
      IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure 0 3) ∧
      rightEndpoint (TauCeti.Probability.uniformMeasure 0 1) = (1 : EReal) ∧
      rightEndpoint (TauCeti.Probability.uniformMeasure 0 3) = (3 : EReal) ∧
      rightEndpoint (obsMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2)) = (3 : EReal) ∧
      rightEndpoint (obsMeasure (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2)) ≠ (1 : EReal) := by
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl zero_lt_one
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 3)
  have hF_ep : rightEndpoint (TauCeti.Probability.uniformMeasure 0 1) = ((1 : ℝ) : EReal) :=
    rightEndpoint_uniformMeasure zero_lt_one
  have hG_ep : rightEndpoint (TauCeti.Probability.uniformMeasure 0 3) = ((3 : ℝ) : EReal) :=
    rightEndpoint_uniformMeasure (by norm_num : (0 : ℝ) < 3)
  have hgen := erratum_rightEndpoint_obsMeasure_eq_tauG_ne_tauF _ _
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hF_ep
    (hG_ep ▸ EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 3))
  exact ⟨inferInstance, inferInstance, hF_ep, hG_ep, hgen.1.trans hG_ep, hgen.2.2⟩

end ErratumRightEndpoint

/-! ### 2. Boundary Failure at $p = 1$ in Theorem 5.1 Cases 2 and 3 (Erratum E2) -/

section ErratumPEqOne

/-- **Erratum E2(a) (`G(τ_F) = 0` at `p = 1`)**: For $\mu_F = \mathrm{Uniform}[0, 1]$,
$\mu_G = \mathrm{Uniform}[1, 3]$, and $p = 1$, every observation is uncensored in $(0, 1]$ almost
surely, so $M_u(n) = M(n)$ a.s. and `denomFn μF μG 1 n = P(0 < M_u(n) < M(n)) = 0` for every
$n \ge 1$. -/
theorem erratum_p_eq_one_denomFn_zero {n : ℕ} (hn : 1 ≤ n) :
    denomFn (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 1 3) 1 n = 0 ∧
      (sampleMeasure n (TauCeti.Probability.uniformMeasure 0 1)
          (TauCeti.Probability.uniformMeasure 1 3) 1).real
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω} = 0 := by
  let μF := TauCeti.Probability.uniformMeasure 0 1
  let μG := TauCeti.Probability.uniformMeasure 1 3
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl zero_lt_one
  let _ := isNonnegContinuousProb_uniformMeasure zero_le_one (by norm_num : (1 : ℝ) < 3)
  have hcens : ∫ z in Set.Ioi (0 : ℝ), improperSurvival μF 1 z ∂μG = 0 := by
    have hae : ∀ᵐ z ∂(μG.restrict (Set.Ioi 0)), improperSurvival μF 1 z = 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1) (b := 3)] with z hz
      rw [improperSurvival_one, survivalFun_def,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one z,
        ite_eq_right (by linarith [hz.1]), ite_eq_left hz.1.le, sub_self]
    rw [integral_congr_ae hae, integral_zero]
  have huncens : ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG 1 t ^ (n - 1) * survivalFun μG t ∂μF =
      1 / (n : ℝ) := by
    rw [integral_Ioi_uniform_zero_one_eqOn (g := fun t : ℝ ↦ t ^ (n - 1)) (fun t ht ↦ by
        have hG_t : survivalFun μG t = 1 := by
          rw [survivalFun_def,
            TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 3) t,
            ite_eq_left ht.2, sub_zero]
        have hF_t : cdf μF t = t := by simpa using cdf_uniform_zero_eq zero_lt_one ht.1.le ht.2
        rw [obsCdf_def, obsSurvival_def, improperSurvival_one, survivalFun_def, hG_t, hF_t]; ring),
      integral_pow, Nat.sub_add_cancel hn, zero_pow (Nat.pos_iff_ne_zero.mp hn), one_pow, sub_zero,
      Nat.cast_sub hn, Nat.cast_one]; ring
  have hden : denomFn μF μG 1 n = 0 := by
    rw [denomFn_def, hcens, zero_pow (Nat.pos_iff_ne_zero.mp hn), huncens, mul_one,
      mul_one_div_cancel (Nat.cast_pos.mpr hn).ne']; ring
  exact ⟨hden, (denomFn_eq_measureReal_event μF μG zero_le_one le_rfl n).trans hden⟩

private lemma tendsto_denomFn_zero_uniform_one :
    Tendsto (denomFn (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 3) 1) atTop (𝓝 0) := by
  let μF := TauCeti.Probability.uniformMeasure 0 1
  let μG := TauCeti.Probability.uniformMeasure 0 3
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl zero_lt_one
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 3)
  let h : ℝ → ℝ := fun t ↦ (4 / 3) * t - t ^ 2 / 3
  have hbound : ∀ n ≥ 1, denomFn μF μG 1 n ≤ 3 / (4 * ((n : ℝ) + 1)) := fun n hn ↦ by
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hint_eq : ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG 1 t ^ (n - 1) * survivalFun μG t ∂μF =
        ∫ t in (0 : ℝ)..1, h t ^ (n - 1) * (1 - t / 3) :=
      integral_Ioi_uniform_zero_one_eqOn fun t ht ↦ by
        have hF_t : cdf μF t = t := by simpa using cdf_uniform_zero_eq zero_lt_one ht.1.le ht.2
        have hG_t : cdf μG t = t / 3 :=
          cdf_uniform_zero_eq (by norm_num) ht.1.le (by linarith [ht.2])
        rw [obsCdf_def, obsSurvival_def, improperSurvival_one, survivalFun_def, survivalFun_def,
          hF_t, hG_t]; dsimp [h]; ring
    let F : ℝ → ℝ :=
      fun u ↦ (1 / 4) * h u ^ n + (3 / 4) * ((n : ℝ) / ((n : ℝ) + 1)) * h u ^ (n + 1)
    have hderiv (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F
        ((n : ℝ) * h t ^ (n - 1) * (1 / 4 + (3 / 4) * h t) * (4 / 3 - 2 / 3 * t)) t := by
      have hb : HasDerivAt h (4 / 3 - 2 / 3 * t) t :=
        (show (4 / 3 : ℝ) * 1 - (2 : ℝ) * t ^ (2 - 1) / 3 = 4 / 3 - 2 / 3 * t by ring) ▸
          ((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 3)
      have hpow : h t ^ n = h t ^ (n - 1) * h t := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      have hsum : (1 / 4 : ℝ) * ((n : ℝ) * h t ^ (n - 1) * (4 / 3 - 2 / 3 * t)) +
          3 / 4 * ((n : ℝ) / ((n : ℝ) + 1)) *
            (((n + 1 : ℕ) : ℝ) * h t ^ (n + 1 - 1) * (4 / 3 - 2 / 3 * t)) =
          (n : ℝ) * h t ^ (n - 1) * (1 / 4 + 3 / 4 * h t) * (4 / 3 - 2 / 3 * t) := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hpow]; field_simp [hn_ne]
      exact hsum ▸ ((hb.pow n).const_mul _).add ((hb.pow (n + 1)).const_mul _)
    have hftc : ∫ t in (0 : ℝ)..1, (n : ℝ) * h t ^ (n - 1) * (1 / 4 + (3 / 4) * h t) *
          (4 / 3 - 2 / 3 * t) = 1 - 3 / (4 * ((n : ℝ) + 1)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by dsimp [h]; fun_prop) _ _)]
      dsimp only [F]
      rw [show h 0 = 0 by dsimp [h]; norm_num, show h 1 = 1 by dsimp [h]; norm_num,
        zero_pow (by omega), zero_pow (by omega), one_pow, one_pow]
      field_simp [hn_ne]; ring
    have hint_lhs : IntervalIntegrable
        (fun t : ℝ ↦ (n : ℝ) * h t ^ (n - 1) * (1 / 4 + (3 / 4) * h t) * (4 / 3 - 2 / 3 * t))
        volume 0 1 := Continuous.intervalIntegrable (by dsimp [h]; fun_prop) _ _
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ (n : ℝ) * (h t ^ (n - 1) * (1 - t / 3))) volume 0 1 :=
      Continuous.intervalIntegrable (by dsimp [h]; fun_prop) _ _
    have hiv := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ by
      have hfac : 0 ≤ (n : ℝ) * h t ^ (n - 1) :=
        mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by dsimp [h]; nlinarith [ht.1, ht.2]) _)
      have h1m : 1 - h t = (1 - t) * (1 - t / 3) := by dsimp [h]; ring
      have hrem : (1 / 3 : ℝ) * (1 - t) ≤ (3 / 4) * (1 - h t) * (4 / 3 - 2 / 3 * t) := by
        rw [h1m]; nlinarith [ht.1, ht.2, show 4 / 9 ≤ (1 - t / 3) * (4 / 3 - 2 / 3 * t) by
          nlinarith [ht.1, ht.2]]
      calc (n : ℝ) * h t ^ (n - 1) * (1 / 4 + (3 / 4) * h t) * (4 / 3 - 2 / 3 * t)
          = ((n : ℝ) * h t ^ (n - 1)) * ((1 / 4 + (3 / 4) * h t) * (4 / 3 - 2 / 3 * t)) := by
            ring
        _ ≤ ((n : ℝ) * h t ^ (n - 1)) * (1 - t / 3) := mul_le_mul_of_nonneg_left (by linarith) hfac
        _ = (n : ℝ) * (h t ^ (n - 1) * (1 - t / 3)) := by ring
    rw [hftc, intervalIntegral.integral_const_mul, ← hint_eq] at hiv
    have hcens : 0 ≤ (∫ z in Set.Ioi (0 : ℝ), improperSurvival μF 1 z ∂μG) ^ n :=
      pow_nonneg (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ improperSurvival_nonneg le_rfl z) n
    rw [denomFn_def, mul_one]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)))
    (Eventually.of_forall fun n ↦ by
      rw [← denomFn_eq_measureReal_event μF μG zero_le_one le_rfl n]; exact measureReal_nonneg)
    ((eventually_ge_atTop 1).mono hbound)

/-- **Erratum E2(b) (`G(τ_F) > 0` at `p = 1`)**: For $\mu_F = \mathrm{Uniform}[0, 1]$,
$\mu_G = \mathrm{Uniform}[0, 3]$, and $p = 1$, both endpoint linear-tail conditions `\label{FGQ}`
($a_G = 1/3 > 0$ at $\tau_G = 3$) and `\label{FGDspec}` ($a_F = 1 > 0$ at $\tau_F = 1$) hold and
$\nu = \mathrm{nuATrue} = 5/6 \in (0, 1)$, yet `denomFn μF μG 1 n → 0`,
`P(followupStat = 0) → 1`, and the standardized statistic evaluated at $0$ converges to
$1 \ne 1/2 = \Phi(0)$, refuting asymptotic standard normality at $p = 1$. -/
theorem erratum_p_eq_one_followupStat_degenerate :
    Tendsto (fun z : ℝ ↦
        survivalFun (TauCeti.Probability.uniformMeasure 0 1) (1 - z) / z) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun z : ℝ ↦
        survivalFun (TauCeti.Probability.uniformMeasure 0 3) (3 - z) / z) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
      nuATrue (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) 1 1 = 5 / 6 ∧
      Tendsto (denomFn (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) 1) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (sampleMeasure n (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) 1).real {ω | followupStat ω = 0}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (sampleMeasure n (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) 1).real
          {ω | √(n : ℝ) * (followupStat ω - 5 / 6) / √((5 / 6 : ℝ) * (1 - 5 / 6)) ≤ 0})
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ (sampleMeasure n (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) 1).real
          {ω | √(n : ℝ) * (followupStat ω - 5 / 6) / √((5 / 6 : ℝ) * (1 - 5 / 6)) ≤ 0})
        atTop (𝓝 (cdf (gaussianReal 0 1) 0)) := by
  let μF := TauCeti.Probability.uniformMeasure 0 1
  let μG := TauCeti.Probability.uniformMeasure 0 3
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl zero_lt_one
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 3)
  have hden := tendsto_denomFn_zero_uniform_one
  have hle_stat0 (n : ℕ) :
      1 - denomFn μF μG 1 n ≤ (sampleMeasure n μF μG 1).real {ω | followupStat ω = 0} := by
    let P := sampleMeasure n μF μG 1
    let _ := isProbabilityMeasure_sampleMeasure n μF μG zero_le_one le_rfl
    have hcompl : P.real {ω | followupStat ω = 0} + P.real {ω | followupStat ω = 0}ᶜ = 1 :=
      (measureReal_add_measureReal_compl (μ := P)
        (measurable_followupStat (measurableSet_singleton 0))).trans (probReal_univ (μ := P))
    have hle_denom : P.real {ω | followupStat ω = 0}ᶜ ≤ denomFn μF μG 1 n := by
      rw [← denomFn_eq_measureReal_event μF μG zero_le_one le_rfl n,
        measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_sampleTime_pos μF μG zero_le_one le_rfl n] with ω hpos hne
      have hfc : followupCount ω ≠ 0 := fun hc0 ↦ hne (by simp [followupStat_def, hc0])
      rw [followupCount_def] at hfc
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hfc)
      rcases Finset.mem_filter.mp hi with ⟨_, _, hdelta, hlt⟩
      rw [sampleDelta_def] at hdelta; exact ⟨(hpos i).trans hlt, by linarith⟩
    linarith
  have hstat0 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hden) tendsto_const_nhds hle_stat0
    fun n ↦ by
      let _ := isProbabilityMeasure_sampleMeasure n μF μG zero_le_one le_rfl
      exact measureReal_le_one
  have hstd1 : Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG 1).real
      {ω | √(n : ℝ) * (followupStat ω - 5 / 6) / √((5 / 6 : ℝ) * (1 - 5 / 6)) ≤ 0})
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hstat0 tendsto_const_nhds (fun n ↦ by
      let _ := isProbabilityMeasure_sampleMeasure n μF μG zero_le_one le_rfl
      refine measureReal_mono fun ω (h0 : followupStat ω = 0) ↦ ?_
      rw [Set.mem_ofPred_eq, h0]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _))
      fun n ↦ by
        let _ := isProbabilityMeasure_sampleMeasure n μF μG zero_le_one le_rfl
        exact measureReal_le_one
  refine ⟨by simpa only [div_one] using tendsto_survivalFun_uniform_zero_tail zero_lt_one,
    tendsto_survivalFun_uniform_zero_tail (by norm_num),
    by simpa using uniform_zero_one_three_nuATrue 1, hden, hstat0, hstd1, fun hnorm ↦ ?_⟩
  have heq := tendsto_nhds_unique hstd1 hnorm
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at heq; norm_num at heq

end ErratumPEqOne

/-! ### 3. Spurious $1 - p\overline{G}(\tau_F)$ Denominator in `nuAPaper` (Erratum E3) -/

section ErratumNuAPaper

/-- **Erratum E3 (`nuAPaper ∈ (0, 1)` centering divergence)**: Complementing
`one_lt_nuAPaper_uniform_example` in `Power.lean` (where `nuAPaper = 4 > 1`), for the Case 3 model
$\mu_F = \mathrm{Uniform}[0, 1]$, $\mu_G = \mathrm{Uniform}[0, 3]$, and $p = 1/2$ ($\tau_F = 1$,
$\tau_G = 3 > 2\tau_F$), the paper's parameter `nuAPaper = 5/8` lies strictly inside $(0, 1)$ while
`nuATrue = 5/12`. Because $\nu_{\mathrm{true}}^A < \nu_{\mathrm{paper}}^A$, centering $Q_n$ by
`nuAPaper` makes $P(Z_n \le 0) \to 1 \ne 1/2 = \Phi(0)$. -/
theorem erratum_nuAPaper_centering_diverges :
    nuATrue (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1 = 5 / 12 ∧
      nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1 = 5 / 8 ∧
      nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n : ℕ ↦ (sampleMeasure n (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2)).real
          {ω | √(n : ℝ) * (followupStat ω - nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
              (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1) /
            √(nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
              (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1 *
              (1 - nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
                (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1)) ≤ 0})
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ (sampleMeasure n (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 3) (1 / 2)).real
          {ω | √(n : ℝ) * (followupStat ω - nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
              (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1) /
            √(nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
              (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1 *
              (1 - nuAPaper (TauCeti.Probability.uniformMeasure 0 1)
                (TauCeti.Probability.uniformMeasure 0 3) (1 / 2) 1)) ≤ 0})
        atTop (𝓝 (cdf (gaussianReal 0 1) 0)) := by
  let μF := TauCeti.Probability.uniformMeasure 0 1
  let μG := TauCeti.Probability.uniformMeasure 0 3
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl zero_lt_one
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 3)
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hF_ep : rightEndpoint μF = ((1 : ℝ) : EReal) := rightEndpoint_uniformMeasure zero_lt_one
  have hG_ep : rightEndpoint μG = ((3 : ℝ) : EReal) :=
    rightEndpoint_uniformMeasure (by norm_num : (0 : ℝ) < 3)
  have hnu_true : nuATrue μF μG (1 / 2) 1 = 5 / 12 := by
    rw [uniform_zero_one_three_nuATrue (1 / 2)]; norm_num
  have hG1 : survivalFun μG 1 = 2 / 3 := by
    rw [survivalFun_uniform_zero_eq (by norm_num) zero_le_one (by norm_num)]; norm_num
  have hnu_paper : nuAPaper μF μG (1 / 2) 1 = 5 / 8 := by
    rw [nuAPaper_eq_nuATrue_div, hnu_true, hG1]; norm_num
  let S : Set (ℝ × ℝ) := Set.Ioc (3 / 4) 1 ×ˢ Set.Ioc (5 / 2) 3
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hrho_bounds : ∀ z ∈ S,
      (1 / 4 : ℝ) ≤ (rhoUnit μF μG (1 / 2) z.1 z.2 : ℝ) ∧
        (rhoUnit μF μG (1 / 2) z.1 z.2 : ℝ) ≤ 10 / 19 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩; dsimp only at ht hx ⊢
    rw [coe_rhoUnit μF μG hp0 hp1, ite_eq_left (by linarith [ht.2, hx.1]),
      rhoA_eq_div μF μG hp0 hp1 (by linarith [ht.1])]
    have hnum_le : (1 / 2 : ℝ) * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF ≤ 5 / 12 :=
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (integrable_survivalFun_measure μF μG).integrableOn
        (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))) hp0).trans_eq hnu_true
    have hnum_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF := by
      have hlo := setIntegral_survivalFun_ge_const (μF := μF) (μG := μG) (a := 0) (b := 3 / 4)
        (c := 2 / 3) fun y hy ↦ hG1 ▸ antitone_survivalFun μG (by linarith [hy.2])
      have hmass : μF.real (Set.Ioc 0 (3 / 4)) = 3 / 4 := by
        rw [μF.measureReal_Ioc_eq_cdf_sub (by norm_num),
          cdf_uniform_zero_eq zero_lt_one (by norm_num) (by norm_num), cdf_zero_eq]; norm_num
      have hmono : ∫ y in Set.Ioc 0 (3 / 4), survivalFun μG y ∂μF ≤
          ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF :=
        setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
          (Eventually.of_forall fun _ hy ↦ ⟨hy.1, hy.2.trans ht.1.le⟩)
      linarith
    have hden_ge : (19 / 24 : ℝ) ≤
        censoredIncrement μF μG (1 / 2) t x + obsCdf μF μG (1 / 2) t := by
      have hdef := one_sub_censoredIncrement_add_obsCdf_eq μF μG hp0 hp1 hF_ep ht.2
        (by linarith [hx.1] : (1 : ℝ) ≤ x)
      have hx_le : survivalFun μG x ≤ 1 / 6 := (antitone_survivalFun μG hx.1.le).trans_eq (by
        rw [survivalFun_uniform_zero_eq (by norm_num) (by norm_num) (by norm_num)]; norm_num)
      have hmass_t1 : μF.real (Set.Ioc t 1) = 1 - t := by
        rw [μF.measureReal_Ioc_eq_cdf_sub ht.2, cdf_uniform_zero_eq zero_lt_one zero_le_one le_rfl,
          cdf_uniform_zero_eq zero_lt_one (by linarith [ht.1]) ht.2]; norm_num
      have hu_le : uncensoredIncrement μF μG (1 / 2) t 1 ≤ 1 / 8 := by
        rw [uncensoredIncrement_def]
        linarith [setIntegral_survivalFun_le_real (μF := μF) (μG := μG) t 1, ht.1]
      linarith
    have hden_le1 := censoredIncrement_add_obsCdf_le_one μF μG hp0 hp1 (t := t) (x := x)
      (by linarith [ht.2, hx.1])
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  have hS_prob_lim : Tendsto (fun n : ℕ ↦ (jointMaxLawMeasure μF μG (1 / 2) n).real S)
      atTop (𝓝 1) := by
    have hden_lim := tendsto_denomFn_one_of_lt_one μF μG (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hF_ep (hG_ep ▸ EReal.coe_lt_coe_iff.mpr (by norm_num))
    have hj_lt1 : jFun μF μG (1 / 2) (3 / 4) < 1 := by
      rw [jFun_def, sub_lt_self_iff]; refine mul_pos (by norm_num) ?_
      have hlo := setIntegral_survivalFun_ge_const (μF := μF) (μG := μG) (a := 3 / 4) (b := 1)
        (c := 2 / 3) fun y hy ↦ hG1 ▸ antitone_survivalFun μG hy.2
      have hmass : μF.real (Set.Ioc (3 / 4) 1) = 1 / 4 := by
        rw [μF.measureReal_Ioc_eq_cdf_sub (by norm_num),
          cdf_uniform_zero_eq zero_lt_one zero_le_one le_rfl,
          cdf_uniform_zero_eq zero_lt_one (by norm_num) (by norm_num)]; norm_num
      have hmono : ∫ y in Set.Ioc (3 / 4) 1, survivalFun μG y ∂μF ≤
          ∫ y in Set.Ioi (3 / 4), survivalFun μG y ∂μF :=
        setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y) (Eventually.of_forall fun _ hy ↦ hy.1)
      linarith
    have hobs_lt1 : obsCdf μF μG (1 / 2) (5 / 2) < 1 := by
      rw [← cdf_obsMeasure μF μG hp0 hp1, ← coe_lt_rightEndpoint_iff,
        rightEndpoint_obsMeasure_of_lt_one μF μG hp0 (by norm_num), hG_ep]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have hlo_lim := by
      simpa only [sub_zero] using (hden_lim.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (jFun_mem_Icc μF μG hp0 hp1 _).1 hj_lt1)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (obsCdf_nonneg μF μG hp0 _) hobs_lt1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      ((eventually_ge_atTop 2).mono fun n hn ↦
        measureReal_jointMaxLawMeasure_Ioc_prod_ge μF μG hp0 hp1 hF_ep hG_ep hn (by norm_num))
      ((eventually_ge_atTop 2).mono fun n hn ↦ by
        let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
        let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
        refine (measureReal_mono (Set.subset_univ _)).trans ?_
        rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn,
          map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
            MeasurableSet.univ, Set.preimage_univ, measureReal_restrict_apply MeasurableSet.univ]
        exact measureReal_le_one)
  let cSeq : ℕ → ℝ := fun n ↦ max 0 (cdf (gaussianReal 0 1) ((15 / 152 : ℝ) * √(n : ℝ)) -
    27 / √(((n - 2 : ℕ) : ℝ) * (9 / 76)))
  have hbin_unif : Tendsto cSeq atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) ((15 / 152 : ℝ) * √(n : ℝ)))
        atTop (𝓝 1) := (tendsto_cdf_atTop (gaussianReal 0 1)).comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 15 / 152))
    have h2 : Tendsto (fun n : ℕ ↦ √(((n - 2 : ℕ) : ℝ) * (9 / 76))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 2)).atTop_mul_const (by norm_num))
    simpa only [sub_zero, max_eq_right zero_le_one] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (h1.sub (tendsto_const_nhds.div_atTop h2))
  have hstd_lim : Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG (1 / 2)).real
      {ω | √(n : ℝ) * (followupStat ω - nuAPaper μF μG (1 / 2) 1) /
        √(nuAPaper μF μG (1 / 2) 1 * (1 - nuAPaper μF μG (1 / 2) 1)) ≤ 0}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [one_mul] using hbin_unif.mul hS_prob_lim) tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1; exact measureReal_le_one)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hiff : {ω : Fin n → (ℝ × Bool) × ℝ |
        √(n : ℝ) * (followupStat ω - nuAPaper μF μG (1 / 2) 1) /
          √(nuAPaper μF μG (1 / 2) 1 * (1 - nuAPaper μF μG (1 / 2) 1)) ≤ 0} =
        {ω | (followupCount ω : ℝ) ≤ (n : ℝ) * (5 / 8)} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hnu_paper]
      exact standardized_le_zero_iff_followupCount_le (by omega) (by norm_num) (by norm_num) ω
    rw [hiff]
    simpa only [measureReal_empty, mul_zero, add_zero] using rect_two_piece_binomial_le μF μG hp0
      hp1 (n := n) (by omega) (R := (n : ℝ) * (5 / 8)) (c₁ := cSeq n) (c₂ := 0) (by positivity)
      hS_meas MeasurableSet.empty (Set.disjoint_empty S) (fun z hz ↦ by
        obtain ⟨hq_ge, hq_le⟩ := hrho_bounds z hz
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hle_m : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := mod_cast Nat.sub_le n 2
        exact max_le measureReal_nonneg (binomial_cdf_lower_bound (n := n) (R := (n : ℝ) * (5 / 8))
          (z₀ := (15 / 152 : ℝ) * √(n : ℝ)) hn (by norm_num : (0 : ℝ) < 1 / 4) hq_ge (by linarith)
          (by norm_num : (0 : ℝ) < 9 / 76) (by linarith)
          (fun _ ↦ by
            rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
            linarith [mul_le_mul hle_m hq_le (rhoUnit μF μG (1 / 2) z.1 z.2).2.1 hn_pos.le])
          (fun hlt ↦ absurd hlt (not_lt.mpr (by positivity)))))
      (fun _ h ↦ absurd h (Set.notMem_empty _))
  refine ⟨hnu_true, hnu_paper, by rw [hnu_paper]; constructor <;> norm_num,
    hstd_lim, fun hnorm ↦ ?_⟩
  have heq := tendsto_nhds_unique hstd_lim hnorm
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at heq; norm_num at heq

end ErratumNuAPaper

end Papers.arxiv_2109_02817
