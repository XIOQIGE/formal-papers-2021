module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wörz, Jan-Hendrik Lorenz, "Evidence
   for Long-Tails in SLS Algorithms", arXiv:2107.00378, https://arxiv.org/abs/2107.00378.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00378.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Restart Criteria and Asymptotic Quantile Functional

This module proves the first half of Section 5 of Florian Wörz and Jan-Hendrik Lorenz,
*Evidence for Long-Tails in SLS Algorithms* (`arXiv:2107.00378`, `main.tex:951-1032`),
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2107_00378.expectedRestartedRuntime_eq_top_of_cdf_eq_zero`,
  `Papers.arxiv_2107_00378.expectedRestartedRuntime_eq_div_cdf`: exact renewal formula for the
  expected runtime `E[X_t]` of the restarted process on `Measure.infinitePi (fun _ : ℕ ↦ μ)`.
* `Papers.arxiv_2107_00378.restartsUseful_iff_exists_restartRatio_lt`,
  `Papers.arxiv_2107_00378.restartsUsefulRV_iff_exists_restartRatio_lt`,
  `Papers.arxiv_2107_00378.restartsUseful_iff_exists_restartRatioReal_lt`
  (Theorem ``, `main.tex:965-972`, citing Lorenz 2018): restarts are
  useful for any positive real-valued random variable `X` if and only if there exists
  `p ∈ (0, 1)` with `R(p, X) < p`, covering both finite and infinite expectations.
* `Papers.arxiv_2107_00378.hasDerivAt_quantile_of_continuousAt_pdf`
  (Equation ``, `main.tex:997`): `Q'(p) = 1 / f(Q(p))` whenever `f` is
  continuous and positive at `Q(p)`.
* `Papers.arxiv_2107_00378.tendsto_restartRatioReal_one`,
  `Papers.arxiv_2107_00378.tendsto_restartRatioReal_one_rv`
  (Lemma ``, `main.tex:979-1032`): for every positive
  real-valued random variable `X` with finite expectation, `lim_{p → 1⁻} R(p, X) = 1`
  (strictly generalizing the paper's statement by removing the auxiliary PDF and
  `lim_{t → ∞} t² f(t)` hypotheses).
* `Papers.arxiv_2107_00378.tendsto_sq_mul_pdf_zero` (`main.tex:1026-1031`): if `E[X] < ∞`
  and `lim_{t → ∞} t² f(t)` exists, then `lim_{t → ∞} t² f(t) = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_00378

/-! ### Geometric Series and Renewal Expectation of `restartedRuntime` -/

private lemma tsum_nat_mul_pow_ennreal {q : ℝ≥0∞} :
    (∑' n : ℕ, (n : ℝ≥0∞) * q ^ n) = q * (1 - q)⁻¹ * (1 - q)⁻¹ := by
  have h1 : ∀ n : ℕ, (n : ℝ≥0∞) * q ^ n = ∑' k : ℕ, if k < n then q ^ n else 0 := by
    intro n
    rw [tsum_eq_sum (s := Finset.range n) (fun k hk ↦ by
      simp [Finset.mem_range.not.mp hk])]
    have hsum : (∑ k ∈ Finset.range n, if k < n then q ^ n else 0) =
        ∑ _k ∈ Finset.range n, q ^ n :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [h1]
  rw [tsum_comm]
  have hinner : ∀ k : ℕ, (∑' n : ℕ, if k < n then q ^ n else 0) = q ^ (k + 1) * (1 - q)⁻¹ := by
    intro k
    have hshift : (∑' n : ℕ, if k < n then q ^ n else 0) =
        ∑' m : ℕ, q ^ (m + (k + 1)) := by
      have hinj : Function.Injective (fun m : ℕ ↦ m + (k + 1)) := add_left_injective (k + 1)
      have hsupp : Function.support (fun n : ℕ ↦ if k < n then q ^ n else 0) ⊆
          Set.range (fun m : ℕ ↦ m + (k + 1)) := by
        intro n hn
        have hkn : k < n := by
          by_contra hle
          exact hn (ite_eq_right hle)
        exact ⟨n - (k + 1), by dsimp only; omega⟩
      rw [← hinj.tsum_eq hsupp]
      refine tsum_congr fun m ↦ ite_eq_left (by omega)
    rw [hshift]
    have hfactor : ∀ m : ℕ, q ^ (m + (k + 1)) = q ^ (k + 1) * q ^ m := fun m ↦ by
      rw [pow_add, mul_comm]
    simp_rw [hfactor]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right]
  have hpow : ∀ k : ℕ, q ^ (k + 1) = q * q ^ k := fun k ↦ pow_succ' q k
  simp_rw [hpow]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private lemma infinitePi_firstSuccessEvent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (firstSuccessEvent t n) =
      μ (Ioi t) ^ n * μ (Iic t) := by
  have heq : firstSuccessEvent t n =
      Set.pi (Finset.range (n + 1)) (fun k ↦ if k < n then Ioi t else Iic t) := by
    ext ω
    simp only [mem_firstSuccessEvent_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · simpa [hkn] using h1 k hkn
      · have heqk : k = n := by omega
        subst heqk
        simpa using h2
    · intro h
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · simpa [hk] using h k (by omega)
      · simpa using h n (Nat.lt_succ_self n)
  rw [heq, Measure.infinitePi_pi _ (fun k _ ↦ by
    split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]),
    Finset.prod_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte]
  congr 1
  have hprod : (∏ k ∈ Finset.range n, μ (if k < n then Ioi t else Iic t)) =
      ∏ _k ∈ Finset.range n, μ (Ioi t) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  rw [hprod, Finset.prod_const, Finset.card_range]

private lemma lintegral_firstSuccessEvent_eval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (n : ℕ) :
    ∫⁻ ω in firstSuccessEvent t n, ENNReal.ofReal (ω n) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      μ (Ioi t) ^ n * ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ := by
  classical
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦
    if k < n then (Ioi t).indicator 1 (ω k)
    else (Iic t).indicator (fun x ↦ ENNReal.ofReal x) (ω k)
  have hX_meas : ∀ k : ℕ, Measurable (X k) := by
    intro k
    dsimp only [X]
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply k)
    · exact (ENNReal.measurable_ofReal.indicator measurableSet_Iic).comp (measurable_pi_apply k)
  have hind : iIndepFun X μInf := by
    have hbase : iIndepFun
        (fun k (ω : ℕ → ℝ) ↦
          (if k < n then (Ioi t).indicator 1 else (Iic t).indicator (fun x ↦ ENNReal.ofReal x))
            (ω k)) μInf := by
      refine iIndepFun_infinitePi fun k ↦ ?_
      split_ifs
      · exact measurable_const.indicator measurableSet_Ioi
      · exact ENNReal.measurable_ofReal.indicator measurableSet_Iic
    refine hbase.congr fun k ↦ ?_
    exact Filter.EventuallyEq.of_eq (funext fun ω ↦ by dsimp only [X]; split_ifs <;> rfl)
  have hprod_eq : (firstSuccessEvent t n).indicator (fun ω : ℕ → ℝ ↦ ENNReal.ofReal (ω n)) =
      fun ω ↦ ∏ k ∈ Finset.range (n + 1), X k ω := by
    ext ω
    rw [Finset.prod_range_succ]
    have hlt : (∏ k ∈ Finset.range n, X k ω) =
        if ∀ k < n, t < ω k then 1 else 0 := by
      by_cases hall : ∀ k < n, t < ω k
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hmem : ω k ∈ Ioi t := hall k hkn
        simp [X, hkn, indicator_of_mem hmem]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨k, hkn, hkgt⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hkn) ?_
        have hnot : ω k ∉ Ioi t := not_lt.mpr hkgt
        simp [X, hkn, indicator_of_notMem hnot]
    have hlast : X n ω = if ω n ≤ t then ENNReal.ofReal (ω n) else 0 := by
      simp [X, Set.indicator_apply]
    rw [hlt, hlast, Set.indicator_apply]
    by_cases h1 : ∀ k < n, t < ω k <;> by_cases h2 : ω n ≤ t
    · simp [mem_firstSuccessEvent_iff, h2]
    · simp [mem_firstSuccessEvent_iff, h2]
    · simp [mem_firstSuccessEvent_iff, h1]
    · simp [mem_firstSuccessEvent_iff, h2]
  rw [← lintegral_indicator (measurableSet_firstSuccessEvent t n), hprod_eq,
    lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (n + 1)) X hind hX_meas,
    Finset.prod_range_succ]
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) μInf μ :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
  have hpref : (∏ k ∈ Finset.range n, ∫⁻ ω, X k ω ∂μInf) = μ (Ioi t) ^ n := by
    have hterm : ∀ k ∈ Finset.range n, ∫⁻ ω, X k ω ∂μInf = μ (Ioi t) := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hcomp : ∫⁻ ω, X k ω ∂μInf =
          ∫⁻ ω, (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω k) ∂μInf :=
        lintegral_congr fun ω ↦ by simp only [X, hkn, ↓reduceIte]; rfl
      rw [hcomp, (hmp k).lintegral_comp (measurable_const.indicator measurableSet_Ioi),
        lintegral_indicator_const measurableSet_Ioi, one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hlast_int : ∫⁻ ω, X n ω ∂μInf = ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ := by
    have hcomp : ∫⁻ ω, X n ω ∂μInf =
        ∫⁻ ω, (Iic t).indicator (fun x ↦ ENNReal.ofReal x) (ω n) ∂μInf :=
      lintegral_congr fun ω ↦ by simp [X]
    rw [hcomp, (hmp n).lintegral_comp (ENNReal.measurable_ofReal.indicator measurableSet_Iic),
      lintegral_indicator measurableSet_Iic]
  rw [hpref, hlast_int]

/-- If `cdf μ t = 0`, no restarted trial finishes within time `t` almost surely, so
`expectedRestartedRuntime μ t = ⊤`. -/
theorem expectedRestartedRuntime_eq_top_of_cdf_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (hcdf : cdf μ t = 0) :
    expectedRestartedRuntime μ t = ⊤ := by
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hIic : μ (Iic t) = 0 := by
    rw [← ofReal_cdf, hcdf, ENNReal.ofReal_zero]
  have hUnion : μInf (⋃ n : ℕ, firstSuccessEvent t n) = 0 := by
    rw [measure_iUnion (pairwise_disjoint_firstSuccessEvent t) (measurableSet_firstSuccessEvent t)]
    simp [μInf, infinitePi_firstSuccessEvent, hIic]
  have hae : ∀ᵐ ω ∂μInf, restartedRuntime t ω = ⊤ := by
    have hcompl : ∀ᵐ ω ∂μInf, ω ∉ ⋃ n : ℕ, firstSuccessEvent t n := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using hUnion
    filter_upwards [hcompl] with ω hω
    rw [iUnion_firstSuccessEvent] at hω
    apply restartedRuntime_eq_top_of_forall_gt
    intro n
    by_contra hle
    exact hω ⟨n, not_lt.mp hle⟩
  rw [expectedRestartedRuntime_eq_lintegral, lintegral_congr_ae hae, lintegral_const]
  simp [measure_univ]

/-- **Renewal expectation of the restarted process**: for any probability measure `μ` on `ℝ`
and cutoff `t > 0` with `0 < cdf μ t`,
`E[X_t] = ((1 - F(t)) * t + ∫⁻_{x ≤ t} x dμ) / F(t)`. -/
theorem expectedRestartedRuntime_eq_div_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (hcdf : 0 < cdf μ t) :
    expectedRestartedRuntime μ t =
      (ENNReal.ofReal ((1 - cdf μ t) * t) + ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ) /
        ENNReal.ofReal (cdf μ t) := by
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  set p : ℝ≥0∞ := μ (Iic t)
  set q : ℝ≥0∞ := μ (Ioi t)
  have hp_eq : p = ENNReal.ofReal (cdf μ t) := (ofReal_cdf μ t).symm
  have hp_pos : 0 < p := hp_eq ▸ ENNReal.ofReal_pos.mpr hcdf
  have hp_ne_top : p ≠ ⊤ := measure_ne_top μ _
  have hpq : p + q = 1 := by
    have hq_compl : q = μ (Iic t)ᶜ := by rw [compl_Iic]
    rw [hq_compl, measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hq_eq : q = ENNReal.ofReal (1 - cdf μ t) := by
    have h1 : q = 1 - p := (ENNReal.sub_eq_of_eq_add hp_ne_top (add_comm p q ▸ hpq).symm).symm
    rw [h1, hp_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (cdf_nonneg μ t)]
  have h1subq : 1 - q = p := by
    have hq_ne_top : q ≠ ⊤ := measure_ne_top μ _
    exact ENNReal.sub_eq_of_eq_add hq_ne_top hpq.symm
  have hUnion : μInf (⋃ n : ℕ, firstSuccessEvent t n) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_firstSuccessEvent t) (measurableSet_firstSuccessEvent t)]
    simp_rw [μInf, infinitePi_firstSuccessEvent]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, h1subq,
      ENNReal.inv_mul_cancel hp_pos.ne' hp_ne_top]
  have hcompl_zero : μInf (⋃ n : ℕ, firstSuccessEvent t n)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion (measurableSet_firstSuccessEvent t))
      (measure_ne_top μInf _), hUnion, measure_univ, tsub_self]
  have hsplit : expectedRestartedRuntime μ t =
      ∫⁻ ω in ⋃ n : ℕ, firstSuccessEvent t n, restartedRuntime t ω ∂μInf := by
    rw [expectedRestartedRuntime_eq_lintegral,
      ← lintegral_add_compl _ (MeasurableSet.iUnion (measurableSet_firstSuccessEvent t)),
      setLIntegral_measure_zero _ _ hcompl_zero, add_zero]
  rw [hsplit, lintegral_iUnion (measurableSet_firstSuccessEvent t)
    (pairwise_disjoint_firstSuccessEvent t)]
  have hterm : ∀ n : ℕ,
      ∫⁻ ω in firstSuccessEvent t n, restartedRuntime t ω ∂μInf =
        ((n : ℝ≥0∞) * q ^ n) * (ENNReal.ofReal t * p) +
        q ^ n * ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ := by
    intro n
    have hcongr : Set.EqOn (restartedRuntime t)
        (fun ω ↦ (n : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω n))
        (firstSuccessEvent t n) :=
      fun _ hω ↦ restartedRuntime_eq_of_mem_firstSuccessEvent hω
    rw [setLIntegral_congr_fun (measurableSet_firstSuccessEvent t n) hcongr,
      lintegral_add_left measurable_const, setLIntegral_const,
      infinitePi_firstSuccessEvent μ t n, lintegral_firstSuccessEvent_eval μ t n]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
    tsum_nat_mul_pow_ennreal, ENNReal.tsum_geometric, h1subq]
  have hfirst : q * p⁻¹ * p⁻¹ * (ENNReal.ofReal t * p) =
      ENNReal.ofReal ((1 - cdf μ t) * t) / p := by
    rw [hq_eq, ENNReal.ofReal_mul (sub_nonneg.mpr (cdf_le_one μ t)), div_eq_mul_inv]
    calc
      ENNReal.ofReal (1 - cdf μ t) * p⁻¹ * p⁻¹ * (ENNReal.ofReal t * p)
          = ENNReal.ofReal (1 - cdf μ t) * ENNReal.ofReal t * p⁻¹ * (p⁻¹ * p) := by ring
      _ = ENNReal.ofReal (1 - cdf μ t) * ENNReal.ofReal t * p⁻¹ * 1 := by
          rw [ENNReal.inv_mul_cancel hp_pos.ne' hp_ne_top]
      _ = ENNReal.ofReal (1 - cdf μ t) * ENNReal.ofReal t * p⁻¹ := mul_one _
  have hsecond : p⁻¹ * ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ =
      (∫⁻ x in Iic t, ENNReal.ofReal x ∂μ) / p := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hfirst, hsecond, ← ENNReal.add_div, hp_eq]

/-- Layer-cake / truncated-expectation rewrite of the numerator in
`expectedRestartedRuntime_eq_div_cdf`:
`ENNReal.ofReal ((1 - cdf μ t) * t) + ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ` equals
`∫⁻ x, ENNReal.ofReal (min x t) ∂μ`. -/
theorem lintegral_min_eq_add_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x t) ∂μ =
      ENNReal.ofReal ((1 - cdf μ t) * t) + ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ := by
  have hpart : (∫⁻ x, ENNReal.ofReal (min x t) ∂μ) =
      (∫⁻ x in Iic t, ENNReal.ofReal (min x t) ∂μ) +
        ∫⁻ x in (Iic t)ᶜ, ENNReal.ofReal (min x t) ∂μ :=
    (lintegral_add_compl _ measurableSet_Iic).symm
  rw [hpart, compl_Iic]
  have hle : ∫⁻ x in Iic t, ENNReal.ofReal (min x t) ∂μ =
      ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ :=
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [min_eq_left hx]
  have hgt : ∫⁻ x in Ioi t, ENNReal.ofReal (min x t) ∂μ =
      ENNReal.ofReal ((1 - cdf μ t) * t) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by rw [min_eq_right (le_of_lt hx)]),
      setLIntegral_const, ENNReal.ofReal_mul (sub_nonneg.mpr (cdf_le_one μ t)), mul_comm]
    congr 1
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ,
      ← ofReal_cdf, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (cdf_nonneg μ t)]
  rw [hle, hgt, add_comm]

/-! ### Quantile Integral Identity and Theorem `` (Lorenz 2018) -/

/-- For a positive probability measure `μ` (`∀ᵐ x ∂μ, 0 < x`), every interior quantile is
strictly positive. -/
theorem quantile_pos_of_ae_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < μ.quantile p := by
  by_contra hle
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_ae_lt μ hpos
  have hp_le : p ≤ cdf μ 0 := (Measure.quantile_le_iff μ hp0 hp1).mp (not_lt.mp hle)
  linarith

/-- The quantile function is integrable on `(0, p]` for every `p ∈ (0, 1)`. -/
theorem integrableOn_quantile_Ioo_of_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn μ.quantile (Ioo 0 p) volume := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    (Measure.measurable_quantile μ).aestronglyMeasurable (μ.quantile p) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu1 : u < 1 := hu.2.trans hp1
  have h0 : 0 ≤ μ.quantile u := ordConnected_Ici.quantile_mem hnn hu.1 hu1
  have hle : μ.quantile u ≤ μ.quantile p :=
    Measure.monotoneOn_quantile μ ⟨hu.1, hu1⟩ ⟨hp0, hp1⟩ hu.2.le
  rw [Real.norm_of_nonneg h0]
  exact hle

/-- The quantile function is interval integrable on `0..p` for every `p ∈ (0, 1)`. -/
theorem intervalIntegrable_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntervalIntegrable μ.quantile volume 0 p := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hp0.le]
  exact integrableOn_quantile_Ioo_of_lt_one hpos hp0 hp1

/-- Helper: almost everywhere equality `Ioo 0 b =ᵐ Ioo 0 a ∪ Ioo a b` for `0 < a ≤ b`. -/
private lemma ae_eq_Ioo_union_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Ioo (0 : ℝ) b : Set ℝ) =ᵐ[volume] Ioo 0 a ∪ Ioo a b := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : Ioo (0 : ℝ) b \ (Ioo 0 a ∪ Ioo a b) ⊆ {a} := by
      intro u ⟨⟨hu0, hub⟩, hnot⟩
      simp only [mem_union, mem_Ioo, not_or] at hnot
      have h1 : a ≤ u := by
        by_contra hlt
        exact hnot.1 ⟨hu0, not_le.mp hlt⟩
      have h2 : u ≤ a := by
        by_contra hlt
        exact hnot.2 ⟨not_le.mp hlt, hub⟩
      exact le_antisymm h2 h1
    exact measure_mono_null hsub (measure_singleton a)
  · have hsub : (Ioo (0 : ℝ) a ∪ Ioo a b) ⊆ Ioo 0 b := by
      rintro u (⟨hu0, hua⟩ | ⟨hau, hub⟩)
      · exact ⟨hu0, hua.trans_le hab⟩
      · exact ⟨ha.trans hau, hub⟩
    rw [sdiff_eq_empty.mpr hsub]
    simp

/-- **Key quantile-cutoff identity** (valid even with atoms or plateaus): for any positive
probability measure `μ` and any `p ∈ (0, 1)` with `t = μ.quantile p` and `q = cdf μ t`,
`(1 - p) * t + ∫ u in 0..p, Q(u) = (1 - q) * t + ∫ x in Iic t, x ∂μ`. -/
theorem quantile_restart_numerator_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * μ.quantile p + ∫ u in (0 : ℝ)..p, μ.quantile u =
      (1 - cdf μ (μ.quantile p)) * μ.quantile p + ∫ x in Iic (μ.quantile p), x ∂μ := by
  set t : ℝ := μ.quantile p
  set q : ℝ := cdf μ t
  have hpq : p ≤ q := Measure.le_cdf_quantile μ hp1
  have hq1 : q ≤ 1 := cdf_le_one μ t
  have hq_pos : 0 < q := hp0.trans_le hpq
  have hq_int_Iic : ∫ x in Iic t, x ∂μ = ∫ u in Ioo 0 q, μ.quantile u := by
    have hmp := Measure.measurePreserving_quantile μ
    have hae_pre : (μ.quantile ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) q := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : (μ.quantile ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1) \ Ioo (0 : ℝ) q ⊆ {q} := by
          intro u ⟨⟨hu, hu0, hu1⟩, hnot⟩
          have hle : u ≤ q := (Measure.quantile_le_iff μ hu0 hu1).mp hu
          by_contra hne
          exact hnot ⟨hu0, lt_of_le_of_ne hle hne⟩
        exact measure_mono_null hsub (measure_singleton q)
      · have hsub : Ioo (0 : ℝ) q ⊆ μ.quantile ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 := by
          intro u ⟨hu0, huq⟩
          have hu1 : u < 1 := huq.trans_le hq1
          exact ⟨(Measure.quantile_le_iff μ hu0 hu1).mpr huq.le, hu0, hu1⟩
        rw [sdiff_eq_empty.mpr hsub]
        simp
    have hrestrict : (volume.restrict (Ioo (0 : ℝ) 1)).restrict (μ.quantile ⁻¹' Iic t) =
        volume.restrict (Ioo (0 : ℝ) q) := by
      rw [Measure.restrict_restrict (Measure.measurable_quantile μ measurableSet_Iic)]
      exact Measure.restrict_congr_set hae_pre
    calc
      ∫ x in Iic t, x ∂μ
          = ∫ x in Iic t, x ∂((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) := by
            rw [hmp.map_eq]
      _ = ∫ u in μ.quantile ⁻¹' Iic t, μ.quantile u ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
            rw [setIntegral_map measurableSet_Iic (by fun_prop)
              (Measure.measurable_quantile μ).aemeasurable]
      _ = ∫ u in Ioo 0 q, μ.quantile u := by
            rw [hrestrict]
  have hconst_pq : ∀ u ∈ Ioo p q, μ.quantile u = t := by
    intro u hu
    have hu0 : 0 < u := hp0.trans hu.1
    have hu1 : u < 1 := hu.2.trans_le hq1
    refine le_antisymm ((Measure.quantile_le_iff μ hu0 hu1).mpr hu.2.le) ?_
    exact Measure.monotoneOn_quantile μ ⟨hp0, hp1⟩ ⟨hu0, hu1⟩ hu.1.le
  have hint_pq : IntegrableOn μ.quantile (Ioo p q) volume := by
    refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun u hu ↦ (hconst_pq u hu).symm) measurableSet_Ioo
  have hval_pq : ∫ u in Ioo p q, μ.quantile u = (q - p) * t := by
    rw [setIntegral_congr_fun measurableSet_Ioo hconst_pq, setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq), smul_eq_mul]
  have hint_0p : IntegrableOn μ.quantile (Ioo 0 p) volume :=
    integrableOn_quantile_Ioo_of_lt_one hpos hp0 hp1
  have hdisj : Disjoint (Ioo (0 : ℝ) p) (Ioo p q) :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ lt_irrefl u (h1.2.trans h2.1)
  have hsplit : ∫ u in Ioo 0 q, μ.quantile u =
      (∫ u in Ioo 0 p, μ.quantile u) + ∫ u in Ioo p q, μ.quantile u := by
    rw [setIntegral_congr_set (ae_eq_Ioo_union_Ioo hp0 hpq),
      setIntegral_union hdisj measurableSet_Ioo hint_0p hint_pq]
  have hinterval : ∫ u in (0 : ℝ)..p, μ.quantile u = ∫ u in Ioo 0 p, μ.quantile u := by
    rw [intervalIntegral.integral_of_le hp0.le, integral_Ioc_eq_integral_Ioo]
  rw [hq_int_Iic, hsplit, hval_pq, hinterval]
  ring

/-- Equality between Bochner and Lebesgue integrals of `x` on `Iic t` for a positive law. -/
private lemma ofReal_setIntegral_Iic_eq_lintegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {t : ℝ} :
    ENNReal.ofReal (∫ x in Iic t, x ∂μ) = ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ := by
  have hint : IntegrableOn (fun x : ℝ ↦ x) (Iic t) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _) aestronglyMeasurable_id t ?_
    filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem measurableSet_Iic] with x hx hxt
    rw [Real.norm_of_nonneg hx.le]
    exact hxt
  exact ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_of_ae hpos).mono fun _ hx ↦ hx.le)

/-- **Theorem `` (Lorenz 2018, `main.tex:965-972`, measure-level)**:
for every positive probability distribution `μ` on `ℝ`, restarts are useful if and only if
there exists a quantile `p ∈ (0, 1)` such that `R(p, μ) < p`. Holds uniformly for both finite
and infinite `expectedRuntime μ`. -/
theorem restartsUseful_iff_exists_restartRatio_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) :
    RestartsUseful μ ↔ ∃ p ∈ Ioo (0 : ℝ) 1, restartRatio μ p < ENNReal.ofReal p := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
  rw [restartsUseful_iff]
  by_cases hinf : expectedRuntime μ = ⊤
  · constructor
    · intro _
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [restartRatio_eq_zero_of_expectedRuntime_eq_top hinf]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · intro _
      have h1 : ∀ᶠ t in atTop, (1 / 2 : ℝ) < cdf μ t :=
        (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num))
      obtain ⟨t, htcdf, ht0⟩ := (h1.and (eventually_gt_atTop (0 : ℝ))).exists
      have hcdf_pos : 0 < cdf μ t := by linarith
      refine ⟨t, ht0, ?_⟩
      rw [expectedRestartedRuntime_eq_div_cdf hcdf_pos, hinf]
      refine ENNReal.div_lt_top ?_ (ENNReal.ofReal_pos.mpr hcdf_pos).ne'
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
      rw [← ofReal_setIntegral_Iic_eq_lintegral hpos]
      exact ENNReal.ofReal_ne_top
  · have hint : Integrable id μ :=
      (expectedRuntime_lt_top_iff_integrable hnn).mp (lt_top_iff_ne_top.mpr hinf)
    have hEreal : 0 < ∫ x, x ∂μ := integral_id_pos_of_ae_pos hpos hint
    have hEeq : expectedRuntime μ = ENNReal.ofReal (∫ x, x ∂μ) :=
      expectedRuntime_eq_ofReal_integral hnn hint
    constructor
    · rintro ⟨t, ht, hlt⟩
      have hcdf_pos : 0 < cdf μ t := by
        by_contra hle
        have hzero : cdf μ t = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg μ t)
        rw [expectedRestartedRuntime_eq_top_of_cdf_eq_zero hzero] at hlt
        exact not_top_lt hlt
      have hcdf_lt_one : cdf μ t < 1 := by
        by_contra hge
        have hone : cdf μ t = 1 := le_antisymm (cdf_le_one μ t) (not_lt.mp hge)
        rw [expectedRestartedRuntime_eq_div_cdf hcdf_pos, hone, sub_self, zero_mul,
          ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_one, div_one] at hlt
        have hIic_univ : ∫⁻ x in Iic t, ENNReal.ofReal x ∂μ = expectedRuntime μ := by
          have hcompl : μ (Iic t)ᶜ = 0 := by
            rw [measure_compl measurableSet_Iic (measure_ne_top μ _), ← ofReal_cdf, hone,
              measure_univ, ENNReal.ofReal_one, tsub_self]
          rw [expectedRuntime_eq_lintegral]
          symm
          rw [← lintegral_add_compl _ measurableSet_Iic,
            setLIntegral_measure_zero _ _ hcompl, add_zero]
        rw [hIic_univ] at hlt
        exact lt_irrefl _ hlt
      set p : ℝ := cdf μ t
      have hp0 : 0 < p := hcdf_pos
      have hp1 : p < 1 := hcdf_lt_one
      refine ⟨p, ⟨hp0, hp1⟩, ?_⟩
      have hqt_le : μ.quantile p ≤ t := (Measure.quantile_le_iff μ hp0 hp1).mpr le_rfl
      have hcdf_qt : cdf μ (μ.quantile p) = p :=
        le_antisymm (monotone_cdf μ hqt_le) (Measure.le_cdf_quantile μ hp1)
      have hIoc_zero : μ (Ioc (μ.quantile p) t) = 0 := by
        have hr : μ.real (Ioc (μ.quantile p) t) = 0 := by
          rw [Measure.measureReal_Ioc_eq_cdf_sub μ hqt_le, hcdf_qt, sub_self]
        rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at hr
      have hIic_eq : ∫ x in Iic (μ.quantile p), x ∂μ = ∫ x in Iic t, x ∂μ := by
        have hpart : Iic t = Iic (μ.quantile p) ∪ Ioc (μ.quantile p) t :=
          (Iic_union_Ioc_eq_Iic hqt_le).symm
        have hdisj : Disjoint (Iic (μ.quantile p)) (Ioc (μ.quantile p) t) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
        have hint_x : Integrable (fun x : ℝ ↦ x) μ := hint
        rw [hpart,
          setIntegral_union hdisj measurableSet_Ioc hint_x.integrableOn hint_x.integrableOn,
          setIntegral_measure_zero _ hIoc_zero, add_zero]
      have hnum_le :
          (1 - p) * μ.quantile p + ∫ u in (0 : ℝ)..p, μ.quantile u ≤
            (1 - p) * t + ∫ x in Iic t, x ∂μ := by
        rw [quantile_restart_numerator_eq hpos hp0 hp1, hcdf_qt, hIic_eq]
        linarith [mul_le_mul_of_nonneg_left hqt_le (sub_nonneg.mpr hp1.le)]
      have hIic_nn : 0 ≤ ∫ x in Iic t, x ∂μ :=
        integral_nonneg_of_ae ((ae_restrict_of_ae hpos).mono fun _ hx ↦ hx.le)
      have hstrict : (1 - p) * t + ∫ x in Iic t, x ∂μ < p * ∫ x, x ∂μ := by
        rw [expectedRestartedRuntime_eq_div_cdf hp0,
          ← ofReal_setIntegral_Iic_eq_lintegral hpos, hEeq,
          ← ENNReal.ofReal_add (mul_nonneg (by linarith) ht.le) hIic_nn,
          ← ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_lt_ofReal_iff hEreal,
          div_lt_iff₀ hp0] at hlt
        linarith
      rw [restartRatio_eq_ofReal_restartRatioReal hpos hint hp0 hp1,
        ENNReal.ofReal_lt_ofReal_iff hp0, restartRatioReal_eq, ← mul_div_assoc, ← add_div,
        div_lt_iff₀ hEreal]
      linarith
    · rintro ⟨p, ⟨hp0, hp1⟩, hlt⟩
      rw [restartRatio_eq_ofReal_restartRatioReal hpos hint hp0 hp1,
        ENNReal.ofReal_lt_ofReal_iff hp0, restartRatioReal_eq, ← mul_div_assoc, ← add_div,
        div_lt_iff₀ hEreal] at hlt
      set t : ℝ := μ.quantile p
      set q : ℝ := cdf μ t
      have ht_pos : 0 < t := quantile_pos_of_ae_pos hpos hp0 hp1
      have hpq : p ≤ q := Measure.le_cdf_quantile μ hp1
      have hq_pos : 0 < q := hp0.trans_le hpq
      refine ⟨t, ht_pos, ?_⟩
      rw [expectedRestartedRuntime_eq_div_cdf hq_pos,
        ← ofReal_setIntegral_Iic_eq_lintegral hpos, hEeq]
      have hIic_nn : 0 ≤ ∫ x in Iic t, x ∂μ :=
        integral_nonneg_of_ae ((ae_restrict_of_ae hpos).mono fun _ hx ↦ hx.le)
      rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (cdf_le_one μ t)) ht_pos.le) hIic_nn,
        ← ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_lt_ofReal_iff hEreal,
        div_lt_iff₀ hq_pos, ← quantile_restart_numerator_eq hpos hp0 hp1]
      have hpE_le : p * ∫ x, x ∂μ ≤ q * ∫ x, x ∂μ := mul_le_mul_of_nonneg_right hpq hEreal.le
      linarith

/-- **Theorem `` (random-variable form, `main.tex:965-972`)**:
for any positive real-valued random variable `X : Ω → ℝ`, restarts are useful if and only if
there exists `p ∈ (0, 1)` with `restartRatio (P.map X) p < ENNReal.ofReal p`. -/
theorem restartsUsefulRV_iff_exists_restartRatio_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    RestartsUsefulRV P X ↔
      ∃ p ∈ Ioo (0 : ℝ) 1, restartRatio (P.map X) p < ENNReal.ofReal p := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [restartsUsefulRV_iff]
  exact restartsUseful_iff_exists_restartRatio_lt (ae_pos_map_of_ae_pos hX hpos)

/-- **Theorem `` (finite-expectation `ℝ`-valued form, `main.tex:965-972`)**:
for any positive probability law `μ` with finite expectation `E[X] < ∞`, restarts are useful
if and only if there exists `p ∈ (0, 1)` such that `restartRatioReal μ p < p`. -/
theorem restartsUseful_iff_exists_restartRatioReal_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) :
    RestartsUseful μ ↔ ∃ p ∈ Ioo (0 : ℝ) 1, restartRatioReal μ p < p := by
  rw [restartsUseful_iff_exists_restartRatio_lt hpos]
  constructor <;> rintro ⟨p, hp, hlt⟩
  · refine ⟨p, hp, ?_⟩
    rwa [restartRatio_eq_ofReal_restartRatioReal hpos hint hp.1 hp.2,
      ENNReal.ofReal_lt_ofReal_iff hp.1] at hlt
  · refine ⟨p, hp, ?_⟩
    rwa [restartRatio_eq_ofReal_restartRatioReal hpos hint hp.1 hp.2,
      ENNReal.ofReal_lt_ofReal_iff hp.1]

/-! ### Derivative of the Quantile Function (Equation ``) -/

/-- Continuity of `μ.quantile` at `p ∈ (0, 1)` whenever `cdf μ` has positive derivative at
`μ.quantile p`. -/
theorem continuousAt_quantile_of_hasDerivAt_cdf_pos {μ : Measure ℝ}
    {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcont : Continuous (cdf μ))
    (hd : HasDerivAt (cdf μ) d (μ.quantile p)) (hd_pos : 0 < d) :
    ContinuousAt μ.quantile p := by
  set x₀ : ℝ := μ.quantile p
  have hcdf_x₀ : cdf μ x₀ = p := Measure.cdf_quantile μ hcont hp0 hp1
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hslope_lt : ∀ᶠ x in 𝓝[<] x₀, cdf μ x < cdf μ x₀ := by
    have htend : Tendsto (fun x ↦ (cdf μ x - cdf μ x₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 d) :=
      hasDerivAt_iff_tendsto_slope.mp hd |>.congr (fun x ↦ by simp [slope_def_field])
    have hev : ∀ᶠ x in 𝓝[<] x₀, (0 : ℝ) < (cdf μ x - cdf μ x₀) / (x - x₀) :=
      (htend.mono_left (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_lt hx)).eventually
        (Ioi_mem_nhds hd_pos)
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hlt
    have hneg : x - x₀ < 0 := sub_neg.mpr hlt
    have hnum_neg : cdf μ x - cdf μ x₀ < 0 := by
      have hmul := mul_neg_of_pos_of_neg hx hneg
      rwa [div_mul_cancel₀ _ hneg.ne] at hmul
    linarith
  have hslope_gt : ∀ᶠ x in 𝓝[>] x₀, cdf μ x₀ < cdf μ x := by
    have htend : Tendsto (fun x ↦ (cdf μ x - cdf μ x₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 d) :=
      hasDerivAt_iff_tendsto_slope.mp hd |>.congr (fun x ↦ by simp [slope_def_field])
    have hev : ∀ᶠ x in 𝓝[>] x₀, (0 : ℝ) < (cdf μ x - cdf μ x₀) / (x - x₀) :=
      (htend.mono_left (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)).eventually
        (Ioi_mem_nhds hd_pos)
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hgt
    have hpos_sub : 0 < x - x₀ := sub_pos.mpr hgt
    have hnum_pos : 0 < cdf μ x - cdf μ x₀ := by
      have hmul := mul_pos hx hpos_sub
      rwa [div_mul_cancel₀ _ hpos_sub.ne'] at hmul
    linarith
  obtain ⟨a, ha_lt, ha_mem⟩ :=
    (hslope_lt.and (Ioo_mem_nhdsLT (sub_lt_self x₀ (half_pos hε)))).exists
  obtain ⟨b, hb_gt, hb_mem⟩ :=
    (hslope_gt.and (Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ (half_pos hε)))).exists
  rw [hcdf_x₀] at ha_lt hb_gt
  set δ : ℝ := min (min (p - cdf μ a) (cdf μ b - p)) (min p (1 - p))
  have hδ_pos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨hp0, by linarith⟩⟩
  refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
  rw [Real.dist_eq] at hq ⊢
  have hδ1 : δ ≤ p - cdf μ a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ cdf μ b - p := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ p := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 - p := (min_le_right _ _).trans (min_le_right _ _)
  have hq0 : 0 < q := by linarith [(abs_lt.mp hq).1]
  have hq1 : q < 1 := by linarith [(abs_lt.mp hq).2]
  have hqa : cdf μ a < q := by linarith [(abs_lt.mp hq).1]
  have hqb : q < cdf μ b := by linarith [(abs_lt.mp hq).2]
  have hlow : a < μ.quantile q := (Measure.lt_quantile_iff μ hq0 hq1).mpr hqa
  have hhigh : μ.quantile q ≤ b := (Measure.quantile_le_iff μ hq0 hq1).mpr hqb.le
  rw [abs_lt]
  constructor <;> linarith [ha_mem.1, hb_mem.2]

/-- **Equation `` (`main.tex:997`)**: for a distribution with real PDF `f`
that is continuous and strictly positive at `Q(p)` (`p ∈ (0, 1)`), the quantile function `Q` is
differentiable at `p` with derivative `Q'(p) = (f (Q p))⁻¹`. -/
theorem hasDerivAt_quantile_of_continuousAt_pdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : IsRealPDF μ f) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hcont : ContinuousAt f (μ.quantile p)) (hpos : 0 < f (μ.quantile p)) :
    HasDerivAt μ.quantile (f (μ.quantile p))⁻¹ p := by
  have hderiv : HasDerivAt (cdf μ) (f (μ.quantile p)) (μ.quantile p) :=
    hasDerivAt_cdf_of_eq_withDensity hf.eq_withDensity hf.integrable.aemeasurable
      (ae_of_all _ hf.nonneg) hcont
  have hqcont : ContinuousAt μ.quantile p :=
    continuousAt_quantile_of_hasDerivAt_cdf_pos hp0 hp1 hf.continuous_cdf hderiv hpos
  have hleft : ∀ᶠ q in 𝓝 p, cdf μ (μ.quantile q) = q := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq
    exact Measure.cdf_quantile μ hf.continuous_cdf hq.1 hq.2
  exact HasDerivAt.of_local_left_inverse hqcont hderiv hpos.ne' hleft

/-! ### Asymptotic Limit of `R(p, X)` (Lemma ``) -/

/-- For any probability measure `μ` with finite expectation `E[X] < ∞`, the integral
`∫ u in 0..p, Q(u)` converges to `E[X]` as `p → 1⁻`. -/
theorem tendsto_integral_quantile_at_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Tendsto (fun p : ℝ ↦ ∫ u in (0 : ℝ)..p, μ.quantile u) (𝓝[<] 1) (𝓝 (∫ x, x ∂μ)) := by
  have hq_int : IntegrableOn μ.quantile (Ioo 0 1) volume :=
    (Measure.integrableOn_quantile_iff μ).mpr hint
  have hq_eq : ∫ u in Ioo 0 1, μ.quantile u = ∫ x, x ∂μ :=
    Measure.setIntegral_quantile_eq_integral μ
  have hdom : Tendsto
      (fun p : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) p).indicator μ.quantile u)
      (𝓝[<] 1) (𝓝 (∫ u in Ioo (0 : ℝ) 1, μ.quantile u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖μ.quantile u‖)
      (Eventually.of_forall fun p ↦
        (Measure.measurable_quantile μ).aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ Ioo (0 : ℝ) p
        · rw [indicator_of_mem hu]
        · rw [indicator_of_notMem hu, norm_zero]; exact norm_nonneg _)
      hq_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hu.2] with p hp
    have hmem : u ∈ Ioo (0 : ℝ) p := ⟨hu.1, hp.1⟩
    exact (indicator_of_mem hmem μ.quantile).symm
  rw [hq_eq] at hdom
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  rw [setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, max_self, min_eq_right hp.2.le,
    intervalIntegral.integral_of_le hp.1.le, integral_Ioc_eq_integral_Ioo]

/-- For any positive probability measure `μ` with finite expectation `E[X] < ∞`,
`(1 - p) * Q(p) → 0` as `p → 1⁻` (by monotonicity of `Q` and `L¹`-tail vanishing:
`0 ≤ (1 - p) * Q(p) ≤ ∫ u in Ioo p 1, Q(u) → 0`). -/
theorem tendsto_one_sub_mul_quantile_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) :
    Tendsto (fun p : ℝ ↦ (1 - p) * μ.quantile p) (𝓝[<] 1) (𝓝 0) := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
  have hq_int : IntegrableOn μ.quantile (Ioo 0 1) volume :=
    (Measure.integrableOn_quantile_iff μ).mpr hint
  have htail : Tendsto (fun p : ℝ ↦ (∫ x, x ∂μ) - ∫ u in (0 : ℝ)..p, μ.quantile u)
      (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ x, x ∂μ)).sub
      (tendsto_integral_quantile_at_one hint)
    simpa only [sub_self] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    exact mul_nonneg (by linarith [hp.2]) (ordConnected_Ici.quantile_mem hnn hp.1 hp.2)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    have hsplit : ∫ x, x ∂μ =
        (∫ u in (0 : ℝ)..p, μ.quantile u) + ∫ u in Ioo p 1, μ.quantile u := by
      rw [← Measure.setIntegral_quantile_eq_integral μ,
        intervalIntegral.integral_of_le hp.1.le, integral_Ioc_eq_integral_Ioo]
      have hdisj : Disjoint (Ioo (0 : ℝ) p) (Ioo p 1) :=
        Set.disjoint_left.mpr fun u h1 h2 ↦ lt_irrefl u (h1.2.trans h2.1)
      rw [setIntegral_congr_set (ae_eq_Ioo_union_Ioo hp.1 hp.2.le),
        setIntegral_union hdisj measurableSet_Ioo
          (hq_int.mono_set (Ioo_subset_Ioo_right hp.2.le))
          (hq_int.mono_set (Ioo_subset_Ioo_left hp.1.le))]
    have hle : (1 - p) * μ.quantile p ≤ ∫ u in Ioo p 1, μ.quantile u := by
      have hconst : (1 - p) * μ.quantile p = ∫ _u in Ioo p 1, μ.quantile p := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), smul_eq_mul]
      rw [hconst]
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (hq_int.mono_set (Ioo_subset_Ioo_left hp.1.le)) measurableSet_Ioo fun u hu ↦ ?_
      exact Measure.monotoneOn_quantile μ hp ⟨hp.1.trans hu.1, hu.2⟩ hu.1.le
    linarith

/-- **Lemma `` (`main.tex:979-989`, measure-level)**:
for every positive probability measure `μ` on `ℝ` with finite expectation `E[X] < ∞`,
`lim_{p → 1⁻} R(p, μ) = 1`. This strictly generalizes the paper's statement by holding without
requiring a PDF or the existence of `lim_{t → ∞} t² f(t)`. -/
theorem tendsto_restartRatioReal_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) :
    Tendsto (restartRatioReal μ) (𝓝[<] 1) (𝓝 1) := by
  have hEpos : 0 < ∫ x, x ∂μ := integral_id_pos_of_ae_pos hpos hint
  have h1 : Tendsto (fun p : ℝ ↦ (1 - p) * (μ.quantile p / ∫ x, x ∂μ)) (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_one_sub_mul_quantile_zero hpos hint).div_const (∫ x, x ∂μ)
    simp only [zero_div] at h
    exact h.congr fun p ↦ by ring
  have h2 : Tendsto (fun p : ℝ ↦ (∫ u in (0 : ℝ)..p, μ.quantile u) / ∫ x, x ∂μ)
      (𝓝[<] 1) (𝓝 1) := by
    have h := (tendsto_integral_quantile_at_one hint).div_const (∫ x, x ∂μ)
    rwa [div_self hEpos.ne'] at h
  have hadd : Tendsto
      (fun p : ℝ ↦ (1 - p) * (μ.quantile p / ∫ x, x ∂μ) +
        (∫ u in (0 : ℝ)..p, μ.quantile u) / ∫ x, x ∂μ) (𝓝[<] 1) (𝓝 1) := by
    simpa only [zero_add] using h1.add h2
  exact hadd.congr fun p ↦ (restartRatioReal_eq μ p).symm

/-- **Lemma `` (random-variable form, `main.tex:979-989`)**:
for every positive real-valued random variable `X : Ω → ℝ` with finite expectation,
`lim_{p → 1⁻} R(p, X) = 1`. -/
theorem tendsto_restartRatioReal_one_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hint : Integrable X P) :
    Tendsto (restartRatioReal (P.map X)) (𝓝[<] 1) (𝓝 1) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hint' : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX).mpr hint
  exact tendsto_restartRatioReal_one (ae_pos_map_of_ae_pos hX hpos) hint'

/-- **Proof step from Lemma `` (`main.tex:1026-1031`)**:
if a positive law `μ` with PDF `f` has finite expectation and `lim_{t → ∞} t² f(t)` exists,
then necessarily `lim_{t → ∞} t² f(t) = 0`. -/
theorem tendsto_sq_mul_pdf_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : IsRealPDF μ f) (hint : Integrable id μ) {L : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ t ^ 2 * f t) atTop (𝓝 L)) :
    L = 0 := by
  have hL_nn : 0 ≤ L :=
    ge_of_tendsto hlim (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg t) (hf.nonneg t))
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
  have hxf_int : Integrable (fun x : ℝ ↦ x * f x) volume := by
    have h := (integrable_withDensity_ofReal_iff hf.integrable.aemeasurable
      (ae_of_all _ hf.nonneg)).mp (hf.eq_withDensity ▸ hint)
    exact h.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
  obtain ⟨T, hT_pos, hT_bound⟩ : ∃ T > 0, ∀ t ≥ T, L / 2 ≤ t ^ 2 * f t := by
    have hev : ∀ᶠ t in atTop, L / 2 < t ^ 2 * f t :=
      hlim.eventually (Ioi_mem_nhds (half_lt_self hL_pos))
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop (0 : ℝ)))
    exact ⟨T, (hT T le_rfl).2, fun t ht ↦ (hT t ht).1.le⟩
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (L / 2) * t⁻¹) (Ioi T) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (L / 2) * t⁻¹) (Ioi T) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : T < t) ↦ (hT_pos.trans ht).ne')
    refine Integrable.mono' (hxf_int.integrableOn (s := Ioi T))
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hT_pos.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (half_pos hL_pos).le (inv_nonneg.mpr ht_pos.le))]
    have hle : L / 2 ≤ t ^ 2 * f t := hT_bound t ht.le
    calc
      L / 2 * t⁻¹ ≤ (t ^ 2 * f t) * t⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr ht_pos.le)
      _ = t * f t := by field_simp [ht_pos.ne']
  have hinv_int' : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi T) volume := by
    have h : Integrable (fun t : ℝ ↦ (L / 2)⁻¹ * ((L / 2) * t⁻¹)) (volume.restrict (Ioi T)) :=
      hinv_int.const_mul (L / 2)⁻¹
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    field_simp [(half_pos hL_pos).ne']
  have hnot : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi T) volume := by
    rw [integrableOn_Ioi_rpow_iff hT_pos]
    norm_num
  exact hnot (hinv_int'.congr (ae_of_all _ fun t ↦ by dsimp only; rw [Real.rpow_neg_one]))

end Papers.arxiv_2107_00378
