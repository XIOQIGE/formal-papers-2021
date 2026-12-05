module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07191.IndependentBounds
public import Papers.arxiv_2105_07191.LocallyDependentMeanBounds
public import Mathlib.Probability.Distributions.Geometric

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli and Geometric Special Cases and CDO Tranche Pricing Application

This module formalizes Remarks 3.2 (`10:re11`, `10:ak12`, `10:lol`) and Section 4 (`10:sec4`,
`10:ak13`, `8:jjj`) of Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*,
including the repaired CDO call-expectation scaling identity (`8:jjj`), a counterexample to its
literal statement, the combined Section 4 independent-default and locally dependent CDO pricing
bounds, and joint non-vacuity witnesses on concrete product probability spaces.

## Main definitions

* `Papers.arxiv_2105_07191.cdoPercentageLoss`: CDO percentage cumulative loss
  `L(T) = ((1 - R) / N) ∑_{i=1}^N ξ_i`.

## Main results

* `Papers.arxiv_2105_07191.uniform_bound_independent_bernoulli`,
  `Papers.arxiv_2105_07191.bernoulli_variance_le_mean`,
  `Papers.arxiv_2105_07191.bernoulli_variance_lt_mean`,
  `Papers.arxiv_2105_07191.uniform_bound_independent_geometric_mean`,
  `Papers.arxiv_2105_07191.uniform_bound_independent_geometric_mean_var`, and
  `Papers.arxiv_2105_07191.uniform_bound_independent_geometric_eq_zero`: Remarks 3.2(ii)–(iii).
* `Papers.arxiv_2105_07191.cdo_callExpectation_eq`,
  `Papers.arxiv_2105_07191.cdo_literal_jjj_false`,
  `Papers.arxiv_2105_07191.cdo_nb_call_error_le_of_steinOp`,
  `Papers.arxiv_2105_07191.cdo_nb_call_error_le_independent`, and
  `Papers.arxiv_2105_07191.cdo_nb_call_error_le_locallyDependent`: Section 4 CDO pricing bounds
  and counterexample to literal `(8:jjj)`.
* `Papers.arxiv_2105_07191.uniform_bound_independent_geometric_mean_var_nonvacuous`,
  `Papers.arxiv_2105_07191.cdo_nb_call_error_le_independent_nonvacuous`, and
  `Papers.arxiv_2105_07191.cdo_nb_call_error_le_locallyDependent_nonvacuous`: joint non-vacuity
  witnesses on concrete product probability spaces.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 3
  (Remarks 3.2) and Section 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

/-! ### Private integrability and moment helpers -/

private lemma integrable_natCast_pow_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (d : ℕ) (hd : d ≤ 3) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ d) P := by
  refine (hX3.add (integrable_const (1 : ℝ))).mono'
    (aestronglyMeasurable_of_discrete hXm fun n ↦ (n : ℝ) ^ d)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) d)]
  have hx : (0 : ℝ) ≤ (X ω : ℝ) := Nat.cast_nonneg _
  dsimp only [Pi.add_apply]
  interval_cases d
  · simp
  · simp only [pow_one]; nlinarith [sq_nonneg ((X ω : ℝ) - 1)]
  · nlinarith [sq_nonneg ((X ω : ℝ) - 1)]
  · linarith

private lemma summable_probReal_mul_natCast_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (d : ℕ) (hd : d ≤ 3) :
    Summable (fun k : ℕ ↦ P.real {ω | X ω = k} * (k : ℝ) ^ d) := by
  have hf_map : Integrable (fun k : ℕ ↦ (k : ℝ) ^ d) (P.map X) :=
    (integrable_map_measure (Measurable.aestronglyMeasurable measurable_from_top)
      hXm.aemeasurable).mpr (integrable_natCast_pow_of_cube hXm hX3 d hd)
  rw [← Measure.sum_smul_dirac (P.map X)] at hf_map
  refine hf_map.summable_of_dirac.congr fun k ↦ ?_
  have hset : (P.map X).real {k} = P.real {ω | X ω = k} := by
    simp [Measure.real, Measure.map_apply hXm (measurableSet_singleton k), Set.preimage]
  rw [← hset, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) d), Measure.real]

private lemma integral_comp_natCast_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hXm : Measurable X) {f : ℕ → ℝ}
    (hf : Integrable (fun ω ↦ f (X ω)) P) :
    ∫ ω, f (X ω) ∂P = ∑' k : ℕ, P.real {ω | X ω = k} * f k := by
  have hf_map : Integrable f (P.map X) :=
    (integrable_map_measure (Measurable.aestronglyMeasurable measurable_from_top)
      hXm.aemeasurable).mpr hf
  rw [← integral_map hXm.aemeasurable (Measurable.aestronglyMeasurable measurable_from_top),
    integral_countable hf_map]
  refine tsum_congr fun k ↦ ?_
  have hset : (P.map X).real {k} = P.real {ω | X ω = k} := by
    simp [Measure.real, Measure.map_apply hXm (measurableSet_singleton k), Set.preimage]
  rw [smul_eq_mul, hset]

private lemma bpDeltaMax_le_of_le {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {J : Finset ι} (ζ : ι → Ω → ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i ∈ J, bpDelta P (ζ i) ≤ c) :
    bpDeltaMax P J ζ ≤ c := by
  rw [bpDeltaMax_def, Finset.fold_max_le]; exact ⟨hc0, hc⟩

/-! ### Remarks 3.2: Independent Bernoulli and geometric special cases -/

/-- **Remark 3.2(ii) (`10:ak12`)**: Uniform negative binomial approximation bound for a sum of
independent Bernoulli random variables `ζ_i ∈ {0, 1}` with `p_i = ℙ(ζ_i = 1)`, `q_i = 1 - p_i`,
under `r(1 - p) = p ∑_{i ∈ J} p_i`. -/
theorem uniform_bound_independent_bernoulli {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hbern : ∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1)
    (h_mean : r * (1 - p) = p * ∑ i ∈ J, P.real {ω | ζ i ω = 1})
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
        ∑ i ∈ J, P.real {ω | ζ i ω = 1} * (1 - p * (1 - P.real {ω | ζ i ω = 1})) := by
  have h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P := fun i hi ↦
    (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_of_discrete (h_meas i hi) fun n ↦ (n : ℝ) ^ 3)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        rcases hbern i hi ω with h0 | h1 <;> simp [*])
  have h_single (i : ι) (hi : i ∈ J) :
      (∫ ω, (ζ i ω : ℝ) ∂P) = P.real {ω | ζ i ω = 1} := by
    have hfun : (fun ω ↦ (ζ i ω : ℝ)) = {ω | ζ i ω = 1}.indicator 1 := by
      funext ω; rcases hbern i hi ω with h0 | h1 <;> simp [*]
    rw [hfun]
    exact integral_indicator_one (h_meas i hi (measurableSet_singleton 1))
  have h_mean' : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P := by
    have hp_ne : p ≠ 0 := hp0.ne'
    have hsum : (∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P) = ∑ i ∈ J, P.real {ω | ζ i ω = 1} := by
      have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) := by
        funext ω; simp
      rw [hfun, MeasureTheory.integral_finsetSum J fun i hi ↦
        integrable_natCast_of_cube (h_meas i hi) (h_int3 i hi)]
      exact Finset.sum_congr rfl h_single
    rw [h_mean, hsum]; field_simp
  have h_fac_eq :
      indepMeanFactor P J ζ p =
        ∑ i ∈ J, P.real {ω | ζ i ω = 1} * (1 - p * (1 - P.real {ω | ζ i ω = 1})) := by
    rw [indepMeanFactor_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hzero (m : ℕ) (hm : 2 ≤ m) : P.real {ω | ζ i ω = m} = 0 := by
      have hemp : {ω | ζ i ω = m} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rcases hbern i hi ω with h0 | h1 <;> omega
      simp [hemp]
    have hsum_single :
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
          |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 1 : ℕ) : ℝ)) *
              P.real {ω | ζ i ω = k + 1} -
            ((k + 2 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 2}|) =
        ((0 + 1 : ℕ) : ℝ) *
          |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((0 + 1 : ℕ) : ℝ)) *
              P.real {ω | ζ i ω = 0 + 1} -
            ((0 + 2 : ℕ) : ℝ) * P.real {ω | ζ i ω = 0 + 2}| :=
      tsum_eq_single 0 fun k hk ↦ by
        simp [hzero (k + 1) (by omega), hzero (k + 2) (by omega)]
    rw [hsum_single, h_single i hi, hzero 2 le_rfl]
    simp only [zero_add, Nat.cast_one, one_mul, mul_one, mul_zero, sub_zero]
    have hpos_br : 0 ≤ (p * P.real {ω | ζ i ω = 1} + (1 - p)) * P.real {ω | ζ i ω = 1} :=
      mul_nonneg (by nlinarith [measureReal_nonneg (μ := P) (s := {ω | ζ i ω = 1})])
        measureReal_nonneg
    rw [abs_of_nonneg hpos_br]; ring
  rw [← h_fac_eq]
  exact uniform_bound_independent_mean hr hp0 hp1 h_indep h_meas h_int3 h_mean' z hz

private lemma bernoulli_sum_var_and_mean {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun ζ P) (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hbern : ∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1) :
    ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P =
        ∑ i ∈ J, (P.real {ω | ζ i ω = 1} - P.real {ω | ζ i ω = 1} ^ 2) ∧
      ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P = ∑ i ∈ J, P.real {ω | ζ i ω = 1} := by
  have hmLp (i : ι) (hi : i ∈ J) : MemLp (fun ω ↦ (ζ i ω : ℝ)) 2 P :=
    MemLp.of_bound (aestronglyMeasurable_of_discrete (h_meas i hi) Nat.cast) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        rcases hbern i hi ω with h0 | h1 <;> simp [*])
  have hsingle (i : ι) (hi : i ∈ J) : (∫ ω, (ζ i ω : ℝ) ∂P) = P.real {ω | ζ i ω = 1} := by
    have hfun : (fun ω ↦ (ζ i ω : ℝ)) = {ω | ζ i ω = 1}.indicator 1 := by
      funext ω; rcases hbern i hi ω with h0 | h1 <;> simp [*]
    rw [hfun]; exact integral_indicator_one (h_meas i hi (measurableSet_singleton 1))
  have hsq (i : ι) (hi : i ∈ J) : (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) = P.real {ω | ζ i ω = 1} := by
    have hfun : (fun ω ↦ (ζ i ω : ℝ) ^ 2) = fun ω ↦ (ζ i ω : ℝ) := by
      funext ω; rcases hbern i hi ω with h0 | h1 <;> simp [*]
    rw [hfun, hsingle i hi]
  have hpair : Set.Pairwise (J : Set ι) fun i j ↦
      (fun ω ↦ (ζ i ω : ℝ)) ⟂ᵢ[P] (fun ω ↦ (ζ j ω : ℝ)) := fun i _ j _ hij ↦
    (h_indep.indepFun hij).comp Measurable.of_discrete Measurable.of_discrete
  have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = ∑ i ∈ J, fun ω ↦ (ζ i ω : ℝ) := by
    funext ω; simp [indepTotalSum_apply]
  refine ⟨?_, ?_⟩
  · rw [hfun, ProbabilityTheory.IndepFun.variance_sum hmLp hpair]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ProbabilityTheory.variance_eq_sub (hmLp i hi)]
    change (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 = _
    rw [hsq i hi, hsingle i hi]
  · rw [show (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) from
      funext fun ω ↦ by simp [indepTotalSum_apply],
      MeasureTheory.integral_finsetSum J fun i hi ↦ (hmLp i hi).integrable one_le_two]
    exact Finset.sum_congr rfl hsingle

/-- **Remark 3.2(ii), variance bound for independent Bernoulli sums**: For any finite sum
`V_2 = ∑_{i ∈ J} ζ_i` of independent Bernoulli indicators `ζ_i ∈ {0, 1}`,
`Var(V_2) ≤ 𝔼[V_2]`. -/
theorem bernoulli_variance_le_mean {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun ζ P) (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hbern : ∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1) :
    ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P ≤
      ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P := by
  obtain ⟨hvar, hmean⟩ := bernoulli_sum_var_and_mean h_indep h_meas hbern
  rw [hvar, hmean]
  exact Finset.sum_le_sum fun i _ ↦ sub_le_self _ (sq_nonneg _)

/-- **Remark 3.2(ii), strict variance vs. mean inequality for independent Bernoulli sums**: When at
least one independent Bernoulli indicator `ζ_i ∈ {0, 1}` satisfies `ℙ(ζ_i = 1) > 0`,
`Var(V_2) < 𝔼[V_2]`, so `N_{r,p}` cannot match both mean and variance of `V_2`. -/
theorem bernoulli_variance_lt_mean {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun ζ P) (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hbern : ∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1)
    (h_pos : ∃ i ∈ J, 0 < P.real {ω | ζ i ω = 1}) :
    ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P <
      ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P := by
  obtain ⟨hvar, hmean⟩ := bernoulli_sum_var_and_mean h_indep h_meas hbern
  obtain ⟨i₀, hi₀, hpi₀⟩ := h_pos
  rw [hvar, hmean]
  exact Finset.sum_lt_sum (fun i _ ↦ sub_le_self _ (sq_nonneg _))
    ⟨i₀, hi₀, by nlinarith [sq_pos_of_pos hpi₀]⟩

private lemma geom_series_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (ascPoch (m : ℝ) k / (k.factorial : ℝ)) * q ^ k) (1 / (1 - q) ^ m) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (m : ℝ)) (x := q)
    (by rw [abs_of_pos hq0]; exact hq1)
  rw [Real.rpow_natCast (1 - q) m] at h
  exact h.congr_fun fun k ↦ by rw [multichoose_eq_ascPoch_div_factorial]

private lemma ascPoch_two_eq (k : ℕ) :
    ascPoch (2 : ℝ) k = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
  have h1 : ascPoch (1 : ℝ) (k + 1) = 1 * ascPoch (2 : ℝ) k := by rw [ascPoch_succ_left]; norm_num
  rw [← one_mul (ascPoch (2 : ℝ) k), ← h1, ascPoch_one_eq_factorial, Nat.factorial_succ,
    Nat.cast_mul]

private lemma ascPoch_three_eq (k : ℕ) :
    ascPoch (3 : ℝ) k = (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 * (k.factorial : ℝ) := by
  have h1 : ascPoch (1 : ℝ) (k + 2) = 2 * ascPoch (3 : ℝ) k := by
    rw [ascPoch_succ_left, ascPoch_succ_left]; norm_num
  have h2 := ascPoch_one_eq_factorial (k + 2)
  rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul] at h2
  push_cast at h2 ⊢; linarith

private lemma ascPoch_four_eq (k : ℕ) :
    ascPoch (4 : ℝ) k =
      (((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 6 * (k.factorial : ℝ) := by
  have h1 : ascPoch (1 : ℝ) (k + 3) = 6 * ascPoch (4 : ℝ) k := by
    rw [ascPoch_succ_left, ascPoch_succ_left, ascPoch_succ_left]; ring_nf
  have h2 := ascPoch_one_eq_factorial (k + 3)
  rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h2
  push_cast at h2 ⊢; linarith

private lemma geom_series_eval_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦ q ^ k) (1 / (1 - q)) := by
  simpa [ascPoch_one_eq_factorial, show ∀ k : ℕ, (k.factorial : ℝ) / (k.factorial : ℝ) = 1 from
    fun k ↦ div_self (by positivity)] using geom_series_eval hq0 hq1 1

private lemma geom_series_eval_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) (1 / (1 - q) ^ 2) := by
  refine (geom_series_eval hq0 hq1 2).congr_fun fun k ↦ ?_
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  change _ = ascPoch (2 : ℝ) k / (k.factorial : ℝ) * q ^ k
  rw [ascPoch_two_eq]; field_simp

private lemma geom_series_eval_three {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦ (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 * q ^ k)
      (1 / (1 - q) ^ 3) := by
  refine (geom_series_eval hq0 hq1 3).congr_fun fun k ↦ ?_
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  change _ = ascPoch (3 : ℝ) k / (k.factorial : ℝ) * q ^ k
  rw [ascPoch_three_eq]; field_simp

private lemma geom_series_eval_four {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦
      (((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 6 * q ^ k) (1 / (1 - q) ^ 4) := by
  refine (geom_series_eval hq0 hq1 4).congr_fun fun k ↦ ?_
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  change _ = ascPoch (4 : ℝ) k / (k.factorial : ℝ) * q ^ k
  rw [ascPoch_four_eq]; field_simp

private lemma geom_rv_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X) {pi : ℝ}
    (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hgeom : ∀ k : ℕ, P.real {ω | X ω = k} = (1 - pi) ^ k * pi) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P ∧
      (∫ ω, (X ω : ℝ) ∂P) = (1 - pi) / pi ∧
      (∫ ω, (X ω : ℝ) ^ 2 ∂P) = (1 - pi) * (2 - pi) / pi ^ 2 ∧
      bpDelta P X = min (1 / 2 : ℝ) (1 - pi) := by
  let qi : ℝ := 1 - pi
  have hqi0 : 0 < qi := sub_pos.mpr hpi1
  have hqi1 : qi < 1 := by dsimp [qi]; linarith
  have h1mq : 1 - qi = pi := by dsimp [qi]; ring
  have hs2 := geom_series_eval_two hqi0 hqi1
  have hs3 := geom_series_eval_three hqi0 hqi1
  have hs4 := geom_series_eval_four hqi0 hqi1
  rw [h1mq] at hs2 hs3 hs4
  have hmap_real (k : ℕ) : (P.map X).real {k} = qi ^ k * pi := by
    simp only [Measure.real, Measure.map_apply hXm (measurableSet_singleton k), Set.preimage]
    simpa [Measure.real, Set.mem_ofPred_eq, qi] using hgeom k
  have h_int3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P := by
    have hf_map : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) (P.map X) := by
      rw [← Measure.sum_smul_dirac (P.map X),
        integrable_sum_dirac_iff (fun _ ↦ measure_ne_top _ _)]
      have hdom : Summable (fun k : ℕ ↦
          6 * pi * (((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 6 * qi ^ k) :=
        (hs4.summable.mul_left (6 * pi)).congr fun k ↦ by ring
      refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      rw [← Measure.real, hmap_real k, Real.norm_of_nonneg (by positivity)]
      have hle : (k : ℝ) ^ 3 ≤ (((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        qi ^ k * pi * (k : ℝ) ^ 3 ≤
          qi ^ k * pi * (((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 6 * pi * (((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 6 * qi ^ k := by ring
    exact (integrable_map_measure (Measurable.aestronglyMeasurable measurable_from_top)
      hXm.aemeasurable).mp hf_map
  have hX1 := integrable_natCast_of_cube hXm h_int3
  have hX2 := integrable_natCast_sq_of_cube hXm h_int3
  have hE1 : (∫ ω, (X ω : ℝ) ∂P) = qi / pi := by
    have hs_pow1 : Summable (fun k : ℕ ↦ P.real {ω | X ω = k} * (k : ℝ)) := by
      simpa only [pow_one] using summable_probReal_mul_natCast_pow hXm h_int3 1 (by omega)
    rw [integral_comp_natCast_eq_tsum hXm (f := fun k : ℕ ↦ (k : ℝ)) hX1, hs_pow1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have hcongr :
        (fun k : ℕ ↦ P.real {ω | X ω = k + 1} * ((k + 1 : ℕ) : ℝ)) =
          fun k : ℕ ↦ (qi * pi) * (((k + 1 : ℕ) : ℝ) * qi ^ k) := by
      funext k; rw [hgeom (k + 1), pow_succ]; ring
    rw [hcongr, tsum_mul_left, hs2.tsum_eq]
    have hpi_ne : pi ≠ 0 := hpi0.ne'; field_simp
  have hE2 : (∫ ω, (X ω : ℝ) ^ 2 ∂P) = qi * (2 - pi) / pi ^ 2 := by
    rw [integral_comp_natCast_eq_tsum hXm (f := fun k : ℕ ↦ (k : ℝ) ^ 2) hX2,
      (summable_probReal_mul_natCast_pow hXm h_int3 2 (by omega)).tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    have hcongr :
        (fun k : ℕ ↦ P.real {ω | X ω = k + 1} * ((k + 1 : ℕ) : ℝ) ^ 2) =
          fun k : ℕ ↦
            (2 * qi * pi) * ((((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 * qi ^ k) -
              (qi * pi) * (((k + 1 : ℕ) : ℝ) * qi ^ k) := by
      funext k; rw [hgeom (k + 1), pow_succ]; push_cast; ring
    rw [hcongr, (hs3.summable.mul_left (2 * qi * pi)).tsum_sub (hs2.summable.mul_left (qi * pi)),
      tsum_mul_left, tsum_mul_left, hs3.tsum_eq, hs2.tsum_eq]
    have hpi_ne : pi ≠ 0 := hpi0.ne'; dsimp [qi]; field_simp
  have hbp : bpDelta P X = min (1 / 2 : ℝ) (1 - pi) := by
    have hfin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
    have htv : ProbabilityTheory.unitShiftTvDist (P.map X) = 2 * pi := by
      rw [ProbabilityTheory.unitShiftTvDist_eq_measureReal_zero_add_tsum]
      have h0 : (P.map X).real {0} = pi := by
        rw [hmap_real 0, pow_zero, one_mul]
      have hterm (k : ℕ) : |(P.map X).real {k + 1} - (P.map X).real {k}| = pi ^ 2 * qi ^ k := by
        rw [hmap_real (k + 1), hmap_real k]
        have hid : qi ^ (k + 1) * pi - qi ^ k * pi = -(pi ^ 2 * qi ^ k) := by
          dsimp [qi]; rw [pow_succ]; ring
        rw [hid, abs_neg, abs_of_nonneg (by positivity)]
      have hs1 := geom_series_eval_one hqi0 hqi1
      rw [h1mq] at hs1
      rw [h0, tsum_congr hterm, tsum_mul_left, hs1.tsum_eq]
      have hpi_ne : pi ≠ 0 := hpi0.ne'; field_simp; ring
    rw [bpDelta_def, htv]; congr 1; ring
  exact ⟨h_int3, hE1, hE2, hbp⟩

private lemma indepTotalSum_mean_of_geom {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {p_seq : ι → ℝ} {r p : ℝ}
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_single : ∀ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) = (1 - p_seq i) / p_seq i)
    (h_mean : r * (1 - p) / p = ∑ i ∈ J, (1 - p_seq i) / p_seq i) :
    r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P := by
  have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) := by
    funext ω; simp
  rw [hfun, MeasureTheory.integral_finsetSum J fun i hi ↦
    integrable_natCast_of_cube (h_meas i hi) (h_int3 i hi), h_mean]
  exact Finset.sum_congr rfl fun i hi ↦ (h_single i hi).symm

private lemma geom_mean_diff_tsum_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {pi p : ℝ} (hpi0 : 0 < pi) (hpi1 : pi < 1) (hpi_half : 1 / 2 ≤ pi)
    (hE : (∫ ω, (X ω : ℝ) ∂P) = (1 - pi) / pi)
    (hgeom : ∀ k : ℕ, P.real {ω | X ω = k} = (1 - pi) ^ k * pi) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
      |(p * (∫ ω, (X ω : ℝ) ∂P) + (1 - p) * ((k + 1 : ℕ) : ℝ)) * P.real {ω | X ω = k + 1} -
        ((k + 2 : ℕ) : ℝ) * P.real {ω | X ω = k + 2}|) =
    |p - pi| * (1 - pi) / pi ^ 2 := by
  let qi : ℝ := 1 - pi
  have hqi0 : 0 < qi := sub_pos.mpr hpi1
  have hqi1 : qi < 1 := by dsimp [qi]; linarith
  have h1mq : 1 - qi = pi := by dsimp [qi]; ring
  have hs2 := geom_series_eval_two hqi0 hqi1
  have hs3 := geom_series_eval_three hqi0 hqi1
  rw [h1mq] at hs2 hs3
  have hterm (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) *
        |(p * (∫ ω, (X ω : ℝ) ∂P) + (1 - p) * ((k + 1 : ℕ) : ℝ)) * P.real {ω | X ω = k + 1} -
          ((k + 2 : ℕ) : ℝ) * P.real {ω | X ω = k + 2}| =
      |p - pi| * ((2 * pi * qi) * ((((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 * qi ^ k) -
        qi * (((k + 1 : ℕ) : ℝ) * qi ^ k)) := by
    rw [hE, hgeom (k + 1), hgeom (k + 2)]
    have hpi_ne : pi ≠ 0 := hpi0.ne'
    have hid :
        (p * (qi / pi) + (1 - p) * ((k + 1 : ℕ) : ℝ)) * (qi ^ (k + 1) * pi) -
          ((k + 2 : ℕ) : ℝ) * (qi ^ (k + 2) * pi) =
        -(p - pi) * (qi ^ (k + 1) * (pi * ((k + 2 : ℕ) : ℝ) - 1)) := by
      dsimp [qi]; rw [pow_succ, pow_succ]; push_cast; field_simp; ring
    have hpos_fac : 0 ≤ qi ^ (k + 1) * (pi * ((k + 2 : ℕ) : ℝ) - 1) := by
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      exact mul_nonneg (pow_nonneg hqi0.le _) (by nlinarith)
    rw [hid, abs_mul, abs_neg, abs_of_nonneg hpos_fac, pow_succ]; push_cast; ring
  rw [tsum_congr hterm, tsum_mul_left,
    (hs3.summable.mul_left (2 * pi * qi)).tsum_sub (hs2.summable.mul_left qi),
    tsum_mul_left, tsum_mul_left, hs3.tsum_eq, hs2.tsum_eq]
  have hpi_ne : pi ≠ 0 := hpi0.ne'; dsimp [qi]; field_simp; ring

private lemma geom_mean_diff_tsum_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {pi p : ℝ} (hpi0 : 0 < pi) (hpi1 : pi < 1) (hpi_half : 1 / 2 ≤ pi)
    (hE : (∫ ω, (X ω : ℝ) ∂P) = (1 - pi) / pi)
    (hgeom : ∀ k : ℕ, P.real {ω | X ω = k} = (1 - pi) ^ k * pi) :
    (∑' k : ℕ, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 *
      |(p * (∫ ω, (X ω : ℝ) ∂P) + (1 - p) * ((k + 2 : ℕ) : ℝ)) * P.real {ω | X ω = k + 2} -
        ((k + 3 : ℕ) : ℝ) * P.real {ω | X ω = k + 3}|) =
    2 * (|p - pi| * (1 - pi) ^ 2 / pi ^ 3) := by
  let qi : ℝ := 1 - pi
  have hqi0 : 0 < qi := sub_pos.mpr hpi1
  have hqi1 : qi < 1 := by dsimp [qi]; linarith
  have h1mq : 1 - qi = pi := by dsimp [qi]; ring
  have hs3 := geom_series_eval_three hqi0 hqi1
  have hs4 := geom_series_eval_four hqi0 hqi1
  rw [h1mq] at hs3 hs4
  have hterm (k : ℕ) :
      (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 *
        |(p * (∫ ω, (X ω : ℝ) ∂P) + (1 - p) * ((k + 2 : ℕ) : ℝ)) * P.real {ω | X ω = k + 2} -
          ((k + 3 : ℕ) : ℝ) * P.real {ω | X ω = k + 3}| =
      |p - pi| * ((3 * pi * qi ^ 2) *
          ((((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 6 * qi ^ k) -
        qi ^ 2 * ((((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 * qi ^ k)) := by
    rw [hE, hgeom (k + 2), hgeom (k + 3)]
    have hpi_ne : pi ≠ 0 := hpi0.ne'
    have hid :
        (p * (qi / pi) + (1 - p) * ((k + 2 : ℕ) : ℝ)) * (qi ^ (k + 2) * pi) -
          ((k + 3 : ℕ) : ℝ) * (qi ^ (k + 3) * pi) =
        -(p - pi) * (qi ^ (k + 2) * (pi * ((k + 3 : ℕ) : ℝ) - 1)) := by
      dsimp [qi]; rw [pow_succ, pow_succ]; push_cast; field_simp; ring
    have hpos_fac : 0 ≤ qi ^ (k + 2) * (pi * ((k + 3 : ℕ) : ℝ) - 1) := by
      have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
      exact mul_nonneg (pow_nonneg hqi0.le _) (by nlinarith)
    rw [hid, abs_mul, abs_neg, abs_of_nonneg hpos_fac, pow_succ, pow_succ]; push_cast; ring
  rw [tsum_congr hterm, tsum_mul_left,
    (hs4.summable.mul_left (3 * pi * qi ^ 2)).tsum_sub (hs3.summable.mul_left (qi ^ 2)),
    tsum_mul_left, tsum_mul_left, hs4.tsum_eq, hs3.tsum_eq]
  have hpi_ne : pi ≠ 0 := hpi0.ne'; dsimp [qi]; field_simp; ring

/-- **Remark 3.2(iii), mean-matching case (`10:lol`)**: Uniform negative binomial approximation
bound for a sum of independent geometric random variables with `ℙ(ζ_i = k) = (1 - p_i)^k p_i`
(`0 < p_i < 1`, `q_i = 1 - p_i ≤ 1/2`) under `r(1 - p) / p = ∑_{i ∈ J} q_i / p_i`. -/
theorem uniform_bound_independent_geometric_mean {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {ζ : ι → Ω → ℕ} {p_seq : ι → ℝ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_seq0 : ∀ i ∈ J, 0 < p_seq i) (hp_seq1 : ∀ i ∈ J, p_seq i < 1)
    (hq_le : ∀ i ∈ J, 1 - p_seq i ≤ 1 / 2)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hgeom : ∀ i ∈ J, ∀ k : ℕ, P.real {ω | ζ i ω = k} = (1 - p_seq i) ^ k * p_seq i)
    (h_mean : r * (1 - p) / p = ∑ i ∈ J, (1 - p_seq i) / p_seq i)
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
        ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) / p_seq i ^ 2 := by
  have hprops (i : ι) (hi : i ∈ J) :=
    geom_rv_props (h_meas i hi) (hp_seq0 i hi) (hp_seq1 i hi) (hgeom i hi)
  have h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P := fun i hi ↦ (hprops i hi).1
  have h_mean' := indepTotalSum_mean_of_geom h_meas h_int3 (fun i hi ↦ (hprops i hi).2.1) h_mean
  have h_fac_eq :
      indepMeanFactor P J ζ p = ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) / p_seq i ^ 2 := by
    rw [indepMeanFactor_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact geom_mean_diff_tsum_one (hp_seq0 i hi) (hp_seq1 i hi) (by linarith [hq_le i hi])
      (hprops i hi).2.1 (hgeom i hi)
  rw [← h_fac_eq]
  exact uniform_bound_independent_mean hr hp0 hp1 h_indep h_meas h_int3 h_mean' z hz

/-- **Remark 3.2(iii), mean-and-variance-matching case (`10:lol`)**: Uniform negative binomial
approximation bound for a sum of independent geometric random variables with `q_i = 1 - p_i ≤ 1/2`
and `∑_{j ∈ J} q_j > 1/4` under mean and variance matching. -/
theorem uniform_bound_independent_geometric_mean_var {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {ζ : ι → Ω → ℕ} {p_seq : ι → ℝ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_seq0 : ∀ i ∈ J, 0 < p_seq i) (hp_seq1 : ∀ i ∈ J, p_seq i < 1)
    (hq_le : ∀ i ∈ J, 1 - p_seq i ≤ 1 / 2)
    (hq_sum : 1 / 4 < ∑ j ∈ J, (1 - p_seq j))
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hgeom : ∀ i ∈ J, ∀ k : ℕ, P.real {ω | ζ i ω = k} = (1 - p_seq i) ^ k * p_seq i)
    (h_mean : r * (1 - p) / p = ∑ i ∈ J, (1 - p_seq i) / p_seq i)
    (h_var : r * (1 - p) / p ^ 2 =
      ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P)
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      3 * (2 * Real.rpow p (-(r + 1)) - p⁻¹) * Real.sqrt (2 / Real.pi) *
        Real.rpow (∑ j ∈ J, (1 - p_seq j) - 1 / 4) (-(1 / 2 : ℝ)) *
        ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 := by
  have hprops (i : ι) (hi : i ∈ J) :=
    geom_rv_props (h_meas i hi) (hp_seq0 i hi) (hp_seq1 i hi) (hgeom i hi)
  have h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P := fun i hi ↦ (hprops i hi).1
  have h_mean' := indepTotalSum_mean_of_geom h_meas h_int3 (fun i hi ↦ (hprops i hi).2.1) h_mean
  have hM : 0 ≤ 2 * Real.rpow p (-(r + 1)) - p⁻¹ :=
    (abs_nonneg _).trans (abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz 0)
  have h_bp_eq (j : ι) (hj : j ∈ J) : bpDelta P (ζ j) = 1 - p_seq j := by
    rw [(hprops j hj).2.2.2]; exact min_eq_right (hq_le j hj)
  have h_max_le : bpDeltaMax P J ζ ≤ 1 / 2 :=
    bpDeltaMax_le_of_le P ζ (by norm_num) fun j hj ↦ (h_bp_eq j hj).le.trans (hq_le j hj)
  have h_denom_le :
      ∑ j ∈ J, (1 - p_seq j) - 1 / 4 ≤ 1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ := by
    have hsum : ∑ j ∈ J, bpDelta P (ζ j) = ∑ j ∈ J, (1 - p_seq j) := Finset.sum_congr rfl h_bp_eq
    linarith
  have h_rpow_le :
      Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ)) ≤
        Real.rpow (∑ j ∈ J, (1 - p_seq j) - 1 / 4) (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_denom_le (by norm_num)
  have h_sum1 :
      (∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
        |p * (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) -
          ∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P|) =
      ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub_int :
        (∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P) =
          (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) := by
      have hfun : (fun ω ↦ (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1)) =
          fun ω ↦ (ζ i ω : ℝ) ^ 2 - (ζ i ω : ℝ) := by funext ω; ring
      rw [hfun, integral_sub (integrable_natCast_sq_of_cube (h_meas i hi) (h_int3 i hi))
        (integrable_natCast_of_cube (h_meas i hi) (h_int3 i hi))]
    rw [hsub_int, (hprops i hi).2.1, (hprops i hi).2.2.1]
    have hpi_ne : p_seq i ≠ 0 := (hp_seq0 i hi).ne'
    have hqi_nonneg : 0 ≤ 1 - p_seq i := sub_nonneg.mpr (hp_seq1 i hi).le
    have hfrac_nn : 0 ≤ (1 - p_seq i) / p_seq i ^ 2 := div_nonneg hqi_nonneg (sq_nonneg _)
    have hid :
        p * ((1 - p_seq i) / p_seq i) ^ 2 +
            (1 - p) * ((1 - p_seq i) * (2 - p_seq i) / p_seq i ^ 2) -
            ((1 - p_seq i) * (2 - p_seq i) / p_seq i ^ 2 - (1 - p_seq i) / p_seq i) =
          -(p - p_seq i) * ((1 - p_seq i) / p_seq i ^ 2) := by field_simp; ring
    rw [hid, abs_mul, abs_neg, abs_of_nonneg hfrac_nn]; ring
  have h_sum2 :
      (∑ i ∈ J, ∑' k : ℕ,
        (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 *
          |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 2 : ℕ) : ℝ)) *
              P.real {ω | ζ i ω = k + 2} -
            ((k + 3 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 3}|) =
      2 * ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact geom_mean_diff_tsum_two (hp_seq0 i hi) (hp_seq1 i hi) (by linarith [hq_le i hi])
      (hprops i hi).2.1 (hgeom i hi)
  have h_fac_le :
      indepMeanVarFactor P J ζ p ≤
        3 * Real.sqrt (2 / Real.pi) *
          Real.rpow (∑ j ∈ J, (1 - p_seq j) - 1 / 4) (-(1 / 2 : ℝ)) *
          ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 := by
    rw [indepMeanVarFactor_def, h_sum1, h_sum2]
    have hsum_nonneg : 0 ≤ ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 :=
      Finset.sum_nonneg fun i hi ↦
        div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (pow_nonneg (hp_seq0 i hi).le 3)
    have hid :
        (∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3) +
            2 * ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 =
          3 * ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 := by ring
    rw [hid]
    calc
      Real.sqrt (2 / Real.pi) *
          Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ)) *
          (3 * ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3) ≤
        Real.sqrt (2 / Real.pi) *
          Real.rpow (∑ j ∈ J, (1 - p_seq j) - 1 / 4) (-(1 / 2 : ℝ)) *
          (3 * ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_rpow_le (Real.sqrt_nonneg _)) (by positivity)
      _ = 3 * Real.sqrt (2 / Real.pi) *
            Real.rpow (∑ j ∈ J, (1 - p_seq j) - 1 / 4) (-(1 / 2 : ℝ)) *
            ∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) ^ 2 / p_seq i ^ 3 := by ring
  have hmain :=
    uniform_bound_independent_mean_var hr hp0 hp1 h_indep h_meas h_int3 h_mean' h_var z hz
  exact hmain.trans ((mul_le_mul_of_nonneg_left h_fac_le hM).trans_eq (by ring))

/-- **Remark 3.2(iii), identical geometric parameters (`10:lol`)**: Under the setup of
`uniform_bound_independent_geometric_mean`, when `p_i = p` for all `i ∈ J`, the negative binomial
approximation error `|𝔼[𝒜 g_z(V_3)]|` vanishes for all `z ≥ 0`, and hence
`sup_{z ≥ 0} |𝔼[𝒜 g_z(V_3)]| = 0`. -/
theorem uniform_bound_independent_geometric_eq_zero {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {ζ : ι → Ω → ℕ} {p_seq : ι → ℝ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_seq0 : ∀ i ∈ J, 0 < p_seq i) (hp_seq1 : ∀ i ∈ J, p_seq i < 1)
    (hq_le : ∀ i ∈ J, 1 - p_seq i ≤ 1 / 2)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (hgeom : ∀ i ∈ J, ∀ k : ℕ, P.real {ω | ζ i ω = k} = (1 - p_seq i) ^ k * p_seq i)
    (h_mean : r * (1 - p) / p = ∑ i ∈ J, (1 - p_seq i) / p_seq i)
    (hp_eq : ∀ i ∈ J, p_seq i = p) :
    (∀ z : ℝ, 0 ≤ z →
      |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| = 0) ∧
      sSup ((fun z : ℝ ↦
        |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P|) '' Set.Ici 0) = 0 := by
  have hzero (z : ℝ) (hz : 0 ≤ z) :
      |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| = 0 := by
    have hle := uniform_bound_independent_geometric_mean hr hp0 hp1 hp_seq0 hp_seq1 hq_le
      h_indep h_meas hgeom h_mean z hz
    have hsum : (∑ i ∈ J, |p - p_seq i| * (1 - p_seq i) / p_seq i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hp_eq i hi]
    rw [hsum, mul_zero] at hle
    exact le_antisymm hle (abs_nonneg _)
  refine ⟨hzero, ?_⟩
  have himg :
      (fun z : ℝ ↦ |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P|) ''
          Set.Ici 0 = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hzero z hz
    · rintro rfl
      exact ⟨0, le_rfl, hzero 0 le_rfl⟩
  rw [himg, csSup_singleton]

/-! ### Section 4: CDO tranche pricing application and `(8:jjj)` erratum -/

/-- Percentage cumulative loss `L(T) = ((1 - R) / N) ∑_{i=1}^N ξ_i` of a CDO pool of `N` assets
with constant recovery rate `R` (`10:ak13`). -/
def cdoPercentageLoss {Ω : Type*} (R : ℝ) (N : ℕ) (ξ : Fin N → Ω → ℕ) (ω : Ω) : ℝ :=
  ((1 - R) / (N : ℝ)) * (∑ i : Fin N, (ξ i ω : ℝ))

/-- Definitional unfolding of `cdoPercentageLoss`. -/
theorem cdoPercentageLoss_def {Ω : Type*} (R : ℝ) (N : ℕ) (ξ : Fin N → Ω → ℕ) :
    cdoPercentageLoss R N ξ = fun ω ↦ ((1 - R) / (N : ℝ)) * (∑ i : Fin N, (ξ i ω : ℝ)) := by
  rfl

/-- Evaluation of `cdoPercentageLoss` at a point `ω`. -/
@[simp]
theorem cdoPercentageLoss_apply {Ω : Type*} (R : ℝ) (N : ℕ) (ξ : Fin N → Ω → ℕ) (ω : Ω) :
    cdoPercentageLoss R N ξ ω = ((1 - R) / (N : ℝ)) * (∑ i : Fin N, (ξ i ω : ℝ)) := by
  rfl

/-- **Repaired CDO tranche call expectation identity (`8:jjj`)**: For `R < 1`, `N : ℕ`, and
tranche point `z^* = ((1 - R) / N) z`, `𝔼[(L(T) - z^*)^+] = ((1 - R) / N) 𝔼[(V_4 - z)^+]`,
where `V_4 = ∑_{i=1}^N ξ_i`. -/
theorem cdo_callExpectation_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R : ℝ} (hR : R < 1) {N : ℕ} (ξ : Fin N → Ω → ℕ) (z : ℝ) :
    ∫ ω, ProbabilityTheory.callPayoff (((1 - R) / (N : ℝ)) * z)
        (cdoPercentageLoss R N ξ ω) ∂P =
      ((1 - R) / (N : ℝ)) *
        ∫ ω, ProbabilityTheory.callPayoff z ((∑ i : Fin N, ξ i ω : ℕ) : ℝ) ∂P := by
  let c : ℝ := (1 - R) / (N : ℝ)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hR.le) (Nat.cast_nonneg N)
  have hfun :
      (fun ω ↦ ProbabilityTheory.callPayoff (c * z) (cdoPercentageLoss R N ξ ω)) =
        fun ω ↦ c * ProbabilityTheory.callPayoff z ((∑ i : Fin N, ξ i ω : ℕ) : ℝ) := by
    funext ω
    rw [cdoPercentageLoss_apply, ProbabilityTheory.callPayoff_apply,
      ProbabilityTheory.callPayoff_apply, Nat.cast_sum]
    have hsub :
        c * (∑ i : Fin N, (ξ i ω : ℝ)) - c * z = c * ((∑ i : Fin N, (ξ i ω : ℝ)) - z) := by
      ring
    rw [hsub, ← mul_zero c, ← mul_max_of_nonneg _ _ hc, mul_zero]
  rw [hfun, MeasureTheory.integral_const_mul]

/-- **Counterexample to literal `(8:jjj)`**: With `N = 2`, `R = 1/2`, `ξ_1 = ξ_2 = 1` almost
surely, `z = 1`, and `z^* = (1 - R) z / N = 1/4`, we have `𝔼[(L(T) - z^*)^+] = 1/4` whereas
`((1 - R) / N) 𝔼[(V_4 - z^*)^+] = 7/16`. -/
theorem cdo_literal_jjj_false :
    let P : Measure PUnit := Measure.dirac PUnit.unit
    let R : ℝ := 1 / 2
    let N : ℕ := 2
    let ξ : Fin N → PUnit → ℕ := fun _ _ ↦ 1
    let z : ℝ := 1
    let zStar : ℝ := ((1 - R) / (N : ℝ)) * z
    (∫ ω, ProbabilityTheory.callPayoff zStar (cdoPercentageLoss R N ξ ω) ∂P) ≠
      ((1 - R) / (N : ℝ)) *
        ∫ ω, ProbabilityTheory.callPayoff zStar ((∑ i : Fin N, ξ i ω : ℕ) : ℝ) ∂P := by
  dsimp only
  rw [integral_dirac, integral_dirac]
  simp only [cdoPercentageLoss_apply, ProbabilityTheory.callPayoff_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  norm_num

/-- **CDO tranche negative binomial approximation identity (`10:sec4`)**: For `R < 1`, `N > 0`,
`1 < r`, `0 < p < 1`, `z ≥ 0`, and `z^* = ((1 - R) / N) z`, the tranche call-expectation error
`|𝔼[(L(T) - z^*)^+] - ((1 - R) / N) 𝔼[(N_{r,p} - z)^+]|` equals
`((1 - R) / N) |𝔼[𝒜 g_z(V_4)]|`, connecting directly to Corollary 3.1 (`10:ak15`) and
Remark 3.2(ii) (`10:ak12`). -/
theorem cdo_nb_call_error_le_of_steinOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ℝ} (hR : R < 1) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → ℕ}
    (hV_meas : Measurable (fun ω ↦ ∑ i : Fin N, ξ i ω))
    (hV_int : Integrable (fun ω ↦ ((∑ i : Fin N, ξ i ω : ℕ) : ℝ)) P)
    {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z) :
    |∫ ω, ProbabilityTheory.callPayoff (((1 - R) / (N : ℝ)) * z)
          (cdoPercentageLoss R N ξ ω) ∂P -
        ((1 - R) / (N : ℝ)) * nbCallExpectation r p z| =
      ((1 - R) / (N : ℝ)) *
        |∫ ω, nbSteinOp r p (nbSteinSol r p z) (∑ i : Fin N, ξ i ω) ∂P| := by
  let c : ℝ := (1 - R) / (N : ℝ)
  have hc : 0 < c := div_pos (sub_pos.mpr hR) (Nat.cast_pos.mpr hN)
  rw [cdo_callExpectation_eq P hR ξ z]
  change |c * (∫ ω, ProbabilityTheory.callPayoff z ((∑ i : Fin N, ξ i ω : ℕ) : ℝ) ∂P) -
      c * nbCallExpectation r p z| =
    c * |∫ ω, nbSteinOp r p (nbSteinSol r p z) (∑ i : Fin N, ξ i ω) ∂P|
  rw [← mul_sub, abs_mul, abs_of_pos hc,
    abs_integral_nbSteinOp_nbSteinSol_eq hr hp0 hp1 hz hV_meas hV_int]

private lemma integrable_sum_bernoulli {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ξ : ι → Ω → ℕ}
    (h_meas : ∀ i ∈ J, Measurable (ξ i))
    (hbern : ∀ i ∈ J, ∀ ω, ξ i ω = 0 ∨ ξ i ω = 1) :
    Integrable (fun ω ↦ ((∑ i ∈ J, ξ i ω : ℕ) : ℝ)) P := by
  refine (integrable_const (J.card : ℝ)).mono'
    (aestronglyMeasurable_of_discrete (Finset.measurable_sum J h_meas) Nat.cast)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_sum]
  have hle : ∑ i ∈ J, (ξ i ω : ℝ) ≤ ∑ _i ∈ J, (1 : ℝ) :=
    Finset.sum_le_sum fun i hi ↦ by rcases hbern i hi ω with h0 | h1 <;> simp [*]
  simpa using hle

/-- **Section 4 CDO pricing bound under independent Bernoulli defaults (`10:sec4`, `10:ak12`)**:
Combines `cdo_nb_call_error_le_of_steinOp` directly with `uniform_bound_independent_bernoulli`
for independent asset default indicators `ξ_i ∈ {0, 1}` under `r(1 - p) = p ∑_{i=1}^N ℙ(ξ_i = 1)`.
-/
theorem cdo_nb_call_error_le_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ℝ} (hR : R < 1) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → ℕ} {r p : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_meas : ∀ i : Fin N, Measurable (ξ i))
    (hbern : ∀ i : Fin N, ∀ ω, ξ i ω = 0 ∨ ξ i ω = 1)
    (h_mean : r * (1 - p) = p * ∑ i : Fin N, P.real {ω | ξ i ω = 1})
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, ProbabilityTheory.callPayoff (((1 - R) / (N : ℝ)) * z)
          (cdoPercentageLoss R N ξ ω) ∂P -
        ((1 - R) / (N : ℝ)) * nbCallExpectation r p z| ≤
      ((1 - R) / (N : ℝ)) * (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
        ∑ i : Fin N, P.real {ω | ξ i ω = 1} * (1 - p * (1 - P.real {ω | ξ i ω = 1})) := by
  have hV_meas : Measurable (fun ω ↦ ∑ i : Fin N, ξ i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ h_meas i
  have hV_int := integrable_sum_bernoulli (P := P) (J := Finset.univ) (fun i _ ↦ h_meas i)
    (fun i _ ↦ hbern i)
  have hc : 0 ≤ (1 - R) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hR.le) (Nat.cast_nonneg N)
  have hbern_bound := uniform_bound_independent_bernoulli (J := Finset.univ) hr hp0 hp1 h_indep
    (fun i _ ↦ h_meas i) (fun i _ ω ↦ hbern i ω) (by simpa using h_mean) z hz
  simp only [indepTotalSum_apply] at hbern_bound
  calc
    |∫ ω, ProbabilityTheory.callPayoff (((1 - R) / (N : ℝ)) * z)
          (cdoPercentageLoss R N ξ ω) ∂P -
        ((1 - R) / (N : ℝ)) * nbCallExpectation r p z| =
      ((1 - R) / (N : ℝ)) *
        |∫ ω, nbSteinOp r p (nbSteinSol r p z) (∑ i : Fin N, ξ i ω) ∂P| :=
      cdo_nb_call_error_le_of_steinOp hR hN hV_meas hV_int hr hp0 hp1 hz
    _ ≤ ((1 - R) / (N : ℝ)) * ((2 * Real.rpow p (-(r + 1)) - p⁻¹) *
          ∑ i : Fin N, P.real {ω | ξ i ω = 1} * (1 - p * (1 - P.real {ω | ξ i ω = 1}))) :=
      mul_le_mul_of_nonneg_left hbern_bound hc
    _ = ((1 - R) / (N : ℝ)) * (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
          ∑ i : Fin N, P.real {ω | ξ i ω = 1} * (1 - p * (1 - P.real {ω | ξ i ω = 1})) := by
      ring

/-- **Section 4 CDO pricing bound under locally dependent Bernoulli defaults (`10:sec4`,
`10:ak15`)**: Combines `cdo_nb_call_error_le_of_steinOp` directly with
`uniform_bound_locallyDependent_bernoulli` for locally dependent asset default indicators
`ξ_i ∈ {0, 1}` under mean matching `r(1 - p) / p = 𝔼[∑_{i=1}^N ξ_i]`. -/
theorem cdo_nb_call_error_le_locallyDependent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ℝ} (hR : R < 1) {N : ℕ} (hN : 0 < N)
    {A B : Fin N → Finset (Fin N)} {ξ : Fin N → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hld : IsLocallyDependentFamily P Finset.univ A B ξ)
    (hbern : ∀ i : Fin N, ∀ ω, ξ i ω = 0 ∨ ξ i ω = 1)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum Finset.univ ξ ω : ℝ) ∂P)
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, ProbabilityTheory.callPayoff (((1 - R) / (N : ℝ)) * z)
          (cdoPercentageLoss R N ξ ω) ∂P -
        ((1 - R) / (N : ℝ)) * nbCallExpectation r p z| ≤
      ((1 - R) / (N : ℝ)) * (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
        ∑ i : Fin N,
          ((1 + (1 - p)) * ∑ j ∈ A i, P.real {ω | ξ i ω = 1 ∧ ξ j ω = 1} +
            P.real {ω | ξ i ω = 1} * (p * ∑ j ∈ A i, P.real {ω | ξ j ω = 1} - 1)) := by
  have hV_meas : Measurable (fun ω ↦ ∑ i : Fin N, ξ i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hld.measurable i (Finset.mem_univ i)
  have hV_int := integrable_sum_bernoulli (P := P) (J := Finset.univ)
    (fun i _ ↦ hld.measurable i (Finset.mem_univ i)) (fun i _ ↦ hbern i)
  have hc : 0 ≤ (1 - R) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hR.le) (Nat.cast_nonneg N)
  have hbern_bound := uniform_bound_locallyDependent_bernoulli hr hp0 hp1 hld
    (fun i _ ↦ hbern i) h_mean z hz
  simp only [totalSum_apply] at hbern_bound
  calc
    |∫ ω, ProbabilityTheory.callPayoff (((1 - R) / (N : ℝ)) * z)
          (cdoPercentageLoss R N ξ ω) ∂P -
        ((1 - R) / (N : ℝ)) * nbCallExpectation r p z| =
      ((1 - R) / (N : ℝ)) *
        |∫ ω, nbSteinOp r p (nbSteinSol r p z) (∑ i : Fin N, ξ i ω) ∂P| :=
      cdo_nb_call_error_le_of_steinOp hR hN hV_meas hV_int hr hp0 hp1 hz
    _ ≤ ((1 - R) / (N : ℝ)) * ((2 * Real.rpow p (-(r + 1)) - p⁻¹) *
          ∑ i : Fin N,
            ((1 + (1 - p)) * ∑ j ∈ A i, P.real {ω | ξ i ω = 1 ∧ ξ j ω = 1} +
              P.real {ω | ξ i ω = 1} * (p * ∑ j ∈ A i, P.real {ω | ξ j ω = 1} - 1))) :=
      mul_le_mul_of_nonneg_left hbern_bound hc
    _ = ((1 - R) / (N : ℝ)) * (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
          ∑ i : Fin N,
            ((1 + (1 - p)) * ∑ j ∈ A i, P.real {ω | ξ i ω = 1 ∧ ξ j ω = 1} +
              P.real {ω | ξ i ω = 1} * (p * ∑ j ∈ A i, P.real {ω | ξ j ω = 1} - 1)) := by
      ring

/-! ### Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for `uniform_bound_independent_geometric_mean_var` on
`Fin 2 → ℕ` with independent geometric coordinates of parameters `2 / 3` and `3 / 4`,
matching `N_{25/13, 30/43}` in mean (`5 / 6`) and variance (`43 / 36`). -/
theorem uniform_bound_independent_geometric_mean_var_nonvacuous :
    let Ω := Fin 2 → ℕ
    let p_seq : Fin 2 → ℝ := ![2 / 3, 3 / 4]
    let p_mem : ∀ i : Fin 2, p_seq i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> exact ⟨by norm_num [p_seq], by norm_num [p_seq]⟩
    let P : Measure Ω :=
      Measure.pi (fun i : Fin 2 ↦ ProbabilityTheory.geometricMeasure ⟨p_seq i, p_mem i⟩)
    let J : Finset (Fin 2) := Finset.univ
    let ζ : Fin 2 → Ω → ℕ := fun i ω ↦ ω i
    let r : ℝ := 25 / 13
    let p : ℝ := 30 / 43
    IsProbabilityMeasure P ∧ 1 < r ∧ 0 < p ∧ p < 1 ∧
      (∀ i ∈ J, 0 < p_seq i ∧ p_seq i < 1 ∧ 1 - p_seq i ≤ 1 / 2) ∧
      1 / 4 < ∑ j ∈ J, (1 - p_seq j) ∧
      ProbabilityTheory.iIndepFun ζ P ∧
      (∀ i ∈ J, Measurable (ζ i)) ∧
      (∀ i ∈ J, ∀ k : ℕ, P.real {ω | ζ i ω = k} = (1 - p_seq i) ^ k * p_seq i) ∧
      r * (1 - p) / p = ∑ i ∈ J, (1 - p_seq i) / p_seq i ∧
      r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P := by
  intro Ω p_seq p_mem P J ζ r p
  have hP : IsProbabilityMeasure P := inferInstance
  have hp_seq0 : ∀ i ∈ J, 0 < p_seq i := fun i _ ↦ by fin_cases i <;> norm_num [p_seq]
  have hp_seq1 : ∀ i ∈ J, p_seq i < 1 := fun i _ ↦ by fin_cases i <;> norm_num [p_seq]
  have hq_le : ∀ i ∈ J, 1 - p_seq i ≤ 1 / 2 := fun i _ ↦ by fin_cases i <;> norm_num [p_seq]
  have h_indep : ProbabilityTheory.iIndepFun ζ P :=
    ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin 2) (n : ℕ) ↦ n)
      fun _ ↦ measurable_id.aemeasurable
  have h_meas : ∀ i ∈ J, Measurable (ζ i) := fun i _ ↦ measurable_pi_apply i
  have hgeom : ∀ i ∈ J, ∀ k : ℕ, P.real {ω | ζ i ω = k} = (1 - p_seq i) ^ k * p_seq i := by
    intro i _ k
    have hmap :
        P.map (Function.eval i) = ProbabilityTheory.geometricMeasure ⟨p_seq i, p_mem i⟩ := by
      rw [Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
    have hpre : {ω : Ω | ζ i ω = k} = (Function.eval i : Ω → ℕ) ⁻¹' {k} := rfl
    have hne : (⟨p_seq i, p_mem i⟩ : unitInterval) ≠ 0 := by
      intro h
      have h0 : p_seq i = 0 := by simpa using congrArg Subtype.val h
      fin_cases i <;> norm_num [p_seq] at h0
    rw [hpre, Measure.real_def,
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton k),
      hmap, ← Measure.real_def, ProbabilityTheory.geometricMeasure_real_singleton hne k]
  have h_var :
      r * (1 - p) / p ^ 2 =
        ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P := by
    have hprops (i : Fin 2) (hi : i ∈ J) :=
      geom_rv_props (h_meas i hi) (hp_seq0 i hi) (hp_seq1 i hi) (hgeom i hi)
    have hmLp (i : Fin 2) : MemLp (fun ω ↦ (ζ i ω : ℝ)) 2 P :=
      (memLp_two_iff_integrable_sq
        (aestronglyMeasurable_of_discrete (h_meas i (Finset.mem_univ i)) Nat.cast)).2
        (integrable_natCast_sq_of_cube (h_meas i (Finset.mem_univ i))
          (hprops i (Finset.mem_univ i)).1)
    have hpair : Set.Pairwise (J : Set (Fin 2)) fun i j ↦
        (fun ω ↦ (ζ i ω : ℝ)) ⟂ᵢ[P] (fun ω ↦ (ζ j ω : ℝ)) := fun i _ j _ hij ↦
      (h_indep.indepFun hij).comp Measurable.of_discrete Measurable.of_discrete
    have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = ∑ i ∈ J, fun ω ↦ (ζ i ω : ℝ) := by
      funext ω; simp [indepTotalSum_apply]
    rw [hfun, ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hmLp i) hpair]
    have hvar_i (i : Fin 2) (hi : i ∈ J) :
        ProbabilityTheory.variance (fun ω ↦ (ζ i ω : ℝ)) P = (1 - p_seq i) / p_seq i ^ 2 := by
      rw [ProbabilityTheory.variance_eq_sub (hmLp i)]
      change (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 =
        (1 - p_seq i) / p_seq i ^ 2
      rw [(hprops i hi).2.1, (hprops i hi).2.2.1]
      have hne : p_seq i ≠ 0 := (hp_seq0 i hi).ne'
      field_simp; ring
    rw [Finset.sum_congr rfl hvar_i]
    simp only [J, p_seq, r, p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hP, by norm_num, by norm_num, by norm_num, fun i hi ↦
    ⟨hp_seq0 i hi, hp_seq1 i hi, hq_le i hi⟩, ?_, h_indep, h_meas, hgeom, ?_, h_var⟩
  · simp [J, p_seq, Fin.sum_univ_two]; norm_num
  · simp [r, p, J, p_seq, Fin.sum_univ_two]; norm_num

/-- Joint non-vacuity witness for `cdo_nb_call_error_le_independent` on `Fin 2 → Bool` with
fair i.i.d. Bernoulli indicators (`R = 1 / 2`, `N = 2`, `r = 3`, `p = 3 / 4`). -/
theorem cdo_nb_call_error_le_independent_nonvacuous :
    let Ω := Fin 2 → Bool
    let μ₀ : Measure Bool :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
    let P : Measure Ω := Measure.pi (fun _ : Fin 2 ↦ μ₀)
    let R : ℝ := 1 / 2
    let N : ℕ := 2
    let ξ : Fin N → Ω → ℕ := fun i ω ↦ if ω i then 1 else 0
    let r : ℝ := 3
    let p : ℝ := 3 / 4
    IsProbabilityMeasure P ∧ R < 1 ∧ 0 < N ∧ 1 < r ∧ 0 < p ∧ p < 1 ∧
      ProbabilityTheory.iIndepFun ξ P ∧
      (∀ i : Fin N, Measurable (ξ i)) ∧
      (∀ i : Fin N, ∀ ω : Ω, ξ i ω = 0 ∨ ξ i ω = 1) ∧
      r * (1 - p) = p * ∑ i : Fin N, P.real {ω | ξ i ω = 1} := by
  intro Ω μ₀ P R N ξ r p
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have hcoord_meas : Measurable (fun b : Bool ↦ if b then (1 : ℕ) else 0) :=
    measurable_of_countable _
  have h_indep : ProbabilityTheory.iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin N) (b : Bool) ↦ if b then (1 : ℕ) else 0)
      fun _ ↦ hcoord_meas.aemeasurable
  have h_meas : ∀ i : Fin N, Measurable (ξ i) := fun i ↦ hcoord_meas.comp (measurable_pi_apply i)
  have hbern : ∀ i : Fin N, ∀ ω : Ω, ξ i ω = 0 ∨ ξ i ω = 1 := fun i ω ↦ by
    cases hω : ω i <;> simp [ξ, hω]
  have h_mean : r * (1 - p) = p * ∑ i : Fin N, P.real {ω | ξ i ω = 1} := by
    have hprob (i : Fin N) : P.real {ω | ξ i ω = 1} = 1 / 2 := by
      have hmap : P.map (Function.eval i) = μ₀ := by
        rw [Measure.pi_map_eval]
        simp only [hμ₀.measure_univ, Finset.prod_const_one, one_smul]
      have hpre : {ω : Ω | ξ i ω = 1} = (Function.eval i : Ω → Bool) ⁻¹' {true} := by
        ext ω; cases hω : ω i <;> simp [ξ, hω]
      rw [hpre, Measure.real_def,
        ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true), hmap]
      simp [μ₀]
    simp only [hprob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [r, p, N]
  exact ⟨hP, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    h_indep, h_meas, hbern, h_mean⟩

/-- Joint non-vacuity witness for `cdo_nb_call_error_le_locallyDependent` on `Fin 2 → Bool` with
genuinely dependent Bernoulli default indicators `ξ_0 = 1_{ω_0}` and `ξ_1 = 1_{ω_0 ∧ ω_1}`
(`R = 1 / 2`, `N = 2`, `r = 9 / 4`, `p = 3 / 4`). -/
theorem cdo_nb_call_error_le_locallyDependent_nonvacuous :
    let Ω := Fin 2 → Bool
    let μ₀ : Measure Bool :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
    let P : Measure Ω := Measure.pi (fun _ : Fin 2 ↦ μ₀)
    let R : ℝ := 1 / 2
    let N : ℕ := 2
    let A : Fin N → Finset (Fin N) := fun _ ↦ Finset.univ
    let B : Fin N → Finset (Fin N) := fun _ ↦ Finset.univ
    let ξ : Fin N → Ω → ℕ := ![fun ω ↦ if ω 0 then 1 else 0, fun ω ↦ if ω 0 && ω 1 then 1 else 0]
    let r : ℝ := 9 / 4
    let p : ℝ := 3 / 4
    IsProbabilityMeasure P ∧ R < 1 ∧ 0 < N ∧ 1 < r ∧ 0 < p ∧ p < 1 ∧
      IsLocallyDependentFamily P Finset.univ A B ξ ∧
      (∀ i : Fin N, ∀ ω : Ω, ξ i ω = 0 ∨ ξ i ω = 1) ∧
      r * (1 - p) / p = ∫ ω, (totalSum Finset.univ ξ ω : ℝ) ∂P := by
  intro Ω μ₀ P R N A B ξ r p
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have hld : IsLocallyDependentFamily P Finset.univ A B ξ := by
    refine ⟨fun _ _ ↦ Measurable.of_discrete, fun i _ ↦ Finset.mem_univ i,
      fun _ _ ↦ Subset.rfl, fun _ _ ↦ Subset.rfl, ?_, ?_⟩
    · intro i _
      have hempty : IsEmpty {j : Fin N // j ∈ Finset.univ \ A i} :=
        ⟨fun ⟨j, hj⟩ ↦ by simp [A] at hj⟩
      rw [show (fun ω (j : {j : Fin N // j ∈ Finset.univ \ A i}) ↦ ξ j.1 ω) =
          fun _ j ↦ False.elim (hempty.false j) from
        funext fun _ ↦ funext fun j ↦ False.elim (hempty.false j)]
      exact ProbabilityTheory.indepFun_const_right _ _
    · intro i _
      have hempty : IsEmpty {j : Fin N // j ∈ Finset.univ \ B i} :=
        ⟨fun ⟨j, hj⟩ ↦ by simp [B] at hj⟩
      rw [show (fun ω (j : {j : Fin N // j ∈ Finset.univ \ B i}) ↦ ξ j.1 ω) =
          fun _ j ↦ False.elim (hempty.false j) from
        funext fun _ ↦ funext fun j ↦ False.elim (hempty.false j)]
      exact ProbabilityTheory.indepFun_const_right _ _
  have hbern : ∀ i : Fin N, ∀ ω : Ω, ξ i ω = 0 ∨ ξ i ω = 1 := fun i ω ↦ by
    fin_cases i <;> dsimp [ξ] <;> split_ifs <;> simp
  have heval (k : Fin 2) (φ : Bool → ℝ) :
      (∫ ω : Ω, φ (ω k) ∂P) = (1 / 2 : ℝ) * φ false + (1 / 2 : ℝ) * φ true := by
    have hmap : P.map (Function.eval k) = μ₀ := by
      rw [Measure.pi_map_eval]
      simp only [hμ₀.measure_univ, Finset.prod_const_one, one_smul]
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmap]
    dsimp only [μ₀]
    rw [integral_add_measure
        (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num))
        (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hind : ProbabilityTheory.IndepFun (fun ω : Ω ↦ ω 0) (fun ω : Ω ↦ ω 1) P :=
    (ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin 2) (b : Bool) ↦ b)
      fun _ ↦ measurable_id.aemeasurable).indepFun (by decide)
  have h_mean : r * (1 - p) / p = ∫ ω, (totalSum Finset.univ ξ ω : ℝ) ∂P := by
    have hV : (fun ω : Ω ↦ (totalSum Finset.univ ξ ω : ℝ)) =
        fun ω ↦ (if ω 0 then (1 : ℝ) else 0) +
          (if ω 0 then (1 : ℝ) else 0) * (if ω 1 then (1 : ℝ) else 0) := by
      funext ω; rw [totalSum_apply, Fin.sum_univ_two]; dsimp [ξ]
      cases ω 0 <;> cases ω 1 <;> norm_num
    have hi0 : Integrable (fun ω : Ω ↦ if ω 0 then (1 : ℝ) else 0) P :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; split_ifs <;> norm_num)
    have hi1 : Integrable
        (fun ω : Ω ↦ (if ω 0 then (1 : ℝ) else 0) * (if ω 1 then (1 : ℝ) else 0)) P :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; split_ifs <;> norm_num)
    have hprod :=
      (hind.comp
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)))
        |>.integral_fun_mul_eq_mul_integral
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    dsimp only [Function.comp_def] at hprod
    have h0 := heval 0 (fun b ↦ if b then (1 : ℝ) else 0)
    have h1 := heval 1 (fun b ↦ if b then (1 : ℝ) else 0)
    rw [hV, integral_add hi0 hi1, hprod, h0, h1]
    dsimp only [r, p]; norm_num
  exact ⟨hP, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hld, hbern, h_mean⟩

end Papers.arxiv_2105_07191
end
