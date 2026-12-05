module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02191.WeightedTransform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Theorem 1, Weak Ergodicity, and Corollary 1 Concentration Bounds

Formalizes Theorem 1 (repaired `\eqref{the1}` rate bound and weak ergodicity for arbitrary
initial probability distributions), Corollary 1 (repaired `\eqref{corol1}` upper/lower/two-sided
concentration inequalities and the $p_0(0) = 1$ specialization), and compiling Section 3 errata
counterexamples from Section 3 of Satin, Razumchik, Zeifman, and Kovalev, *Upper bound on the
rate of convergence and truncation bound for non-homogeneous birth and death processes on
$\mathbb{Z}$*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.theorem1_bound_of_weightedTail`,
  `Papers.arxiv_2110_02191.theorem1_bound`,
  `Papers.arxiv_2110_02191.theorem1_bound_of_finite_support`: repaired `\eqref{the1}`
  convergence-rate bounds holding for all $t \ge 0$.
* `Papers.arxiv_2110_02191.theorem1_weakErgodicity`, `Papers.arxiv_2110_02191.theorem1`:
  weak ergodicity for arbitrary initial distributions in $\ell^1(\mathbb{Z})$ via finite-support
  approximation and $\ell^1$-contraction, together with the repaired Theorem 1 rate bound.
* `Papers.arxiv_2110_02191.tailBound`, `Papers.arxiv_2110_02191.weighted_reduced_prob_bound`,
  `Papers.arxiv_2110_02191.corollary1_lower_tail`,
  `Papers.arxiv_2110_02191.corollary1_upper_tail`,
  `Papers.arxiv_2110_02191.corollary1`, `Papers.arxiv_2110_02191.corollary1_zero_initial`:
  repaired `\eqref{leftD1}` and `\eqref{corol1}` concentration bounds.
* `Papers.arxiv_2110_02191.theorem1_intermediate_inequality_erratum`,
  `Papers.arxiv_2110_02191.theorem1_missing_factor_two_erratum`,
  `Papers.arxiv_2110_02191.theorem1_missing_factor_two_witness`,
  `Papers.arxiv_2110_02191.corollary1_finite_initial_sum_erratum`,
  `Papers.arxiv_2110_02191.corollary1_finite_initial_sum_witness`,
  `Papers.arxiv_2110_02191.semicirculant_power_series_cauchy_ne`,
  `Papers.arxiv_2110_02191.convergence_nonvacuity_witness`: Section 3 errata counterexamples
  (supplementing `semicirculant_power_series_sign_erratum` in `SemigroupTransform.lean`) and
  non-vacuity verification.

## Source correspondence

* Section 3 (`srzk_2021_10_15.tex:429-468, 826-999`):
  - Theorem 1 (`L429-468`, `L826-852`): `theorem1_bound_of_weightedTail`, `theorem1_bound`,
    `theorem1_weakErgodicity`, `theorem1`.
  - Corollary 1 (`L858-998`): `tailBound`, `weighted_reduced_prob_bound`,
    `corollary1_lower_tail`, `corollary1_upper_tail`, `corollary1`, `corollary1_zero_initial`.
  - Section 3 errata (`L458`, `L622`, `L832`, `L868`, `L968`, `L979`):
    `theorem1_intermediate_inequality_erratum`, `theorem1_missing_factor_two_erratum`,
    `theorem1_missing_factor_two_witness`, `corollary1_finite_initial_sum_erratum`,
    `corollary1_finite_initial_sum_witness`, `semicirculant_power_series_cauchy_ne`.
-/

public section

namespace Papers.arxiv_2110_02191

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

section Helpers

private lemma lpOne_summable_abs {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable fun i : ι ↦ |x i| := by
  simpa [Real.norm_eq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2

private lemma lpOne_summable {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) : Summable (⇑x) :=
  .of_norm (by simpa [Real.norm_eq_abs] using lpOne_summable_abs x)

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

end Helpers

/-! ### Section 1: Repaired Theorem 1 bound and weak ergodicity (`\eqref{the1}`) -/

section TheoremOne

/-- Positivity together with `⨅ k, d k = 1` yields `1 ≤ d k` for every `k`. -/
theorem one_le_of_pos_of_iInf_eq_one {ι : Type*} (d : ι → ℝ) (hpos : ∀ k, 0 < d k)
    (hinf : ⨅ k : ι, d k = 1) (k : ι) : 1 ≤ d k := by
  have hbdd : BddBelow (Set.range d) := ⟨0, Set.forall_mem_range.2 fun j ↦ (hpos j).le⟩
  exact hinf.symm.trans_le (ciInf_le hbdd k)

/-- **Repaired Theorem 1 weighted-tail bound** (`L830-L842`): if
`u₀ k = weightedTailSum d (reducedVecCLM (p₁ - p₂)) k` for all `k` and `1 ≤ d k` everywhere,
then `‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤ 2 * exp (-∫ u in 0..t, β**(u)) * ‖u₀‖` for all
`t ≥ 0`. -/
theorem theorem1_bound_of_weightedTail (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_one : ∀ k, 1 ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₁ : IsProbVec p₁) (hp₂ : IsProbVec p₂)
    (u₀ : lp (fun _ : IntNonzero ↦ ℝ) 1)
    (hu₀ : ∀ k : IntNonzero, u₀ k = weightedTailSum d (reducedVecCLM (p₁ - p₂)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤
      2 * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u) * ‖u₀‖ := by
  have hd_pos : ∀ k, 0 < d k := fun k ↦ zero_lt_one.trans_le (hd_one k)
  have hd_lo : ∃ c > 0, ∀ k, c ≤ d k := ⟨1, zero_lt_one, hd_one⟩
  have hu₀_inv : reducedVecCLM (p₁ - p₂) = fullInvOp d hd_pos hd_lo u₀ := by
    rw [fullInvOp_apply]
    refine eq_semicirculantInvOp_of_eq_tailSumEntry fun k ↦ ?_
    rw [diagInvOp_apply, hu₀ k, weightedTailSum_apply, inv_mul_cancel_left₀ (hd_pos k).ne']
  let y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 :=
    fun τ ↦ reducedVecCLM (bdpProb P p₁ τ - bdpProb P p₂ τ)
  have hp₁_cont : ContinuousOn (bdpProb P p₁) (Icc 0 t) :=
    (continuousOn_bdpProb P p₁).mono Icc_subset_Ici_self
  have hp₂_cont : ContinuousOn (bdpProb P p₂) (Icc 0 t) :=
    (continuousOn_bdpProb P p₂).mono Icc_subset_Ici_self
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    reducedVecCLM.continuous.comp_continuousOn (hp₁_cont.sub hp₂_cont)
  have hy_int : ∀ r ∈ Icc 0 t,
      y r = fullInvOp d hd_pos hd_lo u₀ + ∫ τ in (0 : ℝ)..r, reducedOp P τ (y τ) := by
    have hred := reducedVec_sub_eq_add_intervalIntegral P le_rfl ht (left_mem_Icc.mpr ht)
      hp₁_cont hp₂_cont
      (fun r hr ↦ by rw [bdpProb_zero]; exact bdpProb_eq_add_intervalIntegral P hr.1 p₁)
      (fun r hr ↦ by rw [bdpProb_zero]; exact bdpProb_eq_add_intervalIntegral P hr.1 p₂)
      (by rw [bdpProb_zero, bdpProb_zero, hp₁.tsum_eq_one, hp₂.tsum_eq_one])
    intro r hr
    have hr' := hred r hr
    rwa [bdpProb_zero, bdpProb_zero, hu₀_inv] at hr'
  obtain ⟨hy_t, hu_le⟩ := norm_weighted_homog_le P d hd_pos hd_lo le_rfl ht
    (fun τ hτ ↦ hβ_bdd τ hτ.1) (hβ_int t ht) u₀ hy_cont hy_int t (right_mem_Icc.mpr ht)
  have hmass_t : ∑' i : ℤ, bdpProb P p₁ t i = ∑' i : ℤ, bdpProb P p₂ t i := by
    rw [(isProbVec_bdpProb P ht hp₁).tsum_eq_one, (isProbVec_bdpProb P ht hp₂).tsum_eq_one]
  have hdiff := norm_diff_le_two_norm_of_fullInvOp d hd_pos hd_lo hd_one hmass_t hy_t
  calc ‖bdpProb P p₁ t - bdpProb P p₂ t‖
      ≤ 2 * ‖weightedProp P d t 0 u₀‖ := hdiff
    _ ≤ 2 * (‖u₀‖ * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u)) :=
        mul_le_mul_of_nonneg_left hu_le (by norm_num)
    _ = 2 * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u) * ‖u₀‖ := by ring

/-- **Repaired Theorem 1 rate bound** (`\eqref{the1}`, holding for all `t ≥ 0`, `L848`):
whenever `1 ≤ d k` for all `k` and `|p₁ k - p₂ k| * weightPrefixSum d k` is summable on
$\mathbb{Z} \setminus \{0\}$, the $\ell^1$ distance at time $t \ge 0$ is at most
`2 * exp (-∫ u in 0..t, β**(u)) * ∑' k, |p₁ k - p₂ k| * weightPrefixSum d k`. -/
theorem theorem1_bound (P : BilateralBDP) (d : IntNonzero → ℝ) (hd_one : ∀ k, 1 ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₁ : IsProbVec p₁) (hp₂ : IsProbVec p₂)
    (hinit : Summable fun k : IntNonzero ↦ |p₁ k.1 - p₂ k.1| * weightPrefixSum d k)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤
      2 * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u) *
        ∑' k : IntNonzero, |p₁ k.1 - p₂ k.1| * weightPrefixSum d k := by
  have hd_pos : ∀ k, 0 < d k := fun k ↦ zero_lt_one.trans_le (hd_one k)
  have hd_lo : ∃ c > 0, ∀ k, c ≤ d k := ⟨1, zero_lt_one, hd_one⟩
  have hz : Summable fun k : IntNonzero ↦ |reducedVecCLM (p₁ - p₂) k| * weightPrefixSum d k :=
    hinit.congr fun k ↦ by rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply]
  obtain ⟨u₀, hu₀, _⟩ := memLp_weightedTailSum d hd_pos hd_lo (reducedVecCLM (p₁ - p₂)) hz
  have hbd := theorem1_bound_of_weightedTail P d hd_one hβ_bdd hβ_int p₁ p₂ hp₁ hp₂ u₀ hu₀ ht
  have hu₀_norm : ‖u₀‖ ≤ ∑' k : IntNonzero, |p₁ k.1 - p₂ k.1| * weightPrefixSum d k := by
    rw [lpOne_norm_eq_tsum]
    have hsum := (summable_weightedTailSum_of_summable_mul_prefixSum hd_pos
      (reducedVecCLM (p₁ - p₂)) hz).2
    have hleft : (∑' k : IntNonzero, |u₀ k|) =
        ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| :=
      tsum_congr fun k ↦ by rw [hu₀ k]
    have hright : (∑' k : IntNonzero, |reducedVecCLM (p₁ - p₂) k| * weightPrefixSum d k) =
        ∑' k : IntNonzero, |p₁ k.1 - p₂ k.1| * weightPrefixSum d k :=
      tsum_congr fun k ↦ by rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply]
    linarith
  exact hbd.trans (mul_le_mul_of_nonneg_left hu₀_norm (by positivity))

/-- Finitely supported vectors `p₁, p₂` automatically satisfy the initial weighted-tail
summability condition of `theorem1_bound`. -/
theorem summable_sub_mul_weightPrefixSum_of_finite_support (d : IntNonzero → ℝ)
    (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) {S₁ S₂ : Finset ℤ}
    (hp₁ : ∀ i ∉ S₁, p₁ i = 0) (hp₂ : ∀ i ∉ S₂, p₂ i = 0) :
    Summable fun k : IntNonzero ↦ |p₁ k.1 - p₂ k.1| * weightPrefixSum d k := by
  refine summable_of_ne_finset_zero (s := (S₁ ∪ S₂).subtype (· ≠ 0)) fun k hk ↦ ?_
  rw [Finset.mem_subtype, Finset.mem_union, not_or] at hk
  rw [hp₁ k.1 hk.1, hp₂ k.1 hk.2, sub_self, abs_zero, zero_mul]

/-- Repaired `\eqref{the1}` rate bound for arbitrary finitely supported initial probability
distributions. -/
theorem theorem1_bound_of_finite_support (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_one : ∀ k, 1 ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₁ : IsProbVec p₁) (hp₂ : IsProbVec p₂)
    {S₁ S₂ : Finset ℤ} (hsupp₁ : ∀ i ∉ S₁, p₁ i = 0) (hsupp₂ : ∀ i ∉ S₂, p₂ i = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤
      2 * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u) *
        ∑' k : IntNonzero, |p₁ k.1 - p₂ k.1| * weightPrefixSum d k :=
  theorem1_bound P d hd_one hβ_bdd hβ_int p₁ p₂ hp₁ hp₂
    (summable_sub_mul_weightPrefixSum_of_finite_support d p₁ p₂ hsupp₁ hsupp₂) ht

/-- **Weak ergodicity for arbitrary initial distributions** (`Theorem 1`, `L429-L467`): if
`0 < d k` with `⨅ k, d k = 1` and `∫_0^t β**(u) du → ∞`, then for ALL probability vectors
`p₁, p₂ ∈ ℓ¹(ℤ)` (without requiring finite initial weighted-tail moments),
`‖bdpProb P p₁ t - bdpProb P p₂ t‖ → 0` as `t → ∞`. -/
theorem theorem1_weakErgodicity (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_inf : ⨅ k : IntNonzero, d k = 1)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (hdiv : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, betaStarStar P d u) atTop atTop)
    (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₁ : IsProbVec p₁) (hp₂ : IsProbVec p₂) :
    Tendsto (fun t ↦ ‖bdpProb P p₁ t - bdpProb P p₂ t‖) atTop (𝓝 0) := by
  have hd_one : ∀ k, 1 ≤ d k := one_le_of_pos_of_iInf_eq_one d hd_pos hd_inf
  have hneg_div : Tendsto (fun t ↦ -(∫ u in (0 : ℝ)..t, betaStarStar P d u)) atTop atBot :=
    Filter.tendsto_neg_atBot_iff.mpr hdiv
  have hexp_zero :
      Tendsto (fun t ↦ Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg_div
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨S₁, q₁, hq₁_prob, hq₁_supp, hq₁_close⟩ :=
    exists_finset_probVec_close p₁ hp₁ (show 0 < ε / 3 by positivity)
  obtain ⟨S₂, q₂, hq₂_prob, hq₂_supp, hq₂_close⟩ :=
    exists_finset_probVec_close p₂ hp₂ (show 0 < ε / 3 by positivity)
  let C : ℝ := ∑' k : IntNonzero, |q₁ k.1 - q₂ k.1| * weightPrefixSum d k
  have hrate :
      Tendsto (fun t ↦ 2 * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u) * C)
        atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hexp_zero.const_mul 2).mul_const C
  obtain ⟨T₀, hT₀⟩ :=
    (hrate.eventually (Iio_mem_nhds (show 0 < ε / 3 by positivity))).exists_forall_of_atTop
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have h1 : ‖bdpProb P p₁ t - bdpProb P q₁ t‖ < ε / 3 :=
    (norm_bdpProb_sub_le P ht0 p₁ q₁).trans_lt hq₁_close
  have h2 : ‖bdpProb P q₁ t - bdpProb P q₂ t‖ < ε / 3 :=
    (theorem1_bound_of_finite_support P d hd_one hβ_bdd hβ_int q₁ q₂ hq₁_prob hq₂_prob
      hq₁_supp hq₂_supp ht0).trans_lt (hT₀ t htT)
  have h3 : ‖bdpProb P q₂ t - bdpProb P p₂ t‖ < ε / 3 := by
    refine (norm_bdpProb_sub_le P ht0 q₂ p₂).trans_lt ?_
    rwa [norm_sub_rev]
  have htri : ‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤
      ‖bdpProb P p₁ t - bdpProb P q₁ t‖ + ‖bdpProb P q₁ t - bdpProb P q₂ t‖ +
        ‖bdpProb P q₂ t - bdpProb P p₂ t‖ := by
    have hsplit : bdpProb P p₁ t - bdpProb P p₂ t =
        (bdpProb P p₁ t - bdpProb P q₁ t) + (bdpProb P q₁ t - bdpProb P q₂ t) +
          (bdpProb P q₂ t - bdpProb P p₂ t) := by
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- **Theorem 1 (`srzk_2021_10_15.tex:429-467`, repaired)**: under `0 < d k`, `⨅ k, d k = 1`,
boundedness/integrability of `β**(t)`, and `∫_0^∞ β**(u) du = ∞`:
1. The process is weakly ergodic for all initial probability distributions in
   $\ell^1(\mathbb{Z})$;
2. For all initial probability vectors with finite weighted prefix-sum moment and all `t ≥ 0`,
   the repaired `\eqref{the1}` rate bound holds. -/
theorem theorem1 (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_inf : ⨅ k : IntNonzero, d k = 1)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (hdiv : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, betaStarStar P d u) atTop atTop) :
    (∀ p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1, IsProbVec p₁ → IsProbVec p₂ →
      Tendsto (fun t ↦ ‖bdpProb P p₁ t - bdpProb P p₂ t‖) atTop (𝓝 0)) ∧
    (∀ (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1), IsProbVec p₁ → IsProbVec p₂ →
      Summable (fun k : IntNonzero ↦ |p₁ k.1 - p₂ k.1| * weightPrefixSum d k) →
      ∀ t ≥ 0, ‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤
        2 * Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar P d u) *
          ∑' k : IntNonzero, |p₁ k.1 - p₂ k.1| * weightPrefixSum d k) :=
  ⟨fun p₁ p₂ hp₁ hp₂ ↦ theorem1_weakErgodicity P d hd_pos hd_inf hβ_bdd hβ_int hdiv p₁ p₂ hp₁ hp₂,
   fun p₁ p₂ hp₁ hp₂ hinit _ ht ↦
     theorem1_bound P d (one_le_of_pos_of_iInf_eq_one d hd_pos hd_inf)
       hβ_bdd hβ_int p₁ p₂ hp₁ hp₂ hinit ht⟩

end TheoremOne

/-! ### Section 2: Repaired Corollary 1 and concentration bounds (`\eqref{corol1}`) -/

section CorollaryOne

/-- Uniform-in-time upper bound expression for `‖D z(t)‖` from `\eqref{leftD1}` and
`\eqref{corol1}`. -/
noncomputable def tailBound (P : BilateralBDP) (d : IntNonzero → ℝ) (M β : ℝ)
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (t : ℝ) : ℝ :=
  M * (Real.exp (-β * t) * (∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) +
    (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β)

/-- Function-level unfolding of `tailBound`. -/
theorem tailBound_def (P : BilateralBDP) (d : IntNonzero → ℝ) (M β : ℝ)
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    tailBound P d M β p₀ = fun t ↦
      M * (Real.exp (-β * t) * (∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) +
        (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β) := by
  rfl

/-- Evaluation of `tailBound`. -/
@[simp, grind =]
theorem tailBound_apply (P : BilateralBDP) (d : IntNonzero → ℝ) (M β : ℝ)
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (t : ℝ) :
    tailBound P d M β p₀ t =
      M * (Real.exp (-β * t) * (∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) +
        (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β) := by
  rfl

/-- When `p₀ = lp.single 1 0 1` ($X(0) = 0$), the initial weighted prefix sum vanishes and
`tailBound` simplifies to `M * (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β`. -/
theorem tailBound_single_zero (P : BilateralBDP) (d : IntNonzero → ℝ) (M β t : ℝ) :
    tailBound P d M β (lp.single 1 (0 : ℤ) 1) t =
      M * (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β := by
  have hzero : (∑' k : IntNonzero,
      (lp.single (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1) k.1 * weightPrefixSum d k) = 0 := by
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 k.2, zero_mul]
  rw [tailBound_apply, hzero, mul_zero, zero_add, mul_div_assoc']

private lemma integral_exp_neg_mul_sub_le {M C β t : ℝ} (hMC : 0 ≤ M * C) (hβ : 0 < β) :
    ∫ τ in (0 : ℝ)..t, (M * C) * Real.exp (-β * (t - τ)) ≤ M * (C / β) := by
  let G : ℝ → ℝ := fun τ ↦ (M * C / β) * Real.exp (-β * (t - τ))
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt G ((M * C) * Real.exp (-β * (t - τ))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun x ↦ β * x - β * t) β τ := by
      simpa using ((hasDerivAt_id τ).const_mul β).sub_const (β * t)
    have hexp : HasDerivAt (fun x ↦ Real.exp (-β * (t - x)))
        (Real.exp (-β * (t - τ)) * β) τ := by
      simpa [show ∀ x : ℝ, β * x - β * t = -β * (t - x) from fun x ↦ by ring] using
        hlin.exp
    convert hexp.const_mul (M * C / β) using 1
    field_simp [hβ.ne']
  have hcont : Continuous fun τ ↦ (M * C) * Real.exp (-β * (t - τ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  dsimp only [G]
  have hsub : -β * (t - t) = 0 := by ring
  have hzero : -β * (t - 0) = -β * t := by ring
  rw [hsub, hzero, Real.exp_zero, mul_one]
  have hexp_pos : 0 ≤ (M * C / β) * Real.exp (-β * t) :=
    mul_nonneg (div_nonneg hMC hβ.le) (Real.exp_pos _).le
  linarith [show M * C / β = M * (C / β) by ring]

/-- **Repaired `\eqref{leftD1}`**: under
`exp (-∫ s..t, β**(τ)) ≤ M exp (-β(t-s))`, `weightedTailSum d (reducedVecCLM (bdpProb P p₀ t))`
belongs to $\ell^1(\mathbb{Z} \setminus \{0\})$ for every `t ≥ 0` with $\ell^1$ norm bounded by
`tailBound P d M β p₀ t`. -/
theorem weighted_reduced_prob_bound (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (M β : ℝ) (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₀ : IsProbVec p₀)
    (hinit : Summable fun k : IntNonzero ↦ p₀ k.1 * weightPrefixSum d k)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : IntNonzero ↦ |weightedTailSum d (reducedVecCLM (bdpProb P p₀ t)) k|) ∧
      ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (bdpProb P p₀ t)) k| ≤
        tailBound P d M β p₀ t := by
  have hz_nn : ∀ k : IntNonzero, 0 ≤ reducedVecCLM p₀ k := fun k ↦ by
    rw [reducedVecCLM_apply]; exact hp₀.nonneg k.1
  have hz_sum : Summable fun k : IntNonzero ↦ |reducedVecCLM p₀ k| * weightPrefixSum d k :=
    hinit.congr fun k ↦ by rw [reducedVecCLM_apply, abs_of_nonneg (hp₀.nonneg k.1)]
  obtain ⟨u₀, hu₀_eq, hu₀_inv⟩ := memLp_weightedTailSum d hd_pos hd_lo (reducedVecCLM p₀) hz_sum
  have hu₀_norm : ‖u₀‖ = ∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k := by
    rw [lpOne_norm_eq_tsum]
    have hts := tsum_abs_weightedTailSum_eq_of_nonneg hd_pos hz_nn hz_sum
    have hleft : (∑' k : IntNonzero, |u₀ k|) =
        ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM p₀) k| :=
      tsum_congr fun k ↦ by rw [hu₀_eq k]
    have hright : (∑' k : IntNonzero, |reducedVecCLM p₀ k| * weightPrefixSum d k) =
        ∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k :=
      tsum_congr fun k ↦ by rw [reducedVecCLM_apply, abs_of_nonneg (hp₀.nonneg k.1)]
    linarith
  let y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun τ ↦ reducedVecCLM (bdpProb P p₀ τ)
  have hp_cont : ContinuousOn (bdpProb P p₀) (Icc 0 t) :=
    (continuousOn_bdpProb P p₀).mono Icc_subset_Ici_self
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    reducedVecCLM.continuous.comp_continuousOn hp_cont
  have hy_int : ∀ r ∈ Icc 0 t, y r = fullInvOp d hd_pos hd_lo u₀ +
      ∫ τ in (0 : ℝ)..r, (reducedOp P τ (y τ) +
        fullInvOp d hd_pos hd_lo (weightedForcingVec P d τ)) := by
    have hred := reducedVec_eq_add_intervalIntegral P le_rfl ht (left_mem_Icc.mpr ht) hp_cont
      (fun r hr ↦ by rw [bdpProb_zero]; exact bdpProb_eq_add_intervalIntegral P hr.1 p₀)
      (by rw [bdpProb_zero, hp₀.tsum_eq_one])
    intro r hr
    have hr' := hred r hr
    rw [bdpProb_zero, ← hu₀_inv] at hr'
    refine hr'.trans (congrArg (fullInvOp d hd_pos hd_lo u₀ + ·) ?_)
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ by
      rw [fullInvOp_weightedForcingVec P d hd_pos hd_lo τ])
  let u : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun r ↦
    weightedProp P d r 0 u₀ + ∫ τ in (0 : ℝ)..r, weightedProp P d r τ (weightedForcingVec P d τ)
  obtain ⟨hy_t, hu_le⟩ := norm_weighted_duhamel_le P d hd_pos hd_lo le_rfl ht
    (fun τ hτ ↦ hβ_bdd τ hτ.1) (hβ_int t ht) u₀
    (integrableOn_weightedForcingVec P d hd_pos le_rfl ht) hy_cont hy_int t (right_mem_Icc.mpr ht)
  change y t = fullInvOp d hd_pos hd_lo (u t) at hy_t
  change ‖u t‖ ≤ ‖u₀‖ * Real.exp (-∫ τ in (0 : ℝ)..t, betaStarStar P d τ) +
    ∫ τ in (0 : ℝ)..t, Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) *
      ‖weightedForcingVec P d τ‖ at hu_le
  have hwt_eq : ∀ k : IntNonzero,
      weightedTailSum d (reducedVecCLM (bdpProb P p₀ t)) k = u t k := fun k ↦ by
    have htail := congrArg (fun z : lp (fun _ : IntNonzero ↦ ℝ) 1 ↦ tailSumEntry z k) hy_t
    dsimp only [y] at htail
    rw [fullInvOp_apply, tailSumEntry_semicirculantInvOp, diagInvOp_apply] at htail
    rw [weightedTailSum_apply, htail, mul_inv_cancel_left₀ (hd_pos k).ne']
  have hsum_abs : Summable
      (fun k : IntNonzero ↦ |weightedTailSum d (reducedVecCLM (bdpProb P p₀ t)) k|) :=
    (lpOne_summable_abs (u t)).congr fun k ↦ by rw [hwt_eq k]
  have hnorm_eq : (∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (bdpProb P p₀ t)) k|) =
      ‖u t‖ := by
    rw [lpOne_norm_eq_tsum (u t)]
    exact tsum_congr fun k ↦ by rw [hwt_eq k]
  let C_f : ℝ := d negOne * P.muBar 0 + d posOne * P.lamBar 0
  have hCf_nn : 0 ≤ C_f := add_nonneg
    (mul_nonneg (hd_pos negOne).le ((P.mu_nonneg le_rfl 0).trans (P.mu_le_bar 0 le_rfl 0)))
    (mul_nonneg (hd_pos posOne).le ((P.lam_nonneg le_rfl 0).trans (P.lam_le_bar 0 le_rfl 0)))
  have hterm1 : ‖u₀‖ * Real.exp (-∫ τ in (0 : ℝ)..t, betaStarStar P d τ) ≤
      M * (Real.exp (-β * t) * ∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) := by
    have hexp0 := hExp 0 t le_rfl ht
    rw [sub_zero] at hexp0
    calc ‖u₀‖ * Real.exp (-∫ τ in (0 : ℝ)..t, betaStarStar P d τ)
        ≤ ‖u₀‖ * (M * Real.exp (-β * t)) := mul_le_mul_of_nonneg_left hexp0 (norm_nonneg u₀)
      _ = M * (Real.exp (-β * t) * ∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) := by
          rw [hu₀_norm]; ring
  have hbeta_on : IntegrableOn (betaStarStar P d) (uIcc (0 : ℝ) t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hβ_int t ht) |>
      fun h ↦ by rwa [uIcc_of_le ht]
  have hF_cont : ContinuousOn (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, betaStarStar P d ξ) (Icc 0 t) := by
    simpa only [uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval hbeta_on
  have hg_eq : ∀ τ ∈ Icc 0 t,
      Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) =
        Real.exp ((∫ ξ in (0 : ℝ)..τ, betaStarStar P d ξ) -
          ∫ ξ in (0 : ℝ)..t, betaStarStar P d ξ) := fun τ hτ ↦ by
    have h1 : IntervalIntegrable (betaStarStar P d) volume 0 τ :=
      (hβ_int t ht).mono_set
        (by rw [uIcc_of_le hτ.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hτ.2)
    have h2 : IntervalIntegrable (betaStarStar P d) volume τ t :=
      (hβ_int t ht).mono_set
        (by rw [uIcc_of_le hτ.2, uIcc_of_le ht]; exact Icc_subset_Icc_left hτ.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    congr 1; linarith
  have hg_cont :
      ContinuousOn (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ)) (Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn (hF_cont.sub continuousOn_const)).congr
      fun τ hτ ↦ hg_eq τ hτ
  have hLHS_int : IntervalIntegrable
      (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖weightedForcingVec P d τ‖)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hmeas_g : AEStronglyMeasurable
        (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ)) (volume.restrict (Icc 0 t)) :=
      hg_cont.aestronglyMeasurable measurableSet_Icc
    have hmeas_f : AEStronglyMeasurable (fun τ ↦ ‖weightedForcingVec P d τ‖)
        (volume.restrict (Icc 0 t)) :=
      (integrableOn_weightedForcingVec P d hd_pos le_rfl ht).aestronglyMeasurable.norm
    refine (integrableOn_const (C := M * C_f) (hs := measure_Icc_lt_top.ne)).mono'
      (hmeas_g.mul hmeas_f) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hnonneg :
        0 ≤ Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖weightedForcingVec P d τ‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hexp_le : Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) ≤ M :=
      (hExp τ t hτ.1 hτ.2).trans (mul_le_of_le_one_right hM.le
        (Real.exp_le_one_iff.mpr (by nlinarith [hτ.2])))
    have hf_le : ‖weightedForcingVec P d τ‖ ≤ C_f := norm_weightedForcingVec_le P d hτ.1 hd_pos
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul hexp_le hf_le (norm_nonneg _) hM.le
  have hRHS_cont : Continuous fun τ ↦ (M * C_f) * Real.exp (-β * (t - τ)) := by fun_prop
  have hterm2_mono :
      ∫ τ in (0 : ℝ)..t, Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) *
          ‖weightedForcingVec P d τ‖ ≤
        ∫ τ in (0 : ℝ)..t, (M * C_f) * Real.exp (-β * (t - τ)) := by
    refine intervalIntegral.integral_mono_on ht hLHS_int (hRHS_cont.intervalIntegrable 0 t)
      fun τ hτ ↦ ?_
    have hexp_le := hExp τ t hτ.1 hτ.2
    have hf_le : ‖weightedForcingVec P d τ‖ ≤ C_f := norm_weightedForcingVec_le P d hτ.1 hd_pos
    calc Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖weightedForcingVec P d τ‖
        ≤ (M * Real.exp (-β * (t - τ))) * C_f :=
          mul_le_mul hexp_le hf_le (norm_nonneg _) (mul_nonneg hM.le (Real.exp_pos _).le)
      _ = (M * C_f) * Real.exp (-β * (t - τ)) := by ring
  have hterm2 := hterm2_mono.trans (integral_exp_neg_mul_sub_le (mul_nonneg hM.le hCf_nn) hβ)
  refine ⟨hsum_abs, ?_⟩
  rw [hnorm_eq]
  calc ‖u t‖
      ≤ ‖u₀‖ * Real.exp (-∫ τ in (0 : ℝ)..t, betaStarStar P d τ) +
          ∫ τ in (0 : ℝ)..t, Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) *
            ‖weightedForcingVec P d τ‖ := hu_le
    _ ≤ M * (Real.exp (-β * t) * ∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) +
          M * (C_f / β) := add_le_add hterm1 hterm2
    _ = tailBound P d M β p₀ t := by dsimp only [C_f]; rw [tailBound_apply]; ring

private lemma icc_neg_weight_sum_pos {d : IntNonzero → ℝ} (hd_pos : ∀ k, 0 < d k)
    {N : ℕ} (hN : 0 < N) :
    0 < ∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  have hmem : (-1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (-1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hle := Finset.single_le_sum
    (f := fun j : ℤ ↦ if hj : j = 0 then 0 else d ⟨j, hj⟩)
    (fun j _ ↦ by split_ifs; exacts [le_rfl, (hd_pos _).le]) hmem
  rw [dite_eq_right (by decide : (-1 : ℤ) ≠ 0)] at hle
  exact (hd_pos ⟨-1, by decide⟩).trans_le hle

private lemma icc_pos_weight_sum_pos {d : IntNonzero → ℝ} (hd_pos : ∀ k, 0 < d k)
    {N : ℕ} (hN : 0 < N) :
    0 < ∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  have hmem : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle := Finset.single_le_sum
    (f := fun j : ℤ ↦ if hj : j = 0 then 0 else d ⟨j, hj⟩)
    (fun j _ ↦ by split_ifs; exacts [le_rfl, (hd_pos _).le]) hmem
  rw [dite_eq_right (by decide : (1 : ℤ) ≠ 0)] at hle
  exact (hd_pos ⟨1, by decide⟩).trans_le hle

private lemma tail_div_of_icc_bound {d : IntNonzero → ℝ} {p : lp (fun _ : ℤ ↦ ℝ) 1}
    {S_set : Finset ℤ} (hS0 : ∀ j ∈ S_set, j ≠ 0)
    (hsum : Summable fun k : IntNonzero ↦ |weightedTailSum d (reducedVecCLM p) k|)
    {B T : ℝ} (hS_pos : 0 < ∑ j ∈ S_set, if hj : j = 0 then 0 else d ⟨j, hj⟩)
    (hB : ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM p) k| ≤ B)
    (hpt : ∀ j ∈ S_set,
      (if hj : j = 0 then 0 else d ⟨j, hj⟩) * T ≤
        if hj : j = 0 then 0 else |weightedTailSum d (reducedVecCLM p) ⟨j, hj⟩|) :
    T ≤ B / ∑ j ∈ S_set, if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  let S := ∑ j ∈ S_set, if hj : j = 0 then 0 else d ⟨j, hj⟩
  have hmul_le : S * T ≤ B := by
    calc S * T
        = ∑ j ∈ S_set, (if hj : j = 0 then 0 else d ⟨j, hj⟩) * T := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ S_set, if hj : j = 0 then 0 else |weightedTailSum d (reducedVecCLM p) ⟨j, hj⟩| :=
          Finset.sum_le_sum hpt
      _ = ∑ j ∈ S_set.subtype (· ≠ 0), |weightedTailSum d (reducedVecCLM p) j| := by
          refine (Finset.sum_bij (fun j hj ↦ j.1) (fun j hj ↦ Finset.mem_subtype.mp hj)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, hS0 j hj⟩, Finset.mem_subtype.mpr hj, rfl⟩)
            (fun j _ ↦ by rw [dite_eq_right j.2])).symm
      _ ≤ ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM p) k| :=
          hsum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
      _ ≤ B := hB
  exact (le_div_iff₀ hS_pos).mpr (by linarith [mul_comm S T])

/-- **Corollary 1 lower-tail concentration inequality** (`L963-L974`, repaired): for `0 < N` and
`0 ≤ t`, `Pr(X(t) ≤ -N) ≤ tailBound P d M β p₀ t / ∑_{j=-N}^{-1} d_j`. -/
theorem corollary1_lower_tail (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (M β : ℝ) (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₀ : IsProbVec p₀)
    (hinit : Summable fun k : IntNonzero ↦ p₀ k.1 * weightPrefixSum d k)
    (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : {k : ℤ // k ≤ -(N : ℤ)}, bdpProb P p₀ t k.1 ≤
      tailBound P d M β p₀ t /
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  let p := bdpProb P p₀ t
  have hp_prob := isProbVec_bdpProb P ht hp₀
  have hp_sum : Summable (⇑p) := hp_prob.summable
  have hwt := weighted_reduced_prob_bound P d hd_pos hd_lo hβ_bdd hβ_int M β hM hβ hExp
    p₀ hp₀ hinit ht
  refine tail_div_of_icc_bound (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).2; omega)
    hwt.1 (icc_neg_weight_sum_pos hd_pos hN) hwt.2 fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  have hj0 : j ≠ 0 := by omega
  rw [dite_eq_right hj0, dite_eq_right hj0, weightedTailSum_apply, abs_mul,
    abs_of_pos (hd_pos ⟨j, hj0⟩)]
  refine mul_le_mul_of_nonneg_left ?_ (hd_pos ⟨j, hj0⟩).le
  rw [tailSumEntry_of_neg _ (by dsimp; omega), abs_neg]
  rw [abs_of_nonneg (tsum_nonneg fun n ↦ by rw [reducedVecCLM_apply]; exact hp_prob.nonneg _)]
  let φ : {k : ℤ // k ≤ -(N : ℤ)} → ℕ := fun k ↦ (j - k.1).toNat
  have hφ_eq : ∀ k : {k : ℤ // k ≤ -(N : ℤ)}, j - (φ k : ℤ) = k.1 := fun k ↦ by
    have hk_le : k.1 ≤ j := k.2.trans hj_icc.1
    dsimp only [φ]; omega
  have hg_inj : Function.Injective (fun n : ℕ ↦ j - (n : ℤ)) := fun a b h ↦ by dsimp at h; omega
  refine (hp_sum.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj φ
    (fun k₁ k₂ h ↦ Subtype.ext <| by rw [← hφ_eq k₁, ← hφ_eq k₂, h])
    (fun n _ ↦ by rw [reducedVecCLM_apply]; exact hp_prob.nonneg _)
    (fun k ↦ le_of_eq (by rw [reducedVecCLM_apply]; exact congrArg p (hφ_eq k).symm))
    ((hp_sum.comp_injective hg_inj).congr fun n ↦
      (reducedVecCLM_apply p ⟨j - n, by omega⟩).symm)

/-- **Corollary 1 upper-tail concentration inequality** (`L975-L985`, repaired): for `0 < N` and
`0 ≤ t`, `Pr(X(t) ≥ N) ≤ tailBound P d M β p₀ t / ∑_{j=1}^N d_j`. -/
theorem corollary1_upper_tail (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (M β : ℝ) (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₀ : IsProbVec p₀)
    (hinit : Summable fun k : IntNonzero ↦ p₀ k.1 * weightPrefixSum d k)
    (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : {k : ℤ // (N : ℤ) ≤ k}, bdpProb P p₀ t k.1 ≤
      tailBound P d M β p₀ t /
        ∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  let p := bdpProb P p₀ t
  have hp_prob := isProbVec_bdpProb P ht hp₀
  have hp_sum : Summable (⇑p) := hp_prob.summable
  have hwt := weighted_reduced_prob_bound P d hd_pos hd_lo hβ_bdd hβ_int M β hM hβ hExp
    p₀ hp₀ hinit ht
  refine tail_div_of_icc_bound (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega)
    hwt.1 (icc_pos_weight_sum_pos hd_pos hN) hwt.2 fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  have hj0 : j ≠ 0 := by omega
  rw [dite_eq_right hj0, dite_eq_right hj0, weightedTailSum_apply, abs_mul,
    abs_of_pos (hd_pos ⟨j, hj0⟩)]
  refine mul_le_mul_of_nonneg_left ?_ (hd_pos ⟨j, hj0⟩).le
  rw [tailSumEntry_of_pos _ (by dsimp; omega)]
  rw [abs_of_nonneg (tsum_nonneg fun n ↦ by rw [reducedVecCLM_apply]; exact hp_prob.nonneg _)]
  let φ : {k : ℤ // (N : ℤ) ≤ k} → ℕ := fun k ↦ (k.1 - j).toNat
  have hφ_eq : ∀ k : {k : ℤ // (N : ℤ) ≤ k}, j + (φ k : ℤ) = k.1 := fun k ↦ by
    have hj_le : j ≤ k.1 := hj_icc.2.trans k.2
    dsimp only [φ]; omega
  have hg_inj : Function.Injective (fun n : ℕ ↦ j + (n : ℤ)) := fun a b h ↦ by dsimp at h; omega
  refine (hp_sum.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj φ
    (fun k₁ k₂ h ↦ Subtype.ext <| by rw [← hφ_eq k₁, ← hφ_eq k₂, h])
    (fun n _ ↦ by rw [reducedVecCLM_apply]; exact hp_prob.nonneg _)
    (fun k ↦ le_of_eq (by rw [reducedVecCLM_apply]; exact congrArg p (hφ_eq k).symm))
    ((hp_sum.comp_injective hg_inj).congr fun n ↦
      (reducedVecCLM_apply p ⟨j + n, by omega⟩).symm)

/-- **Corollary 1 (`\eqref{corol1}`, repaired, `L863-L876`)**: two-sided tail concentration
bound for `Pr(|X(t)| ≥ N)` valid for every `N > 0` and `t ≥ 0`. -/
theorem corollary1 (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (M β : ℝ) (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₀ : IsProbVec p₀)
    (hinit : Summable fun k : IntNonzero ↦ p₀ k.1 * weightPrefixSum d k)
    (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, bdpProb P p₀ t k.1 ≤
      tailBound P d M β p₀ t *
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) +
          (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩)) /
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) *
          (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩)) := by
  let p := bdpProb P p₀ t
  have hp_sum : Summable (⇑p) := (isProbVec_bdpProb P ht hp₀).summable
  let e : {k : ℤ // (N : ℤ) ≤ |k|} ≃ {k : ℤ // k ≤ -(N : ℤ)} ⊕ {k : ℤ // (N : ℤ) ≤ k} :=
    { toFun := fun k ↦ if h : k.1 ≤ -(N : ℤ) then Sum.inl ⟨k.1, h⟩
        else Sum.inr ⟨k.1, by rcases le_abs.mp k.2 with hk | hk <;> omega⟩
      invFun := Sum.elim
        (fun k ↦ ⟨k.1, le_abs.mpr (Or.inr (by have := k.2; omega))⟩)
        (fun k ↦ ⟨k.1, le_abs.mpr (Or.inl k.2)⟩)
      left_inv := fun k ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with k | k
        · simp [k.2]
        · have hk : ¬ k.1 ≤ -(N : ℤ) := by have := k.2; omega
          simp [hk] }
  have hsplit : (∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, p k.1) =
      (∑' k : {k : ℤ // k ≤ -(N : ℤ)}, p k.1) + (∑' k : {k : ℤ // (N : ℤ) ≤ k}, p k.1) := by
    rw [← e.symm.tsum_eq]
    exact (hp_sum.comp_injective Subtype.val_injective).tsum_sum
      (hp_sum.comp_injective Subtype.val_injective)
  have hlo := corollary1_lower_tail P d hd_pos hd_lo hβ_bdd hβ_int M β hM hβ hExp
    p₀ hp₀ hinit N hN ht
  have hhi := corollary1_upper_tail P d hd_pos hd_lo hβ_bdd hβ_int M β hM hβ hExp
    p₀ hp₀ hinit N hN ht
  have hS_neg_ne := (icc_neg_weight_sum_pos hd_pos hN).ne'
  have hS_pos_ne := (icc_pos_weight_sum_pos hd_pos hN).ne'
  calc ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, p k.1
      = (∑' k : {k : ℤ // k ≤ -(N : ℤ)}, p k.1) + (∑' k : {k : ℤ // (N : ℤ) ≤ k}, p k.1) :=
        hsplit
    _ ≤ tailBound P d M β p₀ t / _ + tailBound P d M β p₀ t / _ := add_le_add hlo hhi
    _ = tailBound P d M β p₀ t * (_ + _) / (_ * _) := by
        field_simp [hS_neg_ne, hS_pos_ne]; ring

/-- **Corollary 1 specialization for $p_0(0) = 1$** (`L995-L998`): starting at `0`, the initial
weighted prefix sum vanishes and the time-dependent decay term drops out of `tailBound`. -/
theorem corollary1_zero_initial (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hd_pos : ∀ k, 0 < d k) (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hβ_bdd : ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm P d t k))
    (hβ_int : ∀ T ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 T)
    (M β : ℝ) (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s))) :
    let p₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (0 : ℤ) 1
    (∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) = 0 ∧
      (∀ t : ℝ, tailBound P d M β p₀ t =
        M * (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β) ∧
      (∀ N : ℕ, 0 < N → ∀ {t : ℝ}, 0 ≤ t →
        ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, bdpProb P p₀ t k.1 ≤
          (M * (d negOne * P.muBar 0 + d posOne * P.lamBar 0) / β) *
            ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) +
              (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩)) /
            ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) *
              (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩))) := by
  intro p₀
  have hzero : (∑' k : IntNonzero, p₀ k.1 * weightPrefixSum d k) = 0 := by
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    dsimp only [p₀]
    rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 k.2, zero_mul]
  have hsum : Summable fun k : IntNonzero ↦ p₀ k.1 * weightPrefixSum d k := by
    refine summable_zero.congr fun k ↦ ?_
    dsimp only [p₀]
    rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 k.2, zero_mul]
  refine ⟨hzero, fun t ↦ tailBound_single_zero P d M β t, fun N hN {t} ht ↦ ?_⟩
  have hcor := corollary1 P d hd_pos hd_lo hβ_bdd hβ_int M β hM hβ hExp
    p₀ (isProbVec_single 0) hsum N hN ht
  rwa [tailBound_single_zero] at hcor

end CorollaryOne

/-! ### Section 3: Section 3 errata counterexamples and non-vacuity witness -/

section ErrataAndWitness

/-- **Erratum check (`srzk_2021_10_15.tex:832`)**: the intermediate inequality
`2 * ‖z*(t) - z**(t)‖ ≤ ‖D(z*(t) - z**(t))‖` fails for `p₁ = e₁`, `p₂ = e₀`, and `d ≡ 1`:
`2 * ‖reducedVecCLM (p₁ - p₂)‖ = 2`, whereas
`∑' k, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| = 1`. -/
theorem theorem1_intermediate_inequality_erratum :
    let p₁ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (1 : ℤ) 1
    let p₂ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (0 : ℤ) 1
    let d : IntNonzero → ℝ := fun _ ↦ 1
    IsProbVec p₁ ∧ IsProbVec p₂ ∧
      2 * ‖reducedVecCLM (p₁ - p₂)‖ = 2 ∧
      ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| = 1 ∧
      ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| <
        2 * ‖reducedVecCLM (p₁ - p₂)‖ := by
  intro p₁ p₂ d
  have hred : reducedVecCLM (p₁ - p₂) = lp.single 1 posOne 1 := by
    dsimp only [p₁, p₂]
    rw [← posOne_val, map_sub, reducedVecCLM_single_of_ne posOne 1,
      reducedVecCLM_single_zero, sub_zero]
  have hnorm : 2 * ‖reducedVecCLM (p₁ - p₂)‖ = 2 := by
    rw [hred, lp.norm_single zero_lt_one, norm_one]; norm_num
  have hts : (∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k|) = 1 := by
    rw [hred, tsum_eq_single posOne]
    · rw [weightedTailSum_apply, tailSumEntry_of_pos _ (by rw [posOne_val])]
      rw [tsum_eq_single (0 : ℕ)]
      · have h0 : (⟨posOne.1 + (0 : ℕ), by rw [posOne_val]; decide⟩ : IntNonzero) = posOne :=
          Subtype.ext (by dsimp; omega)
        rw [h0, lp.single_apply_self]
        norm_num [d]
      · intro n hn
        exact lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1
          (fun h ↦ hn (by have hv := congrArg Subtype.val h; dsimp at hv; omega))
    · intro k hk
      rw [weightedTailSum_apply, abs_mul, show d k = 1 from rfl, abs_one, one_mul]
      by_cases hkpos : 1 ≤ k.1
      · rw [tailSumEntry_of_pos _ hkpos]
        have h0 : (∑' n : ℕ, lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1
            ⟨k.1 + n, by omega⟩) = 0 := (tsum_congr fun n ↦ by
          refine lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1 fun h ↦ ?_
          have hp := posOne_val
          have hv := congrArg Subtype.val h; dsimp at hv
          have hne : k.1 ≠ 1 := fun h1 ↦ hk (Subtype.ext (h1.trans posOne_val.symm))
          omega).trans tsum_zero
        rw [h0, abs_zero]
      · rw [tailSumEntry_of_neg _ (by have := k.2; omega), abs_neg]
        have h0 : (∑' n : ℕ, lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1
            ⟨k.1 - n, by have := k.2; omega⟩) = 0 := (tsum_congr fun n ↦ by
          refine lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1 fun h ↦ ?_
          have hp := posOne_val
          have hv := congrArg Subtype.val h; dsimp at hv
          omega).trans tsum_zero
        rw [h0, abs_zero]
  refine ⟨isProbVec_single 1, isProbVec_single 0, hnorm, hts, by linarith⟩

/-- **Erratum check (`srzk_2021_10_15.tex:458`)**: at `t = 0`, `p₁ = e₁`, `p₂ = e₀`, `d ≡ 1`,
`‖p₁ - p₂‖ = 2 > 1 = ∑' k, (p₁ k.1 - p₂ k.1) * weightPrefixSum d k` (refuting `\eqref{the1}`
without the factor `2`). -/
theorem theorem1_missing_factor_two_erratum :
    let p₁ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (1 : ℤ) 1
    let p₂ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (0 : ℤ) 1
    let d : IntNonzero → ℝ := fun _ ↦ 1
    IsProbVec p₁ ∧ IsProbVec p₂ ∧
      ‖p₁ - p₂‖ = 2 ∧
      ∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum d k = 1 ∧
      ∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum d k < ‖p₁ - p₂‖ := by
  intro p₁ p₂ d
  have hp_abs : ∀ i : ℤ, |(p₁ - p₂) i| = if i = 0 ∨ i = 1 then 1 else 0 := fun i ↦ by
    dsimp only [p₁, p₂]
    rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rcases eq_or_ne i 1 with rfl | hi1
      · simp
      · simp [hi0, hi1]
  have hnorm : ‖p₁ - p₂‖ = 2 := by
    rw [lpOne_norm_eq_tsum]
    simp_rw [hp_abs]
    rw [tsum_eq_sum (s := ({(0 : ℤ), (1 : ℤ)} : Finset ℤ)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact ite_eq_right (by rintro (rfl | rfl) <;> [exact hi.1 rfl; exact hi.2 rfl])]
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hsum : (∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum d k) = 1 := by
    rw [tsum_eq_single posOne]
    · rw [posOne_val, weightPrefixSum_posOne]
      dsimp only [p₁, p₂, d]
      rw [lp.single_apply_self,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 (by decide)]
      norm_num
    · intro k hk
      have hk1 : k.1 ≠ 1 := fun h ↦ hk (Subtype.ext (h.trans posOne_val.symm))
      dsimp only [p₁, p₂]
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hk1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 k.2, sub_zero, zero_mul]
  refine ⟨isProbVec_single 1, isProbVec_single 0, hnorm, hsum, by linarith⟩

/-- Exponential weight sequence `d_k = 2 ^ (|k| - 1)` for `k ∈ ℤ \ {0}`. -/
def geomWeightSeq (k : IntNonzero) : ℝ := (2 : ℝ) ^ (k.1.natAbs - 1)

theorem geomWeightSeq_def :
    geomWeightSeq = fun k : IntNonzero ↦ (2 : ℝ) ^ (k.1.natAbs - 1) := by rfl

@[simp, grind =]
theorem geomWeightSeq_apply (k : IntNonzero) :
    geomWeightSeq k = (2 : ℝ) ^ (k.1.natAbs - 1) := by rfl

theorem geomWeightSeq_ge_one (k : IntNonzero) : 1 ≤ geomWeightSeq k := by
  rw [geomWeightSeq_apply]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem geomWeightSeq_pos (k : IntNonzero) : 0 < geomWeightSeq k :=
  zero_lt_one.trans_le (geomWeightSeq_ge_one k)

theorem geomWeightSeq_posOne : geomWeightSeq posOne = 1 := by
  rw [geomWeightSeq_apply, posOne_val]; norm_num

theorem geomWeightSeq_negOne : geomWeightSeq negOne = 1 := by
  rw [geomWeightSeq_apply, negOne_val]; norm_num

theorem iInf_geomWeightSeq : ⨅ k : IntNonzero, geomWeightSeq k = 1 := by
  have : Nonempty IntNonzero := nonempty_intNonzero
  have hbdd : BddBelow (Set.range geomWeightSeq) :=
    ⟨1, Set.forall_mem_range.2 geomWeightSeq_ge_one⟩
  exact le_antisymm ((ciInf_le hbdd posOne).trans_eq geomWeightSeq_posOne)
    (le_ciInf geomWeightSeq_ge_one)

private def inwardStepBDP (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) : BilateralBDP :=
  BilateralBDP.ofContinuous
    (fun _ i ↦ if i < 0 then 2 else if i = 0 then c else 0)
    (fun _ i ↦ if 0 < i then 2 else if i = 0 then c else 0)
    (fun i ↦ if i < 0 then 2 else if i = 0 then c else 0)
    (fun i ↦ if 0 < i then 2 else if i = 0 then c else 0)
    2
    (fun _ _ i ↦ by split_ifs <;> linarith)
    (fun _ _ i ↦ by split_ifs <;> linarith)
    (fun _ _ i ↦ le_rfl)
    (fun _ _ i ↦ le_rfl)
    (fun i ↦ by split_ifs <;> linarith)
    (fun i ↦ by split_ifs <;> linarith)
    (by norm_num)
    (fun _ ↦ continuousOn_const)
    (fun _ ↦ continuousOn_const)

private lemma inwardStepBDP_betaStarStar (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (t : ℝ) :
    betaStarStar (inwardStepBDP c hc0 hc2) geomWeightSeq t = 1 := by
  have hterm : ∀ k : IntNonzero,
      betaStarStarTerm (inwardStepBDP c hc0 hc2) geomWeightSeq t k =
        if |k.1| = 1 then 2 else 1 := fun k ↦ by
    rcases lt_or_gt_of_ne k.2 with hkneg | hkpos
    · rcases eq_or_lt_of_le (show k.1 ≤ -1 by omega) with hk1 | hklt
      · have hkeq : k = negOne := Subtype.ext (hk1.trans negOne_val.symm)
        subst hkeq
        rw [betaStarStarTerm_negOne, negOne_val]
        simp [inwardStepBDP]
      · rw [betaStarStarTerm_lt_negOne _ _ _ hklt, ite_eq_right (by rw [abs_of_neg hkneg]; omega)]
        simp only [inwardStepBDP, BilateralBDP.ofContinuous_lam, BilateralBDP.ofContinuous_mu]
        rw [ite_eq_left hkneg, ite_eq_right (by omega : ¬ 0 < k.1 + 1),
          ite_eq_right (by omega : k.1 + 1 ≠ 0), ite_eq_left (by omega : k.1 + 1 < 0),
          ite_eq_right (by omega : ¬ 0 < k.1), ite_eq_right (by omega : k.1 ≠ 0)]
        have hexp : geomWeightSeq ⟨k.1 + 1, by omega⟩ / geomWeightSeq k = 1 / 2 := by
          rw [geomWeightSeq_apply, geomWeightSeq_apply,
            show k.1.natAbs - 1 = (k.1 + 1).natAbs - 1 + 1 by omega, pow_succ]
          field_simp
        rw [hexp]; norm_num
    · rcases eq_or_lt_of_le (show 1 ≤ k.1 by omega) with hk1 | hkgt
      · have hkeq : k = posOne := Subtype.ext (hk1.symm.trans posOne_val.symm)
        subst hkeq
        rw [betaStarStarTerm_posOne, posOne_val]
        simp [inwardStepBDP]
      · rw [betaStarStarTerm_gt_posOne _ _ _ hkgt, ite_eq_right (by rw [abs_of_pos hkpos]; omega)]
        simp only [inwardStepBDP, BilateralBDP.ofContinuous_lam, BilateralBDP.ofContinuous_mu]
        rw [ite_eq_right (by omega : ¬ k.1 - 1 < 0), ite_eq_right (by omega : k.1 - 1 ≠ 0),
          ite_eq_left hkpos, ite_eq_right (by omega : ¬ k.1 < 0),
          ite_eq_right (by omega : k.1 ≠ 0), ite_eq_left (by omega : 0 < k.1 - 1)]
        have hexp : geomWeightSeq ⟨k.1 - 1, by omega⟩ / geomWeightSeq k = 1 / 2 := by
          rw [geomWeightSeq_apply, geomWeightSeq_apply,
            show k.1.natAbs - 1 = (k.1 - 1).natAbs - 1 + 1 by omega, pow_succ]
          field_simp
        rw [hexp]; norm_num
  have hbdd : BddBelow (Set.range (betaStarStarTerm (inwardStepBDP c hc0 hc2) geomWeightSeq t)) :=
    ⟨1, Set.forall_mem_range.2 fun k ↦ by rw [hterm]; split_ifs <;> norm_num⟩
  refine le_antisymm ?_ (le_betaStarStar _ _ _ fun k ↦ by rw [hterm]; split_ifs <;> norm_num)
  have h2 := betaStarStar_le (inwardStepBDP c hc0 hc2) geomWeightSeq t hbdd ⟨2, by decide⟩
  rwa [hterm, ite_eq_right (by decide)] at h2

private lemma inwardStepBDP_bdd (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ∀ t ≥ 0,
      BddBelow (Set.range fun k ↦ betaStarStarTerm (inwardStepBDP c hc0 hc2) geomWeightSeq t k) :=
  fun t _ ↦ ⟨1, Set.forall_mem_range.2 fun k ↦ by
    have h := inwardStepBDP_betaStarStar c hc0 hc2 t
    by_cases hb : BddBelow (Set.range fun j ↦
        betaStarStarTerm (inwardStepBDP c hc0 hc2) geomWeightSeq t j)
    · exact h ▸ betaStarStar_le (inwardStepBDP c hc0 hc2) geomWeightSeq t hb k
    · exfalso; rw [betaStarStar_def, Real.iInf_of_not_bddBelow hb] at h; norm_num at h⟩

private lemma inwardStepBDP_int (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ∀ T ≥ 0,
      IntervalIntegrable (betaStarStar (inwardStepBDP c hc0 hc2) geomWeightSeq) volume 0 T :=
  fun _ _ ↦ (intervalIntegrable_const (c := (1 : ℝ))).congr fun t _ ↦
    (inwardStepBDP_betaStarStar c hc0 hc2 t).symm

private lemma inwardStepBDP_div (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, betaStarStar (inwardStepBDP c hc0 hc2) geomWeightSeq u)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_) tendsto_id
  have hint : ∫ u in (0 : ℝ)..t, betaStarStar (inwardStepBDP c hc0 hc2) geomWeightSeq u = t := by
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦
      inwardStepBDP_betaStarStar c hc0 hc2 u)]
    simp
  exact hint.ge

private lemma inwardStepBDP_exp (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ∀ s t, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar (inwardStepBDP c hc0 hc2) geomWeightSeq τ) ≤
        1 * Real.exp (-1 * (t - s)) := fun s t _ _ ↦ by
  have hint : ∫ τ in s..t, betaStarStar (inwardStepBDP c hc0 hc2) geomWeightSeq τ = t - s := by
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦
      inwardStepBDP_betaStarStar c hc0 hc2 τ)]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hint]
  linarith [show Real.exp (-(t - s)) = 1 * Real.exp (-1 * (t - s)) by ring_nf]

/-- Bilateral BDP with inward drift `2` toward `0` and `lamBar 0 = muBar 0 = 0`. -/
def absorbingZeroBDP : BilateralBDP := inwardStepBDP 0 le_rfl (by norm_num)

@[simp]
theorem absorbingZeroBDP_lam (t : ℝ) (i : ℤ) :
    absorbingZeroBDP.lam t i = if i < 0 then 2 else 0 := by
  dsimp only [absorbingZeroBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_lam]
  split_ifs <;> rfl

@[simp]
theorem absorbingZeroBDP_mu (t : ℝ) (i : ℤ) :
    absorbingZeroBDP.mu t i = if 0 < i then 2 else 0 := by
  dsimp only [absorbingZeroBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_mu]
  split_ifs <;> rfl

@[simp]
theorem absorbingZeroBDP_lamBar (i : ℤ) :
    absorbingZeroBDP.lamBar i = if i < 0 then 2 else 0 := by
  dsimp only [absorbingZeroBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_lamBar]
  split_ifs <;> rfl

@[simp]
theorem absorbingZeroBDP_muBar (i : ℤ) :
    absorbingZeroBDP.muBar i = if 0 < i then 2 else 0 := by
  dsimp only [absorbingZeroBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_muBar]
  split_ifs <;> rfl

@[simp]
theorem absorbingZeroBDP_delta : absorbingZeroBDP.delta = 2 := by
  dsimp only [absorbingZeroBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_delta]

/-- **Full-hypotheses erratum witness (`srzk_2021_10_15.tex:458`)**: on `absorbingZeroBDP` with
weights `geomWeightSeq` (satisfying every hypothesis of `theorem1`), starting from `p₁ = e₁` and
`p₂ = e₀` at `t = 0` yields `‖p₁(0) - p₂(0)‖ = 2 > 1`, refuting `\eqref{the1}` without factor `2`.
-/
theorem theorem1_missing_factor_two_witness :
    let p₁ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (1 : ℤ) 1
    let p₂ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (0 : ℤ) 1
    (⨅ k : IntNonzero, geomWeightSeq k = 1) ∧
      Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, betaStarStar absorbingZeroBDP geomWeightSeq u)
        atTop atTop ∧
      ‖bdpProb absorbingZeroBDP p₁ 0 - bdpProb absorbingZeroBDP p₂ 0‖ = 2 ∧
      Real.exp (-∫ u in (0 : ℝ)..0, betaStarStar absorbingZeroBDP geomWeightSeq u) *
        ∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum geomWeightSeq k = 1 ∧
      Real.exp (-∫ u in (0 : ℝ)..0, betaStarStar absorbingZeroBDP geomWeightSeq u) *
        ∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum geomWeightSeq k <
        ‖bdpProb absorbingZeroBDP p₁ 0 - bdpProb absorbingZeroBDP p₂ 0‖ := by
  intro p₁ p₂
  have herr := theorem1_missing_factor_two_erratum
  have hnorm : ‖bdpProb absorbingZeroBDP p₁ 0 - bdpProb absorbingZeroBDP p₂ 0‖ = 2 := by
    rw [bdpProb_zero, bdpProb_zero]; exact herr.2.2.1
  have hsum : (∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum geomWeightSeq k) = 1 := by
    rw [tsum_eq_single posOne]
    · rw [posOne_val, weightPrefixSum_posOne, geomWeightSeq_posOne]
      dsimp only [p₁, p₂]
      rw [lp.single_apply_self,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 (by decide)]
      norm_num
    · intro k hk
      have hk1 : k.1 ≠ 1 := fun h ↦ hk (Subtype.ext (h.trans posOne_val.symm))
      dsimp only [p₁, p₂]
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hk1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 k.2, sub_zero, zero_mul]
  have hrhs : Real.exp (-∫ u in (0 : ℝ)..0, betaStarStar absorbingZeroBDP geomWeightSeq u) *
      ∑' k : IntNonzero, (p₁ k.1 - p₂ k.1) * weightPrefixSum geomWeightSeq k = 1 := by
    rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul, hsum]
  exact ⟨iInf_geomWeightSeq, inwardStepBDP_div 0 le_rfl (by norm_num), hnorm, hrhs, by linarith⟩

/-- **Erratum check (`srzk_2021_10_15.tex:868,968,979`)**: at `t = 0`, `N = 1`, `p₀ = e₂`,
`d ≡ 1`, `M = 1`, `β = 1`, `lamBar 0 = 0`, `muBar 0 = 0`, replacing the infinite initial sum in
`\eqref{corol1}` by the finite sum over `k ∈ [-N, N] \ {0}` yields RHS `= 0 < 1 = Pr(|X(0)| ≥ 1)`.
-/
theorem corollary1_finite_initial_sum_erratum :
    let p₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (2 : ℤ) 1
    let d : IntNonzero → ℝ := fun _ ↦ 1
    let M : ℝ := 1
    let β : ℝ := 1
    let N : ℕ := 1
    let rhsFinite : ℝ :=
      M * (Real.exp (-β * 0) *
          (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            if hk : k = 0 then 0 else p₀ k * weightPrefixSum d ⟨k, hk⟩) +
          (d negOne * 0 + d posOne * 0) / β) *
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) +
          (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩)) /
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) *
          (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else d ⟨j, hj⟩))
    IsProbVec p₀ ∧
      ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, p₀ k.1 = 1 ∧
      rhsFinite = 0 ∧
      rhsFinite < ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, p₀ k.1 := by
  intro p₀ d M β N rhsFinite
  have hlhs : (∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, p₀ k.1) = 1 := by
    let k₂ : {k : ℤ // (N : ℤ) ≤ |k|} := ⟨2, by simp [N]⟩
    rw [tsum_eq_single k₂]
    · simp [p₀, k₂]
    · intro k hk
      have hk2 : k.1 ≠ 2 := fun h ↦ hk (Subtype.ext h)
      exact lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hk2
  have hsum_zero : (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      if hk : k = 0 then 0 else p₀ k * weightPrefixSum d ⟨k, hk⟩) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_icc := Finset.mem_Icc.mp hk
    split_ifs with hk0
    · rfl
    · have hk2 : k ≠ 2 := by dsimp [N] at hk_icc; omega
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hk2, zero_mul]
  have hrhs : rhsFinite = 0 := by
    dsimp only [rhsFinite]
    rw [hsum_zero]
    simp [M, β, N]
  exact ⟨isProbVec_single 2, hlhs, hrhs, by linarith⟩

/-- **Full-hypotheses erratum witness (`srzk_2021_10_15.tex:868,968,979`)**: on
`absorbingZeroBDP` with `geomWeightSeq`, `M = 1`, `β = 1`, `N = 1`, `t = 0`, and `p₀ = e₂`, all
hypotheses of Corollary 1 hold with `lamBar 0 = muBar 0 = 0`, while the finite initial-sum RHS
of `\eqref{corol1}` equals `0 < 1 = Pr(|X(0)| ≥ 1)`. -/
theorem corollary1_finite_initial_sum_witness :
    let p₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (2 : ℤ) 1
    let N : ℕ := 1
    let rhsFinite : ℝ :=
      1 * (Real.exp (-1 * 0) *
          (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            if hk : k = 0 then 0 else p₀ k * weightPrefixSum geomWeightSeq ⟨k, hk⟩) +
          (geomWeightSeq negOne * absorbingZeroBDP.muBar 0 +
            geomWeightSeq posOne * absorbingZeroBDP.lamBar 0) / 1) *
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1),
            if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩) +
          (∑ j ∈ Finset.Icc (1 : ℤ) N,
            if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩)) /
        ((∑ j ∈ Finset.Icc (-(N : ℤ)) (-1),
            if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩) *
          (∑ j ∈ Finset.Icc (1 : ℤ) N,
            if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩))
    (∀ t ≥ 0, betaStarStar absorbingZeroBDP geomWeightSeq t = 1) ∧
      (∀ s t, 0 ≤ s → s ≤ t →
        Real.exp (-∫ τ in s..t, betaStarStar absorbingZeroBDP geomWeightSeq τ) ≤
          1 * Real.exp (-1 * (t - s))) ∧
      ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, bdpProb absorbingZeroBDP p₀ 0 k.1 = 1 ∧
      rhsFinite = 0 ∧
      rhsFinite < ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, bdpProb absorbingZeroBDP p₀ 0 k.1 := by
  intro p₀ N rhsFinite
  have herr := corollary1_finite_initial_sum_erratum
  have hlhs : (∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, bdpProb absorbingZeroBDP p₀ 0 k.1) = 1 := by
    simp_rw [bdpProb_zero]; exact herr.2.1
  have hsum_zero : (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      if hk : k = 0 then 0 else p₀ k * weightPrefixSum geomWeightSeq ⟨k, hk⟩) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_icc := Finset.mem_Icc.mp hk
    split_ifs with hk0
    · rfl
    · have hk2 : k ≠ 2 := by dsimp [N] at hk_icc; omega
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hk2, zero_mul]
  have hrhs : rhsFinite = 0 := by
    dsimp only [rhsFinite]
    rw [hsum_zero, absorbingZeroBDP_muBar, absorbingZeroBDP_lamBar]
    simp [N]
  exact ⟨fun t _ ↦ inwardStepBDP_betaStarStar 0 le_rfl (by norm_num) t,
    inwardStepBDP_exp 0 le_rfl (by norm_num), hlhs, hrhs, by linarith⟩

/-- **Sign-error check (`srzk_2021_10_15.tex:622`)**: the Cauchy product coefficients of
$P_L(z) P_U(z) = (-\sum_{i=0}^\infty z^i)(\sum_{i=0}^\infty z^i)$ satisfy
$\sum_{a=0}^n (-1)\cdot 1 = -(n+1) \ne n+1$, supplementing
`semicirculant_power_series_sign_erratum` in `SemigroupTransform.lean`. -/
theorem semicirculant_power_series_cauchy_ne (n : ℕ) :
    (∑ _ ∈ Finset.range (n + 1), (-1 : ℝ) * 1) = -((n : ℝ) + 1) ∧
      -((n : ℝ) + 1) ≠ (n : ℝ) + 1 := by
  have hsum : (∑ _ ∈ Finset.range (n + 1), (-1 : ℝ) * 1) = -((n : ℝ) + 1) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hsum, by linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]⟩

/-- Non-absorbing inward-drifting BDP (`λ_i = 2` for `i < 0`, `μ_i = 2` for `i > 0`, and
`λ_0 = μ_0 = 1`). -/
def irreducibleDriftBDP : BilateralBDP := inwardStepBDP 1 zero_le_one (by norm_num)

@[simp]
theorem irreducibleDriftBDP_lamBar (i : ℤ) :
    irreducibleDriftBDP.lamBar i = if i < 0 then 2 else if i = 0 then 1 else 0 := by
  dsimp only [irreducibleDriftBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_lamBar]

@[simp]
theorem irreducibleDriftBDP_muBar (i : ℤ) :
    irreducibleDriftBDP.muBar i = if 0 < i then 2 else if i = 0 then 1 else 0 := by
  dsimp only [irreducibleDriftBDP, inwardStepBDP]
  rw [BilateralBDP.ofContinuous_muBar]

/-- **Non-vacuity sanity witness**: on `irreducibleDriftBDP` with `geomWeightSeq`, all
hypotheses of `theorem1`, `theorem1_bound`, `corollary1`, and `corollary1_zero_initial` hold
jointly with `M = 1` and `β = 1`, giving weak ergodicity and the explicit tail bound
`Pr(|X(t)| ≥ 1) ≤ 4` for `X(0) = 0`. -/
theorem convergence_nonvacuity_witness (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₀ : IsProbVec p₀) :
    Tendsto (fun t ↦ ‖bdpProb irreducibleDriftBDP p₀ t -
      bdpProb irreducibleDriftBDP (lp.single 1 (0 : ℤ) 1) t‖) atTop (𝓝 0) ∧
    (∀ t ≥ 0, ∑' k : {k : ℤ // (1 : ℤ) ≤ |k|},
      bdpProb irreducibleDriftBDP (lp.single 1 (0 : ℤ) 1) t k.1 ≤ 4) := by
  refine ⟨theorem1_weakErgodicity irreducibleDriftBDP geomWeightSeq geomWeightSeq_pos
    iInf_geomWeightSeq (inwardStepBDP_bdd 1 zero_le_one (by norm_num))
    (inwardStepBDP_int 1 zero_le_one (by norm_num))
    (inwardStepBDP_div 1 zero_le_one (by norm_num))
    p₀ (lp.single 1 (0 : ℤ) 1) hp₀ (isProbVec_single 0), fun t ht ↦ ?_⟩
  have hcor := (corollary1_zero_initial irreducibleDriftBDP geomWeightSeq geomWeightSeq_pos
    ⟨1, zero_lt_one, geomWeightSeq_ge_one⟩ (inwardStepBDP_bdd 1 zero_le_one (by norm_num))
    (inwardStepBDP_int 1 zero_le_one (by norm_num)) 1 1 zero_lt_one zero_lt_one
    (inwardStepBDP_exp 1 zero_le_one (by norm_num))).2.2 1 zero_lt_one ht
  have hSneg : (∑ j ∈ Finset.Icc (-(1 : ℕ) : ℤ) (-1),
      if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩) = 1 := by
    simp [Finset.Icc_self]
  have hSpos : (∑ j ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
      if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩) = 1 := by
    simp [Finset.Icc_self]
  have hnum : (1 * (geomWeightSeq negOne * irreducibleDriftBDP.muBar 0 +
      geomWeightSeq posOne * irreducibleDriftBDP.lamBar 0) / 1) *
      ((∑ j ∈ Finset.Icc (-(1 : ℕ) : ℤ) (-1),
          if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩) +
        (∑ j ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
          if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩)) /
      ((∑ j ∈ Finset.Icc (-(1 : ℕ) : ℤ) (-1),
          if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩) *
        (∑ j ∈ Finset.Icc (1 : ℤ) (1 : ℕ),
          if hj : j = 0 then 0 else geomWeightSeq ⟨j, hj⟩)) = 4 := by
    rw [hSneg, hSpos, geomWeightSeq_negOne, geomWeightSeq_posOne,
      irreducibleDriftBDP_muBar, irreducibleDriftBDP_lamBar]
    norm_num
  exact hcor.trans_eq hnum

end ErrataAndWitness

end Papers.arxiv_2110_02191
