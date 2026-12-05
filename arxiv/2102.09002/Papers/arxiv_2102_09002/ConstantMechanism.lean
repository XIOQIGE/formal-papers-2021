module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09002.Defs
public import Papers.arxiv_2102_09002.TailInequalities
import Papers.arxiv_2102_09002.ReverseChernoff
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Section 3: Analysis of the Constant Mechanism

This module formalizes Section 3 of Caragiannis, Christodoulou, and Protopapas
(`arXiv:2102.09002`, `main.tex:567-614`) together with the direct comparison for AVD on opinion
poll inputs (`main.tex:625`):

- **Theorem 5 (`\label{UB:constant}`)**: On any opinion poll instance with `n + 1` nodes, the
  constant mechanism selecting a maximum expected in-degree node has expected additive
  approximation at most `3 + √(n ln n) = O(√(n ln n))`.
- **AVD opinion-poll upper bound (`main.tex:625`)**: The same `3 + √(n ln n) = O(√(n ln n))`
  upper bound carries over to `avd t`.
- **Theorem 6 (`\label{LB:GeneralmodelLB}`)**: On uniform instances with `p = 1/2` and `n ≥ 80`,
  the constant mechanism with any default winner has expected additive approximation at least
  `(1 / 6) √(n ln n) = Ω(√(n ln n))`.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

public section

/-! ### Theorem 5: Constant mechanism upper bound on opinion poll inputs -/

/-- Explicit non-asymptotic upper bound for Theorem 5 (`\label{UB:constant}`, `main.tex:578-591`):
on any opinion poll instance over a finite nonempty vertex set `V` with `n = |V| - 1`, if `t`
maximizes expected in-degree then the constant mechanism `constMech t` has expected additive
approximation at most `3 + √(n ln n)`. -/
theorem constantMechanism_expectedAdditiveApprox_le {V : Type*} [Fintype V]
    [Nonempty V] (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, IsProbabilityMeasure (P i)]
    (t : V)
    (ht : ∀ v : V,
      (∫ G, (inDegree G v : ℝ) ∂opinionPollMeasure P) ≤
        (∫ G, (inDegree G t : ℝ) ∂opinionPollMeasure P)) :
    expectedAdditiveApprox (opinionPollMeasure P) (constMech t) ≤
      3 + Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) * Real.log (Fintype.card V - 1 : ℕ)) := by
  classical
  set n : ℕ := Fintype.card V - 1
  set μP : Measure (NominationProfile V) := opinionPollMeasure P
  have hcard : Fintype.card V = n + 1 := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  by_cases hn2 : n < 2
  · have hmax : ∀ G : NominationProfile V, (additiveApprox (constMech t) G : ℝ) ≤ 1 := fun G ↦ by
      have h1 : additiveApprox (constMech t) G ≤ maxInDegree G :=
        additiveApprox_le_maxInDegree (constMech t) G
      have h2 : maxInDegree G ≤ n := maxInDegree_le_card_sub_one G
      have h3 : additiveApprox (constMech t) G ≤ 1 := by omega
      exact_mod_cast h3
    have hint : expectedAdditiveApprox μP (constMech t) ≤ 1 := by
      rw [expectedAdditiveApprox_eq_integral]
      calc (∫ G, (additiveApprox (constMech t) G : ℝ) ∂μP)
          ≤ ∫ _G, (1 : ℝ) ∂μP :=
            integral_mono Integrable.of_finite (integrable_const 1) hmax
        _ = 1 := by simp
    have hsq : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    linarith
  push Not at hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  set ν : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hν_nn : 0 ≤ ν := Real.sqrt_nonneg _
  set μ : V → ℝ := fun v ↦ ∫ G, (inDegree G v : ℝ) ∂μP
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have htail : ∀ v : V, μP.real {G | μ v + ν ≤ (inDegree G v : ℝ)} ≤ 2 / ((n : ℝ) ^ 2) := by
    intro v
    let s : Finset V := Finset.univ.erase v
    have hs_card : s.card = n := by simp [s, n, Finset.card_erase_of_mem]
    have hdeg : ∀ G : NominationProfile V,
        (inDegree G v : ℝ) = ∑ u ∈ s, edgeIndicator G u v := fun G ↦ by
      rw [inDegree_eq_inDegreeOn_erase, inDegreeOn_cast_eq_sum]
    have hμ_eq : μ v = ∑ u ∈ s, ∫ G, edgeIndicator G u v ∂μP := by
      simp only [μ, hdeg]
      exact integral_finsetSum s fun _ _ ↦ Integrable.of_finite
    have hhoeff := hoeffding_inequality (P := μP) (s := s)
      (X := fun u G ↦ edgeIndicator G u v)
      (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (1 : ℝ))
      (iIndepFun_inEdgeIndicator_opinionPoll P v)
      (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
      (fun u _ ↦ Filter.Eventually.of_forall fun G ↦ edgeIndicator_mem_Icc G u v)
      hν_nn
    have hsum_sq : (∑ _u ∈ s, ((1 : ℝ) - 0) ^ 2) = (n : ℝ) := by
      simp [hs_card]
    have hhoeff2 := hhoeff.2
    rw [hsum_sq, hhoeff.1] at hhoeff2
    have hsub : {G : NominationProfile V | μ v + ν ≤ (inDegree G v : ℝ)} ⊆
        {G | ν ≤ |(∑ u ∈ s, edgeIndicator G u v) - ∑ u ∈ s, ∫ G', edgeIndicator G' u v ∂μP|} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      rw [← hdeg G, ← hμ_eq]
      exact (le_sub_iff_add_le'.mpr hG).trans (le_abs_self _)
    have hexp : Real.exp (-(2 * ν ^ 2) / (n : ℝ)) = 1 / ((n : ℝ) ^ 2) := by
      have hν2 : ν ^ 2 = (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)
      rw [hν2]
      have harg :
          -(2 * ((n : ℝ) * Real.log (n : ℝ))) / (n : ℝ) = -((2 : ℕ) * Real.log (n : ℝ)) := by
        push_cast; field_simp [ne_of_gt hn_pos]
      rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    calc μP.real {G | μ v + ν ≤ (inDegree G v : ℝ)}
        ≤ μP.real {G | ν ≤ |(∑ u ∈ s, edgeIndicator G u v) -
            ∑ u ∈ s, ∫ G', edgeIndicator G' u v ∂μP|} :=
          measureReal_mono hsub (measure_ne_top μP _)
      _ ≤ 2 * Real.exp (-(2 * ν ^ 2) / (n : ℝ)) := hhoeff2
      _ = 2 / ((n : ℝ) ^ 2) := by rw [hexp]; ring
  set E : Set (NominationProfile V) := {G | μ t + ν ≤ (maxInDegree G : ℝ)}
  have hE_sub : E ⊆ ⋃ v ∈ (Finset.univ : Finset V), {G | μ v + ν ≤ (inDegree G v : ℝ)} := by
    intro G hG
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hG ⊢
    obtain ⟨v, hv⟩ := exists_inDegree_eq_maxInDegree G
    refine ⟨v, ?_⟩
    rw [hv]
    have htv : μ v ≤ μ t := ht v
    linarith
  have hE_prob : μP.real E ≤ 3 / (n : ℝ) := by
    calc μP.real E
        ≤ μP.real (⋃ v ∈ (Finset.univ : Finset V), {G | μ v + ν ≤ (inDegree G v : ℝ)}) :=
          measureReal_mono hE_sub (measure_ne_top μP _)
      _ ≤ ∑ v ∈ (Finset.univ : Finset V), μP.real {G | μ v + ν ≤ (inDegree G v : ℝ)} :=
          measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 / ((n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun v _ ↦ htail v
      _ = ((n + 1 : ℕ) : ℝ) * (2 / ((n : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ 3 / (n : ℝ) := by
          have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          push_cast
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith
  have hpt : ∀ G : NominationProfile V,
      (maxInDegree G : ℝ) ≤
        (μ t + ν) + (n : ℝ) * E.indicator (1 : NominationProfile V → ℝ) G := fun G ↦ by
    by_cases hG : G ∈ E
    · simp only [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
      have hle : (maxInDegree G : ℝ) ≤ (n : ℝ) := by exact_mod_cast maxInDegree_le_card_sub_one G
      linarith [hμ_nn t]
    · simp only [Set.indicator_of_notMem hG, mul_zero, add_zero]
      simp only [E, Set.mem_ofPred_eq, not_le] at hG
      exact le_of_lt hG
  have hint_max : (∫ G, (maxInDegree G : ℝ) ∂μP) ≤ μ t + ν + 3 := by
    have h1 : (∫ G, (maxInDegree G : ℝ) ∂μP) ≤
        ∫ G, ((μ t + ν) + (n : ℝ) * E.indicator (1 : NominationProfile V → ℝ) G) ∂μP :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    have h2 : (∫ G, ((μ t + ν) + (n : ℝ) * E.indicator (1 : NominationProfile V → ℝ) G) ∂μP) =
        (μ t + ν) + (n : ℝ) * μP.real E := by
      rw [integral_add (integrable_const _) (Integrable.const_mul Integrable.of_finite _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator_one MeasurableSet.of_discrete]
    have h3 : (n : ℝ) * μP.real E ≤ 3 := by
      calc (n : ℝ) * μP.real E ≤ (n : ℝ) * (3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hE_prob hn_pos.le
        _ = 3 := mul_div_cancel₀ 3 (ne_of_gt hn_pos)
    linarith
  rw [expectedAdditiveApprox_eq_sub]
  simp_rw [constMech_apply]
  change (∫ G, (maxInDegree G : ℝ) ∂μP) - μ t ≤ 3 + ν
  linarith

/-- **Theorem 5 (`\label{UB:constant}`, `main.tex:578-591`)**:
For opinion poll inputs over `n + 1` nodes (`n ≥ 2`), the constant mechanism using a node of
maximum expected in-degree as the default winner has expected additive approximation
`O(√(n ln n))` (explicitly `≤ 4 √(n ln n)`). -/
theorem constantMechanism_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (P : ∀ i : Fin (n + 1), Measure (OutVotes (Fin (n + 1)) i))
        [∀ i, IsProbabilityMeasure (P i)] (t : Fin (n + 1)),
        (∀ v : Fin (n + 1),
          (∫ G, (inDegree G v : ℝ) ∂opinionPollMeasure P) ≤
            (∫ G, (inDegree G t : ℝ) ∂opinionPollMeasure P)) →
        expectedAdditiveApprox (opinionPollMeasure P) (constMech t) ≤
          C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  refine ⟨4, by norm_num, fun n hn P _ t ht ↦ ?_⟩
  have h := constantMechanism_expectedAdditiveApprox_le P t ht
  simp only [Fintype.card_fin, add_tsub_cancel_right] at h
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hprod : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hprod
  linarith

/-! ### Opinion poll upper bound for AVD (`main.tex:625`) -/

/-- Explicit opinion poll upper bound for AVD (`main.tex:625`): since the AVD winner's in-degree
is never below the default node's in-degree, AVD inherits the `3 + √(n ln n)` upper bound from
the constant mechanism. -/
theorem avd_opinionPoll_expectedAdditiveApprox_le {V : Type*} [Fintype V]
    [Nonempty V] (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, IsProbabilityMeasure (P i)]
    (t : V)
    (ht : ∀ v : V,
      (∫ G, (inDegree G v : ℝ) ∂opinionPollMeasure P) ≤
        (∫ G, (inDegree G t : ℝ) ∂opinionPollMeasure P)) :
    expectedAdditiveApprox (opinionPollMeasure P) (avd t) ≤
      3 + Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) * Real.log (Fintype.card V - 1 : ℕ)) :=
  (expectedAdditiveApprox_avd_le_constMech (opinionPollMeasure P) t).trans
    (constantMechanism_expectedAdditiveApprox_le P t ht)

/-- Asymptotic opinion poll upper bound for AVD (`main.tex:625`): `O(√(n ln n))` when the default
winner maximizes expected in-degree. -/
theorem avd_opinionPoll_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (P : ∀ i : Fin (n + 1), Measure (OutVotes (Fin (n + 1)) i))
        [∀ i, IsProbabilityMeasure (P i)] (t : Fin (n + 1)),
        (∀ v : Fin (n + 1),
          (∫ G, (inDegree G v : ℝ) ∂opinionPollMeasure P) ≤
            (∫ G, (inDegree G t : ℝ) ∂opinionPollMeasure P)) →
        expectedAdditiveApprox (opinionPollMeasure P) (avd t) ≤
          C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := constantMechanism_upper_bound
  exact ⟨C, hC, fun n hn P _ t ht ↦
    (expectedAdditiveApprox_avd_le_constMech (opinionPollMeasure P) t).trans (hbound n hn P t ht)⟩

/-! ### Theorem 6: Constant mechanism lower bound on uniform inputs -/

/-- Auxiliary elementary bound: for `n ≥ 80`, `Real.log n / (6 * n) ≤ 1 / 100`. -/
private theorem log_div_six_mul_le_one_hundredth {n : ℕ} (hn : 80 ≤ n) :
    Real.log (n : ℝ) / (6 * (n : ℝ)) ≤ 1 / 100 := by
  have hnr : (80 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog80 : Real.log 80 ≤ 9 / 2 := by
    have hpow : (80 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 9 := by
      calc (80 : ℝ) ^ 2 ≤ (2.7182 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
    have hexp9 : (80 : ℝ) ≤ Real.exp (9 / 2) := by
      have hsq : (80 : ℝ) ^ 2 ≤ (Real.exp (9 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h9 : ((2 : ℕ) : ℝ) * (9 / 2 : ℝ) = 9 := by norm_num
        rw [h9]
        simpa [← Real.exp_nat_mul] using hpow
      exact le_of_sq_le_sq hsq (Real.exp_pos _).le
    calc Real.log 80 ≤ Real.log (Real.exp (9 / 2)) := Real.log_le_log (by norm_num) hexp9
      _ = 9 / 2 := Real.log_exp _
  have hlog_n : Real.log (n : ℝ) ≤ Real.log 80 + (n : ℝ) / 80 - 1 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 80))
    rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hsub
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Explicit non-asymptotic lower bound for Theorem 6 (`\label{LB:GeneralmodelLB}`,
`main.tex:595-614`): on a uniform prior with `p = 1/2` over `n + 1` nodes (`n ≥ 80`), the constant
mechanism with any default winner `t` has expected additive approximation at least
`(1 / 6) √(n ln n)`. -/
theorem constantMechanism_uniform_expectedAdditiveApprox_ge {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hn : 80 ≤ Fintype.card V - 1) (t : V) :
    (1 / 6 : ℝ) * Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) * Real.log (Fintype.card V - 1 : ℕ)) ≤
      expectedAdditiveApprox (uniformMeasure halfI) (constMech t) := by
  classical
  set n : ℕ := Fintype.card V - 1
  set μU : Measure (NominationProfile V) := uniformMeasure halfI
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set δ : ℝ := Real.sqrt (Real.log (n : ℝ) / (6 * (n : ℝ)))
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ1 : δ ≤ 1 / 10 := by
    have hsq : Real.log (n : ℝ) / (6 * (n : ℝ)) ≤ (1 / 10 : ℝ) ^ 2 := by
      have := log_div_six_mul_le_one_hundredth hn
      linarith
    calc δ ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / 10 := Real.sqrt_sq (by norm_num)
  set τ : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)
  have hτ_eq : (n : ℝ) * (1 / 2 + δ) = (n : ℝ) / 2 + τ := by
    have hnδ : (n : ℝ) * δ = τ := by
      rw [← Real.sqrt_sq hn_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp [ne_of_gt hn_pos]
    linarith
  have hinv := inverse_chernoff (n := n) (by omega) hδ0 hδ1
  have hrhs_eq :
      (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ)) =
        1 / ((n : ℝ) * Real.sqrt 2) := by
    have hδ2 : δ ^ 2 = Real.log (n : ℝ) / (6 * (n : ℝ)) := Real.sq_sqrt (by positivity)
    have harg : -3 * δ ^ 2 * (n : ℝ) = -((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [hδ2]; field_simp [ne_of_gt hn_pos]; ring
    rw [harg, Real.exp_neg]
    have hexp_half : Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) := by
      rw [mul_comm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
    rw [hexp_half, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos),
      ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith [hsqn]
  have hbin_tail : 1 / ((n : ℝ) * Real.sqrt 2) ≤
      Bin(n, halfI).real {m | (n : ℝ) / 2 + τ ≤ (m : ℝ)} := by
    rw [← hrhs_eq, ← hτ_eq]
    exact hinv
  have hnode_tail : ∀ u : V,
      1 / ((n : ℝ) * Real.sqrt 2) ≤ μU.real {G | (n : ℝ) / 2 + τ ≤ (inDegree G u : ℝ)} := by
    intro u
    have hlaw : HasLaw (fun G : NominationProfile V ↦ inDegree G u) (Bin(n, halfI)) μU := by
      rw [show μU = aprioriPopularityMeasure (fun _ : V ↦ halfI) from uniformMeasure_eq_apriori _]
      exact hasLaw_inDegree_apriori (fun _ : V ↦ halfI) u
    have heq : Bin(n, halfI).real {m | (n : ℝ) / 2 + τ ≤ (m : ℝ)} =
        μU.real {G | (n : ℝ) / 2 + τ ≤ (inDegree G u : ℝ)} := by
      rw [← hlaw.map_eq, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← measureReal_def]
      rfl
    rw [← heq]
    exact hbin_tail
  set E : Set (NominationProfile V) :=
    {G | ∃ u : V, u ≠ t ∧ (n : ℝ) / 2 + τ ≤ (inDegree G u : ℝ)}
  have hEc_eq : Eᶜ = ⋂ u ∈ (Finset.univ.erase t),
      (fun G : NominationProfile V ↦ inDegree G u) ⁻¹' {m : ℕ | (m : ℝ) < (n : ℝ) / 2 + τ} := by
    ext G
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase,
      Finset.mem_univ, and_true, Set.mem_preimage, not_exists, not_and, not_le]
  have hEc_prob : μU.real Eᶜ ≤ 2 - Real.sqrt 2 := by
    have hind : iIndepFun (fun u (G : NominationProfile V) ↦ inDegree G u) μU := by
      rw [show μU = aprioriPopularityMeasure (fun _ : V ↦ halfI) from uniformMeasure_eq_apriori _]
      exact iIndepFun_inDegree_apriori (fun _ : V ↦ halfI)
    have hprod_enn : μU Eᶜ = ∏ u ∈ Finset.univ.erase t,
        μU ((fun G : NominationProfile V ↦ inDegree G u) ⁻¹'
          {m : ℕ | (m : ℝ) < (n : ℝ) / 2 + τ}) := by
      rw [hEc_eq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.univ.erase t)
        (fun _ _ ↦ MeasurableSet.of_discrete)
    have hprod : μU.real Eᶜ = ∏ u ∈ Finset.univ.erase t,
        μU.real {G | (inDegree G u : ℝ) < (n : ℝ) / 2 + τ} := by
      rw [measureReal_def, hprod_enn, ENNReal.toReal_prod]
      rfl
    have hfac : ∀ u ∈ Finset.univ.erase t,
        μU.real {G | (inDegree G u : ℝ) < (n : ℝ) / 2 + τ} ≤
          1 - 1 / ((n : ℝ) * Real.sqrt 2) := by
      intro u _
      have hcompl : {G : NominationProfile V | (inDegree G u : ℝ) < (n : ℝ) / 2 + τ} =
          {G : NominationProfile V | (n : ℝ) / 2 + τ ≤ (inDegree G u : ℝ)}ᶜ := by
        ext G; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      linarith [hnode_tail u]
    have hcard_erase : (Finset.univ.erase t).card = n := by
      simp [n, Finset.card_erase_of_mem]
    have hbase_nn : 0 ≤ 1 - 1 / ((n : ℝ) * Real.sqrt 2) := by
      have hgt : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt 2 := by
        have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
        have hnr : (80 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have : 1 / ((n : ℝ) * Real.sqrt 2) ≤ 1 := div_le_one_of_le₀ hgt (by positivity)
      linarith
    have h1 : μU.real Eᶜ ≤ (1 - 1 / ((n : ℝ) * Real.sqrt 2)) ^ n := by
      rw [hprod]
      calc (∏ u ∈ Finset.univ.erase t, μU.real {G | (inDegree G u : ℝ) < (n : ℝ) / 2 + τ})
          ≤ ∏ _u ∈ Finset.univ.erase t, (1 - 1 / ((n : ℝ) * Real.sqrt 2)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) hfac
        _ = (1 - 1 / ((n : ℝ) * Real.sqrt 2)) ^ n := by rw [Finset.prod_const, hcard_erase]
    have h2 : (1 - 1 / ((n : ℝ) * Real.sqrt 2)) ^ n ≤ Real.exp (-(1 / Real.sqrt 2)) := by
      have hexp1 : 1 - 1 / ((n : ℝ) * Real.sqrt 2) ≤ Real.exp (-(1 / ((n : ℝ) * Real.sqrt 2))) := by
        linarith [Real.add_one_le_exp (-(1 / ((n : ℝ) * Real.sqrt 2)))]
      calc (1 - 1 / ((n : ℝ) * Real.sqrt 2)) ^ n
          ≤ (Real.exp (-(1 / ((n : ℝ) * Real.sqrt 2)))) ^ n := pow_le_pow_left₀ hbase_nn hexp1 n
        _ = Real.exp (-(1 / Real.sqrt 2)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp [ne_of_gt hn_pos,
              ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h3 : Real.exp (-(1 / Real.sqrt 2)) ≤ 2 - Real.sqrt 2 := by
      have hexp_ge : 1 + 1 / Real.sqrt 2 ≤ Real.exp (1 / Real.sqrt 2) := by
        linarith [Real.add_one_le_exp (1 / Real.sqrt 2)]
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hinv_eq : 1 / (1 + 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [ne_of_gt hsq2_pos]
        nlinarith [hsq]
      rw [Real.exp_neg, ← one_div, ← hinv_eq]
      exact one_div_le_one_div_of_le (by positivity) hexp_ge
    exact h1.trans (h2.trans h3)
  have hE_prob : Real.sqrt 2 - 1 ≤ μU.real E := by
    have hsum : μU.real Eᶜ = 1 - μU.real E := probReal_compl_eq_one_sub MeasurableSet.of_discrete
    linarith
  have hdt_indep : IndepFun (fun G : NominationProfile V ↦ (inDegree G t : ℝ))
      (fun G : NominationProfile V ↦ Eᶜ.indicator (1 : NominationProfile V → ℝ) G) μU := by
    have hind0 : iIndepFun (fun u (G : NominationProfile V) ↦ inDegree G u) μU := by
      rw [show μU = aprioriPopularityMeasure (fun _ : V ↦ halfI) from uniformMeasure_eq_apriori _]
      exact iIndepFun_inDegree_apriori (fun _ : V ↦ halfI)
    let S₁ : Finset V := {t}
    let S₂ : Finset V := Finset.univ.erase t
    have hind := hind0.indepFun_finset S₁ S₂
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase t Finset.univ))
      (fun _ ↦ Measurable.of_discrete)
    let φ : (↥S₁ → ℕ) → ℝ := fun y ↦ (y ⟨t, Finset.mem_singleton_self t⟩ : ℝ)
    let ψ : (↥S₂ → ℕ) → ℝ := fun y ↦
      if ∀ u : ↥S₂, (y u : ℝ) < (n : ℝ) / 2 + τ then 1 else 0
    have hcomp := hind.comp (φ := φ) (ψ := ψ) Measurable.of_discrete Measurable.of_discrete
    have h1 : (φ ∘ fun G (i : ↥S₁) ↦ inDegree G i.1) =
        fun G ↦ (inDegree G t : ℝ) := rfl
    have h2 : (ψ ∘ fun G (i : ↥S₂) ↦ inDegree G i.1) =
        fun G ↦ Eᶜ.indicator (1 : NominationProfile V → ℝ) G := by
      funext G
      simp only [Function.comp_apply, ψ]
      by_cases hG : G ∈ Eᶜ
      · have hall : ∀ u : ↥S₂, (inDegree G u.1 : ℝ) < (n : ℝ) / 2 + τ := by
          intro ⟨u, hu⟩
          simp only [S₂, Finset.mem_erase, Finset.mem_univ, and_true] at hu
          simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hG
          exact hG u hu
        simp [hG, hall]
      · have hnot : ¬ ∀ u : ↥S₂, (inDegree G u.1 : ℝ) < (n : ℝ) / 2 + τ := by
          intro hall
          apply hG
          simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_le]
          intro u hut
          exact hall ⟨u, Finset.mem_erase.mpr ⟨hut, Finset.mem_univ u⟩⟩
        rw [Set.indicator_of_notMem hG]
        split_ifs
        rfl
    rw [h1, h2] at hcomp
    exact hcomp
  have hμt : (∫ G, (inDegree G t : ℝ) ∂μU) = (n : ℝ) / 2 := by
    rw [show μU = aprioriPopularityMeasure (fun _ : V ↦ halfI) from uniformMeasure_eq_apriori _]
    have h := integral_inDegree_apriori (V := V) (fun _ : V ↦ halfI) t
    rw [h, coe_halfI]
    ring
  have hpt : ∀ G : NominationProfile V,
      ((n : ℝ) / 2 + τ) * E.indicator (1 : NominationProfile V → ℝ) G +
        (inDegree G t : ℝ) * Eᶜ.indicator (1 : NominationProfile V → ℝ) G ≤
      (maxInDegree G : ℝ) := fun G ↦ by
    by_cases hG : G ∈ E
    · have hnot : G ∉ Eᶜ := fun h ↦ h hG
      simp only [Set.indicator_of_mem hG, Set.indicator_of_notMem hnot, Pi.one_apply,
        mul_one, mul_zero, add_zero]
      obtain ⟨u, _, hu⟩ := hG
      exact hu.trans (Nat.cast_le.mpr (inDegree_le_maxInDegree G u))
    · have hmem : G ∈ Eᶜ := hG
      simp only [Set.indicator_of_notMem hG, Set.indicator_of_mem hmem, Pi.one_apply,
        mul_zero, zero_add, mul_one]
      exact Nat.cast_le.mpr (inDegree_le_maxInDegree G t)
  have hint_ind :
      (∫ G, (inDegree G t : ℝ) * Eᶜ.indicator (1 : NominationProfile V → ℝ) G ∂μU) =
        ((n : ℝ) / 2) * μU.real Eᶜ := by
    rw [hdt_indep.integral_fun_mul_eq_mul_integral
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable,
      hμt, integral_indicator_one MeasurableSet.of_discrete]
  have hint_max : (n : ℝ) / 2 + τ * μU.real E ≤ ∫ G, (maxInDegree G : ℝ) ∂μU := by
    have h1 := integral_mono (μ := μU) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add (Integrable.const_mul Integrable.of_finite _) Integrable.of_finite,
      integral_const_mul, integral_indicator_one MeasurableSet.of_discrete, hint_ind,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h1
    linarith
  have hconst_cmp : (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      τ * (Real.sqrt 2 - 1) := by
    have hτ_div : τ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt 6 := by
      simp only [τ]
      rw [Real.sqrt_div (mul_nonneg hn_pos.le hlog_pos.le)]
    rw [hτ_div]
    have hfac : (1 / 6 : ℝ) ≤ (Real.sqrt 2 - 1) / Real.sqrt 6 := by
      rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (Real.sqrt 6 + 6) ^ 2 ≤ (6 * Real.sqrt 2) ^ 2 := by
        have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h6_lt : Real.sqrt 6 ≤ 5 / 2 := by
          have : Real.sqrt 6 ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by rw [h6]; norm_num
          exact le_of_sq_le_sq this (by norm_num)
        nlinarith [h6, h2, h6_lt]
      have hle : Real.sqrt 6 + 6 ≤ 6 * Real.sqrt 2 :=
        le_of_sq_le_sq hsq (by positivity)
      linarith
    have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    calc (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
        ≤ ((Real.sqrt 2 - 1) / Real.sqrt 6) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac hsq_nn
      _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt 6 * (Real.sqrt 2 - 1) := by ring
  rw [expectedAdditiveApprox_eq_sub]
  simp_rw [constMech_apply]
  change (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
    (∫ G, (maxInDegree G : ℝ) ∂μU) - (∫ G, (inDegree G t : ℝ) ∂μU)
  rw [hμt]
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  nlinarith [hconst_cmp, hint_max, hE_prob]

/-- **Theorem 6 (`\label{LB:GeneralmodelLB}`, `main.tex:595-614`)**:
The constant mechanism has expected additive approximation `Ω(√(n ln n))` on uniform inputs with
`p = 1/2`, for every choice of default winner. -/
theorem constantMechanism_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (t : Fin (n + 1)),
        c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          expectedAdditiveApprox (uniformMeasure halfI) (constMech t) := by
  refine ⟨1 / 6, by norm_num, 80, fun n hn t ↦ ?_⟩
  have h := constantMechanism_uniform_expectedAdditiveApprox_ge (V := Fin (n + 1))
    (by simp [hn]) t
  simpa using h

end

end Papers.arxiv_2102_09002
