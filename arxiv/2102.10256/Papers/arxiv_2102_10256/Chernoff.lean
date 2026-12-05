module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Binomial.Cdf

/-!
# Multiplicative Chernoff Bounds for Binomial Distributions

Formalizes the multiplicative lower- and upper-tail Chernoff bounds (`Fact` `chernoff_bound`) and
basic finite-sum identities for `Bin(n, p)` used in the Bernoulli decoding error analysis.

## Main declarations

- **Binomial finite-sum identities**: `binomial_real_compl_Iic_eq_zero`, `binomial_real_eq_sum`.
- **Binomial Chernoff bounds (`chernoff_bound`)**: `binomial_chernoff_upper_nonneg`,
  `binomial_chernoff_lower`, `binomial_chernoff_upper`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{chernoff_bound}` (`lem_small_q.tex:10-18`): `binomial_chernoff_lower`,
  `binomial_chernoff_upper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Finite-support identities and MGF Chernoff bounds for `Bin(n, p)` -/

/-- If `Bin(k, p).real (Set.Iic m) = 1`, then the complementary upper tail has probability zero. -/
theorem binomial_real_compl_Iic_eq_zero (k m : ℕ) (p : unitInterval)
    (hm : Bin(k, p).real (Set.Iic (m : ℕ)) = 1) : Bin(k, p).real (Set.Iic (m : ℕ))ᶜ = 0 := by
  rw [Set.compl_eq_univ_sdiff, measureReal_sdiff (Set.subset_univ _) measurableSet_Iic
    (measure_ne_top _ _), MeasureTheory.probReal_univ, hm, sub_self]

/-- Finite-sum formula for `Bin(k, p).real {j | P j}` over `j ∈ {0, ..., k}`. -/
theorem binomial_real_eq_sum (k : ℕ) (p : unitInterval) (P : ℕ → Prop) [DecidablePred P] :
    Bin(k, p).real {j : ℕ | P j} =
      ∑ j ∈ Finset.range (k + 1), if P j then Bin(k, p).real {j} else 0 := by
  have hnull : Bin(k, p).real {j : ℕ | k < j ∧ P j} = 0 := le_antisymm
    ((measureReal_mono (fun j h ↦ by simp [h.1]) (h₂ := measure_ne_top _ _)).trans
      (binomial_real_compl_Iic_eq_zero k k p
        (by rw [TauCeti.Probability.binomial_real_Iic]; simp)).le) measureReal_nonneg
  have hset : {j : ℕ | P j} =
      (⋃ j ∈ (Finset.range (k + 1)).filter P, ({j} : Set ℕ)) ∪ {j : ℕ | k < j ∧ P j} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, Set.mem_singleton_iff]
    exact ⟨fun hP ↦ if hj : j < k + 1 then Or.inl ⟨j, ⟨hj, hP⟩, rfl⟩ else Or.inr ⟨by omega, hP⟩,
      fun h ↦ h.elim (fun ⟨_, ⟨_, hP⟩, h'⟩ ↦ h' ▸ hP) (fun h ↦ h.2)⟩
  rw [show Bin(k, p).real {j : ℕ | P j} =
      Bin(k, p).real (⋃ j ∈ (Finset.range (k + 1)).filter P, ({j} : Set ℕ)) by
    rw [hset]; exact le_antisymm ((measureReal_union_le _ _).trans (by rw [hnull, add_zero]))
      (measureReal_mono Set.subset_union_left (h₂ := measure_ne_top _ _)),
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _), Finset.sum_filter]

private lemma binomial_markov_exp_le (n : ℕ) (p : unitInterval) (t c : ℝ) (P : ℕ → Prop)
    (hP : ∀ j : ℕ, P j → c ≤ t * (j : ℝ)) :
    Bin(n, p).real {k : ℕ | P k} ≤ Real.exp (-c + ((p : ℝ) * n) * (Real.exp t - 1)) := by
  classical
  have hmgf : (∑ j ∈ Finset.range (n + 1), Bin(n, p).real {j} * Real.exp (t * (j : ℝ))) ≤
      Real.exp (((p : ℝ) * n) * (Real.exp t - 1)) := by
    have hsum : (∑ j ∈ Finset.range (n + 1), Bin(n, p).real {j} * Real.exp (t * (j : ℝ))) =
        (1 + (p : ℝ) * (Real.exp t - 1)) ^ n := by
      rw [show (1 + (p : ℝ) * (Real.exp t - 1)) ^ n =
          ((p : ℝ) * Real.exp t + (1 - (p : ℝ))) ^ n by ring, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [binomial_real_singleton, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hsum, show ((p : ℝ) * n) * (Real.exp t - 1) = (n : ℝ) * ((p : ℝ) * (Real.exp t - 1)) by
      ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ ?_ (by linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp t - 1))]) n
    have h1 := sub_nonneg.mpr (unitInterval.le_one p)
    have h2 := mul_nonneg (unitInterval.nonneg p) (Real.exp_pos t).le; linarith
  rw [binomial_real_eq_sum, Real.exp_add]
  refine (show (∑ j ∈ Finset.range (n + 1), if P j then Bin(n, p).real {j} else 0) ≤
      Real.exp (-c) * ∑ j ∈ Finset.range (n + 1), Bin(n, p).real {j} * Real.exp (t * (j : ℝ)) by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs with hj
    · rw [mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right measureReal_nonneg (Real.one_le_exp (by linarith [hP j hj]))
    · positivity).trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)

private lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} (h0 : 0 ≤ g 0)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t)
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x :=
  h0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hpos t (interior_subset ht))
    (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) - 1 ≤ -x + x ^ 2 / 2 := by
  have h := nonneg_of_deriv_nonneg (g := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u))
    (g' := fun u ↦ u - 1 + Real.exp (-u)) (by norm_num) (fun u _ ↦ by
      have h1 := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
        ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_id u).neg.exp)
      convert h1 using 1
      · ext y; dsimp
      · dsimp; ring)
    (fun u _ ↦ by linarith [Real.add_one_le_exp (-u)]) hx
  linarith

private lemma sq_div_two_add_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 + x) ≤ (1 + x) * Real.log (1 + x) - x := by
  have hlog : ∀ u : ℝ, 0 ≤ u → 2 * u / (2 + u) ≤ Real.log (1 + u) := fun u hu ↦ by
    have h := nonneg_of_deriv_nonneg (g := fun t ↦ Real.log (1 + t) - 2 * t / (2 + t))
      (g' := fun t ↦ t ^ 2 / ((1 + t) * (2 + t) ^ 2)) (by norm_num) (fun t ht ↦ by
        have h1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        have h2 : (2 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        have hd := (((hasDerivAt_id t).const_add 1).log h1).sub
          (((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 2) h2)
        convert hd using 1
        · ext y; dsimp
        · dsimp; field_simp [h1, h2]; ring)
      (fun t ht ↦ by have : 0 ≤ t := Set.mem_Ici.mp ht; positivity) hu
    linarith
  have h := nonneg_of_deriv_nonneg (g := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / (2 + t))
    (g' := fun t ↦ Real.log (1 + t) - (4 * t + t ^ 2) / (2 + t) ^ 2) (by norm_num) (fun t ht ↦ by
      have h1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have h2 : (2 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hd := ((((hasDerivAt_id t).const_add 1).mul (((hasDerivAt_id t).const_add 1).log h1)).sub
        (hasDerivAt_id t)).sub ((hasDerivAt_pow 2 t).div ((hasDerivAt_id t).const_add 2) h2)
      convert hd using 1
      · ext y; dsimp
      · dsimp; field_simp [h1, h2]; ring)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      have hstep : (4 * t + t ^ 2) / (2 + t) ^ 2 ≤ 2 * t / (2 + t) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith [sq_nonneg t]
      linarith [hlog t ht0]) hx
  linarith

/-- General nonnegative-deviation upper-tail multiplicative Chernoff bound: for
`X ~ Binomial(n, p)` and `δ ≥ 0`, `Pr(X ≥ (1 + δ) * p * n) ≤ exp(-(δ^2 / (2 + δ)) * p * n)`. -/
theorem binomial_chernoff_upper_nonneg (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
      Real.exp (-(δ ^ 2 / (2 + δ)) * ((p : ℝ) * n)) := by
  have hpn : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  refine (binomial_markov_exp_le n p (Real.log (1 + δ))
      (Real.log (1 + δ) * ((1 + δ) * ((p : ℝ) * n))) _
      (fun j hj ↦ mul_le_mul_of_nonneg_left hj (Real.log_nonneg (by linarith)))).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by linarith : (0 : ℝ) < 1 + δ)]
  have hbound := mul_le_mul_of_nonneg_right (sq_div_two_add_le_mul_log hδ) hpn; linarith

/-- Lower-tail multiplicative Chernoff bound (`Fact` `chernoff_bound`, lower tail): for
`X ~ Binomial(n, p)` and `δ' ∈ (0, 1)`,
`Pr(X ≤ (1 - δ') * p * n) ≤ exp(-(δ'^2 / 2) * p * n) ≤ exp(-(δ'^2 / 3) * p * n)`. -/
theorem binomial_chernoff_lower (n : ℕ) (p : unitInterval) {δ' : ℝ}
    (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ') * ((p : ℝ) * n)} ≤
        Real.exp (-(δ' ^ 2 / 2) * ((p : ℝ) * n)) ∧
      Real.exp (-(δ' ^ 2 / 2) * ((p : ℝ) * n)) ≤
        Real.exp (-(δ' ^ 2 / 3) * ((p : ℝ) * n)) := by
  have hpn : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hsq : 0 ≤ δ' ^ 2 := sq_nonneg δ'
  refine ⟨(binomial_markov_exp_le n p (-δ') (-δ' * ((1 - δ') * ((p : ℝ) * n))) _ (fun j hj ↦ by
      have := mul_le_mul_of_nonneg_left hj hδ'.1.le; linarith)).trans (Real.exp_le_exp.mpr ?_),
    Real.exp_le_exp.mpr (by nlinarith)⟩
  have hbound := mul_le_mul_of_nonneg_left (exp_neg_sub_one_le hδ'.1.le) hpn; nlinarith

/-- Upper-tail multiplicative Chernoff bound (`Fact` `chernoff_bound`, upper tail): for
`X ~ Binomial(n, p)` and `δ' ∈ (0, 1)`,
`Pr(X ≥ (1 + δ') * p * n) ≤ exp(-(δ'^2 / (2 + δ')) * p * n) ≤ exp(-(δ'^2 / 3) * p * n)`. -/
theorem binomial_chernoff_upper (n : ℕ) (p : unitInterval) {δ' : ℝ}
    (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) :
    Bin(n, p).real {k : ℕ | (1 + δ') * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
        Real.exp (-(δ' ^ 2 / (2 + δ')) * ((p : ℝ) * n)) ∧
      Real.exp (-(δ' ^ 2 / (2 + δ')) * ((p : ℝ) * n)) ≤
        Real.exp (-(δ' ^ 2 / 3) * ((p : ℝ) * n)) := by
  have hpn : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hsq : 0 ≤ δ' ^ 2 := sq_nonneg δ'
  refine ⟨binomial_chernoff_upper_nonneg n p hδ'.1.le, Real.exp_le_exp.mpr ?_⟩
  have hdiv : δ' ^ 2 / 3 ≤ δ' ^ 2 / (2 + δ') :=
    div_le_div_of_nonneg_left hsq (by linarith [hδ'.1]) (by linarith [hδ'.2])
  have hmul := mul_le_mul_of_nonneg_right hdiv hpn; linarith

end Papers.arxiv_2102_10256
