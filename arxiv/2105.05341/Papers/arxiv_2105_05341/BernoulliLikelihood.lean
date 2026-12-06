module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bernoulli Sequence Segment Likelihood and Recurrence Times

This module formalizes the binomial segment likelihood, penalized loss criterion (Eq. (1)),
and recurrence-time transformation from Section 2.2 of Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- `bernoulliSegmentCount`, `bernoulliSegmentMean`, `bernoulliSegmentLogLik`: segment event
  counts, empirical Bernoulli MLEs `\hat{p}` on `(a, b]`, binomial log-likelihood identity in
  terms of segment counts, and non-positivity of segment log-likelihoods.
- `segmentBoundsFrom`, `segmentBounds`, `penalizedLoss`, `aicPenalty`, `bicPenalty`: partition of
  `(0, N]` by change points `0 < \tau_1 < \dots < \tau_k < N` and the penalized binomial
  log-likelihood loss criterion (Eq. (1)), with AIC and BIC penalties.
- `recurrenceTimesAux`, `recurrenceTimes`: conversion of a binary sequence of length `N` with `M`
  ones into the sequence of `M + 1` recurrence times `{R_t}_{t=1}^{M+1}` summing to `N - M`.

## Source correspondence

- Segment counts, MLEs, and penalized log-likelihood loss (Eq. (1)): Section 2.2, lines
  108--112 of `main.tex`.
- Recurrence times `{R_t}_{t=1}^{M+1}`: Section 2.2, lines 101--103.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05341

/-! ### Segment Counts, Empirical MLEs, and Log-Likelihood -/

/-- Number of `1` entries in `E` on the half-open time segment `(a, b]`. -/
@[nolint defsWithUnderscore, expose] def bernoulliSegmentCount (E : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Ioc a b).filter (fun t => E t = 1)).card

/-- Unfolding lemma for `bernoulliSegmentCount`. -/
theorem bernoulliSegmentCount_def (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentCount E a b = ((Finset.Ioc a b).filter (fun t => E t = 1)).card := rfl

/-- Segment event count on `(a, b]` is bounded above by the segment length `b - a`. -/
theorem bernoulliSegmentCount_le (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentCount E a b ≤ b - a :=
  (Finset.card_filter_le _ _).trans_eq (Nat.card_Ioc a b)

/-- Segment event count is `0` when `b ≤ a`. -/
@[simp]
theorem bernoulliSegmentCount_of_le (E : ℕ → ℕ) {a b : ℕ} (h : b ≤ a) :
    bernoulliSegmentCount E a b = 0 := by
  have := bernoulliSegmentCount_le E a b
  omega

/-- Empirical Bernoulli MLE `\hat{p} = c_1 / (b - a)` on the segment `(a, b]`,
returning `0` when `b ≤ a`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def bernoulliSegmentMean (E : ℕ → ℕ) (a b : ℕ) : ℝ :=
  (bernoulliSegmentCount E a b : ℝ) / ((b - a : ℕ) : ℝ)

/-- Unfolding lemma for `bernoulliSegmentMean`. -/
theorem bernoulliSegmentMean_def (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentMean E a b =
      (bernoulliSegmentCount E a b : ℝ) / ((b - a : ℕ) : ℝ) := rfl

/-- Empirical Bernoulli MLE is `0` when `b ≤ a`. -/
@[simp]
theorem bernoulliSegmentMean_of_le (E : ℕ → ℕ) {a b : ℕ} (h : b ≤ a) :
    bernoulliSegmentMean E a b = 0 := by
  simp [bernoulliSegmentMean_def, Nat.sub_eq_zero_of_le h]

/-- Empirical Bernoulli MLE is non-negative. -/
theorem bernoulliSegmentMean_nonneg (E : ℕ → ℕ) (a b : ℕ) :
    0 ≤ bernoulliSegmentMean E a b := by
  rw [bernoulliSegmentMean_def]; positivity

/-- Empirical Bernoulli MLE is at most `1`. -/
theorem bernoulliSegmentMean_le_one (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentMean E a b ≤ 1 := by
  rw [bernoulliSegmentMean_def]
  by_cases h : b ≤ a
  · simp [Nat.sub_eq_zero_of_le h]
  · have hpos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (bernoulliSegmentCount_le E a b))

/-- Empirical Bernoulli MLE lies in `[0, 1]`. -/
theorem bernoulliSegmentMean_mem_Icc (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentMean E a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bernoulliSegmentMean_nonneg E a b, bernoulliSegmentMean_le_one E a b⟩

/-- Complementary empirical rate `1 - \hat{p}` on `(a, b]` when `a < b`. -/
theorem one_sub_bernoulliSegmentMean (E : ℕ → ℕ) {a b : ℕ} (h : a < b) :
    1 - bernoulliSegmentMean E a b =
      (((b - a) - bernoulliSegmentCount E a b : ℕ) : ℝ) / ((b - a : ℕ) : ℝ) := by
  rw [bernoulliSegmentMean_def, Nat.cast_sub (bernoulliSegmentCount_le E a b)]
  have hne : ((b - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt h)
  field_simp

/-- Segment binomial log-likelihood on `(a, b]` evaluated at the empirical MLE `\hat{p}`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def bernoulliSegmentLogLik (E : ℕ → ℕ) (a b : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ioc a b,
    if E t = 1 then Real.log (bernoulliSegmentMean E a b)
    else Real.log (1 - bernoulliSegmentMean E a b)

/-- Unfolding lemma for `bernoulliSegmentLogLik`. -/
theorem bernoulliSegmentLogLik_def (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentLogLik E a b =
      ∑ t ∈ Finset.Ioc a b,
        if E t = 1 then Real.log (bernoulliSegmentMean E a b)
        else Real.log (1 - bernoulliSegmentMean E a b) := rfl

/-- Segment binomial log-likelihood vanishes when `b ≤ a`. -/
@[simp]
theorem bernoulliSegmentLogLik_of_le (E : ℕ → ℕ) {a b : ℕ} (h : b ≤ a) :
    bernoulliSegmentLogLik E a b = 0 := by
  rw [bernoulliSegmentLogLik_def, Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]

/-- For binary sequences `E t ∈ {0, 1}`, `bernoulliSegmentLogLik` agrees with the
standard indicator formula `\sum_{t ∈ (a,b]} (E_t \log \hat{p} + (1 - E_t) \log(1 - \hat{p}))`. -/
theorem bernoulliSegmentLogLik_eq_binary_sum (E : ℕ → ℕ) (a b : ℕ)
    (hbin : ∀ t ∈ Finset.Ioc a b, E t = 0 ∨ E t = 1) :
    bernoulliSegmentLogLik E a b =
      ∑ t ∈ Finset.Ioc a b,
        ((E t : ℝ) * Real.log (bernoulliSegmentMean E a b) +
          (1 - (E t : ℝ)) * Real.log (1 - bernoulliSegmentMean E a b)) := by
  refine Finset.sum_congr rfl fun t ht => ?_
  rcases hbin t ht with h | h <;> simp [h]

private theorem card_filter_add_card_filter_not (s : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬P x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if P x then 1 else 0) + (if ¬P x then 1 else 0) = 1 :=
    fun x _ => by split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Segment binomial log-likelihood expressed directly in terms of success count `c_1`,
failure count `c_0 = (b - a) - c_1`, and segment length `n = b - a`. -/
theorem bernoulliSegmentLogLik_eq_counts (E : ℕ → ℕ) (a b : ℕ) :
    let c₁ := bernoulliSegmentCount E a b
    let n := b - a
    let c₀ := n - c₁
    bernoulliSegmentLogLik E a b =
      (c₁ : ℝ) * Real.log ((c₁ : ℝ) / (n : ℝ)) +
        (c₀ : ℝ) * Real.log ((c₀ : ℝ) / (n : ℝ)) := by
  intro c₁ n c₀
  by_cases h : b ≤ a
  · have hn : n = 0 := Nat.sub_eq_zero_of_le h
    have hc₁ : c₁ = 0 := bernoulliSegmentCount_of_le E h
    simp [bernoulliSegmentLogLik_of_le E h, c₀, hn, hc₁]
  · have hlt : a < b := Nat.lt_of_not_le h
    rw [bernoulliSegmentLogLik_def, Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hfilter₁ : ((Finset.Ioc a b).filter (fun t => E t = 1)).card = c₁ := rfl
    have hpart := card_filter_add_card_filter_not (Finset.Ioc a b) (fun t => E t = 1)
    have hcard : (Finset.Ioc a b).card = n := Nat.card_Ioc a b
    have hfilter₀ : ((Finset.Ioc a b).filter (fun t => ¬(E t = 1))).card = c₀ := by omega
    rw [hfilter₁, hfilter₀, ← bernoulliSegmentMean_def, one_sub_bernoulliSegmentMean E hlt]

private theorem mul_log_div_nonpos (c n : ℕ) (hcn : c ≤ n) :
    (c : ℝ) * Real.log ((c : ℝ) / (n : ℝ)) ≤ 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp
  · have hn_pos : 0 < n := lt_of_lt_of_le hc_pos hcn
    rcases eq_or_lt_of_le hcn with rfl | hlt
    · simp [div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hc_pos.ne')]
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hlog : Real.log ((c : ℝ) / (n : ℝ)) < 0 :=
        Real.log_neg (div_pos (Nat.cast_pos.mpr hc_pos) hnR)
          ((div_lt_one hnR).mpr (Nat.cast_lt.mpr hlt))
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) hlog.le

/-- Segment binomial log-likelihood is always non-positive. -/
theorem bernoulliSegmentLogLik_nonpos (E : ℕ → ℕ) (a b : ℕ) :
    bernoulliSegmentLogLik E a b ≤ 0 := by
  rw [bernoulliSegmentLogLik_eq_counts]
  exact add_nonpos (mul_log_div_nonpos _ _ (bernoulliSegmentCount_le E a b))
    (mul_log_div_nonpos _ _ (Nat.sub_le _ _))

/-! ### Segment Partition and Penalized Log-Likelihood Loss (Eq. 1) -/

/-- Auxiliary helper building segment endpoints starting from `start`. -/
@[nolint defsWithUnderscore, expose] def segmentBoundsFrom (start N : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(start, N)]
  | t :: ts => (start, t) :: segmentBoundsFrom t N ts

/-- Base case for `segmentBoundsFrom` on an empty change-point list. -/
@[simp]
theorem segmentBoundsFrom_nil (start N : ℕ) :
    segmentBoundsFrom start N [] = [(start, N)] := rfl

/-- Recursive step for `segmentBoundsFrom` on a non-empty change-point list. -/
@[simp]
theorem segmentBoundsFrom_cons (start N t : ℕ) (ts : List ℕ) :
    segmentBoundsFrom start N (t :: ts) = (start, t) :: segmentBoundsFrom t N ts := rfl

/-- Consecutive segment endpoints `(0, \tau_1), (\tau_1, \tau_2), \dots, (\tau_k, N)`
partitioning `(0, N]` for a change-point list `\tau = [\tau_1, \dots, \tau_k]`. -/
@[nolint defsWithUnderscore, expose]
def segmentBounds (N : ℕ) (τ : List ℕ) : List (ℕ × ℕ) := segmentBoundsFrom 0 N τ

/-- Unfolding lemma for `segmentBounds`. -/
theorem segmentBounds_def (N : ℕ) (τ : List ℕ) :
    segmentBounds N τ = segmentBoundsFrom 0 N τ := rfl

/-- Segment bounds for zero change points `[]` consist of the single full interval `[(0, N)]`. -/
@[simp]
theorem segmentBounds_nil (N : ℕ) : segmentBounds N [] = [(0, N)] := rfl

private theorem segmentBoundsFrom_length (start N : ℕ) (τ : List ℕ) :
    (segmentBoundsFrom start N τ).length = τ.length + 1 := by
  induction τ generalizing start with | nil => rfl | cons t ts ih => simp [segmentBoundsFrom, ih]

/-- Number of segments induced by `k` change points is `k + 1`. -/
@[simp]
theorem segmentBounds_length (N : ℕ) (τ : List ℕ) :
    (segmentBounds N τ).length = τ.length + 1 := segmentBoundsFrom_length 0 N τ

private theorem segmentBoundsFrom_sum_length (start N : ℕ) (τ : List ℕ)
    (hstart : start ≤ N) (hpair : τ.Pairwise (· < ·))
    (hmem : ∀ t ∈ τ, start ≤ t ∧ t ≤ N) :
    ((segmentBoundsFrom start N τ).map (fun seg => seg.2 - seg.1)).sum = N - start := by
  induction τ generalizing start with
  | nil => simp [segmentBoundsFrom]
  | cons t ts ih =>
    simp only [segmentBoundsFrom, List.map_cons, List.sum_cons]
    have ht := hmem t (by simp)
    have hrec := ih t ht.2 hpair.tail fun u hu =>
      ⟨((List.pairwise_cons.mp hpair).1 u hu).le, (hmem u (by simp [hu])).2⟩
    omega

/-- When `\tau` is strictly increasing with elements in `(0, N)`, the lengths of the
segments in `segmentBounds N \tau` sum to `N`. -/
theorem segmentBounds_sum_length (N : ℕ) (τ : List ℕ)
    (hpair : τ.Pairwise (· < ·)) (hmem : ∀ t ∈ τ, 0 < t ∧ t < N) :
    ((segmentBounds N τ).map (fun seg => seg.2 - seg.1)).sum = N := by
  simpa [segmentBounds_def] using segmentBoundsFrom_sum_length 0 N τ (Nat.zero_le N) hpair
    (fun t ht => ⟨(hmem t ht).1.le, (hmem t ht).2.le⟩)

/-- AIC penalty coefficient `\phi(N) = 2`. -/
@[nolint defsWithUnderscore, expose] def aicPenalty (_N : ℕ) : ℝ := 2

/-- Unfolding lemma for `aicPenalty`. -/
@[simp]
theorem aicPenalty_def (N : ℕ) : aicPenalty N = 2 := rfl

/-- BIC penalty coefficient `\phi(N) = \log(N)`. -/
@[nolint defsWithUnderscore, expose] noncomputable def bicPenalty (N : ℕ) : ℝ := Real.log (N : ℝ)

/-- Unfolding lemma for `bicPenalty`. -/
theorem bicPenalty_def (N : ℕ) : bicPenalty N = Real.log (N : ℝ) := rfl

/-- BIC penalty coefficient is non-negative for all `N : \mathbb{N}`. -/
theorem bicPenalty_nonneg (N : ℕ) : 0 ≤ bicPenalty N := by
  rw [bicPenalty_def]; rcases Nat.eq_zero_or_pos N with rfl | hpos
  <;> [simp; exact Real.log_nonneg (by exact_mod_cast hpos)]

/-- Penalized binomial log-likelihood loss function (Eq. (1)):
`L(\tau_1, \dots, \tau_k) = -2 \sum_{i=1}^{k+1} \ell_i + \phi(N) Q(k)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def penalizedLoss (E : ℕ → ℕ) (N : ℕ) (φ : ℕ → ℝ) (Q : ℕ → ℝ)
    (τ : List ℕ) : ℝ :=
  -2 * ((segmentBounds N τ).map (fun seg => bernoulliSegmentLogLik E seg.1 seg.2)).sum +
    φ N * Q τ.length

/-- Unfolding lemma for `penalizedLoss`. -/
theorem penalizedLoss_def (E : ℕ → ℕ) (N : ℕ) (φ : ℕ → ℝ) (Q : ℕ → ℝ) (τ : List ℕ) :
    penalizedLoss E N φ Q τ =
      -2 * ((segmentBounds N τ).map (fun seg => bernoulliSegmentLogLik E seg.1 seg.2)).sum +
        φ N * Q τ.length := rfl

private theorem list_sum_nonpos (l : List ℝ) (hl : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (by simp); have hxs := ih fun y hy => hl y (by simp [hy])
    simp only [List.sum_cons]; linarith

/-- Since every segment log-likelihood is non-positive, the negative log-likelihood term
`-2 \sum \ell_i` is non-negative, so `penalizedLoss` is bounded below by `\phi(N) Q(k)`. -/
theorem penalizedLoss_ge_penalty (E : ℕ → ℕ) (N : ℕ) (φ : ℕ → ℝ) (Q : ℕ → ℝ) (τ : List ℕ) :
    φ N * Q τ.length ≤ penalizedLoss E N φ Q τ := by
  rw [penalizedLoss_def]
  have hsum := list_sum_nonpos
    ((segmentBounds N τ).map (fun seg => bernoulliSegmentLogLik E seg.1 seg.2)) fun x hx => by
      rcases List.mem_map.mp hx with ⟨seg, _, rfl⟩
      exact bernoulliSegmentLogLik_nonpos E seg.1 seg.2
  linarith

/-! ### Recurrence Times -/

/-- Auxiliary accumulator for `recurrenceTimes`. -/
@[nolint defsWithUnderscore, expose] def recurrenceTimesAux (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | true :: rest => acc :: recurrenceTimesAux 0 rest
  | false :: rest => recurrenceTimesAux (acc + 1) rest

/-- Sequence of `M + 1` recurrence times `{R_t}_{t=1}^{M+1}` counting consecutive `false`
entries before each `true` and after the final `true`. -/
@[nolint defsWithUnderscore, expose]
def recurrenceTimes (E : List Bool) : List ℕ := recurrenceTimesAux 0 E

/-- Unfolding lemma for `recurrenceTimes`. -/
theorem recurrenceTimes_def (E : List Bool) : recurrenceTimes E = recurrenceTimesAux 0 E := rfl

/-- Recurrence times of the empty sequence `[]` are `[0]`. -/
@[simp]
theorem recurrenceTimes_nil : recurrenceTimes [] = [0] := rfl

private theorem recurrenceTimesAux_length (acc : ℕ) (E : List Bool) :
    (recurrenceTimesAux acc E).length = E.count true + 1 := by
  induction E generalizing acc with | nil => simp [recurrenceTimesAux] | cons b rest ih =>
    cases b <;> simp [recurrenceTimesAux, ih]

/-- A binary sequence with `M = E.count true` ones produces `M + 1` recurrence times. -/
@[simp]
theorem recurrenceTimes_length (E : List Bool) :
    (recurrenceTimes E).length = E.count true + 1 := recurrenceTimesAux_length 0 E

private theorem recurrenceTimesAux_sum (acc : ℕ) (E : List Bool) :
    (recurrenceTimesAux acc E).sum = acc + E.count false := by
  induction E generalizing acc with
  | nil => simp [recurrenceTimesAux]
  | cons b rest ih =>
    cases b
    · simp [recurrenceTimesAux, ih]; omega
    · simp [recurrenceTimesAux, ih]

/-- The `M + 1` recurrence times sum to `E.count false = N - M`. -/
@[simp]
theorem recurrenceTimes_sum (E : List Bool) :
    (recurrenceTimes E).sum = E.count false := by
  simpa [recurrenceTimes_def] using recurrenceTimesAux_sum 0 E

/-- Sum of recurrence times plus number of `true` entries equals the sequence length `N`. -/
theorem recurrenceTimes_sum_add_count_true (E : List Bool) :
    (recurrenceTimes E).sum + E.count true = E.length := by
  rw [recurrenceTimes_sum]
  induction E with
  | nil => simp
  | cons b rest ih =>
    cases b
    · simp; omega
    · simp; omega

/-- `recurrenceTimes E` is always non-empty. -/
theorem recurrenceTimes_ne_nil (E : List Bool) : recurrenceTimes E ≠ [] := by
  intro h; have := recurrenceTimes_length E; simp [h] at this

end Papers.arxiv_2105_05341

end
