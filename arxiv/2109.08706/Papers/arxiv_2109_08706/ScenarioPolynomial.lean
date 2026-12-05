module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Garatti--Campi Scenario Polynomial and Its Two Nonnegative Roots

This module formalizes the Garatti--Campi polynomial equation governing the posteriori risk bounds
for scenario convex optimization and proves unconditionally under standard Lean axioms that for
every sample size `K`, support count `k < K`, and confidence parameter `β ∈ (0, 1)`, the polynomial
has **exactly two** roots `garattiCampiLowerRoot K k β < garattiCampiUpperRoot K k β` in `[0, ∞)`.

## Mathematical overview

For sample size `K : ℕ`, support count `k : ℕ`, and confidence parameter `β : ℝ`, the
Garatti--Campi polynomial is
$$P_{K, k, \beta}(t) = \binom{K}{k} t^{K - k}
  - \frac{\beta}{2K} \sum_{i = k}^{K - 1} \binom{i}{k} t^{i - k}
  - \frac{\beta}{6K} \sum_{i = K + 1}^{4K} \binom{i}{k} t^{i - k}.$$

We establish the complete root and sign theory of $P_{K, k, \beta}$ on $[0, \infty)$:
1. **Boundary evaluations**: For `k < K`, $P_{K, k, \beta}(0) = -\beta / (2K) < 0$ when $\beta > 0$;
   for `k = 0` and `0 < K`, $P_{K, 0, \beta}(1) = 1 - \beta > 0$ when $\beta < 1$.
2. **Degeneration at `k = K`**: When `k = K` (with `0 < K` and `0 < β`), the first sum vanishes,
   $P_{K, K, \beta}(0) = 1$, and $P_{K, K, \beta}$ is strictly decreasing on $[0, \infty)$ toward
   $-\infty$, yielding a **unique** nonnegative root rather than two roots.
3. **Beta-integral positivity in `(0, 1]`**: Weighting $P_{K, k, \beta}(t)$ against the Beta
   density $k (1 - t)^{k - 1}$ on $[0, 1]$ (for $1 \le k < K$) turns every term $\binom{i}{k}
   t^{i - k}$ into unit mass $1$, giving total integral
   $1 - \beta \left(\frac{K - k}{2K} + \frac{1}{2}\right) > 0$ for $\beta \in (0, 1)$ and hence a
   strict peak point $t_0 \in (0, 1]$ with $P_{K, k, \beta}(t_0) > 0$.
4. **Strict concavity after normalization & exact two roots**: Dividing $P_{K, k, \beta}(t)$ by
   $t^{K - k}$ on $(0, \infty)$ produces a strictly concave function on $(0, \infty)$ that is
   negative near $0^+$, strictly positive at $t_0 \in (0, 1]$, and negative for large $t$, forcing
   exactly two nonnegative roots $\underline{t}(k) < \bar{t}(k)$ and strict negativity of
   $P_{K, k, \beta}(t)$ outside $[\underline{t}(k), \bar{t}(k)]$.
5. **Risk bound functions**: Defining $\bar{\varepsilon}(k) = 1 - \underline{t}(k)$ and
   $\underline{\varepsilon}(k) = \max(0, 1 - \bar{t}(k))$, we prove for $v \ge 0$ that
   $\underline{\varepsilon}(k) \le v \le \bar{\varepsilon}(k) \iff 1 - v \in
   [\underline{t}(k), \bar{t}(k)]$, and compute $P_{4, 2, 1/4}(1) = -53/48 < 0$, which implies
   $\underline{\varepsilon}(2) > 0$ at $(K, k, \beta) = (4, 2, 1/4)$.

## Main declarations

* `Papers.arxiv_2109_08706.garattiCampiPoly`: the Garatti--Campi scenario polynomial.
* `Papers.arxiv_2109_08706.existsUnique_nonneg_root_garattiCampiPoly_self`: at `k = K`, the
  polynomial has a unique root in `[0, ∞)`, demonstrating sharpness of `k < K`.
* `Papers.arxiv_2109_08706.exists_pos_garattiCampiPoly_in_Ioc`: existence of `t₀ ∈ (0, 1]` with
  `0 < garattiCampiPoly K k β t₀` for `k < K` and `β ∈ (0, 1)`.
* `Papers.arxiv_2109_08706.garattiCampiLowerRoot`,
  `Papers.arxiv_2109_08706.garattiCampiUpperRoot`: the lower root $\underline{t}(k)$ and upper
  root $\bar{t}(k)$ in `[0, ∞)`.
* `Papers.arxiv_2109_08706.garattiCampiPoly_nonneg_roots_eq`: exact two-element characterization
  `{t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0} = {garattiCampiLowerRoot K k β,
  garattiCampiUpperRoot K k β}`.
* `Papers.arxiv_2109_08706.garattiCampiPoly_neg_of_not_mem_Icc`,
  `Papers.arxiv_2109_08706.choose_mul_pow_lt_of_not_mem_Icc`: strict polynomial inequality outside
  the closed root interval.
* `Papers.arxiv_2109_08706.garattiCampiLowerEps`,
  `Papers.arxiv_2109_08706.garattiCampiUpperEps`,
  `Papers.arxiv_2109_08706.mem_garattiCampiEps_Icc_iff`: risk bound functions
  $\underline{\varepsilon}(k), \bar{\varepsilon}(k)$ and their duality with the root interval.
* `Papers.arxiv_2109_08706.garattiCampiPoly_four_two_quarter_one`,
  `Papers.arxiv_2109_08706.garattiCampiLowerEps_four_two_quarter_pos`: explicit evaluation at
  `(K, k, β) = (4, 2, 1/4)` certifying `0 < garattiCampiLowerEps 4 2 (1 / 4)`.

## Source correspondence

* `arxiv_Sep15_2021.tex`, lines 263--274 and lines 436--444: polynomial equation, exact two
  nonnegative roots $\underline{t}(k), \bar{t}(k)$, and risk bounds
  $\underline{\varepsilon}(k), \bar{\varepsilon}(k)$ (citing Garatti & Campi 2019, Theorem 1).

## Formalization Notes

* In `arXiv:2109.08706v1`, Equations `\label{eq:poly-eq}` (line 267) and
  `\label{eq:poly-scenario-otr}` (line 439) write `t^{N - k}` and `\sum_{i = N + 1}^{4K}` with an
  unbound symbol `N` where the sample size in the paper is `K` (matching `N` in Garatti & Campi
  2019, Theorem 1). In `garattiCampiPoly`, `N` is repaired to `K`.
* In `\label{prop:scenario-classic-theorem}` (lines 264--269), the two-root claim for
  `k ∈ {0, 1, ..., n̄}` requires the strict sample-size inequality `K > n̄` (so that `k < K`): at
  the boundary `k = K`, `existsUnique_nonneg_root_garattiCampiPoly_self` shows that only one root
  exists in `[0, ∞)`.
* At `(K, k, β) = (4, 2, 1/4)`, `garattiCampiLowerEps_four_two_quarter_pos` shows
  $\underline{\varepsilon}(2) > 0$, used downstream to show that degenerate scenario programs with
  zero true risk can violate the lower bound $\underline{\varepsilon}(s^*) \le V(\pi^*)$.
-/

public section

namespace Papers.arxiv_2109_08706

/-! ### Section 1: Garatti--Campi Polynomial Definition and Boundary Evaluations -/

/-- The Garatti--Campi scenario polynomial in `t` for sample size `K`, support count `k`, and
confidence parameter `β`:
$$\binom{K}{k} t^{K - k} - \frac{\beta}{2K} \sum_{i = k}^{K - 1} \binom{i}{k} t^{i - k}
  - \frac{\beta}{6K} \sum_{i = K + 1}^{4K} \binom{i}{k} t^{i - k}.$$ -/
noncomputable def garattiCampiPoly (K k : ℕ) (β t : ℝ) : ℝ :=
  (K.choose k : ℝ) * t ^ (K - k)
    - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ (i - k)
    - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ (i - k)

/-- Explicit unfolding formula for `garattiCampiPoly`. -/
theorem garattiCampiPoly_def (K k : ℕ) (β t : ℝ) :
    garattiCampiPoly K k β t =
      (K.choose k : ℝ) * t ^ (K - k)
        - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ (i - k)
        - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ (i - k) := by
  rfl

/-- Continuity of `garattiCampiPoly K k β` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_garattiCampiPoly (K k : ℕ) (β : ℝ) :
    Continuous (garattiCampiPoly K k β) := by
  unfold garattiCampiPoly
  fun_prop

/-- For `k < K`, evaluating `garattiCampiPoly K k β` at `t = 0` isolates the `i = k` constant term
`-(β / (2 * K))`. -/
theorem garattiCampiPoly_zero_of_lt {K k : ℕ} (hk : k < K) {β : ℝ} :
    garattiCampiPoly K k β 0 = -(β / (2 * K)) := by
  have hKk : K - k ≠ 0 := Nat.sub_ne_zero_of_lt hk
  have hsum1 : ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * (0 : ℝ) ^ (i - k) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i hi hik
      have hki : k < i := lt_of_le_of_ne (Finset.mem_Ico.mp hi).1 hik.symm
      rw [zero_pow (Nat.sub_ne_zero_of_lt hki), mul_zero]
    · intro hk_not_mem
      exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩) hk_not_mem
  have hsum2 : ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * (0 : ℝ) ^ (i - k) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hki : k < i := lt_of_lt_of_le hk (Nat.le_of_succ_le (Finset.mem_Icc.mp hi).1)
    rw [zero_pow (Nat.sub_ne_zero_of_lt hki), mul_zero]
  rw [garattiCampiPoly_def, zero_pow hKk, hsum1, hsum2]
  ring

/-- For `k < K` and `0 < β`, `garattiCampiPoly K k β 0` is strictly negative. -/
theorem garattiCampiPoly_zero_neg {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : 0 < β) :
    garattiCampiPoly K k β 0 < 0 := by
  rw [garattiCampiPoly_zero_of_lt hk]
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  linarith [div_pos hβ (mul_pos zero_lt_two hK)]

/-- For `0 < K` and `k = 0`, evaluating `garattiCampiPoly K 0 β` at `t = 1` gives `1 - β`. -/
theorem garattiCampiPoly_zero_one {K : ℕ} (hK : 0 < K) {β : ℝ} :
    garattiCampiPoly K 0 β 1 = 1 - β := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hcard : ((4 * K + 1 - (K + 1) : ℕ) : ℝ) = 3 * (K : ℝ) := by
    have hnat : 4 * K + 1 - (K + 1) = 3 * K := by omega
    rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
  rw [garattiCampiPoly_def]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_pow, mul_one, Finset.sum_const,
    Nat.card_Ico, Nat.card_Icc, nsmul_eq_mul]
  rw [hcard]
  field_simp
  ring

/-- For `0 < K`, `k = 0`, and `β < 1`, `garattiCampiPoly K 0 β 1` is strictly positive. -/
theorem garattiCampiPoly_zero_one_pos {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : β < 1) :
    0 < garattiCampiPoly K 0 β 1 := by
  rw [garattiCampiPoly_zero_one hK]
  linarith

/-! ### Section 2: Single-Root Degeneration at `k = K` -/

/-- At `k = K`, `garattiCampiPoly K K β 0 = 1`. -/
@[simp, grind =]
theorem garattiCampiPoly_self_zero (K : ℕ) (β : ℝ) :
    garattiCampiPoly K K β 0 = 1 := by
  have hsum2 : ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose K : ℝ) * (0 : ℝ) ^ (i - K) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hKi : K < i := Nat.lt_of_succ_le (Finset.mem_Icc.mp hi).1
    rw [zero_pow (Nat.sub_ne_zero_of_lt hKi), mul_zero]
  rw [garattiCampiPoly_def, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, Finset.Ico_self,
    Finset.sum_empty, hsum2]
  ring

/-- At `k = K` with `0 < K` and `0 < β`, `garattiCampiPoly K K β` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_garattiCampiPoly_self {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (garattiCampiPoly K K β) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [garattiCampiPoly_def, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
    Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
  have hcoeff : 0 < β / (6 * (K : ℝ)) := by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    positivity
  have hsum_lt :
      ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose K : ℝ) * x ^ (i - K) <
        ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose K : ℝ) * y ^ (i - K) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨K + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (Nat.cast_nonneg _)
    · have hchoose : (0 : ℝ) < ((K + 1).choose K : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ K))
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) hchoose
  linarith [mul_lt_mul_of_pos_left hsum_lt hcoeff]

/-- At the boundary `k = K` (for `0 < K` and `0 < β`), `garattiCampiPoly K K β` has a **unique**
nonnegative root rather than two distinct roots, certifying sharpness of the `k < K` hypothesis. -/
theorem existsUnique_nonneg_root_garattiCampiPoly_self {K : ℕ} (hK : 0 < K) {β : ℝ}
    (hβ : 0 < β) : ∃! t : ℝ, 0 ≤ t ∧ garattiCampiPoly K K β t = 0 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let T : ℝ := (6 * (K : ℝ)) / β + 1
  have hT_pos : 0 < T := by positivity
  have hT_neg : garattiCampiPoly K K β T < 0 := by
    have hmem : K + 1 ∈ Finset.Icc (K + 1) (4 * K) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm : T ≤ ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose K : ℝ) * T ^ (i - K) := by
      have hsingle := Finset.single_le_sum
        (f := fun i : ℕ ↦ (i.choose K : ℝ) * T ^ (i - K))
        (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hT_pos.le _)) hmem
      have hchoose : (1 : ℝ) ≤ ((K + 1).choose K : ℝ) :=
        Nat.one_le_cast.mpr (Nat.choose_pos (Nat.le_succ K))
      have hpow : T ^ ((K + 1) - K) = T := by
        rw [Nat.add_sub_cancel_left, pow_one]
      rw [hpow] at hsingle
      nlinarith
    have hcoeff : 0 < β / (6 * (K : ℝ)) := by positivity
    have hprod : 1 < (β / (6 * (K : ℝ))) * T := by
      have hEq : (β / (6 * (K : ℝ))) * T = 1 + β / (6 * (K : ℝ)) := by
        dsimp [T]
        field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm hcoeff.le
    rw [garattiCampiPoly_def, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
      Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    linarith
  have h0 : garattiCampiPoly K K β 0 = 1 := garattiCampiPoly_self_zero K β
  have hmem_zero : (0 : ℝ) ∈ Set.Icc (garattiCampiPoly K K β T) (garattiCampiPoly K K β 0) :=
    ⟨hT_neg.le, by linarith⟩
  obtain ⟨r, hr_Icc, hr_zero⟩ :=
    intermediate_value_Icc' hT_pos.le (continuous_garattiCampiPoly K K β).continuousOn hmem_zero
  refine ⟨r, ⟨hr_Icc.1, hr_zero⟩, fun t ⟨ht_nonneg, ht_zero⟩ ↦ ?_⟩
  exact (strictAntiOn_garattiCampiPoly_self hK hβ).injOn ht_nonneg hr_Icc.1
    (ht_zero.trans hr_zero.symm)

/-! ### Section 3: Beta-Integral Positivity on `(0, 1]` -/

/-- Auxiliary Beta-type polynomial moment $\int_0^1 (1 - t)^m t^n \, dt$. -/
private noncomputable def betaMoment (m n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) ^ m * t ^ n

private lemma betaMoment_zero (n : ℕ) : betaMoment 0 n = 1 / (n + 1 : ℝ) := by
  simp [betaMoment, integral_pow]

private lemma betaMoment_succ_mul (m n : ℕ) :
    (n + 1 : ℝ) * betaMoment (m + 1) n = (m + 1 : ℝ) * betaMoment m (n + 1) := by
  let F : ℝ → ℝ := fun t ↦ (1 - t) ^ (m + 1) * t ^ (n + 1)
  let F' : ℝ → ℝ := fun t ↦
    (n + 1 : ℝ) * ((1 - t) ^ (m + 1) * t ^ n) - (m + 1 : ℝ) * ((1 - t) ^ m * t ^ (n + 1))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t _
    have h1 := (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h2 := h1.fun_pow (m + 1)
    have h3 := hasDerivAt_pow (n + 1) t
    convert h2.fun_mul h3 using 1
    simp only [F', Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ m * t ^ (n + 1))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * t ^ (n + 1)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (m + 1) * t ^ n)
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m + 1) * t ^ n).intervalIntegrable 0 1
  have hintF' : IntervalIntegrable F' MeasureTheory.volume 0 1 :=
    (hint2.const_mul (n + 1 : ℝ)).sub (hint1.const_mul (m + 1 : ℝ))
  have hftc : ∫ t in (0 : ℝ)..1, F' t = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF'
  have hF10 : F 1 - F 0 = 0 := by simp [F]
  rw [hF10] at hftc
  dsimp [F'] at hftc
  rw [intervalIntegral.integral_sub (hint2.const_mul (n + 1 : ℝ)) (hint1.const_mul (m + 1 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  dsimp [betaMoment]
  linarith

private lemma choose_mul_betaMoment :
    ∀ m n : ℕ, ((m + 1 : ℝ) * ((m + 1 + n).choose (m + 1) : ℝ)) * betaMoment m n = 1
  | 0, n => by
    rw [betaMoment_zero, Nat.zero_add, Nat.add_comm 1 n, Nat.choose_one_right, Nat.cast_zero,
      zero_add, one_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  | m + 1, n => by
    have hnat : (m + 2 + n).choose (m + 2) * (m + 2) =
        (m + 2 + n).choose (m + 1) * (n + 1) := by
      have h := Nat.choose_succ_right_eq (m + 2 + n) (m + 1)
      have hsub : m + 2 + n - (m + 1) = n + 1 := by omega
      rwa [hsub] at h
    have hcast : ((m + 2 + n).choose (m + 2) : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) =
        ((m + 2 + n).choose (m + 1) : ℝ) * (n + 1 : ℝ) := by
      have hcast' : ((m + 2 + n).choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) =
          ((m + 2 + n).choose (m + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast' ⊢
      linarith
    have heq : m + 1 + 1 + n = m + 2 + n := by omega
    have heq' : m + 2 + n = m + 1 + (n + 1) := by omega
    calc
      (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 + 1 + n).choose (m + 1 + 1) : ℝ)) * betaMoment (m + 1) n
          = (((m + 2 + n).choose (m + 2) : ℝ) * ((m + 1 : ℕ) + 1 : ℝ)) *
              betaMoment (m + 1) n := by
            rw [heq]
            ring
      _ = ((m + 2 + n).choose (m + 1) : ℝ) * ((n + 1 : ℝ) * betaMoment (m + 1) n) := by
            rw [hcast, mul_assoc]
      _ = ((m + 2 + n).choose (m + 1) : ℝ) * ((m + 1 : ℝ) * betaMoment m (n + 1)) := by
            rw [betaMoment_succ_mul]
      _ = ((m + 1 : ℝ) * ((m + 1 + (n + 1)).choose (m + 1) : ℝ)) * betaMoment m (n + 1) := by
            rw [heq']
            ring
      _ = 1 := choose_mul_betaMoment m (n + 1)

private lemma integral_weight_mul_choose_pow {k i : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) :
    ∫ t in (0 : ℝ)..1, (k : ℝ) * (1 - t) ^ (k - 1) * ((i.choose k : ℝ) * t ^ (i - k)) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hki
  simp only [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left]
  have hrew : (fun t : ℝ ↦
      ((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (((m + 1 + n).choose (m + 1) : ℝ) * t ^ n)) =
      fun t : ℝ ↦ (((m + 1 : ℝ) * ((m + 1 + n).choose (m + 1) : ℝ)) * ((1 - t) ^ m * t ^ n)) := by
    ext t
    push_cast
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  exact choose_mul_betaMoment m n

private lemma integral_weight_mul_garattiCampiPoly {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K)
    (β : ℝ) :
    ∫ t in (0 : ℝ)..1, (k : ℝ) * (1 - t) ^ (k - 1) * garattiCampiPoly K k β t =
      1 - (β / (2 * K)) * ((K - k : ℕ) : ℝ) - (β / (6 * K)) * (3 * (K : ℝ)) := by
  let w : ℝ → ℝ := fun t ↦ (k : ℝ) * (1 - t) ^ (k - 1)
  let term : ℕ → ℝ → ℝ := fun i t ↦ (i.choose k : ℝ) * t ^ (i - k)
  have hint_term : ∀ i : ℕ, IntervalIntegrable (fun t ↦ w t * term i t) MeasureTheory.volume 0 1 :=
    fun i ↦ (by fun_prop : Continuous fun t ↦ w t * term i t).intervalIntegrable 0 1
  have hint_sum1 : IntervalIntegrable
      (fun t ↦ (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, w t * term i t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t ↦ (β / (2 * K)) *
      ∑ i ∈ Finset.Ico k K, w t * term i t).intervalIntegrable 0 1
  have hint_sum2 : IntervalIntegrable
      (fun t ↦ (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), w t * term i t)
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t ↦ (β / (6 * K)) *
      ∑ i ∈ Finset.Icc (K + 1) (4 * K), w t * term i t).intervalIntegrable 0 1
  have hfun : (fun t : ℝ ↦ w t * garattiCampiPoly K k β t) = fun t : ℝ ↦
      w t * term K t - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, w t * term i t
        - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), w t * term i t := by
    ext t
    have hs1 : w t * ∑ i ∈ Finset.Ico k K, term i t =
        ∑ i ∈ Finset.Ico k K, w t * term i t := Finset.mul_sum _ _ _
    have hs2 : w t * ∑ i ∈ Finset.Icc (K + 1) (4 * K), term i t =
        ∑ i ∈ Finset.Icc (K + 1) (4 * K), w t * term i t := Finset.mul_sum _ _ _
    rw [garattiCampiPoly_def]
    change w t * (term K t - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, term i t
        - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), term i t) = _
    rw [← hs1, ← hs2]
    ring
  change ∫ t in (0 : ℝ)..1, w t * garattiCampiPoly K k β t = _
  rw [hfun, intervalIntegral.integral_sub ((hint_term K).sub hint_sum1) hint_sum2,
    intervalIntegral.integral_sub (hint_term K) hint_sum1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ ↦ hint_term i),
    intervalIntegral.integral_finsetSum (fun i _ ↦ hint_term i)]
  have hIK : ∫ t in (0 : ℝ)..1, w t * term K t = 1 :=
    integral_weight_mul_choose_pow hk1 hkK.le
  have hI1 : ∑ i ∈ Finset.Ico k K, ∫ t in (0 : ℝ)..1, w t * term i t = ((K - k : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦
      integral_weight_mul_choose_pow hk1 (Finset.mem_Ico.mp hi).1,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hI2 : ∑ i ∈ Finset.Icc (K + 1) (4 * K), ∫ t in (0 : ℝ)..1, w t * term i t =
      3 * (K : ℝ) := by
    have hcard : 4 * K + 1 - (K + 1) = 3 * K := by omega
    rw [Finset.sum_congr rfl fun i hi ↦
      integral_weight_mul_choose_pow hk1
        (le_trans hkK.le (Nat.le_of_succ_le (Finset.mem_Icc.mp hi).1)),
      Finset.sum_const, Nat.card_Icc, hcard, nsmul_eq_mul, mul_one, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [hIK, hI1, hI2]

/-- For every `k < K` and `β ∈ (0, 1)`, there exists a point `t₀ ∈ (0, 1]` at which
`garattiCampiPoly K k β t₀ > 0`. -/
theorem exists_pos_garattiCampiPoly_in_Ioc {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, 0 < garattiCampiPoly K k β t₀ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    exact garattiCampiPoly_zero_one_pos hk hβ.2
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hint_pos :
        0 < ∫ t in (0 : ℝ)..1, (k : ℝ) * (1 - t) ^ (k - 1) * garattiCampiPoly K k β t := by
      rw [integral_weight_mul_garattiCampiPoly hk1 hk β]
      have hsub : ((K - k : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := Nat.cast_sub hk.le
      rw [hsub]
      have hsim : (β / (2 * (K : ℝ))) * ((K : ℝ) - (k : ℝ)) +
          (β / (6 * (K : ℝ))) * (3 * (K : ℝ)) =
          β * ((2 * (K : ℝ) - (k : ℝ)) / (2 * (K : ℝ))) := by
        field_simp
        ring
      have hfrac_pos : 0 < (2 * (K : ℝ) - (k : ℝ)) / (2 * (K : ℝ)) := by
        have hk_lt_2K : (k : ℝ) < 2 * (K : ℝ) := by
          have : (k : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hk
          linarith
        exact div_pos (by linarith) (by positivity)
      have hfrac_lt_one : (2 * (K : ℝ) - (k : ℝ)) / (2 * (K : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hprod_lt_one : β * ((2 * (K : ℝ) - (k : ℝ)) / (2 * (K : ℝ))) < 1 := by
        nlinarith [hβ.1, hβ.2]
      linarith
    by_contra! hle
    have hnonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (k : ℝ) * (1 - t) ^ (k - 1) * garattiCampiPoly K k β t ≤ 0 := by
      intro t ht
      have hw : 0 ≤ (k : ℝ) * (1 - t) ^ (k - 1) :=
        mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr ht.2) _)
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact mul_nonpos_of_nonneg_of_nonpos hw (garattiCampiPoly_zero_neg hk hβ.1).le
      · exact mul_nonpos_of_nonneg_of_nonpos hw (hle t ⟨ht_pos, ht.2⟩)
    have hint_neg :
        0 ≤ ∫ t in (0 : ℝ)..1, -((k : ℝ) * (1 - t) ^ (k - 1) * garattiCampiPoly K k β t) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ neg_nonneg.mpr (hnonpos t ht)
    rw [intervalIntegral.integral_neg] at hint_neg
    linarith

/-! ### Section 4: Strict Concavity After Normalization and Exact Two Roots -/

/-- The normalized Garatti--Campi function $g(t) = t^{-(K - k)} P_{K, k, \beta}(t)$ on
$(0, \infty)$, whose positive-axis zeros and strict signs coincide with those of
`garattiCampiPoly`. -/
private noncomputable def normalizedPoly (K k : ℕ) (β t : ℝ) : ℝ :=
  (K.choose k : ℝ)
    - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))
    - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))

private lemma garattiCampiPoly_eq_pow_mul_normalizedPoly {K k : ℕ} (hk : k ≤ K) (β : ℝ) {t : ℝ}
    (ht : 0 < t) :
    garattiCampiPoly K k β t = t ^ (K - k) * normalizedPoly K k β t := by
  have hterm : ∀ {i : ℕ}, k ≤ i →
      t ^ (K - k) * ((i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) =
        (i.choose k : ℝ) * t ^ (i - k) := by
    intro i hki
    have hexp : ((K - k : ℕ) : ℤ) + ((i : ℤ) - (K : ℤ)) = ((i - k : ℕ) : ℤ) := by omega
    calc
      t ^ (K - k) * ((i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ)))
          = (i.choose k : ℝ) * (t ^ ((K - k : ℕ) : ℤ) * t ^ ((i : ℤ) - (K : ℤ))) := by
            rw [zpow_natCast]
            ring
      _ = (i.choose k : ℝ) * t ^ (((K - k : ℕ) : ℤ) + ((i : ℤ) - (K : ℤ))) := by
            rw [← zpow_add₀ ht.ne']
      _ = (i.choose k : ℝ) * t ^ (i - k) := by
            rw [hexp, zpow_natCast]
  have hsum1 :
      t ^ (K - k) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ)) =
        ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ (i - k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hterm (Finset.mem_Ico.mp hi).1
  have hsum2 :
      t ^ (K - k) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ)) =
        ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ (i - k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦
      hterm (le_trans hk (Nat.le_of_succ_le (Finset.mem_Icc.mp hi).1))
  unfold garattiCampiPoly normalizedPoly
  calc
    (K.choose k : ℝ) * t ^ (K - k)
        - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ (i - k)
        - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ (i - k)
        = (K.choose k : ℝ) * t ^ (K - k)
            - (β / (2 * K)) *
              (t ^ (K - k) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ)))
            - (β / (6 * K)) *
              (t ^ (K - k) * ∑ i ∈ Finset.Icc (K + 1) (4 * K),
                (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) := by
          rw [hsum1, hsum2]
    _ = t ^ (K - k) *
          ((K.choose k : ℝ)
            - (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))
            - (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K),
                (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) := by
          ring

private lemma garattiCampiPoly_eq_zero_iff_normalizedPoly {K k : ℕ} (hk : k ≤ K) {β t : ℝ}
    (ht : 0 < t) :
    garattiCampiPoly K k β t = 0 ↔ normalizedPoly K k β t = 0 := by
  rw [garattiCampiPoly_eq_pow_mul_normalizedPoly hk β ht, mul_eq_zero]
  have hpow : t ^ (K - k) ≠ 0 := pow_ne_zero _ ht.ne'
  simp [hpow]

private lemma garattiCampiPoly_pos_iff_normalizedPoly {K k : ℕ} (hk : k ≤ K) {β t : ℝ}
    (ht : 0 < t) :
    0 < garattiCampiPoly K k β t ↔ 0 < normalizedPoly K k β t := by
  rw [garattiCampiPoly_eq_pow_mul_normalizedPoly hk β ht]
  exact mul_pos_iff_of_pos_left (pow_pos ht _)

private lemma garattiCampiPoly_neg_iff_normalizedPoly {K k : ℕ} (hk : k ≤ K) {β t : ℝ}
    (ht : 0 < t) :
    garattiCampiPoly K k β t < 0 ↔ normalizedPoly K k β t < 0 := by
  rw [garattiCampiPoly_eq_pow_mul_normalizedPoly hk β ht]
  have hpow : 0 < t ^ (K - k) := pow_pos ht _
  exact ⟨fun h ↦ neg_of_mul_neg_right h hpow.le, fun h ↦ mul_neg_of_pos_of_neg hpow h⟩

private lemma convexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ConvexOn ℝ s f) : ConvexOn ℝ s (fun t ↦ c * f t) := by
  simpa only [smul_eq_mul] using hf.smul hc

private lemma strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : StrictConvexOn ℝ s f) : StrictConvexOn ℝ s (fun t ↦ c * f t) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc
  simpa only [smul_eq_mul, mul_add, mul_left_comm c] using hlt

private lemma convexOn_finset_sum {ι : Type*} {s : Set ℝ} (hs : Convex ℝ s) (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun t ↦ ∑ i ∈ I, f i t) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa only [smul_eq_mul] using (hf i hi).2 hx hy ha hb hab

private lemma strictConcaveOn_normalizedPoly {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (normalizedPoly K k β) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hk_mem : k ∈ Finset.Ico k K := Finset.mem_Ico.mpr ⟨le_rfl, hk⟩
  have hk_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (k.choose k : ℝ) * t ^ ((k : ℤ) - (K : ℤ))) := by
    have hm0 : (k : ℤ) - (K : ℤ) ≠ 0 := by omega
    have hm1 : (k : ℤ) - (K : ℤ) ≠ 1 := by omega
    simpa [Nat.choose_self] using strictConvexOn_zpow hm0 hm1
  have herase_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ ∑ i ∈ (Finset.Ico k K).erase k,
        (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) :=
    convexOn_finset_sum (convex_Ioi 0) _ fun i _ ↦
      convexOn_const_mul (Nat.cast_nonneg _) (convexOn_zpow _)
  have hsum1_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (β / (2 * K)) *
        ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) := by
    refine strictConvexOn_const_mul (by positivity) ?_
    have hsplit : (fun t : ℝ ↦
        ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) =
        (fun t : ℝ ↦ (k.choose k : ℝ) * t ^ ((k : ℤ) - (K : ℤ))) +
        (fun t : ℝ ↦ ∑ i ∈ (Finset.Ico k K).erase k,
          (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) := by
      ext t
      exact (Finset.add_sum_erase _ _ hk_mem).symm
    rw [hsplit]
    exact hk_strict.add_convexOn herase_conv
  have hsum2_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (β / (6 * K)) *
        ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ ((i : ℤ) - (K : ℤ))) :=
    convexOn_const_mul (by positivity) <|
      convexOn_finset_sum (convex_Ioi 0) _ fun i _ ↦
        convexOn_const_mul (Nat.cast_nonneg _) (convexOn_zpow _)
  exact ((concaveOn_const (K.choose k : ℝ) (convex_Ioi 0)).sub_strictConvexOn
    hsum1_strict).sub_convexOn hsum2_conv

private lemma min_lt_normalizedPoly_of_lt {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : 0 < β)
    {x z y : ℝ} (hx : 0 < x) (hxz : x < z) (hzy : z < y) :
    min (normalizedPoly K k β x) (normalizedPoly K k β y) < normalizedPoly K k β z := by
  have hy : 0 < y := hx.trans (hxz.trans hzy)
  have hxy : x ≠ y := (hxz.trans hzy).ne
  exact (strictConcaveOn_normalizedPoly hk hβ).lt_on_openSegment hx hy hxy
    (Ioo_subset_openSegment ⟨hxz, hzy⟩)

private lemma exists_gt_one_garattiCampiPoly_neg {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : 0 < β) :
    ∃ T > 1, garattiCampiPoly K k β T < 0 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  let T : ℝ := max 2 (((K.choose k : ℝ) + 1) * (6 * (K : ℝ)) / β)
  have hT_gt_one : 1 < T := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt_one
  refine ⟨T, hT_gt_one, (garattiCampiPoly_neg_iff_normalizedPoly hk.le hT_pos).mpr ?_⟩
  have hsum1_nonneg :
      0 ≤ (β / (2 * K)) *
        ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * T ^ ((i : ℤ) - (K : ℤ)) :=
    mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hT_pos.le _)
  have hmem : K + 1 ∈ Finset.Icc (K + 1) (4 * K) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hsum2_ge : T ≤
      ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * T ^ ((i : ℤ) - (K : ℤ)) := by
    have hsingle := Finset.single_le_sum
      (f := fun i : ℕ ↦ (i.choose k : ℝ) * T ^ ((i : ℤ) - (K : ℤ)))
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hT_pos.le _)) hmem
    have hexp : ((K + 1 : ℕ) : ℤ) - (K : ℤ) = 1 := by omega
    have hchoose : (1 : ℝ) ≤ ((K + 1).choose k : ℝ) :=
      Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
    rw [hexp, zpow_one] at hsingle
    nlinarith
  have hcoeff : 0 < β / (6 * (K : ℝ)) := by positivity
  have hT_bound : ((K.choose k : ℝ) + 1) * (6 * (K : ℝ)) / β ≤ T := le_max_right _ _
  have hprod_ge : (K.choose k : ℝ) + 1 ≤ (β / (6 * (K : ℝ))) * T := by
    have hmul := mul_le_mul_of_nonneg_left hT_bound hcoeff.le
    have hEq : (β / (6 * (K : ℝ))) * (((K.choose k : ℝ) + 1) * (6 * (K : ℝ)) / β) =
        (K.choose k : ℝ) + 1 := by
      field_simp
    linarith
  have hsum2_scaled : (K.choose k : ℝ) + 1 ≤
      (β / (6 * (K : ℝ))) *
        ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * T ^ ((i : ℤ) - (K : ℤ)) :=
    hprod_ge.trans (mul_le_mul_of_nonneg_left hsum2_ge hcoeff.le)
  unfold normalizedPoly
  linarith

/-- Bundled existence and sign profile of the two positive roots of `garattiCampiPoly K k β` for
`k < K` and `β ∈ (0, 1)`. -/
private lemma exists_two_roots_profile {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r₁ r₂ : ℝ,
      0 < r₁ ∧ r₁ < 1 ∧ r₁ < r₂ ∧
      garattiCampiPoly K k β r₁ = 0 ∧
      garattiCampiPoly K k β r₂ = 0 ∧
      (∀ t : ℝ, 0 ≤ t → t < r₁ → garattiCampiPoly K k β t < 0) ∧
      (∀ t : ℝ, r₁ < t → t < r₂ → 0 < garattiCampiPoly K k β t) ∧
      (∀ t : ℝ, r₂ < t → garattiCampiPoly K k β t < 0) := by
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_le_one⟩, ht₀_val⟩ := exists_pos_garattiCampiPoly_in_Ioc hk hβ
  have h0_neg : garattiCampiPoly K k β 0 < 0 := garattiCampiPoly_zero_neg hk hβ.1
  obtain ⟨r₁, hr₁_Icc, hr₁_zero⟩ := intermediate_value_Icc ht₀_pos.le
    (continuous_garattiCampiPoly K k β).continuousOn ⟨h0_neg.le, ht₀_val.le⟩
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_Icc.1 fun h ↦ by
    subst h
    exact absurd hr₁_zero h0_neg.ne
  have hr₁_lt_t₀ : r₁ < t₀ := lt_of_le_of_ne hr₁_Icc.2 fun h ↦ by
    rw [← h, hr₁_zero] at ht₀_val
    exact lt_irrefl 0 ht₀_val
  obtain ⟨T, hT_gt_one, hT_neg⟩ := exists_gt_one_garattiCampiPoly_neg hk hβ.1
  have ht₀_lt_T : t₀ < T := lt_of_le_of_lt ht₀_le_one hT_gt_one
  obtain ⟨r₂, hr₂_Icc, hr₂_zero⟩ := intermediate_value_Icc' ht₀_lt_T.le
    (continuous_garattiCampiPoly K k β).continuousOn ⟨hT_neg.le, ht₀_val.le⟩
  have ht₀_lt_r₂ : t₀ < r₂ := lt_of_le_of_ne hr₂_Icc.1 fun h ↦ by
    rw [h, hr₂_zero] at ht₀_val
    exact lt_irrefl 0 ht₀_val
  have hr₁_lt_r₂ : r₁ < r₂ := hr₁_lt_t₀.trans ht₀_lt_r₂
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  have hnorm_r₁ : normalizedPoly K k β r₁ = 0 :=
    (garattiCampiPoly_eq_zero_iff_normalizedPoly hk.le hr₁_pos).mp hr₁_zero
  have hnorm_r₂ : normalizedPoly K k β r₂ = 0 :=
    (garattiCampiPoly_eq_zero_iff_normalizedPoly hk.le hr₂_pos).mp hr₂_zero
  have hnorm_t₀ : 0 < normalizedPoly K k β t₀ :=
    (garattiCampiPoly_pos_iff_normalizedPoly hk.le ht₀_pos).mp ht₀_val
  refine ⟨r₁, r₂, hr₁_pos, lt_of_lt_of_le hr₁_lt_t₀ ht₀_le_one, hr₁_lt_r₂, hr₁_zero, hr₂_zero,
    ?_, ?_, ?_⟩
  · intro t ht0 htr₁
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · exact h0_neg
    · refine (garattiCampiPoly_neg_iff_normalizedPoly hk.le ht_pos).mpr ?_
      have hmin := min_lt_normalizedPoly_of_lt hk hβ.1 ht_pos htr₁ hr₁_lt_t₀
      rw [hnorm_r₁, min_lt_iff] at hmin
      exact hmin.resolve_right (not_lt.mpr hnorm_t₀.le)
  · intro t htr₁ htr₂
    have ht_pos : 0 < t := hr₁_pos.trans htr₁
    refine (garattiCampiPoly_pos_iff_normalizedPoly hk.le ht_pos).mpr ?_
    have hmin := min_lt_normalizedPoly_of_lt hk hβ.1 hr₁_pos htr₁ htr₂
    simpa [hnorm_r₁, hnorm_r₂] using hmin
  · intro t htr₂
    have ht_pos : 0 < t := hr₂_pos.trans htr₂
    refine (garattiCampiPoly_neg_iff_normalizedPoly hk.le ht_pos).mpr ?_
    have hmin := min_lt_normalizedPoly_of_lt hk hβ.1 ht₀_pos ht₀_lt_r₂ htr₂
    rw [hnorm_r₂, min_lt_iff] at hmin
    exact hmin.resolve_left (not_lt.mpr hnorm_t₀.le)

/-- The lower nonnegative root $\underline{t}(k)$ of `garattiCampiPoly K k β`. -/
noncomputable def garattiCampiLowerRoot (K k : ℕ) (β : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0}

/-- Explicit unfolding of `garattiCampiLowerRoot` as the infimum of nonnegative roots. -/
theorem garattiCampiLowerRoot_def (K k : ℕ) (β : ℝ) :
    garattiCampiLowerRoot K k β = sInf {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0} := by
  rfl

/-- The upper nonnegative root $\bar{t}(k)$ of `garattiCampiPoly K k β`. -/
noncomputable def garattiCampiUpperRoot (K k : ℕ) (β : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0}

/-- Explicit unfolding of `garattiCampiUpperRoot` as the supremum of nonnegative roots. -/
theorem garattiCampiUpperRoot_def (K k : ℕ) (β : ℝ) :
    garattiCampiUpperRoot K k β = sSup {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0} := by
  rfl

private lemma exists_roots_eq_lower_upper {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < garattiCampiLowerRoot K k β ∧
      garattiCampiLowerRoot K k β < 1 ∧
      garattiCampiLowerRoot K k β < garattiCampiUpperRoot K k β ∧
      garattiCampiPoly K k β (garattiCampiLowerRoot K k β) = 0 ∧
      garattiCampiPoly K k β (garattiCampiUpperRoot K k β) = 0 ∧
      {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0} =
        {garattiCampiLowerRoot K k β, garattiCampiUpperRoot K k β} ∧
      (∀ t : ℝ, 0 ≤ t → t < garattiCampiLowerRoot K k β → garattiCampiPoly K k β t < 0) ∧
      (∀ t : ℝ, garattiCampiLowerRoot K k β < t → t < garattiCampiUpperRoot K k β →
        0 < garattiCampiPoly K k β t) ∧
      (∀ t : ℝ, garattiCampiUpperRoot K k β < t → garattiCampiPoly K k β t < 0) := by
  obtain ⟨r₁, r₂, hr₁_pos, hr₁_lt_one, hr₁_lt_r₂, hr₁_zero, hr₂_zero, hneg_left, hpos_mid,
    hneg_right⟩ := exists_two_roots_profile hk hβ
  have hset : {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0} = {r₁, r₂} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht0, htz⟩
      rcases lt_trichotomy t r₁ with hlt1 | rfl | hgt1
      · exact absurd htz (hneg_left t ht0 hlt1).ne
      · exact Or.inl rfl
      · rcases lt_trichotomy t r₂ with hlt2 | rfl | hgt2
        · exact absurd htz (hpos_mid t hgt1 hlt2).ne'
        · exact Or.inr rfl
        · exact absurd htz (hneg_right t hgt2).ne
    · rintro (rfl | rfl)
      · exact ⟨hr₁_pos.le, hr₁_zero⟩
      · exact ⟨(hr₁_pos.trans hr₁_lt_r₂).le, hr₂_zero⟩
  have hlower : garattiCampiLowerRoot K k β = r₁ := by
    rw [garattiCampiLowerRoot_def, hset]
    exact IsLeast.csInf_eq ⟨by simp, by rintro x (rfl | rfl) <;> linarith⟩
  have hupper : garattiCampiUpperRoot K k β = r₂ := by
    rw [garattiCampiUpperRoot_def, hset]
    exact IsGreatest.csSup_eq ⟨by simp, by rintro x (rfl | rfl) <;> linarith⟩
  rw [hlower, hupper]
  exact ⟨hr₁_pos, hr₁_lt_one, hr₁_lt_r₂, hr₁_zero, hr₂_zero, hset, hneg_left, hpos_mid,
    hneg_right⟩

/-- For `k < K` and `β ∈ (0, 1)`, the lower root `garattiCampiLowerRoot K k β` is strictly
positive. -/
theorem garattiCampiLowerRoot_pos {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < garattiCampiLowerRoot K k β :=
  (exists_roots_eq_lower_upper hk hβ).1

/-- For `k < K` and `β ∈ (0, 1)`, the lower root `garattiCampiLowerRoot K k β` is nonnegative. -/
theorem garattiCampiLowerRoot_nonneg {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ garattiCampiLowerRoot K k β :=
  (garattiCampiLowerRoot_pos hk hβ).le

/-- For `k < K` and `β ∈ (0, 1)`, the lower root satisfies `garattiCampiLowerRoot K k β < 1`. -/
theorem garattiCampiLowerRoot_lt_one {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : garattiCampiLowerRoot K k β < 1 :=
  (exists_roots_eq_lower_upper hk hβ).2.1

/-- For `k < K` and `β ∈ (0, 1)`, the lower root is strictly smaller than the upper root. -/
theorem garattiCampiLowerRoot_lt_garattiCampiUpperRoot {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    garattiCampiLowerRoot K k β < garattiCampiUpperRoot K k β :=
  (exists_roots_eq_lower_upper hk hβ).2.2.1

/-- For `k < K` and `β ∈ (0, 1)`, `garattiCampiLowerRoot K k β ≤ garattiCampiUpperRoot K k β`. -/
theorem garattiCampiLowerRoot_le_garattiCampiUpperRoot {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    garattiCampiLowerRoot K k β ≤ garattiCampiUpperRoot K k β :=
  (garattiCampiLowerRoot_lt_garattiCampiUpperRoot hk hβ).le

/-- For `k < K` and `β ∈ (0, 1)`, the upper root `garattiCampiUpperRoot K k β` is strictly
positive. -/
theorem garattiCampiUpperRoot_pos {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < garattiCampiUpperRoot K k β :=
  (garattiCampiLowerRoot_pos hk hβ).trans (garattiCampiLowerRoot_lt_garattiCampiUpperRoot hk hβ)

/-- For `k < K` and `β ∈ (0, 1)`, the upper root `garattiCampiUpperRoot K k β` is nonnegative. -/
theorem garattiCampiUpperRoot_nonneg {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ garattiCampiUpperRoot K k β :=
  (garattiCampiUpperRoot_pos hk hβ).le

/-- For `k < K` and `β ∈ (0, 1)`, `garattiCampiLowerRoot K k β` is a root of
`garattiCampiPoly K k β`. -/
theorem garattiCampiPoly_lowerRoot_eq_zero {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    garattiCampiPoly K k β (garattiCampiLowerRoot K k β) = 0 :=
  (exists_roots_eq_lower_upper hk hβ).2.2.2.1

/-- For `k < K` and `β ∈ (0, 1)`, `garattiCampiUpperRoot K k β` is a root of
`garattiCampiPoly K k β`. -/
theorem garattiCampiPoly_upperRoot_eq_zero {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    garattiCampiPoly K k β (garattiCampiUpperRoot K k β) = 0 :=
  (exists_roots_eq_lower_upper hk hβ).2.2.2.2.1

/-- For `k < K` and `β ∈ (0, 1)`, the set of nonnegative roots of `garattiCampiPoly K k β` consists
of **exact two distinct solutions** `garattiCampiLowerRoot K k β` and
`garattiCampiUpperRoot K k β`. -/
theorem garattiCampiPoly_nonneg_roots_eq {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    {t : ℝ | 0 ≤ t ∧ garattiCampiPoly K k β t = 0} =
      {garattiCampiLowerRoot K k β, garattiCampiUpperRoot K k β} :=
  (exists_roots_eq_lower_upper hk hβ).2.2.2.2.2.1

/-- Between its two roots, `garattiCampiPoly K k β` is strictly positive. -/
theorem garattiCampiPoly_pos_of_mem_Ioo {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)) :
    0 < garattiCampiPoly K k β t :=
  (exists_roots_eq_lower_upper hk hβ).2.2.2.2.2.2.2.1 t ht.1 ht.2

/-- On the closed interval `[garattiCampiLowerRoot K k β, garattiCampiUpperRoot K k β]`,
`garattiCampiPoly K k β` is nonnegative. -/
theorem garattiCampiPoly_nonneg_of_mem_Icc {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)) :
    0 ≤ garattiCampiPoly K k β t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt1
  · simp [garattiCampiPoly_lowerRoot_eq_zero hk hβ]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · simp [garattiCampiPoly_upperRoot_eq_zero hk hβ]
    · exact (garattiCampiPoly_pos_of_mem_Ioo hk hβ ⟨hlt1, hlt2⟩).le

/-- Outside the closed interval `[garattiCampiLowerRoot K k β, garattiCampiUpperRoot K k β]`,
`garattiCampiPoly K k β t` is strictly negative for all `t ≥ 0`. -/
theorem garattiCampiPoly_neg_of_not_mem_Icc {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t)
    (hmem : t ∉ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)) :
    garattiCampiPoly K k β t < 0 := by
  have hprof := (exists_roots_eq_lower_upper hk hβ).2.2.2.2.2.2
  rcases lt_or_ge t (garattiCampiLowerRoot K k β) with hlt | hge
  · exact hprof.1 t ht hlt
  · have hgt : garattiCampiUpperRoot K k β < t :=
      lt_of_not_ge fun hle ↦ hmem ⟨hge, hle⟩
    exact hprof.2.2 t hgt

/-- Outside `[garattiCampiLowerRoot K k β, garattiCampiUpperRoot K k β]`, the binomial power
`(K.choose k) * t ^ (K - k)` is strictly dominated by the two Garatti--Campi tail sums. -/
theorem choose_mul_pow_lt_of_not_mem_Icc {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t)
    (hmem : t ∉ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)) :
    (K.choose k : ℝ) * t ^ (K - k) <
      (β / (2 * K)) * ∑ i ∈ Finset.Ico k K, (i.choose k : ℝ) * t ^ (i - k) +
        (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K), (i.choose k : ℝ) * t ^ (i - k) := by
  have hneg := garattiCampiPoly_neg_of_not_mem_Icc hk hβ ht hmem
  rw [garattiCampiPoly_def] at hneg
  linarith

/-! ### Section 5: Risk Bound Functions and Explicit Counterexample Evaluation -/

/-- The upper risk bound $\bar{\varepsilon}(k) = 1 - \underline{t}(k)$ associated with support
count `k`. -/
noncomputable def garattiCampiUpperEps (K k : ℕ) (β : ℝ) : ℝ :=
  1 - garattiCampiLowerRoot K k β

/-- Explicit unfolding of `garattiCampiUpperEps`. -/
theorem garattiCampiUpperEps_def (K k : ℕ) (β : ℝ) :
    garattiCampiUpperEps K k β = 1 - garattiCampiLowerRoot K k β := by
  rfl

/-- The lower risk bound $\underline{\varepsilon}(k) = \max(0, 1 - \bar{t}(k))$ associated with
support count `k`. -/
noncomputable def garattiCampiLowerEps (K k : ℕ) (β : ℝ) : ℝ :=
  max 0 (1 - garattiCampiUpperRoot K k β)

/-- Explicit unfolding of `garattiCampiLowerEps`. -/
theorem garattiCampiLowerEps_def (K k : ℕ) (β : ℝ) :
    garattiCampiLowerEps K k β = max 0 (1 - garattiCampiUpperRoot K k β) := by
  rfl

/-- The lower risk bound `garattiCampiLowerEps K k β` is always nonnegative. -/
@[simp]
theorem garattiCampiLowerEps_nonneg (K k : ℕ) (β : ℝ) :
    0 ≤ garattiCampiLowerEps K k β :=
  le_max_left _ _

/-- For `k < K` and `β ∈ (0, 1)`, the upper risk bound `garattiCampiUpperEps K k β` is strictly
positive. -/
theorem garattiCampiUpperEps_pos {K k : ℕ} (hk : k < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 < garattiCampiUpperEps K k β := by
  rw [garattiCampiUpperEps_def]
  linarith [garattiCampiLowerRoot_lt_one hk hβ]

/-- For `k < K` and `β ∈ (0, 1)`, `0 ≤ garattiCampiUpperEps K k β`. -/
theorem garattiCampiUpperEps_nonneg {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ garattiCampiUpperEps K k β :=
  (garattiCampiUpperEps_pos hk hβ).le

/-- For `k < K` and `β ∈ (0, 1)`, `garattiCampiUpperEps K k β < 1`. -/
theorem garattiCampiUpperEps_lt_one {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : garattiCampiUpperEps K k β < 1 := by
  rw [garattiCampiUpperEps_def]
  linarith [garattiCampiLowerRoot_pos hk hβ]

/-- For `k < K` and `β ∈ (0, 1)`, `garattiCampiLowerEps K k β ≤ garattiCampiUpperEps K k β`. -/
theorem garattiCampiLowerEps_le_garattiCampiUpperEps {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    garattiCampiLowerEps K k β ≤ garattiCampiUpperEps K k β := by
  rw [garattiCampiLowerEps_def, garattiCampiUpperEps_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [garattiCampiLowerRoot_lt_one hk hβ]
  · linarith [garattiCampiLowerRoot_lt_garattiCampiUpperRoot hk hβ]

/-- For `k < K` and `β ∈ (0, 1)`, `garattiCampiLowerEps K k β < 1`. -/
theorem garattiCampiLowerEps_lt_one {K k : ℕ} (hk : k < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : garattiCampiLowerEps K k β < 1 :=
  (garattiCampiLowerEps_le_garattiCampiUpperEps hk hβ).trans_lt
    (garattiCampiUpperEps_lt_one hk hβ)

/-- For any nonnegative risk value `v ≥ 0`, `v` lies between `garattiCampiLowerEps K k β` and
`garattiCampiUpperEps K k β` if and only if `1 - v` lies between `garattiCampiLowerRoot K k β` and
`garattiCampiUpperRoot K k β`. -/
theorem mem_garattiCampiEps_Icc_iff {K k : ℕ} {β v : ℝ} (hv0 : 0 ≤ v) :
    (garattiCampiLowerEps K k β ≤ v ∧ v ≤ garattiCampiUpperEps K k β) ↔
      (1 - v) ∈ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β) := by
  rw [garattiCampiLowerEps_def, garattiCampiUpperEps_def, max_le_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨_, hlow⟩, hupp⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlow, hupp⟩
    exact ⟨⟨hv0, by linarith⟩, by linarith⟩

/-- For `k < K` and `β ∈ (0, 1)`, `v ∈ [garattiCampiLowerEps K k β, garattiCampiUpperEps K k β]` is
equivalent to `v ∈ [0, 1]` and `1 - v ∈ [garattiCampiLowerRoot K k β,
garattiCampiUpperRoot K k β]`. -/
theorem mem_Icc_garattiCampiEps_iff_of_lt {K k : ℕ} (hk : k < K) {β v : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    v ∈ Set.Icc (garattiCampiLowerEps K k β) (garattiCampiUpperEps K k β) ↔
      v ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - v) ∈ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β) := by
  constructor
  · intro hv
    have hv0 : 0 ≤ v := (garattiCampiLowerEps_nonneg K k β).trans hv.1
    have hv1 : v ≤ 1 := hv.2.trans (garattiCampiUpperEps_lt_one hk hβ).le
    exact ⟨⟨hv0, hv1⟩, (mem_garattiCampiEps_Icc_iff hv0).mp hv⟩
  · rintro ⟨⟨hv0, _⟩, hmem⟩
    exact (mem_garattiCampiEps_Icc_iff hv0).mpr hmem

/-- Exact evaluation of `garattiCampiPoly` at `K = 4`, `k = 2`, `β = 1 / 4`, and `t = 1`. -/
theorem garattiCampiPoly_four_two_quarter_one :
    garattiCampiPoly 4 2 (1 / 4) 1 = -53 / 48 := by
  have hsum1 : ∑ i ∈ Finset.Ico 2 4, i.choose 2 = 4 := by decide
  have hsum2 : ∑ i ∈ Finset.Icc 5 16, i.choose 2 = 670 := by decide
  have hcast1 : ∑ i ∈ Finset.Ico 2 4, (i.choose 2 : ℝ) * (1 : ℝ) ^ (i - 2) = 4 := by
    simpa [one_pow] using congrArg (Nat.cast : ℕ → ℝ) hsum1
  have hcast2 : ∑ i ∈ Finset.Icc 5 16, (i.choose 2 : ℝ) * (1 : ℝ) ^ (i - 2) = 670 := by
    simpa [one_pow] using congrArg (Nat.cast : ℕ → ℝ) hsum2
  have hc42 : (Nat.choose 4 2 : ℝ) = 6 := by
    exact_mod_cast (show Nat.choose 4 2 = 6 by decide)
  rw [garattiCampiPoly_def]
  change (Nat.choose 4 2 : ℝ) * (1 : ℝ) ^ (4 - 2)
      - ((1 / 4 : ℝ) / (2 * (4 : ℕ))) *
        ∑ i ∈ Finset.Ico 2 4, (i.choose 2 : ℝ) * (1 : ℝ) ^ (i - 2)
      - ((1 / 4 : ℝ) / (6 * (4 : ℕ))) *
        ∑ i ∈ Finset.Icc 5 16, (i.choose 2 : ℝ) * (1 : ℝ) ^ (i - 2) = -53 / 48
  rw [hc42, hcast1, hcast2]
  norm_num

/-- At `K = 4`, `k = 2`, `β = 1 / 4`, the lower risk bound `garattiCampiLowerEps 4 2 (1 / 4)` is
strictly positive. -/
theorem garattiCampiLowerEps_four_two_quarter_pos :
    0 < garattiCampiLowerEps 4 2 (1 / 4) := by
  have hk : (2 : ℕ) < 4 := by decide
  have hβ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hlt_one : garattiCampiUpperRoot 4 2 (1 / 4) < 1 := by
    by_contra! hge
    have hmem : (1 : ℝ) ∈ Set.Icc (garattiCampiLowerRoot 4 2 (1 / 4))
        (garattiCampiUpperRoot 4 2 (1 / 4)) :=
      ⟨(garattiCampiLowerRoot_lt_one hk hβ).le, hge⟩
    have hnonneg := garattiCampiPoly_nonneg_of_mem_Icc hk hβ hmem
    rw [garattiCampiPoly_four_two_quarter_one] at hnonneg
    norm_num at hnonneg
  rw [garattiCampiLowerEps_def]
  exact lt_max_of_lt_right (by linarith)

end Papers.arxiv_2109_08706
