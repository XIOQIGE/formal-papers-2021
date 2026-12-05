module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bai-Ni Guo, Dongkyu Lim, and Feng Qi, "Maclaurin's series expansions for positive integer powers
of inverse (hyperbolic) sine and related functions, specific values of partial Bell polynomials,
and two applications", arXiv:2101.10686 (v8), https://arxiv.org/abs/2101.10686v8,
DOI: 10.2298/AADM210401017G. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2101_10686.ExpGenerating

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maclaurin Series of Powers of Inverse Sine

This module establishes the Fubini power-series coefficient-extraction infrastructure on top of
`ExpGenerating` and proves the Maclaurin series expansions of powers of inverse sine and related
trigonometric functions from Bai-Ni Guo, Dongkyu Lim, and Feng Qi (`arXiv:2101.10686v8`). All
declarations reside in `namespace Papers.«arxiv-2101.10686»`:

1. **Powers of inverse sine** (`hasSum_arcsin_div_pow`, `hasSum_arcsin_pow`): Maclaurin series of
   $(\arcsin t / t)^m$ and $(\arcsin t)^m$ for $m \ge 1$ and $|t| < 1$.
2. **Differentiated inverse-sine series** (`hasSum_arcsin_pow_div_sqrt`): Maclaurin series of
   $(\arcsin t)^m / \sqrt{1 - t^2}$ for $m \in \mathbb{N}$ and $|t| < 1$.
3. **Binomial and Lehmer specializations** (`hasSum_arcsin_div_self_binom`,
   `hasSum_arcsin_div_self_sq`): binomial series of $\arcsin t / t$ and Lehmer's double factorial
   series of $(\arcsin x / x)^2$ on $|x| < 1$.
4. **Powers of inverse cosine** (`hasSum_arccos_pow`): Maclaurin series of $(\arccos t)^m$ on
   $|t| < 1$, together with the counterexample `arccos_pow_remark_7_17_paper_coeff_false` showing
   that replacing $q + 2k = p$ by $\sum_{q=1}^{p - 2k}$ overcounts terms.
5. **Powers of $\pi / 3$** (`hasSum_pi_div_three_pow`): infinite series representation of
   $(\pi / 3)^m$ for all $m \ge 1$.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `\label{arcsin-series-expansion-unify-thm}`, `\label{arcsin-series-expansion-unify}`
  (lines 129–140): `hasSum_arcsin_div_pow`, `hasSum_arcsin_pow`.
- `\label{arcsin-diiff-series-cor}`, `\label{arcsin-diiff-series}` (lines 302–309):
  `hasSum_arcsin_pow_div_sqrt`.
- Section 7, fourth remark (lines 805–807): `hasSum_arcsin_div_self_binom`.
- `\label{Lehmer-Monthly-1985-arcsin-square-expan}` (line 829): `hasSum_arcsin_div_self_sq`.
- `\label{arccos-ser-exp-ugly}` (Remark 7.17, lines 1136–1162): `hasSum_arccos_pow`,
  `arccos_pow_remark_7_17_paper_coeff_false`.
- Section 7, nineteenth remark (Remark 7.19, lines 1214–1220): `hasSum_pi_div_three_pow`.

## Formalization notes

In `\label{arccos-ser-exp-ugly}`, the constraint $q + 2k = p$ from line 1153 is written on line
1159 as an inner sum $\sum_{q=1}^{p - 2k}$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_10686

open Filter Finset Polynomial Real Set
open scoped Nat Topology

/-! ### Uniqueness of real power series and Fubini coefficient extraction -/

/-- Uniqueness of real power series coefficients: if $\sum_{m=0}^{\infty} c_m a^m =
\sum_{m=0}^{\infty} d_m a^m$ for all $a \in (-1, 1)$, then $c_m = d_m$ for every $m \in \mathbb{N}$.
-/
theorem powerSeries_coeff_eq {c d : ℕ → ℝ}
    (hc : ∀ a : ℝ, |a| < 1 → Summable fun m : ℕ ↦ c m * a ^ m)
    (hd : ∀ a : ℝ, |a| < 1 → Summable fun m : ℕ ↦ d m * a ^ m)
    (heq : ∀ a : ℝ, |a| < 1 → (∑' m : ℕ, c m * a ^ m) = ∑' m : ℕ, d m * a ^ m) :
    ∀ m : ℕ, c m = d m := by
  let e : ℕ → ℝ := fun m ↦ c m - d m
  have he_sum : ∀ a : ℝ, |a| < 1 → Summable fun m : ℕ ↦ e m * a ^ m := fun a ha ↦ by
    simpa [e, sub_mul] using (hc a ha).sub (hd a ha)
  have he_zero : ∀ a : ℝ, |a| < 1 → (∑' m : ℕ, e m * a ^ m) = 0 := fun a ha ↦ by
    have hsub := (hc a ha).tsum_sub (hd a ha)
    have h1 : (∑' m : ℕ, e m * a ^ m) = (∑' m : ℕ, c m * a ^ m) - ∑' m : ℕ, d m * a ^ m := by
      rw [← hsub]; congr 1; ext m; dsimp only [e]; ring
    rw [h1, heq a ha, sub_self]
  have he_abs : Summable fun m : ℕ ↦ |e m| * (1 / 2 : ℝ) ^ m := by
    have hs34 := (he_sum (3 / 4) (by norm_num)).norm
    refine hs34.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (abs_nonneg _)
  have hmain : ∀ k : ℕ, e k = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind k ih =>
      have hu : Summable fun m : ℕ ↦ |e (m + k)| * (1 / 2 : ℝ) ^ m := by
        have hshift := (summable_nat_add_iff k).mpr he_abs
        refine (hshift.mul_right ((2 : ℝ) ^ k)).congr fun m ↦ ?_
        have hpow : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        rw [pow_add]
        calc
          |e (m + k)| * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k
              = |e (m + k)| * (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
          _ = |e (m + k)| * (1 / 2 : ℝ) ^ m := by rw [hpow, mul_one]
      have hcont : ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, e (m + k) * x ^ m)
          (Metric.closedBall (0 : ℝ) (1 / 2)) := by
        refine continuousOn_tsum (fun m ↦ by fun_prop) hu fun m x hx ↦ ?_
        have hxr : |x| ≤ 1 / 2 := by simpa [Real.dist_eq] using hx
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxr m) (abs_nonneg _)
      have hvanish : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 / 2 → (∑' m : ℕ, e (m + k) * x ^ m) = 0 := by
        intro x hx0 hxle
        have hx1 : |x| < 1 := by linarith
        have hsx := he_sum x hx1
        have hspx := hsx.sum_add_tsum_nat_add k
        have hinitx : ∑ i ∈ Finset.range k, e i * x ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
        rw [hinitx, zero_add, he_zero x hx1] at hspx
        have hrew : (∑' m : ℕ, e (m + k) * x ^ (m + k)) =
            x ^ k * ∑' m : ℕ, e (m + k) * x ^ m := by
          rw [← tsum_mul_left]
          congr 1; ext m; rw [pow_add]; ring
        rw [hrew] at hspx
        exact (mul_eq_zero.mp hspx).resolve_left (pow_ne_zero k hx0)
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        have h1 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ n + 2 by omega) tendsto_id)
        exact h1.congr fun n ↦ by simp
      have hmem : ∀ n : ℕ, ((n : ℝ) + 2)⁻¹ ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
        intro n
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity), one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hc0 := (hcont 0 (by simp)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Eventually.of_forall hmem))
      have hz : (fun n : ℕ ↦ ∑' m : ℕ, e (m + k) * (((n : ℝ) + 2)⁻¹) ^ m) = fun _ ↦ 0 := by
        ext n
        refine hvanish _ (by positivity) ?_
        have hm := hmem n
        rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      rw [Function.comp_def, hz] at hc0
      have hval0 : (∑' m : ℕ, e (m + k) * (0 : ℝ) ^ m) = e k := by
        rw [tsum_eq_single 0]
        · simp
        · intro m hm; simp [zero_pow hm]
      rw [hval0] at hc0
      exact tendsto_nhds_unique hc0 (tendsto_const_nhds (x := (0 : ℝ)))
  intro m
  exact sub_eq_zero.mp (hmain m)

/-- Polynomial evaluation written as an infinite series over all monomials $m \in \mathbb{N}$. -/
private lemma eval_eq_tsum_coeff (P : ℝ[X]) (a : ℝ) :
    P.eval a = ∑' m : ℕ, P.coeff m * a ^ m := by
  rw [Polynomial.eval_eq_sum_range, tsum_eq_sum]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]

/-- Majorant polynomial $M_{c}(n) \in \mathbb{R}[X]$ defined by $M_c(0) = 1$ and
$M_c(n + 1) = (2 X + (n + c)) M_c(n)$, with nonnegative coefficients. -/
noncomputable def majorantPoly (c : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (C 2 * X + C ((n + c : ℕ) : ℝ)) * majorantPoly c n

/-- Base value $M_c(0) = 1$. -/
@[simp, grind =]
theorem majorantPoly_zero (c : ℕ) : majorantPoly c 0 = 1 := by rfl

/-- Inductive step $M_c(n + 1) = (2 X + (n + c)) M_c(n)$. -/
theorem majorantPoly_succ (c n : ℕ) :
    majorantPoly c (n + 1) = (C 2 * X + C ((n + c : ℕ) : ℝ)) * majorantPoly c n := by rfl

lemma coeff_majorantPoly_nonneg (c n m : ℕ) :
    0 ≤ (majorantPoly c n).coeff m := by
  induction n generalizing m with
  | zero =>
    dsimp only [majorantPoly]
    rw [Polynomial.coeff_one]
    split_ifs <;> positivity
  | succ n ih =>
    dsimp only [majorantPoly]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : (C 2 * X * majorantPoly c n).coeff m =
        if m = 0 then 0 else 2 * (majorantPoly c n).coeff (m - 1) := by
      cases m with
      | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
      | succ m =>
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        simp
    rw [h1]
    have h2 : 0 ≤ ((n + c : ℕ) : ℝ) * (majorantPoly c n).coeff m :=
      mul_nonneg (Nat.cast_nonneg _) (ih m)
    split_ifs with hm
    · linarith
    · linarith [ih (m - 1)]

lemma coeff_majorantPoly_eq_zero_of_lt (c n m : ℕ) (hnm : n < m) :
    (majorantPoly c n).coeff m = 0 := by
  induction n generalizing m with
  | zero =>
    dsimp only [majorantPoly]
    rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ n ih =>
    dsimp only [majorantPoly]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih m (by omega), mul_zero, add_zero]
    cases m with
    | zero => omega
    | succ m =>
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih m (by omega), mul_zero]

private lemma eval_majorantPoly_bound (c : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, (majorantPoly c n).eval r / (n ! : ℝ) ≤ C * R ^ n := by
  intro R hR
  have hlim : Tendsto
      (fun n : ℕ ↦ (2 * r + ((n + c : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hrew : ∀ᶠ n : ℕ in atTop,
        (2 * r + ((n + c : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) =
          ((2 * r + (c : ℝ)) / (n : ℝ) + 1) / (1 + 1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn0]; ring
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have hnum : Tendsto (fun n : ℕ ↦ (2 * r + (c : ℝ)) / (n : ℝ) + 1) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        (hinv.const_mul (2 * r + (c : ℝ))).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hden : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (1 : ℝ))
    convert hnum.div hden (by norm_num) using 1; simp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hR))
  let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), ((majorantPoly c k).eval r / (k ! : ℝ)) / R ^ k
  have heval_nonneg : ∀ k : ℕ, 0 ≤ (majorantPoly c k).eval r := fun k ↦ by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (coeff_majorantPoly_nonneg c k m) (pow_nonneg hr m)
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), ((majorantPoly c k).eval r / (k ! : ℝ)) / R ^ k :=
      Finset.sum_nonneg fun k _ ↦ by have hk := heval_nonneg k; positivity
    linarith
  refine ⟨C, hCpos, fun n ↦ ?_⟩
  induction n with
  | zero =>
    have hle : ((majorantPoly c 0).eval r / ((0 : ℕ)! : ℝ)) / R ^ 0 ≤ C := by
      have h1 := Finset.single_le_sum
        (f := fun k ↦ ((majorantPoly c k).eval r / (k ! : ℝ)) / R ^ k)
        (fun k _ ↦ by have hk := heval_nonneg k; positivity)
        (Finset.mem_range.mpr (Nat.succ_pos N))
      linarith
    simpa using hle
  | succ n ih =>
    by_cases hn : n + 1 < N + 1
    · have hle : ((majorantPoly c (n + 1)).eval r / ((n + 1)! : ℝ)) / R ^ (n + 1) ≤ C := by
        have h1 := Finset.single_le_sum
          (f := fun k ↦ ((majorantPoly c k).eval r / (k ! : ℝ)) / R ^ k)
          (fun k _ ↦ by have hk := heval_nonneg k; positivity)
          (Finset.mem_range.mpr hn)
        linarith
      exact (div_le_iff₀ (by positivity)).mp hle
    · have hstep : (2 * r + ((n + c : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ R := (hN n (by omega)).le
      have hev : (majorantPoly c (n + 1)).eval r =
          (2 * r + ((n + c : ℕ) : ℝ)) * (majorantPoly c n).eval r := by
        dsimp only [majorantPoly]; simp
      have hfac : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      calc
        (majorantPoly c (n + 1)).eval r / ((n + 1)! : ℝ)
            = ((2 * r + ((n + c : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
                ((majorantPoly c n).eval r / (n ! : ℝ)) := by rw [hev, hfac]; ring
        _ ≤ R * (C * R ^ n) := mul_le_mul hstep ih (by have := heval_nonneg n; positivity)
            (by positivity)
        _ = C * R ^ (n + 1) := by rw [pow_succ]; ring

/-- Triangle-inequality helper for polynomial multiplication against a majorant with nonnegative
coefficients. -/
private lemma abs_coeff_mul_linear_le {P Q : ℝ[X]} {α M : ℝ}
    (hPQ : ∀ m, |P.coeff m| ≤ Q.coeff m) (hα : |α| ≤ M) (hM : 0 ≤ M) (m : ℕ) :
    |((C 2 * X + C α) * P).coeff m| ≤ ((C 2 * X + C M) * Q).coeff m := by
  have hlin : ∀ (R : ℝ[X]) (β : ℝ),
      ((C 2 * X + C β) * R).coeff m =
        (if m = 0 then 0 else 2 * R.coeff (m - 1)) + β * R.coeff m := fun R β ↦ by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    congr 1
    cases m with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
    | succ m => rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]; simp
  rw [hlin P α, hlin Q M]
  have h2 : |α * P.coeff m| ≤ M * Q.coeff m := by
    rw [abs_mul]; exact mul_le_mul hα (hPQ m) (abs_nonneg _) hM
  cases m with
  | zero => simpa using h2
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : |2 * P.coeff m| ≤ 2 * Q.coeff m := by
      rw [abs_mul, abs_of_pos two_pos]; linarith [hPQ m]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma abs_coeff_arcsinhCoeffPoly_le_majorant (n m : ℕ) :
    |(arcsinhCoeffPoly n).coeff m| ≤ (majorantPoly 0 n).coeff m := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    match n with
    | 0 =>
      dsimp only [majorantPoly]
      rw [arcsinhCoeffPoly_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | 1 =>
      have hm1 : majorantPoly 0 1 = C 2 * X := by simp [majorantPoly]
      rw [arcsinhCoeffPoly_one, hm1, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      split_ifs <;> simp
    | n + 2 =>
      rw [arcsinhCoeffPoly_succ_succ]
      have hfac : (C 4 * X ^ 2 - C ((n : ℝ) ^ 2) : ℝ[X]) * arcsinhCoeffPoly n =
          (C 2 * X + C (n : ℝ)) * ((C 2 * X + C (-(n : ℝ))) * arcsinhCoeffPoly n) := by
        have h4 : (C 4 : ℝ[X]) = 4 := map_ofNat C 4
        have h2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
        rw [h4, h2, map_neg, map_pow]; ring
      have hmaj : majorantPoly 0 (n + 2) =
          (C 2 * X + C ((n + 1 : ℕ) : ℝ)) * ((C 2 * X + C ((n + 0 : ℕ) : ℝ)) * majorantPoly 0 n) :=
        rfl
      rw [hfac, hmaj]
      have hstep1 : ∀ k, |((C 2 * X + C (-(n : ℝ))) * arcsinhCoeffPoly n).coeff k| ≤
          ((C 2 * X + C ((n + 0 : ℕ) : ℝ)) * majorantPoly 0 n).coeff k :=
        abs_coeff_mul_linear_le (ih n (by omega)) (by simp) (Nat.cast_nonneg _)
      exact abs_coeff_mul_linear_le hstep1
        (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; push_cast; linarith)
        (Nat.cast_nonneg _) m

lemma abs_coeff_arcsinCoeffPoly_le_majorant (n m : ℕ) :
    |(arcsinCoeffPoly n).coeff m| ≤ (majorantPoly 0 n).coeff m := by
  rw [coeff_arcsinCoeffPoly_eq_neg_one_pow_mul]
  split_ifs with hev
  · rw [abs_mul, abs_neg_one_pow, one_mul]
    exact abs_coeff_arcsinhCoeffPoly_le_majorant n m
  · rw [abs_zero]
    exact coeff_majorantPoly_nonneg 0 n m

lemma abs_coeff_arcsinhShiftPoly_le_majorant (n m : ℕ) :
    |(arcsinhShiftPoly n).coeff m| ≤ (majorantPoly 1 n).coeff m := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    match n with
    | 0 =>
      dsimp only [majorantPoly]
      rw [arcsinhShiftPoly_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | 1 =>
      have hm1 : majorantPoly 1 1 = (C 2 * X + C 1) * 1 := by simp [majorantPoly]
      have hs1 : arcsinhShiftPoly 1 = (C 2 * X + C (-1)) * 1 := by
        rw [arcsinhShiftPoly_one, map_neg, map_one, sub_eq_add_neg, mul_one]
      rw [hs1, hm1]
      exact abs_coeff_mul_linear_le (fun k ↦ by rw [Polynomial.coeff_one]; split_ifs <;> simp)
        (by norm_num) zero_le_one m
    | n + 2 =>
      rw [arcsinhShiftPoly_succ_succ]
      have hfac : ((C 2 * X - 1) ^ 2 - C (((n + 1 : ℕ) : ℝ) ^ 2) : ℝ[X]) * arcsinhShiftPoly n =
          (C 2 * X + C (-(((n + 2 : ℕ) : ℝ)))) *
            ((C 2 * X + C ((n : ℝ))) * arcsinhShiftPoly n) := by
        have h1 : ((C 2 * X - 1) ^ 2 - C (((n + 1 : ℕ) : ℝ) ^ 2) : ℝ[X]) =
            (C 2 * X + C (-(((n + 2 : ℕ) : ℝ)))) * (C 2 * X + C (n : ℝ)) := by
          have hc1 : (C (((n + 1 : ℕ) : ℝ) ^ 2) : ℝ[X]) = (C (n : ℝ) + 1) ^ 2 := by
            rw [← map_one C, ← map_add, ← map_pow]; congr 1; push_cast; ring
          have hc2 : (C (-(((n + 2 : ℕ) : ℝ))) : ℝ[X]) = -(C (n : ℝ) + C 2) := by
            have : (-(((n + 2 : ℕ) : ℝ))) = -((n : ℝ) + 2) := by push_cast; ring
            rw [this, map_neg, map_add]
          rw [hc1, hc2]
          have h2 : (C 2 : ℝ[X]) = 1 + 1 := by rw [← map_one C, ← map_add]; norm_num
          rw [h2]; ring
        rw [h1, mul_assoc]
      have hmaj : majorantPoly 1 (n + 2) =
          (C 2 * X + C ((n + 1 + 1 : ℕ) : ℝ)) *
            ((C 2 * X + C ((n + 1 : ℕ) : ℝ)) * majorantPoly 1 n) := rfl
      rw [hfac, hmaj]
      have hstep1 : ∀ k, |((C 2 * X + C (n : ℝ)) * arcsinhShiftPoly n).coeff k| ≤
          ((C 2 * X + C ((n + 1 : ℕ) : ℝ)) * majorantPoly 1 n).coeff k :=
        abs_coeff_mul_linear_le (ih n (by omega))
          (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; push_cast; linarith)
          (Nat.cast_nonneg _)
      exact abs_coeff_mul_linear_le hstep1
        (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)])
        (Nat.cast_nonneg _) m

/-- Double summability for any polynomial sequence $P_n$ bounded by `majorantPoly c n`. -/
lemma summable_uncurry_poly_coeff {P : ℕ → ℝ[X]} {c d : ℕ}
    (hP : ∀ n m, |(P n).coeff m| ≤ (majorantPoly c n).coeff m)
    (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (Function.uncurry fun n m : ℕ ↦
      ((P n).coeff m * a ^ m) * (t ^ (n + d) / ((n + d)! : ℝ))) := by
  refine Summable.of_norm ?_
  have hnonneg : ∀ p : ℕ × ℕ,
      0 ≤ ((majorantPoly c p.1).coeff p.2 * |a| ^ p.2) * (|t| ^ (p.1 + d) / ((p.1 + d)! : ℝ)) :=
    fun p ↦ by
      have hc := coeff_majorantPoly_nonneg c p.1 p.2
      positivity
  have hmaj_prod : Summable (fun p : ℕ × ℕ ↦
      ((majorantPoly c p.1).coeff p.2 * |a| ^ p.2) * (|t| ^ (p.1 + d) / ((p.1 + d)! : ℝ))) := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun n ↦ ?_, ?_⟩
    · have hf : Summable fun m : ℕ ↦ (majorantPoly c n).coeff m * |a| ^ m := by
        refine summable_of_ne_finset_zero (s := Finset.range ((majorantPoly c n).natDegree + 1))
          fun m hm ↦ ?_
        rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]
      exact hf.mul_right (|t| ^ (n + d) / ((n + d)! : ℝ))
    · have hrow : ∀ n : ℕ,
          (∑' m : ℕ, ((majorantPoly c n).coeff m * |a| ^ m) *
            (|t| ^ (n + d) / ((n + d)! : ℝ))) =
            (majorantPoly c n).eval |a| * (|t| ^ (n + d) / ((n + d)! : ℝ)) := fun n ↦ by
        rw [tsum_mul_right, ← eval_eq_tsum_coeff]
      simp_rw [hrow]
      by_cases ht0 : t = 0
      · subst ht0
        refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        simp only [Finset.mem_singleton] at hn
        have hnd : n + d ≠ 0 := by omega
        simp [zero_pow hnd]
      · have htpos : 0 < |t| := abs_pos.mpr ht0
        let R : ℝ := (1 + |t|⁻¹) / 2
        have hR1 : 1 < R := by
          have : 1 < |t|⁻¹ := (one_lt_inv₀ htpos).mpr ht
          dsimp only [R]; linarith
        have hRt : R * |t| < 1 := by
          have h1 : R * |t| = (|t| + 1) / 2 := by dsimp only [R]; field_simp [htpos.ne']
          linarith
        obtain ⟨C, _, hC⟩ := eval_majorantPoly_bound c |a| (abs_nonneg a) R hR1
        have hgeom : Summable fun n : ℕ ↦ (R * |t|) ^ n :=
          summable_geometric_of_lt_one (by positivity) hRt
        refine (hgeom.mul_left (C * |t| ^ d)).of_nonneg_of_le
          (fun n ↦ by
            have hev : 0 ≤ (majorantPoly c n).eval |a| := by
              rw [Polynomial.eval_eq_sum_range]
              exact Finset.sum_nonneg fun m _ ↦
                mul_nonneg (coeff_majorantPoly_nonneg c n m) (pow_nonneg (abs_nonneg a) m)
            positivity)
          fun n ↦ ?_
        have hfac_le : (n ! : ℝ) ≤ ((n + d)! : ℕ) :=
          Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n d))
        have hdiv_le : |t| ^ (n + d) / ((n + d)! : ℝ) ≤ |t| ^ d * (|t| ^ n / (n ! : ℝ)) := by
          rw [pow_add, mul_comm (|t| ^ n), mul_div_assoc]
          gcongr
        have hev : 0 ≤ (majorantPoly c n).eval |a| := by
          rw [Polynomial.eval_eq_sum_range]
          exact Finset.sum_nonneg fun m _ ↦
            mul_nonneg (coeff_majorantPoly_nonneg c n m) (pow_nonneg (abs_nonneg a) m)
        calc
          (majorantPoly c n).eval |a| * (|t| ^ (n + d) / ((n + d)! : ℝ))
              ≤ (majorantPoly c n).eval |a| * (|t| ^ d * (|t| ^ n / (n ! : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le hev
          _ = |t| ^ d * ((majorantPoly c n).eval |a| / (n ! : ℝ)) * |t| ^ n := by ring
          _ ≤ |t| ^ d * (C * R ^ n) * |t| ^ n := by gcongr; exact hC n
          _ = C * |t| ^ d * (R * |t|) ^ n := by rw [mul_pow]; ring
  refine hmaj_prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
    abs_of_nonneg (show (0 : ℝ) ≤ ((p.1 + d)! : ℝ) from Nat.cast_nonneg _)]
  gcongr
  exact hP p.1 p.2

/-- General Fubini identity for polynomial-coefficient power series:
$$\sum_{n=0}^{\infty} P_n(a) \frac{t^{n+d}}{(n + d)!}
  = \sum_{m=0}^{\infty} \left(\sum_{n=0}^{\infty} [X^m] P_n \frac{t^{n+d}}{(n + d)!}\right) a^m.$$
-/
lemma tsum_eval_poly_eq_tsum_coeff {P : ℕ → ℝ[X]} {c d : ℕ}
    (hP : ∀ n m, |(P n).coeff m| ≤ (majorantPoly c n).coeff m)
    (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, (P n).eval a * t ^ (n + d) / ((n + d)! : ℝ)) =
      ∑' m : ℕ, (∑' n : ℕ, (P n).coeff m * t ^ (n + d) / ((n + d)! : ℝ)) * a ^ m := by
  have hprod := summable_uncurry_poly_coeff (d := d) hP a ht
  have hcomm := hprod.tsum_comm
  have h1 : (∑' n : ℕ, (P n).eval a * t ^ (n + d) / ((n + d)! : ℝ)) =
      ∑' (n : ℕ) (m : ℕ), ((P n).coeff m * a ^ m) * (t ^ (n + d) / ((n + d)! : ℝ)) := by
    congr 1; ext n
    rw [tsum_mul_right, ← eval_eq_tsum_coeff, mul_div_assoc]
  rw [h1, ← hcomm]
  congr 1; ext m
  rw [← tsum_mul_right]
  congr 1; ext n
  ring

lemma summable_coeff_poly_series {P : ℕ → ℝ[X]} {c d : ℕ}
    (hP : ∀ n m, |(P n).coeff m| ≤ (majorantPoly c n).coeff m)
    (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    Summable fun n : ℕ ↦ (P n).coeff m * t ^ (n + d) / ((n + d)! : ℝ) := by
  have hprod := summable_uncurry_poly_coeff (d := d) hP 1 ht
  have hcol := hprod.prod_symm.prod_factor m
  refine hcol.congr fun n ↦ ?_
  dsimp only [Function.uncurry, Prod.swap]
  ring

lemma summable_tsum_coeff_poly_mul_pow {P : ℕ → ℝ[X]} {c d : ℕ}
    (hP : ∀ n m, |(P n).coeff m| ≤ (majorantPoly c n).coeff m)
    (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable fun m : ℕ ↦
      (∑' n : ℕ, (P n).coeff m * t ^ (n + d) / ((n + d)! : ℝ)) * a ^ m := by
  have hprod := summable_uncurry_poly_coeff (d := d) hP a ht
  have houter := hprod.prod_symm.prod
  refine houter.congr fun m ↦ ?_
  rw [← tsum_mul_right]
  congr 1; ext n
  dsimp only [Function.uncurry, Prod.swap]
  ring

/-! ### Maclaurin Series of Powers of Inverse Sine -/

/-- Exact power series of $(2 \arcsin t)^m / m!$ on $|t| < 1$, extracted directly from
`hasSum_exp_two_mul_arcsin` via `powerSeries_coeff_eq`. -/
theorem hasSum_two_mul_arcsin_pow_div_factorial (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (arcsinCoeffPoly n).coeff m * t ^ n / (n ! : ℝ))
      ((2 * arcsin t) ^ m / (m ! : ℝ)) := by
  have hsum_n := summable_coeff_poly_series (d := 0) abs_coeff_arcsinCoeffPoly_le_majorant m ht
  suffices hval :
      (∑' n : ℕ, (arcsinCoeffPoly n).coeff m * t ^ n / (n ! : ℝ)) =
        (2 * arcsin t) ^ m / (m ! : ℝ) by
    rw [← hval]
    simpa using hsum_n.hasSum
  have heq_m := powerSeries_coeff_eq
    (c := fun k ↦ ∑' n : ℕ, (arcsinCoeffPoly n).coeff k * t ^ n / (n ! : ℝ))
    (d := fun k ↦ (2 * arcsin t) ^ k / (k ! : ℝ))
    (fun a _ ↦ by
      simpa using summable_tsum_coeff_poly_mul_pow (d := 0)
        abs_coeff_arcsinCoeffPoly_le_majorant a ht)
    (fun a _ ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * a * arcsin t)
      refine hexp.summable.congr fun k ↦ ?_
      rw [show 2 * a * arcsin t = (2 * arcsin t) * a by ring, mul_pow]
      ring)
    (fun a _ ↦ by
      have h1 := tsum_eval_poly_eq_tsum_coeff (d := 0)
        abs_coeff_arcsinCoeffPoly_le_majorant a ht
      have h2 := (hasSum_exp_two_mul_arcsin a ht).tsum_eq
      have h3 : exp (2 * a * arcsin t) = ∑' k : ℕ, ((2 * arcsin t) ^ k / (k ! : ℝ)) * a ^ k := by
        have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * a * arcsin t)
        rw [Real.exp_eq_exp_ℝ, ← hexp.tsum_eq]
        congr 1; ext k
        rw [show 2 * a * arcsin t = (2 * arcsin t) * a by ring, mul_pow]
        ring
      simp only [Nat.add_zero] at h1 ⊢
      rw [← h1, h2, h3])
    m
  simpa using heq_m

/-- Expanded Maclaurin series of $(\arcsin t)^m$ for $m \ge 1$ and $|t| < 1$:
$$(\arcsin t)^m
  = t^m \sum_{k=0}^{\infty} (-1)^k \frac{Q(m, 2k; 2)}{\binom{m + 2k}{m}} \frac{(2t)^{2k}}{(2k)!}.$$
-/
theorem hasSum_arcsin_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        t ^ m * ((-1 : ℝ) ^ k * (stirlingQ m (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
          (2 * t) ^ (2 * k) / ((2 * k)! : ℝ)))
      ((arcsin t) ^ m) := by
  have hraw := hasSum_two_mul_arcsin_pow_div_factorial m ht
  have hdeg : ∀ n < m, (arcsinCoeffPoly n).coeff m = 0 := fun n hnm ↦ by
    have hle := abs_coeff_arcsinCoeffPoly_le_majorant n m
    rw [coeff_majorantPoly_eq_zero_of_lt 0 n m hnm] at hle
    exact abs_nonpos_iff.mp hle
  have hshift :
      HasSum (fun n : ℕ ↦ (arcsinCoeffPoly (n + m)).coeff m * t ^ (n + m) / ((n + m)! : ℝ))
        ((2 * arcsin t) ^ m / (m ! : ℝ)) := by
    have hinit : ∑ i ∈ Finset.range m,
        (arcsinCoeffPoly i).coeff m * t ^ i / (i ! : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hdeg i (Finset.mem_range.mp hi), zero_mul, zero_div]
    have h1 := (hasSum_nat_add_iff' m).mpr hraw
    rwa [hinit, sub_zero] at h1
  let f_shift : ℕ → ℝ := fun n ↦
    (arcsinCoeffPoly (n + m)).coeff m * t ^ (n + m) / ((n + m)! : ℝ)
  have hodd_zero : ∀ k : ℕ, f_shift (2 * k + 1) = 0 := fun k ↦ by
    dsimp only [f_shift]
    rw [add_comm (2 * k + 1) m, coeff_arcsinCoeffPoly_odd m k, zero_mul, zero_div]
  have heven :
      HasSum (fun k : ℕ ↦ f_shift (2 * k)) ((2 * arcsin t) ^ m / (m ! : ℝ)) := by
    have hev_summable : Summable fun k : ℕ ↦ f_shift (2 * k) :=
      hshift.summable.comp_injective (mul_right_injective₀ (by norm_num : 2 ≠ 0))
    have hodd_hasSum : HasSum (fun k : ℕ ↦ f_shift (2 * k + 1)) 0 := by
      simp_rw [hodd_zero]; exact hasSum_zero
    have hcomb := hev_summable.hasSum.even_add_odd hodd_hasSum
    rw [add_zero] at hcomb
    have heq_sum := hcomb.unique hshift
    rw [← heq_sum]
    exact hev_summable.hasSum
  have hscale := heven.mul_left ((m ! : ℝ) / (2 : ℝ) ^ m)
  have hrhs : ((m ! : ℝ) / (2 : ℝ) ^ m) * ((2 * arcsin t) ^ m / (m ! : ℝ)) = (arcsin t) ^ m := by
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [mul_pow]
    field_simp [hmfac, h2m]
  rw [hrhs] at hscale
  refine hscale.congr_fun fun k ↦ ?_
  dsimp only [f_shift]
  rw [add_comm (2 * k) m, coeff_arcsinCoeffPoly_even hm k]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m (2 * k))
  rw [Nat.add_sub_cancel_left] at hchoose
  have hchooseR : (((m + 2 * k).choose m : ℕ) : ℝ) * (m ! : ℝ) * ((2 * k)! : ℝ) =
      ((m + 2 * k)! : ℝ) := by exact_mod_cast hchoose
  have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2kfac : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : (((m + 2 * k).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m (2 * k))).ne'
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← hchooseR, pow_add (2 : ℝ) m (2 * k), pow_add t m (2 * k), mul_pow 2 t (2 * k)]
  field_simp [hmfac, h2kfac, hch_ne, h2m]

/-- Unified Maclaurin series expansion of $(\arcsin t / t)^m$ (valued at $1$ when $t = 0$):
for every $m \ge 1$ and $|t| < 1$,
$$\left(\frac{\arcsin t}{t}\right)^m
  = 1 + \sum_{k=1}^{\infty} (-1)^k \frac{Q(m, 2k; 2)}{\binom{m + 2k}{m}} \frac{(2t)^{2k}}{(2k)!}.$$
-/
theorem hasSum_arcsin_div_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then (1 : ℝ)
        else (-1 : ℝ) ^ k * (stirlingQ m (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
          (2 * t) ^ (2 * k) / ((2 * k)! : ℝ))
      (if t = 0 then 1 else (arcsin t / t) ^ m) := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [ite_eq_left rfl]
    refine hasSum_single 0 fun k hk ↦ ?_
    rw [ite_eq_right hk, mul_zero, zero_pow (by omega), mul_zero, zero_div]
  · rw [ite_eq_right ht0]
    have hpow := (hasSum_arcsin_pow hm ht).mul_left ((t ^ m)⁻¹)
    have hrhs : (t ^ m)⁻¹ * (arcsin t) ^ m = (arcsin t / t) ^ m := by
      rw [div_pow, inv_mul_eq_div]
    rw [hrhs] at hpow
    refine hpow.congr_fun fun k ↦ ?_
    have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
    rw [← mul_assoc, inv_mul_cancel₀ htm, one_mul]
    by_cases hk : k = 0
    · subst hk
      simp [stirlingQ_zero_right]
    · rw [ite_eq_right hk]

/-- Binomial-ratio identity $(m + 1 + 2k) / \binom{m + 1 + 2k}{m + 1} =
(m + 1) / \binom{m + 2k}{m}$. -/
private lemma choose_add_one_div_eq (m k : ℕ) :
    (((m + 1 + 2 * k : ℕ) : ℝ) / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) / (((m + 2 * k).choose m : ℕ) : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq (m + 2 * k) m
  rw [show m + 2 * k + 1 = m + 1 + 2 * k by omega] at hnat
  have hcast : (((m + 1 + 2 * k : ℕ) : ℝ) * (((m + 2 * k).choose m : ℕ) : ℝ)) =
      (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hc1 : (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (m + 1) (2 * k))).ne'
  have hc2 : (((m + 2 * k).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m (2 * k))).ne'
  rw [div_eq_div_iff hc1 hc2]
  linarith

/-- Summability of the differentiated majorant terms on a compact disk $|x| \le r < 1$. -/
private lemma summable_arcsin_pow_deriv_majorant (m : ℕ) {r : ℝ} (hrpos : 0 < r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦
      ((m + 1 : ℕ) : ℝ) *
        (r ^ m *
          (if k = 0 then (1 : ℝ)
           else (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
             (2 * r) ^ (2 * k) / ((2 * k)! : ℝ))) := by
  let r' : ℝ := (r + 1) / 2
  have hrr' : r < r' := by dsimp only [r']; linarith
  have hr'1 : r' < 1 := by dsimp only [r']; linarith
  have hr'pos : 0 < r' := hrpos.trans hrr'
  have hs_r' := (hasSum_arcsin_pow (m := m + 1) (Nat.succ_pos m) (show |r'| < 1 by
    rw [abs_of_pos hr'pos]; exact hr'1)).summable
  have hlim : Tendsto (fun k : ℕ ↦ ((m + 1 + 2 * k : ℕ) : ℝ) * (r / r') ^ (2 * k))
      atTop (𝓝 0) := by
    have hrat0 : 0 ≤ r / r' := by positivity
    have hrat1 : r / r' < 1 := (div_lt_one hr'pos).mpr hrr'
    have h1 : Tendsto (fun n : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (r / r') ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrat0 hrat1).const_mul ((m + 1 : ℕ) : ℝ)
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r / r') ^ n) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hrat0 hrat1
    have hsum_lim : Tendsto (fun n : ℕ ↦ (((m + 1 : ℕ) : ℝ) + (n : ℝ)) * (r / r') ^ n)
        atTop (𝓝 0) := by simpa [add_mul] using h1.add h2
    exact (hsum_lim.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).congr fun k ↦ by
      dsimp only [Function.comp_def, id_eq]; push_cast; ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  let M : ℝ := 1 + ∑ j ∈ Finset.range N, ((m + 1 + 2 * j : ℕ) : ℝ) * (r / r') ^ (2 * j)
  have hM_le : ∀ k : ℕ, ((m + 1 + 2 * k : ℕ) : ℝ) * (r / r') ^ (2 * k) ≤ M := fun k ↦ by
    by_cases hk : k < N
    · have h1 := Finset.single_le_sum
        (f := fun j ↦ ((m + 1 + 2 * j : ℕ) : ℝ) * (r / r') ^ (2 * j))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr hk)
      linarith
    · have h1 := (hN k (by omega)).le
      have h2 : 0 ≤ ∑ j ∈ Finset.range N, ((m + 1 + 2 * j : ℕ) : ℝ) * (r / r') ^ (2 * j) :=
        Finset.sum_nonneg fun j _ ↦ by positivity
      linarith
  refine (hs_r'.mul_left (M * r ^ m / r' ^ (m + 1))).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_
  · by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, mul_one]; positivity
    · rw [ite_eq_right hk]
      have hq := neg_one_pow_mul_stirlingQ_nonneg (Nat.succ_pos m) k
      have hrew : (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 /
          (((m + 2 * k).choose m : ℕ) : ℝ)) =
          ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2) /
            (((m + 2 * k).choose m : ℕ) : ℝ) := by ring
      rw [hrew]; positivity
  · by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, mul_one, mul_zero, Nat.add_zero, pow_zero, Nat.choose_self,
        Nat.cast_one, div_one, Nat.factorial_zero, stirlingQ_zero_right]
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ M := by simpa using hM_le 0
      calc
        ((m + 1 : ℕ) : ℝ) * r ^ m ≤ M * r ^ m := by gcongr
        _ = M * r ^ m / r' ^ (m + 1) * r' ^ (m + 1) := by field_simp [hr'pos.ne']
    · rw [ite_eq_right hk]
      have hpow_rat : (2 * r) ^ (2 * k) = (r / r') ^ (2 * k) * (2 * r') ^ (2 * k) := by
        have hrr'_eq : (r / r') * (2 * r') = 2 * r := by field_simp [hr'pos.ne']
        rw [← mul_pow, hrr'_eq]
      have hq := neg_one_pow_mul_stirlingQ_nonneg (Nat.succ_pos m) k
      have hbase_nonneg : 0 ≤ (-1 : ℝ) ^ k *
          (stirlingQ (m + 1) (2 * k) 2 / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) *
          (2 * r') ^ (2 * k) / ((2 * k)! : ℝ) := by
        have hrew : (-1 : ℝ) ^ k *
            (stirlingQ (m + 1) (2 * k) 2 / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) =
            ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2) /
              (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) := by ring
        rw [hrew]; positivity
      calc
        ((m + 1 : ℕ) : ℝ) *
            (r ^ m * ((-1 : ℝ) ^ k *
              (stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)) *
              (2 * r) ^ (2 * k) / ((2 * k)! : ℝ)))
            = r ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 2 * k).choose m : ℕ) : ℝ)) *
                ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2 * (2 * r) ^ (2 * k) /
                  ((2 * k)! : ℝ)) := by ring
        _ = r ^ m * (((m + 1 + 2 * k : ℕ) : ℝ) * (r / r') ^ (2 * k)) *
              ((-1 : ℝ) ^ k *
                (stirlingQ (m + 1) (2 * k) 2 / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) *
                (2 * r') ^ (2 * k) / ((2 * k)! : ℝ)) := by
              rw [← choose_add_one_div_eq m k, hpow_rat]; ring
        _ ≤ r ^ m * M *
              ((-1 : ℝ) ^ k *
                (stirlingQ (m + 1) (2 * k) 2 / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) *
                (2 * r') ^ (2 * k) / ((2 * k)! : ℝ)) := by
              gcongr; exact hM_le k
        _ = M * r ^ m / r' ^ (m + 1) *
              (r' ^ (m + 1) * ((-1 : ℝ) ^ k *
                (stirlingQ (m + 1) (2 * k) 2 / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) *
                (2 * r') ^ (2 * k) / ((2 * k)! : ℝ))) := by
              field_simp [hr'pos.ne']

/-- Maclaurin series expansion of $(\arcsin t)^m / \sqrt{1 - t^2}$:
for every $m \in \mathbb{N}$ and $|t| < 1$,
$$\frac{(\arcsin t)^m}{\sqrt{1 - t^2}}
  = t^m \left[1 + \sum_{k=1}^{\infty} (-1)^k \frac{Q(m + 1, 2k; 2)}{\binom{m + 2k}{m}}
      \frac{(2t)^{2k}}{(2k)!}\right].$$ -/
theorem hasSum_arcsin_pow_div_sqrt (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        t ^ m *
          (if k = 0 then (1 : ℝ)
           else (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
             (2 * t) ^ (2 * k) / ((2 * k)! : ℝ)))
      ((arcsin t) ^ m / √(1 - t ^ 2)) := by
  let r : ℝ := (|t| + 1) / 2
  have htr : |t| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  let term : ℕ → ℝ → ℝ := fun k x ↦
    x ^ (m + 1) * ((-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 /
      ((m + 1 + 2 * k).choose (m + 1) : ℝ)) * (2 * x) ^ (2 * k) / ((2 * k)! : ℝ))
  let term' : ℕ → ℝ → ℝ := fun k x ↦
    ((m + 1 : ℕ) : ℝ) *
      (x ^ m *
        (if k = 0 then (1 : ℝ)
         else (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
           (2 * x) ^ (2 * k) / ((2 * k)! : ℝ)))
  have hterm_deriv : ∀ (k : ℕ) (x : ℝ), HasDerivAt (term k) (term' k x) x := fun k x ↦ by
    by_cases hk : k = 0
    · subst hk
      have hsimp : term 0 = fun y ↦ y ^ (m + 1) := by
        ext y; simp [term, stirlingQ_zero_right]
      rw [hsimp]
      simpa [term'] using hasDerivAt_pow (m + 1) x
    · let Ck : ℝ := (-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) /
        ((((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) * ((2 * k)! : ℝ))
      have hrew : term k = fun y ↦ Ck * y ^ (m + 1 + 2 * k) := by
        ext y
        dsimp only [term, Ck]
        rw [mul_pow 2 y (2 * k), pow_add y (m + 1) (2 * k)]
        ring
      rw [hrew]
      refine ((hasDerivAt_pow (m + 1 + 2 * k) x).const_mul Ck).congr_deriv ?_
      dsimp only [term', Ck]
      rw [ite_eq_right hk, show m + 1 + 2 * k - 1 = m + 2 * k by omega,
        pow_add x m (2 * k), mul_pow 2 x (2 * k)]
      calc
        (-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) /
            ((((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) * ((2 * k)! : ℝ)) *
            (((m + 1 + 2 * k : ℕ) : ℝ) * (x ^ m * x ^ (2 * k)))
            = (((m + 1 + 2 * k : ℕ) : ℝ) / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) *
                ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) *
                  x ^ m * x ^ (2 * k) / ((2 * k)! : ℝ)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) / (((m + 2 * k).choose m : ℕ) : ℝ)) *
                ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) *
                  x ^ m * x ^ (2 * k) / ((2 * k)! : ℝ)) := by rw [choose_add_one_div_eq m k]
        _ = ((m + 1 : ℕ) : ℝ) *
              (x ^ m * ((-1 : ℝ) ^ k *
                (stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (2 * k) * x ^ (2 * k)) / ((2 * k)! : ℝ))) := by ring
  let u : ℕ → ℝ := fun k ↦ term' k r
  have hu_sum : Summable u := summable_arcsin_pow_deriv_majorant m hrpos hr1
  have hmem : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htr
  have hsum_t : Summable fun k : ℕ ↦ term k t :=
    (hasSum_arcsin_pow (m := m + 1) (Nat.succ_pos m) ht).summable
  have hbound : ∀ (k : ℕ) (x : ℝ), x ∈ Metric.ball (0 : ℝ) r → ‖term' k x‖ ≤ u k := by
    intro k x hx
    have hxr : |x| ≤ r := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact hx.le
    rw [Real.norm_eq_abs]
    dsimp only [u, term']
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, mul_one]
      rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
      gcongr
    · rw [ite_eq_right hk, ite_eq_right hk, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
        abs_mul 2 x, abs_of_pos (a := (2 : ℝ)) two_pos,
        abs_of_nonneg (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ ((2 * k)! : ℝ) from Nat.cast_nonneg _)]
      have hq := neg_one_pow_mul_stirlingQ_nonneg (Nat.succ_pos m) k
      have hq_div_nonneg :
          0 ≤ (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)) := by
        have hrew : (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 /
            (((m + 2 * k).choose m : ℕ) : ℝ)) =
            ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2) /
              (((m + 2 * k).choose m : ℕ) : ℝ) := by ring
        rw [hrew]; exact div_nonneg hq (Nat.cast_nonneg _)
      rw [abs_of_nonneg hq_div_nonneg, mul_pow 2 r (2 * k), mul_pow 2 |x| (2 * k)]
      gcongr
  have hd_tsum := @hasDerivAt_tsum_of_isPreconnected ℕ ℝ ℝ _ _ _ _ u _ term term'
    (Metric.ball (0 : ℝ) r) t t hu_sum Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun k x _ ↦ hterm_deriv k x) hbound hmem hsum_t hmem
  have hfun_eq : EqOn (fun z : ℝ ↦ ∑' k : ℕ, term k z) (fun z : ℝ ↦ (arcsin z) ^ (m + 1))
      (Metric.ball (0 : ℝ) r) := fun z hz ↦ by
    have hz1 : |z| < 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz; exact hz.trans hr1
    exact (hasSum_arcsin_pow (m := m + 1) (Nat.succ_pos m) hz1).tsum_eq
  have hd_arcsin : HasDerivAt (fun z : ℝ ↦ (arcsin z) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * ((arcsin t) ^ m / √(1 - t ^ 2))) t := by
    have ht_lt : -1 < t ∧ t < 1 := abs_lt.mp ht
    have h1 := (Real.hasDerivAt_arcsin ht_lt.1.ne' ht_lt.2.ne)
    convert h1.pow (m + 1) using 1
    simp only [Nat.add_sub_cancel]
    ring
  have hd_eq : (∑' k : ℕ, term' k t) = ((m + 1 : ℕ) : ℝ) * ((arcsin t) ^ m / √(1 - t ^ 2)) := by
    have hd_congr := hd_tsum.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem) hfun_eq).symm
    exact hd_congr.unique hd_arcsin
  have hsum_term' : Summable fun k : ℕ ↦ term' k t :=
    Summable.of_norm_bounded hu_sum fun k ↦ hbound k t hmem
  have hhasSum := hsum_term'.hasSum
  rw [hd_eq] at hhasSum
  have hdiv := hhasSum.mul_left (((m + 1 : ℕ) : ℝ)⁻¹)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrhs_div : (((m + 1 : ℕ) : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) * ((arcsin t) ^ m / √(1 - t ^ 2))) =
      (arcsin t) ^ m / √(1 - t ^ 2) := by
    rw [← mul_assoc, inv_mul_cancel₀ hm1_ne, one_mul]
  rw [hrhs_div] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  dsimp only [term']
  rw [← mul_assoc, inv_mul_cancel₀ hm1_ne, one_mul]

/-! ### Inverse Trigonometric Specializations and Powers of $\arccos$ and $\pi / 3$ -/

/-- Binomial Maclaurin series of $\arcsin t / t$ (valued at $1$ when $t = 0$) for $|t| < 1$:
$$\frac{\arcsin t}{t}
  = 1 + \sum_{k = 1}^{\infty} (-1)^k \binom{(2k - 1)/2}{2k} \frac{(2 t)^{2k}}{2k + 1}.$$ -/
theorem hasSum_arcsin_div_self_binom {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then (1 : ℝ)
        else (-1 : ℝ) ^ k * Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k) *
          (2 * t) ^ (2 * k) / (2 * (k : ℝ) + 1))
      (if t = 0 then 1 else arcsin t / t) := by
  have h1 := hasSum_arcsin_div_pow (m := 1) le_rfl ht
  simp only [pow_one] at h1
  refine h1.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right hk, stirlingQ_one_left, Nat.choose_one_right]
    have hfac : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have harg : ((1 + ((2 * k : ℕ) : ℝ) - 2) / 2) = (2 * (k : ℝ) - 1) / 2 := by push_cast; ring
    have hch : (((1 + 2 * k : ℕ) : ℝ)) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [harg, hch]
    field_simp [hfac, h2k1]

/-- Lehmer's double-factorial Maclaurin series of $(\arcsin x / x)^2$ (valued at $1$ when $x = 0$)
for $|x| < 1$:
$$\left(\frac{\arcsin x}{x}\right)^2
  = 2! \sum_{k = 0}^{\infty} [(2k)!!]^2 \frac{x^{2k}}{(2k + 2)!}.$$ -/
theorem hasSum_arcsin_div_self_sq {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun k : ℕ ↦
        ((2 ! : ℕ) : ℝ) * (((((2 * k)‼ : ℕ) : ℝ) ^ 2) * x ^ (2 * k) / (((2 * k + 2)! : ℕ) : ℝ)))
      (if x = 0 then 1 else (arcsin x / x) ^ 2) := by
  have h2 := hasSum_arcsin_div_pow (m := 2) (by omega) hx
  refine h2.congr_fun fun k ↦ ?_
  have hdf : (((2 * k)‼ : ℕ) : ℝ) = (2 : ℝ) ^ k * (k ! : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_two_mul k
  by_cases hk : k = 0
  · subst hk; norm_num [Nat.factorial]
  · rw [ite_eq_right hk, stirlingQ_two_two_mul k, hdf]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right 2 (2 * k))
    rw [Nat.add_sub_cancel_left] at hchoose
    have hchooseR : (((2 + 2 * k).choose 2 : ℕ) : ℝ) * ((2 ! : ℕ) : ℝ) * (((2 * k)! : ℕ) : ℝ) =
        (((2 * k + 2)! : ℕ) : ℝ) := by
      rw [show 2 * k + 2 = 2 + 2 * k by omega]
      exact_mod_cast hchoose
    have hneg_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow2 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have hch_ne : (((2 + 2 * k).choose 2 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right 2 (2 * k))).ne'
    have h2kf_ne : (((2 * k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2f_ne : (((2 ! : ℕ) : ℝ)) ≠ 0 := by norm_num [Nat.factorial]
    rw [← hchooseR, mul_pow 2 x (2 * k), hpow2]
    field_simp [hch_ne, h2kf_ne, h2f_ne]
    rw [hneg_sq, mul_one]

/-- Maclaurin series expansion of $(\arccos t)^m$ for all $m \in \mathbb{N}$ and $|t| < 1$:
$$(\arccos t)^m = \left(\frac{\pi}{2}\right)^m
  + \sum_{q=1}^{m} (-1)^q \binom{m}{q} \left(\frac{\pi}{2}\right)^{m - q} t^q
  + \sum_{p=3}^{\infty} \left[\sum_{k = 1}^{(p - 1)/2} (-4)^k (-1)^{p - 2k} (p - 2k)!
      \binom{m}{p - 2k} \left(\frac{\pi}{2}\right)^{m - (p - 2k)}
      Q(p - 2k, 2k; 2)\right] \frac{t^p}{p!},$$
where the inner sum ranges over all pairs $(q, k) \in \mathbb{N}^2$ with $1 \le q, 1 \le k$, and
$q + 2k = p$. -/
theorem hasSum_arccos_pow (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun r : ℕ ↦
        (∑ k ∈ Finset.Icc 1 ((r + 2) / 2),
          (-4 : ℝ) ^ k * (-1 : ℝ) ^ (r + 3 - 2 * k) * (((r + 3 - 2 * k)! : ℕ) : ℝ) *
            ((m.choose (r + 3 - 2 * k) : ℕ) : ℝ) * (π / 2) ^ (m - (r + 3 - 2 * k)) *
            stirlingQ (r + 3 - 2 * k) (2 * k) 2) *
          t ^ (r + 3) / (((r + 3)! : ℕ) : ℝ))
      ((arccos t) ^ m - (π / 2) ^ m -
        ∑ q ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * t ^ q) := by
  have hbinom :
      (arccos t) ^ m - (π / 2) ^ m -
        ∑ q ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * t ^ q =
      ∑ q ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * ((arcsin t) ^ q - t ^ q) := by
    rw [arccos_eq_pi_div_two_sub_arcsin, sub_eq_add_neg (π / 2) (arcsin t),
      add_comm (π / 2) (-arcsin t), add_pow]
    have hsplit : ∑ q ∈ Finset.range (m + 1),
        (-arcsin t) ^ q * (π / 2) ^ (m - q) * ((m.choose q : ℕ) : ℝ) =
        (π / 2) ^ m + ∑ q ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * (arcsin t) ^ q := by
      have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [neg_eq_neg_one_mul (arcsin t), mul_pow]; ring
    rw [hsplit]
    have hsub_sum :
        ∑ q ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * ((arcsin t) ^ q - t ^ q) =
          (∑ q ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * (arcsin t) ^ q) -
            ∑ q ∈ Finset.Icc 1 m,
              (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * t ^ q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    linarith
  rw [hbinom]
  have hq_series : ∀ q ∈ Finset.Icc 1 m,
      HasSum (fun r : ℕ ↦
        (∑ k ∈ Finset.Icc 1 ((r + 2) / 2),
          if r + 3 - 2 * k = q then
            (-4 : ℝ) ^ k * (-1 : ℝ) ^ q * ((q ! : ℕ) : ℝ) *
              ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * stirlingQ q (2 * k) 2 *
              t ^ (r + 3) / (((r + 3)! : ℕ) : ℝ)
          else 0))
        ((-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * ((arcsin t) ^ q - t ^ q)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have htail := (hasSum_nat_add_iff' 1).mpr (hasSum_arcsin_pow hq1 ht)
    rw [Finset.sum_range_one] at htail
    simp only [mul_zero, pow_zero, Nat.add_zero, stirlingQ_zero_right, Nat.choose_self,
      Nat.cast_one, div_one, mul_one, Nat.factorial_zero] at htail
    let Cq : ℝ := (-1 : ℝ) ^ q * ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q)
    have hscaled := htail.mul_left Cq
    let idxMap : ℕ → ℕ := fun k' ↦ q + 2 * (k' + 1) - 3
    have hidx_inj : Function.Injective idxMap := fun a b hab ↦ by
      dsimp only [idxMap] at hab; omega
    let gq : ℕ → ℝ := fun r ↦
      ∑ k ∈ Finset.Icc 1 ((r + 2) / 2),
        if r + 3 - 2 * k = q then
          (-4 : ℝ) ^ k * (-1 : ℝ) ^ q * ((q ! : ℕ) : ℝ) *
            ((m.choose q : ℕ) : ℝ) * (π / 2) ^ (m - q) * stirlingQ q (2 * k) 2 *
            t ^ (r + 3) / (((r + 3)! : ℕ) : ℝ)
        else 0
    have hgq_outside : ∀ r ∉ Set.range idxMap, gq r = 0 := fun r hr ↦ by
      dsimp only [gq]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      split_ifs with heq
      · exfalso; apply hr; exact ⟨k - 1, by dsimp only [idxMap]; omega⟩
      · rfl
    have hgq_comp : ∀ k' : ℕ,
        gq (idxMap k') =
          Cq * (t ^ q * ((-1 : ℝ) ^ (k' + 1) *
            (stirlingQ q (2 * (k' + 1)) 2 / (((q + 2 * (k' + 1)).choose q : ℕ) : ℝ)) *
            (2 * t) ^ (2 * (k' + 1)) / (((2 * (k' + 1))! : ℕ) : ℝ))) := fun k' ↦ by
      dsimp only [gq, idxMap, Cq]
      have hr3 : q + 2 * (k' + 1) - 3 + 3 = q + 2 * (k' + 1) := by omega
      rw [Finset.sum_eq_single (k' + 1)]
      · have heq : q + 2 * (k' + 1) - 3 + 3 - 2 * (k' + 1) = q := by omega
        rw [ite_eq_left heq, hr3]
        have hchoose := Nat.choose_mul_factorial_mul_factorial
          (Nat.le_add_right q (2 * (k' + 1)))
        rw [Nat.add_sub_cancel_left] at hchoose
        have hchooseR :
            (((q + 2 * (k' + 1)).choose q : ℕ) : ℝ) * (q ! : ℝ) *
              (((2 * (k' + 1))! : ℕ) : ℝ) = (((q + 2 * (k' + 1))! : ℕ) : ℝ) := by
          exact_mod_cast hchoose
        have hqfac : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        have h2kfac : (((2 * (k' + 1))! : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : (((q + 2 * (k' + 1)).choose q : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right q (2 * (k' + 1)))).ne'
        have hpow4 : (-4 : ℝ) ^ (k' + 1) = (-1 : ℝ) ^ (k' + 1) * (2 : ℝ) ^ (2 * (k' + 1)) := by
          rw [show (-4 : ℝ) = (-1 : ℝ) * (2 : ℝ) ^ 2 by norm_num, mul_pow, ← pow_mul]
        rw [← hchooseR, hpow4, mul_pow 2 t (2 * (k' + 1)), pow_add t q (2 * (k' + 1))]
        field_simp [hqfac, h2kfac, hch_ne]
      · intro k _ hk_ne
        rw [ite_eq_right (by omega)]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_Icc]
        omega
    have hcomp_sum : HasSum (gq ∘ idxMap) (Cq * ((arcsin t) ^ q - t ^ q)) :=
      hscaled.congr_fun hgq_comp
    exact (hidx_inj.hasSum_iff hgq_outside).mp hcomp_sum
  have hsum_q := hasSum_sum hq_series
  refine hsum_q.congr_fun fun r ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  set q₀ := r + 3 - 2 * k
  have hq0_pos : 1 ≤ q₀ := by omega
  by_cases hqm : q₀ ≤ m
  · rw [Finset.sum_eq_single q₀]
    · rw [ite_eq_left rfl]
    · intro q _ hq_ne; rw [ite_eq_right (Ne.symm hq_ne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨hq0_pos, hqm⟩)
  · rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < q₀), Nat.cast_zero]
      ring
    · intro q hq
      rw [Finset.mem_Icc] at hq
      rw [ite_eq_right (by omega)]

/-- Counterexample showing that replacing the constraint $q + 2k = p$ by an inner sum
$\sum_{q=1}^{p - 2k}$ changes the $t^5 / 5!$ coefficient of $(\arccos t)^m$ at $m = 1, p = 5$:
for $k \ge 3$ the inner sum is empty ($p - 2k = 0$), and the double sum over $1 \le k \le 2$
evaluates to $-12 Q(1, 4; 2)$, whereas the true coefficient is $-16 Q(1, 4; 2) = -9$. -/
theorem arccos_pow_remark_7_17_paper_coeff_false :
    let m : ℕ := 1
    let p : ℕ := 5
    (∑ k ∈ Finset.Icc 1 2,
      (-4 : ℝ) ^ k *
        ∑ q ∈ Finset.Icc 1 (p - 2 * k),
          (-1 : ℝ) ^ q * ((q ! : ℕ) : ℝ) * ((m.choose q : ℕ) : ℝ) *
            (π / 2) ^ (m - q) * stirlingQ q (p - q) 2) ≠
    ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
      (-4 : ℝ) ^ k * (-1 : ℝ) ^ (p - 2 * k) * (((p - 2 * k)! : ℕ) : ℝ) *
        ((m.choose (p - 2 * k) : ℕ) : ℝ) * (π / 2) ^ (m - (p - 2 * k)) *
        stirlingQ (p - 2 * k) (2 * k) 2 := by
  dsimp only
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc11 : Finset.Icc 1 1 = {1} := by decide
  have hq14 : stirlingQ 1 4 2 ≠ 0 := by
    have hcoeff := coeff_arcsinhCoeffPoly (m := 1) le_rfl 4
    rw [show 1 + 4 = 2 * 2 + 1 by rfl, arcsinhCoeffPoly_two_mul_add_one 2,
      Finset.prod_range_succ, Finset.prod_range_one] at hcoeff
    have hp : (C 2 * X * ((C 4 * X ^ 2 - C (((2 * 0 + 1 : ℕ) : ℝ) ^ 2)) *
        (C 4 * X ^ 2 - C (((2 * 1 + 1 : ℕ) : ℝ) ^ 2))) : ℝ[X]).coeff 1 = 18 := by
      have h2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
      have h4 : (C 4 : ℝ[X]) = 4 := map_ofNat C 4
      have hc1 : (C (((2 * 0 + 1 : ℕ) : ℝ) ^ 2) : ℝ[X]) = 1 := by simp
      have hc9 : (C (((2 * 1 + 1 : ℕ) : ℝ) ^ 2) : ℝ[X]) = 9 := by
        norm_num; exact map_ofNat C 9
      rw [h2, h4, hc1, hc9]
      have hexp_poly : (2 * X * ((4 * X ^ 2 - 1) * (4 * X ^ 2 - 9)) : ℝ[X]) =
          C 32 * X ^ 5 - C 80 * X ^ 3 + C 18 * X := by
        rw [map_ofNat C 32, map_ofNat C 80, map_ofNat C 18]; ring
      rw [hexp_poly, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
      norm_num
    rw [hp] at hcoeff
    intro hz; rw [hz, mul_zero] at hcoeff; norm_num at hcoeff
  rw [show (5 - 1) / 2 = 2 by decide, hIcc12]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  rw [show 5 - 2 * 1 = 3 by decide, show 5 - 2 * 2 = 1 by decide, hIcc13, hIcc11]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  have hc12 : (1 : ℕ).choose 2 = 0 := by decide
  have hc13 : (1 : ℕ).choose 3 = 0 := by decide
  have hc11 : (1 : ℕ).choose 1 = 1 := by decide
  rw [hc12, hc13, hc11]
  norm_num [Nat.factorial]
  intro heq
  apply hq14
  linarith

/-- Infinite series representation of $(\pi / 3)^m$ for every $m \ge 1$ (obtained by evaluating
`hasSum_arcsin_div_pow` at $t = 1 / 2$):
$$\left(\frac{\pi}{3}\right)^m
  = 1 + m! \sum_{k = 1}^{\infty} (-1)^k \frac{Q(m, 2k; 2)}{(m + 2k)!}.$$ -/
theorem hasSum_pi_div_three_pow {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then (1 : ℝ)
        else (m ! : ℝ) * ((-1 : ℝ) ^ k * stirlingQ m (2 * k) 2 / (((m + 2 * k)! : ℕ) : ℝ)))
      ((π / 3) ^ m) := by
  have h12 := hasSum_arcsin_div_pow hm (t := (1 / 2 : ℝ)) (by norm_num)
  have harcsin_half : arcsin (1 / 2 : ℝ) = π / 6 := by
    refine arcsin_eq_of_sin_eq sin_pi_div_six ⟨?_, ?_⟩ <;> linarith [pi_pos]
  rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0), harcsin_half,
    show (π / 6) / (1 / 2 : ℝ) = π / 3 by ring] at h12
  refine h12.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    have h2t : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h2t, one_pow, mul_one]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m (2 * k))
    rw [Nat.add_sub_cancel_left] at hchoose
    have hchooseR : (((m + 2 * k).choose m : ℕ) : ℝ) * (m ! : ℝ) * ((2 * k)! : ℝ) =
        ((m + 2 * k)! : ℝ) := by exact_mod_cast hchoose
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2kfac : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : (((m + 2 * k).choose m : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m (2 * k))).ne'
    rw [← hchooseR]
    field_simp [hmfac, h2kfac, hch_ne]

end Papers.arxiv_2101_10686
