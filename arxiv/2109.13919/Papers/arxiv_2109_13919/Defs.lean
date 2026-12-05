module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Affouf, "A Remark on Mathieu's Series",
   arXiv:2109.13919 (v1), https://arxiv.org/abs/2109.13919. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mathieu's Series: Core Definitions, Convergence, and Schröder's Small-Parameter Bound

This module defines the real-analytic series and auxiliary functions studied in M. Affouf,
*A Remark on Mathieu's Series* (`arXiv:2109.13919v1`), and proves their fundamental convergence,
positivity, monotonicity, special-value, and telescoping upper-bound properties in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2109_13919.mathieuSeries`: Mathieu's series
  $F(h) = \sum_{n=0}^{\infty} \frac{n + 1}{((n + 1)^2 + h)^2}
  = \sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^2}$.
- `Papers.arxiv_2109_13919.summable_mathieuSeries_term`,
  `Papers.arxiv_2109_13919.mathieuSeries_pos`,
  `Papers.arxiv_2109_13919.strictAntiOn_mathieuSeries`: summability, strict positivity, and
  strict decrease of `mathieuSeries` on $(-1, \infty)$.
- `Papers.arxiv_2109_13919.mathieuSeries_zero`: evaluation $F(0) = \mathrm{Re}\,\zeta(3)$.
- `Papers.arxiv_2109_13919.mathieuSeries_lt_schroder_bound_of_lt`,
  `Papers.arxiv_2109_13919.mathieuSeries_lt_schroder_bound`,
  `Papers.arxiv_2109_13919.mathieuSeries_zero_lt_five_fourths`: Schröder's small-parameter upper
  bound $F(h) < \frac{1}{(1 + h)^2} + \frac{2}{(4 + h)^2} + \frac{1}{2(4 + h)}$ on $(-1, 21)$ and
  on $[0, 2)$, together with $F(0) < \frac{5}{4}$.
- `Papers.arxiv_2109_13919.generalizedMathieuSeries`: the generalized Mathieu series
  $\sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^\mu}$ for real exponent $\mu$ and parameter $h$,
  reducing at $\mu = 2$ to `mathieuSeries` (`generalizedMathieuSeries_two`) and evaluating at
  $h = 0$ to $\mathrm{Re}\,\zeta(2\mu - 1)$ for $\mu > 1$ (`generalizedMathieuSeries_zero`).
- `Papers.arxiv_2109_13919.alternatingMathieuSeries`: the alternating Mathieu series
  $S(h) = \sum_{n=1}^{\infty} (-1)^{n-1} \frac{n}{(n^2 + h)^2}$, together with its absolute bound
  $|S(h)| \le F(h)$ for $h > -1$ and exact value $S(0) = \frac{3}{4}\,\mathrm{Re}\,\zeta(3)$
  (`alternatingMathieuSeries_zero`).
- `Papers.arxiv_2109_13919.bernoulliQuotient`,
  `Papers.arxiv_2109_13919.bernoulliQuotientDeriv`: the generating quotient
  $x / (e^x - 1)$ and its first derivative $f(x) = (x / (e^x - 1))'$.

## Source correspondence

- `arXiv:2109.13919v1`, `` (line 39): `mathieuSeries`, `mathieuSeries_def`,
  `mathieuSeries_eq_tsum_nat`, `summable_mathieuSeries_term`, `mathieuSeries_pos`,
  `mathieuSeries_zero`, `strictAntiOn_mathieuSeries`.
- `arXiv:2109.13919v1`, `` (line 53): `mathieuSeries_lt_schroder_bound_of_lt`,
  `mathieuSeries_lt_schroder_bound`, `mathieuSeries_zero_lt_five_fourths`.
- `arXiv:2109.13919v1`, `` (line 90): `bernoulliQuotient`, `bernoulliQuotient_def`,
  `bernoulliQuotient_zero`, `bernoulliQuotientDeriv`, `bernoulliQuotientDeriv_def`.
- `arXiv:2109.13919v1`, line 183: `generalizedMathieuSeries`, `generalizedMathieuSeries_def`,
  `generalizedMathieuSeries_two`, `summable_generalizedMathieuSeries_term`,
  `generalizedMathieuSeries_pos`, `generalizedMathieuSeries_zero`.
- `arXiv:2109.13919v1`, line 189: `alternatingMathieuSeries`, `alternatingMathieuSeries_def`,
  `summable_alternatingMathieuSeries_term`, `abs_alternatingMathieuSeries_le_mathieuSeries`,
  `alternatingMathieuSeries_zero`.

## Formalization Notes

None for the definitions and small-parameter bound formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2109_13919

open Filter Finset
open scoped Topology

/-! ### Mathieu's series -/

/-- Mathieu's series $F(h) = \sum_{n=0}^{\infty} \frac{n + 1}{((n + 1)^2 + h)^2}$, indexed over
$\mathbb{N}$ by shifting $m = n + 1$ to represent $\sum_{m=1}^{\infty} \frac{m}{(m^2 + h)^2}$. -/
noncomputable def mathieuSeries (h : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2

/-- Definitional unfolding of `mathieuSeries` as a shifted series over `ℕ`. -/
theorem mathieuSeries_def (h : ℝ) :
    mathieuSeries h = ∑' n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2 :=
  rfl

/-- Representation of `mathieuSeries h` as an unshifted series over all `n : ℕ`, since the `n = 0`
summand vanishes identically for every real parameter `h`. -/
theorem mathieuSeries_eq_tsum_nat (h : ℝ) :
    mathieuSeries h = ∑' n : ℕ, (n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2 := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hsucc : mathieuSeries h = ∑' n : ℕ, f (n + 1) := by
    simp [mathieuSeries_def, f]
  rw [hsucc, ← tsum_pnat_eq_tsum_succ (f := f), tsum_pnat_eq_tsum_of_eq_zero hf0]

private lemma sq_add_pos_of_gt_neg_one {h : ℝ} (hh : -1 < h) (n : ℕ) :
    0 < ((n : ℝ) + 1) ^ 2 + h := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma min_mul_sq_le_sq_add {h : ℝ} (n : ℕ) :
    min 1 (1 + h) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 + h := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  rcases le_or_gt 0 h with hh0 | hh0
  · have hmin : min 1 (1 + h) ≤ 1 := min_le_left 1 (1 + h)
    nlinarith
  · have hmin : min 1 (1 + h) ≤ 1 + h := min_le_right 1 (1 + h)
    nlinarith

/-- For every parameter `h > -1`, the summand `n ↦ (n + 1) / ((n + 1)^2 + h)^2` of Mathieu's
series is summable over `ℕ`. -/
theorem summable_mathieuSeries_term {h : ℝ} (hh : -1 < h) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) := by
  let c : ℝ := min 1 (1 + h)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3) := by
    have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hp.mul_left (c ^ 2)⁻¹)
  set x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by positivity
  have hle : c * x ^ 2 ≤ x ^ 2 + h := min_mul_sq_le_sq_add n
  have hcx_pos : 0 < c * x ^ 2 := by positivity
  have hsq_le : (c * x ^ 2) ^ 2 ≤ (x ^ 2 + h) ^ 2 :=
    pow_le_pow_left₀ hcx_pos.le hle 2
  calc
    x / (x ^ 2 + h) ^ 2 ≤ x / (c * x ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left hx.le (pow_pos hcx_pos 2) hsq_le
    _ = (c ^ 2)⁻¹ * (1 / x ^ 3) := by
      field_simp [hc.ne', hx.ne']

/-- For `h > -1`, the shifted partial sums of Mathieu's series converge to `mathieuSeries h`. -/
theorem hasSum_mathieuSeries {h : ℝ} (hh : -1 < h) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) (mathieuSeries h) :=
  (summable_mathieuSeries_term hh).hasSum

/-- Mathieu's series is nonnegative for every real argument `h`. -/
theorem mathieuSeries_nonneg (h : ℝ) : 0 ≤ mathieuSeries h :=
  tsum_nonneg fun n ↦ by positivity

/-- Mathieu's series is strictly positive for every `h > -1`. -/
theorem mathieuSeries_pos {h : ℝ} (hh : -1 < h) : 0 < mathieuSeries h := by
  have h0 : 0 < (((0 : ℕ) : ℝ) + 1) ^ 2 + h := sq_add_pos_of_gt_neg_one hh 0
  exact (summable_mathieuSeries_term hh).tsum_pos (fun n ↦ by positivity) 0
    (div_pos (by positivity) (pow_pos h0 2))

/-- At `h = 0`, Mathieu's series evaluates to Apéry's constant `(riemannZeta 3).re`. -/
theorem mathieuSeries_zero : mathieuSeries 0 = (riemannZeta 3).re := by
  rw [mathieuSeries_eq_tsum_nat]
  have hterm : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) ^ 2 + 0) ^ 2 = (1 : ℝ) / (n : ℝ) ^ 3 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hn']
      ring
  simp_rw [hterm]
  have hzeta : riemannZeta (3 : ℕ) = ((∑' n : ℕ, ((1 : ℝ) / (n : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < 3), Complex.ofReal_tsum]
    push_cast
    rfl
  have h3 : (riemannZeta 3).re = (riemannZeta (3 : ℕ)).re := by norm_num
  rw [h3, hzeta, Complex.ofReal_re]

/-- Mathieu's series is strictly decreasing on $(-1, \infty)$. -/
theorem strictAntiOn_mathieuSeries : StrictAntiOn mathieuSeries (Set.Ioi (-1 : ℝ)) := by
  intro h₁ hh₁ h₂ hh₂ hh
  rw [Set.mem_Ioi] at hh₁ hh₂
  have hlt : ∀ n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h₂) ^ 2 <
      ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h₁) ^ 2 := by
    intro n
    have hd₁ : 0 < ((n : ℝ) + 1) ^ 2 + h₁ := sq_add_pos_of_gt_neg_one hh₁ n
    have hd_lt : ((n : ℝ) + 1) ^ 2 + h₁ < ((n : ℝ) + 1) ^ 2 + h₂ := by linarith
    have hsq_lt : (((n : ℝ) + 1) ^ 2 + h₁) ^ 2 < (((n : ℝ) + 1) ^ 2 + h₂) ^ 2 :=
      pow_lt_pow_left₀ hd_lt hd₁.le (by norm_num)
    exact div_lt_div_of_pos_left (by positivity) (pow_pos hd₁ 2) hsq_lt
  exact Summable.tsum_lt_tsum (fun n ↦ (hlt n).le) (hlt 0)
    (summable_mathieuSeries_term hh₂) (summable_mathieuSeries_term hh₁)

/-- Mathieu's series is antitone (non-increasing) on $(-1, \infty)$. -/
theorem antitoneOn_mathieuSeries : AntitoneOn mathieuSeries (Set.Ioi (-1 : ℝ)) :=
  strictAntiOn_mathieuSeries.antitoneOn

/-- For every `h > 0`, `mathieuSeries h` is strictly less than `mathieuSeries 0`. -/
theorem mathieuSeries_lt_mathieuSeries_zero {h : ℝ} (hh : 0 < h) :
    mathieuSeries h < mathieuSeries 0 :=
  strictAntiOn_mathieuSeries (by norm_num : (0 : ℝ) ∈ Set.Ioi (-1))
    (Set.mem_Ioi.mpr (by linarith)) hh

/-- For every `h ≥ 0`, `mathieuSeries h` is bounded above by `mathieuSeries 0`. -/
theorem mathieuSeries_le_mathieuSeries_zero {h : ℝ} (hh : 0 ≤ h) :
    mathieuSeries h ≤ mathieuSeries 0 :=
  antitoneOn_mathieuSeries (by norm_num : (0 : ℝ) ∈ Set.Ioi (-1))
    (Set.mem_Ioi.mpr (by linarith)) hh

/-! ### Schröder's small-parameter upper bound -/

private lemma schroder_tail_term_lt {h : ℝ} (hh_low : -1 < h) (hh_high : h < 21) (k : ℕ) :
    ((k : ℝ) + 3) / (((k : ℝ) + 3) ^ 2 + h) ^ 2 <
      1 / (2 * (((k : ℝ) + 2) ^ 2 + h)) - 1 / (2 * (((k : ℝ) + 3) ^ 2 + h)) := by
  set m : ℝ := (k : ℝ) + 3
  have hm : 3 ≤ m := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hm1 : (k : ℝ) + 2 = m - 1 := by ring
  rw [hm1]
  have hA : 0 < (m - 1) ^ 2 + h := by nlinarith
  have hB : 0 < m ^ 2 + h := by nlinarith
  have hdiff :
      1 / (2 * ((m - 1) ^ 2 + h)) - 1 / (2 * (m ^ 2 + h)) - m / (m ^ 2 + h) ^ 2 =
        (3 * m ^ 2 - 2 * m - h) / (2 * ((m - 1) ^ 2 + h) * (m ^ 2 + h) ^ 2) := by
    field_simp [hA.ne', hB.ne']
    ring
  have hnum : 0 < 3 * m ^ 2 - 2 * m - h := by nlinarith
  have hquot : 0 < (3 * m ^ 2 - 2 * m - h) / (2 * ((m - 1) ^ 2 + h) * (m ^ 2 + h) ^ 2) :=
    div_pos hnum (by positivity)
  linarith

private lemma hasSum_schroder_telescope {h : ℝ} (hh_low : -1 < h) :
    HasSum
      (fun k : ℕ ↦ 1 / (2 * (((k : ℝ) + 2) ^ 2 + h)) - 1 / (2 * (((k : ℝ) + 3) ^ 2 + h)))
      (1 / (2 * (4 + h))) := by
  let u : ℕ → ℝ := fun k ↦ 1 / (2 * (((k : ℝ) + 2) ^ 2 + h))
  have hterm :
      (fun k : ℕ ↦ 1 / (2 * (((k : ℝ) + 2) ^ 2 + h)) - 1 / (2 * (((k : ℝ) + 3) ^ 2 + h))) =
        fun k : ℕ ↦ u k - u (k + 1) := by
    ext k
    simp only [u, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [hterm]
  have hnonneg : ∀ k : ℕ, 0 ≤ u k - u (k + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd1 : 0 < 2 * (((k : ℝ) + 2) ^ 2 + h) := by nlinarith
    have hd2 : 2 * (((k : ℝ) + 2) ^ 2 + h) ≤ 2 * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 + h) := by
      push_cast
      nlinarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hd1 hd2)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ n : ℕ, ∑ i ∈ range n, (u i - u (i + 1)) = u 0 - u n := fun n ↦
    sum_range_sub' u n
  simp_rw [hsum]
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ ?_) (fun n ↦ ?_)
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hd : 0 < 2 * (((n : ℝ) + 2) ^ 2 + h) := by nlinarith
      exact div_nonneg zero_le_one hd.le
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      exact one_div_le_one_div_of_le hn1 (by nlinarith)
  have hu0 : u 0 = 1 / (2 * (4 + h)) := by
    simp only [u, Nat.cast_zero]
    ring_nf
  simpa only [hu0, sub_zero] using tendsto_const_nhds.sub hu_tendsto

/-- Sharp domain form of Schröder's upper bound: for every real `h` with `-1 < h` and `h < 21`,
Mathieu's series satisfies
$F(h) < \frac{1}{(1 + h)^2} + \frac{2}{(4 + h)^2} + \frac{1}{2(4 + h)}$. -/
theorem mathieuSeries_lt_schroder_bound_of_lt {h : ℝ} (hh_low : -1 < h) (hh_high : h < 21) :
    mathieuSeries h < 1 / (1 + h) ^ 2 + 2 / (4 + h) ^ 2 + 1 / (2 * (4 + h)) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2
  have ha_sum : Summable a := summable_mathieuSeries_term hh_low
  have hsplit : (∑ i ∈ range 2, a i) + ∑' k : ℕ, a (k + 2) = mathieuSeries h :=
    ha_sum.sum_add_tsum_nat_add 2
  have hhead : ∑ i ∈ range 2, a i = 1 / (1 + h) ^ 2 + 2 / (4 + h) ^ 2 := by
    rw [sum_range_succ, sum_range_one]
    simp only [a, Nat.cast_zero, Nat.cast_one]
    ring_nf
  have htail_eq : ∀ k : ℕ, a (k + 2) = ((k : ℝ) + 3) / (((k : ℝ) + 3) ^ 2 + h) ^ 2 := by
    intro k
    simp only [a, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have htail_hasSum : HasSum (fun k : ℕ ↦ a (k + 2)) (∑' k : ℕ, a (k + 2)) :=
    ((summable_nat_add_iff 2).mpr ha_sum).hasSum
  have hlt : ∀ k : ℕ, a (k + 2) <
      1 / (2 * (((k : ℝ) + 2) ^ 2 + h)) - 1 / (2 * (((k : ℝ) + 3) ^ 2 + h)) := by
    intro k
    rw [htail_eq k]
    exact schroder_tail_term_lt hh_low hh_high k
  have htail_lt : ∑' k : ℕ, a (k + 2) < 1 / (2 * (4 + h)) :=
    hasSum_lt (fun k ↦ (hlt k).le) (hlt 0) htail_hasSum (hasSum_schroder_telescope hh_low)
  linarith

/-- Schröder's small-parameter upper bound on $[0, 2)$: for `0 ≤ h` and `h < 2`,
$F(h) < \frac{1}{(1 + h)^2} + \frac{2}{(4 + h)^2} + \frac{1}{2(4 + h)}$. -/
theorem mathieuSeries_lt_schroder_bound {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h < 2) :
    mathieuSeries h < 1 / (1 + h) ^ 2 + 2 / (4 + h) ^ 2 + 1 / (2 * (4 + h)) :=
  mathieuSeries_lt_schroder_bound_of_lt (by linarith) (by linarith)

/-- Specialization of Schröder's small-parameter upper bound at `h = 0`, yielding
`mathieuSeries 0 < 5 / 4`. -/
theorem mathieuSeries_zero_lt_five_fourths : mathieuSeries 0 < 5 / 4 := by
  calc
    mathieuSeries 0 < 1 / (1 + 0) ^ 2 + 2 / (4 + 0) ^ 2 + 1 / (2 * (4 + 0)) :=
      mathieuSeries_lt_schroder_bound le_rfl zero_lt_two
    _ = 5 / 4 := by norm_num

/-! ### Generalized Mathieu series -/

/-- The generalized Mathieu series
$\sum_{n=0}^{\infty} \frac{n + 1}{((n + 1)^2 + h)^\mu}
= \sum_{m=1}^{\infty} \frac{m}{(m^2 + h)^\mu}$
with real exponent `μ` and parameter `h`. -/
noncomputable def generalizedMathieuSeries (μ h : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ μ

/-- Definitional unfolding of `generalizedMathieuSeries` as a shifted series over `ℕ`. -/
theorem generalizedMathieuSeries_def (μ h : ℝ) :
    generalizedMathieuSeries μ h = ∑' n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ μ :=
  rfl

/-- At exponent `μ = 2`, `generalizedMathieuSeries` coincides with `mathieuSeries` for every real
parameter `h`. -/
@[simp, grind =]
theorem generalizedMathieuSeries_two (h : ℝ) :
    generalizedMathieuSeries 2 h = mathieuSeries h := by
  simp only [generalizedMathieuSeries_def, mathieuSeries_def, Real.rpow_two]

/-- Representation of `generalizedMathieuSeries μ h` as an unshifted series over `ℕ`. -/
theorem generalizedMathieuSeries_eq_tsum_nat (μ h : ℝ) :
    generalizedMathieuSeries μ h = ∑' n : ℕ, (n : ℝ) / ((n : ℝ) ^ 2 + h) ^ μ := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) ^ 2 + h) ^ μ
  have hf0 : f 0 = 0 := by simp [f]
  have hsucc : generalizedMathieuSeries μ h = ∑' n : ℕ, f (n + 1) := by
    simp [generalizedMathieuSeries_def, f]
  rw [hsucc, ← tsum_pnat_eq_tsum_succ (f := f), tsum_pnat_eq_tsum_of_eq_zero hf0]

/-- For every real exponent `μ > 1` and parameter `h > -1`, the general term of the generalized
Mathieu series is summable over `ℕ`. -/
theorem summable_generalizedMathieuSeries_term {μ h : ℝ} (hμ : 1 < μ) (hh : -1 < h) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ μ) := by
  let c : ℝ := min 1 (1 + h)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hcμ : 0 < c ^ μ := Real.rpow_pos_of_pos hc μ
  have hp_abs : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 * μ - 1)) :=
    (Real.summable_one_div_nat_add_rpow 1 (2 * μ - 1)).mpr (by linarith)
  have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * μ - 1)) := by
    refine hp_abs.congr fun n ↦ ?_
    rw [abs_of_pos (by positivity)]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hp.mul_left (c ^ μ)⁻¹)
  · have hd : 0 < ((n : ℝ) + 1) ^ 2 + h := sq_add_pos_of_gt_neg_one hh n
    exact div_nonneg (by positivity) (Real.rpow_nonneg hd.le μ)
  · set x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by positivity
    have hle : c * x ^ 2 ≤ x ^ 2 + h := min_mul_sq_le_sq_add n
    have hcx : 0 < c * x ^ 2 := by positivity
    have hrpow_le : (c * x ^ 2) ^ μ ≤ (x ^ 2 + h) ^ μ :=
      Real.rpow_le_rpow hcx.le hle (by linarith)
    have hcx_eq : (c * x ^ 2) ^ μ = c ^ μ * x ^ (2 * μ) := by
      rw [Real.mul_rpow hc.le (sq_nonneg x), ← Real.rpow_two, ← Real.rpow_mul hx.le]
    have hx_div : x / x ^ (2 * μ) = 1 / x ^ (2 * μ - 1) := by
      have hsub : 1 - 2 * μ = -(2 * μ - 1) := by ring
      calc
        x / x ^ (2 * μ) = x ^ (1 : ℝ) / x ^ (2 * μ) := by rw [Real.rpow_one]
        _ = x ^ (1 - 2 * μ) := (Real.rpow_sub hx 1 (2 * μ)).symm
        _ = x ^ (-(2 * μ - 1)) := by rw [hsub]
        _ = 1 / x ^ (2 * μ - 1) := by rw [Real.rpow_neg hx.le, one_div]
    calc
      x / (x ^ 2 + h) ^ μ ≤ x / (c * x ^ 2) ^ μ :=
        div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hcx μ) hrpow_le
      _ = x / (c ^ μ * x ^ (2 * μ)) := by rw [hcx_eq]
      _ = (c ^ μ)⁻¹ * (x / x ^ (2 * μ)) := by ring
      _ = (c ^ μ)⁻¹ * (1 / x ^ (2 * μ - 1)) := by rw [hx_div]

/-- For `μ > 1` and `h > -1`, the shifted partial sums of the generalized Mathieu series converge
to `generalizedMathieuSeries μ h`. -/
theorem hasSum_generalizedMathieuSeries {μ h : ℝ} (hμ : 1 < μ) (hh : -1 < h) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ μ)
      (generalizedMathieuSeries μ h) :=
  (summable_generalizedMathieuSeries_term hμ hh).hasSum

/-- For `h > -1` and arbitrary real `μ`, `generalizedMathieuSeries μ h` is nonnegative. -/
theorem generalizedMathieuSeries_nonneg {h : ℝ} (μ : ℝ) (hh : -1 < h) :
    0 ≤ generalizedMathieuSeries μ h := by
  refine tsum_nonneg fun n ↦ ?_
  have hd : 0 < ((n : ℝ) + 1) ^ 2 + h := sq_add_pos_of_gt_neg_one hh n
  exact div_nonneg (by positivity) (Real.rpow_nonneg hd.le μ)

/-- For `μ > 1` and `h > -1`, the generalized Mathieu series is strictly positive. -/
theorem generalizedMathieuSeries_pos {μ h : ℝ} (hμ : 1 < μ) (hh : -1 < h) :
    0 < generalizedMathieuSeries μ h := by
  refine (summable_generalizedMathieuSeries_term hμ hh).tsum_pos (fun n ↦ ?_) 0 ?_
  · have hd : 0 < ((n : ℝ) + 1) ^ 2 + h := sq_add_pos_of_gt_neg_one hh n
    exact div_nonneg (by positivity) (Real.rpow_nonneg hd.le μ)
  · have hd0 : 0 < (((0 : ℕ) : ℝ) + 1) ^ 2 + h := sq_add_pos_of_gt_neg_one hh 0
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hd0 μ)

/-- For `μ > 1`, `generalizedMathieuSeries μ` is strictly decreasing on $(-1, \infty)$. -/
theorem strictAntiOn_generalizedMathieuSeries {μ : ℝ} (hμ : 1 < μ) :
    StrictAntiOn (generalizedMathieuSeries μ) (Set.Ioi (-1 : ℝ)) := by
  intro h₁ hh₁ h₂ hh₂ hh
  rw [Set.mem_Ioi] at hh₁ hh₂
  have hμ_pos : 0 < μ := by linarith
  have hlt : ∀ n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h₂) ^ μ <
      ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h₁) ^ μ := by
    intro n
    have hd₁ : 0 < ((n : ℝ) + 1) ^ 2 + h₁ := sq_add_pos_of_gt_neg_one hh₁ n
    have hd_lt : ((n : ℝ) + 1) ^ 2 + h₁ < ((n : ℝ) + 1) ^ 2 + h₂ := by linarith
    have hrpow_lt : (((n : ℝ) + 1) ^ 2 + h₁) ^ μ < (((n : ℝ) + 1) ^ 2 + h₂) ^ μ :=
      Real.rpow_lt_rpow hd₁.le hd_lt hμ_pos
    exact div_lt_div_of_pos_left (by positivity) (Real.rpow_pos_of_pos hd₁ μ) hrpow_lt
  exact Summable.tsum_lt_tsum (fun n ↦ (hlt n).le) (hlt 0)
    (summable_generalizedMathieuSeries_term hμ hh₂)
    (summable_generalizedMathieuSeries_term hμ hh₁)

/-- At `h = 0`, the generalized Mathieu series with exponent `μ > 1` evaluates to
`(riemannZeta ((2 * μ - 1 : ℝ) : ℂ)).re`. -/
theorem generalizedMathieuSeries_zero {μ : ℝ} (hμ : 1 < μ) :
    generalizedMathieuSeries μ 0 = (riemannZeta ((2 * μ - 1 : ℝ) : ℂ)).re := by
  rw [generalizedMathieuSeries_def]
  have hterm : ∀ n : ℕ,
      ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + 0) ^ μ = 1 / ((n : ℝ) + 1) ^ (2 * μ - 1) := by
    intro n
    set x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by positivity
    have hsub : 1 - 2 * μ = -(2 * μ - 1) := by ring
    rw [add_zero, ← Real.rpow_two, ← Real.rpow_mul hx.le]
    calc
      x / x ^ (2 * μ) = x ^ (1 : ℝ) / x ^ (2 * μ) := by rw [Real.rpow_one]
      _ = x ^ (1 - 2 * μ) := (Real.rpow_sub hx 1 (2 * μ)).symm
      _ = x ^ (-(2 * μ - 1)) := by rw [hsub]
      _ = 1 / x ^ (2 * μ - 1) := by rw [Real.rpow_neg hx.le, one_div]
  simp_rw [hterm]
  have hs : 1 < (((2 * μ - 1 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    linarith
  have hzeta : riemannZeta ((2 * μ - 1 : ℝ) : ℂ) =
      ↑(∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ (2 * μ - 1))) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hn]
    push_cast
    rfl
  rw [hzeta, Complex.ofReal_re]

/-! ### Alternating Mathieu series -/

/-- The alternating Mathieu series
$S(h) = \sum_{n=0}^{\infty} (-1)^n \frac{n + 1}{((n + 1)^2 + h)^2}
= \sum_{m=1}^{\infty} (-1)^{m-1} \frac{m}{(m^2 + h)^2}$. -/
noncomputable def alternatingMathieuSeries (h : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2)

/-- Definitional unfolding of `alternatingMathieuSeries` as a shifted alternating series over
`ℕ`. -/
theorem alternatingMathieuSeries_def (h : ℝ) :
    alternatingMathieuSeries h =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) :=
  rfl

/-- Representation of `alternatingMathieuSeries h` as an unshifted series over `ℕ`, since the
`n = 0` summand vanishes identically. -/
theorem alternatingMathieuSeries_eq_tsum_nat (h : ℝ) :
    alternatingMathieuSeries h =
      ∑' n : ℕ, (-1 : ℝ) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2) := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hsucc : alternatingMathieuSeries h = ∑' n : ℕ, f (n + 1) := by
    simp [alternatingMathieuSeries_def, f]
  rw [hsucc, ← tsum_pnat_eq_tsum_succ (f := f), tsum_pnat_eq_tsum_of_eq_zero hf0]

/-- For every `h > -1`, the general term of the alternating Mathieu series is summable over `ℕ`. -/
theorem summable_alternatingMathieuSeries_term {h : ℝ} (hh : -1 < h) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2)) :=
  (summable_mathieuSeries_term hh).alternating

/-- For `h > -1`, the shifted partial sums of the alternating Mathieu series converge to
`alternatingMathieuSeries h`. -/
theorem hasSum_alternatingMathieuSeries {h : ℝ} (hh : -1 < h) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2))
      (alternatingMathieuSeries h) :=
  (summable_alternatingMathieuSeries_term hh).hasSum

/-- For every `h > -1`, the alternating Mathieu series is bounded in absolute value by Mathieu's
series: `|alternatingMathieuSeries h| ≤ mathieuSeries h`. -/
theorem abs_alternatingMathieuSeries_le_mathieuSeries {h : ℝ} (hh : -1 < h) :
    |alternatingMathieuSeries h| ≤ mathieuSeries h := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2
  have hnorm : ∀ n : ℕ, ‖(-1 : ℝ) ^ n * a n‖ = a n := by
    intro n
    have ha_nonneg : 0 ≤ a n := by positivity
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg ha_nonneg]
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n * a n‖) := by
    simp_rw [hnorm]
    exact summable_mathieuSeries_term hh
  calc
    |alternatingMathieuSeries h| = ‖∑' n : ℕ, (-1 : ℝ) ^ n * a n‖ := by
      rw [← Real.norm_eq_abs, alternatingMathieuSeries_def]
    _ ≤ ∑' n : ℕ, ‖(-1 : ℝ) ^ n * a n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = mathieuSeries h := by
      simp_rw [hnorm]
      rfl

/-- At `h = 0`, the alternating Mathieu series reduces to the Dirichlet eta value
`3 / 4 * (riemannZeta 3).re`. -/
theorem alternatingMathieuSeries_zero :
    alternatingMathieuSeries 0 = 3 / 4 * (riemannZeta 3).re := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + (0 : ℝ)) ^ 2
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * a n
  have ha : Summable a := summable_mathieuSeries_term neg_one_lt_zero
  have hinj_even : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
  have hinj_odd : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    (add_left_injective 1).comp hinj_even
  have ha_even : Summable (fun k : ℕ ↦ a (2 * k)) := ha.comp_injective hinj_even
  have ha_odd : Summable (fun k : ℕ ↦ a (2 * k + 1)) := ha.comp_injective hinj_odd
  have hf_even_eq : (fun k : ℕ ↦ f (2 * k)) = fun k : ℕ ↦ a (2 * k) := by
    ext k
    simp [f, pow_mul]
  have hf_odd_eq : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦ -a (2 * k + 1) := by
    ext k
    simp [f, pow_add, pow_mul]
  have hf_even : Summable (fun k : ℕ ↦ f (2 * k)) := hf_even_eq ▸ ha_even
  have hf_odd : Summable (fun k : ℕ ↦ f (2 * k + 1)) := hf_odd_eq ▸ ha_odd.neg
  have hsum_a : (∑' k : ℕ, a (2 * k)) + ∑' k : ℕ, a (2 * k + 1) = mathieuSeries 0 :=
    tsum_even_add_odd ha_even ha_odd
  have hsum_f : (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) = alternatingMathieuSeries 0 :=
    tsum_even_add_odd hf_even hf_odd
  rw [hf_even_eq, hf_odd_eq, tsum_neg] at hsum_f
  have hodd_scale : ∀ k : ℕ, a (2 * k + 1) = (1 / 8 : ℝ) * a k := by
    intro k
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by
      push_cast
      ring
    dsimp only [a]
    rw [hcast]
    have hd : ((k : ℝ) + 1) ^ 2 + 0 ≠ 0 := by positivity
    field_simp [hd]
    ring
  have htsum_odd : ∑' k : ℕ, a (2 * k + 1) = (1 / 8 : ℝ) * mathieuSeries 0 := by
    simp_rw [hodd_scale]
    rw [tsum_mul_left]
    rfl
  linarith [mathieuSeries_zero]

/-! ### Bernoulli quotient and its first derivative -/

/-- The Bernoulli generating quotient $x / (e^x - 1)$ appearing in Zmorovitch's integral
representation of Mathieu's series. Under real division by zero its value at `x = 0` is `0`, while
its analytic limit as $x \to 0$ is `1`. -/
noncomputable def bernoulliQuotient (x : ℝ) : ℝ :=
  x / (Real.exp x - 1)

/-- Definitional unfolding of `bernoulliQuotient`. -/
theorem bernoulliQuotient_def (x : ℝ) :
    bernoulliQuotient x = x / (Real.exp x - 1) :=
  rfl

/-- At `x = 0`, `bernoulliQuotient 0` evaluates to `0` under real division by zero. -/
@[simp, grind =]
theorem bernoulliQuotient_zero : bernoulliQuotient 0 = 0 := by
  simp [bernoulliQuotient_def]

/-- First derivative $f(x) = (x / (e^x - 1))'$ of `bernoulliQuotient`. -/
noncomputable def bernoulliQuotientDeriv (x : ℝ) : ℝ :=
  deriv bernoulliQuotient x

/-- Definitional unfolding of `bernoulliQuotientDeriv` as `deriv bernoulliQuotient x`. -/
theorem bernoulliQuotientDeriv_def (x : ℝ) :
    bernoulliQuotientDeriv x = deriv bernoulliQuotient x :=
  rfl

end Papers.arxiv_2109_13919
