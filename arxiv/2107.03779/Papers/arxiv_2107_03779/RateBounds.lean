module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytical Rate Estimates for the Regularized Quasi-Monotone Method

This module proves elementary midpoint inequalities and telescoping partial-sum bounds for inverse
square-root and harmonic sums:

1. **Square-root rate**: for every $k \in \mathbb{N}$,
   $$\frac{1}{2(k+1)} \sum_{l=0}^{k} \frac{1}{\sqrt{l + 1}}
     \le \frac{1}{k+1}\left(\sqrt{k + \tfrac{3}{2}} - \sqrt{\tfrac{1}{2}}\right)
     \le \frac{1}{\sqrt{k + 1}}.$$
   We establish the elementary per-term midpoint upper bound
   $$\frac{1}{\sqrt{l + 1}} \le 2\left(\sqrt{l + \tfrac{3}{2}} -
     \sqrt{l + \tfrac{1}{2}}\right)$$
   (the convexity midpoint inequality for $\tau \mapsto (\tau + 1)^{-1/2}$ on
   $[l - \frac{1}{2}, l + \frac{1}{2}]$), sum it telescopically, and prove
   $\sqrt{k + 3/2} - \sqrt{1/2} \le \sqrt{k + 1}$.
2. **Logarithmic rate**: for every $k \in \mathbb{N}$,
   $$\frac{1}{2(k+1)} \sum_{l=0}^{k} \frac{1}{l + 1}
     \le \frac{\ln(2k + 3)}{2(k + 1)}
     \le \frac{\ln(2k + 3)}{k + 1}.$$
   Here $\frac{1}{l + 1} \le \ln(l + \frac{3}{2}) - \ln(l + \frac{1}{2})$ telescopes to
   $\ln(k + \frac{3}{2}) - \ln(\frac{1}{2}) = \ln(2k + 3) > 0$, so dividing by $2(k+1)$ yields both
   $\frac{\ln(2k+3)}{2(k+1)}$ and the weaker bound $\frac{\ln(2k+3)}{k+1}$.

## Main declarations

* `Papers.arxiv_2107_03779.inv_sqrt_le_two_mul_sqrt_sub_real`: real midpoint bound
  $x^{-1/2} \le 2(\sqrt{x + 1/2} - \sqrt{x - 1/2})$ for $x > 1/2$.
* `Papers.arxiv_2107_03779.inv_sqrt_le_two_mul_sqrt_sub`: per-term midpoint bound
  $(l + 1)^{-1/2} \le 2 (\sqrt{l + 3/2} - \sqrt{l + 1/2})$.
* `Papers.arxiv_2107_03779.sum_inv_sqrt_le_two_mul_sqrt_sub`: telescoping sum bound
  $\sum_{l=0}^{k} (l + 1)^{-1/2} \le 2 (\sqrt{k + 3/2} - \sqrt{1/2})$.
* `Papers.arxiv_2107_03779.sqrt_add_three_halves_sub_le`: $\sqrt{k + 3/2} - \sqrt{1/2} \le \sqrt{k
  + 1}$.
* `Papers.arxiv_2107_03779.half_div_sum_inv_sqrt_le`:
  $\frac{1}{2(k+1)} \sum_{l=0}^k \frac{1}{\sqrt{l + 1}} \le \frac{1}{\sqrt{k + 1}}$.
* `Papers.arxiv_2107_03779.inv_le_log_sub_real`: real midpoint bound
  $x^{-1} \le \ln(x + 1/2) - \ln(x - 1/2)$ for $x > 1/2$.
* `Papers.arxiv_2107_03779.inv_succ_le_log_sub`: per-term midpoint bound
  $(l + 1)^{-1} \le \ln(l + 3/2) - \ln(l + 1/2)$.
* `Papers.arxiv_2107_03779.sum_inv_succ_le_log_two_mul_add_three`:
  $\sum_{l=0}^k \frac{1}{l + 1} \le \ln(2k + 3)$.
* `Papers.arxiv_2107_03779.log_two_mul_add_three_pos`: positivity $\ln(2k + 3) > 0$.
* `Papers.arxiv_2107_03779.half_div_sum_inv_succ_le_half_log` and
  `Papers.arxiv_2107_03779.half_div_sum_inv_succ_le_log`: averaged harmonic sum bounds
  $\frac{\ln(2k+3)}{2(k+1)}$ and $\frac{\ln(2k+3)}{k+1}$.
* `Papers.arxiv_2107_03779.cpar1Weights`, `Papers.arxiv_2107_03779.cpar1Gamma`,
  `Papers.arxiv_2107_03779.cpar2Weights`, `Papers.arxiv_2107_03779.cpar2Gamma`: canonical
  step-weight and
  prox-parameter schedules.

## Source correspondence

Corresponds to `rqm1.tex` (arXiv:2107.03779v1, Section 3):
* `\label{eq:cpar1}` and proof of Corollary 1:
  `cpar1Weights`, `cpar1Gamma`, `cpar1Weights_pos`, `cpar1Gamma_pos`, `cpar1Gamma_mono`,
  `inv_sqrt_le_two_mul_sqrt_sub_real`, `inv_sqrt_le_two_mul_sqrt_sub`,
  `sum_inv_sqrt_le_two_mul_sqrt_sub`, `sqrt_add_three_halves_sub_le`,
  `half_div_sum_inv_sqrt_le`.
* `\label{eq:cpar2}` and proof of Corollary 2:
  `cpar2Weights`, `cpar2Gamma`, `cpar2Weights_pos`, `cpar2Gamma_pos`, `cpar2Gamma_mono`,
  `inv_le_log_sub_real`, `inv_succ_le_log_sub`, `sum_inv_succ_le_log_two_mul_add_three`,
  `log_two_mul_add_three_pos`, `half_div_sum_inv_succ_le_half_log`,
  `half_div_sum_inv_succ_le_log`.

## Formalization Notes

None (the factor of $1/2$ dropped in the last line of the proof of Corollary 2 leaves the stated
inequality in Corollary 2 valid and even strictly stronger with $G^2 / (2\sigma)$; both forms are
provided).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2107_03779

/-! ### 1. Square-root sum bounds -/

section SqrtRate

/-- Per-term midpoint bound: for any $x > \frac{1}{2}$,
$$\frac{1}{\sqrt{x}} \le 2 \left(\sqrt{x + \tfrac{1}{2}} - \sqrt{x - \tfrac{1}{2}}\right).$$
Proof: rationalizing the difference gives $\frac{2}{\sqrt{x + 1/2} + \sqrt{x - 1/2}}$, and
$(\sqrt{x + 1/2} + \sqrt{x - 1/2})^2 = 2x + 2\sqrt{x^2 - 1/4} \le 4x = (2\sqrt{x})^2$. -/
theorem inv_sqrt_le_two_mul_sqrt_sub_real {x : ℝ} (hx : (1 / 2 : ℝ) < x) :
    (Real.sqrt x)⁻¹ ≤ 2 * (Real.sqrt (x + 1 / 2) - Real.sqrt (x - 1 / 2)) := by
  have hx0 : 0 < x := by linarith
  have hplus : 0 < x + 1 / 2 := by linarith
  have hminus : 0 < x - 1 / 2 := by linarith
  have hsum_pos : 0 < Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2) := by positivity
  have hdiff_mul : (Real.sqrt (x + 1 / 2) - Real.sqrt (x - 1 / 2)) *
      (Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2)) = 1 := by
    nlinarith [Real.sq_sqrt hplus.le, Real.sq_sqrt hminus.le]
  have hprod : Real.sqrt (x + 1 / 2) * Real.sqrt (x - 1 / 2) ≤ x := by
    rw [← Real.sqrt_mul hplus.le]
    have hsq_le : (x + 1 / 2) * (x - 1 / 2) ≤ x ^ 2 := by nlinarith
    calc Real.sqrt ((x + 1 / 2) * (x - 1 / 2))
        ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = x := Real.sqrt_sq hx0.le
  have hsum_le : Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2) ≤ 2 * Real.sqrt x := by
    have hsq : (Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2)) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by
      have h1 : (Real.sqrt (x + 1 / 2)) ^ 2 = x + 1 / 2 := Real.sq_sqrt hplus.le
      have h2 : (Real.sqrt (x - 1 / 2)) ^ 2 = x - 1 / 2 := Real.sq_sqrt hminus.le
      have h3 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
      nlinarith
    nlinarith [Real.sqrt_nonneg x]
  have hinv : (Real.sqrt x)⁻¹ ≤ 2 / (Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hx0) hsum_pos]
    linarith
  have hrat : 2 * (Real.sqrt (x + 1 / 2) - Real.sqrt (x - 1 / 2)) =
      2 / (Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2)) := by
    rw [eq_div_iff hsum_pos.ne']
    linarith
  linarith

/-- Per-term midpoint bound at natural-number index $l \in \mathbb{N}$:
$$\frac{1}{\sqrt{l + 1}} \le
  2\left(\sqrt{l + \tfrac{3}{2}} - \sqrt{l + \tfrac{1}{2}}\right).$$ -/
theorem inv_sqrt_le_two_mul_sqrt_sub (l : ℕ) :
    (Real.sqrt ((l : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((l : ℝ) + 3 / 2) - Real.sqrt ((l : ℝ) + 1 / 2)) := by
  have hx : (1 / 2 : ℝ) < (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have h := inv_sqrt_le_two_mul_sqrt_sub_real hx
  have h1 : ((l : ℝ) + 1) + 1 / 2 = (l : ℝ) + 3 / 2 := by ring
  have h2 : ((l : ℝ) + 1) - 1 / 2 = (l : ℝ) + 1 / 2 := by ring
  rwa [h1, h2] at h

/-- Telescoping upper bound on the partial sum of inverse square roots: for every
$k \in \mathbb{N}$,
$$\sum_{l=0}^{k} \frac{1}{\sqrt{l + 1}} \le
  2\left(\sqrt{k + \tfrac{3}{2}} - \sqrt{\tfrac{1}{2}}\right).$$ -/
theorem sum_inv_sqrt_le_two_mul_sqrt_sub (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((k : ℝ) + 3 / 2) - Real.sqrt (1 / 2)) := by
  let f : ℕ → ℝ := fun n ↦ 2 * Real.sqrt ((n : ℝ) + 1 / 2)
  have hstep : ∀ l ∈ Finset.range (k + 1),
      (Real.sqrt ((l : ℝ) + 1))⁻¹ ≤ f (l + 1) - f l := fun l _ ↦ by
    have h := inv_sqrt_le_two_mul_sqrt_sub l
    have hcast : (((l + 1 : ℕ) : ℝ) + 1 / 2) = (l : ℝ) + 3 / 2 := by push_cast; ring
    simp only [f, hcast]
    linarith
  calc ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹
      ≤ ∑ l ∈ Finset.range (k + 1), (f (l + 1) - f l) := Finset.sum_le_sum hstep
    _ = f (k + 1) - f 0 := Finset.sum_range_sub f (k + 1)
    _ = 2 * (Real.sqrt ((k : ℝ) + 3 / 2) - Real.sqrt (1 / 2)) := by
        simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
        have hcast : (k : ℝ) + 1 + 1 / 2 = (k : ℝ) + 3 / 2 := by ring
        rw [hcast]
        ring

/-- For every $k \in \mathbb{N}$,
$\sqrt{k + \tfrac{3}{2}} - \sqrt{\tfrac{1}{2}} \le \sqrt{k + 1}$. -/
theorem sqrt_add_three_halves_sub_le (k : ℕ) :
    Real.sqrt ((k : ℝ) + 3 / 2) - Real.sqrt (1 / 2) ≤ Real.sqrt ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (0 : ℝ) ≤ (k : ℝ) + 3 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hprod : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) * Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_mul hhalf]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2) * ((k : ℝ) + 1) := by nlinarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq hhalf).symm
      _ ≤ Real.sqrt ((1 / 2) * ((k : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
  have hsq_le : (Real.sqrt ((k : ℝ) + 3 / 2)) ^ 2 ≤
      (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (1 / 2)) ^ 2 := by
    rw [Real.sq_sqrt h1]
    have hs1 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt h2
    have hs2 : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt hhalf
    nlinarith
  have hsum_nn : 0 ≤ Real.sqrt ((k : ℝ) + 1) + Real.sqrt (1 / 2) := by positivity
  have hle : Real.sqrt ((k : ℝ) + 3 / 2) ≤ Real.sqrt ((k : ℝ) + 1) + Real.sqrt (1 / 2) := by
    nlinarith [Real.sqrt_nonneg ((k : ℝ) + 3 / 2)]
  linarith

/-- Averaged inverse square-root sum bound: for every $k \in \mathbb{N}$,
$$\frac{1}{2(k+1)} \sum_{l=0}^{k} \frac{1}{\sqrt{l + 1}} \le \frac{1}{\sqrt{k + 1}}.$$ -/
theorem half_div_sum_inv_sqrt_le (k : ℕ) :
    (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹ ≤
      1 / Real.sqrt ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum := sum_inv_sqrt_le_two_mul_sqrt_sub k
  have hsub := sqrt_add_three_halves_sub_le k
  have hcomb : ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹ ≤
      2 * Real.sqrt ((k : ℝ) + 1) := by linarith
  calc (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹
      ≤ (1 / (2 * ((k : ℝ) + 1))) * (2 * Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = 1 / Real.sqrt ((k : ℝ) + 1) := by
        have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
          Real.mul_self_sqrt hk1.le
        have hpos : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
        field_simp [hk1.ne', hpos]
        linarith

end SqrtRate

/-! ### 2. Logarithmic sum bounds -/

section LogRate

/-- Per-term midpoint bound: for any $x > \frac{1}{2}$,
$$\frac{1}{x} \le \ln\left(x + \tfrac{1}{2}\right) - \ln\left(x - \tfrac{1}{2}\right).$$
Proof: with $t = \frac{1}{2x} \in (0, 1)$, the RHS equals
$\ln\left(\frac{1 + t}{1 - t}\right) = \ln(1 + t) - \ln(1 - t)$, and the elementary derivative
bound on $h(t) = \ln(1 + t) - \ln(1 - t) - 2t$ gives $h'(t) = \frac{2 t^2}{1 - t^2} \ge 0$ on
$[0, 1)$, so $h(t) \ge h(0) = 0$. -/
theorem inv_le_log_sub_real {x : ℝ} (hx : (1 / 2 : ℝ) < x) :
    x⁻¹ ≤ Real.log (x + 1 / 2) - Real.log (x - 1 / 2) := by
  have hx0 : 0 < x := by linarith
  have hplus : 0 < x + 1 / 2 := by linarith
  have hminus : 0 < x - 1 / 2 := by linarith
  set t : ℝ := 1 / (2 * x)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [show t = 1 / (2 * x) from rfl, div_lt_one (by linarith)]
    linarith
  let h : ℝ → ℝ := fun u ↦ Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt h (1 / (1 + u) + 1 / (1 - u) - 2) u := fun u hu ↦ by
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h2u : 1 - u ≠ 0 := by linarith [hu.2, ht1]
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 / (1 + u)) u := by
      have hc : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 u := by
        simpa using (hasDerivAt_id u).const_add (1 : ℝ)
      simpa [one_div] using hc.log h1u
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 - r)) (-(1 / (1 - u))) u := by
      have hc : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hlog2 := hc.log h2u
      convert hlog2 using 1
      ring
    have hd3 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    have hu' := interior_subset hu
    have h1u : 0 < 1 + u := by linarith [hu'.1]
    have h2u : 0 < 1 - u := by linarith [hu'.2, ht1]
    have hiden : 1 / (1 + u) + 1 / (1 - u) - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
      field_simp [h1u.ne', h2u.ne']
      ring
    rw [hiden]
    positivity
  have hge : h 0 ≤ h t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hh0 : h 0 = 0 := by simp [h]
  have hlog_eq : Real.log (x + 1 / 2) - Real.log (x - 1 / 2) =
      Real.log (1 + t) - Real.log (1 - t) := by
    rw [← Real.log_div hplus.ne' hminus.ne',
      ← Real.log_div (by linarith : 1 + t ≠ 0) (by linarith : 1 - t ≠ 0)]
    congr 1
    simp only [t]
    field_simp [hx0.ne', hminus.ne']
  have h2t : 2 * t = x⁻¹ := by
    simp only [t]
    field_simp [hx0.ne']
  rw [hlog_eq, ← h2t]
  linarith [hh0 ▸ hge]

/-- Per-term logarithmic midpoint bound at natural-number index $l \in \mathbb{N}$:
$$\frac{1}{l + 1} \le
  \ln\left(l + \tfrac{3}{2}\right) - \ln\left(l + \tfrac{1}{2}\right).$$ -/
theorem inv_succ_le_log_sub (l : ℕ) :
    ((l : ℝ) + 1)⁻¹ ≤ Real.log ((l : ℝ) + 3 / 2) - Real.log ((l : ℝ) + 1 / 2) := by
  have hx : (1 / 2 : ℝ) < (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have h := inv_le_log_sub_real hx
  have h1 : ((l : ℝ) + 1) + 1 / 2 = (l : ℝ) + 3 / 2 := by ring
  have h2 : ((l : ℝ) + 1) - 1 / 2 = (l : ℝ) + 1 / 2 := by ring
  rwa [h1, h2] at h

/-- Telescoping logarithmic upper bound on the harmonic sum: for every $k \in \mathbb{N}$,
$$\sum_{l=0}^{k} \frac{1}{l + 1} \le \ln(2k + 3).$$ -/
theorem sum_inv_succ_le_log_two_mul_add_three (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹ ≤ Real.log (2 * (k : ℝ) + 3) := by
  let f : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 1 / 2)
  have hstep : ∀ l ∈ Finset.range (k + 1),
      ((l : ℝ) + 1)⁻¹ ≤ f (l + 1) - f l := fun l _ ↦ by
    have h := inv_succ_le_log_sub l
    have hcast : (((l + 1 : ℕ) : ℝ) + 1 / 2) = (l : ℝ) + 3 / 2 := by push_cast; ring
    simpa only [f, hcast] using h
  have htele : ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹ ≤
      Real.log ((k : ℝ) + 3 / 2) - Real.log (1 / 2) := by
    calc ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹
        ≤ ∑ l ∈ Finset.range (k + 1), (f (l + 1) - f l) := Finset.sum_le_sum hstep
      _ = f (k + 1) - f 0 := Finset.sum_range_sub f (k + 1)
      _ = Real.log ((k : ℝ) + 3 / 2) - Real.log (1 / 2) := by
          simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
          have hcast : (k : ℝ) + 1 + 1 / 2 = (k : ℝ) + 3 / 2 := by ring
          rw [hcast]
  have hlog : Real.log ((k : ℝ) + 3 / 2) - Real.log (1 / 2) = Real.log (2 * (k : ℝ) + 3) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring
  linarith

/-- Positivity of $\ln(2k + 3)$ for every $k \in \mathbb{N}$. -/
theorem log_two_mul_add_three_pos (k : ℕ) : 0 < Real.log (2 * (k : ℝ) + 3) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Sharp averaged harmonic sum bound: for every $k \in \mathbb{N}$,
$$\frac{1}{2(k+1)} \sum_{l=0}^{k} \frac{1}{l + 1} \le \frac{\ln(2k + 3)}{2(k + 1)}.$$ -/
theorem half_div_sum_inv_succ_le_half_log (k : ℕ) :
    (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹ ≤
      Real.log (2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1)) := by
  have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  calc (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹
      ≤ (1 / (2 * ((k : ℝ) + 1))) * Real.log (2 * (k : ℝ) + 3) :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_le_log_two_mul_add_three k) (by positivity)
    _ = Real.log (2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1)) := by ring

/-- Averaged harmonic sum bound: for every $k \in \mathbb{N}$,
$$\frac{1}{2(k+1)} \sum_{l=0}^{k} \frac{1}{l + 1} \le \frac{\ln(2k + 3)}{k + 1}.$$ -/
theorem half_div_sum_inv_succ_le_log (k : ℕ) :
    (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹ ≤
      Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1) := by
  have hlog_pos := log_two_mul_add_three_pos k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹
      ≤ Real.log (2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1)) :=
        half_div_sum_inv_succ_le_half_log k
    _ ≤ Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hk1]
        nlinarith

end LogRate

/-! ### 3. Canonical control-parameter schedules -/

section ControlSchedules

/-- First control-parameter weight schedule $a_k = 1$. -/
def cpar1Weights : ℕ → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `Papers.arxiv_2107_03779.cpar1Weights`. -/
theorem cpar1Weights_def : cpar1Weights = fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem cpar1Weights_apply (k : ℕ) : cpar1Weights k = 1 := rfl

/-- Strict positivity of `cpar1Weights`. -/
theorem cpar1Weights_pos (k : ℕ) : 0 < cpar1Weights k := zero_lt_one

/-- First prox-parameter schedule $\gamma_k = \sqrt{k + 1}$. -/
def cpar1Gamma (k : ℕ) : ℝ := Real.sqrt ((k : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.cpar1Gamma`. -/
theorem cpar1Gamma_def (k : ℕ) : cpar1Gamma k = Real.sqrt ((k : ℝ) + 1) := rfl

/-- Strict positivity of `cpar1Gamma`. -/
theorem cpar1Gamma_pos (k : ℕ) : 0 < cpar1Gamma k :=
  Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)

/-- Monotonicity of `cpar1Gamma`. -/
theorem cpar1Gamma_mono (k : ℕ) : cpar1Gamma k ≤ cpar1Gamma (k + 1) := by
  simp only [cpar1Gamma_def, Nat.cast_add, Nat.cast_one]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Second control-parameter weight schedule $a_k = 1$. -/
def cpar2Weights : ℕ → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `Papers.arxiv_2107_03779.cpar2Weights`. -/
theorem cpar2Weights_def : cpar2Weights = fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem cpar2Weights_apply (k : ℕ) : cpar2Weights k = 1 := rfl

/-- Strict positivity of `cpar2Weights`. -/
theorem cpar2Weights_pos (k : ℕ) : 0 < cpar2Weights k := zero_lt_one

/-- Second prox-parameter schedule $\gamma_k = \ln(2k + 3)$. -/
def cpar2Gamma (k : ℕ) : ℝ := Real.log (2 * (k : ℝ) + 3)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.cpar2Gamma`. -/
theorem cpar2Gamma_def (k : ℕ) : cpar2Gamma k = Real.log (2 * (k : ℝ) + 3) := rfl

/-- Strict positivity of `cpar2Gamma`. -/
theorem cpar2Gamma_pos (k : ℕ) : 0 < cpar2Gamma k :=
  log_two_mul_add_three_pos k

/-- Monotonicity of `cpar2Gamma`. -/
theorem cpar2Gamma_mono (k : ℕ) : cpar2Gamma k ≤ cpar2Gamma (k + 1) := by
  simp only [cpar2Gamma_def, Nat.cast_add, Nat.cast_one]
  exact Real.log_le_log (by positivity) (by linarith)

end ControlSchedules

end Papers.arxiv_2107_03779
