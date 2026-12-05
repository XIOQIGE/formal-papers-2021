module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalBinomial
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Mittag-Leffler Power-Series Cauchy Product and Binomial Comparison Bridges

Power-series identities and term-by-term comparison lemmas under standard Lean axioms for the
introductory reductions of Stefan Gerhold and Thomas Simon, *A converse to the neo-classical
inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`), connecting
homogeneous fractional binomial sum bounds to sub- and super-multiplicativity of
$x \mapsto E_\alpha(x^\alpha)$:

1. **Power-series evaluation of $E_\alpha(x^\alpha)$ and $E_\alpha((x + y)^\alpha)$**: rewrites
   the power series $\sum_{k=0}^\infty \frac{(x^\alpha)^k}{\Gamma(\alpha k + 1)}$ into fractional
   powers $\frac{x^{\alpha k}}{\Gamma(\alpha k + 1)}$ for $x \ge 0$ and $\alpha > 0$.
2. **Cauchy-product series identity for $E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$**: factors
   $\frac{1}{\Gamma(\alpha k + 1)} \binom{\alpha k}{\alpha j} =
   \frac{1}{\Gamma(\alpha j + 1)\,\Gamma(\alpha(k - j) + 1)}$ and applies the Cauchy product for
   absolutely convergent series to evaluate
   $\sum_{k=0}^\infty \frac{1}{\Gamma(\alpha k + 1)} \sum_{j=0}^k \binom{\alpha k}{\alpha j}
   x^{\alpha j} y^{\alpha(k - j)} = E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$.
3. **Termwise power-series comparison bridges**: deduces non-strict and strict Mittag-Leffler
   inequalities ($\alpha\,E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$,
   $E_\alpha((x + y)^\alpha) \le E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$, and
   $E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$, together with their
   strict counterparts) from termwise fractional binomial bounds.

## Main declarations

* `hasSum_mittagLefflerOne_rpow`, `summable_mittagLefflerOne_rpow`,
  `tsum_mittagLefflerOne_rpow`, `hasSum_mittagLefflerOne_rpow_term`,
  `summable_mittagLefflerOne_rpow_term`, `tsum_mittagLefflerOne_rpow_term`: power-series
  expansions of $E_\alpha(x^\alpha)$ and $E_\alpha((x + y)^\alpha)$.
* `one_div_gamma_mul_sum_gammaChoose_eq`, `hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul`,
  `summable_gammaChoose_div_gamma_mittagLefflerOne_mul`,
  `tsum_gammaChoose_div_gamma_eq_mittagLefflerOne_mul`: Gamma-factorization and Cauchy-product
  representation of $E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$.
* `mittagLefflerOne_mul_le_add_rpow_of_binom_le`,
  `mittagLefflerOne_mul_lt_add_rpow_of_binom_le`: lower Mittag-Leffler bound
  $\alpha\,E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$ (and strict `<`
  for $0 < \alpha < 1$) from the neo-classical binomial inequality.
* `mittagLefflerOne_add_rpow_le_mul_of_binom_ge`,
  `mittagLefflerOne_add_rpow_lt_mul_of_binom_ge_of_gt`,
  `mittagLefflerOne_add_rpow_lt_mul_of_binom_gt`: upper Mittag-Leffler bounds
  $E_\alpha((x + y)^\alpha) \le E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$ and strict `<` from
  converse fractional binomial lower bounds.
* `mittagLefflerOne_mul_le_add_rpow_of_binom_le_one_lt`,
  `mittagLefflerOne_mul_lt_add_rpow_of_binom_le_of_lt`,
  `mittagLefflerOne_mul_lt_add_rpow_of_binom_lt`: lower Mittag-Leffler bounds
  $E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$ and strict `<` from
  fractional binomial upper bounds.

## Source correspondence

In `mittag-leffler06.tex` (§1):
* `\eqref{eq:nc to ml}` (`L106-124`): `hasSum_mittagLefflerOne_rpow_term`,
  `one_div_gamma_mul_sum_gammaChoose_eq`, `hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul`,
  `tsum_gammaChoose_div_gamma_eq_mittagLefflerOne_mul`,
  `mittagLefflerOne_mul_le_add_rpow_of_binom_le`,
  `mittagLefflerOne_mul_lt_add_rpow_of_binom_le`.
* Reduction of `\label{thm:ml}` (`\eqref{eq:ML1}`, `\eqref{eq:ML2}`) to `\label{thm:cnc}`
  (`\eqref{eq:cnc1 xy}`, `\eqref{eq:cnc2 xy}`, `L138-154`):
  `mittagLefflerOne_add_rpow_le_mul_of_binom_ge`,
  `mittagLefflerOne_add_rpow_lt_mul_of_binom_gt`,
  `mittagLefflerOne_mul_le_add_rpow_of_binom_le_one_lt`,
  `mittagLefflerOne_mul_lt_add_rpow_of_binom_lt`.
-/

public section

namespace Papers.arxiv_2111_02747

/-! ### Power-Series Expansion of $E_\alpha(x^\alpha)$ and $E_\alpha((x + y)^\alpha)$ -/

/-- For $\alpha > 0$ and $x \ge 0$, the series
$\sum_{k=0}^\infty \frac{x^{\alpha k}}{\Gamma(\alpha k + 1)}$ converges to $E_\alpha(x^\alpha)$. -/
theorem hasSum_mittagLefflerOne_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1))
      (Real.mittagLefflerOne α (x ^ α)) := by
  rw [Real.mittagLefflerOne_def]
  have hpow : (fun k : ℕ ↦ x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) =
      fun k : ℕ ↦ (x ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1) := by
    ext k
    rw [Real.rpow_mul hx, Real.rpow_natCast]
  rw [hpow]
  exact Real.hasSum_mittagLeffler hα 1 (x ^ α)

/-- Summability of $k \mapsto x^{\alpha k} / \Gamma(\alpha k + 1)$ for $\alpha > 0$ and
$x \ge 0$. -/
theorem summable_mittagLefflerOne_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) :=
  (hasSum_mittagLefflerOne_rpow hα hx).summable

/-- Evaluation $\sum_{k=0}^\infty \frac{x^{\alpha k}}{\Gamma(\alpha k + 1)} = E_\alpha(x^\alpha)$
for $\alpha > 0$ and $x \ge 0$. -/
theorem tsum_mittagLefflerOne_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) =
      Real.mittagLefflerOne α (x ^ α) :=
  (hasSum_mittagLefflerOne_rpow hα hx).tsum_eq

/-- For $\alpha > 0$ and $x, y \ge 0$, the series
$\sum_{k=0}^\infty \frac{(x + y)^{\alpha k}}{\Gamma(\alpha k + 1)}$ converges to
$E_\alpha((x + y)^\alpha)$. -/
theorem hasSum_mittagLefflerOne_rpow_term {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum (fun k : ℕ ↦ (x + y) ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1))
      (Real.mittagLefflerOne α ((x + y) ^ α)) :=
  hasSum_mittagLefflerOne_rpow hα (add_nonneg hx hy)

/-- Summability of $k \mapsto (x + y)^{\alpha k} / \Gamma(\alpha k + 1)$ for $\alpha > 0$ and
$x, y \ge 0$. -/
theorem summable_mittagLefflerOne_rpow_term {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable (fun k : ℕ ↦ (x + y) ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) :=
  (hasSum_mittagLefflerOne_rpow_term hα hx hy).summable

/-- Evaluation $\sum_{k=0}^\infty \frac{(x + y)^{\alpha k}}{\Gamma(\alpha k + 1)} =
E_\alpha((x + y)^\alpha)$ for $\alpha > 0$ and $x, y \ge 0$. -/
theorem tsum_mittagLefflerOne_rpow_term {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑' k : ℕ, (x + y) ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) =
      Real.mittagLefflerOne α ((x + y) ^ α) :=
  (hasSum_mittagLefflerOne_rpow_term hα hx hy).tsum_eq

/-! ### Cauchy-Product Identity for $E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$ -/

/-- Gamma-factorization of the $k$-th homogeneous fractional binomial sum: for $\alpha \ge 0$,
dividing $\sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)}$ by
$\Gamma(\alpha k + 1)$ yields the $k$-th Cauchy-product coefficient of the Mittag-Leffler series
of $x^\alpha$ and $y^\alpha$. -/
theorem one_div_gamma_mul_sum_gammaChoose_eq {α : ℝ} (hα : 0 ≤ α) (x y : ℝ) (k : ℕ) :
    (1 / Real.Gamma (α * (k : ℝ) + 1)) *
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) =
    ∑ j ∈ Finset.range (k + 1),
      (x ^ (α * (j : ℝ)) / Real.Gamma (α * (j : ℝ) + 1)) *
        (y ^ (α * ((k - j : ℕ) : ℝ)) / Real.Gamma (α * ((k - j : ℕ) : ℝ) + 1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hak : -1 < α * (k : ℝ) := by
    have hk0 : 0 ≤ α * (k : ℝ) := mul_nonneg hα (Nat.cast_nonneg k)
    linarith
  have hsub : α * (k : ℝ) - α * (j : ℝ) = α * ((k - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]
    ring
  have hdiv := Real.gammaChoose_div_gamma hak (α * (j : ℝ))
  rw [hsub] at hdiv
  calc
    (1 / Real.Gamma (α * (k : ℝ) + 1)) *
        (Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)))
      = (Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) *
          (x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))) := by ring
    _ = (1 / (Real.Gamma (α * (j : ℝ) + 1) * Real.Gamma (α * ((k - j : ℕ) : ℝ) + 1))) *
          (x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))) := by rw [hdiv]
    _ = (x ^ (α * (j : ℝ)) / Real.Gamma (α * (j : ℝ) + 1)) *
          (y ^ (α * ((k - j : ℕ) : ℝ)) / Real.Gamma (α * ((k - j : ℕ) : ℝ) + 1)) := by ring

private lemma summable_norm_mittagLefflerOne_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ ‖x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)‖) := by
  have hnn : (fun k : ℕ ↦ ‖x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)‖) =
      fun k : ℕ ↦ x ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1) := by
    ext k
    refine Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx _) ?_)
    exact (Real.Gamma_pos_of_pos (by positivity)).le
  rw [hnn]
  exact summable_mittagLefflerOne_rpow hα hx

/-- Cauchy-product `HasSum` identity: for $\alpha > 0$ and $x, y \ge 0$, the series of
Gamma-normalized homogeneous fractional binomial sums converges to
$E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$. -/
theorem hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum
      (fun k : ℕ ↦ (1 / Real.Gamma (α * (k : ℝ) + 1)) *
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)))
      (Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α)) := by
  have hfx := summable_norm_mittagLefflerOne_rpow hα hx
  have hfy := summable_norm_mittagLefflerOne_rpow hα hy
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hfx hfy
  rw [tsum_mittagLefflerOne_rpow hα hx, tsum_mittagLefflerOne_rpow hα hy] at hcauchy
  refine hcauchy.congr_fun fun k ↦ ?_
  exact one_div_gamma_mul_sum_gammaChoose_eq hα.le x y k

/-- Summability of the Gamma-normalized homogeneous fractional binomial series for $\alpha > 0$
and $x, y \ge 0$. -/
theorem summable_gammaChoose_div_gamma_mittagLefflerOne_mul {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable
      (fun k : ℕ ↦ (1 / Real.Gamma (α * (k : ℝ) + 1)) *
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))) :=
  (hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy).summable

/-- Cauchy-product `tsum` identity: for $\alpha > 0$ and $x, y \ge 0$,
$\sum_{k=0}^\infty \frac{1}{\Gamma(\alpha k + 1)} \sum_{j=0}^k \binom{\alpha k}{\alpha j}
x^{\alpha j} y^{\alpha(k - j)} = E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$. -/
theorem tsum_gammaChoose_div_gamma_eq_mittagLefflerOne_mul {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑' k : ℕ, (1 / Real.Gamma (α * (k : ℝ) + 1)) *
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))) =
      Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) :=
  (hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy).tsum_eq

/-! ### Termwise Power-Series Comparison Bridges -/

private lemma gamma_pos_mul_natCast {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 < Real.Gamma (α * (k : ℝ) + 1) := by
  have hk : 0 ≤ α * (k : ℝ) := mul_nonneg hα (Nat.cast_nonneg k)
  exact Real.Gamma_pos_of_pos (by linarith)

private lemma mul_one_div_gamma_le_div_gamma {α c s b : ℝ} (hα : 0 ≤ α) (k : ℕ) (h : c * s ≤ b) :
    c * ((1 / Real.Gamma (α * (k : ℝ) + 1)) * s) ≤ b / Real.Gamma (α * (k : ℝ) + 1) := by
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := gamma_pos_mul_natCast hα k
  calc
    c * ((1 / Real.Gamma (α * (k : ℝ) + 1)) * s)
      = (c * s) / Real.Gamma (α * (k : ℝ) + 1) := by ring
    _ ≤ b / Real.Gamma (α * (k : ℝ) + 1) := div_le_div_of_nonneg_right h hG.le

private lemma one_div_gamma_mul_le_div_gamma {α s b : ℝ} (hα : 0 ≤ α) (k : ℕ) (h : s ≤ b) :
    (1 / Real.Gamma (α * (k : ℝ) + 1)) * s ≤ b / Real.Gamma (α * (k : ℝ) + 1) := by
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := gamma_pos_mul_natCast hα k
  calc
    (1 / Real.Gamma (α * (k : ℝ) + 1)) * s = s / Real.Gamma (α * (k : ℝ) + 1) := by ring
    _ ≤ b / Real.Gamma (α * (k : ℝ) + 1) := div_le_div_of_nonneg_right h hG.le

private lemma one_div_gamma_mul_lt_div_gamma {α s b : ℝ} (hα : 0 ≤ α) (k : ℕ) (h : s < b) :
    (1 / Real.Gamma (α * (k : ℝ) + 1)) * s < b / Real.Gamma (α * (k : ℝ) + 1) := by
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := gamma_pos_mul_natCast hα k
  calc
    (1 / Real.Gamma (α * (k : ℝ) + 1)) * s = s / Real.Gamma (α * (k : ℝ) + 1) := by ring
    _ < b / Real.Gamma (α * (k : ℝ) + 1) := div_lt_div_of_pos_right h hG

private lemma div_gamma_le_one_div_gamma_mul {α a s : ℝ} (hα : 0 ≤ α) (k : ℕ) (h : a ≤ s) :
    a / Real.Gamma (α * (k : ℝ) + 1) ≤ (1 / Real.Gamma (α * (k : ℝ) + 1)) * s := by
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := gamma_pos_mul_natCast hα k
  calc
    a / Real.Gamma (α * (k : ℝ) + 1) ≤ s / Real.Gamma (α * (k : ℝ) + 1) :=
      div_le_div_of_nonneg_right h hG.le
    _ = (1 / Real.Gamma (α * (k : ℝ) + 1)) * s := by ring

private lemma div_gamma_lt_one_div_gamma_mul {α a s : ℝ} (hα : 0 ≤ α) (k : ℕ) (h : a < s) :
    a / Real.Gamma (α * (k : ℝ) + 1) < (1 / Real.Gamma (α * (k : ℝ) + 1)) * s := by
  have hG : 0 < Real.Gamma (α * (k : ℝ) + 1) := gamma_pos_mul_natCast hα k
  calc
    a / Real.Gamma (α * (k : ℝ) + 1) < s / Real.Gamma (α * (k : ℝ) + 1) :=
      div_lt_div_of_pos_right h hG
    _ = (1 / Real.Gamma (α * (k : ℝ) + 1)) * s := by ring

/-- Termwise comparison bridge for the neo-classical Mittag-Leffler lower bound: if $\alpha > 0$,
$x, y \ge 0$, and $\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)}
\le (x + y)^{\alpha k}$ for all $k \in \mathbb{N}$, then
$\alpha\,E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$. -/
theorem mittagLefflerOne_mul_le_add_rpow_of_binom_le {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ,
      α * ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) ≤
        (x + y) ^ (α * (k : ℝ))) :
    α * Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) ≤
      Real.mittagLefflerOne α ((x + y) ^ α) := by
  have h1 := (hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy).mul_left α
  have h2 := hasSum_mittagLefflerOne_rpow_term hα hx hy
  rw [mul_assoc]
  exact hasSum_le (fun k ↦ mul_one_div_gamma_le_div_gamma hα.le k (hbinom k)) h1 h2

/-- Strict termwise comparison bridge for the neo-classical Mittag-Leffler lower bound: if
$0 < \alpha < 1$, $x, y \ge 0$, and $\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j}
y^{\alpha(k - j)} \le (x + y)^{\alpha k}$ for all $k \ge 1$, then
$\alpha\,E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) < E_\alpha((x + y)^\alpha)$ (since the $k = 0$
terms compare strictly as $\alpha < 1$). -/
theorem mittagLefflerOne_mul_lt_add_rpow_of_binom_le {α x y : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      α * ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) ≤
        (x + y) ^ (α * (k : ℝ))) :
    α * Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) <
      Real.mittagLefflerOne α ((x + y) ^ α) := by
  have h1 := (hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy).mul_left α
  have h2 := hasSum_mittagLefflerOne_rpow_term hα hx hy
  rw [mul_assoc, ← h1.tsum_eq, ← h2.tsum_eq]
  refine Summable.tsum_lt_tsum (i := 0) (fun k ↦ ?_) (by simp [hα1]) h1.summable h2.summable
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hα1.le]
  · exact mul_one_div_gamma_le_div_gamma hα.le k (hbinom k (Nat.one_le_iff_ne_zero.mpr hk0))

/-- Termwise comparison bridge for sub-multiplicativity of $x \mapsto E_\alpha(x^\alpha)$: if
$\alpha > 0$, $x, y \ge 0$, and $(x + y)^{\alpha k} \le \sum_{j=0}^k \binom{\alpha k}{\alpha j}
x^{\alpha j} y^{\alpha(k - j)}$ for all $k \ge 1$, then
$E_\alpha((x + y)^\alpha) \le E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$. -/
theorem mittagLefflerOne_add_rpow_le_mul_of_binom_ge {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      (x + y) ^ (α * (k : ℝ)) ≤
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))) :
    Real.mittagLefflerOne α ((x + y) ^ α) ≤
      Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) := by
  have h1 := hasSum_mittagLefflerOne_rpow_term hα hx hy
  have h2 := hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy
  refine hasSum_le (fun k ↦ ?_) h1 h2
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact div_gamma_le_one_div_gamma_mul hα.le k (hbinom k (Nat.one_le_iff_ne_zero.mpr hk0))

/-- Strict termwise comparison bridge for sub-multiplicativity of $x \mapsto E_\alpha(x^\alpha)$
from non-strict bounds for all $k \ge 1$ and strictness at one index $k_0$: if $\alpha > 0$,
$x, y \ge 0$, $(x + y)^{\alpha k} \le \sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j}
y^{\alpha(k - j)}$ for all $k \ge 1$, and strict inequality holds at some $k_0 \in \mathbb{N}$,
then $E_\alpha((x + y)^\alpha) < E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$. -/
theorem mittagLefflerOne_add_rpow_lt_mul_of_binom_ge_of_gt {α x y : ℝ} {k₀ : ℕ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      (x + y) ^ (α * (k : ℝ)) ≤
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)))
    (hstrict :
      (x + y) ^ (α * (k₀ : ℝ)) <
        ∑ j ∈ Finset.range (k₀ + 1),
          Real.gammaChoose (α * (k₀ : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k₀ - j : ℕ) : ℝ))) :
    Real.mittagLefflerOne α ((x + y) ^ α) <
      Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) := by
  have h1 := hasSum_mittagLefflerOne_rpow_term hα hx hy
  have h2 := hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine Summable.tsum_lt_tsum (i := k₀) (fun k ↦ ?_)
    (div_gamma_lt_one_div_gamma_mul hα.le k₀ hstrict) h1.summable h2.summable
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact div_gamma_le_one_div_gamma_mul hα.le k (hbinom k (Nat.one_le_iff_ne_zero.mpr hk0))

/-- Strict termwise comparison bridge for sub-multiplicativity of $x \mapsto E_\alpha(x^\alpha)$:
if $\alpha > 0$, $x, y \ge 0$, and $(x + y)^{\alpha k} < \sum_{j=0}^k \binom{\alpha k}{\alpha j}
x^{\alpha j} y^{\alpha(k - j)}$ for all $k \ge 1$, then
$E_\alpha((x + y)^\alpha) < E_\alpha(x^\alpha)\,E_\alpha(y^\alpha)$. -/
theorem mittagLefflerOne_add_rpow_lt_mul_of_binom_gt {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      (x + y) ^ (α * (k : ℝ)) <
        ∑ j ∈ Finset.range (k + 1),
          Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
            x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ))) :
    Real.mittagLefflerOne α ((x + y) ^ α) <
      Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) :=
  mittagLefflerOne_add_rpow_lt_mul_of_binom_ge_of_gt (k₀ := 1) hα hx hy
    (fun k hk ↦ (hbinom k hk).le) (hbinom 1 le_rfl)

/-- Termwise comparison bridge for super-multiplicativity of $x \mapsto E_\alpha(x^\alpha)$: if
$\alpha > 0$, $x, y \ge 0$, and $\sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j}
y^{\alpha(k - j)} \le (x + y)^{\alpha k}$ for all $k \ge 1$, then
$E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$. -/
theorem mittagLefflerOne_mul_le_add_rpow_of_binom_le_one_lt {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) ≤
        (x + y) ^ (α * (k : ℝ))) :
    Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) ≤
      Real.mittagLefflerOne α ((x + y) ^ α) := by
  have h1 := hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy
  have h2 := hasSum_mittagLefflerOne_rpow_term hα hx hy
  refine hasSum_le (fun k ↦ ?_) h1 h2
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact one_div_gamma_mul_le_div_gamma hα.le k (hbinom k (Nat.one_le_iff_ne_zero.mpr hk0))

/-- Strict termwise comparison bridge for super-multiplicativity of $x \mapsto E_\alpha(x^\alpha)$
from non-strict bounds for all $k \ge 1$ and strictness at one index $k_0$: if $\alpha > 0$,
$x, y \ge 0$, $\sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)} \le
(x + y)^{\alpha k}$ for all $k \ge 1$, and strict inequality holds at some $k_0 \in \mathbb{N}$,
then $E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) < E_\alpha((x + y)^\alpha)$. -/
theorem mittagLefflerOne_mul_lt_add_rpow_of_binom_le_of_lt {α x y : ℝ} {k₀ : ℕ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) ≤
        (x + y) ^ (α * (k : ℝ)))
    (hstrict :
      ∑ j ∈ Finset.range (k₀ + 1),
        Real.gammaChoose (α * (k₀ : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k₀ - j : ℕ) : ℝ)) <
        (x + y) ^ (α * (k₀ : ℝ))) :
    Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) <
      Real.mittagLefflerOne α ((x + y) ^ α) := by
  have h1 := hasSum_gammaChoose_div_gamma_mittagLefflerOne_mul hα hx hy
  have h2 := hasSum_mittagLefflerOne_rpow_term hα hx hy
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine Summable.tsum_lt_tsum (i := k₀) (fun k ↦ ?_)
    (one_div_gamma_mul_lt_div_gamma hα.le k₀ hstrict) h1.summable h2.summable
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact one_div_gamma_mul_le_div_gamma hα.le k (hbinom k (Nat.one_le_iff_ne_zero.mpr hk0))

/-- Strict termwise comparison bridge for super-multiplicativity of $x \mapsto E_\alpha(x^\alpha)$:
if $\alpha > 0$, $x, y \ge 0$, and $\sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j}
y^{\alpha(k - j)} < (x + y)^{\alpha k}$ for all $k \ge 1$, then
$E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) < E_\alpha((x + y)^\alpha)$. -/
theorem mittagLefflerOne_mul_lt_add_rpow_of_binom_lt {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbinom : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1),
        Real.gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) *
          x ^ (α * (j : ℝ)) * y ^ (α * ((k - j : ℕ) : ℝ)) <
        (x + y) ^ (α * (k : ℝ))) :
    Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) <
      Real.mittagLefflerOne α ((x + y) ^ α) :=
  mittagLefflerOne_mul_lt_add_rpow_of_binom_le_of_lt (k₀ := 1) hα hx hy
    (fun k hk ↦ (hbinom k hk).le) (hbinom 1 le_rfl)

end Papers.arxiv_2111_02747
