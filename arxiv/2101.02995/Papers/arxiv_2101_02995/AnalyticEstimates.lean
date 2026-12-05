module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Estimates, Matching Avoidance, and Composition Sums

Analytic and enumerative estimates used in the probabilistic blow-up construction for
`arXiv:2101.02995v1` (`01_05_21.tex`), organized into four parts:

1. **Binomial and falling-factorial ratios**: exact conversion from $\binom{a-x}{b-x}/\binom{a}{b}$
   to $(b)_x/(a)_x$, the elementary upper bound $(b)_x/(a)_x \le (b/a)^x$, and the quantitative
   exponential expansion with explicit $O(x^3/b^2 + x/b)$ error.
2. **Cycle-ratio series and parameter selection**: the entire series
   $f_\ell(x) = \sum_{i=0}^\infty x^{i\ell}/(i!)^\ell$ (`cycleRatioSeries`), continuity,
   positivity, growth to $+\infty$, bounds $2 \le f_\ell(1) \le 2 + 1/(2^\ell - 1)$, and
   existence of parameters $(p, \ell)$ with $\ell \ge 2$, $0 < p < 1$, and $f_\ell(1/p) = 1/r$
   for any $0 < r < 1/2$.
3. **Matching-avoidance enumeration and asymptotics**: the inclusion-exclusion count $h(a, b)$
   (`avoidMatchingCount`), exact permutation and bijection counting identities,
   nonnegativity, factorial upper bound, monotonicity in $b$, elementary factorial tail bounds, and
   the asymptotic estimate $h(a, b) = (1 + O(a^{-4/5})) a! / e$ for $a - a^{1/10} \le b \le a$.
4. **Multinomial composition sums**: the composition set $S_b$ (`compSet`) of $\ell$-tuples
   summing to $b$ and the inverse-factorial sum identity $\sum_{v \in S_b} \prod_c (v_c!)^{-1} =
   \ell^b / b!$.

## Main declarations

- `choose_sub_div_choose_eq_descFactorial_div`, `descFactorial_div_le_pow_div`,
  `choose_sub_div_choose_le_pow_div`, `descFactorial_div_eq_mul_exp`,
  `choose_sub_div_choose_eq_mul_exp`.
- `cycleRatioSeries`, `cycleRatioSeries_def`,
  `summable_cycleRatioSeries_term`, `continuous_cycleRatioSeries`,
  `sum_range_le_cycleRatioSeries`, `one_le_cycleRatioSeries`,
  `cycleRatioSeries_pos`, `tendsto_cycleRatioSeries_atTop`,
  `two_le_cycleRatioSeries_one`, `cycleRatioSeries_one_le`,
  `exists_params_cycleRatioSeries_eq`.
- `avoidMatchingCount`, `avoidMatchingCount_def`,
  `avoidMatchingCount_zero`, `avoidMatchingCount_eq_factorial_mul_sum`,
  `card_perm_avoid_eq_avoidMatchingCount`,
  `card_equiv_avoid_eq_avoidMatchingCount`, `avoidMatchingCount_nonneg`,
  `avoidMatchingCount_le_factorial`, `avoidMatchingCount_anti`,
  `pow_div_factorial_le_exp_mul_pow`, `inv_factorial_le_two_div_pow`,
  `avoidMatchingCount_asymp`.
- `compSet`, `compSet_def`, `mem_compSet_iff`,
  `sum_compSet_inv_prod_factorial`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`):
  - `\label{fact:edgeprob}`: `choose_sub_div_choose_eq_descFactorial_div`,
    `descFactorial_div_le_pow_div`, `choose_sub_div_choose_le_pow_div`,
    `descFactorial_div_eq_mul_exp`, `choose_sub_div_choose_eq_mul_exp`.
  - `\label{eqn:deff}` and parameter choice: `cycleRatioSeries`,
    `cycleRatioSeries_def`, `summable_cycleRatioSeries_term`,
    `continuous_cycleRatioSeries`, `cycleRatioSeries_pos`,
    `tendsto_cycleRatioSeries_atTop`, `two_le_cycleRatioSeries_one`,
    `cycleRatioSeries_one_le`, `exists_params_cycleRatioSeries_eq`.
  - `\label{fact:hest}` and matching-avoidance function: `avoidMatchingCount`,
    `avoidMatchingCount_def`, `card_perm_avoid_eq_avoidMatchingCount`,
    `card_equiv_avoid_eq_avoidMatchingCount`, `avoidMatchingCount_nonneg`,
    `avoidMatchingCount_le_factorial`, `avoidMatchingCount_anti`,
    `pow_div_factorial_le_exp_mul_pow`, `inv_factorial_le_two_div_pow`,
    `avoidMatchingCount_asymp`.
  - Composition set $S_b$ and multinomial formula: `compSet`, `compSet_def`,
    `mem_compSet_iff`, `sum_compSet_inv_prod_factorial`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

/-! ### Binomial and Falling-Factorial Ratios -/

private lemma sum_range_cast_eq (x : ℕ) :
    ∑ i ∈ Finset.range x, (i : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  induction x with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_le (x : ℕ) :
    ∑ i ∈ Finset.range x, (i : ℝ) ^ 2 ≤ (x : ℝ) ^ 3 := by
  calc
    ∑ i ∈ Finset.range x, (i : ℝ) ^ 2 ≤ ∑ _i ∈ Finset.range x, (x : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : (i : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
      gcongr
    _ = (x : ℝ) ^ 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t - t ^ 2 ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t := by
  have hpos : 0 < 1 - t := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  have hexp : 1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2 ≤ Real.exp (t + t ^ 2) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have hpoly : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    have hrem : 0 ≤ 1 - t - t ^ 2 - t ^ 3 := by nlinarith
    nlinarith [sq_nonneg t, show (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) - 1 =
      t ^ 2 / 2 * (1 - t - t ^ 2 - t ^ 3) by ring]
  have hprod : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp hpos.le)
  have hexp_le : Real.exp (-t - t ^ 2) ≤ 1 - t := by
    calc
      Real.exp (-t - t ^ 2) = 1 * Real.exp (-t - t ^ 2) := (one_mul _).symm
      _ ≤ (1 - t) * Real.exp (t + t ^ 2) * Real.exp (-t - t ^ 2) :=
          mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ = 1 - t := by
          rw [mul_assoc, ← Real.exp_add, show t + t ^ 2 + (-t - t ^ 2) = 0 by ring,
            Real.exp_zero, mul_one]
  exact (Real.le_log_iff_exp_le hpos).mpr hexp_le

/-- Converts the ratio of binomial coefficients $\binom{a-x}{b-x}/\binom{a}{b}$ into the ratio of
descending factorials $(b)_x/(a)_x$ whenever $x \le b \le a$. -/
theorem choose_sub_div_choose_eq_descFactorial_div {a b x : ℕ}
    (hxb : x ≤ b) (hba : b ≤ a) :
    (((a - x).choose (b - x) : ℝ) / (a.choose b : ℝ)) =
      (b.descFactorial x : ℝ) / (a.descFactorial x : ℝ) := by
  have hxa : x ≤ a := hxb.trans hba
  have hpos_ch : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hba
  have hpos_df : (0 : ℝ) < (a.descFactorial x : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hxa
  rw [div_eq_div_iff hpos_ch.ne' hpos_df.ne']
  have hch_ax : (a - x).choose (b - x) * (b - x).factorial * (a - b).factorial =
      (a - x).factorial := by
    simpa [show a - x - (b - x) = a - b by omega] using
      Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hba x)
  have hpos_mul : 0 < (b - x).factorial * (a - b).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact_mod_cast Nat.eq_of_mul_eq_mul_right hpos_mul (calc
    (a - x).choose (b - x) * a.descFactorial x * ((b - x).factorial * (a - b).factorial)
        = (a - x).choose (b - x) * (b - x).factorial * (a - b).factorial *
            a.descFactorial x := by ring
    _ = (a - x).factorial * a.descFactorial x := by rw [hch_ax]
    _ = a.factorial := Nat.factorial_mul_descFactorial hxa
    _ = a.choose b * b.factorial * (a - b).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hba).symm
    _ = a.choose b * ((b - x).factorial * b.descFactorial x) * (a - b).factorial := by
        rw [Nat.factorial_mul_descFactorial hxb]
    _ = b.descFactorial x * a.choose b * ((b - x).factorial * (a - b).factorial) := by ring)

/-- Upper bound $(b)_x / (a)_x \le (b/a)^x$ for descending factorials with $b \le a$ and
$0 < a$. -/
theorem descFactorial_div_le_pow_div {a b x : ℕ} (hba : b ≤ a) (ha : 0 < a) :
    (b.descFactorial x : ℝ) / (a.descFactorial x : ℝ) ≤ ((b : ℝ) / a) ^ x := by
  rcases le_or_gt x b with hxb | hbx
  · have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [← Finset.prod_div_distrib,
      show ((b : ℝ) / a) ^ x = ∏ _i ∈ Finset.range x, ((b : ℝ) / a) by
        rw [Finset.prod_const, Finset.card_range]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun i hi ↦ ?_)
    have hi_lt : i < x := Finset.mem_range.mp hi
    have hai_lt : i < a := lt_of_lt_of_le hi_lt (hxb.trans hba)
    rw [Nat.cast_sub (hi_lt.le.trans hxb), Nat.cast_sub hai_lt.le]
    have hden_pos : (0 : ℝ) < (a : ℝ) - i := by
      have : (i : ℝ) < (a : ℝ) := by exact_mod_cast hai_lt
      linarith
    rw [div_le_div_iff₀ hden_pos ha_pos]
    have hba_real : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · rw [Nat.descFactorial_of_lt hbx, Nat.cast_zero, zero_div]
    positivity

/-- Upper bound $\binom{a-x}{b-x}/\binom{a}{b} \le (b/a)^x$ whenever $x \le b \le a$ and
$0 < a$. -/
theorem choose_sub_div_choose_le_pow_div {a b x : ℕ}
    (hxb : x ≤ b) (hba : b ≤ a) (ha : 0 < a) :
    (((a - x).choose (b - x) : ℝ) / (a.choose b : ℝ)) ≤ ((b : ℝ) / a) ^ x := by
  rw [choose_sub_div_choose_eq_descFactorial_div hxb hba]
  exact descFactorial_div_le_pow_div hba ha

/-- Quantitative exponential expansion
$(b)_x / (a)_x = (b/a)^x \exp(\frac{x^2}{2}(\frac{1}{a} - \frac{1}{b}) + E)$ with
$|E| \le 2x^3 / b^2 + x / b$ for $0 < b \le a$ and $2x \le b$. -/
theorem descFactorial_div_eq_mul_exp {a b x : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hxb : 2 * x ≤ b) :
    ∃ E : ℝ,
      |E| ≤ 2 * (x : ℝ) ^ 3 / (b : ℝ) ^ 2 + (x : ℝ) / (b : ℝ) ∧
      (b.descFactorial x : ℝ) / (a.descFactorial x : ℝ) =
        ((b : ℝ) / a) ^ x *
          Real.exp ((x : ℝ) ^ 2 / 2 * (1 / (a : ℝ) - 1 / (b : ℝ)) + E) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hba_real : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  let δ : ℕ → ℝ := fun i ↦
    Real.log (1 - (i : ℝ) / b) - Real.log (1 - (i : ℝ) / a) -
      (i : ℝ) * (1 / (a : ℝ) - 1 / (b : ℝ))
  let S : ℝ := ∑ i ∈ Finset.range x, (Real.log (1 - (i : ℝ) / b) - Real.log (1 - (i : ℝ) / a))
  let E : ℝ := S - (x : ℝ) ^ 2 / 2 * (1 / (a : ℝ) - 1 / (b : ℝ))
  have hi_bounds : ∀ i ∈ Finset.range x,
      0 ≤ (i : ℝ) / b ∧ (i : ℝ) / b ≤ 1 / 2 ∧
      0 ≤ (i : ℝ) / a ∧ (i : ℝ) / a ≤ 1 / 2 := by
    intro i hi
    have hi_lt : i < x := Finset.mem_range.mp hi
    have h2i_b : 2 * (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ b)
    have h2i_a : 2 * (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ a)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hb_pos.le,
      (div_le_div_iff₀ hb_pos zero_lt_two).mpr (by linarith),
      div_nonneg (Nat.cast_nonneg _) ha_pos.le,
      (div_le_div_iff₀ ha_pos zero_lt_two).mpr (by linarith)⟩
  have hprod_eq : (b.descFactorial x : ℝ) / (a.descFactorial x : ℝ) =
      ((b : ℝ) / a) ^ x * Real.exp S := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [← Finset.prod_div_distrib, Real.exp_sum]
    have hterm : ∀ i ∈ Finset.range x,
        ((b - i : ℕ) : ℝ) / ((a - i : ℕ) : ℝ) =
          ((b : ℝ) / a) * Real.exp (Real.log (1 - (i : ℝ) / b) - Real.log (1 - (i : ℝ) / a)) := by
      intro i hi
      have hi_lt : i < x := Finset.mem_range.mp hi
      obtain ⟨_, hib, _, hia⟩ := hi_bounds i hi
      rw [Nat.cast_sub (by omega : i ≤ b), Nat.cast_sub (by omega : i ≤ a),
        Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
      field_simp [hb_pos.ne', ha_pos.ne']
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hE_split : E = (∑ i ∈ Finset.range x, δ i) - (x : ℝ) / 2 * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
    have hsum_i : ∑ i ∈ Finset.range x, (i : ℝ) * (1 / (a : ℝ) - 1 / (b : ℝ)) =
        ((x : ℝ) ^ 2 / 2 - (x : ℝ) / 2) * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
      rw [← Finset.sum_mul, sum_range_cast_eq]; ring
    simp only [E, S, δ, Finset.sum_sub_distrib, hsum_i]; ring
  have hδ_bound : ∀ i ∈ Finset.range x, |δ i| ≤ (i : ℝ) ^ 2 / (b : ℝ) ^ 2 := by
    intro i hi
    obtain ⟨hib0, hib1, hia0, hia1⟩ := hi_bounds i hi
    obtain ⟨hlb, hub⟩ := log_one_sub_bounds hib0 hib1
    obtain ⟨hla, hua⟩ := log_one_sub_bounds hia0 hia1
    have hsq_le : ((i : ℝ) / a) ^ 2 ≤ ((i : ℝ) / b) ^ 2 := by gcongr
    have hlin : (i : ℝ) * (1 / (a : ℝ) - 1 / (b : ℝ)) = (i : ℝ) / a - (i : ℝ) / b := by ring
    exact abs_le.mpr
      ⟨by simpa [div_pow] using (by dsimp [δ]; linarith : -(((i : ℝ) / b) ^ 2) ≤ δ i),
        (by dsimp [δ]; linarith : δ i ≤ ((i : ℝ) / a) ^ 2).trans
          (by simpa [div_pow] using hsq_le)⟩
  have hsum_δ : |∑ i ∈ Finset.range x, δ i| ≤ 2 * (x : ℝ) ^ 3 / (b : ℝ) ^ 2 := by
    calc
      |∑ i ∈ Finset.range x, δ i| ≤ ∑ i ∈ Finset.range x, |δ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range x, (i : ℝ) ^ 2 / (b : ℝ) ^ 2 := Finset.sum_le_sum hδ_bound
      _ = (∑ i ∈ Finset.range x, (i : ℝ) ^ 2) / (b : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
      _ ≤ (x : ℝ) ^ 3 / (b : ℝ) ^ 2 := by gcongr; exact sum_range_sq_le x
      _ ≤ 2 * (x : ℝ) ^ 3 / (b : ℝ) ^ 2 := by
          have hnn : 0 ≤ (x : ℝ) ^ 3 / (b : ℝ) ^ 2 := by positivity
          linarith [show 2 * (x : ℝ) ^ 3 / (b : ℝ) ^ 2 = 2 * ((x : ℝ) ^ 3 / (b : ℝ) ^ 2) by ring]
  have hlin_bound : |(x : ℝ) / 2 * (1 / (a : ℝ) - 1 / (b : ℝ))| ≤ (x : ℝ) / (b : ℝ) := by
    have hdiff_nn : 0 ≤ 1 / (b : ℝ) - 1 / (a : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hb_pos hba_real)
    have hnonneg : 0 ≤ (x : ℝ) / 2 * (1 / (b : ℝ) - 1 / (a : ℝ)) :=
      mul_nonneg (by positivity) hdiff_nn
    rw [show (x : ℝ) / 2 * (1 / (a : ℝ) - 1 / (b : ℝ)) =
        -((x : ℝ) / 2 * (1 / (b : ℝ) - 1 / (a : ℝ))) by ring, abs_neg, abs_of_nonneg hnonneg]
    calc
      (x : ℝ) / 2 * (1 / (b : ℝ) - 1 / (a : ℝ)) ≤ (x : ℝ) / 2 * (1 / (b : ℝ)) := by
        gcongr; linarith [show 0 ≤ 1 / (a : ℝ) by positivity]
      _ ≤ (x : ℝ) / (b : ℝ) := by
        have hxb_nn : 0 ≤ (x : ℝ) / (b : ℝ) := by positivity
        linarith [show (x : ℝ) / 2 * (1 / (b : ℝ)) = (1 / 2) * ((x : ℝ) / (b : ℝ)) by ring]
  refine ⟨E, ?_, ?_⟩
  · calc
      |E| = |(∑ i ∈ Finset.range x, δ i) - (x : ℝ) / 2 * (1 / (a : ℝ) - 1 / (b : ℝ))| := by
          rw [hE_split]
      _ ≤ |∑ i ∈ Finset.range x, δ i| + |(x : ℝ) / 2 * (1 / (a : ℝ) - 1 / (b : ℝ))| :=
          abs_sub _ _
      _ ≤ 2 * (x : ℝ) ^ 3 / (b : ℝ) ^ 2 + (x : ℝ) / (b : ℝ) := add_le_add hsum_δ hlin_bound
  · rw [hprod_eq]; congr 2; simp only [E]; ring

/-- Quantitative exponential expansion
$\binom{a-x}{b-x}/\binom{a}{b} = (b/a)^x \exp(\frac{x^2}{2}(\frac{1}{a} - \frac{1}{b}) + E)$ with
$|E| \le 2x^3 / b^2 + x / b$ for $0 < b \le a$ and $2x \le b$. -/
theorem choose_sub_div_choose_eq_mul_exp {a b x : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hxb : 2 * x ≤ b) :
    ∃ E : ℝ,
      |E| ≤ 2 * (x : ℝ) ^ 3 / (b : ℝ) ^ 2 + (x : ℝ) / (b : ℝ) ∧
      (((a - x).choose (b - x) : ℝ) / (a.choose b : ℝ)) =
        ((b : ℝ) / a) ^ x *
          Real.exp ((x : ℝ) ^ 2 / 2 * (1 / (a : ℝ) - 1 / (b : ℝ)) + E) := by
  rw [choose_sub_div_choose_eq_descFactorial_div (by omega) hba]
  exact descFactorial_div_eq_mul_exp hb hba hxb

/-! ### Cycle-Ratio Series and Parameter Selection -/

/-- The series $f_\ell(x) = \sum_{i=0}^\infty x^{i \ell} / (i!)^\ell$. -/
noncomputable def cycleRatioSeries (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, x ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ

/-- Definitional unfolding of `cycleRatioSeries`. -/
theorem cycleRatioSeries_def (ℓ : ℕ) (x : ℝ) :
    cycleRatioSeries ℓ x = ∑' i : ℕ, x ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ :=
  rfl

private lemma cycleRatioSeries_term_norm_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R x : ℝ}
    (hx : |x| ≤ R) (i : ℕ) :
    ‖x ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ‖ ≤ (R ^ ℓ) ^ i / (i.factorial : ℝ) := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hfac_ge : (1 : ℝ) ≤ (i.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos i)
  have hfac_pow : (i.factorial : ℝ) ≤ (i.factorial : ℝ) ^ ℓ := by
    simpa using pow_le_pow_right₀ hfac_ge hℓ
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.factorial)]
  calc
    |x| ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ ≤ R ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ := by gcongr
    _ ≤ R ^ (i * ℓ) / (i.factorial : ℝ) := by gcongr
    _ = (R ^ ℓ) ^ i / (i.factorial : ℝ) := by rw [mul_comm i ℓ, pow_mul]

/-- The defining series for `cycleRatioSeries` is summable everywhere on $\mathbb{R}$
for $\ell \ge 1$. -/
theorem summable_cycleRatioSeries_term {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    Summable (fun i : ℕ ↦ x ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (|x| ^ ℓ))
    (cycleRatioSeries_term_norm_le hℓ le_rfl)

/-- For $\ell \ge 1$, `cycleRatioSeries ℓ` is continuous on $\mathbb{R}$. -/
theorem continuous_cycleRatioSeries {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Continuous (cycleRatioSeries ℓ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := |x₀| + 1
  have hcontOn : ContinuousOn (cycleRatioSeries ℓ) (Set.Icc (-R) R) :=
    continuousOn_tsum (fun i ↦ (by fun_prop : Continuous fun x : ℝ ↦
        x ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ).continuousOn)
      (Real.summable_pow_div_factorial (R ^ ℓ))
      (fun i _ hx ↦ cycleRatioSeries_term_norm_le hℓ (abs_le.mpr hx) i)
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le x₀])
    (by linarith [le_abs_self x₀]))

/-- Every finite partial sum of `cycleRatioSeries ℓ x` is at most the series value
whenever $\ell \ge 1$ and $x \ge 0$. -/
theorem sum_range_le_cycleRatioSeries {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ i ∈ Finset.range N, x ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ ≤ cycleRatioSeries ℓ x := by
  rw [cycleRatioSeries_def]
  exact (summable_cycleRatioSeries_term hℓ x).sum_le_tsum (Finset.range N)
    (fun _ _ ↦ by positivity)

/-- For $\ell \ge 1$ and $x \ge 0$, $1 \le f_\ell(x)$. -/
theorem one_le_cycleRatioSeries {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ cycleRatioSeries ℓ x := by
  simpa using sum_range_le_cycleRatioSeries hℓ hx 1

/-- For $\ell \ge 1$ and $x \ge 0$, $f_\ell(x) > 0$. -/
theorem cycleRatioSeries_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 ≤ x) :
    0 < cycleRatioSeries ℓ x :=
  lt_of_lt_of_le zero_lt_one (one_le_cycleRatioSeries hℓ hx)

/-- For $\ell \ge 1$, $f_\ell(x) \to +\infty$ as $x \to +\infty$. -/
theorem tendsto_cycleRatioSeries_atTop {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (cycleRatioSeries ℓ) Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun x : ℝ ↦ 1 + x ^ ℓ) Filter.atTop Filter.atTop :=
    (tendsto_const_nhds (x := (1 : ℝ))).add_atTop (Filter.tendsto_pow_atTop (by omega))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  have h2 := sum_range_le_cycleRatioSeries hℓ hx 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simpa using h2

/-- For $\ell \ge 1$, $2 \le f_\ell(1)$. -/
theorem two_le_cycleRatioSeries_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 ≤ cycleRatioSeries ℓ 1 := by
  have h2 := sum_range_le_cycleRatioSeries hℓ zero_le_one 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  norm_num at h2
  exact h2

private lemma two_pow_sub_one_le_factorial (i : ℕ) (hi : 2 ≤ i) : 2 ^ (i - 1) ≤ i.factorial := by
  induction i with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hi with h | h
    · have hn : n = 1 := by omega
      subst hn; norm_num [Nat.factorial]
    · rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (ih (by omega))

/-- Upper bound $f_\ell(1) \le 2 + 1/(2^\ell - 1)$ for $\ell \ge 1$. -/
theorem cycleRatioSeries_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cycleRatioSeries ℓ 1 ≤ 2 + 1 / ((2 : ℝ) ^ ℓ - 1) := by
  have hs := summable_cycleRatioSeries_term hℓ 1
  rw [cycleRatioSeries_def, ← hs.sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2, (1 : ℝ) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [Nat.factorial]
  rw [hhead]
  let q : ℝ := 1 / (2 : ℝ) ^ ℓ
  have hq0 : 0 ≤ q := by positivity
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  have hq_sum : Summable (fun j : ℕ ↦ q ^ (j + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q |>.congr (fun j ↦ by simp [pow_succ'])
  have htail_sum : Summable (fun j : ℕ ↦ (1 : ℝ) ^ ((j + 2) * ℓ) / ((j + 2).factorial : ℝ) ^ ℓ) :=
    (summable_nat_add_iff 2).mpr hs
  have hterm_le : ∀ j : ℕ,
      (1 : ℝ) ^ ((j + 2) * ℓ) / ((j + 2).factorial : ℝ) ^ ℓ ≤ q ^ (j + 1) := by
    intro j
    rw [one_pow]
    have hle_nat : (2 : ℝ) ^ (j + 1) ≤ ((j + 2).factorial : ℝ) := by
      exact_mod_cast two_pow_sub_one_le_factorial (j + 2) (by omega)
    have hpow_le : ((2 : ℝ) ^ ℓ) ^ (j + 1) ≤ ((j + 2).factorial : ℝ) ^ ℓ := by
      calc
        ((2 : ℝ) ^ ℓ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1)) ^ ℓ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((j + 2).factorial : ℝ) ^ ℓ := by gcongr
    calc
      1 / ((j + 2).factorial : ℝ) ^ ℓ ≤ 1 / ((2 : ℝ) ^ ℓ) ^ (j + 1) :=
        one_div_le_one_div_of_le (by positivity) hpow_le
      _ = q ^ (j + 1) := by simp [q]
  have hgeo : ∑' j : ℕ, q ^ (j + 1) = 1 / ((2 : ℝ) ^ ℓ - 1) := by
    rw [show (∑' j : ℕ, q ^ (j + 1)) = q * ∑' j : ℕ, q ^ j by simp_rw [pow_succ', tsum_mul_left],
      tsum_geometric_of_lt_one hq0 hq1]
    have hden : (2 : ℝ) ^ ℓ - 1 ≠ 0 := by linarith
    dsimp [q]; field_simp [(by positivity : (2 : ℝ) ^ ℓ ≠ 0), hden]
  linarith [htail_sum.tsum_le_tsum hterm_le hq_sum]

/-- For every target ratio $0 < r < 1/2$, there exist an integer $\ell \ge 2$ and probability
$0 < p < 1$ such that $f_\ell(1/p) = 1/r$. -/
theorem exists_params_cycleRatioSeries_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∃ (ℓ : ℕ) (p : ℝ), 2 ≤ ℓ ∧ 0 < p ∧ p < 1 ∧ cycleRatioSeries ℓ (1 / p) = 1 / r := by
  have hinv_gt : 2 < 1 / r := (lt_div_iff₀ hr0).mpr (by linarith)
  have hε : 0 < 1 / r - 2 := sub_pos.mpr hinv_gt
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 / r - 2))
  let ℓ : ℕ := max 2 (n + 1)
  have hℓ2 : 2 ≤ ℓ := le_max_left 2 (n + 1)
  have hℓ1 : 1 ≤ ℓ := by omega
  have hn_lt_pow : (n : ℝ) + 1 < (2 : ℝ) ^ ℓ := by
    exact_mod_cast lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by omega) (le_max_right 2 (n + 1)))
  have hbound1 : cycleRatioSeries ℓ 1 < 1 / r := by
    have h1 : 1 / (1 / r - 2) < (2 : ℝ) ^ ℓ - 1 := by linarith
    have hpos_den : 0 < (2 : ℝ) ^ ℓ - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((2 : ℝ) ^ ℓ - 1) < 1 / r - 2 :=
      (div_lt_iff₀ hpos_den).mpr (by linarith [(div_lt_iff₀ hε).mp h1])
    linarith [cycleRatioSeries_one_le hℓ1]
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_cycleRatioSeries_atTop hℓ1)) (1 / r)
  let b : ℝ := max 2 M
  have hivt := intermediate_value_Icc (le_trans (by norm_num) (le_max_left 2 M) : 1 ≤ b)
    (continuous_cycleRatioSeries hℓ1).continuousOn
  obtain ⟨x, hxIcc, hx_eq⟩ := hivt ⟨hbound1.le, hM b (le_max_right 2 M)⟩
  have hx1_lt : 1 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · exact False.elim ((lt_irrefl _) (hx_eq ▸ hbound1))
    · exact hlt
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1_lt
  refine ⟨ℓ, 1 / x, hℓ2, div_pos zero_lt_one hx_pos, (div_lt_one hx_pos).mpr hx1_lt, ?_⟩
  simpa [one_div_one_div] using hx_eq

/-! ### Matching-Avoidance Function and Asymptotics -/

/-- The number of perfect matchings of $K_{a,a}$ avoiding a fixed matching of size $b$, given by the
inclusion-exclusion sum $\sum_{w=0}^b (-1)^w \binom{b}{w} (a - w)!$. -/
def avoidMatchingCount (a b : ℕ) : ℝ :=
  ∑ w ∈ Finset.range (b + 1), (-1 : ℝ) ^ w * (b.choose w : ℝ) * ((a - w).factorial : ℝ)

/-- Definitional unfolding of `avoidMatchingCount`. -/
theorem avoidMatchingCount_def (a b : ℕ) :
    avoidMatchingCount a b =
      ∑ w ∈ Finset.range (b + 1), (-1 : ℝ) ^ w * (b.choose w : ℝ) * ((a - w).factorial : ℝ) :=
  rfl

/-- Evaluation of `avoidMatchingCount` at $b = 0$. -/
@[simp]
theorem avoidMatchingCount_zero (a : ℕ) : avoidMatchingCount a 0 = (a.factorial : ℝ) := by
  simp [avoidMatchingCount_def]

/-- Rewriting `avoidMatchingCount a b` as $a! \sum_{w=0}^b \frac{(-1)^w}{w!}
\frac{(b)_w}{(a)_w}$ when $b \le a$. -/
theorem avoidMatchingCount_eq_factorial_mul_sum {a b : ℕ} (hba : b ≤ a) :
    avoidMatchingCount a b =
      (a.factorial : ℝ) *
        ∑ w ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ w / (w.factorial : ℝ) *
            ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) := by
  rw [avoidMatchingCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_a : w ≤ a := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)).trans hba
  have hw_pos : (0 : ℝ) < (w.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w
  have ha_pos : (0 : ℝ) < (a.descFactorial w : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hw_a
  have hreal : (b.choose w : ℝ) * ((a - w).factorial : ℝ) * (w.factorial : ℝ) *
      (a.descFactorial w : ℝ) = (b.descFactorial w : ℝ) * (a.factorial : ℝ) := by
    exact_mod_cast calc
      b.choose w * (a - w).factorial * w.factorial * a.descFactorial w
          = (b.choose w * w.factorial) * ((a - w).factorial * a.descFactorial w) := by ring
      _ = b.descFactorial w * a.factorial := by
          rw [mul_comm (b.choose w) w.factorial, ← Nat.descFactorial_eq_factorial_mul_choose,
            Nat.factorial_mul_descFactorial hw_a]
  rw [mul_assoc ((-1 : ℝ) ^ w), show (b.choose w : ℝ) * ((a - w).factorial : ℝ) =
      (b.descFactorial w : ℝ) * (a.factorial : ℝ) / ((w.factorial : ℝ) * (a.descFactorial w : ℝ))
      from (eq_div_iff (mul_ne_zero hw_pos.ne' ha_pos.ne')).mpr (by linarith)]
  field_simp [hw_pos.ne', ha_pos.ne']

private noncomputable def permFixEquivCompl {α : Type*} [DecidableEq α]
    (T : Finset α) :
    {σ : Equiv.Perm α // ∀ x ∈ T, σ x = x} ≃ Equiv.Perm {y : α // y ∉ T} where
  toFun σ :=
    { toFun := fun y ↦ ⟨σ.1 y.1, fun hy ↦ by
        have hfix : σ.1 (σ.1 y.1) = σ.1 y.1 := σ.2 _ hy
        exact y.2 (σ.1.injective hfix ▸ hy)⟩
      invFun := fun y ↦ ⟨σ.1.symm y.1, fun hy ↦ by
        have hfix : σ.1 (σ.1.symm y.1) = σ.1.symm y.1 := σ.2 _ hy
        rw [σ.1.apply_symm_apply] at hfix
        exact y.2 (hfix ▸ hy)⟩
      left_inv := fun y ↦ Subtype.ext (σ.1.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) }
  invFun τ :=
    ⟨{ toFun := fun x ↦ if hx : x ∈ T then x else (τ ⟨x, hx⟩).1
       invFun := fun x ↦ if hx : x ∈ T then x else (τ.symm ⟨x, hx⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x ∈ T
         · simp [hx]
         · simp [hx, (τ ⟨x, hx⟩).2]
       right_inv := fun x ↦ by
         by_cases hx : x ∈ T
         · simp [hx]
         · simp [hx, (τ.symm ⟨x, hx⟩).2] },
      fun x hx ↦ by simp [hx]⟩
  left_inv σ := by
    ext x
    by_cases hx : x ∈ T
    · simp [hx, σ.2 x hx]
    · simp [hx]
  right_inv τ := by ext y; simp [y.2]

/-- The number of permutations $\sigma \in \mathfrak{S}_\alpha$ satisfying $\sigma(x) \ne x$ for
all $x \in S$ equals `avoidMatchingCount (Fintype.card α) S.card`. -/
theorem card_perm_avoid_eq_avoidMatchingCount {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    ((Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ S, σ x ≠ x)).card : ℝ) =
      avoidMatchingCount (Fintype.card α) S.card := by
  classical
  let A : α → Finset (Equiv.Perm α) := fun x ↦ Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ x = x)
  have hfilter : Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ S, σ x ≠ x) =
      S.inf (fun x ↦ (A x)ᶜ) := by ext σ; simp [A, Finset.mem_inf]
  have hie := Finset.inclusion_exclusion_card_inf_compl S A
  rw [← hfilter] at hie
  have hcard_inf : ∀ T : Finset α,
      ((T.inf A).card : ℝ) = ((Fintype.card α - T.card).factorial : ℝ) := by
    intro T
    have hsub : (T.inf A).card = Fintype.card {σ : Equiv.Perm α // ∀ x ∈ T, σ x = x} := by
      rw [Fintype.card_of_subtype (T.inf A) (fun σ ↦ by simp [A, Finset.mem_inf])]
    rw [hsub, Fintype.card_congr (permFixEquivCompl T), Fintype.card_perm,
      Fintype.card_subtype_compl, Fintype.card_coe]
  have hcast : ((Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ S, σ x ≠ x)).card : ℝ) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((Fintype.card α - T.card).factorial : ℝ) := by
    have hie_r : ((Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ S, σ x ≠ x)).card : ℝ) =
        ((∑ t ∈ S.powerset, (-1 : ℤ) ^ t.card * ((t.inf A).card : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hie
    rw [hie_r]
    push_cast
    exact Finset.sum_congr rfl fun T _ ↦ by rw [hcard_inf T]
  rw [hcast, avoidMatchingCount_def]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := Finset.range (S.card + 1))
    (g := Finset.card) (fun T hT ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfilt : S.powerset.filter (fun T ↦ T.card = w) = S.powersetCard w := by
    ext T; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  have hconst : ∀ T ∈ S.powerset.filter (fun T ↦ T.card = w),
      (-1 : ℝ) ^ T.card * ((Fintype.card α - T.card).factorial : ℝ) =
        (-1 : ℝ) ^ w * ((Fintype.card α - w).factorial : ℝ) := fun _ hT ↦ by
    rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilt, Finset.card_powersetCard, nsmul_eq_mul]
  ring

/-- Given a bijection $e_0 : \alpha \simeq \beta$ and $S \subseteq \alpha$, the number of
bijections $e : \alpha \simeq \beta$ satisfying $e(x) \ne e_0(x)$ for all $x \in S$ equals
`avoidMatchingCount (Fintype.card α) S.card`. -/
theorem card_equiv_avoid_eq_avoidMatchingCount
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e₀ : α ≃ β) (S : Finset α) :
    ((Finset.univ.filter (fun e : α ≃ β ↦ ∀ x ∈ S, e x ≠ e₀ x)).card : ℝ) =
      avoidMatchingCount (Fintype.card α) S.card := by
  have hcard :
      (Finset.univ.filter (fun e : α ≃ β ↦ ∀ x ∈ S, e x ≠ e₀ x)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ S, σ x ≠ x)).card := by
    refine Finset.card_bij (fun e _ ↦ e.trans e₀.symm) ?_ (fun _ _ _ _ h ↦ ?_) (fun σ hσ ↦ ?_)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact fun x hx h ↦ he x hx (e₀.symm.injective (by simpa [Equiv.trans_apply] using h))
    · ext x; exact e₀.symm.injective (congrFun (congrArg DFunLike.coe h) x)
    · refine ⟨σ.trans e₀, ?_, by ext x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact fun x hx h ↦ hσ x hx (e₀.injective (by simpa [Equiv.trans_apply] using h))
  rw [hcard]
  exact card_perm_avoid_eq_avoidMatchingCount S

private def avoidFinSet (a b : ℕ) : Finset (Equiv.Perm (Fin a)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin a) ↦
    ∀ i ∈ Finset.univ.filter (fun j : Fin a ↦ (j : ℕ) < b), σ i ≠ i)

private lemma card_avoidFinSet {a b : ℕ} (hba : b ≤ a) :
    ((avoidFinSet a b).card : ℝ) = avoidMatchingCount a b := by
  let S : Finset (Fin a) := Finset.univ.filter (fun j : Fin a ↦ (j : ℕ) < b)
  have hcardS : S.card = b := by
    have hbij : S.card = (Finset.range b).card := by
      refine Finset.card_bij (fun j _ ↦ (j : ℕ))
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      have hkb : k < b := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hkb hba⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkb⟩, rfl⟩
    rw [hbij, Finset.card_range]
  simpa [avoidFinSet, S, hcardS, Fintype.card_fin] using
    card_perm_avoid_eq_avoidMatchingCount (α := Fin a) S

/-- Nonnegativity $0 \le h(a, b)$ whenever $b \le a$. -/
theorem avoidMatchingCount_nonneg {a b : ℕ} (hba : b ≤ a) : 0 ≤ avoidMatchingCount a b := by
  rw [← card_avoidFinSet hba]; exact Nat.cast_nonneg _

/-- Upper bound $h(a, b) \le a!$ whenever $b \le a$. -/
theorem avoidMatchingCount_le_factorial {a b : ℕ} (hba : b ≤ a) :
    avoidMatchingCount a b ≤ (a.factorial : ℝ) := by
  rw [← card_avoidFinSet hba]
  exact_mod_cast (Finset.card_le_univ (avoidFinSet a b)).trans_eq
    (by rw [Fintype.card_perm, Fintype.card_fin])

/-- Antitonicity $h(a, b_2) \le h(a, b_1)$ whenever $b_1 \le b_2 \le a$. -/
theorem avoidMatchingCount_anti {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ a) :
    avoidMatchingCount a b₂ ≤ avoidMatchingCount a b₁ := by
  rw [← card_avoidFinSet hb₂, ← card_avoidFinSet (hb.trans hb₂)]
  refine Nat.cast_le.mpr (Finset.card_le_card fun σ hσ ↦ ?_)
  simp only [avoidFinSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  exact fun i hi ↦ hσ i (lt_of_lt_of_le hi hb)

private lemma ascFactorial_eq_prod_range (k m : ℕ) :
    (k + 1).ascFactorial m = ∏ j ∈ Finset.range m, (k + 1 + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.ascFactorial_succ, ih, Finset.prod_range_succ]; ring

/-- Elementary factorial tail bound $A^n / n! \le (2 A / n)^M \exp(A)$ for $A \ge 0$ and
$2M \le n$. -/
theorem pow_div_factorial_le_exp_mul_pow {A : ℝ} (hA : 0 ≤ A) {M n : ℕ} (hMn : 2 * M ≤ n) :
    A ^ n / (n.factorial : ℝ) ≤ (2 * A / (n : ℝ)) ^ M * Real.exp A := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using Real.pow_div_factorial_le_exp (x := A) hA n
  have hn_pos : 0 < n := by omega
  let k : ℕ := n - M
  have hnk : k + M = n := Nat.sub_add_cancel (by omega)
  have hfac_eq : k.factorial * (k + 1).ascFactorial M = n.factorial := by
    rw [Nat.factorial_mul_ascFactorial, hnk]
  have hasc_bound : n ^ M ≤ 2 ^ M * (k + 1).ascFactorial M := by
    rw [ascFactorial_eq_prod_range,
      show n ^ M = ∏ _j ∈ Finset.range M, n by rw [Finset.prod_const, Finset.card_range],
      show 2 ^ M = ∏ _j ∈ Finset.range M, 2 by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun _ _ ↦ by omega
  have hasc_real : (n : ℝ) ^ M ≤ (2 : ℝ) ^ M * ((k + 1).ascFactorial M : ℝ) := by
    exact_mod_cast hasc_bound
  have hhalf_pow : ((n : ℝ) / 2) ^ M ≤ ((k + 1).ascFactorial M : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [mul_comm ((2 : ℝ) ^ M) ((k + 1).ascFactorial M : ℝ)]
  have hasc_pos : (0 : ℝ) < ((k + 1).ascFactorial M : ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_left (hfac_eq ▸ Nat.factorial_pos n)
  have hfac_cast : (n.factorial : ℝ) = (k.factorial : ℝ) * ((k + 1).ascFactorial M : ℝ) := by
    exact_mod_cast hfac_eq.symm
  calc
    A ^ n / (n.factorial : ℝ)
        = (A ^ M / ((k + 1).ascFactorial M : ℝ)) * (A ^ k / (k.factorial : ℝ)) := by
          rw [show A ^ n = A ^ M * A ^ k by rw [← pow_add, add_comm M k, hnk], hfac_cast]
          field_simp [hasc_pos.ne', (show (k.factorial : ℝ) ≠ 0 by positivity)]
    _ ≤ (A ^ M / ((n : ℝ) / 2) ^ M) * Real.exp A :=
        mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hA M) (by positivity) hhalf_pow)
          (Real.pow_div_factorial_le_exp (x := A) hA k) (by positivity) (by positivity)
    _ = (2 * A / (n : ℝ)) ^ M * Real.exp A := by
        rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow, mul_comm (A ^ M) ((2 : ℝ) ^ M)]

/-- Special case $1 / n! \le (2 / n)^M \exp(1)$ for $2M \le n$. -/
theorem inv_factorial_le_two_div_pow {M n : ℕ} (hMn : 2 * M ≤ n) :
    1 / (n.factorial : ℝ) ≤ (2 / (n : ℝ)) ^ M * Real.exp 1 := by
  simpa using pow_div_factorial_le_exp_mul_pow zero_le_one hMn

private lemma descFactorial_div_le_one {a b w : ℕ} (hw : w ≤ a) (hba : b ≤ a) :
    (b.descFactorial w : ℝ) / (a.descFactorial w : ℝ) ≤ 1 := by
  have hnat : b.descFactorial w ≤ a.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    exact Finset.prod_le_prod fun i _ ↦ Nat.sub_le_sub_right hba i
  have ha_df_pos : (0 : ℝ) < (a.descFactorial w : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hw
  exact (div_le_one ha_df_pos).mpr (by exact_mod_cast hnat)

private lemma rpow_tenth_bounds {a : ℕ} (ha : 36 ^ 10 ≤ a) :
    36 ≤ (a : ℝ) ^ ((1 : ℝ) / 10) ∧
      (a : ℝ) = ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 ∧
      (a : ℝ) ^ (-(4 : ℝ) / 5) = 1 / ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ 8 ∧
      (a : ℝ) ^ ((1 : ℝ) / 10) ≤ (a : ℝ) / 4 := by
  have ha_real : (36 : ℝ) ^ (10 : ℕ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hy_ge : (36 : ℝ) ≤ (a : ℝ) ^ ((1 : ℝ) / 10) := by
    have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (36 : ℝ) ^ (10 : ℕ)) ha_real
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h36 : ((36 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = 36 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h36.symm.trans_le hpow
  have hy_pos : 0 < (a : ℝ) ^ ((1 : ℝ) / 10) := by linarith
  have ha_eq : (a : ℝ) = ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; norm_num
  have hrpow : (a : ℝ) ^ (-(4 : ℝ) / 5) = 1 / ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ 8 := by
    have h1 : (a : ℝ) ^ (-(4 : ℝ) / 5) = ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ (-8 : ℝ) := by
      rw [← Real.rpow_mul ha_pos.le]; norm_num
    rw [h1, Real.rpow_neg hy_pos.le]; norm_cast; simp [one_div]
  have hy9 : (4 : ℝ) ≤ ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ 9 :=
    (by norm_num : (4 : ℝ) ≤ (36 : ℝ) ^ 9).trans (by gcongr)
  exact ⟨hy_ge, ha_eq, hrpow, by
    linarith [show 4 * (a : ℝ) ^ ((1 : ℝ) / 10) ≤ ((a : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 by
      nlinarith [hy_pos]]⟩

private lemma avoidMatchingCount_asymp_main {a b W : ℕ} (ha : 36 ^ 10 ≤ a)
    (hba_lo : (a : ℝ) - (a : ℝ) ^ ((1 : ℝ) / 10) ≤ (b : ℝ)) (hba : b ≤ a)
    (hW_le_y : (W : ℝ) ≤ (a : ℝ) ^ ((1 : ℝ) / 10)) (hW_le_b : W ≤ b) :
    |∑ w ∈ Finset.range (W + 1),
        ((-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) -
          (-1 : ℝ) ^ w / (w.factorial : ℝ))| ≤
      2 * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
  obtain ⟨hy_ge, ha_eq_y10, ha_rpow_eq, hy_le_a_div4⟩ := rpow_tenth_bounds ha
  set y : ℝ := (a : ℝ) ^ ((1 : ℝ) / 10)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hy_pos : 0 < y := by linarith
  have hterm : ∀ w ∈ Finset.range (W + 1),
      |(-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) -
        (-1 : ℝ) ^ w / (w.factorial : ℝ)| ≤
        (1 / (w.factorial : ℝ)) * (2 * (a : ℝ) ^ (-(4 : ℝ) / 5)) := by
    intro w hw
    have hw_le_W : w ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hw_real : (w : ℝ) ≤ y := (Nat.cast_le.mpr hw_le_W).trans hW_le_y
    have hw_le_b : w ≤ b := hw_le_W.trans hW_le_b
    have hratio_le := descFactorial_div_le_one (hw_le_b.trans hba) hba
    have hdiff_abs :
        |(-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) -
          (-1 : ℝ) ^ w / (w.factorial : ℝ)| =
          (1 / (w.factorial : ℝ)) * (1 - (b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) := by
      rw [show (-1 : ℝ) ^ w / (w.factorial : ℝ) *
            ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) -
            (-1 : ℝ) ^ w / (w.factorial : ℝ) =
          (-1 : ℝ) ^ w * ((1 / (w.factorial : ℝ)) *
            ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ) - 1)) by ring,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_nonneg (by positivity), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hratio_le)]
    let u : ℝ := 2 * ((a : ℝ) - b) / (a : ℝ)
    have hu_le : u ≤ 1 / 2 := by
      dsimp [u]
      have hsub : (a : ℝ) - b ≤ y := by linarith
      calc
        2 * ((a : ℝ) - b) / (a : ℝ) ≤ 2 * y / (a : ℝ) := by gcongr
        _ ≤ 2 * ((a : ℝ) / 4) / (a : ℝ) := by gcongr
        _ = 1 / 2 := by field_simp [ha_pos.ne']; ring
    have hbern : 1 - (w : ℝ) * u ≤ (1 - u) ^ w := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -u) (by linarith) w
    have hprod_ge : (1 - u) ^ w ≤ (b.descFactorial w : ℝ) / (a.descFactorial w : ℝ) := by
      have hpow_const : (1 - u) ^ w = ∏ _i ∈ Finset.range w, (1 - u) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      push_cast
      rw [← Finset.prod_div_distrib, hpow_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun i hi ↦ ?_)
      have hi_lt : i < w := Finset.mem_range.mp hi
      have hW_lt_a : (W : ℝ) < (a : ℝ) := by linarith
      have hi_lt_a : i < a := lt_of_lt_of_le (hi_lt.trans_le hw_le_W) (by exact_mod_cast hW_lt_a.le)
      have hi_real : (i : ℝ) ≤ (a : ℝ) / 4 := by
        have : (i : ℝ) ≤ (W : ℝ) := by exact_mod_cast hi_lt.le.trans hw_le_W
        linarith
      have hai_ge : (a : ℝ) / 2 ≤ (a : ℝ) - i := by linarith
      have hai_pos : (0 : ℝ) < (a : ℝ) - i := by linarith
      rw [Nat.cast_sub (hi_lt.le.trans hw_le_b), Nat.cast_sub hi_lt_a.le,
        show ((b : ℝ) - i) / ((a : ℝ) - i) = 1 - ((a : ℝ) - b) / ((a : ℝ) - i) by
          field_simp [hai_pos.ne']; ring,
        sub_le_sub_iff_left]
      have hnum_nn : 0 ≤ (a : ℝ) - b := by
        linarith [show (b : ℝ) ≤ (a : ℝ) by exact_mod_cast hba]
      calc
        ((a : ℝ) - b) / ((a : ℝ) - i) ≤ ((a : ℝ) - b) / ((a : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum_nn (by linarith) hai_ge
        _ = u := by dsimp [u]; field_simp [ha_pos.ne']
    have hwu_le : (w : ℝ) * u ≤ 2 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
      dsimp [u]
      have hsub : (a : ℝ) - b ≤ y := by linarith
      have hnum_nn : 0 ≤ 2 * ((a : ℝ) - b) / (a : ℝ) :=
        div_nonneg (by linarith [show (b : ℝ) ≤ (a : ℝ) by exact_mod_cast hba]) ha_pos.le
      rw [ha_rpow_eq]
      calc
        (w : ℝ) * (2 * ((a : ℝ) - b) / (a : ℝ)) ≤ y * (2 * y / (a : ℝ)) := by gcongr
        _ = 2 * (1 / y ^ 8) := by rw [ha_eq_y10]; field_simp [hy_pos.ne']
    have hratio_ge := hbern.trans hprod_ge
    rw [hdiff_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    |∑ w ∈ Finset.range (W + 1),
        ((-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) -
          (-1 : ℝ) ^ w / (w.factorial : ℝ))|
        ≤ ∑ w ∈ Finset.range (W + 1),
            |(-1 : ℝ) ^ w / (w.factorial : ℝ) *
                ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ)) -
              (-1 : ℝ) ^ w / (w.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ Finset.range (W + 1), (1 / (w.factorial : ℝ)) * (2 * (a : ℝ) ^ (-(4 : ℝ) / 5)) :=
        Finset.sum_le_sum hterm
    _ = (∑ w ∈ Finset.range (W + 1), (1 : ℝ) ^ w / (w.factorial : ℝ)) *
          (2 * (a : ℝ) ^ (-(4 : ℝ) / 5)) := by rw [← Finset.sum_mul]; simp [one_pow]
    _ ≤ Real.exp 1 * (2 * (a : ℝ) ^ (-(4 : ℝ) / 5)) := by
        gcongr; exact Real.sum_le_exp_of_nonneg zero_le_one (W + 1)
    _ = 2 * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by ring

private lemma avoidMatchingCount_asymp_tail {a b W : ℕ} (ha : 36 ^ 10 ≤ a) (hba : b ≤ a)
    (hW_ge : 36 ≤ W) (hy_lt_W1 : (a : ℝ) ^ ((1 : ℝ) / 10) < (W + 1 : ℝ)) :
    |∑ w ∈ Finset.Ico (W + 1) (b + 1),
        (-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ))| ≤
        2 ^ 18 * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) ∧
      |(∑ w ∈ Finset.range (W + 1), (-1 : ℝ) ^ w / (w.factorial : ℝ)) - Real.exp (-1)| ≤
        2 ^ 18 * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
  obtain ⟨hy_ge, ha_eq_y10, ha_rpow_eq, _⟩ := rpow_tenth_bounds ha
  set y : ℝ := (a : ℝ) ^ ((1 : ℝ) / 10)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hy_pos : 0 < y := by linarith
  have htail_inv : 1 / ((W + 1).factorial : ℝ) ≤ 2 ^ 18 * Real.exp 1 / y ^ 18 := by
    have hinv := inv_factorial_le_two_div_pow (M := 18) (n := W + 1) (by omega)
    have hpow : (2 / ((W + 1 : ℕ) : ℝ)) ^ 18 ≤ (2 / y) ^ 18 := by
      gcongr; exact_mod_cast hy_lt_W1.le
    calc
      1 / ((W + 1).factorial : ℝ) ≤ (2 / ((W + 1 : ℕ) : ℝ)) ^ 18 * Real.exp 1 := hinv
      _ ≤ (2 / y) ^ 18 * Real.exp 1 := by gcongr
      _ = 2 ^ 18 * Real.exp 1 / y ^ 18 := by rw [div_pow]; ring
  have htail_le : 1 / ((W + 1).factorial : ℝ) ≤
      2 ^ 18 * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
    rw [ha_rpow_eq]
    calc
      1 / ((W + 1).factorial : ℝ) ≤ 2 ^ 18 * Real.exp 1 / y ^ 18 := htail_inv
      _ ≤ 2 ^ 18 * Real.exp 1 / y ^ 8 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = 2 ^ 18 * Real.exp 1 * (1 / y ^ 8) := by ring
  refine ⟨?_, ?_⟩
  · have hterm : ∀ w ∈ Finset.Ico (W + 1) (b + 1),
        |(-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ))| ≤
          1 / ((W + 1).factorial : ℝ) := by
      intro w hw
      have hw_lo : W + 1 ≤ w := (Finset.mem_Ico.mp hw).1
      have hratio_le := descFactorial_div_le_one
        ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hw).2).trans hba) hba
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      calc
        1 / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ))
            ≤ 1 / (w.factorial : ℝ) * 1 := by gcongr
        _ = 1 / (w.factorial : ℝ) := mul_one _
        _ ≤ 1 / ((W + 1).factorial : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le hw_lo)
    have hcard_le : ((Finset.Ico (W + 1) (b + 1)).card : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (show (Finset.Ico (W + 1) (b + 1)).card ≤ a by rw [Nat.card_Ico]; omega)
    calc
      |∑ w ∈ Finset.Ico (W + 1) (b + 1),
          (-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ))|
          ≤ ∑ w ∈ Finset.Ico (W + 1) (b + 1),
              |(-1 : ℝ) ^ w / (w.factorial : ℝ) *
                ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ Finset.Ico (W + 1) (b + 1), (1 / ((W + 1).factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ico (W + 1) (b + 1)).card : ℝ) * (1 / ((W + 1).factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (2 ^ 18 * Real.exp 1 / y ^ 18) :=
          mul_le_mul hcard_le htail_inv (by positivity) ha_pos.le
      _ = 2 ^ 18 * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
          rw [ha_rpow_eq, ha_eq_y10]; field_simp [hy_pos.ne']
  · let f : ℕ → ℝ := fun w ↦ 1 / (w.factorial : ℝ)
    have hfa : Antitone f := fun _ _ hmn ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le hmn)
    have hfs : Summable f := by simpa [f] using Real.summable_pow_div_factorial 1
    have hexp_tsum : Real.exp (-1) = ∑' w : ℕ, (-1 : ℝ) ^ w * f w := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact tsum_congr fun w ↦ by simp [f, div_eq_mul_inv]
    have herr := alternating_series_error_bound f hfa hfs (W + 1)
    rw [← hexp_tsum, abs_sub_comm,
      show ∑ w ∈ Finset.range (W + 1), (-1 : ℝ) ^ w * f w =
          ∑ w ∈ Finset.range (W + 1), (-1 : ℝ) ^ w / (w.factorial : ℝ) from
        Finset.sum_congr rfl fun w _ ↦ by simp [f, div_eq_mul_inv]] at herr
    exact herr.trans htail_le

/-- Asymptotic estimate for the matching-avoidance count: there exist $C > 0$ and $a_0$ such that
$|h(a, b) / (a!/e) - 1| \le C a^{-4/5}$ whenever $a_0 \le a$ and
$a - a^{1/10} \le b \le a$. -/
theorem avoidMatchingCount_asymp :
    ∃ (C : ℝ) (a₀ : ℕ), 0 < C ∧
      ∀ (a b : ℕ), a₀ ≤ a → (a : ℝ) - (a : ℝ) ^ ((1 : ℝ) / 10) ≤ (b : ℝ) → b ≤ a →
        |avoidMatchingCount a b / ((a.factorial : ℝ) / Real.exp 1) - 1| ≤
          C * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
  let C : ℝ := Real.exp 1 * ((2 + 2 ^ 19) * Real.exp 1)
  refine ⟨C, 36 ^ 10, by positivity, fun a b ha hba_lo hba ↦ ?_⟩
  obtain ⟨hy_ge, _, _, _⟩ := rpow_tenth_bounds ha
  set y : ℝ := (a : ℝ) ^ ((1 : ℝ) / 10)
  let W : ℕ := Nat.floor y
  have hW_ge : 36 ≤ W := Nat.le_floor (by exact_mod_cast hy_ge)
  have hW_le_y : (W : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_W1 : y < (W + 1 : ℝ) := by simpa using Nat.lt_floor_add_one y
  have hW_le_b : W ≤ b := by exact_mod_cast (by linarith : (W : ℝ) ≤ (b : ℝ))
  let T : ℕ → ℝ := fun w ↦
    (-1 : ℝ) ^ w / (w.factorial : ℝ) * ((b.descFactorial w : ℝ) / (a.descFactorial w : ℝ))
  let E : ℕ → ℝ := fun w ↦ (-1 : ℝ) ^ w / (w.factorial : ℝ)
  have hfac_ne : (a.factorial : ℝ) ≠ 0 := by positivity
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hsum_id :
      avoidMatchingCount a b / ((a.factorial : ℝ) / Real.exp 1) - 1 =
        Real.exp 1 * ((∑ w ∈ Finset.range (b + 1), T w) - Real.exp (-1)) := by
    rw [avoidMatchingCount_eq_factorial_mul_sum hba,
      show (a.factorial : ℝ) * (∑ w ∈ Finset.range (b + 1), T w) /
          ((a.factorial : ℝ) / Real.exp 1) =
          Real.exp 1 * (∑ w ∈ Finset.range (b + 1), T w) by field_simp [hfac_ne, hexp_ne],
      mul_sub, Real.exp_neg, mul_inv_cancel₀ hexp_ne]
  have hsplit : (∑ w ∈ Finset.range (b + 1), T w) - Real.exp (-1) =
      (∑ w ∈ Finset.range (W + 1), (T w - E w)) +
      (∑ w ∈ Finset.Ico (W + 1) (b + 1), T w) +
      ((∑ w ∈ Finset.range (W + 1), E w) - Real.exp (-1)) := by
    rw [← Finset.sum_range_add_sum_Ico T (Nat.succ_le_succ hW_le_b), Finset.sum_sub_distrib]; ring
  have hpiece1 := avoidMatchingCount_asymp_main ha hba_lo hba hW_le_y hW_le_b
  obtain ⟨hpiece2, hpiece3⟩ := avoidMatchingCount_asymp_tail ha hba hW_ge hy_lt_W1
  have hsum_abs : |(∑ w ∈ Finset.range (b + 1), T w) - Real.exp (-1)| ≤
      (2 + 2 ^ 19) * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5) := by
    rw [hsplit]
    have htri1 := abs_add_le
      ((∑ w ∈ Finset.range (W + 1), (T w - E w)) + ∑ w ∈ Finset.Ico (W + 1) (b + 1), T w)
      ((∑ w ∈ Finset.range (W + 1), E w) - Real.exp (-1))
    have htri2 := abs_add_le
      (∑ w ∈ Finset.range (W + 1), (T w - E w)) (∑ w ∈ Finset.Ico (W + 1) (b + 1), T w)
    linarith
  rw [hsum_id, abs_mul, abs_of_pos (Real.exp_pos 1),
    show C * (a : ℝ) ^ (-(4 : ℝ) / 5) =
        Real.exp 1 * ((2 + 2 ^ 19) * Real.exp 1 * (a : ℝ) ^ (-(4 : ℝ) / 5)) by dsimp [C]; ring]
  exact mul_le_mul_of_nonneg_left hsum_abs (Real.exp_pos 1).le

/-! ### Multinomial Composition Sum -/

/-- The finset $S_b$ of $\ell$-tuples of natural numbers whose entries sum to $b$. -/
def compSet (ℓ b : ℕ) : Finset (Fin ℓ → ℕ) :=
  Finset.piAntidiag (Finset.univ : Finset (Fin ℓ)) b

/-- Definitional unfolding of `compSet`. -/
theorem compSet_def (ℓ b : ℕ) :
    compSet ℓ b = Finset.piAntidiag (Finset.univ : Finset (Fin ℓ)) b :=
  rfl

/-- Membership characterization for `compSet`. -/
@[simp, grind =]
theorem mem_compSet_iff {ℓ b : ℕ} {v : Fin ℓ → ℕ} :
    v ∈ compSet ℓ b ↔ ∑ c : Fin ℓ, v c = b := by
  simp [compSet_def, Finset.mem_piAntidiag]

/-- Multinomial inverse-factorial sum identity:
$\sum_{v \in S_b} \prod_{c=1}^\ell \frac{1}{v_c!} = \frac{\ell^b}{b!}$. -/
theorem sum_compSet_inv_prod_factorial (ℓ b : ℕ) :
    ∑ v ∈ compSet ℓ b, (∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ))) =
      (ℓ : ℝ) ^ b / (b.factorial : ℝ) := by
  have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin ℓ))
    (fun _ : Fin ℓ ↦ (1 : ℝ)) b
  rw [show (∑ _c : Fin ℓ, (1 : ℝ)) ^ b = (ℓ : ℝ) ^ b by simp, ← compSet_def] at hmult
  have hterm : ∀ v ∈ compSet ℓ b,
      (Nat.multinomial Finset.univ v : ℝ) * (∏ _c : Fin ℓ, (1 : ℝ) ^ v _c) =
        (b.factorial : ℝ) * (∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ))) := by
    intro v hv
    have hspec_r : (∏ c : Fin ℓ, ((v c).factorial : ℝ)) * (Nat.multinomial Finset.univ v : ℝ) =
        (b.factorial : ℝ) := by
      exact_mod_cast (by
        simpa [mem_compSet_iff.mp hv] using Nat.multinomial_spec (Finset.univ : Finset (Fin ℓ)) v)
    have hprod_ne : (∏ c : Fin ℓ, ((v c).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    simp_rw [one_div]
    rw [show (∏ _c : Fin ℓ, (1 : ℝ) ^ v _c) = 1 by simp, mul_one, Finset.prod_inv_distrib,
      ← div_eq_mul_inv, eq_div_iff hprod_ne, mul_comm, hspec_r]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hmult
  exact (eq_div_iff (by positivity : (b.factorial : ℝ) ≠ 0)).mpr (by linarith)

end Papers.arxiv_2101_02995
