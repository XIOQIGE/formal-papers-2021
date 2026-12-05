module

public import Papers.arxiv_2101_07558.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2101_07558.ExplicitTable
import Papers.arxiv_2101_07558.LowerBounds
import Papers.arxiv_2101_07558.UpperBound

/-!
# Sums of Consecutive Prime Squares: Main Bounds and Asymptotic Density

This module assembles the unconditional two-sided explicit bounds and asymptotic natural-density
limit for the counting function `consecPrimeSqCount` ($\mathrm{scp}(x)$) of sums of squares of
consecutive prime numbers below $x$, completing the formalization of Tongsomporn, Wananiyakul, and
Steuding (`arXiv:2101.07558v1`).

Combining the finite-regime verification on $(1, 5000)$
(`consecPrimeSqCount_lt_upperBound_of_lt_5000`), the analytic Jensen–Rosser and clamped-bucket
upper bound on $[5000, \infty)$ (`consecPrimeSqCount_lt_upperBound_of_5000_le`), and the
explicit prime-counting lower bounds (`primeCounting_sqrt_le_consecPrimeSqCount`,
`two_mul_rpow_half_div_log_lt_primeCounting_sqrt`), we obtain the full chain of inequalities
$$2 \, \frac{x^{1/2}}{\log x} < \pi(\lfloor \sqrt{x} \rfloor_+) \le \mathrm{scp}(x) <
  10.9558 \, \frac{x^{2/3}}{(\log x)^{4/3}}$$
for all $x \ge 289$ (with the right-hand two inequalities valid for all $x > 1$), deduce
$\lim_{x \to \infty} \mathrm{scp}(x) / x = 0$, prove exact optimality of the lower-bound threshold
$x \ge 289$, and record concrete evaluations at the benchmark thresholds $x = 2020$ and $x = 5000$.
All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `consecPrimeSqCount_lt_upperBound`: global explicit upper bound
  $\mathrm{scp}(x) < 10.9558 \, x^{2/3} / (\log x)^{4/3}$ for all $x > 1$.
- `consecPrimeSqCount_bounds_of_one_lt`: two-sided inequalities
  $\pi(\lfloor \sqrt{x} \rfloor_+) \le \mathrm{scp}(x) < 10.9558 \, x^{2/3} / (\log x)^{4/3}$
  for all $x > 1$.
- `consecPrimeSqCount_two_sided_bounds`: full three-inequality chain
  $2 x^{1/2} / \log x < \pi(\lfloor \sqrt{x} \rfloor_+) \le \mathrm{scp}(x) <
  10.9558 \, x^{2/3} / (\log x)^{4/3}$ for all $x \ge 289$.
- `main_consecPrimeSqCount_bounds`: combined domain-accurate statement pairing the lower bound
  for all $x \ge 289$ with the middle and upper inequalities for all $x > 1$.
- `tendsto_consecPrimeSqCount_div_atTop`: asymptotic natural density zero,
  $\lim_{x \to \infty} \mathrm{scp}(x) / x = 0$.
- `primeCounting_sqrt_lt_two_mul_rpow_half_div_log_of_Ico`,
  `exists_Ioo_288_289_primeCounting_sqrt_lt`,
  `isLeast_primeCounting_sqrt_lowerBound_threshold`: exact sharpness of the threshold $x \ge 289$,
  showing that $289$ is the exact least real threshold above which
  $2 x^{1/2} / \log x < \pi(\lfloor \sqrt{x} \rfloor_+)$ holds universally.
- `consecPrimeSqCount_2020`, `consecPrimeSqCount_2020_two_sided_bounds`,
  `consecPrimeSqCount_5000_two_sided_bounds`: exact count $\mathrm{scp}(2020) = 54$ and
  concrete instantiations of the full inequality chain at $x = 2020$ and $x = 5000$.

## Source correspondence

- `main.tex` (`arXiv:2101.07558v1`), opening motivation and
  natural-density-zero limit $\lim_{x \to \infty} \mathrm{scp}(x) / x = 0$:
  `tendsto_consecPrimeSqCount_div_atTop`.
- `main.tex` (`arXiv:2101.07558v1`), main explicit inequality chain
  on $x \ge 289$ and $x > 1$: `consecPrimeSqCount_lt_upperBound`,
  `consecPrimeSqCount_bounds_of_one_lt`, `consecPrimeSqCount_two_sided_bounds`,
  `main_consecPrimeSqCount_bounds`.
- `main.tex` (`arXiv:2101.07558v1`), motivating threshold $2020$ and
  table threshold $5000$: `consecPrimeSqCount_2020`,
  `consecPrimeSqCount_2020_two_sided_bounds`, `consecPrimeSqCount_5000_two_sided_bounds`.

## Formalization Notes

- Both the asymptotic relation $\lim_{x \to \infty} \mathrm{scp}(x) / x = 0$ and the main explicit
  inequality chain hold verbatim as stated in `arXiv:2101.07558v1` for their full domains
  $x \ge 289$ and $x > 1$. Intermediate statement discrepancies in the upper-bound proof are
  documented and resolved in `Papers.arxiv_2101_07558.ExplicitTable`,
  `Papers.arxiv_2101_07558.UpperBoundJensen`, and `Papers.arxiv_2101_07558.UpperBound`.
-/

public section

namespace Papers.arxiv_2101_07558

section MainBounds

/-- Global explicit upper bound on `consecPrimeSqCount`: for every real number `x > 1`,
`(consecPrimeSqCount x : ℝ) <
  (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ))`. -/
theorem consecPrimeSqCount_lt_upperBound {x : ℝ} (hx : 1 < x) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  rcases lt_or_ge x 5000 with hx5000 | hx5000
  · exact consecPrimeSqCount_lt_upperBound_of_lt_5000 hx hx5000
  · exact consecPrimeSqCount_lt_upperBound_of_5000_le hx5000

/-- Right-hand two inequalities for `consecPrimeSqCount`: for every real number `x > 1`,
`((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ≤ (consecPrimeSqCount x : ℝ)` and
`(consecPrimeSqCount x : ℝ) <
  (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ))`. -/
theorem consecPrimeSqCount_bounds_of_one_lt {x : ℝ} (hx : 1 < x) :
    ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ≤ (consecPrimeSqCount x : ℝ) ∧
      (consecPrimeSqCount x : ℝ) <
        (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) :=
  ⟨Nat.cast_le.mpr (primeCounting_sqrt_le_consecPrimeSqCount x),
    consecPrimeSqCount_lt_upperBound hx⟩

/-- Full three-inequality chain for `consecPrimeSqCount` on `[289, ∞)`: for every real number
`x ≥ 289`,
`2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ≤
  (consecPrimeSqCount x : ℝ) <
  (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ))`. -/
theorem consecPrimeSqCount_two_sided_bounds {x : ℝ} (hx : 289 ≤ x) :
    2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ∧
      ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ≤ (consecPrimeSqCount x : ℝ) ∧
      (consecPrimeSqCount x : ℝ) <
        (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) :=
  ⟨two_mul_rpow_half_div_log_lt_primeCounting_sqrt hx,
    consecPrimeSqCount_bounds_of_one_lt (by linarith)⟩

/-- Combined two-domain statement of the main bounds on `consecPrimeSqCount`: the strict lower
bound `2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ)` holds
for all `x ≥ 289`, and the inequalities
`((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ≤ (consecPrimeSqCount x : ℝ) <
  (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ))`
hold for all `x > 1`. -/
theorem main_consecPrimeSqCount_bounds :
    (∀ x : ℝ, 289 ≤ x →
      2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ)) ∧
    (∀ x : ℝ, 1 < x →
      ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) ≤ (consecPrimeSqCount x : ℝ) ∧
        (consecPrimeSqCount x : ℝ) <
          (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ))) :=
  ⟨fun _ hx ↦ two_mul_rpow_half_div_log_lt_primeCounting_sqrt hx,
    fun _ hx ↦ consecPrimeSqCount_bounds_of_one_lt hx⟩

end MainBounds

section AsymptoticDensity

/-- Sums of consecutive prime squares have natural density zero:
`Filter.Tendsto (fun x : ℝ ↦ (consecPrimeSqCount x : ℝ) / x) Filter.atTop (nhds 0)`. -/
theorem tendsto_consecPrimeSqCount_div_atTop :
    Filter.Tendsto (fun x : ℝ ↦ (consecPrimeSqCount x : ℝ) / x) Filter.atTop (nhds 0) := by
  have h_upper : Filter.Tendsto (fun x : ℝ ↦ (109558 / 10000 : ℝ) * x ^ (-(1 / 3 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul
      (109558 / 10000 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 < x := by linarith
    have hlog1 : 1 < Real.log x :=
      (Real.lt_log_iff_exp_lt hx0).mpr (by linarith [Real.exp_one_lt_d9])
    have hlog_rpow : 1 ≤ (Real.log x) ^ (4 / 3 : ℝ) :=
      Real.one_le_rpow hlog1.le (by norm_num)
    have hdiv_log : x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
      _root_.div_le_self (Real.rpow_nonneg hx0.le _) hlog_rpow
    have hcnt_le : (consecPrimeSqCount x : ℝ) ≤ (109558 / 10000 : ℝ) * x ^ (2 / 3 : ℝ) :=
      (consecPrimeSqCount_lt_upperBound hx1).le.trans
        (mul_le_mul_of_nonneg_left hdiv_log (by norm_num))
    have hdiv_x : (consecPrimeSqCount x : ℝ) / x ≤
        (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / x) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcnt_le hx0.le
    have hrpow : x ^ (2 / 3 : ℝ) / x = x ^ (-(1 / 3 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0]
      norm_num
    rwa [hrpow] at hdiv_x

end AsymptoticDensity

section ThresholdSharpness

/-- Immediately below `289 = 17 ^ 2`, for every real `x` in `[(169999 / 10000) ^ 2, 289)`, the
prime-square count `((Nat.floor (Real.sqrt x)).primeCounting : ℝ)` equals `6` and is strictly less
than `2 * (x ^ (1 / 2 : ℝ) / Real.log x)`. -/
theorem primeCounting_sqrt_lt_two_mul_rpow_half_div_log_of_Ico {x : ℝ}
    (hx_lo : (169999 / 10000 : ℝ) ^ 2 ≤ x) (hx_hi : x < 289) :
    ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) < 2 * (x ^ (1 / 2 : ℝ) / Real.log x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  set u := Real.sqrt x
  have hu_lo : (169999 / 10000 : ℝ) ≤ u := Real.le_sqrt_of_sq_le hx_lo
  have hu_hi : u < 17 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 < u := by linarith
  have hfloor : Nat.floor u = 16 := by
    have hge : 16 ≤ Nat.floor u := Nat.le_floor (by norm_num; linarith)
    have hlt : Nat.floor u < 17 := (Nat.floor_lt hu0.le).mpr hu_hi
    omega
  have hpi : (Nat.floor u).primeCounting = 6 := by
    rw [hfloor]
    decide
  have hrew : 2 * (x ^ (1 / 2 : ℝ) / Real.log x) = u / Real.log u := by
    have hlog : Real.log u = Real.log x / 2 := Real.log_sqrt hx0.le
    have hrpow : x ^ (1 / 2 : ℝ) = u := (Real.sqrt_eq_rpow x).symm
    rw [hrpow, hlog]
    ring
  rw [hpi, hrew]
  push_cast
  rw [lt_div_iff₀ (Real.log_pos hu1)]
  have hexp17 : (10873 / 4000 : ℝ) ^ 17 ≤ Real.exp 17 := by
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 17
  have hexp_neg : (9999 / 10000 : ℝ) ≤ Real.exp (-1 / 10000 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 10000 : ℝ)]
  have hexp_lo : (10873 / 4000 : ℝ) ^ 17 * (9999 / 10000 : ℝ) ≤ Real.exp u := by
    have hsplit : Real.exp 17 * Real.exp (-1 / 10000 : ℝ) = Real.exp (169999 / 10000 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    exact (mul_le_mul hexp17 hexp_neg (by norm_num) (Real.exp_pos 17).le).trans
      (hsplit.trans_le (Real.exp_le_exp.mpr hu_lo))
  have hu6_lt : u ^ 6 < Real.exp u := by
    have hu6_17 : u ^ 6 < (17 : ℝ) ^ 6 := pow_lt_pow_left₀ hu_hi hu0.le (by decide)
    have hnum : (17 : ℝ) ^ 6 < (10873 / 4000 : ℝ) ^ 17 * (9999 / 10000 : ℝ) := by norm_num
    exact (hu6_17.trans hnum).trans_le hexp_lo
  have hexp_6log : Real.exp (6 * Real.log u) < Real.exp u := by
    rw [show (6 : ℝ) * Real.log u = (6 : ℕ) * Real.log u by norm_num,
      Real.exp_nat_mul, Real.exp_log hu0]
    exact hu6_lt
  exact Real.exp_lt_exp.mp hexp_6log

/-- Sharpness of the threshold `289` within `(288, 289)`: there exists `x ∈ (288, 289)` for which
the lower bound `2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ)`
reverses strictly. -/
theorem exists_Ioo_288_289_primeCounting_sqrt_lt :
    ∃ x : ℝ, 288 < x ∧ x < 289 ∧
      ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) < 2 * (x ^ (1 / 2 : ℝ) / Real.log x) :=
  ⟨(169999 / 10000 : ℝ) ^ 2, by norm_num, by norm_num,
    primeCounting_sqrt_lt_two_mul_rpow_half_div_log_of_Ico le_rfl (by norm_num)⟩

/-- Exact optimality of the threshold `289`: `289` is the least real number `B` such that
`2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ)` holds for all
`x ≥ B`. -/
theorem isLeast_primeCounting_sqrt_lowerBound_threshold :
    IsLeast {B : ℝ | ∀ x : ℝ, B ≤ x →
      2 * (x ^ (1 / 2 : ℝ) / Real.log x) <
        ((Nat.floor (Real.sqrt x)).primeCounting : ℝ)} 289 := by
  refine ⟨fun _ hx ↦ two_mul_rpow_half_div_log_lt_primeCounting_sqrt hx, fun B hB ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set x := max B ((169999 / 10000 : ℝ) ^ 2)
  have hx_lo : (169999 / 10000 : ℝ) ^ 2 ≤ x := le_max_right _ _
  have hx_hi : x < 289 := max_lt hlt (by norm_num)
  have h1 := hB x (le_max_left _ _)
  have h2 := primeCounting_sqrt_lt_two_mul_rpow_half_div_log_of_Ico hx_lo hx_hi
  linarith

end ThresholdSharpness

section ConcreteBenchmarks

/-- Exactly `54` natural numbers at most `2020` can be represented as sums of consecutive prime
squares. -/
@[simp]
theorem consecPrimeSqCount_2020 : consecPrimeSqCount 2020 = 54 := by
  rw [consecPrimeSqCount_def]
  let L := consecPrimeSqSumsBelow5000.filter fun k ↦ decide (k ≤ 2020)
  have hset : {k : ℕ | (k : ℝ) ≤ 2020 ∧ IsConsecPrimeSqSum k} = (L.toFinset : Set ℕ) := by
    ext k
    simp only [L, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, mem_consecPrimeSqSumsBelow5000_iff_le]
    constructor
    · rintro ⟨hk, hsum⟩
      have hk_nat : k ≤ 2020 := by exact_mod_cast hk
      exact ⟨⟨by omega, hsum⟩, hk_nat⟩
    · rintro ⟨⟨-, hsum⟩, hk_nat⟩
      exact ⟨by exact_mod_cast hk_nat, hsum⟩
  have hnodup : L.Nodup := nodup_consecPrimeSqSumsBelow5000.filter _
  have hlen : L.length = 54 := by
    simp only [L, consecPrimeSqSumsBelow5000_def]
    decide
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hlen]

/-- Concrete instantiation of the full two-sided bound chain at the motivating threshold `x = 2020`,
where `consecPrimeSqCount 2020 = 54`. -/
theorem consecPrimeSqCount_2020_two_sided_bounds :
    consecPrimeSqCount 2020 = 54 ∧
      2 * ((2020 : ℝ) ^ (1 / 2 : ℝ) / Real.log 2020) <
        ((Nat.floor (Real.sqrt 2020)).primeCounting : ℝ) ∧
      ((Nat.floor (Real.sqrt 2020)).primeCounting : ℝ) ≤ (consecPrimeSqCount 2020 : ℝ) ∧
      (consecPrimeSqCount 2020 : ℝ) <
        (109558 / 10000 : ℝ) * ((2020 : ℝ) ^ (2 / 3 : ℝ) / (Real.log 2020) ^ (4 / 3 : ℝ)) :=
  ⟨consecPrimeSqCount_2020, consecPrimeSqCount_two_sided_bounds (by norm_num)⟩

/-- Concrete instantiation of the full two-sided bound chain at the table threshold `x = 5000`,
where `consecPrimeSqCount 5000 = 91`. -/
theorem consecPrimeSqCount_5000_two_sided_bounds :
    consecPrimeSqCount 5000 = 91 ∧
      2 * ((5000 : ℝ) ^ (1 / 2 : ℝ) / Real.log 5000) <
        ((Nat.floor (Real.sqrt 5000)).primeCounting : ℝ) ∧
      ((Nat.floor (Real.sqrt 5000)).primeCounting : ℝ) ≤ (consecPrimeSqCount 5000 : ℝ) ∧
      (consecPrimeSqCount 5000 : ℝ) <
        (109558 / 10000 : ℝ) * ((5000 : ℝ) ^ (2 / 3 : ℝ) / (Real.log 5000) ^ (4 / 3 : ℝ)) :=
  ⟨consecPrimeSqCount_5000, consecPrimeSqCount_two_sided_bounds (by norm_num)⟩

end ConcreteBenchmarks

end Papers.arxiv_2101_07558
