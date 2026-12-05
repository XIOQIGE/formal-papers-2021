module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Hassler and Mehdi Hosseinkouchack,
   "New Proofs of the Basel Problem using Stochastic Processes", arXiv:2103.13249 (v1),
   https://arxiv.org/abs/2103.13249. Original paper copyright (c) 2021 Uwe Hassler and
   Mehdi Hosseinkouchack, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# Historical Series and Estermann's Proof of the Basel Problem

Formalization of Sections 2 and 3 of Uwe Hassler and Mehdi Hosseinkouchack,
*New Proofs of the Basel Problem using Stochastic Processes* (`arXiv:2103.13249v1`,
`Basel13.tex`, lines 69–116).

All series evaluations in this module — including the odd-squares series
`∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 2 = π ^ 2 / 8` and Euler's Basel identity
`riemannZeta 2 = (π : ℂ) ^ 2 / 6` — are proved from first principles without importing any
pre-existing evaluation of `ζ(2)`. Convergence and the upper bound `≤ 2` are proved from
Mengoli's telescoping series of reciprocal triangular numbers, divergence of the harmonic series
is proved by dyadic block grouping, the odd-squares series is evaluated via Estermann's
elementary squaring of Leibniz's series `∑ (-1)^k / (2k + 1) → π / 4`, and Euler's parity
reduction bridges the odd-squares sum to the full Basel sum and `riemannZeta 2`.

## Main declarations

* **Section 2 — Mengoli's telescoping series and Jakob Bernoulli's propositions**:
* `Papers.arxiv_2103_13249.mengoliPartialSum`, `Papers.arxiv_2103_13249.mengoliPartialSum_def`,
    `Papers.arxiv_2103_13249.mengoliPartialSum_zero`,
`Papers.arxiv_2103_13249.mengoliPartialSum_succ`: partial sums `T_N = ∑_{k=1}^N 2 / (k (k + 1))`.
* `Papers.arxiv_2103_13249.two_div_mul_add_one_eq`,
    `Papers.arxiv_2103_13249.mengoliPartialSum_eq_two_mul_sum_sub`,
`Papers.arxiv_2103_13249.mengoliPartialSum_eq`: partial-fraction decomposition and exact
    telescoping identity
    `T_N = 2 * (1 - 1 / (N + 1))`.
* `Papers.arxiv_2103_13249.tendsto_mengoliPartialSum`, `Papers.arxiv_2103_13249.hasSum_mengoli`:
    convergence `T_N → 2` and infinite
    series evaluation `∑_{k=0}^∞ 2 / ((k + 1)(k + 2)) = 2`.
* `Papers.arxiv_2103_13249.sq_add_self_le_two_mul_sq`,
    `Papers.arxiv_2103_13249.one_div_nat_add_one_sq_le_two_div_mul`,
`Papers.arxiv_2103_13249.summable_one_div_nat_add_one_sq`,
    `Papers.arxiv_2103_13249.tsum_one_div_nat_add_one_sq_le_two`:
    termwise comparison `2 k^2 ≥ k^2 + k`, summability of `1 / (k + 1)^2`, and Mengoli's bound
    `∑' k : ℕ, 1 / (k + 1)^2 ≤ 2`.
* `Papers.arxiv_2103_13249.riemannZeta_two_eq_tsum_one_div_nat_add_one_sq`,
    `Papers.arxiv_2103_13249.riemannZeta_two_im`,
    `Papers.arxiv_2103_13249.riemannZeta_two_re_eq_tsum`,
    `Papers.arxiv_2103_13249.riemannZeta_two_re_le_two`:
    Dirichlet-series identity `ζ(2) = ∑' k : ℕ, 1 / (k + 1)^2`, reality `(ζ(2)).im = 0`, and
    Mengoli's bound `(ζ(2)).re ≤ 2`.
* `Papers.arxiv_2103_13249.harmonicPartialSum`,
    `Papers.arxiv_2103_13249.harmonicPartialSum_def`,
    `Papers.arxiv_2103_13249.harmonicPartialSum_zero`,
`Papers.arxiv_2103_13249.harmonicPartialSum_succ`,
    `Papers.arxiv_2103_13249.tendsto_harmonicPartialSum_atTop`,
    `Papers.arxiv_2103_13249.not_summable_one_div_nat_add_one`: divergence of the harmonic series.
* **Section 3 — Nicolaus Bernoulli (1738), Estermann (1947), and parity reduction**:
* `Papers.arxiv_2103_13249.oddSqPartialSum`, `Papers.arxiv_2103_13249.oddSqPartialSum_def`,
    `Papers.arxiv_2103_13249.oddSqPartialSum_zero`,
`Papers.arxiv_2103_13249.oddSqPartialSum_succ`: odd-square partial sums `Z_N = ∑_{k=0}^N 1 / (2k +
    1)^2`.
* `Papers.arxiv_2103_13249.leibnizPartialSum`, `Papers.arxiv_2103_13249.leibnizPartialSum_def`,
    `Papers.arxiv_2103_13249.leibnizPartialSum_zero`,
`Papers.arxiv_2103_13249.leibnizPartialSum_succ`,
    `Papers.arxiv_2103_13249.tendsto_leibnizPartialSum`: Leibniz partial sums
    `q_N = ∑_{k=0}^N (-1)^k / (2k + 1)` and convergence `q_N → π / 4`.
* `Papers.arxiv_2103_13249.bernoulliRemainder`,
    `Papers.arxiv_2103_13249.bernoulliRemainder_def`,
    `Papers.arxiv_2103_13249.bernoulliRemainder_zero`,
    `Papers.arxiv_2103_13249.leibnizPartialSum_sq_add_bernoulliRemainder`,
`Papers.arxiv_2103_13249.oddSqPartialSum_eq_sq_add_bernoulliRemainder`,
    `Papers.arxiv_2103_13249.tendsto_bernoulliRemainder`:
    Nicolaus Bernoulli's remainder `y_N = Z_N - q_N^2` and limit `y_N → π^2 / 16`.
* `Papers.arxiv_2103_13249.estermannRemainder`,
    `Papers.arxiv_2103_13249.estermannRemainder_def`,
    `Papers.arxiv_2103_13249.estermannRemainder_zero`,
    `Papers.arxiv_2103_13249.two_mul_leibnizPartialSum_sq_add_estermannRemainder`,
    `Papers.arxiv_2103_13249.oddSqPartialSum_eq_two_mul_sq_add_estermannRemainder`,
`Papers.arxiv_2103_13249.estermannRemainder_eq_sum`,
    `Papers.arxiv_2103_13249.abs_estermannRemainder_le`,
`Papers.arxiv_2103_13249.tendsto_estermannRemainder`: Estermann's remainder `u_N = Z_N - 2 q_N^2`,
    exact
    representation in terms of alternating harmonic tails, quantitative bound
    `|u_N| ≤ 4 / √(N + 1)`, and convergence `u_N → 0`.
* `Papers.arxiv_2103_13249.tendsto_oddSqPartialSum`,
    `Papers.arxiv_2103_13249.hasSum_one_div_odd_sq`,
    `Papers.arxiv_2103_13249.tsum_one_div_odd_sq`:
    evaluation `∑_{k=0}^∞ 1 / (2k + 1)^2 = π^2 / 8`.
* `Papers.arxiv_2103_13249.tsum_one_div_nat_add_one_sq_sub_quarter`,
    `Papers.arxiv_2103_13249.riemannZeta_two_sub_quarter`,
    `Papers.arxiv_2103_13249.hasSum_basel_of_hasSum_odd_sq`,
    `Papers.arxiv_2103_13249.riemannZeta_two_of_hasSum_basel`: reusable parity reduction
    `ζ(2) - ζ(2) / 4` in real and `riemannZeta 2` forms and bridges to the
    Basel sum and `riemannZeta 2`.
* `Papers.arxiv_2103_13249.hasSum_basel_estermann`,
    `Papers.arxiv_2103_13249.tsum_one_div_nat_add_one_sq_estermann`,
`Papers.arxiv_2103_13249.riemannZeta_two_estermann`: Euler's Basel formula `∑_{k=1}^∞ 1 / k^2 =
    π^2 / 6` and
    `riemannZeta 2 = (π : ℂ)^2 / 6` proved via Estermann's method.

## Source correspondence

* Section 2 (`Basel13.tex`, lines 69–80, including Mengoli's `T_N`, `ζ(2) ≤ 2` at line 75, Jakob
  Bernoulli's Propositions XV and XVI, and Euler's Basel formula):
  `Papers.arxiv_2103_13249.mengoliPartialSum`,
  `Papers.arxiv_2103_13249.mengoliPartialSum_eq`,
  `Papers.arxiv_2103_13249.tendsto_mengoliPartialSum`,
  `Papers.arxiv_2103_13249.hasSum_mengoli`,
  `Papers.arxiv_2103_13249.summable_one_div_nat_add_one_sq`,
  `Papers.arxiv_2103_13249.tsum_one_div_nat_add_one_sq_le_two`,
  `Papers.arxiv_2103_13249.riemannZeta_two_eq_tsum_one_div_nat_add_one_sq`,
  `Papers.arxiv_2103_13249.riemannZeta_two_im`,
  `Papers.arxiv_2103_13249.riemannZeta_two_re_eq_tsum`,
  `Papers.arxiv_2103_13249.riemannZeta_two_re_le_two`,
  `Papers.arxiv_2103_13249.harmonicPartialSum`,
  `Papers.arxiv_2103_13249.tendsto_harmonicPartialSum_atTop`,
  `Papers.arxiv_2103_13249.not_summable_one_div_nat_add_one`,
  `Papers.arxiv_2103_13249.hasSum_basel_estermann`,
  `Papers.arxiv_2103_13249.riemannZeta_two_estermann`.
* Section 3 (`Basel13.tex`, lines 85–116), including `\label{odd_squares}` (line 93) and
  `\label{Euler2}` (line 97): `Papers.arxiv_2103_13249.oddSqPartialSum`,
  `Papers.arxiv_2103_13249.leibnizPartialSum`,
  `Papers.arxiv_2103_13249.bernoulliRemainder`,
  `Papers.arxiv_2103_13249.estermannRemainder`,
  `Papers.arxiv_2103_13249.tendsto_leibnizPartialSum`,
  `Papers.arxiv_2103_13249.tendsto_estermannRemainder`,
  `Papers.arxiv_2103_13249.tendsto_oddSqPartialSum`,
  `Papers.arxiv_2103_13249.hasSum_one_div_odd_sq`,
  `Papers.arxiv_2103_13249.tsum_one_div_odd_sq`,
  `Papers.arxiv_2103_13249.tendsto_bernoulliRemainder`,
  `Papers.arxiv_2103_13249.tsum_one_div_nat_add_one_sq_sub_quarter`,
  `Papers.arxiv_2103_13249.riemannZeta_two_sub_quarter`,
  `Papers.arxiv_2103_13249.hasSum_basel_of_hasSum_odd_sq`,
  `Papers.arxiv_2103_13249.riemannZeta_two_of_hasSum_basel`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13249

open Real

open Filter Finset
open scoped Topology

/-! ### Section 2: Mengoli's telescoping series and harmonic divergence -/

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (N + 1), f k = (∑ k ∈ Finset.Icc 1 N, f k) + f (N + 1) := by
  have h_eq : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h_not_mem : N + 1 ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
  rw [h_eq, Finset.sum_insert h_not_mem, add_comm]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_Icc_one_succ, ih, Finset.sum_range_succ]

/-- Mengoli's partial sum `T_N = ∑_{k=1}^N 2 / (k (k + 1))` of reciprocals of triangular
numbers. -/
noncomputable def mengoliPartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))

/-- Explicit sum definition of `mengoliPartialSum`. -/
lemma mengoliPartialSum_def (N : ℕ) :
    mengoliPartialSum N = ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  rfl

/-- At `N = 0`, Mengoli's partial sum `T_0` over `Icc 1 0` vanishes. -/
@[simp, grind =]
lemma mengoliPartialSum_zero : mengoliPartialSum 0 = 0 := by simp [mengoliPartialSum]

/-- One-step recurrence for `mengoliPartialSum`. -/
lemma mengoliPartialSum_succ (N : ℕ) :
    mengoliPartialSum (N + 1) =
      mengoliPartialSum N + (2 : ℝ) / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  rw [mengoliPartialSum, sum_Icc_one_succ, ← mengoliPartialSum]; push_cast; ring

/-- Partial-fraction decomposition `2 / (k (k + 1)) = 2 * (1 / k - 1 / (k + 1))` for `k ≥ 1`. -/
lemma two_div_mul_add_one_eq {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Partial-fraction rewrite `T_N = 2 * ∑_{k=1}^N (1 / k - 1 / (k + 1))` for Mengoli's partial
sums. -/
lemma mengoliPartialSum_eq_two_mul_sum_sub (N : ℕ) :
    mengoliPartialSum N = 2 * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  rw [mengoliPartialSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hk ↦ two_div_mul_add_one_eq (Finset.mem_Icc.mp hk).1

/-- Exact closed-form telescoping formula `T_N = 2 * (1 - 1 / (N + 1))` for Mengoli's partial
sums. -/
theorem mengoliPartialSum_eq (N : ℕ) :
    mengoliPartialSum N = 2 * (1 - 1 / ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [mengoliPartialSum_succ, ih]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]; field_simp; ring

private lemma tendsto_one_div_nat_add_one_zero :
    Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
  ((tendsto_atTop_add_const_right atTop (1 : ℝ)
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr
    fun N ↦ (one_div ((N : ℝ) + 1)).symm

/-- Mengoli's partial sums `T_N` converge to `2` as `N → ∞`. -/
theorem tendsto_mengoliPartialSum : Tendsto mengoliPartialSum atTop (𝓝 2) := by
  have h : Tendsto (fun N : ℕ ↦ 2 * (1 - 1 / ((N : ℝ) + 1))) atTop (𝓝 (2 * (1 - 0))) :=
    (tendsto_const_nhds.sub tendsto_one_div_nat_add_one_zero).const_mul 2
  rw [sub_zero, mul_one] at h
  exact h.congr fun N ↦ (mengoliPartialSum_eq N).symm

/-- Infinite series evaluation `∑_{k=0}^∞ 2 / ((k + 1)(k + 2)) = 2` of the reciprocals of
triangular numbers. -/
theorem hasSum_mengoli :
    HasSum (fun k : ℕ ↦ (2 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  refine tendsto_mengoliPartialSum.congr fun N ↦ ?_
  rw [mengoliPartialSum, sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- The elementary inequality `k^2 + k ≤ 2 * k^2` for all natural numbers `k`. -/
lemma sq_add_self_le_two_mul_sq (k : ℕ) :
    (k : ℝ) ^ 2 + (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
  rcases k with _ | n
  · simp
  · have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith

/-- Termwise comparison `1 / (k + 1)^2 ≤ 2 / ((k + 1)(k + 2))` between reciprocals of squares
and reciprocals of triangular numbers. -/
lemma one_div_nat_add_one_sq_le_two_div_mul (k : ℕ) :
    1 / ((k : ℝ) + 1) ^ 2 ≤ (2 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcmp := sq_add_self_le_two_mul_sq (k + 1)
  push_cast at hcmp; linarith

/-- Direct summability of `∑_{k=0}^∞ 1 / (k + 1)^2` over `ℝ` by comparison with Mengoli's
telescoping series. -/
theorem summable_one_div_nat_add_one_sq :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    one_div_nat_add_one_sq_le_two_div_mul hasSum_mengoli.summable

/-- Mengoli's upper bound `∑_{k=0}^∞ 1 / (k + 1)^2 ≤ 2` on the inverse-square series. -/
theorem tsum_one_div_nat_add_one_sq_le_two :
    (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 :=
  (summable_one_div_nat_add_one_sq.tsum_le_tsum
    one_div_nat_add_one_sq_le_two_div_mul hasSum_mengoli.summable).trans_eq hasSum_mengoli.tsum_eq

/-- Dirichlet-series identity `ζ(2) = ∑_{k=0}^∞ 1 / (k + 1)^2` as a real sum coerced to `ℂ`. -/
theorem riemannZeta_two_eq_tsum_one_div_nat_add_one_sq :
    riemannZeta 2 = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (2 : ℂ).re)]
  have hc : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (2 : ℂ))
      ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    have hreal := Complex.hasSum_ofReal.mpr summable_one_div_nat_add_one_sq.hasSum
    refine hreal.congr_fun fun n ↦ ?_
    have hpow : ((n : ℂ) + 1) ^ (2 : ℂ) = ((n : ℂ) + 1) ^ (2 : ℕ) := by
      exact_mod_cast Complex.cpow_natCast ((n : ℂ) + 1) 2
    rw [hpow]; push_cast; rfl
  exact hc.tsum_eq

/-- Imaginary part vanishing `(ζ(2)).im = 0`. -/
theorem riemannZeta_two_im : (riemannZeta 2).im = 0 := by
  rw [riemannZeta_two_eq_tsum_one_div_nat_add_one_sq, Complex.ofReal_im]

/-- Real part identity `(ζ(2)).re = ∑_{k=0}^∞ 1 / (k + 1)^2`. -/
theorem riemannZeta_two_re_eq_tsum :
    (riemannZeta 2).re = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [riemannZeta_two_eq_tsum_one_div_nat_add_one_sq, Complex.ofReal_re]

/-- Mengoli's upper bound `(ζ(2)).re ≤ 2` on the real value of `ζ(2)`. -/
theorem riemannZeta_two_re_le_two : (riemannZeta 2).re ≤ 2 := by
  rw [riemannZeta_two_re_eq_tsum]
  exact tsum_one_div_nat_add_one_sq_le_two

/-- The `N`-th harmonic partial sum `H_N = ∑_{k=1}^N 1 / k`. -/
noncomputable def harmonicPartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ)

/-- Explicit sum definition of `harmonicPartialSum`. -/
lemma harmonicPartialSum_def (N : ℕ) :
    harmonicPartialSum N = ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) := by
  rfl

/-- At `N = 0`, the harmonic partial sum `H_0` over `Icc 1 0` vanishes. -/
@[simp, grind =]
lemma harmonicPartialSum_zero : harmonicPartialSum 0 = 0 := by simp [harmonicPartialSum]

/-- One-step recurrence for `harmonicPartialSum`. -/
lemma harmonicPartialSum_succ (N : ℕ) :
    harmonicPartialSum (N + 1) = harmonicPartialSum N + 1 / ((N : ℝ) + 1) := by
  rw [harmonicPartialSum, sum_Icc_one_succ, ← harmonicPartialSum]; push_cast; ring

private lemma harmonicPartialSum_mono : Monotone harmonicPartialSum :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [harmonicPartialSum_succ]
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith

private lemma one_add_half_mul_le_harmonicPartialSum_two_pow (n : ℕ) :
    1 + (n : ℝ) / 2 ≤ harmonicPartialSum (2 ^ n) := by
  induction n with
  | zero => norm_num [harmonicPartialSum]
  | succ m ih =>
    have hsplit : harmonicPartialSum (2 ^ (m + 1)) =
        harmonicPartialSum (2 ^ m) +
          ∑ j ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      rw [harmonicPartialSum, sum_Icc_one_eq_sum_range, pow_succ, Nat.mul_two,
        Finset.sum_range_add, ← sum_Icc_one_eq_sum_range (fun k ↦ 1 / (k : ℝ)),
        ← harmonicPartialSum]
      exact congrArg (harmonicPartialSum (2 ^ m) + ·) (Finset.sum_congr rfl fun _ _ ↦ by
        push_cast; ring)
    have hblock : (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ m),
          1 / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
        intro j hj
        have hj' : j < 2 ^ m := Finset.mem_range.mp hj
        have hnat : 2 ^ m + j + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_two]; omega
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnat)
      calc
        (1 / 2 : ℝ) = (2 ^ m : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
        _ = ∑ _j ∈ Finset.range (2 ^ m), 1 / ((2 ^ (m + 1) : ℕ) : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum hterm
    rw [hsplit, Nat.cast_succ]; linarith

/-- Divergence of the harmonic partial sums `H_N = ∑_{k=1}^N 1 / k → +∞` as `N → ∞`. -/
theorem tendsto_harmonicPartialSum_atTop : Tendsto harmonicPartialSum atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * b)
  refine ⟨2 ^ n, fun N hN ↦ ?_⟩
  have hb : b ≤ 1 + (n : ℝ) / 2 := by linarith
  exact hb.trans ((one_add_half_mul_le_harmonicPartialSum_two_pow n).trans
    (harmonicPartialSum_mono hN))

/-- The harmonic series `∑_{k=0}^∞ 1 / (k + 1)` is not summable over `ℝ`. -/
theorem not_summable_one_div_nat_add_one :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  intro hsum
  have hconv : Tendsto harmonicPartialSum atTop (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1))) := by
    refine hsum.hasSum.tendsto_sum_nat.congr fun N ↦ ?_
    rw [harmonicPartialSum, sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_harmonicPartialSum_atTop _ hconv

/-! ### Section 3: Nicolaus Bernoulli (1738), Estermann (1947), and odd squares -/

/-- The odd-square partial sum `Z_N = ∑_{k=0}^N 1 / (2k + 1)^2`. -/
noncomputable def oddSqPartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), 1 / (2 * (k : ℝ) + 1) ^ 2

/-- Explicit sum definition of `oddSqPartialSum`. -/
lemma oddSqPartialSum_def (N : ℕ) :
    oddSqPartialSum N = ∑ k ∈ Finset.range (N + 1), 1 / (2 * (k : ℝ) + 1) ^ 2 := by
  rfl

/-- At `N = 0`, the initial odd-square partial sum `Z_0` equals `1`. -/
@[simp, grind =]
lemma oddSqPartialSum_zero : oddSqPartialSum 0 = 1 := by simp [oddSqPartialSum]

/-- One-step recurrence for `oddSqPartialSum`. -/
lemma oddSqPartialSum_succ (N : ℕ) :
    oddSqPartialSum (N + 1) = oddSqPartialSum N + 1 / (2 * ((N : ℝ) + 1) + 1) ^ 2 := by
  rw [oddSqPartialSum, Finset.sum_range_succ, ← oddSqPartialSum]; push_cast; rfl

/-- Leibniz's alternating partial sum `q_N = ∑_{k=0}^N (-1)^k / (2k + 1)`. -/
noncomputable def leibnizPartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

/-- Explicit sum definition of `leibnizPartialSum`. -/
lemma leibnizPartialSum_def (N : ℕ) :
    leibnizPartialSum N = ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
  rfl

/-- At `N = 0`, Leibniz's partial sum `q_0` equals `1`. -/
@[simp, grind =]
lemma leibnizPartialSum_zero : leibnizPartialSum 0 = 1 := by simp [leibnizPartialSum]

/-- One-step recurrence for `leibnizPartialSum`. -/
lemma leibnizPartialSum_succ (N : ℕ) :
    leibnizPartialSum (N + 1) =
      leibnizPartialSum N + (-1 : ℝ) ^ (N + 1) / (2 * ((N : ℝ) + 1) + 1) := by
  rw [leibnizPartialSum, Finset.sum_range_succ, ← leibnizPartialSum]; push_cast; rfl

/-- Nicolaus Bernoulli's remainder `y_N = Z_N - q_N^2` defined by `Z_N = q_N^2 + y_N`. -/
noncomputable def bernoulliRemainder (N : ℕ) : ℝ :=
  oddSqPartialSum N - leibnizPartialSum N ^ 2

/-- Explicit definition of `bernoulliRemainder`. -/
lemma bernoulliRemainder_def (N : ℕ) :
    bernoulliRemainder N = oddSqPartialSum N - leibnizPartialSum N ^ 2 := by
  rfl

/-- At `N = 0`, Nicolaus Bernoulli's remainder `y_0 = Z_0 - q_0^2` vanishes. -/
@[simp, grind =]
lemma bernoulliRemainder_zero : bernoulliRemainder 0 = 0 := by simp [bernoulliRemainder]

/-- Simplification `q_N^2 + y_N = Z_N` for Nicolaus Bernoulli's remainder. -/
@[simp, grind =]
lemma leibnizPartialSum_sq_add_bernoulliRemainder (N : ℕ) :
    leibnizPartialSum N ^ 2 + bernoulliRemainder N = oddSqPartialSum N := by
  simp [bernoulliRemainder]

/-- Nicolaus Bernoulli's decomposition `Z_N = q_N^2 + y_N`. -/
lemma oddSqPartialSum_eq_sq_add_bernoulliRemainder (N : ℕ) :
    oddSqPartialSum N = leibnizPartialSum N ^ 2 + bernoulliRemainder N :=
  (leibnizPartialSum_sq_add_bernoulliRemainder N).symm

/-- Estermann's remainder `u_N = Z_N - 2 q_N^2` defined by `Z_N = 2 q_N^2 + u_N`. -/
noncomputable def estermannRemainder (N : ℕ) : ℝ :=
  oddSqPartialSum N - 2 * leibnizPartialSum N ^ 2

/-- Explicit definition of `estermannRemainder`. -/
lemma estermannRemainder_def (N : ℕ) :
    estermannRemainder N = oddSqPartialSum N - 2 * leibnizPartialSum N ^ 2 := by
  rfl

/-- At `N = 0`, Estermann's remainder `u_0 = Z_0 - 2 q_0^2` equals `-1`. -/
@[simp, grind =]
lemma estermannRemainder_zero : estermannRemainder 0 = -1 := by norm_num [estermannRemainder]

/-- Simplification `2 q_N^2 + u_N = Z_N` for Estermann's remainder. -/
@[simp, grind =]
lemma two_mul_leibnizPartialSum_sq_add_estermannRemainder (N : ℕ) :
    2 * leibnizPartialSum N ^ 2 + estermannRemainder N = oddSqPartialSum N := by
  simp [estermannRemainder]

/-- Estermann's decomposition `Z_N = 2 q_N^2 + u_N`. -/
lemma oddSqPartialSum_eq_two_mul_sq_add_estermannRemainder (N : ℕ) :
    oddSqPartialSum N = 2 * leibnizPartialSum N ^ 2 + estermannRemainder N :=
  (two_mul_leibnizPartialSum_sq_add_estermannRemainder N).symm

/-- Convergence `q_N → π / 4` of Leibniz's alternating series for `π / 4`. -/
theorem tendsto_leibnizPartialSum : Tendsto leibnizPartialSum atTop (𝓝 (π / 4)) :=
  Real.tendsto_sum_pi_div_four.comp (tendsto_add_atTop_nat 1)

/-! #### Estermann's rigorous remainder identity and bound -/

private noncomputable def paritySign (m : ℤ) : ℝ :=
  if Even m then 1 else -1

private lemma paritySign_neg (m : ℤ) : paritySign (-m) = paritySign m := by simp [paritySign]

private lemma paritySign_sq (m : ℤ) : paritySign m * paritySign m = 1 := by
  by_cases h : Even m <;> simp [paritySign, h]

private lemma paritySign_sub (a b : ℤ) : paritySign (a - b) = paritySign a * paritySign b := by
  have hev : Even (a - b) ↔ (Even a ↔ Even b) := Int.even_sub
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [paritySign, hev, ha, hb]

private lemma paritySign_neg_one_sub (j : ℤ) : paritySign (-1 - j) = -paritySign j := by
  rw [paritySign_sub]
  have h1 : ¬ Even (-1 : ℤ) := by decide
  by_cases hj : Even j <;> simp [paritySign, h1, hj]

private lemma paritySign_natCast (m : ℕ) : paritySign (m : ℤ) = (-1 : ℝ) ^ m := by
  simp only [paritySign, Int.even_natCast]
  by_cases hm : Even m
  · simp [hm, Even.neg_one_pow hm]
  · simp [hm, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hm)]

private noncomputable def estermannCoeff (j : ℤ) : ℝ :=
  paritySign j / (2 * (j : ℝ) + 1)

private lemma two_mul_intCast_add_one_ne_zero (j : ℤ) : 2 * (j : ℝ) + 1 ≠ 0 := by
  intro h
  have hz : (2 * j + 1 : ℤ) = 0 := by exact_mod_cast h
  omega

private lemma estermannCoeff_neg_one_sub (j : ℤ) :
    estermannCoeff (-1 - j) = estermannCoeff j := by
  simp only [estermannCoeff, paritySign_neg_one_sub, Int.cast_sub, Int.cast_neg, Int.cast_one]
  have hden : 2 * (-1 - (j : ℝ)) + 1 = -(2 * (j : ℝ) + 1) := by ring
  rw [hden, neg_div_neg_eq]

private lemma estermannCoeff_natCast (k : ℕ) :
    estermannCoeff (k : ℤ) = (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
  simp [estermannCoeff, paritySign_natCast]

private lemma estermannCoeff_sq (j : ℤ) :
    estermannCoeff j ^ 2 = 1 / (2 * (j : ℝ) + 1) ^ 2 := by
  rw [estermannCoeff, div_pow, sq (paritySign j), paritySign_sq]

private def estermannInterval (N : ℕ) : Finset ℤ :=
  Finset.Icc (-((N : ℤ) + 1)) (N : ℤ)

private lemma sum_estermannInterval_eq (g : ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ estermannInterval N, g j =
      ∑ k ∈ Finset.range (N + 1), (g (-1 - (k : ℤ)) + g (k : ℤ)) := by
  induction N with
  | zero =>
    have hI0 : estermannInterval 0 = insert (-1 : ℤ) {0} := by
      ext x
      simp only [estermannInterval, Nat.cast_zero, zero_add, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    rw [hI0]; simp
  | succ n ih =>
    have hIn : estermannInterval (n + 1) =
        insert (-1 - ((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (estermannInterval n)) := by
      ext x
      simp only [estermannInterval, Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((n + 1 : ℕ) : ℤ) ∉ estermannInterval n := by
      simp only [estermannInterval, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hmem2 : -1 - ((n + 1 : ℕ) : ℤ) ∉ insert ((n + 1 : ℕ) : ℤ) (estermannInterval n) := by
      simp only [Finset.mem_insert, estermannInterval, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    rw [hIn, Finset.sum_insert hmem2, Finset.sum_insert hmem1,
      Finset.sum_range_succ _ (n + 1), ih]
    ring

private lemma sum_estermannInterval_coeff (N : ℕ) :
    ∑ j ∈ estermannInterval N, estermannCoeff j = 2 * leibnizPartialSum N := by
  rw [sum_estermannInterval_eq, leibnizPartialSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [estermannCoeff_neg_one_sub, estermannCoeff_natCast]; ring

private lemma sum_estermannInterval_coeff_sq (N : ℕ) :
    ∑ j ∈ estermannInterval N, estermannCoeff j ^ 2 = 2 * oddSqPartialSum N := by
  rw [sum_estermannInterval_eq, oddSqPartialSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [estermannCoeff_neg_one_sub, estermannCoeff_sq, Int.cast_natCast]; ring

private lemma estermannCoeff_mul_eq {j k : ℤ} (hjk : j ≠ k) :
    estermannCoeff j * estermannCoeff k =
      (paritySign (k - j) / (2 * ((k : ℝ) - (j : ℝ)))) *
        (1 / (2 * (j : ℝ) + 1) - 1 / (2 * (k : ℝ) + 1)) := by
  have hj := two_mul_intCast_add_one_ne_zero j
  have hk := two_mul_intCast_add_one_ne_zero k
  have hsub : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
  rw [estermannCoeff, estermannCoeff, paritySign_sub, mul_comm (paritySign k) (paritySign j)]
  field_simp; ring

private noncomputable def estermannKernel (j k : ℤ) : ℝ :=
  if k = j then 0 else paritySign (k - j) / ((k : ℝ) - (j : ℝ))

private lemma sum_erase_eq_sum_ite (s : Finset ℤ) (j : ℤ) (hj : j ∈ s) (f : ℤ → ℝ) :
    ∑ k ∈ s.erase j, f k = ∑ k ∈ s, if k = j then 0 else f k := by
  rw [← Finset.add_sum_erase s (fun k ↦ if k = j then 0 else f k) hj]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun _ hk ↦ by simp [Finset.ne_of_mem_erase hk]

private lemma four_mul_leibniz_sq_sub_two_mul_oddSq (N : ℕ) :
    4 * leibnizPartialSum N ^ 2 - 2 * oddSqPartialSum N =
      ∑ j ∈ estermannInterval N,
        (1 / (2 * (j : ℝ) + 1)) * ∑ k ∈ estermannInterval N, estermannKernel j k := by
  let s := estermannInterval N
  have hsq : (∑ j ∈ s, estermannCoeff j) ^ 2 = 4 * leibnizPartialSum N ^ 2 := by
    rw [sum_estermannInterval_coeff]; ring
  have hdiag : (∑ j ∈ s, estermannCoeff j) ^ 2 - ∑ j ∈ s, estermannCoeff j ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, if k = j then 0 else estermannCoeff j * estermannCoeff k := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ j ∈ s, (∑ k ∈ s, estermannCoeff j * estermannCoeff k) =
        estermannCoeff j ^ 2 +
          ∑ k ∈ s, if k = j then 0 else estermannCoeff j * estermannCoeff k := fun j hj ↦ by
      rw [← Finset.add_sum_erase s (fun k ↦ estermannCoeff j * estermannCoeff k) hj, sq,
        sum_erase_eq_sum_ite s j hj]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]; ring
  rw [← hsq, ← sum_estermannInterval_coeff_sq, hdiag]
  have hpf : (∑ j ∈ s, ∑ k ∈ s, if k = j then 0 else estermannCoeff j * estermannCoeff k) =
      (∑ j ∈ s, ∑ k ∈ s, (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * estermannKernel j k) +
        (∑ j ∈ s, ∑ k ∈ s, -(1 / 2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * estermannKernel j k) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j
    · simp [estermannKernel, hkj]
    · have hjk : j ≠ k := Ne.symm hkj
      have hj := two_mul_intCast_add_one_ne_zero j
      have hk := two_mul_intCast_add_one_ne_zero k
      have hsub : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj)
      simp only [estermannKernel, hkj, ↓reduceIte, estermannCoeff_mul_eq hjk]
      field_simp; ring
  have hsymm : (∑ j ∈ s, ∑ k ∈ s, -(1 / 2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * estermannKernel j k) =
      ∑ j ∈ s, ∑ k ∈ s, (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * estermannKernel j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [estermannKernel]
    · have hjk : j ≠ k := Ne.symm hkj
      simp only [estermannKernel, hkj, hjk, ↓reduceIte]
      have hsign : paritySign (j - k) = paritySign (k - j) := by rw [← paritySign_neg, neg_sub]
      have hsub : (j : ℝ) - (k : ℝ) = -((k : ℝ) - (j : ℝ)) := by ring
      rw [hsign, hsub, div_neg]; ring
  rw [hpf, hsymm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma estermannKernel_neg_one_sub (j k : ℤ) :
    estermannKernel (-1 - j) (-1 - k) = -estermannKernel j k := by
  by_cases hkj : k = j
  · subst hkj; simp [estermannKernel]
  · have hneg : -1 - k ≠ -1 - j := by omega
    simp only [estermannKernel, hkj, hneg, ↓reduceIte]
    have hdiff : (-1 - k) - (-1 - j) = -(k - j) := by omega
    have hcdiff : ((-1 - k : ℤ) : ℝ) - ((-1 - j : ℤ) : ℝ) = -((k : ℝ) - (j : ℝ)) := by
      push_cast; ring
    rw [hdiff, paritySign_neg, hcdiff, div_neg]

private lemma sum_estermannKernel_neg_one_sub (N : ℕ) (j : ℤ) :
    ∑ k ∈ estermannInterval N, estermannKernel (-1 - j) k =
      -∑ k ∈ estermannInterval N, estermannKernel j k := by
  rw [sum_estermannInterval_eq, sum_estermannInterval_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 := estermannKernel_neg_one_sub j (m : ℤ)
  have h2 := estermannKernel_neg_one_sub j (-1 - (m : ℤ))
  have hinv : -1 - (-1 - (m : ℤ)) = (m : ℤ) := by ring
  rw [hinv] at h2; linarith

private lemma sum_Icc_eq_sum_range_add (f : ℕ → ℝ) (a k : ℕ) :
    ∑ m ∈ Finset.Icc a (a + k), f m = ∑ i ∈ Finset.range (k + 1), f (a + i) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1)) = insert (a + (n + 1)) (Finset.Icc a (a + n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : a + (n + 1) ∉ Finset.Icc a (a + n) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem, Finset.sum_range_succ _ (n + 1), ih]; ring

private lemma sum_estermannKernel_natCast (N j : ℕ) (hj : j ≤ N) :
    ∑ k ∈ estermannInterval N, estermannKernel (j : ℤ) k =
      -∑ m ∈ Finset.Icc (N - j + 1) (N + j + 1), (-1 : ℝ) ^ m / (m : ℝ) := by
  let g : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)
  rw [sum_estermannInterval_eq, Finset.sum_add_distrib]
  have hneg_part : (∑ k ∈ Finset.range (N + 1), estermannKernel (j : ℤ) (-1 - (k : ℤ))) =
      -∑ k ∈ Finset.range (N + 1), g (j + k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (-1 - (k : ℤ)) ≠ (j : ℤ) := by omega
    simp only [estermannKernel, hne, ↓reduceIte, g]
    have hdiff : (-1 - (k : ℤ)) - (j : ℤ) = -(((j + k + 1 : ℕ) : ℤ)) := by omega
    have hcdiff : ((-1 - (k : ℤ) : ℤ) : ℝ) - ((j : ℤ) : ℝ) = -(((j + k + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hdiff, paritySign_neg, paritySign_natCast, hcdiff, div_neg]
  have hpos_part : (∑ k ∈ Finset.range (N + 1), estermannKernel (j : ℤ) (k : ℤ)) =
      (-∑ i ∈ Finset.range j, g i) + ∑ i ∈ Finset.range (N - j), g i := by
    have hN : N + 1 = j + ((N - j) + 1) := by omega
    rw [hN, Finset.sum_range_add, Finset.sum_range_succ']
    have hzero : estermannKernel (j : ℤ) ((j + 0 : ℕ) : ℤ) = 0 := by simp [estermannKernel]
    have hleft : (∑ x ∈ Finset.range j, estermannKernel (j : ℤ) (x : ℤ)) =
        -∑ i ∈ Finset.range j, g i := by
      rw [← Finset.sum_range_reflect (fun x ↦ estermannKernel (j : ℤ) (x : ℤ)) j,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < j := Finset.mem_range.mp hi
      have hne : ((j - 1 - i : ℕ) : ℤ) ≠ (j : ℤ) := by omega
      simp only [estermannKernel, hne, ↓reduceIte, g]
      have hdiff : ((j - 1 - i : ℕ) : ℤ) - (j : ℤ) = -(((i + 1 : ℕ) : ℤ)) := by omega
      have hcdiff : (((j - 1 - i : ℕ) : ℤ) : ℝ) - ((j : ℤ) : ℝ) = -(((i + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hdiff
      rw [hdiff, paritySign_neg, paritySign_natCast, hcdiff, div_neg]
    have hright : (∑ i ∈ Finset.range (N - j), estermannKernel (j : ℤ) ((j + (i + 1) : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range (N - j), g i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : ((j + (i + 1) : ℕ) : ℤ) ≠ (j : ℤ) := by omega
      simp only [estermannKernel, hne, ↓reduceIte, g]
      have hdiff : ((j + (i + 1) : ℕ) : ℤ) - (j : ℤ) = ((i + 1 : ℕ) : ℤ) := by omega
      have hcdiff : (((j + (i + 1) : ℕ) : ℤ) : ℝ) - ((j : ℤ) : ℝ) = ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast hdiff
      rw [hdiff, paritySign_natCast, hcdiff]
    rw [hzero, add_zero, hleft, hright]
  rw [hneg_part, hpos_part]
  have hcomb : (∑ i ∈ Finset.range j, g i) + (∑ k ∈ Finset.range (N + 1), g (j + k)) =
      (∑ i ∈ Finset.range (N - j), g i) +
        ∑ i ∈ Finset.range (2 * j + 1), g (N - j + i) := by
    rw [← Finset.sum_range_add, ← Finset.sum_range_add]
    have hlen : j + (N + 1) = (N - j) + (2 * j + 1) := by omega
    rw [hlen]
  have hIcc : ∑ i ∈ Finset.range (2 * j + 1), g (N - j + i) =
      ∑ m ∈ Finset.Icc (N - j + 1) (N + j + 1), (-1 : ℝ) ^ m / (m : ℝ) := by
    have hend : N + j + 1 = (N - j + 1) + 2 * j := by omega
    rw [hend, sum_Icc_eq_sum_range_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g]
    have hidx : N - j + i + 1 = N - j + 1 + i := by omega
    rw [hidx]
  linarith

/-- Estermann's exact representation of `u_N = Z_N - 2 q_N^2` as a weighted sum of alternating
harmonic tails. -/
theorem estermannRemainder_eq_sum (N : ℕ) :
    estermannRemainder N =
      ∑ j ∈ Finset.range (N + 1),
        (1 / (2 * (j : ℝ) + 1)) *
          ∑ m ∈ Finset.Icc (N - j + 1) (N + j + 1), (-1 : ℝ) ^ m / (m : ℝ) := by
  have hmain := four_mul_leibniz_sq_sub_two_mul_oddSq N
  rw [sum_estermannInterval_eq] at hmain
  have hdouble : (∑ k ∈ Finset.range (N + 1),
      ((1 / (2 * ((-1 - (k : ℤ) : ℤ) : ℝ) + 1)) *
          (∑ m ∈ estermannInterval N, estermannKernel (-1 - (k : ℤ)) m) +
        (1 / (2 * ((k : ℤ) : ℝ) + 1)) *
          (∑ m ∈ estermannInterval N, estermannKernel (k : ℤ) m))) =
      -2 * ∑ j ∈ Finset.range (N + 1),
        (1 / (2 * (j : ℝ) + 1)) *
          ∑ m ∈ Finset.Icc (N - j + 1) (N + j + 1), (-1 : ℝ) ^ m / (m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [sum_estermannKernel_neg_one_sub, sum_estermannKernel_natCast N j hj_le]
    have hden : 2 * ((-1 - (j : ℤ) : ℤ) : ℝ) + 1 = -(2 * (j : ℝ) + 1) := by push_cast; ring
    rw [hden, Int.cast_natCast, div_neg]; ring
  rw [hdouble] at hmain
  rw [estermannRemainder]; linarith

private noncomputable def alternatingBlock (a k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i / ((a + i : ℕ) : ℝ)

private lemma alternatingBlock_bounds :
    ∀ k a : ℕ, 1 ≤ a → 0 ≤ alternatingBlock a k ∧ alternatingBlock a k ≤ 1 / (a : ℝ)
  | 0, a, _ => by
    simp only [alternatingBlock, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.add_zero]
    exact ⟨by positivity, le_rfl⟩
  | 1, a, ha => by
    simp only [alternatingBlock, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero, pow_one, Nat.add_zero]
    have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hle : 1 / (((a + 1 : ℕ) : ℝ)) ≤ 1 / (a : ℝ) :=
      one_div_le_one_div_of_le ha0 (by push_cast; linarith)
    have hpos : (0 : ℝ) ≤ 1 / (((a + 1 : ℕ) : ℝ)) := by positivity
    have hneg : (-1 : ℝ) / (((a + 1 : ℕ) : ℝ)) = -(1 / (((a + 1 : ℕ) : ℝ))) := by ring
    rw [hneg]; exact ⟨by linarith, by linarith⟩
  | k + 2, a, ha => by
    have hrec : alternatingBlock a (k + 2) =
        1 / (a : ℝ) - 1 / (((a + 1 : ℕ) : ℝ)) + alternatingBlock (a + 2) k := by
      rw [alternatingBlock, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, Nat.add_zero]
      have h1 : (-1 : ℝ) ^ (0 + 1) / (((a + (0 + 1) : ℕ) : ℝ)) = -1 / (((a + 1 : ℕ) : ℝ)) := by
        norm_num
      have hshift : (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (i + 1 + 1) /
          (((a + (i + 1 + 1) : ℕ) : ℝ))) = alternatingBlock (a + 2) k := by
        rw [alternatingBlock]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpow : (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := by rw [pow_succ, pow_succ]; ring
        have hidx : a + (i + 1 + 1) = a + 2 + i := by omega
        rw [hpow, hidx]
      rw [h1, hshift]; ring
    obtain ⟨hlo, hhi⟩ := alternatingBlock_bounds k (a + 2) (by omega)
    have h12 : 1 / (((a + 1 : ℕ) : ℝ)) ≤ 1 / (a : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (by push_cast; linarith)
    have h23 : 1 / (((a + 2 : ℕ) : ℝ)) ≤ 1 / (((a + 1 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    rw [hrec]; exact ⟨by linarith, by linarith⟩

private lemma abs_sum_Icc_alternating_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |∑ m ∈ Finset.Icc a b, (-1 : ℝ) ^ m / (m : ℝ)| ≤ 1 / (a : ℝ) := by
  have heq : (∑ m ∈ Finset.Icc a b, (-1 : ℝ) ^ m / (m : ℝ)) =
      (-1 : ℝ) ^ a * alternatingBlock a (b - a) := by
    have hb : b = a + (b - a) := by omega
    nth_rw 1 [hb]
    rw [sum_Icc_eq_sum_range_add, alternatingBlock, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add, mul_div_assoc]
  obtain ⟨hlo, hhi⟩ := alternatingBlock_bounds (b - a) a ha
  rw [heq, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hlo]; exact hhi

private lemma one_div_le_two_mul_sqrt_sub (m : ℕ) (hm : 1 ≤ m) :
    1 / (m : ℝ) ≤ 2 * (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hdiff_sq : (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * (√(m : ℝ) + √((m - 1 : ℕ) : ℝ)) = 1 := by
    have hsq1 : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    have hsq2 : √((m - 1 : ℕ) : ℝ) ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    nlinarith
  have hsqrt_ge_one : (1 : ℝ) ≤ √(m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hsqrt_le_self : √(m : ℝ) ≤ (m : ℝ) := by
    have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hsum_le : √(m : ℝ) + √((m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hle : √((m - 1 : ℕ) : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt hm1_le
    linarith
  have hdiff_nonneg : 0 ≤ √(m : ℝ) - √((m - 1 : ℕ) : ℝ) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hm1_le)
  rw [div_le_iff₀ hm_pos]; nlinarith

private lemma harmonicPartialSum_le_two_mul_sqrt (M : ℕ) :
    harmonicPartialSum M ≤ 2 * √(M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [harmonicPartialSum_succ]
    have hstep := one_div_le_two_mul_sqrt_sub (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hstep
    have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]; linarith

/-- Quantitative upper bound `|u_N| ≤ 4 / √(N + 1)` on Estermann's remainder. -/
theorem abs_estermannRemainder_le (N : ℕ) :
    |estermannRemainder N| ≤ 4 / √((N : ℝ) + 1) := by
  have hstep1 : |estermannRemainder N| ≤
      ∑ j ∈ Finset.range (N + 1),
        1 / ((2 * (j : ℝ) + 1) * ((N - j + 1 : ℕ) : ℝ)) := by
    rw [estermannRemainder_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpos : 0 ≤ 1 / (2 * (j : ℝ) + 1) := by positivity
    rw [abs_mul, abs_of_nonneg hpos]
    have htail := abs_sum_Icc_alternating_le (a := N - j + 1) (b := N + j + 1)
      (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left htail hpos).trans_eq (one_div_mul_one_div _ _)
  have hstep2 : (∑ j ∈ Finset.range (N + 1),
        1 / ((2 * (j : ℝ) + 1) * ((N - j + 1 : ℕ) : ℝ))) ≤
      (2 / (2 * (N : ℝ) + 3)) *
        ∑ j ∈ Finset.range (N + 1),
          (1 / ((j : ℝ) + 1) + 1 / ((N - j + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_cast : ((N - j + 1 : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hj_le, Nat.cast_one]
    have hpf : 1 / ((2 * (j : ℝ) + 1) * ((N - j + 1 : ℕ) : ℝ)) =
        (1 / (2 * (N : ℝ) + 3)) *
          (2 / (2 * (j : ℝ) + 1) + 1 / ((N - j + 1 : ℕ) : ℝ)) := by
      have hd1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : ((N - j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd3 : 2 * (N : ℝ) + 3 ≠ 0 := by positivity
      rw [hsub_cast] at hd2 ⊢; field_simp; ring
    have hj_cmp : 2 / (2 * (j : ℝ) + 1) ≤ 2 * (1 / ((j : ℝ) + 1)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hrem_cmp : 1 / ((N - j + 1 : ℕ) : ℝ) ≤ 2 * (1 / ((N - j + 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) ≤ 1 / ((N - j + 1 : ℕ) : ℝ) := by positivity
      linarith
    rw [hpf]
    have hsum_le : 2 / (2 * (j : ℝ) + 1) + 1 / ((N - j + 1 : ℕ) : ℝ) ≤
        2 * (1 / ((j : ℝ) + 1) + 1 / ((N - j + 1 : ℕ) : ℝ)) := by linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hharm_eval : (∑ j ∈ Finset.range (N + 1),
        (1 / ((j : ℝ) + 1) + 1 / ((N - j + 1 : ℕ) : ℝ))) =
      2 * harmonicPartialSum (N + 1) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.range (N + 1), 1 / ((j : ℝ) + 1)) = harmonicPartialSum (N + 1) := by
      rw [harmonicPartialSum, sum_Icc_one_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
    have h2 : (∑ j ∈ Finset.range (N + 1), 1 / ((N - j + 1 : ℕ) : ℝ)) =
        harmonicPartialSum (N + 1) := by
      rw [← h1, ← Finset.sum_range_reflect (fun j ↦ 1 / ((j : ℝ) + 1)) (N + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hidx : N + 1 - 1 - j = N - j := by omega
      rw [hidx]; push_cast; rfl
    rw [h1, h2]; ring
  have hstep3 : (2 / (2 * (N : ℝ) + 3)) * (2 * harmonicPartialSum (N + 1)) ≤
      8 * √((N : ℝ) + 1) / (2 * (N : ℝ) + 3) := by
    have hsqrt := harmonicPartialSum_le_two_mul_sqrt (N + 1)
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at hsqrt
    have h2sqrt : 2 * harmonicPartialSum (N + 1) ≤ 4 * √((N : ℝ) + 1) := by linarith
    exact (mul_le_mul_of_nonneg_left h2sqrt (by positivity)).trans_eq (by ring)
  have hstep4 : 8 * √((N : ℝ) + 1) / (2 * (N : ℝ) + 3) ≤ 4 / √((N : ℝ) + 1) := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsq : √((N : ℝ) + 1) * √((N : ℝ) + 1) = (N : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hden_le : 8 * √((N : ℝ) + 1) / (2 * (N : ℝ) + 3) ≤
        8 * √((N : ℝ) + 1) / (2 * ((N : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have heq : 8 * √((N : ℝ) + 1) / (2 * ((N : ℝ) + 1)) = 4 / √((N : ℝ) + 1) := by
      have hsqrt_ne : √((N : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN1)
      have h2N1_ne : 2 * ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp; nlinarith
    exact hden_le.trans_eq heq
  rw [hharm_eval] at hstep2
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Estermann's remainder `u_N = Z_N - 2 q_N^2` converges to `0` as `N → ∞`. -/
theorem tendsto_estermannRemainder : Tendsto estermannRemainder atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound_tendsto : Tendsto (fun N : ℕ ↦ 4 / √((N : ℝ) + 1)) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun N : ℕ ↦ √((N : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Pi.inv_apply, mul_zero, div_eq_mul_inv] using
      (hsqrt_atTop.inv_tendsto_atTop).const_mul (4 : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound_tendsto
  simpa only [Real.norm_eq_abs] using abs_estermannRemainder_le N

/-- Convergence `Z_N → π^2 / 8` of the odd-square partial sums. -/
theorem tendsto_oddSqPartialSum : Tendsto oddSqPartialSum atTop (𝓝 (π ^ 2 / 8)) := by
  have hlim : Tendsto (fun N ↦ 2 * leibnizPartialSum N ^ 2 + estermannRemainder N)
      atTop (𝓝 (2 * (π / 4) ^ 2 + 0)) :=
    ((tendsto_leibnizPartialSum.pow 2).const_mul 2).add tendsto_estermannRemainder
  have hval : 2 * (π / 4) ^ 2 + 0 = π ^ 2 / 8 := by ring
  rw [hval] at hlim
  exact hlim.congr fun N ↦ (oddSqPartialSum_eq_two_mul_sq_add_estermannRemainder N).symm

/-- Infinite series evaluation `∑_{k=0}^∞ 1 / (2k + 1)^2 = π^2 / 8` of reciprocals of odd
squares. -/
theorem hasSum_one_div_odd_sq :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  exact (tendsto_add_atTop_iff_nat 1).mp tendsto_oddSqPartialSum

/-- Topological sum evaluation `∑' k : ℕ, 1 / (2k + 1)^2 = π^2 / 8`. -/
theorem tsum_one_div_odd_sq :
    (∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 2) = π ^ 2 / 8 :=
  hasSum_one_div_odd_sq.tsum_eq

/-- Nicolaus Bernoulli's remainder `y_N = Z_N - q_N^2` converges to `π^2 / 16` as `N → ∞`. -/
theorem tendsto_bernoulliRemainder : Tendsto bernoulliRemainder atTop (𝓝 (π ^ 2 / 16)) := by
  have hlim : Tendsto (fun N ↦ oddSqPartialSum N - leibnizPartialSum N ^ 2)
      atTop (𝓝 (π ^ 2 / 8 - (π / 4) ^ 2)) :=
    tendsto_oddSqPartialSum.sub (tendsto_leibnizPartialSum.pow 2)
  have hval : π ^ 2 / 8 - (π / 4) ^ 2 = π ^ 2 / 16 := by ring
  rwa [hval] at hlim

/-! ### Parity reduction and reusable bridges to `riemannZeta 2` -/

/-- Parity reduction `(∑' k, 1 / (k + 1)^2) - (1 / 4) * (∑' k, 1 / (k + 1)^2) =
∑' k, 1 / (2k + 1)^2`, proved from summability of the inverse-square series without assuming the
value of `ζ(2)`. -/
theorem tsum_one_div_nat_add_one_sq_sub_quarter :
    (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) -
      (1 / 4 : ℝ) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) =
      ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 2 := by
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have ha : Summable a := summable_one_div_nat_add_one_sq
  have heven : Summable (fun k : ℕ ↦ a (2 * k)) :=
    ha.comp_injective fun _ _ h ↦ Nat.mul_left_cancel zero_lt_two h
  have hodd : Summable (fun k : ℕ ↦ a (2 * k + 1)) :=
    ha.comp_injective fun _ _ h ↦ Nat.mul_left_cancel zero_lt_two (Nat.succ.inj h)
  have hsplit : (∑' k : ℕ, a k) = (∑' k : ℕ, a (2 * k)) + ∑' k : ℕ, a (2 * k + 1) :=
    (tsum_even_add_odd heven hodd).symm
  have heven_eq : (fun k : ℕ ↦ a (2 * k)) = fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2 := by
    ext k; simp only [a]; push_cast; rfl
  have hodd_eq : (∑' k : ℕ, a (2 * k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, a k := by
    have hterm : (fun k : ℕ ↦ a (2 * k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) * a k := by
      ext k; simp only [a]; push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : 2 * (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [hterm, tsum_mul_left]
  rw [heven_eq, hodd_eq] at hsplit; linarith

/-- Complex parity reduction `ζ(2) - (1 / 4) * ζ(2) = ∑_{k=0}^∞ 1 / (2k + 1)^2` deduced from
`riemannZeta_two_eq_tsum_one_div_nat_add_one_sq` and
`tsum_one_div_nat_add_one_sq_sub_quarter`. -/
theorem riemannZeta_two_sub_quarter :
    riemannZeta 2 - (1 / 4 : ℂ) * riemannZeta 2 = ∑' k : ℕ, 1 / (2 * (k : ℂ) + 1) ^ 2 := by
  have hodd_sum : Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) := by
    have heven : Summable (fun k : ℕ ↦ 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2) :=
      summable_one_div_nat_add_one_sq.comp_injective
        fun _ _ h ↦ Nat.mul_left_cancel zero_lt_two h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using heven
  have hodd_c : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℂ) + 1) ^ 2)
      ((∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr hodd_sum.hasSum).congr_fun fun k ↦ ?_
    push_cast; rfl
  rw [riemannZeta_two_eq_tsum_one_div_nat_add_one_sq, hodd_c.tsum_eq,
    ← tsum_one_div_nat_add_one_sq_sub_quarter]
  push_cast; ring

/-- Reusable parity-reduction bridge: any proof of `HasSum (fun k ↦ 1 / (2k + 1)^2) (π^2 / 8)`
yields Euler's Basel sum `HasSum (fun k ↦ 1 / (k + 1)^2) (π^2 / 6)`. -/
theorem hasSum_basel_of_hasSum_odd_sq
    (h : HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8)) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have hrel := tsum_one_div_nat_add_one_sq_sub_quarter
  rw [h.tsum_eq] at hrel
  have hval : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) = π ^ 2 / 6 := by linarith
  exact hval ▸ summable_one_div_nat_add_one_sq.hasSum

/-- Reusable Dirichlet-series bridge: any proof of `HasSum (fun k ↦ 1 / (k + 1)^2) (π^2 / 6)`
over `ℝ` yields `riemannZeta 2 = (π : ℂ)^2 / 6` via the convergent Dirichlet series for `ζ(s)`
at `s = 2`. -/
theorem riemannZeta_two_of_hasSum_basel
    (h : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6)) :
    riemannZeta 2 = (π : ℂ) ^ 2 / 6 := by
  have hre : 1 < (2 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hc : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (2 : ℂ)) ((π : ℂ) ^ 2 / 6) := by
    have hreal : HasSum (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1) ^ 2 : ℝ)) : ℂ))
        (((π ^ 2 / 6 : ℝ) : ℂ)) := Complex.hasSum_ofReal.mpr h
    refine (hreal.congr_fun fun n ↦ ?_).trans_eq (by push_cast; rfl)
    have hpow : ((n : ℂ) + 1) ^ (2 : ℂ) = ((n : ℂ) + 1) ^ (2 : ℕ) := by
      exact_mod_cast Complex.cpow_natCast ((n : ℂ) + 1) 2
    rw [hpow]; push_cast; rfl
  exact hc.tsum_eq

/-- Euler's Basel series `∑_{k=0}^∞ 1 / (k + 1)^2 = π^2 / 6` established unconditionally from
Estermann's evaluation of the odd-squares series and parity reduction. -/
theorem hasSum_basel_estermann :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) :=
  hasSum_basel_of_hasSum_odd_sq hasSum_one_div_odd_sq

/-- Topological sum form `(∑' k : ℕ, 1 / (k + 1)^2) = π^2 / 6` of Euler's Basel identity
proved via Estermann's method. -/
theorem tsum_one_div_nat_add_one_sq_estermann :
    (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) = π ^ 2 / 6 :=
  hasSum_basel_estermann.tsum_eq

/-- Euler's Basel formula `riemannZeta 2 = (π : ℂ)^2 / 6` established unconditionally from
Estermann's proof and Dirichlet series evaluation. -/
theorem riemannZeta_two_estermann : riemannZeta 2 = (π : ℂ) ^ 2 / 6 :=
  riemannZeta_two_of_hasSum_basel hasSum_basel_estermann

end Papers.arxiv_2103_13249
