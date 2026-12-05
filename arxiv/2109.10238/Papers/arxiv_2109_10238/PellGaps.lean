/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat,
"Distribution of Square-Prime Numbers", arXiv:2109.10238v4,
https://arxiv.org/abs/2109.10238 (Missouri J. Math. Sci. 34(1): 121-126, 2022,
DOI: 10.35834/2022/3401121). Original paper copyright (c) 2021 Raghavendra N. Bhat,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties per Section 5 (https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2109_10238.Defs

import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.NormNum.Prime

/-!
# General Pell Equations, Square-Prime Differences, and Infinitude of SP Twins

This module formalizes the Diophantine Pell-equation construction for differences of Square-Prime
(SP) numbers and the unconditional infinitude of SP twins from Raghavendra N. Bhat,
*Distribution of Square-Prime Numbers* (`arXiv:2109.10238v4`).

Given an integer $d > 0$ that is not a perfect square and a nonzero integer $m$, any single
solution $(x_0, y_0)$ to the general Pell equation $x^2 - d y^2 = m$ generates infinitely many
solutions via multiplication in $\mathbb{Z}[\sqrt{d}]$ by powers of the fundamental solution of
$u^2 - d v^2 = 1$ (`SquarePrime.infinite_generalPell_solutions`). When two square-prime numbers
$p_2 b^2$ and $p_1 a^2$ with *distinct* primes $p_1 \ne p_2$ satisfy $p_2 b^2 + g = p_1 a^2$
($g > 0$), multiplying by $p_1$ produces a solvable non-square Pell equation
$x^2 - (p_1 p_2) y^2 = p_1 g$ (`SquarePrime.infinite_pellForm_solutions`). Every solution has
$p_1 \mid x$ (`SquarePrime.dvd_x_of_pellForm`), and descending via $x = p_1 k$ yields infinitely
many pairs $(u, v)$ of square-prime numbers with difference $v - u = g$
(`SquarePrime.infinite_sp_pairs_of_distinct_primes` and
`SquarePrime.infinite_sp_pairs_of_areConsecutiveSP_distinct_primes`). Specializing to the base pair
$(27, 28) = (3 \cdot 3^2, 7 \cdot 2^2)$ establishes unconditionally that there are infinitely many
SP twins (`SquarePrime.infinite_setOf_isSPTwin`, `SquarePrime.infinite_consecutiveSP_gap_one`).

## Main declarations

- **General Pell equation engine and prime-product discriminant**:
  `SquarePrime.infinite_generalPell_solutions`,
  `SquarePrime.not_isSquare_mul_of_prime_ne`,
  `SquarePrime.dvd_x_of_pellForm`,
  `SquarePrime.infinite_pellForm_solutions`.
- **Infinitude of square-prime pairs with prescribed difference (distinct primes)**:
  `SquarePrime.infinite_sp_pairs_of_distinct_primes`,
  `SquarePrime.infinite_sp_pairs_of_areConsecutiveSP_distinct_primes`,
  `SquarePrime.pell_hypotheses_27_28`,
  `SquarePrime.pell_hypotheses_32_44`.
- **Unconditional infinitude of square-prime twins**:
  `SquarePrime.infinite_setOf_isSPTwin`,
  `SquarePrime.infinite_consecutiveSP_gap_one`.
- **Boundary analysis and explicit counterexamples**:
  `SquarePrime.areConsecutiveSP_578_588`,
  `SquarePrime.isSPGap_10`,
  `SquarePrime.finite_pellForm_equal_primes_two_ten`,
  `SquarePrime.finite_equal_prime_sp_diff_ten`,
  `SquarePrime.areConsecutiveSP_32_44`,
  `SquarePrime.isSPGap_12`,
  `SquarePrime.isSquarePrime_36992`,
  `SquarePrime.isSquarePrime_37004`,
  `SquarePrime.pellForm_638_136_solution`,
  `SquarePrime.pellForm_32_44_not_areConsecutiveSP`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.10238v4`):
- Section 4, Mordell citation (line 175): `SquarePrime.infinite_generalPell_solutions`.
- Section 4, Equation (4.1) and divisibility descent (lines 176–188):
  `SquarePrime.not_isSquare_mul_of_prime_ne`, `SquarePrime.dvd_x_of_pellForm`,
  `SquarePrime.infinite_pellForm_solutions`.
- Section 4, third result (lines 170–189):
  `SquarePrime.infinite_sp_pairs_of_distinct_primes`,
  `SquarePrime.infinite_sp_pairs_of_areConsecutiveSP_distinct_primes`.
- Section 4, SP twins corollary (line 191):
  `SquarePrime.infinite_setOf_isSPTwin`, `SquarePrime.infinite_consecutiveSP_gap_one`.

## Formalization Notes

Two statement and proof discrepancies in Section 4 (`arXiv:2109.10238v4`, lines 170–189) are
recorded and analyzed with explicit counterexamples:
1. **Distinct-prime hypothesis in the scaled Pell equation**: Gauss's result on the general Pell
   equation $x^2 - d y^2 = m$ (Mordell, *Diophantine Equations*, Chapter 8, p. 57) requires $d$ not
   to be a perfect square. In the scaled equation $x^2 - (P_1 P_2) y^2 = P_1 g$ (line 184), if
   $P_1 = P_2$ then $d = P_1^2$ is a square and $(x - P_1 y)(x + P_1 y) = P_1 g$ has only finitely
   many integer solutions for $g > 0$. For instance, $g = 10$ is a genuine SP gap witnessed by the
   consecutive pair $(578, 588) = (2 \cdot 17^2, 3 \cdot 14^2)$
   (`SquarePrime.areConsecutiveSP_578_588`, `SquarePrime.isSPGap_10`), and
   $(8, 18) = (2 \cdot 2^2, 2 \cdot 3^2)$ are SP numbers with difference $10$, yet
   $x^2 - 4 y^2 = 20$ has only finitely many integer solutions
   (`SquarePrime.finite_pellForm_equal_primes_two_ten`,
   `SquarePrime.finite_equal_prime_sp_diff_ten`). Requiring $p_1 \ne p_2$ ensures $p_1 p_2$ is
   non-square (`SquarePrime.not_isSquare_mul_of_prime_ne`). (Note also a minor display typo at line
   180, where $P_1 a^2 - (P_1 P_2) b^2 = P_1 g$ stands for $P_1^2 a^2 - (P_1 P_2) b^2 = P_1 g$
   before setting $x = P_1 a$ in line 184.)
2. **Difference $g$ versus consecutive SP gap $g$**: Descending solutions of
   $x^2 - (p_1 p_2) y^2 = p_1 g$ yields SP pairs $(p_2 y^2, p_1 k^2)$ whose *difference* is $g$,
   not necessarily *consecutive* SP pairs with *gap* $g$ when $g > 1$, because intermediate SP
   numbers with other prime factors can lie strictly between $p_2 y^2$ and $p_1 k^2$. Specifically,
   $(32, 44) = (2 \cdot 4^2, 11 \cdot 2^2)$ is a consecutive SP pair with gap $g = 12$ and distinct
   primes $11 \ne 2$ (`SquarePrime.areConsecutiveSP_32_44`), and the Pell solution
   $(x, y) = (638, 136)$ to $x^2 - 22 y^2 = 132$ (`SquarePrime.pellForm_638_136_solution`) produces
   the SP pair $(36992, 37004) = (2 \cdot 136^2, 11 \cdot 58^2)$ of difference $12$, which is not
   consecutive because $36999 = 4111 \cdot 3^2$ is an SP number strictly between them
   (`SquarePrime.pellForm_32_44_not_areConsecutiveSP`). For $g = 1$, difference $1$ and gap $1$
   coincide (`SquarePrime.areConsecutiveSP_succ_iff`), so the infinitude of SP twins holds
   unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2109_10238

namespace SquarePrime

/-! ### General Pell equation engine and Equation (4.1) -/

private lemma pell_pow_x_strictMonoOn {d : ℤ} {u : Pell.Solution₁ d}
    (hu : Pell.IsFundamental u) :
    StrictMonoOn (fun n : ℕ ↦ (u ^ n).x) (Set.Ici 1) := by
  have hd_pos : 0 < d := hu.d_pos
  intro m hm n hn hmn
  have h1m : 1 ≤ m := hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hy_lt : (u ^ (m' + 1 : ℕ)).y < (u ^ (n' + 1 : ℕ)).y := by
    have hlt_z : ((m' + 1 : ℕ) : ℤ) < ((n' + 1 : ℕ) : ℤ) := by exact_mod_cast hmn
    simpa only [zpow_natCast] using hu.y_strictMono hlt_z
  have hy_pos_m : 0 < (u ^ (m' + 1)).y :=
    Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 m'
  have hx_pos_m : 0 < (u ^ (m' + 1)).x :=
    Pell.Solution₁.x_pow_pos hu.x_pos (m' + 1)
  have hx_pos_n : 0 < (u ^ (n' + 1)).x :=
    Pell.Solution₁.x_pow_pos hu.x_pos (n' + 1)
  have hsq_lt : (u ^ (m' + 1)).x ^ 2 < (u ^ (n' + 1)).x ^ 2 := by
    rw [(u ^ (m' + 1)).prop_x, (u ^ (n' + 1)).prop_x]
    have hysq : (u ^ (m' + 1)).y ^ 2 < (u ^ (n' + 1)).y ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- Positive-quadrant Pell orbit of a base solution `(x₀, y₀)` to `x ^ 2 - d * y ^ 2 = m` with
`x₀ ≥ 0`, `y₀ ≥ 0`, and `x₀ + y₀ > 0`: multiplying by powers `u ^ (n + 1)` of a fundamental
solution `u` produces solutions `(xₙ, yₙ)` with `xₙ > x₀`, strictly increasing `yₙ > y₀`, and
`yₙ > n`. -/
private lemma exists_infinite_pos_generalPell_orbit {d m x₀ y₀ : ℤ} (hd_pos : 0 < d)
    (hd_sq : ¬ IsSquare d) (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hxy_pos : 0 < x₀ + y₀)
    (hsol : x₀ ^ 2 - d * y₀ ^ 2 = m) :
    ∃ f : ℕ → ℤ × ℤ,
      StrictMono (fun n ↦ (f n).2) ∧
      ∀ n : ℕ, x₀ < (f n).1 ∧ y₀ < (f n).2 ∧ (n : ℤ) < (f n).2 ∧
        (f n).1 ^ 2 - d * (f n).2 ^ 2 = m := by
  obtain ⟨u, hu⟩ := Pell.IsFundamental.exists_of_not_isSquare hd_pos hd_sq
  let f : ℕ → ℤ × ℤ := fun n ↦
    (x₀ * (u ^ (n + 1)).x + d * y₀ * (u ^ (n + 1)).y,
     x₀ * (u ^ (n + 1)).y + y₀ * (u ^ (n + 1)).x)
  have hf_strict : StrictMono (fun n ↦ (f n).2) := by
    intro i j hij
    dsimp only [f]
    have hy_lt : (u ^ (i + 1)).y < (u ^ (j + 1)).y := by
      have hlt_z : ((i + 1 : ℕ) : ℤ) < ((j + 1 : ℕ) : ℤ) := by omega
      simpa only [zpow_natCast] using hu.y_strictMono hlt_z
    have hx_lt : (u ^ (i + 1)).x < (u ^ (j + 1)).x :=
      pell_pow_x_strictMonoOn hu (by simp : 1 ≤ i + 1) (by simp : 1 ≤ j + 1) (by omega)
    rcases hx₀.eq_or_lt with rfl | hx₀_pos
    · have hy₀_pos : 0 < y₀ := by omega
      nlinarith
    · nlinarith
  have hux_gt1 : ∀ n : ℕ, 1 < (u ^ (n + 1)).x := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [zero_add, pow_one] using hu.1
    · have hmono : (u ^ 1).x < (u ^ (n + 1)).x :=
        pell_pow_x_strictMonoOn hu (by simp : 1 ≤ 1) (by omega : 1 ≤ n + 1) (by omega : 1 < n + 1)
      rw [pow_one] at hmono
      exact lt_trans hu.1 hmono
  have hf_y_gt_y0 : ∀ n : ℕ, y₀ < (f n).2 := by
    intro n
    dsimp only [f]
    have hux : 1 < (u ^ (n + 1)).x := hux_gt1 n
    have huy : 0 < (u ^ (n + 1)).y := Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 n
    rcases hy₀.eq_or_lt with rfl | hy₀_pos
    · have hx₀_pos : 0 < x₀ := by omega
      have hterm : 0 < x₀ * (u ^ (n + 1)).y := mul_pos hx₀_pos huy
      linarith
    · have hterm1 : 0 ≤ x₀ * (u ^ (n + 1)).y := mul_nonneg hx₀ huy.le
      have hterm2 : y₀ < y₀ * (u ^ (n + 1)).x := lt_mul_of_one_lt_right hy₀_pos hux
      linarith
  have hf_y_gt : ∀ n : ℕ, (n : ℤ) < (f n).2 := by
    intro n
    induction n with
    | zero =>
      have := hf_y_gt_y0 0
      simpa using lt_of_le_of_lt hy₀ this
    | succ n ih =>
      have hstep : (f n).2 < (f (n + 1)).2 := hf_strict (Nat.lt_succ_self n)
      push_cast
      omega
  refine ⟨f, hf_strict, fun n ↦ ⟨?_, hf_y_gt_y0 n, hf_y_gt n, ?_⟩⟩
  · dsimp only [f]
    have hux : 1 < (u ^ (n + 1)).x := hux_gt1 n
    have huy : 0 < (u ^ (n + 1)).y := Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 n
    rcases hx₀.eq_or_lt with rfl | hx₀_pos
    · have hy₀_pos : 0 < y₀ := by omega
      have hdy : 0 < d * y₀ := mul_pos hd_pos hy₀_pos
      have hterm : 0 < d * y₀ * (u ^ (n + 1)).y := mul_pos hdy huy
      linarith
    · have hdy : 0 ≤ d * y₀ := mul_nonneg hd_pos.le hy₀
      have hterm2 : 0 ≤ d * y₀ * (u ^ (n + 1)).y := mul_nonneg hdy huy.le
      have hterm1 : x₀ < x₀ * (u ^ (n + 1)).x := lt_mul_of_one_lt_right hx₀_pos hux
      linarith
  · dsimp only [f]
    have hu_eq : (u ^ (n + 1)).x ^ 2 = 1 + d * (u ^ (n + 1)).y ^ 2 := (u ^ (n + 1)).prop_x
    calc
      (x₀ * (u ^ (n + 1)).x + d * y₀ * (u ^ (n + 1)).y) ^ 2 -
          d * (x₀ * (u ^ (n + 1)).y + y₀ * (u ^ (n + 1)).x) ^ 2
        = (x₀ ^ 2 - d * y₀ ^ 2) * (u ^ (n + 1)).x ^ 2 +
            (d * y₀ ^ 2 - x₀ ^ 2) * (d * (u ^ (n + 1)).y ^ 2) := by ring
      _ = (x₀ ^ 2 - d * y₀ ^ 2) * (1 + d * (u ^ (n + 1)).y ^ 2) +
            (d * y₀ ^ 2 - x₀ ^ 2) * (d * (u ^ (n + 1)).y ^ 2) := by rw [hu_eq]
      _ = x₀ ^ 2 - d * y₀ ^ 2 := by ring
      _ = m := hsol

/-- Gauss's theorem on the general Pell equation: if `d > 0` is not a perfect square and `m ≠ 0`,
then the Diophantine equation `x ^ 2 - d * y ^ 2 = m` has infinitely many integer solutions `(x, y)`
whenever it has at least one integer solution. -/
theorem infinite_generalPell_solutions {d m : ℤ} (hd_pos : 0 < d) (hd_sq : ¬ IsSquare d)
    (hm : m ≠ 0) (hsol : ∃ x₀ y₀ : ℤ, x₀ ^ 2 - d * y₀ ^ 2 = m) :
    {(x, y) : ℤ × ℤ | x ^ 2 - d * y ^ 2 = m}.Infinite := by
  rcases hsol with ⟨x₀, y₀, hxy₀⟩
  have habs_sol : |x₀| ^ 2 - d * |y₀| ^ 2 = m := by
    rwa [sq_abs, sq_abs]
  have habs_pos : 0 < |x₀| + |y₀| := by
    by_contra hle
    have hx0 : x₀ = 0 := by
      have := abs_nonneg x₀
      have := abs_nonneg y₀
      exact abs_eq_zero.mp (by omega)
    have hy0 : y₀ = 0 := by
      have := abs_nonneg x₀
      have := abs_nonneg y₀
      exact abs_eq_zero.mp (by omega)
    rw [hx0, hy0] at hxy₀
    norm_num at hxy₀
    exact hm hxy₀.symm
  obtain ⟨f, hf_strict, hf_spec⟩ :=
    exists_infinite_pos_generalPell_orbit hd_pos hd_sq (abs_nonneg x₀) (abs_nonneg y₀)
      habs_pos habs_sol
  refine (Set.infinite_range_of_injective (f := f) ?_).mono ?_
  · intro i j hij
    exact hf_strict.injective (congr_arg Prod.snd hij)
  · rintro _ ⟨n, rfl⟩
    exact (hf_spec n).2.2.2

/-- The product of two distinct prime numbers, viewed in `ℤ`, is never a perfect square. -/
theorem not_isSquare_mul_of_prime_ne {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) : ¬ IsSquare ((p₁ * p₂ : ℕ) : ℤ) := by
  rintro ⟨z, hz⟩
  have hnat : p₁ * p₂ = z.natAbs * z.natAbs := by
    have h1 := congr_arg Int.natAbs hz
    rwa [Int.natAbs_natCast, Int.natAbs_mul] at h1
  have hdvd : p₁ ∣ z.natAbs * z.natAbs := ⟨p₂, hnat.symm⟩
  obtain ⟨k, hk⟩ := hp₁.dvd_mul.mp hdvd |>.elim id id
  rw [hk] at hnat
  have hp2_eq : p₂ = p₁ * k ^ 2 := by
    have hmul : p₁ * p₂ = p₁ * (p₁ * k ^ 2) := by
      calc
        p₁ * p₂ = p₁ * k * (p₁ * k) := hnat
        _ = p₁ * (p₁ * k ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp₁.pos hmul
  have hp1_dvd_p2 : p₁ ∣ p₂ := ⟨k ^ 2, hp2_eq⟩
  rcases hp₂.eq_one_or_self_of_dvd p₁ hp1_dvd_p2 with rfl | rfl
  · exact Nat.not_prime_one hp₁
  · exact hne rfl

/-- Divisibility descent for the scaled Pell equation `x ^ 2 - (p₁ * p₂) * y ^ 2 = p₁ * g`: for
any prime `p₁`, every integer solution `(x, y)` satisfies `(p₁ : ℤ) ∣ x`. -/
theorem dvd_x_of_pellForm {p₁ p₂ g : ℕ} {x y : ℤ} (hp₁ : p₁.Prime)
    (h : x ^ 2 - (p₁ * p₂ : ℤ) * y ^ 2 = (p₁ * g : ℤ)) : (p₁ : ℤ) ∣ x := by
  have hdvd_sq : (p₁ : ℤ) ∣ x ^ 2 :=
    ⟨(p₂ : ℤ) * y ^ 2 + (g : ℤ), by linarith⟩
  have hp₁_nat : p₁ ∣ x.natAbs * x.natAbs := by
    rw [← Int.natAbs_mul, ← sq]
    exact Int.natCast_dvd.mp hdvd_sq
  have hp₁_abs : p₁ ∣ x.natAbs := hp₁.dvd_mul.mp hp₁_nat |>.elim id id
  exact Int.natCast_dvd.mpr hp₁_abs

/-- If two square-prime numbers `p₂ * b ^ 2` and `p₁ * a ^ 2` with distinct primes `p₁ ≠ p₂` and
bases `a, b ≥ 2` have positive difference `g` (`p₂ * b ^ 2 + g = p₁ * a ^ 2`), then there are
infinitely many pairs `(u, v)` of square-prime numbers satisfying `v = u + g`. -/
theorem infinite_sp_pairs_of_distinct_primes {p₁ p₂ a b g : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : 0 < g)
    (heq : p₂ * b ^ 2 + g = p₁ * a ^ 2) :
    {(u, v) : ℕ × ℕ | IsSquarePrime u ∧ IsSquarePrime v ∧ v = u + g}.Infinite := by
  have hd_pos : 0 < (p₁ * p₂ : ℤ) := by
    exact_mod_cast Nat.mul_pos hp₁.pos hp₂.pos
  have hd_sq : ¬ IsSquare (p₁ * p₂ : ℤ) := by
    simpa only [Nat.cast_mul] using not_isSquare_mul_of_prime_ne hp₁ hp₂ hne
  have hm_ne : (p₁ * g : ℤ) ≠ 0 := by
    have hpg_pos : 0 < p₁ * g := Nat.mul_pos hp₁.pos hg
    exact_mod_cast hpg_pos.ne'
  have hsol₀ : ((p₁ : ℤ) * (a : ℤ)) ^ 2 - (p₁ * p₂ : ℤ) * (b : ℤ) ^ 2 = (p₁ * g : ℤ) := by
    have heq_z : (p₂ : ℤ) * (b : ℤ) ^ 2 + (g : ℤ) = (p₁ : ℤ) * (a : ℤ) ^ 2 := by
      exact_mod_cast heq
    nlinarith
  have hx₀_pos : 0 < (p₁ : ℤ) * (a : ℤ) + (b : ℤ) := by
    by_contra hle
    have hpa_nn : 0 ≤ (p₁ : ℤ) * (a : ℤ) := by positivity
    have hb_nn : 0 ≤ (b : ℤ) := by positivity
    have hpa0 : (p₁ : ℤ) * (a : ℤ) = 0 := by linarith
    have hb0 : (b : ℤ) = 0 := by linarith
    have hpg0 : (p₁ * g : ℤ) = 0 := by
      rw [← hsol₀, hpa0, hb0]
      ring
    exact hm_ne hpg0
  obtain ⟨f, hf_strict, hf_spec⟩ :=
    exists_infinite_pos_generalPell_orbit hd_pos hd_sq (by positivity) (by positivity)
      hx₀_pos hsol₀
  let pairOf : ℕ → ℕ × ℕ := fun n ↦
    let y := (f n).2.toNat
    (p₂ * y ^ 2, p₂ * y ^ 2 + g)
  refine (Set.infinite_range_of_injective (f := pairOf) ?_).mono ?_
  · intro i j hij
    have hu_eq : p₂ * ((f i).2.toNat) ^ 2 = p₂ * ((f j).2.toNat) ^ 2 :=
      congr_arg Prod.fst hij
    have hsq_eq : ((f i).2.toNat) ^ 2 = ((f j).2.toNat) ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hp₂.pos hu_eq
    have hy_nat_eq : (f i).2.toNat = (f j).2.toNat :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) hsq_eq
    have hy_i_nonneg : 0 ≤ (f i).2 := le_of_lt (lt_of_le_of_lt (by positivity) (hf_spec i).2.1)
    have hy_j_nonneg : 0 ≤ (f j).2 := le_of_lt (lt_of_le_of_lt (by positivity) (hf_spec j).2.1)
    have hy_eq : (f i).2 = (f j).2 := by
      have hcast : ((f i).2.toNat : ℤ) = ((f j).2.toNat : ℤ) :=
        congr_arg Nat.cast hy_nat_eq
      rwa [Int.toNat_of_nonneg hy_i_nonneg, Int.toNat_of_nonneg hy_j_nonneg] at hcast
    exact hf_strict.injective hy_eq
  · rintro _ ⟨n, rfl⟩
    dsimp only [pairOf]
    set x := (f n).1
    set y := (f n).2
    have hx_gt : (p₁ : ℤ) * (a : ℤ) < x := (hf_spec n).1
    have hy_gt : (b : ℤ) < y := (hf_spec n).2.1
    have hxy_pell : x ^ 2 - (p₁ * p₂ : ℤ) * y ^ 2 = (p₁ * g : ℤ) := (hf_spec n).2.2.2
    have hb_ge2_z : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hy_ge2_z : (2 : ℤ) ≤ y := by linarith
    set yN : ℕ := y.toNat
    have hyN_cast : (yN : ℤ) = y := Int.toNat_of_nonneg (by linarith)
    have hyN_ge2 : 2 ≤ yN := by exact_mod_cast (hyN_cast.symm ▸ hy_ge2_z)
    obtain ⟨k, hk⟩ := dvd_x_of_pellForm hp₁ hxy_pell
    have hp₁_pos_z : 0 < (p₁ : ℤ) := by exact_mod_cast hp₁.pos
    have ha_ge2_z : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hk_gt_a : (a : ℤ) < k := by
      rw [hk] at hx_gt
      exact lt_of_mul_lt_mul_left hx_gt hp₁_pos_z.le
    have hk_ge2_z : (2 : ℤ) ≤ k := by linarith
    set kN : ℕ := k.toNat
    have hkN_cast : (kN : ℤ) = k := Int.toNat_of_nonneg (by linarith)
    have hkN_ge2 : 2 ≤ kN := by exact_mod_cast (hkN_cast.symm ▸ hk_ge2_z)
    have hdesc_z : (p₁ : ℤ) * (kN : ℤ) ^ 2 - (p₂ : ℤ) * (yN : ℤ) ^ 2 = (g : ℤ) := by
      rw [hkN_cast, hyN_cast]
      apply mul_left_cancel₀ hp₁_pos_z.ne'
      calc
        (p₁ : ℤ) * ((p₁ : ℤ) * k ^ 2 - (p₂ : ℤ) * y ^ 2)
          = ((p₁ : ℤ) * k) ^ 2 - (p₁ * p₂ : ℤ) * y ^ 2 := by ring
        _ = x ^ 2 - (p₁ * p₂ : ℤ) * y ^ 2 := by rw [← hk]
        _ = (p₁ * g : ℤ) := hxy_pell
    have hdesc_nat : p₂ * yN ^ 2 + g = p₁ * kN ^ 2 := by
      have hcast : ((p₂ * yN ^ 2 + g : ℕ) : ℤ) = ((p₁ * kN ^ 2 : ℕ) : ℤ) := by
        push_cast
        linarith
      exact Int.ofNat.inj hcast
    refine ⟨isSquarePrime_mul_sq hp₂ hyN_ge2, ?_, rfl⟩
    rw [hdesc_nat]
    exact isSquarePrime_mul_sq hp₁ hkN_ge2

/-- Whenever two square-prime numbers `p₂ * b ^ 2` and `p₁ * a ^ 2` with distinct primes `p₁ ≠ p₂`
and bases `a, b ≥ 2` satisfy `p₂ * b ^ 2 + g = p₁ * a ^ 2` with `g > 0`, the scaled Pell equation
`x ^ 2 - (p₁ * p₂) * y ^ 2 = p₁ * g` has infinitely many integer solutions. -/
theorem infinite_pellForm_solutions {p₁ p₂ a b g : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : 0 < g)
    (heq : p₂ * b ^ 2 + g = p₁ * a ^ 2) :
    {(x, y) : ℤ × ℤ | x ^ 2 - (p₁ * p₂ : ℤ) * y ^ 2 = (p₁ * g : ℤ)}.Infinite := by
  have hd_pos : 0 < (p₁ * p₂ : ℤ) := by
    exact_mod_cast Nat.mul_pos hp₁.pos hp₂.pos
  have hd_sq : ¬ IsSquare (p₁ * p₂ : ℤ) := by
    simpa only [Nat.cast_mul] using not_isSquare_mul_of_prime_ne hp₁ hp₂ hne
  have hm_ne : (p₁ * g : ℤ) ≠ 0 := by
    have hpg_pos : 0 < p₁ * g := Nat.mul_pos hp₁.pos hg
    exact_mod_cast hpg_pos.ne'
  have ha_pos : 0 < (a : ℤ) := lt_of_lt_of_le (by decide : (0 : ℤ) < 2) (by exact_mod_cast ha)
  have hb_pos : 0 < (b : ℤ) := lt_of_lt_of_le (by decide : (0 : ℤ) < 2) (by exact_mod_cast hb)
  have hp₁_pos : 0 < (p₁ : ℤ) := by exact_mod_cast hp₁.pos
  have hsol₀ : ((p₁ : ℤ) * (a : ℤ)) ^ 2 - (p₁ * p₂ : ℤ) * (b : ℤ) ^ 2 = (p₁ * g : ℤ) := by
    have heq_z : (p₂ : ℤ) * (b : ℤ) ^ 2 + (g : ℤ) = (p₁ : ℤ) * (a : ℤ) ^ 2 := by
      exact_mod_cast heq
    nlinarith
  obtain ⟨f, hf_strict, hf_spec⟩ :=
    exists_infinite_pos_generalPell_orbit hd_pos hd_sq
      (mul_pos hp₁_pos ha_pos).le hb_pos.le (add_pos (mul_pos hp₁_pos ha_pos) hb_pos) hsol₀
  refine (Set.infinite_range_of_injective (f := f) ?_).mono ?_
  · intro i j hij
    exact hf_strict.injective (congr_arg Prod.snd hij)
  · rintro _ ⟨n, rfl⟩
    exact (hf_spec n).2.2.2

/-- Specialization to consecutive square-prime pairs: if `m` and `n` are consecutive square-prime
numbers (`AreConsecutiveSP m n`) whose prime factors `p₂` (`m = p₂ * b ^ 2`) and `p₁`
(`n = p₁ * a ^ 2`) are distinct (`p₁ ≠ p₂`), then there are infinitely many square-prime pairs
`(u, v)` with difference `n - m`. -/
theorem infinite_sp_pairs_of_areConsecutiveSP_distinct_primes {m n p₁ p₂ a b : ℕ}
    (hcons : AreConsecutiveSP m n) (hp₁ : p₁.Prime) (ha : 2 ≤ a) (hn : n = p₁ * a ^ 2)
    (hp₂ : p₂.Prime) (hb : 2 ≤ b) (hm : m = p₂ * b ^ 2) (hne : p₁ ≠ p₂) :
    {(u, v) : ℕ × ℕ | IsSquarePrime u ∧ IsSquarePrime v ∧ v = u + (n - m)}.Infinite := by
  have hlt : m < n := hcons.lt
  have hg : 0 < n - m := Nat.sub_pos_of_lt hlt
  have heq : p₂ * b ^ 2 + (n - m) = p₁ * a ^ 2 := by
    rw [← hm, ← hn, Nat.add_sub_of_le hlt.le]
  exact infinite_sp_pairs_of_distinct_primes hp₁ hp₂ hne ha hb hg heq

/-! ### Unconditional infinitude of square-prime twins -/

/-- Unconditional infinitude of square-prime twins: infinitely many natural numbers `n` satisfy
`IsSPTwin n` (both `n` and `n + 1` are square-prime). -/
theorem infinite_setOf_isSPTwin : {n : ℕ | IsSPTwin n}.Infinite := by
  have hpairs :
      {(u, v) : ℕ × ℕ | IsSquarePrime u ∧ IsSquarePrime v ∧ v = u + 1}.Infinite :=
    infinite_sp_pairs_of_distinct_primes (p₁ := 7) (p₂ := 3) (a := 2) (b := 3) (g := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hinj :
      Set.InjOn Prod.fst {(u, v) : ℕ × ℕ | IsSquarePrime u ∧ IsSquarePrime v ∧ v = u + 1} := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
    subst hu
    exact Prod.ext rfl (h₁.2.2.trans h₂.2.2.symm)
  refine (hpairs.image hinj).mono ?_
  rintro n ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, rfl⟩
  exact (isSPTwin_def u).mpr ⟨hu, hv⟩

/-- Unconditional infinitude of consecutive square-prime pairs of gap `1`: infinitely many pairs
`(u, v)` satisfy `AreConsecutiveSP u v` and `v - u = 1`. -/
theorem infinite_consecutiveSP_gap_one :
    {(u, v) : ℕ × ℕ | AreConsecutiveSP u v ∧ v - u = 1}.Infinite := by
  refine (infinite_setOf_isSPTwin.image (f := fun n : ℕ ↦ (n, n + 1)) ?_).mono ?_
  · intro m _ n _ hmn
    exact congr_arg Prod.fst hmn
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨areConsecutiveSP_succ_iff.mpr hn, Nat.add_sub_cancel_left n 1⟩

/-! ### Boundary analysis, joint hypothesis checks, and counterexamples -/

/-- Joint non-vacuity check on `(27, 28) = (3 * 3 ^ 2, 7 * 2 ^ 2)` (`g = 1`): all hypotheses of
`infinite_sp_pairs_of_areConsecutiveSP_distinct_primes` hold simultaneously. -/
theorem pell_hypotheses_27_28 :
    AreConsecutiveSP 27 28 ∧ Nat.Prime 7 ∧ 2 ≤ 2 ∧ 28 = 7 * 2 ^ 2 ∧
      Nat.Prime 3 ∧ 2 ≤ 3 ∧ 27 = 3 * 3 ^ 2 ∧ 7 ≠ 3 :=
  ⟨areConsecutiveSP_27_28, by decide, by decide, rfl, by decide, by decide, rfl, by decide⟩

/-- `32 = 2 * 4 ^ 2` and `44 = 11 * 2 ^ 2` are consecutive square-prime numbers (gap `12`). -/
theorem areConsecutiveSP_32_44 : AreConsecutiveSP 32 44 := by decide

/-- `12` occurs as a square-prime gap, witnessed by the consecutive pair `(32, 44)`. -/
theorem isSPGap_12 : IsSPGap 12 :=
  isSPGap_iff_exists_add.mpr ⟨32, areConsecutiveSP_32_44⟩

/-- Joint non-vacuity check on `(32, 44) = (2 * 4 ^ 2, 11 * 2 ^ 2)` (`g = 12`): all hypotheses of
`infinite_sp_pairs_of_areConsecutiveSP_distinct_primes` hold simultaneously. -/
theorem pell_hypotheses_32_44 :
    AreConsecutiveSP 32 44 ∧ Nat.Prime 11 ∧ 2 ≤ 2 ∧ 44 = 11 * 2 ^ 2 ∧
      Nat.Prime 2 ∧ 2 ≤ 4 ∧ 32 = 2 * 4 ^ 2 ∧ 11 ≠ 2 :=
  ⟨areConsecutiveSP_32_44, by decide, by decide, rfl, by decide, by decide, rfl, by decide⟩

/-- `578 = 2 * 17 ^ 2` and `588 = 3 * 14 ^ 2` are consecutive square-prime numbers (gap `10`). -/
theorem areConsecutiveSP_578_588 : AreConsecutiveSP 578 588 := by decide

/-- `10` occurs as a square-prime gap, witnessed by the consecutive pair `(578, 588)`. -/
theorem isSPGap_10 : IsSPGap 10 :=
  isSPGap_iff_exists_add.mpr ⟨578, areConsecutiveSP_578_588⟩

/-- Equal-prime failure of the scaled Pell equation `x ^ 2 - (p₁ * p₂) * y ^ 2 = p₁ * g`: although
`g = 10` is a genuine square-prime gap (`isSPGap_10`) and `8 = 2 * 2 ^ 2`, `18 = 2 * 3 ^ 2` are
square-prime numbers with difference `10` giving the solution `(6, 2)` to
`x ^ 2 - (2 * 2) * y ^ 2 = 2 * 10`, the equal-prime equation `x ^ 2 - 4 * y ^ 2 = 20` has only
finitely many integer solutions. -/
theorem finite_pellForm_equal_primes_two_ten :
    {(x, y) : ℤ × ℤ | x ^ 2 - (2 * 2 : ℤ) * y ^ 2 = (2 * 10 : ℤ)}.Finite := by
  refine ((Set.finite_Icc (-20 : ℤ) 20).prod (Set.finite_Icc (-10 : ℤ) 10)).subset ?_
  rintro ⟨x, y⟩ (hxy : x ^ 2 - (2 * 2 : ℤ) * y ^ 2 = (2 * 10 : ℤ))
  have hfac : (x - 2 * y) * (x + 2 * y) = 20 := by linarith
  have habs_mul : |x - 2 * y| * |x + 2 * y| = 20 := by
    rw [← abs_mul, hfac]
    rfl
  have hpos1 : 1 ≤ |x - 2 * y| := by
    by_contra h0
    have hz : |x - 2 * y| = 0 := by
      have := abs_nonneg (x - 2 * y)
      omega
    rw [hz, zero_mul] at habs_mul
    omega
  have hpos2 : 1 ≤ |x + 2 * y| := by
    by_contra h0
    have hz : |x + 2 * y| = 0 := by
      have := abs_nonneg (x + 2 * y)
      omega
    rw [hz, mul_zero] at habs_mul
    omega
  have hle1 : |x - 2 * y| ≤ 20 := by nlinarith
  have hle2 : |x + 2 * y| ≤ 20 := by nlinarith
  rw [abs_le] at hle1 hle2
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- Equal-prime square-prime pairs `(2 * y ^ 2, 2 * k ^ 2)` with difference `10` form a finite set:
there are only finitely many `(k, y) : ℕ × ℕ` with `2 ≤ k`, `2 ≤ y`, and
`2 * y ^ 2 + 10 = 2 * k ^ 2`. -/
theorem finite_equal_prime_sp_diff_ten :
    {(k, y) : ℕ × ℕ | 2 ≤ k ∧ 2 ≤ y ∧ 2 * y ^ 2 + 10 = 2 * k ^ 2}.Finite := by
  refine ((Finset.Icc 2 5 ×ˢ Finset.Icc 2 5).finite_toSet).subset ?_
  rintro ⟨k, y⟩ ⟨hk, hy, heq⟩
  have hky : y < k := by nlinarith
  have hdiff : (k - y) * (k + y) = 5 := by
    have hk_le : y ≤ k := hky.le
    zify [hk_le] at heq ⊢
    linarith
  have hsub_pos : 1 ≤ k - y := by omega
  have hadd_le : k + y ≤ 5 := by nlinarith
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

/-- `36992 = 2 * 136 ^ 2` is square-prime. -/
theorem isSquarePrime_36992 : IsSquarePrime 36992 :=
  show IsSquarePrime (2 * 136 ^ 2) from isSquarePrime_mul_sq Nat.prime_two (by decide)

/-- `37004 = 11 * 58 ^ 2` is square-prime. -/
theorem isSquarePrime_37004 : IsSquarePrime 37004 :=
  show IsSquarePrime (11 * 58 ^ 2) from isSquarePrime_mul_sq (by decide) (by decide)

/-- `(x, y) = (638, 136)` (`638 = 11 * 58`) solves the scaled Pell equation
`x ^ 2 - (11 * 2) * y ^ 2 = 11 * 12` associated with the consecutive square-prime pair
`(32, 44) = (2 * 4 ^ 2, 11 * 2 ^ 2)` of gap `g = 12`. -/
theorem pellForm_638_136_solution :
    (638 : ℤ) ^ 2 - (11 * 2 : ℤ) * (136 : ℤ) ^ 2 = (11 * 12 : ℤ) ∧
      (638 : ℤ) = 11 * 58 := by
  decide

/-- Counterexample showing that descending solutions of `x ^ 2 - (p₁ * p₂) * y ^ 2 = p₁ * g`
preserves difference `g` rather than consecutive gap `g`: starting from the consecutive pair
`(32, 44) = (2 * 4 ^ 2, 11 * 2 ^ 2)` of gap `g = 12`, the Pell solution `(x, y) = (638, 136)` to
`x ^ 2 - (11 * 2) * y ^ 2 = 11 * 12` (`638 = 11 * 58`) yields the square-prime pair `(36992, 37004)`
with difference `12`, which is not consecutive because `36999 = 4111 * 3 ^ 2` is a square-prime
number strictly between `36992` and `37004`. -/
theorem pellForm_32_44_not_areConsecutiveSP :
    IsSquarePrime 36992 ∧ IsSquarePrime 37004 ∧ 37004 - 36992 = 12 ∧
      ¬ AreConsecutiveSP 36992 37004 := by
  refine ⟨isSquarePrime_36992, isSquarePrime_37004, by decide, fun hcons ↦ ?_⟩
  have h4111 : Nat.Prime 4111 := by norm_num
  have hmid : IsSquarePrime 36999 :=
    show IsSquarePrime (4111 * 3 ^ 2) from isSquarePrime_mul_sq h4111 (by decide)
  exact hcons.not_isSquarePrime_between (by decide : 36992 < 36999) (by decide : 36999 < 37004) hmid

end SquarePrime

end Papers.arxiv_2109_10238
