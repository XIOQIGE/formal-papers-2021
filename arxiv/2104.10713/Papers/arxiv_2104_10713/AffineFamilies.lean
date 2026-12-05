module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Schwob, Peter Shiue, Rama
   Venkat, "Novel Theorems and Algorithms Relating to the Collatz Conjecture", arXiv:2104.10713,
   https://arxiv.org/abs/2104.10713. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2104_10713.Basic

import Mathlib.Tactic.Ring

/-!
# Affine Families, Step-Count Reductions, and Residue-Class Descents

This module formalizes the affine Collatz recurrence $a_{n+1} = (3b + 1)a_n + b$, its power-of-four
specialization $a_{n+1} = 4^k a_n + (4^k - 1)/3$, the $2k + j$ reaching-$1$ step-count theorem,
the geometric series family $(4^{k+1} - 1)/3 = \sum_{i=0}^k 4^i$, residue-class descent bounds in
$3, 6, 8, 11, 13$ steps, and geometric-progression applications on the canonical classical Collatz
map `Nat.collatzClassicStep`.

Every declaration in this module is proved unconditionally under standard Lean axioms (zero
`sorry`, zero custom axioms, zero `native_decide`).

## Main declarations

- `affineRecurrence`, `affineRecurrence_zero`, `affineRecurrence_one`, `affineRecurrence_succ`,
  `affineRecurrence_add_one`: affine Collatz sequence $a_{n+1} = (3b + 1)a_n + b$ for $n \ge 1$.
- `theorem_2_1_i`, `theorem_2_1_ii`, `theorem_2_1_i_ge_two`, `theorem_2_1_ii_ge_two`,
  `theorem_2_1_i_affineRecurrence`, `theorem_2_1_ii_affineRecurrence`: multiplicative Collatz
  identities $T(a_{n+1}) = (3b + 1)T(a_n)$ and $T(a_{n+1}) = (3b + 1)^n T(a_1)$.
- `corollary_2_2_i`, `corollary_2_2_ii`: specialization to $a_{n+1} = 4^k a_n + (4^k - 1)/3$ for
  all $k \ge 0$ (deduced from the $3b + 1$ law for $k \ge 1$ and directly for $k = 0$).
- `corollary_2_3`, `corollary_2_3_examples`: $T(8j + 5) = 4 T(2j + 1)$ and the $j = 1, 2$ step
  counts ($13$ in $9$ vs $3$ in $7$; $21$ in $7$ vs $5$ in $5$).
- `theorem_2_4`, `theorem_2_4_terminates`: reaching-$1$ step-count law $T^{2k+j}(a_{n+1}) = 1$.
- `example_2_5`, `geometric_series_special_case`: the chain $3, 13, 53, 213$ in $7, 9, 11, 13$
  steps and the base-$4$ geometric series $\sum_{i=0}^k 4^i = (4^{k+1} - 1)/3$ reaching $1$ in
  $2k + 3$ steps.
- `theorem_2_6_i`, `theorem_2_6_i_min`, `theorem_2_6_ii`, `theorem_2_6_iii`, `theorem_2_6_iv`,
  `theorem_2_6_v`, `tables_1_to_3_check`: residue-class descent bounds in $3, 6, 8, 11, 13$ steps
  and sample trajectory verifications for $t = 1, 7, 14$.
- `example_2_7`, `example_2_7_bases`, `example_2_8`, `example_2_9`, `example_2_9_twelve_four`:
  $3$-step descent for even powers $(3 + 4t)^m$ ($m \ge 2$) and geometric sums with ratios $4^n$
  and $an + b$ ($\gcd(a, b) = 4$).

## Source correspondence

- `paper.tex` (`arXiv:2104.10713`, Section 2 and Section 2.1,
  lines 135–400):
  - Theorem 2.1 (lines 147–173): `theorem_2_1_i`, `theorem_2_1_ii`, `theorem_2_1_i_ge_two`,
    `theorem_2_1_ii_ge_two`, `theorem_2_1_i_affineRecurrence`, `theorem_2_1_ii_affineRecurrence`.
  - Corollary 2.2 (lines 184–192): `corollary_2_2_i`, `corollary_2_2_ii`.
  - Corollary 2.3 and numerical examples (lines 196–201): `corollary_2_3`,
    `corollary_2_3_examples`.
  - Theorem 2.4 (lines 210–218): `theorem_2_4`, `theorem_2_4_terminates`.
  - Example 2.5 and geometric series special case (lines 220–240): `example_2_5`,
    `geometric_series_special_case`.
  - Theorem 2.6 and Tables 1–3 (lines 244–333): `theorem_2_6_i`, `theorem_2_6_i_min`,
    `theorem_2_6_ii`, `theorem_2_6_iii`, `theorem_2_6_iv`, `theorem_2_6_v`, `tables_1_to_3_check`.
  - Examples 2.7, 2.8, and 2.9 (lines 338–400): `example_2_7`, `example_2_7_bases`,
    `example_2_8`, `example_2_9`, `example_2_9_twelve_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_10713

/-! ### 1. Affine Recurrence and Multiplicative Collatz Identities -/

/-- The affine Collatz recurrence starting at `a₁` with odd parameter `b`, satisfying
`a (n + 1) = (3 * b + 1) * a n + b` for all `n ≥ 1` (with `0`-th term set to `a₁`). -/
def affineRecurrence (a₁ b : ℕ) : ℕ → ℕ
  | 0 => a₁
  | 1 => a₁
  | n + 2 => (3 * b + 1) * affineRecurrence a₁ b (n + 1) + b

@[simp, grind =]
theorem affineRecurrence_zero (a₁ b : ℕ) : affineRecurrence a₁ b 0 = a₁ := by rfl

@[simp, grind =]
theorem affineRecurrence_one (a₁ b : ℕ) : affineRecurrence a₁ b 1 = a₁ := by rfl

@[simp, grind =]
theorem affineRecurrence_succ (a₁ b n : ℕ) :
    affineRecurrence a₁ b (n + 2) = (3 * b + 1) * affineRecurrence a₁ b (n + 1) + b := by rfl

/-- One-step recurrence equation `affineRecurrence a₁ b (n + 1) = (3 * b + 1) * ... + b`
for every `1 ≤ n`. -/
theorem affineRecurrence_add_one (a₁ b n : ℕ) (hn : 1 ≤ n) :
    affineRecurrence a₁ b (n + 1) = (3 * b + 1) * affineRecurrence a₁ b n + b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

private lemma odd_of_pos_of_even_sub_one {m : ℕ} (hm_pos : 0 < m) (hm_even : Even (m - 1)) :
    Odd m := by
  rcases hm_even with ⟨k, hk⟩
  exact ⟨k, by rw [← Nat.sub_add_cancel hm_pos, hk]; ring⟩

private lemma seq_pos {a : ℕ → ℕ} {b : ℕ} (ha1_pos : 0 < a 1) (hb_pos : 0 < b)
    (hrec : ∀ n, 1 ≤ n → a (n + 1) = (3 * b + 1) * a n + b) :
    ∀ n, 1 ≤ n → 0 < a n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using ha1_pos
  | succ m _ => rw [hrec (m + 1) (Nat.le_add_left 1 m)]; exact Nat.add_pos_right _ hb_pos

private lemma seq_sub_one_even {a : ℕ → ℕ} {b : ℕ} (ha1_odd : Odd (a 1)) (hb_odd : Odd b)
    (hrec : ∀ n, 1 ≤ n → a (n + 1) = (3 * b + 1) * a n + b) :
    ∀ n, 1 ≤ n → Even (a n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => rcases ha1_odd with ⟨k, hk⟩; exact ⟨k, by rw [hk, Nat.add_sub_cancel]; ring⟩
  | succ m _ =>
    rw [hrec (m + 1) (Nat.le_add_left 1 m)]
    rcases hb_odd with ⟨k, hk⟩
    exact ⟨(3 * k + 2) * a (m + 1) + k, by rw [hk, ← add_assoc, Nat.add_sub_cancel]; ring⟩

section AffineSeq

variable (a : ℕ → ℕ) (b : ℕ) (ha1_pos : 0 < a 1) (ha1_odd : Odd (a 1))
  (hb_pos : 0 < b) (hb_odd : Odd b)
  (hrec : ∀ n, 1 ≤ n → a (n + 1) = (3 * b + 1) * a n + b)

include ha1_pos ha1_odd hb_pos hb_odd hrec in
/-- One-step multiplicative identity along an affine Collatz sequence: for positive odd `a 1`
and `b` with `a (m + 1) = (3 * b + 1) * a m + b` (`m ≥ 1`), every `n ≥ 1` satisfies
`Nat.collatzClassicStep (a (n + 1)) = (3 * b + 1) * Nat.collatzClassicStep (a n)`. -/
theorem theorem_2_1_i (n : ℕ) (hn : 1 ≤ n) :
    Nat.collatzClassicStep (a (n + 1)) = (3 * b + 1) * Nat.collatzClassicStep (a n) := by
  have hpos := seq_pos ha1_pos hb_pos hrec
  have heven := seq_sub_one_even ha1_odd hb_odd hrec
  have han : Odd (a n) := odd_of_pos_of_even_sub_one (hpos n hn) (heven n hn)
  have han1 : Odd (a (n + 1)) :=
    odd_of_pos_of_even_sub_one (hpos (n + 1) (Nat.le_succ_of_le hn))
      (heven (n + 1) (Nat.le_succ_of_le hn))
  rw [Nat.collatzClassicStep_of_odd han1, Nat.collatzClassicStep_of_odd han, hrec n hn]; ring

include ha1_pos ha1_odd hb_pos hb_odd hrec in
/-- Power multiplicative identity along an affine Collatz sequence: for positive odd `a 1` and
`b` with `a (m + 1) = (3 * b + 1) * a m + b` (`m ≥ 1`), every `n ≥ 1` satisfies
`Nat.collatzClassicStep (a (n + 1)) = (3 * b + 1) ^ n * Nat.collatzClassicStep (a 1)`. -/
theorem theorem_2_1_ii (n : ℕ) (hn : 1 ≤ n) :
    Nat.collatzClassicStep (a (n + 1)) = (3 * b + 1) ^ n * Nat.collatzClassicStep (a 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using theorem_2_1_i a b ha1_pos ha1_odd hb_pos hb_odd hrec 1 le_rfl
  | succ m ih =>
    rw [theorem_2_1_i a b ha1_pos ha1_odd hb_pos hb_odd hrec (m + 1 + 1) (by omega),
      ih (by omega)]; ring

include ha1_pos ha1_odd hb_pos hb_odd hrec in
/-- Specialization of the one-step multiplicative Collatz identity to `2 ≤ n`. -/
theorem theorem_2_1_i_ge_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.collatzClassicStep (a (n + 1)) = (3 * b + 1) * Nat.collatzClassicStep (a n) :=
  theorem_2_1_i a b ha1_pos ha1_odd hb_pos hb_odd hrec n (by omega)

include ha1_pos ha1_odd hb_pos hb_odd hrec in
/-- Specialization of the power multiplicative Collatz identity to `2 ≤ n`. -/
theorem theorem_2_1_ii_ge_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.collatzClassicStep (a (n + 1)) = (3 * b + 1) ^ n * Nat.collatzClassicStep (a 1) :=
  theorem_2_1_ii a b ha1_pos ha1_odd hb_pos hb_odd hrec n (by omega)

end AffineSeq

/-- Instantiation of the one-step multiplicative Collatz identity for `affineRecurrence a₁ b`. -/
theorem theorem_2_1_i_affineRecurrence (a₁ b : ℕ) (ha1_pos : 0 < a₁) (ha1_odd : Odd a₁)
    (hb_pos : 0 < b) (hb_odd : Odd b) (n : ℕ) (hn : 1 ≤ n) :
    Nat.collatzClassicStep (affineRecurrence a₁ b (n + 1)) =
      (3 * b + 1) * Nat.collatzClassicStep (affineRecurrence a₁ b n) :=
  theorem_2_1_i (affineRecurrence a₁ b) b ha1_pos ha1_odd hb_pos hb_odd
    (affineRecurrence_add_one a₁ b) n hn

/-- Instantiation of the power multiplicative Collatz identity for `affineRecurrence a₁ b`. -/
theorem theorem_2_1_ii_affineRecurrence (a₁ b : ℕ) (ha1_pos : 0 < a₁) (ha1_odd : Odd a₁)
    (hb_pos : 0 < b) (hb_odd : Odd b) (n : ℕ) (hn : 1 ≤ n) :
    Nat.collatzClassicStep (affineRecurrence a₁ b (n + 1)) =
      (3 * b + 1) ^ n * Nat.collatzClassicStep a₁ :=
  theorem_2_1_ii (affineRecurrence a₁ b) b ha1_pos ha1_odd hb_pos hb_odd
    (affineRecurrence_add_one a₁ b) n hn

/-! ### 2. Power-of-Four Specialization and Step-Count Theorem -/

private lemma three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    rw [show 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 by omega]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)

private lemma three_mul_four_pow_sub_one_div_three (k : ℕ) :
    3 * ((4 ^ k - 1) / 3) + 1 = 4 ^ k := by
  have hdvd : 3 ∣ 4 ^ k - 1 := three_dvd_four_pow_sub_one k
  have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have := Nat.mul_div_cancel' hdvd; omega

private lemma four_pow_sub_one_div_three_props {k : ℕ} (hk : 1 ≤ k) :
    0 < (4 ^ k - 1) / 3 ∧ Odd ((4 ^ k - 1) / 3) ∧ 3 * ((4 ^ k - 1) / 3) + 1 = 4 ^ k := by
  have hpow : 4 ≤ 4 ^ k := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hm3 := three_mul_four_pow_sub_one_div_three k
  have h4even : 4 ^ k % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_succ']; omega
  refine ⟨by omega, ?_, hm3⟩; rw [Nat.odd_iff]; omega

private lemma rewrite_four_pow_rec {a : ℕ → ℕ} {k : ℕ} (hb_eq : 3 * ((4 ^ k - 1) / 3) + 1 = 4 ^ k)
    (hrec : ∀ n, 1 ≤ n → a (n + 1) = 4 ^ k * a n + (4 ^ k - 1) / 3) :
    ∀ n, 1 ≤ n → a (n + 1) = (3 * ((4 ^ k - 1) / 3) + 1) * a n + (4 ^ k - 1) / 3 := by
  intro n hn; rw [hrec n hn, hb_eq]

/-- One-step multiplicative identity for `a (n + 1) = 4 ^ k * a n + (4 ^ k - 1) / 3`:
`Nat.collatzClassicStep (a (n + 1)) = 4 ^ k * Nat.collatzClassicStep (a n)` for all `k` and
`1 ≤ n`. -/
theorem corollary_2_2_i (a : ℕ → ℕ) (k : ℕ) (ha1_pos : 0 < a 1) (ha1_odd : Odd (a 1))
    (hrec : ∀ n, 1 ≤ n → a (n + 1) = 4 ^ k * a n + (4 ^ k - 1) / 3) (n : ℕ) (hn : 1 ≤ n) :
    Nat.collatzClassicStep (a (n + 1)) = 4 ^ k * Nat.collatzClassicStep (a n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hstep := hrec n hn
    simp only [pow_zero, one_mul, Nat.sub_self, Nat.zero_div, add_zero] at hstep ⊢; rw [hstep]
  · obtain ⟨hb_pos, hb_odd, hb_eq⟩ := four_pow_sub_one_div_three_props hk
    rw [← hb_eq]
    exact theorem_2_1_i a ((4 ^ k - 1) / 3) ha1_pos ha1_odd hb_pos hb_odd
      (rewrite_four_pow_rec hb_eq hrec) n hn

/-- Power multiplicative identity for `a (n + 1) = 4 ^ k * a n + (4 ^ k - 1) / 3`:
`Nat.collatzClassicStep (a (n + 1)) = (4 ^ k) ^ n * Nat.collatzClassicStep (a 1)` for all `k` and
`1 ≤ n`. -/
theorem corollary_2_2_ii (a : ℕ → ℕ) (k : ℕ) (ha1_pos : 0 < a 1) (ha1_odd : Odd (a 1))
    (hrec : ∀ n, 1 ≤ n → a (n + 1) = 4 ^ k * a n + (4 ^ k - 1) / 3) (n : ℕ) (hn : 1 ≤ n) :
    Nat.collatzClassicStep (a (n + 1)) = (4 ^ k) ^ n * Nat.collatzClassicStep (a 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      have hstep := hrec 1 le_rfl
      simp only [pow_zero, one_pow, one_mul, Nat.sub_self, Nat.zero_div, add_zero] at hstep ⊢
      rw [hstep]
    | succ m ih =>
      have hstep := hrec (m + 1 + 1) (by omega)
      simp only [pow_zero, one_pow, one_mul, Nat.sub_self, Nat.zero_div, add_zero] at hstep ih ⊢
      rw [hstep, ih (by omega)]
  · obtain ⟨hb_pos, hb_odd, hb_eq⟩ := four_pow_sub_one_div_three_props hk
    rw [← hb_eq]
    exact theorem_2_1_ii a ((4 ^ k - 1) / 3) ha1_pos ha1_odd hb_pos hb_odd
      (rewrite_four_pow_rec hb_eq hrec) n hn

/-- Arithmetic progression specialization
`Nat.collatzClassicStep (8 * j + 5) = 4 * Nat.collatzClassicStep (2 * j + 1)`. -/
theorem corollary_2_3 (j : ℕ) :
    Nat.collatzClassicStep (8 * j + 5) = 4 * Nat.collatzClassicStep (2 * j + 1) := by
  have hstep := theorem_2_1_i_affineRecurrence (2 * j + 1) 1 (by omega) ⟨j, rfl⟩
    (by decide) odd_one 1 le_rfl
  simp only [Nat.zero_add, affineRecurrence_succ, affineRecurrence_one] at hstep
  have harg : (3 * 1 + 1) * (2 * j + 1) + 1 = 8 * j + 5 := by ring
  rwa [harg] at hstep

/-- Numerical instances `j = 1` (`13` in `9` steps vs `3` in `7` steps) and `j = 2` (`21` in `7`
steps vs `5` in `5` steps). -/
theorem corollary_2_3_examples :
    Nat.collatzClassicStep 13 = 4 * Nat.collatzClassicStep 3 ∧
    Nat.collatzClassicStep^[9] 13 = 1 ∧ Nat.collatzClassicStep^[7] 3 = 1 ∧
    Nat.collatzClassicStep 21 = 4 * Nat.collatzClassicStep 5 ∧
    Nat.collatzClassicStep^[7] 21 = 1 ∧ Nat.collatzClassicStep^[5] 5 = 1 := by
  refine ⟨corollary_2_3 1, ?_, ?_, corollary_2_3 2, ?_, ?_⟩ <;> decide

private lemma collatzClassicStep_iter_four_pow_mul_add (k a : ℕ) (ha : Odd a) :
    Nat.collatzClassicStep^[2 * k + 1] (4 ^ k * a + (4 ^ k - 1) / 3) =
      Nat.collatzClassicStep a := by
  let seq : ℕ → ℕ := fun n ↦ Nat.rec a (fun _ acc ↦ 4 ^ k * acc + (4 ^ k - 1) / 3) (n - 1)
  have hseq1 : seq 1 = a := rfl
  have hseq2 : seq 2 = 4 ^ k * a + (4 ^ k - 1) / 3 := rfl
  have hrec : ∀ n, 1 ≤ n → seq (n + 1) = 4 ^ k * seq n + (4 ^ k - 1) / 3 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  have hstep : Nat.collatzClassicStep (4 ^ k * a + (4 ^ k - 1) / 3) =
      4 ^ k * Nat.collatzClassicStep a := by
    simpa [hseq1, hseq2] using corollary_2_2_i seq k ha.pos ha hrec 1 le_rfl
  rw [Function.iterate_succ_apply, hstep, collatzClassicStep_iter_four_pow_mul]

/-- Exact reaching-`1` step-count law: if `a` is odd and reaches `1` in `j ≥ 1` steps, then
`4 ^ k * a + (4 ^ k - 1) / 3` reaches `1` in `2 * k + j` steps. -/
theorem theorem_2_4 {a j : ℕ} (ha : Odd a) (hj : 1 ≤ j)
    (hiter : Nat.collatzClassicStep^[j] a = 1) (k : ℕ) :
    Nat.collatzClassicStep^[2 * k + j] (4 ^ k * a + (4 ^ k - 1) / 3) = 1 := by
  have hj_eq : 2 * k + j = (j - 1) + (2 * k + 1) := by omega
  have h1 : Nat.collatzClassicStep^[j - 1] (Nat.collatzClassicStep a) =
      Nat.collatzClassicStep^[(j - 1) + 1] a :=
    (Function.iterate_succ_apply Nat.collatzClassicStep (j - 1) a).symm
  rw [hj_eq, Function.iterate_add_apply, collatzClassicStep_iter_four_pow_mul_add k a ha, h1,
    Nat.sub_add_cancel hj, hiter]

/-- Termination closure for `4 ^ k * a + (4 ^ k - 1) / 3` when `a` is odd and terminates. -/
theorem theorem_2_4_terminates {a : ℕ} (ha : Odd a) (hreach : Nat.CollatzTerminates a) (k : ℕ) :
    Nat.CollatzTerminates (4 ^ k * a + (4 ^ k - 1) / 3) := by
  obtain ⟨j, hj, hiter⟩ := collatzTerminates_iff_classic_pos_steps.mp hreach
  exact collatzTerminates_iff_classic_all.mpr ⟨2 * k + j, theorem_2_4 ha hj hiter k⟩

/-- Iterated `4 * a + 1` chain starting at `3`: `3, 13, 53, 213` reach `1` in `7, 9, 11, 13`
Collatz steps respectively. -/
theorem example_2_5 :
    Nat.collatzClassicStep^[7] 3 = 1 ∧ Nat.collatzClassicStep^[9] 13 = 1 ∧
    Nat.collatzClassicStep^[11] 53 = 1 ∧ Nat.collatzClassicStep^[13] 213 = 1 := by
  have h3 : Nat.collatzClassicStep^[7] 3 = 1 := by decide
  have h13 : Nat.collatzClassicStep^[9] 13 = 1 := theorem_2_4 (by decide) (by omega) h3 1
  have h53 : Nat.collatzClassicStep^[11] 53 = 1 := theorem_2_4 (by decide) (by omega) h13 1
  have h213 : Nat.collatzClassicStep^[13] 213 = 1 := theorem_2_4 (by decide) (by omega) h53 1
  exact ⟨h3, h13, h53, h213⟩

private lemma geom_sum_eq_div (q m : ℕ) (hq : 2 ≤ q) :
    (∑ i ∈ Finset.range (m + 1), q ^ i) = (q ^ (m + 1) - 1) / (q - 1) := by
  have hmul : (∑ i ∈ Finset.range (m + 1), q ^ i) * (q - 1) = q ^ (m + 1) - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one,
        pow_succ q (m + 1)]
      have hpow1 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q (by omega)
      have hpow2 : q ^ (m + 1) ≤ q ^ (m + 1) * q := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

/-- Base-`4` geometric series special case:
`∑ i ∈ Finset.range (k + 1), 4 ^ i = (4 ^ (k + 1) - 1) / 3` and `(4 ^ (k + 1) - 1) / 3` reaches `1`
in `2 * k + 3` Collatz steps. -/
theorem geometric_series_special_case (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), 4 ^ i) = (4 ^ (k + 1) - 1) / 3 ∧
      Nat.collatzClassicStep^[2 * k + 3] ((4 ^ (k + 1) - 1) / 3) = 1 := by
  refine ⟨geom_sum_eq_div 4 k (by decide), ?_⟩
  have hident : 4 ^ k * 1 + (4 ^ k - 1) / 3 = (4 ^ (k + 1) - 1) / 3 := by
    have h1 := three_mul_four_pow_sub_one_div_three k
    have h2 := three_mul_four_pow_sub_one_div_three (k + 1)
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega
  rw [← hident]
  exact theorem_2_4 odd_one (by omega : 1 ≤ 3) collatzClassicStep_iter_three_one k

/-! ### 3. Residue-Class Descent Bounds and Geometric-Progression Applications -/

private lemma step_two_mul_add_two_mul (a b k : ℕ) :
    Nat.collatzClassicStep (2 * a * k + 2 * b) = a * k + b := by
  rw [show 2 * a * k + 2 * b = 2 * (a * k + b) by ring, Nat.collatzClassicStep_two_mul]

private lemma step_two_mul_add_two_mul_add_one (a b k : ℕ) :
    Nat.collatzClassicStep (2 * a * k + (2 * b + 1)) = 6 * a * k + (6 * b + 4) := by
  rw [show 2 * a * k + (2 * b + 1) = 2 * (a * k + b) + 1 by ring,
    Nat.collatzClassicStep_two_mul_add_one]
  ring

private lemma sE {x n : ℕ} (c d t : ℕ)
    (h : Nat.collatzClassicStep^[n] x = (2 * c) * t + (2 * d)) :
    Nat.collatzClassicStep^[n + 1] x = c * t + d := by
  rw [Function.iterate_succ_apply', h, step_two_mul_add_two_mul]

private lemma sOE {x n : ℕ} (c d t : ℕ)
    (h : Nat.collatzClassicStep^[n] x = (2 * c) * t + (2 * d + 1)) :
    Nat.collatzClassicStep^[n + 2] x = (3 * c) * t + (3 * d + 2) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h,
    step_two_mul_add_two_mul_add_one,
    show 6 * c * t + (6 * d + 4) = 2 * (3 * c) * t + 2 * (3 * d + 2) by ring,
    step_two_mul_add_two_mul]

private lemma iter_4_1 (k : ℕ) : Nat.collatzClassicStep^[3] (4 * k + 1) = 3 * k + 1 :=
  (rfl : Nat.collatzClassicStep^[0] (4 * k + 1) = 4 * k + 1) |> sOE 2 0 k |> sE 3 1 k

private lemma iter_16_3 (t : ℕ) : Nat.collatzClassicStep^[6] (16 * t + 3) = 9 * t + 2 :=
  (rfl : Nat.collatzClassicStep^[0] (16 * t + 3) = 16 * t + 3)
    |> sOE 8 1 t |> sOE 12 2 t |> sE 18 4 t |> sE 9 2 t

private lemma iter_32_11 (t : ℕ) : Nat.collatzClassicStep^[8] (32 * t + 11) = 27 * t + 10 :=
  (rfl : Nat.collatzClassicStep^[0] (32 * t + 11) = 32 * t + 11)
    |> sOE 16 5 t |> sOE 24 8 t |> sE 36 13 t |> sOE 18 6 t |> sE 27 10 t

private lemma iter_32_23 (t : ℕ) : Nat.collatzClassicStep^[8] (32 * t + 23) = 27 * t + 20 :=
  (rfl : Nat.collatzClassicStep^[0] (32 * t + 23) = 32 * t + 23)
    |> sOE 16 11 t |> sOE 24 17 t |> sOE 36 26 t |> sE 54 40 t |> sE 27 20 t

private lemma iter_128_7 (t : ℕ) : Nat.collatzClassicStep^[11] (128 * t + 7) = 81 * t + 5 :=
  (rfl : Nat.collatzClassicStep^[0] (128 * t + 7) = 128 * t + 7)
    |> sOE 64 3 t |> sOE 96 5 t |> sOE 144 8 t |> sE 216 13 t |> sOE 108 6 t
    |> sE 162 10 t |> sE 81 5 t

private lemma iter_128_15 (t : ℕ) : Nat.collatzClassicStep^[11] (128 * t + 15) = 81 * t + 10 :=
  (rfl : Nat.collatzClassicStep^[0] (128 * t + 15) = 128 * t + 15)
    |> sOE 64 7 t |> sOE 96 11 t |> sOE 144 17 t |> sOE 216 26 t |> sE 324 40 t
    |> sE 162 20 t |> sE 81 10 t

private lemma iter_128_59 (t : ℕ) : Nat.collatzClassicStep^[11] (128 * t + 59) = 81 * t + 38 :=
  (rfl : Nat.collatzClassicStep^[0] (128 * t + 59) = 128 * t + 59)
    |> sOE 64 29 t |> sOE 96 44 t |> sE 144 67 t |> sOE 72 33 t |> sOE 108 50 t
    |> sE 162 76 t |> sE 81 38 t

private lemma iter_256_39 (k : ℕ) : Nat.collatzClassicStep^[13] (256 * k + 39) = 243 * k + 38 :=
  (rfl : Nat.collatzClassicStep^[0] (256 * k + 39) = 256 * k + 39)
    |> sOE 128 19 k |> sOE 192 29 k |> sOE 288 44 k |> sE 432 67 k |> sOE 216 33 k
    |> sOE 324 50 k |> sE 486 76 k |> sE 243 38 k

private lemma iter_256_79 (k : ℕ) : Nat.collatzClassicStep^[13] (256 * k + 79) = 243 * k + 76 :=
  (rfl : Nat.collatzClassicStep^[0] (256 * k + 79) = 256 * k + 79)
    |> sOE 128 39 k |> sOE 192 59 k |> sOE 288 89 k |> sOE 432 134 k |> sE 648 202 k
    |> sE 324 101 k |> sOE 162 50 k |> sE 243 76 k

private lemma iter_256_95 (k : ℕ) : Nat.collatzClassicStep^[13] (256 * k + 95) = 243 * k + 91 :=
  (rfl : Nat.collatzClassicStep^[0] (256 * k + 95) = 256 * k + 95)
    |> sOE 128 47 k |> sOE 192 71 k |> sOE 288 107 k |> sOE 432 161 k |> sOE 648 242 k
    |> sE 972 364 k |> sE 486 182 k |> sE 243 91 k

private lemma iter_256_123 (k : ℕ) :
    Nat.collatzClassicStep^[13] (256 * k + 123) = 243 * k + 118 :=
  (rfl : Nat.collatzClassicStep^[0] (256 * k + 123) = 256 * k + 123)
    |> sOE 128 61 k |> sOE 192 92 k |> sE 288 139 k |> sOE 144 69 k |> sOE 216 104 k
    |> sE 324 157 k |> sOE 162 78 k |> sE 243 118 k

private lemma iter_256_199 (k : ℕ) :
    Nat.collatzClassicStep^[13] (256 * k + 199) = 243 * k + 190 :=
  (rfl : Nat.collatzClassicStep^[0] (256 * k + 199) = 256 * k + 199)
    |> sOE 128 99 k |> sOE 192 149 k |> sOE 288 224 k |> sE 432 337 k |> sOE 216 168 k
    |> sE 324 253 k |> sOE 162 126 k |> sE 243 190 k

private lemma iter_256_219 (k : ℕ) :
    Nat.collatzClassicStep^[13] (256 * k + 219) = 243 * k + 209 :=
  (rfl : Nat.collatzClassicStep^[0] (256 * k + 219) = 256 * k + 219)
    |> sOE 128 109 k |> sOE 192 164 k |> sE 288 247 k |> sOE 144 123 k |> sOE 216 185 k
    |> sOE 324 278 k |> sE 486 418 k |> sE 243 209 k

/-- For `1 ≤ k`, `4 * k + 1` drops strictly below itself in `3` Collatz steps. -/
theorem theorem_2_6_i (k : ℕ) (hk : 1 ≤ k) :
    Nat.collatzClassicStep^[3] (4 * k + 1) < 4 * k + 1 := by
  rw [iter_4_1]; omega

/-- Exact first-descent step count `3` for `4 * k + 1` (`1 ≤ k`): no iterate `m < 3` is strictly
smaller than `4 * k + 1`, while the third iterate is. -/
theorem theorem_2_6_i_min (k : ℕ) (hk : 1 ≤ k) :
    (∀ m, m < 3 → 4 * k + 1 ≤ Nat.collatzClassicStep^[m] (4 * k + 1)) ∧
      Nat.collatzClassicStep^[3] (4 * k + 1) < 4 * k + 1 := by
  refine ⟨fun m hm ↦ ?_, theorem_2_6_i k hk⟩
  have h1 : Nat.collatzClassicStep^[1] (4 * k + 1) = 12 * k + 4 := by
    rw [Function.iterate_one, step_two_mul_add_two_mul_add_one 2 0 k]
  have h2 : Nat.collatzClassicStep^[2] (4 * k + 1) = 6 * k + 2 := by
    rw [Function.iterate_succ_apply', h1, step_two_mul_add_two_mul 6 2 k]
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · simp
  · rw [h1]; omega
  · rw [h2]; omega

/-- For every `t : ℕ`, `16 * t + 3` drops strictly below itself in `6` Collatz steps. -/
theorem theorem_2_6_ii (t : ℕ) : Nat.collatzClassicStep^[6] (16 * t + 3) < 16 * t + 3 := by
  rw [iter_16_3]; omega

/-- For `n = 32 * t + 11` or `n = 32 * t + 23`, `Nat.collatzClassicStep^[8] n < n`. -/
theorem theorem_2_6_iii (t n : ℕ) (hn : n = 32 * t + 11 ∨ n = 32 * t + 23) :
    Nat.collatzClassicStep^[8] n < n := by
  rcases hn with rfl | rfl
  · rw [iter_32_11]; omega
  · rw [iter_32_23]; omega

/-- For `n = 128 * t + 7`, `128 * t + 15`, or `128 * t + 59`,
`Nat.collatzClassicStep^[11] n < n`. -/
theorem theorem_2_6_iv (t n : ℕ)
    (hn : n = 128 * t + 7 ∨ n = 128 * t + 15 ∨ n = 128 * t + 59) :
    Nat.collatzClassicStep^[11] n < n := by
  rcases hn with rfl | rfl | rfl
  · rw [iter_128_7]; omega
  · rw [iter_128_15]; omega
  · rw [iter_128_59]; omega

/-- For `n = 256 * k + r` with `r ∈ {39, 79, 95, 123, 199, 219}`,
`Nat.collatzClassicStep^[13] n < n`. -/
theorem theorem_2_6_v (k n : ℕ)
    (hn : n = 256 * k + 39 ∨ n = 256 * k + 79 ∨ n = 256 * k + 95 ∨
      n = 256 * k + 123 ∨ n = 256 * k + 199 ∨ n = 256 * k + 219) :
    Nat.collatzClassicStep^[13] n < n := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [iter_256_39]; omega
  · rw [iter_256_79]; omega
  · rw [iter_256_95]; omega
  · rw [iter_256_123]; omega
  · rw [iter_256_199]; omega
  · rw [iter_256_219]; omega

/-- Verification of the sample Collatz trajectories at `t = 1, 7, 14` across the `8`-, `11`-,
and `13`-step descent classes. -/
theorem tables_1_to_3_check :
    ((List.range 8).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 43) =
      [130, 65, 196, 98, 49, 148, 74, 37] ∧ 37 < 43) ∧
    ((List.range 8).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 247) =
      [742, 371, 1114, 557, 1672, 836, 418, 209] ∧ 209 < 247) ∧
    ((List.range 8).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 459) =
      [1378, 689, 2068, 1034, 517, 1552, 776, 388] ∧ 388 < 459) ∧
    ((List.range 11).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 135) =
      [406, 203, 610, 305, 916, 458, 229, 688, 344, 172, 86] ∧ 86 < 135) ∧
    ((List.range 11).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 911) =
      [2734, 1367, 4102, 2051, 6154, 3077, 9232, 4616, 2308, 1154, 577] ∧ 577 < 911) ∧
    ((List.range 11).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 1851) =
      [5554, 2777, 8332, 4166, 2083, 6250, 3125, 9376, 4688, 2344, 1172] ∧ 1172 < 1851) ∧
    ((List.range 13).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 295) =
      [886, 443, 1330, 665, 1996, 998, 499, 1498, 749, 2248, 1124, 562, 281] ∧ 281 < 295) ∧
    ((List.range 13).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 1871) =
      [5614, 2807, 8422, 4211, 12634, 6317, 18952, 9476, 4738, 2369, 7108, 3554, 1777] ∧
      1777 < 1871) ∧
    ((List.range 13).map (fun i ↦ Nat.collatzClassicStep^[i + 1] 3707) =
      [11122, 5561, 16684, 8342, 4171, 12514, 6257, 18772, 9386, 4693, 14080, 7040, 3520] ∧
      3520 < 3707) := by
  decide

private lemma three_step_of_four_mul_add_one {x k : ℕ} (hk : 1 ≤ k) (hx : x = 4 * k + 1) :
    Nat.collatzClassicStep^[3] x < x := by
  rw [hx]; exact theorem_2_6_i k hk

private lemma geom_sum_four_mul_descent {r u m : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u) (hr : r = 4 * u) :
    Nat.collatzClassicStep^[3] (∑ i ∈ Finset.range (m + 1), r ^ i) <
      ∑ i ∈ Finset.range (m + 1), r ^ i := by
  let q := u * ∑ i ∈ Finset.range m, r ^ i
  have hsum : (∑ i ∈ Finset.range (m + 1), r ^ i) = 4 * q + 1 := by
    dsimp only [q]
    rw [Finset.sum_range_succ', pow_zero, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', hr]
  have hq : 1 ≤ q := by
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hsum_ge : 1 ≤ ∑ i ∈ Finset.range m, r ^ i :=
      le_trans (by simp : 1 ≤ r ^ 0)
        (Finset.single_le_sum (f := fun i ↦ r ^ i) (fun _ _ ↦ Nat.zero_le _) h0)
    exact Nat.mul_pos hu hsum_ge
  exact three_step_of_four_mul_add_one hq hsum

/-- Every positive even power `(3 + 4 * t) ^ m` (`m ≥ 2`) drops strictly below itself in `3`
Collatz steps. -/
theorem example_2_7 (t m : ℕ) (hm_even : Even m) (hm_ge : 2 ≤ m) :
    Nat.collatzClassicStep^[3] ((3 + 4 * t) ^ m) < (3 + 4 * t) ^ m := by
  rcases hm_even with ⟨r, rfl⟩
  have hr : 1 ≤ r := by omega
  have hmod : (3 + 4 * t) ^ (r + r) % 4 = 1 := by
    have hsq : (3 + 4 * t) ^ 2 % 4 = 1 := by
      have hid : (3 + 4 * t) ^ 2 = 4 * (2 + 6 * t + 4 * t ^ 2) + 1 := by ring
      omega
    rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow, Nat.one_mod]
  have hge9 : 9 ≤ (3 + 4 * t) ^ (r + r) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ (3 + 4 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (3 + 4 * t) ^ (r + r) := Nat.pow_le_pow_right (by omega) (by omega)
  exact three_step_of_four_mul_add_one (k := (3 + 4 * t) ^ (r + r) / 4) (by omega) (by omega)

/-- Concrete base instances `3 ^ m`, `7 ^ m`, and `11 ^ m` (`m` even, `2 ≤ m`) dropping below
themselves in `3` Collatz steps. -/
theorem example_2_7_bases (m : ℕ) (hm_even : Even m) (hm_ge : 2 ≤ m) :
    Nat.collatzClassicStep^[3] (3 ^ m) < 3 ^ m ∧
    Nat.collatzClassicStep^[3] (7 ^ m) < 7 ^ m ∧
    Nat.collatzClassicStep^[3] (11 ^ m) < 11 ^ m :=
  ⟨example_2_7 0 m hm_even hm_ge, example_2_7 1 m hm_even hm_ge, example_2_7 2 m hm_even hm_ge⟩

/-- Geometric sum `∑ i ∈ Finset.range (m + 1), (4 ^ n) ^ i` (`1 ≤ m`, `1 ≤ n`): closed form
`((4 ^ n) ^ (m + 1) - 1) / (4 ^ n - 1)` and `3`-step Collatz descent. -/
theorem example_2_8 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (m + 1), (4 ^ n) ^ i) = ((4 ^ n) ^ (m + 1) - 1) / (4 ^ n - 1) ∧
      Nat.collatzClassicStep^[3] (∑ i ∈ Finset.range (m + 1), (4 ^ n) ^ i) <
        ∑ i ∈ Finset.range (m + 1), (4 ^ n) ^ i := by
  have h4n : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h4n_split : 4 ^ n = 4 * 4 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  exact ⟨geom_sum_eq_div (4 ^ n) m (by omega),
    geom_sum_four_mul_descent hm (Nat.one_le_pow (n - 1) 4 (by decide)) h4n_split⟩

/-- Geometric sum `∑ i ∈ Finset.range (m + 1), (a * n + b) ^ i` with `1 ≤ m`, `Nat.gcd a b = 4`,
and `0 < a * n + b` drops strictly below itself in `3` Collatz steps. -/
theorem example_2_9 (a b n m : ℕ) (hm : 1 ≤ m) (hgcd : Nat.gcd a b = 4) (hpos : 0 < a * n + b) :
    Nat.collatzClassicStep^[3] (∑ i ∈ Finset.range (m + 1), (a * n + b) ^ i) <
      ∑ i ∈ Finset.range (m + 1), (a * n + b) ^ i := by
  obtain ⟨a', ha'⟩ : 4 ∣ a := hgcd ▸ Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ : 4 ∣ b := hgcd ▸ Nat.gcd_dvd_right a b
  have hratio : a * n + b = 4 * (a' * n + b') := by rw [ha', hb']; ring
  exact geom_sum_four_mul_descent hm (by omega) hratio

/-- Explicit `a = 12, b = 4` instance: closed form
`((12 * n + 4) ^ (m + 1) - 1) / (3 * (4 * n + 1))` and `3`-step Collatz descent for `1 ≤ m`. -/
theorem example_2_9_twelve_four (n m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range (m + 1), (12 * n + 4) ^ i) =
        ((12 * n + 4) ^ (m + 1) - 1) / (3 * (4 * n + 1)) ∧
      Nat.collatzClassicStep^[3] (∑ i ∈ Finset.range (m + 1), (12 * n + 4) ^ i) <
        ∑ i ∈ Finset.range (m + 1), (12 * n + 4) ^ i := by
  have hdiv : 12 * n + 4 - 1 = 3 * (4 * n + 1) := by omega
  refine ⟨?_, example_2_9 12 4 n m hm (by decide) (by omega)⟩
  rw [geom_sum_eq_div (12 * n + 4) m (by omega), hdiv]

end Papers.arxiv_2104_10713
