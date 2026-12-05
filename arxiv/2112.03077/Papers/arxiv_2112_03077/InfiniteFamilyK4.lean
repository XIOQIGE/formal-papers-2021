module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hajime Kaneko and Thomas Stoll, "Products of integers with few nonzero digits", arXiv:2112.03077,
https://arxiv.org/abs/2112.03077. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Data.Nat.Popcount

/-!
# Infinite Family of Odd Products with Binary Hamming Weight Four

Formalization of Section 5 of Hajime Kaneko and Thomas Stoll, *Products of integers with few
nonzero digits* (`arXiv:2112.03077`), proving that for every `L ≥ 1` there exist binary Hamming
weights `ℓ, m ≥ L` admitting infinitely many pairs of positive odd integers `(a, b)` with
`a.popcount = ℓ`, `b.popcount = m`, and `(a * b).popcount = 4`.

## Main declarations

* `NumberTheory.FewNonzeroDigits.a0`, `NumberTheory.FewNonzeroDigits.a0_def`:
  base family `2 ^ (2 * n) - 2 ^ n + 1`.
* `NumberTheory.FewNonzeroDigits.b0`, `NumberTheory.FewNonzeroDigits.b0_def`:
  companion factor `2 ^ (7 * n) + 2 ^ (6 * n) - 2 ^ (4 * n) - 2 ^ (3 * n) + 2 ^ n + 1`.
* `NumberTheory.FewNonzeroDigits.odd_a0`, `NumberTheory.FewNonzeroDigits.odd_b0`,
  `NumberTheory.FewNonzeroDigits.a0_mul_b0`, `NumberTheory.FewNonzeroDigits.popcount_a0`,
  `NumberTheory.FewNonzeroDigits.popcount_b0`,
  `NumberTheory.FewNonzeroDigits.b0_lt_two_pow_nine_mul`:
  parity, polynomial product `a0 n * b0 n = 2 ^ (9 * n) + 1`, exact binary Hamming weights, and
  dyadic upper bound on `(a0 n, b0 n)`.
* `NumberTheory.FewNonzeroDigits.bShift`, `NumberTheory.FewNonzeroDigits.bShift_def`,
  `NumberTheory.FewNonzeroDigits.odd_bShift`, `NumberTheory.FewNonzeroDigits.popcount_bShift`,
  `NumberTheory.FewNonzeroDigits.popcount_a0_mul_bShift`,
  `NumberTheory.FewNonzeroDigits.strictMono_bShift`:
  two-block shifted factor `b0 n * (2 ^ N + 1)` preserving oddness, doubling Hamming weight to
  `6 * n + 4`, fixing `(a0 n * bShift n N).popcount = 4`, and increasing strictly with `N`.
* `NumberTheory.FewNonzeroDigits.exists_infinite_popcount_mul_eq_four`:
  infinite family theorem showing that `s(a * b) = 4` admits infinitely many odd solutions for
  arbitrarily large `ℓ, m ≥ L`.
* `NumberTheory.FewNonzeroDigits.witness_one_ten`:
  explicit numerical witness at `n = 1, N = 10` (`a0 1 = 3`, `b0 1 = 171`,
  `bShift 1 10 = 175275`, `(3 * 175275).popcount = 4`).

## Source correspondence

* `main.tex` (`arXiv:2112.03077`):
  * Section 2, Theorem:
    `NumberTheory.FewNonzeroDigits.exists_infinite_popcount_mul_eq_four`.
  * Section 5, Eq.: `NumberTheory.FewNonzeroDigits.a0`,
    `NumberTheory.FewNonzeroDigits.b0`, `NumberTheory.FewNonzeroDigits.a0_mul_b0`.
  * Section 5, Eq.:
    `NumberTheory.FewNonzeroDigits.popcount_a0`, `NumberTheory.FewNonzeroDigits.popcount_b0`,
    `NumberTheory.FewNonzeroDigits.odd_a0`, `NumberTheory.FewNonzeroDigits.odd_b0`,
    `NumberTheory.FewNonzeroDigits.b0_lt_two_pow_nine_mul`.
  * Section 5, shifted family `b^{(N)}`: `NumberTheory.FewNonzeroDigits.bShift`,
    `NumberTheory.FewNonzeroDigits.odd_bShift`, `NumberTheory.FewNonzeroDigits.popcount_bShift`,
    `NumberTheory.FewNonzeroDigits.popcount_a0_mul_bShift`,
    `NumberTheory.FewNonzeroDigits.strictMono_bShift`.

## Formalization Notes

None.
-/

public section

namespace NumberTheory.FewNonzeroDigits

private theorem popcount_two_pow_mul_add {k a b : ℕ} (hb : b < 2 ^ k) :
    (2 ^ k * a + b).popcount = a.popcount + b.popcount := by
  have hland : (2 ^ k * a) &&& b = 0 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.zero_testBit, mul_comm (2 ^ k) a, Nat.testBit_mul_two_pow]
    by_cases hi : k ≤ i
    · have hbi : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hi)
      rw [Nat.testBit_lt_two_pow hbi, Bool.and_false]
    · simp [hi]
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hland, Nat.popcount_two_pow_mul]

/-- Base factor `a₀(n) = 2 ^ (2 * n) - 2 ^ n + 1` in the Kaneko–Stoll construction for `s(ab) = 4`.
-/
def a0 (n : ℕ) : ℕ :=
  2 ^ (2 * n) - 2 ^ n + 1

/-- Definitional expansion of `a0`. -/
theorem a0_def (n : ℕ) : a0 n = 2 ^ (2 * n) - 2 ^ n + 1 := by rfl

/-- Companion factor `b₀(n) = 2 ^ (7 * n) + 2 ^ (6 * n) - 2 ^ (4 * n) - 2 ^ (3 * n) + 2 ^ n + 1`
in the Kaneko–Stoll construction for `s(ab) = 4`. -/
def b0 (n : ℕ) : ℕ :=
  2 ^ (7 * n) + 2 ^ (6 * n) - 2 ^ (4 * n) - 2 ^ (3 * n) + 2 ^ n + 1

/-- Definitional expansion of `b0`. -/
theorem b0_def (n : ℕ) :
    b0 n = 2 ^ (7 * n) + 2 ^ (6 * n) - 2 ^ (4 * n) - 2 ^ (3 * n) + 2 ^ n + 1 := by rfl

private theorem a0_eq_two_pow_mul_add (n : ℕ) : a0 n = 2 ^ n * (2 ^ n - 1) + 1 := by
  rw [a0_def, Nat.mul_sub_left_distrib, mul_one, ← pow_add, ← two_mul]

private theorem b0_eq_block {n : ℕ} (hn : 1 ≤ n) :
    b0 n = 2 ^ (7 * n) + 2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) + 2 ^ n + 1 := by
  have hb46 : 2 ^ (4 * n) ≤ 2 ^ (6 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb37 : 2 ^ (3 * n) ≤ 2 ^ (7 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb1 : 2 ^ (4 * n) ≤ 2 ^ (7 * n) + 2 ^ (6 * n) := le_trans hb46 (Nat.le_add_left _ _)
  have hb2 : 2 ^ (3 * n) ≤ 2 ^ (7 * n) + 2 ^ (6 * n) - 2 ^ (4 * n) := by
    rw [Nat.add_sub_assoc hb46]
    exact le_trans hb37 (Nat.le_add_right _ _)
  have hlt : 2 ^ n < 2 ^ (3 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h1le : 1 ≤ 2 ^ (3 * n) := Nat.one_le_two_pow
  have hnle : 2 ^ n ≤ 2 ^ (3 * n) - 1 := by omega
  rw [b0_def]
  zify [hb1, hb2, h1le, hnle]
  have h7 : (2 : ℤ) ^ (7 * n) = ((2 : ℤ) ^ n) ^ 7 := by rw [mul_comm, pow_mul]
  have h6 : (2 : ℤ) ^ (6 * n) = ((2 : ℤ) ^ n) ^ 6 := by rw [mul_comm, pow_mul]
  have h4 : (2 : ℤ) ^ (4 * n) = ((2 : ℤ) ^ n) ^ 4 := by rw [mul_comm, pow_mul]
  have h3 : (2 : ℤ) ^ (3 * n) = ((2 : ℤ) ^ n) ^ 3 := by rw [mul_comm, pow_mul]
  rw [h7, h6, h4, h3]
  ring

private theorem b0_tail_lt {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) + (2 ^ n + 1) < 2 ^ (7 * n) := by
  have h1 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by omega)
  have h2n1 : 2 ^ n + 1 < 2 ^ (3 * n) := by
    have hpow : 2 ^ (n + 1) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at hpow
    omega
  have hsub : 2 ^ (3 * n) - 1 - 2 ^ n ≤ 2 ^ (3 * n) - 1 := Nat.sub_le _ _
  have hmul : 2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) ≤ 2 ^ (3 * n) * (2 ^ (3 * n) - 1) :=
    Nat.mul_le_mul_left _ hsub
  have h6 : 2 ^ (3 * n) * (2 ^ (3 * n) - 1) + 2 ^ (3 * n) = 2 ^ (6 * n) := by
    have h1le : 1 ≤ 2 ^ (3 * n) := Nat.one_le_two_pow
    have h6eq : 2 ^ (3 * n) * 2 ^ (3 * n) = 2 ^ (6 * n) := by
      rw [← pow_add, show 3 * n + 3 * n = 6 * n by omega]
    zify [h1le]
    have h6z : (2 : ℤ) ^ (6 * n) = (2 : ℤ) ^ (3 * n) * (2 : ℤ) ^ (3 * n) := by
      exact_mod_cast h6eq.symm
    rw [h6z]
    ring
  have h67 : 2 ^ (6 * n) < 2 ^ (7 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- For every `n : ℕ`, `a0 n` is odd. -/
theorem odd_a0 (n : ℕ) : Odd (a0 n) := by
  rcases n with _ | k
  · rw [a0_def]
    decide
  · rw [a0_eq_two_pow_mul_add]
    nth_rw 1 [pow_succ']
    rw [mul_assoc]
    exact ⟨2 ^ k * (2 ^ (k + 1) - 1), rfl⟩

/-- For every `n : ℕ` with `1 ≤ n`, `b0 n` is odd. -/
theorem odd_b0 {n : ℕ} (hn : 1 ≤ n) : Odd (b0 n) := by
  rw [b0_eq_block hn]
  have h7 : Even (2 ^ (7 * n)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have h3 : Even (2 ^ (3 * n)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have h1 : Even (2 ^ n) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  exact ((h7.add (h3.mul_right _)).add h1).add_one

/-- For every `n : ℕ`, `a0 n * b0 n = 2 ^ (9 * n) + 1`. -/
theorem a0_mul_b0 (n : ℕ) : a0 n * b0 n = 2 ^ (9 * n) + 1 := by
  have ha : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb46 : 2 ^ (4 * n) ≤ 2 ^ (6 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb37 : 2 ^ (3 * n) ≤ 2 ^ (7 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb1 : 2 ^ (4 * n) ≤ 2 ^ (7 * n) + 2 ^ (6 * n) := le_trans hb46 (Nat.le_add_left _ _)
  have hb2 : 2 ^ (3 * n) ≤ 2 ^ (7 * n) + 2 ^ (6 * n) - 2 ^ (4 * n) := by
    rw [Nat.add_sub_assoc hb46]
    exact le_trans hb37 (Nat.le_add_right _ _)
  rw [a0_def, b0_def]
  zify [ha, hb1, hb2]
  have h9 : (2 : ℤ) ^ (9 * n) = ((2 : ℤ) ^ n) ^ 9 := by rw [mul_comm, pow_mul]
  have h7 : (2 : ℤ) ^ (7 * n) = ((2 : ℤ) ^ n) ^ 7 := by rw [mul_comm, pow_mul]
  have h6 : (2 : ℤ) ^ (6 * n) = ((2 : ℤ) ^ n) ^ 6 := by rw [mul_comm, pow_mul]
  have h4 : (2 : ℤ) ^ (4 * n) = ((2 : ℤ) ^ n) ^ 4 := by rw [mul_comm, pow_mul]
  have h3 : (2 : ℤ) ^ (3 * n) = ((2 : ℤ) ^ n) ^ 3 := by rw [mul_comm, pow_mul]
  have h2 : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h9, h7, h6, h4, h3, h2]
  ring

/-- For every `n : ℕ`, `(a0 n).popcount = n + 1`. -/
theorem popcount_a0 (n : ℕ) : (a0 n).popcount = n + 1 := by
  rcases n with _ | k
  · rw [a0_def]
    simp
  · rw [a0_eq_two_pow_mul_add]
    have h1 : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (by omega) (by omega)
    rw [popcount_two_pow_mul_add h1, Nat.popcount_two_pow_sub_one, Nat.popcount_one]

/-- For every `n : ℕ` with `1 ≤ n`, `(b0 n).popcount = 3 * n + 2`. -/
theorem popcount_b0 {n : ℕ} (hn : 1 ≤ n) : (b0 n).popcount = 3 * n + 2 := by
  rw [b0_eq_block hn]
  have h1 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by omega)
  have h2n1 : 2 ^ n + 1 < 2 ^ (3 * n) := by
    have hpow : 2 ^ (n + 1) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at hpow
    omega
  have htail : 2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) + (2 ^ n + 1) < 2 ^ (7 * n) :=
    b0_tail_lt hn
  have hassoc :
      2 ^ (7 * n) + 2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) + 2 ^ n + 1 =
        2 ^ (7 * n) * 1 + (2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) + (2 ^ n + 1)) := by
    ring
  rw [hassoc, popcount_two_pow_mul_add htail, popcount_two_pow_mul_add h2n1,
    show 2 ^ n + 1 = 2 ^ n * 1 + 1 by ring, popcount_two_pow_mul_add h1, Nat.popcount_one]
  have hsub : (2 ^ (3 * n) - 1 - 2 ^ n).popcount + (2 ^ n).popcount = 3 * n :=
    Nat.popcount_two_pow_sub_one_sub (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [Nat.popcount_two_pow] at hsub
  omega

/-- For every `n : ℕ` with `1 ≤ n`, `b0 n < 2 ^ (9 * n)`. -/
theorem b0_lt_two_pow_nine_mul {n : ℕ} (hn : 1 ≤ n) : b0 n < 2 ^ (9 * n) := by
  rw [b0_eq_block hn]
  have htail : 2 ^ (3 * n) * (2 ^ (3 * n) - 1 - 2 ^ n) + (2 ^ n + 1) < 2 ^ (7 * n) :=
    b0_tail_lt hn
  have h79 : 2 ^ (7 * n + 1) ≤ 2 ^ (9 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ'] at h79
  omega

/-- Shifted companion factor `b^{(N)}(n) = b₀(n) * (2 ^ N + 1)` producing infinitely many pairs of
fixed binary Hamming weights with product weight `4`. -/
def bShift (n N : ℕ) : ℕ :=
  b0 n * (2 ^ N + 1)

/-- Definitional expansion of `bShift`. -/
theorem bShift_def (n N : ℕ) : bShift n N = b0 n * (2 ^ N + 1) := by rfl

/-- For every `n, N : ℕ` with `1 ≤ n` and `9 * n < N`, `bShift n N` is odd. -/
theorem odd_bShift {n N : ℕ} (hn : 1 ≤ n) (hN : 9 * n < N) : Odd (bShift n N) := by
  rw [bShift_def]
  have hN1 : Even (2 ^ N) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  exact (odd_b0 hn).mul hN1.add_one

/-- For every `n, N : ℕ` with `1 ≤ n` and `9 * n < N`, `(bShift n N).popcount = 6 * n + 4`. -/
theorem popcount_bShift {n N : ℕ} (hn : 1 ≤ n) (hN : 9 * n < N) :
    (bShift n N).popcount = 6 * n + 4 := by
  have hlt : b0 n < 2 ^ N :=
    lt_of_lt_of_le (b0_lt_two_pow_nine_mul hn) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [bShift_def, show b0 n * (2 ^ N + 1) = 2 ^ N * b0 n + b0 n by ring,
    popcount_two_pow_mul_add hlt, popcount_b0 hn]
  omega

/-- For every `n, N : ℕ` with `1 ≤ n` and `9 * n < N`, `(a0 n * bShift n N).popcount = 4`. -/
theorem popcount_a0_mul_bShift {n N : ℕ} (hn : 1 ≤ n) (hN : 9 * n < N) :
    (a0 n * bShift n N).popcount = 4 := by
  have h1 : 1 < 2 ^ (9 * n) := Nat.one_lt_pow (by omega) (by omega)
  have hpow : 2 ^ (9 * n + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ'] at hpow
  have hlt : 2 ^ (9 * n) + 1 < 2 ^ N := by omega
  have hmul :
      a0 n * bShift n N = 2 ^ N * (2 ^ (9 * n) + 1) + (2 ^ (9 * n) + 1) := by
    rw [bShift_def, ← mul_assoc, a0_mul_b0]
    ring
  rw [hmul, popcount_two_pow_mul_add hlt,
    show 2 ^ (9 * n) + 1 = 2 ^ (9 * n) * 1 + 1 by ring,
    popcount_two_pow_mul_add h1, Nat.popcount_one]

/-- For every `n : ℕ`, the shifted sequence `N ↦ bShift n N` is strictly increasing. -/
theorem strictMono_bShift (n : ℕ) : StrictMono (fun N ↦ bShift n N) := by
  intro N₁ N₂ hN
  have hbpos : 0 < b0 n := by
    rw [b0_def]
    exact Nat.succ_pos _
  dsimp only
  rw [bShift_def, bShift_def]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) hN) 1)
    hbpos

/-- For every `L ≥ 1`, there exist `ℓ, m ≥ L` such that infinitely many pairs `(a, b)` of odd
natural numbers satisfy `a.popcount = ℓ`, `b.popcount = m`, and `(a * b).popcount = 4`. -/
theorem exists_infinite_popcount_mul_eq_four {L : ℕ} (hL : 1 ≤ L) :
    ∃ ℓ m : ℕ, L ≤ ℓ ∧ L ≤ m ∧
      {p : ℕ × ℕ | Odd p.1 ∧ Odd p.2 ∧
        p.1.popcount = ℓ ∧ p.2.popcount = m ∧ (p.1 * p.2).popcount = 4}.Infinite := by
  refine ⟨(a0 L).popcount, 6 * L + 4, ?_, by omega, ?_⟩
  · rw [popcount_a0]
    omega
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (a0 L, bShift L (9 * L + 1 + k))) ?_ ?_
    · intro k₁ k₂ hk
      have hsnd : bShift L (9 * L + 1 + k₁) = bShift L (9 * L + 1 + k₂) := congrArg Prod.snd hk
      have hinj := (strictMono_bShift L).injective hsnd
      omega
    · intro k
      have hN : 9 * L < 9 * L + 1 + k := by omega
      exact ⟨odd_a0 L, odd_bShift hL hN, rfl, popcount_bShift hL hN,
        popcount_a0_mul_bShift hL hN⟩

/-- Concrete numerical witness at `n = 1, N = 10`: `a0 1 = 3`, `b0 1 = 171`,
`bShift 1 10 = 175275`, and `(3 * 175275).popcount = 4`. -/
theorem witness_one_ten :
    a0 1 = 3 ∧ b0 1 = 171 ∧ bShift 1 10 = 175275 ∧ (3 * 175275).popcount = 4 := by
  have ha0 : a0 1 = 3 := by
    rw [a0_def]
    norm_num
  have hb0 : b0 1 = 171 := by
    rw [b0_def]
    norm_num
  have hbShift : bShift 1 10 = 175275 := by
    rw [bShift_def, hb0]
    norm_num
  have hpop : (3 * 175275).popcount = 4 := by
    rw [← ha0, ← hbShift]
    exact popcount_a0_mul_bShift (by omega) (by omega)
  exact ⟨ha0, hb0, hbShift, hpop⟩

end NumberTheory.FewNonzeroDigits
