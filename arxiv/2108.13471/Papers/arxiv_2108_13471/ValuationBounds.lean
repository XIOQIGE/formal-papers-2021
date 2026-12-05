module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the 2-adic valuation of
   (a^b-c^d)", arXiv:2108.13471, https://arxiv.org/abs/2108.13471. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.RingTheory.Multiplicity

import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

/-!
# Bounds and Exact Formulas for the 2-Adic Valuation of `a ^ b - c ^ d`

This module formalizes Sections 1–3 of Luca Onnis, *On the 2-adic valuation of ($a^b-c^d$)*
(`arXiv:2108.13471`), under standard Lean axioms. Integer `p`-adic valuations are represented
directly via Mathlib's extended multiplicity `emultiplicity (p : ℤ) : ℤ → ℕ∞` (which assigns `⊤`
at `0` with no junk values) together with finite specializations to `multiplicity (p : ℤ) : ℤ → ℕ`
on nonzero integers.

## Main declarations

* `isGreatest_dvd_multiplicity`, `coe_multiplicity_eq_emultiplicity`: characterization of the
  `p`-adic valuation of a nonzero integer `n` as the greatest `k : ℕ` with `p ^ k ∣ n`, and its
  compatibility with `emultiplicity`.
* `multiplicity_mul_of_prime`, `emultiplicity_mul_of_prime`: multiplicativity of `p`-adic
  valuations on products of integers.
* `multiplicity_add_eq_min_of_ne`, `min_le_multiplicity_add_of_ne`, `min_le_emultiplicity_add`,
  `emultiplicity_add_eq_min_of_ne`, `emultiplicity_sub_eq_min_of_ne`: ultrametric lower bound and
  strict-inequality exactness for sums and differences.
* `emultiplicity_two_pow_sub_pow_add_one_of_even`, `three_le_emultiplicity_sum_of_odd_even`,
  `emultiplicity_two_pow_sub_pow_of_even`, `three_le_multiplicity_sum_of_odd_even`,
  `multiplicity_two_pow_sub_pow_of_even`: 2-adic lifting-the-exponent formulas for `x ^ n - y ^ n`
  when `x, y` are odd and `n` is even.
* `emultiplicity_two_pow_sub_pow_of_odd`, `multiplicity_two_pow_sub_pow_of_odd`: 2-adic
  lifting-the-exponent formulas for `x ^ n - y ^ n` when `x, y` and `n` are odd.
* `four_dvd_add_one_and_emultiplicity_sub_one_of_max_eq`,
  `four_dvd_sub_one_and_emultiplicity_add_one_of_max_eq`,
  `emultiplicity_two_sub_one_add_add_one`, `emultiplicity_two_pow_sub_one_of_even`: parity
  splitting of `c ± 1` for odd `c` and exact formula for `v₂(c ^ d - 1)` when `d` is even.
* `pow_even_two_pow_mul_odd_add_one_modEq`, `pow_odd_two_pow_mul_odd_add_one_modEq`: congruences
  modulo `2 ^ (v + 1)` for even and odd powers of `2 ^ v * (2 * k + 1) + 1`.
* `theorem1_even_iff`, `theorem1_of_even`, `theorem1_of_odd`, `theorem1_iff`,
  `theorem1_multiplicity_of_even`, `theorem1_multiplicity_of_odd`: necessary and sufficient
  condition and finite specializations in the regime
  `max(v₂(a + 1), v₂(a - 1)) + 1 ≤ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`.
* `theorem2_of_even`, `theorem2_even_iff`, `min_le_emultiplicity_pow_sub_pow_of_odd`,
  `emultiplicity_pow_sub_pow_of_odd_of_ne`, `succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq`,
  `theorem2_repaired_iff`, `theorem2_multiplicity_of_even`,
  `theorem2_multiplicity_of_odd_of_ne`, `counterexample_theorem2_odd_tie`: analysis of the
  complementary regime `max(v₂(c + 1), v₂(c - 1)) + v₂(d) < max(v₂(a + 1), v₂(a - 1)) + 1`,
  sharp characterization excluding the odd-`b` tie locus, and explicit counterexample at
  `(a, b, c, d) = (17, 3, 5, 4)`.

## Source correspondence

* Section 1.1 (Definition 1, `main.tex` lines 19–23): `isGreatest_dvd_multiplicity`,
  `coe_multiplicity_eq_emultiplicity`.
* Section 1.2 (Lemma 1, `main.tex` lines 24–29): `multiplicity_mul_of_prime`,
  `emultiplicity_mul_of_prime`.
* Section 1.3 (Lemma 2, `main.tex` lines 30–35): `multiplicity_add_eq_min_of_ne`,
  `min_le_multiplicity_add_of_ne`, `min_le_emultiplicity_add`, `emultiplicity_add_eq_min_of_ne`,
  `emultiplicity_sub_eq_min_of_ne`.
* Section 1.4 (Lemma 3, `main.tex` lines 36–40):
  `emultiplicity_two_pow_sub_pow_add_one_of_even`, `three_le_emultiplicity_sum_of_odd_even`,
  `emultiplicity_two_pow_sub_pow_of_even`, `three_le_multiplicity_sum_of_odd_even`,
  `multiplicity_two_pow_sub_pow_of_even`.
* Section 1.5 (Lemma 4, `main.tex` lines 41–45): `emultiplicity_two_pow_sub_pow_of_odd`,
  `multiplicity_two_pow_sub_pow_of_odd`.
* Section 2.1 (Lemma 5, `main.tex` lines 56–70):
  `four_dvd_add_one_and_emultiplicity_sub_one_of_max_eq`,
  `four_dvd_sub_one_and_emultiplicity_add_one_of_max_eq`,
  `emultiplicity_two_sub_one_add_add_one`, `emultiplicity_two_pow_sub_one_of_even`.
* Section 2.2 (Lemma 6, `main.tex` lines 218–255):
  `pow_even_two_pow_mul_odd_add_one_modEq`, `pow_odd_two_pow_mul_odd_add_one_modEq`.
* Section 2 (Theorem 1, `main.tex` lines 46–52, 131–133, 422–425): `theorem1_even_iff`,
  `theorem1_of_even`, `theorem1_of_odd`, `theorem1_iff`, `theorem1_multiplicity_of_even`,
  `theorem1_multiplicity_of_odd`.
* Section 3 (Theorem 2, `main.tex` lines 271–425): `theorem2_of_even`, `theorem2_even_iff`,
  `min_le_emultiplicity_pow_sub_pow_of_odd`, `emultiplicity_pow_sub_pow_of_odd_of_ne`,
  `succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq`, `theorem2_repaired_iff`,
  `theorem2_multiplicity_of_even`, `theorem2_multiplicity_of_odd_of_ne`,
  `counterexample_theorem2_odd_tie`.

## Formalization Notes

In Section 3 (Theorem 2, `main.tex` lines 272–276 and 394–416), the odd-`b` formula
`v₂(a ^ b - c ^ d) = min(v₂(a - 1), max(v₂(c + 1), v₂(c - 1)) + v₂(d))` is claimed under the
sole strict inequality `max(v₂(c + 1), v₂(c - 1)) + v₂(d) < max(v₂(a + 1), v₂(a - 1)) + 1`.
When `max(v₂(a + 1), v₂(a - 1)) = v₂(a - 1)` and `v₂(a - 1)` equals
`m := max(v₂(c + 1), v₂(c - 1)) + v₂(d)`, this strict inequality reduces to `m < m + 1` and holds,
yet both `a ^ b - 1` and `c ^ d - 1` have exact 2-adic valuation `m`; their odd quotients by
`2 ^ m` cancel modulo `2`, so `v₂(a ^ b - c ^ d) ≥ m + 1`
(`succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq`). For `(a, b, c, d) = (17, 3, 5, 4)`, one has
`m = 4 < 5` while `v₂(17 ^ 3 - 5 ^ 4) = v₂(4288) = 6 ≠ 4` (`counterexample_theorem2_odd_tie`).
Excluding the tie `v₂(a - 1) = m` yields the exact necessary and sufficient characterization
proved under standard Lean axioms in `theorem2_repaired_iff`.
-/

public section

namespace Papers.arxiv_2108_13471

/-! ### Private helpers -/

private lemma finiteMultiplicity_prime_int {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    FiniteMultiplicity (p : ℤ) n :=
  Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hn⟩

private lemma finiteMultiplicity_two_int {n : ℤ} (hn : n ≠ 0) :
    FiniteMultiplicity (2 : ℤ) n :=
  finiteMultiplicity_prime_int Nat.prime_two hn

private lemma coe_multiplicity_two_eq {n : ℤ} (hn : n ≠ 0) :
    (multiplicity (2 : ℤ) n : ℕ∞) = emultiplicity (2 : ℤ) n :=
  (finiteMultiplicity_two_int hn).emultiplicity_eq_multiplicity.symm

private lemma odd_int_of_odd_nat {a : ℕ} (ha : Odd a) : Odd (a : ℤ) := by
  obtain ⟨k, rfl⟩ := ha
  exact ⟨k, by push_cast; ring⟩

private lemma enat_coe_max (x y : ℕ) : ((max x y : ℕ) : ℕ∞) = max (x : ℕ∞) (y : ℕ∞) := by
  rcases le_total x y with h | h <;> simp [h]

private lemma enat_coe_min (x y : ℕ) : ((min x y : ℕ) : ℕ∞) = min (x : ℕ∞) (y : ℕ∞) := by
  rcases le_total x y with h | h <;> simp [h]

private lemma enat_lt_add_one {x : ℕ∞} (hx : x < ⊤) : x < x + 1 := by
  lift x to ℕ using hx.ne
  exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self x)

private lemma one_le_emultiplicity_two_of_even {z : ℤ} (hz : Even z) :
    1 ≤ emultiplicity (2 : ℤ) z := by
  have hdvd : (2 : ℤ) ^ 1 ∣ z := by simpa using even_iff_two_dvd.mp hz
  exact le_emultiplicity_of_pow_dvd hdvd

private lemma one_le_emultiplicity_two_nat_of_even {n : ℕ} (hn : Even n) :
    1 ≤ emultiplicity (2 : ℤ) n := by
  refine one_le_emultiplicity_two_of_even ?_
  obtain ⟨k, rfl⟩ := hn
  exact ⟨k, by push_cast; ring⟩

private lemma odd_parity_split {c : ℤ} (hc : Odd c) :
    ((4 : ℤ) ∣ c + 1 ∧ 2 ≤ emultiplicity (2 : ℤ) (c + 1) ∧
        emultiplicity (2 : ℤ) (c - 1) = 1) ∨
      ((4 : ℤ) ∣ c - 1 ∧ 2 ≤ emultiplicity (2 : ℤ) (c - 1) ∧
        emultiplicity (2 : ℤ) (c + 1) = 1) := by
  obtain ⟨k, rfl⟩ := hc
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · right
    have h4 : (4 : ℤ) ∣ 2 * (m + m) + 1 - 1 := ⟨m, by ring⟩
    have h2le : 2 ≤ emultiplicity (2 : ℤ) (2 * (m + m) + 1 - 1) := by
      have hdvd : (2 : ℤ) ^ 2 ∣ 2 * (m + m) + 1 - 1 := by simpa using h4
      exact le_emultiplicity_of_pow_dvd hdvd
    have heq1 : emultiplicity (2 : ℤ) (2 * (m + m) + 1 + 1) = 1 := by
      rw [← Nat.cast_one]
      refine emultiplicity_eq_of_dvd_of_not_dvd ⟨2 * m + 1, by ring⟩ ?_
      rintro ⟨q, hq⟩
      omega
    exact ⟨h4, h2le, heq1⟩
  · left
    have h4 : (4 : ℤ) ∣ 2 * (2 * m + 1) + 1 + 1 := ⟨m + 1, by ring⟩
    have h2le : 2 ≤ emultiplicity (2 : ℤ) (2 * (2 * m + 1) + 1 + 1) := by
      have hdvd : (2 : ℤ) ^ 2 ∣ 2 * (2 * m + 1) + 1 + 1 := by simpa using h4
      exact le_emultiplicity_of_pow_dvd hdvd
    have heq1 : emultiplicity (2 : ℤ) (2 * (2 * m + 1) + 1 - 1) = 1 := by
      rw [← Nat.cast_one]
      refine emultiplicity_eq_of_dvd_of_not_dvd ⟨2 * m + 1, by ring⟩ ?_
      rintro ⟨q, hq⟩
      omega
    exact ⟨h4, h2le, heq1⟩

private lemma add_one_le_emultiplicity_two_sub_of_eq {x y : ℤ}
    (h : emultiplicity (2 : ℤ) x = emultiplicity (2 : ℤ) y) :
    emultiplicity (2 : ℤ) y + 1 ≤ emultiplicity (2 : ℤ) (x - y) := by
  cases hy : emultiplicity (2 : ℤ) y with
  | top =>
    have hx : emultiplicity (2 : ℤ) x = ⊤ := h.trans hy
    have hx0 : x = 0 := by
      by_contra hx0
      exact finiteMultiplicity_iff_emultiplicity_ne_top.mp (finiteMultiplicity_two_int hx0) hx
    have hy0 : y = 0 := by
      by_contra hy0
      exact finiteMultiplicity_iff_emultiplicity_ne_top.mp (finiteMultiplicity_two_int hy0) hy
    simp [hx0, hy0]
  | coe m =>
    have hx : emultiplicity (2 : ℤ) x = m := h.trans hy
    obtain ⟨⟨qx, rfl⟩, hnx⟩ := emultiplicity_eq_coe.mp hx
    obtain ⟨⟨qy, rfl⟩, hny⟩ := emultiplicity_eq_coe.mp hy
    have hqx : Odd qx := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨rx, rfl⟩
      exact hnx ⟨rx, by ring⟩
    have hqy : Odd qy := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨ry, rfl⟩
      exact hny ⟨ry, by ring⟩
    obtain ⟨r, hr⟩ := hqx.sub_odd hqy
    have hdvd : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ m * qx - (2 : ℤ) ^ m * qy := by
      refine ⟨r, ?_⟩
      calc
        (2 : ℤ) ^ m * qx - (2 : ℤ) ^ m * qy = (2 : ℤ) ^ m * (qx - qy) := by ring
        _ = (2 : ℤ) ^ m * (r + r) := by rw [hr]
        _ = (2 : ℤ) ^ (m + 1) * r := by ring
    exact le_emultiplicity_of_pow_dvd hdvd

/-! ### Section 1.1: Definition of the `p`-adic valuation -/

/-- For a prime `p` and a nonzero integer `n`, `multiplicity (p : ℤ) n` is the greatest natural
number `k` such that `(p : ℤ) ^ k` divides `n`. -/
theorem isGreatest_dvd_multiplicity {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    IsGreatest {k : ℕ | (p : ℤ) ^ k ∣ n} (multiplicity (p : ℤ) n) :=
  ⟨pow_multiplicity_dvd (p : ℤ) n, fun _ hk =>
    (finiteMultiplicity_prime_int hp hn).le_multiplicity_of_pow_dvd hk⟩

/-- For a prime `p` and a nonzero integer `n`, the coercion of `multiplicity (p : ℤ) n` to `ℕ∞`
agrees with `emultiplicity (p : ℤ) n`. -/
theorem coe_multiplicity_eq_emultiplicity {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    (multiplicity (p : ℤ) n : ℕ∞) = emultiplicity (p : ℤ) n :=
  (finiteMultiplicity_prime_int hp hn).emultiplicity_eq_multiplicity.symm

/-! ### Section 1.2: Multiplicativity of the `p`-adic valuation -/

/-- For a prime `p` and nonzero integers `a` and `b`, the `p`-adic valuation of `a * b` is the sum
of the `p`-adic valuations of `a` and `b`. -/
theorem multiplicity_mul_of_prime {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity (p : ℤ) (a * b) = multiplicity (p : ℤ) a + multiplicity (p : ℤ) b :=
  multiplicity_mul (Nat.prime_iff_prime_int.mp hp)
    (finiteMultiplicity_prime_int hp (mul_ne_zero ha hb))

/-- For a prime `p` and arbitrary integers `a` and `b`, the extended `p`-adic valuation of `a * b`
is the sum of the extended `p`-adic valuations of `a` and `b`. -/
theorem emultiplicity_mul_of_prime {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    emultiplicity (p : ℤ) (a * b) = emultiplicity (p : ℤ) a + emultiplicity (p : ℤ) b :=
  emultiplicity_mul (Nat.prime_iff_prime_int.mp hp)

/-! ### Section 1.3: Ultrametric inequality and distinct-valuation equality -/

/-- For a prime `p` and nonzero integers `a` and `b` with distinct `p`-adic valuations, `a + b` is
automatically nonzero and its `p`-adic valuation equals the minimum of the valuations of `a` and
`b`. -/
theorem multiplicity_add_eq_min_of_ne {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : multiplicity (p : ℤ) a ≠ multiplicity (p : ℤ) b) :
    multiplicity (p : ℤ) (a + b) = min (multiplicity (p : ℤ) a) (multiplicity (p : ℤ) b) :=
  multiplicity_add_eq_min (finiteMultiplicity_prime_int hp ha)
    (finiteMultiplicity_prime_int hp hb) hne

/-- For a prime `p` and nonzero integers `a` and `b` with distinct `p`-adic valuations, the
`p`-adic valuation of `a + b` is at least the minimum of the valuations of `a` and `b`. -/
theorem min_le_multiplicity_add_of_ne {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : multiplicity (p : ℤ) a ≠ multiplicity (p : ℤ) b) :
    min (multiplicity (p : ℤ) a) (multiplicity (p : ℤ) b) ≤ multiplicity (p : ℤ) (a + b) :=
  (multiplicity_add_eq_min_of_ne hp ha hb hne).ge

/-- For any natural number `p` and integers `a` and `b`, the extended `p`-adic multiplicity of
`a + b` is at least the minimum of the extended multiplicities of `a` and `b`. -/
theorem min_le_emultiplicity_add (p : ℕ) (a b : ℤ) :
    min (emultiplicity (p : ℤ) a) (emultiplicity (p : ℤ) b) ≤ emultiplicity (p : ℤ) (a + b) :=
  _root_.min_le_emultiplicity_add

/-- When `a` and `b` have distinct extended `p`-adic multiplicities, the extended multiplicity of
`a + b` equals their minimum. -/
theorem emultiplicity_add_eq_min_of_ne {p : ℕ} {a b : ℤ}
    (hne : emultiplicity (p : ℤ) a ≠ emultiplicity (p : ℤ) b) :
    emultiplicity (p : ℤ) (a + b) = min (emultiplicity (p : ℤ) a) (emultiplicity (p : ℤ) b) :=
  emultiplicity_add_eq_min hne

/-- When `a` and `b` have distinct extended `p`-adic multiplicities, the extended multiplicity of
`a - b` equals their minimum. -/
theorem emultiplicity_sub_eq_min_of_ne {p : ℕ} {a b : ℤ}
    (hne : emultiplicity (p : ℤ) a ≠ emultiplicity (p : ℤ) b) :
    emultiplicity (p : ℤ) (a - b) = min (emultiplicity (p : ℤ) a) (emultiplicity (p : ℤ) b) := by
  rw [sub_eq_add_neg, emultiplicity_add_eq_min (by simpa using hne), emultiplicity_neg]

/-! ### Section 1.4: Lifting the exponent at `p = 2` for even exponents -/

/-- For odd integers `x` and `y` and an even natural exponent `n`,
`v₂(x ^ n - y ^ n) + 1 = v₂(x - y) + v₂(x + y) + v₂(n)` in `ℕ∞`. -/
theorem emultiplicity_two_pow_sub_pow_add_one_of_even {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Even n) :
    emultiplicity (2 : ℤ) (x ^ n - y ^ n) + 1 =
      emultiplicity (2 : ℤ) (x - y) + emultiplicity (2 : ℤ) (x + y) + emultiplicity (2 : ℤ) n := by
  have hxy : (2 : ℤ) ∣ x - y := even_iff_two_dvd.mp (hx.sub_odd hy)
  have hx2 : ¬(2 : ℤ) ∣ x := by rwa [← even_iff_two_dvd, Int.not_even_iff_odd]
  rw [Int.two_pow_sub_pow hxy hx2 hn,
    add_comm (emultiplicity (2 : ℤ) (x + y)) (emultiplicity (2 : ℤ) (x - y))]

/-- For odd integers `x` and `y` and an even natural exponent `n`, each of `x - y`, `x + y`, and
`n` is even, so the sum of their extended 2-adic valuations is at least `3`. -/
theorem three_le_emultiplicity_sum_of_odd_even {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Even n) :
    3 ≤ emultiplicity (2 : ℤ) (x - y) + emultiplicity (2 : ℤ) (x + y) +
      emultiplicity (2 : ℤ) n := by
  have h1 := one_le_emultiplicity_two_of_even (hx.sub_odd hy)
  have h2 := one_le_emultiplicity_two_of_even (hx.add_odd hy)
  have h3 := one_le_emultiplicity_two_nat_of_even hn
  calc
    (3 : ℕ∞) = 1 + 1 + 1 := rfl
    _ ≤ emultiplicity (2 : ℤ) (x - y) + emultiplicity (2 : ℤ) (x + y) +
          emultiplicity (2 : ℤ) n := add_le_add (add_le_add h1 h2) h3

/-- For odd integers `x` and `y` and an even natural exponent `n`,
`v₂(x ^ n - y ^ n) = v₂(x - y) + v₂(x + y) + v₂(n) - 1` in `ℕ∞` (including the infinite case when
`n = 0` or `x = ±y`). -/
theorem emultiplicity_two_pow_sub_pow_of_even {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Even n) :
    emultiplicity (2 : ℤ) (x ^ n - y ^ n) =
      emultiplicity (2 : ℤ) (x - y) + emultiplicity (2 : ℤ) (x + y) +
        emultiplicity (2 : ℤ) n - 1 := by
  rw [← emultiplicity_two_pow_sub_pow_add_one_of_even hx hy hn]
  cases emultiplicity (2 : ℤ) (x ^ n - y ^ n) <;> simp

/-- Finite `ℕ`-valued lower bound `3 ≤ v₂(x - y) + v₂(x + y) + v₂(n)` for odd integers `x, y` and
a nonzero even exponent `n` with `x ^ n ≠ y ^ n`. -/
theorem three_le_multiplicity_sum_of_odd_even {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (hxy : x ^ n ≠ y ^ n) :
    3 ≤ multiplicity (2 : ℤ) (x - y) + multiplicity (2 : ℤ) (x + y) + multiplicity (2 : ℤ) n := by
  have hsub0 : x - y ≠ 0 := fun h => hxy (by rw [sub_eq_zero.mp h])
  have hadd0 : x + y ≠ 0 := fun h =>
    hxy (by rw [eq_neg_of_add_eq_zero_left h, hn.neg_pow])
  have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have h3 := three_le_emultiplicity_sum_of_odd_even hx hy hn
  rw [← coe_multiplicity_two_eq hsub0, ← coe_multiplicity_two_eq hadd0,
    ← coe_multiplicity_two_eq hnZ] at h3
  exact ENat.natCast_le_natCast.mp h3

/-- Finite `ℕ`-valued 2-adic lifting-the-exponent formula for odd integers `x, y` and a nonzero
even exponent `n` with `x ^ n ≠ y ^ n`. -/
theorem multiplicity_two_pow_sub_pow_of_even {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (hxy : x ^ n ≠ y ^ n) :
    multiplicity (2 : ℤ) (x ^ n - y ^ n) =
      multiplicity (2 : ℤ) (x - y) + multiplicity (2 : ℤ) (x + y) +
        multiplicity (2 : ℤ) n - 1 := by
  have hpow0 : x ^ n - y ^ n ≠ 0 := sub_ne_zero.mpr hxy
  have hsub0 : x - y ≠ 0 := fun h => hxy (by rw [sub_eq_zero.mp h])
  have hadd0 : x + y ≠ 0 := fun h =>
    hxy (by rw [eq_neg_of_add_eq_zero_left h, hn.neg_pow])
  have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have heq := emultiplicity_two_pow_sub_pow_add_one_of_even hx hy hn
  rw [← coe_multiplicity_two_eq hpow0, ← coe_multiplicity_two_eq hsub0,
    ← coe_multiplicity_two_eq hadd0, ← coe_multiplicity_two_eq hnZ] at heq
  have hnat : multiplicity (2 : ℤ) (x ^ n - y ^ n) + 1 =
      multiplicity (2 : ℤ) (x - y) + multiplicity (2 : ℤ) (x + y) + multiplicity (2 : ℤ) n :=
    ENat.natCast_inj.mp heq
  omega

/-! ### Section 1.5: Lifting the exponent at `p = 2` for odd exponents -/

/-- For odd integers `x` and `y` and an odd natural exponent `n`, the extended 2-adic valuation of
`x ^ n - y ^ n` equals that of `x - y`. -/
theorem emultiplicity_two_pow_sub_pow_of_odd {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Odd n) :
    emultiplicity (2 : ℤ) (x ^ n - y ^ n) = emultiplicity (2 : ℤ) (x - y) :=
  emultiplicity_pow_sub_pow_of_prime Int.prime_two
    (even_iff_two_dvd.mp (hx.sub_odd hy))
    (by rwa [← even_iff_two_dvd, Int.not_even_iff_odd])
    (by exact_mod_cast hn.not_two_dvd_nat)

/-- For odd integers `x` and `y` and an odd natural exponent `n`, the `ℕ`-valued 2-adic valuation
of `x ^ n - y ^ n` equals that of `x - y` (with `x ^ n = y ^ n ↔ x = y` since `n` is odd). -/
theorem multiplicity_two_pow_sub_pow_of_odd {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : Odd n) :
    multiplicity (2 : ℤ) (x ^ n - y ^ n) = multiplicity (2 : ℤ) (x - y) :=
  multiplicity_eq_of_emultiplicity_eq (emultiplicity_two_pow_sub_pow_of_odd hx hy hn)

/-! ### Section 2.1: Parity splitting of `c ± 1` and valuation of `c ^ d - 1` -/

/-- For an odd integer `c`, if `v₂(c + 1)` achieves `max(v₂(c + 1), v₂(c - 1))`, then `4 ∣ c + 1`,
`2 ≤ v₂(c + 1)`, and `v₂(c - 1) = 1`. -/
theorem four_dvd_add_one_and_emultiplicity_sub_one_of_max_eq {c : ℤ} (hc : Odd c)
    (hmax : max (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) =
      emultiplicity (2 : ℤ) (c + 1)) :
    (4 : ℤ) ∣ c + 1 ∧ 2 ≤ emultiplicity (2 : ℤ) (c + 1) ∧ emultiplicity (2 : ℤ) (c - 1) = 1 := by
  rcases odd_parity_split hc with h | ⟨_, h2le, heq1⟩
  · exact h
  · exfalso
    have hle : emultiplicity (2 : ℤ) (c - 1) ≤ emultiplicity (2 : ℤ) (c + 1) :=
      hmax ▸ le_max_right _ _
    have h21 : (2 : ℕ∞) ≤ 1 := h2le.trans (hle.trans_eq heq1)
    norm_num at h21

/-- For an odd integer `c`, if `v₂(c - 1)` achieves `max(v₂(c + 1), v₂(c - 1))`, then `4 ∣ c - 1`,
`2 ≤ v₂(c - 1)`, and `v₂(c + 1) = 1`. -/
theorem four_dvd_sub_one_and_emultiplicity_add_one_of_max_eq {c : ℤ} (hc : Odd c)
    (hmax : max (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) =
      emultiplicity (2 : ℤ) (c - 1)) :
    (4 : ℤ) ∣ c - 1 ∧ 2 ≤ emultiplicity (2 : ℤ) (c - 1) ∧ emultiplicity (2 : ℤ) (c + 1) = 1 := by
  rcases odd_parity_split hc with ⟨_, h2le, heq1⟩ | h
  · exfalso
    have hle : emultiplicity (2 : ℤ) (c + 1) ≤ emultiplicity (2 : ℤ) (c - 1) :=
      hmax ▸ le_max_left _ _
    have h21 : (2 : ℕ∞) ≤ 1 := h2le.trans (hle.trans_eq heq1)
    norm_num at h21
  · exact h

/-- For an odd integer `c`, one of `c - 1` and `c + 1` has 2-adic valuation `1`, so the sum of
their extended 2-adic valuations equals `max(v₂(c + 1), v₂(c - 1)) + 1`. -/
theorem emultiplicity_two_sub_one_add_add_one {c : ℤ} (hc : Odd c) :
    emultiplicity (2 : ℤ) (c - 1) + emultiplicity (2 : ℤ) (c + 1) =
      max (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) + 1 := by
  rcases max_choice (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) with h | h
  · obtain ⟨_, _, heq1⟩ := four_dvd_add_one_and_emultiplicity_sub_one_of_max_eq hc h
    rw [h, heq1, add_comm]
  · obtain ⟨_, _, heq1⟩ := four_dvd_sub_one_and_emultiplicity_add_one_of_max_eq hc h
    rw [h, heq1]

/-- For an odd integer `c` and an even natural exponent `d`, the extended 2-adic valuation of
`c ^ d - 1` equals `max(v₂(c + 1), v₂(c - 1)) + v₂(d)` unconditionally in `ℕ∞`. -/
theorem emultiplicity_two_pow_sub_one_of_even {c : ℤ} (hc : Odd c) {d : ℕ} (hd : Even d) :
    emultiplicity (2 : ℤ) (c ^ d - 1) =
      max (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) +
        emultiplicity (2 : ℤ) d := by
  have h1 := emultiplicity_two_pow_sub_pow_add_one_of_even hc odd_one hd
  rw [one_pow, emultiplicity_two_sub_one_add_add_one hc, add_right_comm] at h1
  exact le_antisymm
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h1.le)
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h1.ge)

/-! ### Section 2.2: Binomial congruences modulo `2 ^ (v + 1)` -/

/-- For `1 ≤ v`, any integer `k`, and any natural `p`, an even power `(2 * p)` of
`2 ^ v * (2 * k + 1) + 1` is congruent to `1` modulo `2 ^ (v + 1)`. -/
theorem pow_even_two_pow_mul_odd_add_one_modEq {v : ℕ} (hv : 1 ≤ v) (k : ℤ) (p : ℕ) :
    ((2 : ℤ) ^ v * (2 * k + 1) + 1) ^ (2 * p) ≡ 1 [ZMOD (2 : ℤ) ^ (v + 1)] := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have hsq : ((2 : ℤ) ^ (u + 1) * (2 * k + 1) + 1) ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ (u + 2)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-((2 : ℤ) ^ u * (2 * k + 1) ^ 2 + (2 * k + 1)), by ring⟩
  simpa [pow_mul] using hsq.pow p

/-- For `1 ≤ v`, any integer `k`, and an odd natural exponent `b`, the `b`-th power of
`2 ^ v * (2 * k + 1) + 1` is congruent to `2 ^ v + 1` modulo `2 ^ (v + 1)`. -/
theorem pow_odd_two_pow_mul_odd_add_one_modEq {v : ℕ} (hv : 1 ≤ v) (k : ℤ) {b : ℕ}
    (hb : Odd b) :
    ((2 : ℤ) ^ v * (2 * k + 1) + 1) ^ b ≡ (2 : ℤ) ^ v + 1 [ZMOD (2 : ℤ) ^ (v + 1)] := by
  obtain ⟨p, rfl⟩ := hb
  have heven := pow_even_two_pow_mul_odd_add_one_modEq hv k p
  have hbase : (2 : ℤ) ^ v * (2 * k + 1) + 1 ≡ (2 : ℤ) ^ v + 1 [ZMOD (2 : ℤ) ^ (v + 1)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-k, by ring⟩
  simpa [pow_add] using heven.mul hbase

/-! ### Section 2: Valuation bounds when `max(v₂(a + 1), v₂(a - 1)) + 1 ≤ m_c` -/

private lemma emultiplicity_nat_pow_sub_one_of_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    emultiplicity (2 : ℤ) ((a : ℤ) ^ b - 1) = emultiplicity (2 : ℤ) ((a : ℤ) - 1) := by
  simpa using emultiplicity_two_pow_sub_pow_of_odd (odd_int_of_odd_nat ha) odd_one hb

private lemma emultiplicity_nat_pow_sub_one_of_even {c d : ℕ} (hc : Odd c) (hd : Even d) :
    emultiplicity (2 : ℤ) ((c : ℤ) ^ d - 1) =
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d :=
  emultiplicity_two_pow_sub_one_of_even (odd_int_of_odd_nat hc) hd

private lemma max_add_one_le_emultiplicity_nat_pow_sub_one_of_even {a b : ℕ}
    (ha : Odd a) (hb : Even b) :
    max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
      emultiplicity (2 : ℤ) ((a : ℤ) ^ b - 1) := by
  rw [emultiplicity_nat_pow_sub_one_of_even ha hb]
  exact add_le_add_right (one_le_emultiplicity_two_nat_of_even hb) _

private lemma coe_max_add_multiplicity_two {c d : ℕ} (hc1 : 1 < c) (hd0 : 0 < d) :
    ((max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        multiplicity (2 : ℤ) d : ℕ) : ℕ∞) =
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d := by
  rw [ENat.natCast_add, enat_coe_max,
    coe_multiplicity_two_eq (by omega : (c : ℤ) + 1 ≠ 0),
    coe_multiplicity_two_eq (by omega : (c : ℤ) - 1 ≠ 0),
    coe_multiplicity_two_eq (by omega : (d : ℤ) ≠ 0)]

private lemma coe_max_add_one_multiplicity_two {a : ℕ} (ha1 : 1 < a) :
    ((max (multiplicity (2 : ℤ) ((a : ℤ) + 1)) (multiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 : ℕ) :
        ℕ∞) =
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 := by
  rw [ENat.natCast_add, ENat.natCast_one, enat_coe_max,
    coe_multiplicity_two_eq (by omega : (a : ℤ) + 1 ≠ 0),
    coe_multiplicity_two_eq (by omega : (a : ℤ) - 1 ≠ 0)]

/-- For odd `a, c : ℕ` and even `b, d : ℕ`, the lower bound
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ v₂(a ^ b - c ^ d)` holds if and only if
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`. -/
theorem theorem1_even_iff {a b c d : ℕ} (ha : Odd a) (hb : Even b) (hc : Odd c) (hd : Even d) :
    max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) ↔
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d := by
  have hab1 := max_add_one_le_emultiplicity_nat_pow_sub_one_of_even ha hb
  have hcd1 := emultiplicity_nat_pow_sub_one_of_even hc hd
  have hsub : (a : ℤ) ^ b - (c : ℤ) ^ d = ((a : ℤ) ^ b - 1) - ((c : ℤ) ^ d - 1) := by ring
  constructor
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have hgt :
        emultiplicity (2 : ℤ) ((c : ℤ) ^ d - 1) < emultiplicity (2 : ℤ) ((a : ℤ) ^ b - 1) :=
      (hcd1 ▸ hlt).trans_le hab1
    rw [hsub, emultiplicity_sub_of_gt hgt, hcd1] at hle
    exact not_lt_of_ge hle hlt
  · intro hcond
    rw [hsub, sub_eq_add_neg]
    refine (le_min hab1 ?_).trans _root_.min_le_emultiplicity_add
    rwa [emultiplicity_neg, hcd1]

/-- For odd `a, c : ℕ` and even `b, d : ℕ`, if
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`, then
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ v₂(a ^ b - c ^ d)`. -/
theorem theorem1_of_even {a b c d : ℕ} (ha : Odd a) (hb : Even b) (hc : Odd c) (hd : Even d)
    (hcond :
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d) :
    max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
      emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) :=
  (theorem1_even_iff ha hb hc hd).mpr hcond

/-- For odd `a, b, c : ℕ` and even `d : ℕ`, if
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`, then the extended 2-adic
valuation of `a ^ b - c ^ d` equals
`min(v₂(a - 1), max(v₂(c + 1), v₂(c - 1)) + v₂(d))` (which equals `v₂(a - 1)`). -/
theorem theorem1_of_odd {a b c d : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    (hcond :
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d) :
    emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
      min (emultiplicity (2 : ℤ) ((a : ℤ) - 1))
        (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d) := by
  by_cases ha1 : a = 1
  · subst ha1
    have hcond_top :
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d = ⊤ := by
      simpa using hcond
    have hcd_top : emultiplicity (2 : ℤ) ((c : ℤ) ^ d - 1) = ⊤ :=
      (emultiplicity_nat_pow_sub_one_of_even hc hd).trans hcond_top
    have hcd_zero : (c : ℤ) ^ d - 1 = 0 := by
      by_contra h0
      exact finiteMultiplicity_iff_emultiplicity_ne_top.mp (finiteMultiplicity_two_int h0) hcd_top
    have hpow_zero : (1 : ℤ) ^ b - (c : ℤ) ^ d = 0 := by
      rw [one_pow]
      omega
    rw [Nat.cast_one, hpow_zero, emultiplicity_zero_right, hcond_top]
    simp
  · have ha_gt1 : 1 < a := Nat.lt_of_le_of_ne ha.pos (Ne.symm ha1)
    have hfin_add : emultiplicity (2 : ℤ) ((a : ℤ) + 1) < ⊤ :=
      emultiplicity_lt_top.mpr (finiteMultiplicity_two_int (by omega))
    have hfin_sub : emultiplicity (2 : ℤ) ((a : ℤ) - 1) < ⊤ :=
      emultiplicity_lt_top.mpr (finiteMultiplicity_two_int (by omega))
    have hlt : emultiplicity (2 : ℤ) ((a : ℤ) - 1) <
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d :=
      ((le_max_right _ _).trans_lt (enat_lt_add_one (max_lt hfin_add hfin_sub))).trans_le hcond
    have hne' :
        emultiplicity (2 : ℤ) ((a : ℤ) ^ b - 1) ≠
          emultiplicity (2 : ℤ) (-((c : ℤ) ^ d - 1)) := by
      rw [emultiplicity_neg, emultiplicity_nat_pow_sub_one_of_odd ha hb,
        emultiplicity_nat_pow_sub_one_of_even hc hd]
      exact hlt.ne
    have hsub : (a : ℤ) ^ b - (c : ℤ) ^ d = ((a : ℤ) ^ b - 1) + -((c : ℤ) ^ d - 1) := by ring
    rw [hsub, emultiplicity_add_eq_min hne', emultiplicity_neg,
      emultiplicity_nat_pow_sub_one_of_odd ha hb, emultiplicity_nat_pow_sub_one_of_even hc hd]

/-- Full equivalence over all exponents `b : ℕ`: for odd `a, c : ℕ` and even `d : ℕ`, the even-`b`
lower bound and odd-`b` exact valuation formula hold for all `b : ℕ` if and only if
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`. -/
theorem theorem1_iff {a c d : ℕ} (ha : Odd a) (hc : Odd c) (hd : Even d) :
    (∀ b : ℕ,
      (Even b →
        max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
          emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d)) ∧
      (Odd b →
        emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
          min (emultiplicity (2 : ℤ) ((a : ℤ) - 1))
            (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
              emultiplicity (2 : ℤ) d))) ↔
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d :=
  ⟨fun h => (theorem1_even_iff ha even_two hc hd).mp ((h 2).1 even_two),
    fun hcond _ => ⟨fun hb => theorem1_of_even ha hb hc hd hcond,
      fun hb => theorem1_of_odd ha hb hc hd hcond⟩⟩

/-- Finite `ℕ`-valued specialization of the even-`b` valuation lower bound for `1 < a`, `1 < c`,
`0 < d`, and `a ^ b ≠ c ^ d`. -/
theorem theorem1_multiplicity_of_even {a b c d : ℕ} (ha1 : 1 < a) (hc1 : 1 < c) (hd0 : 0 < d)
    (ha : Odd a) (hb : Even b) (hc : Odd c) (hd : Even d) (hne : (a : ℤ) ^ b ≠ (c : ℤ) ^ d)
    (hcond :
      max (multiplicity (2 : ℤ) ((a : ℤ) + 1)) (multiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          multiplicity (2 : ℤ) d) :
    max (multiplicity (2 : ℤ) ((a : ℤ) + 1)) (multiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
      multiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) := by
  have hecond :
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d := by
    rw [← coe_max_add_one_multiplicity_two ha1, ← coe_max_add_multiplicity_two hc1 hd0]
    exact ENat.natCast_le_natCast.mpr hcond
  have hres := theorem1_of_even ha hb hc hd hecond
  rw [← coe_max_add_one_multiplicity_two ha1,
    ← coe_multiplicity_two_eq (sub_ne_zero.mpr hne)] at hres
  exact ENat.natCast_le_natCast.mp hres

/-- Finite `ℕ`-valued specialization of the odd-`b` exact valuation formula for `1 < a`, `1 < c`,
and `0 < d` in the regime
`max(v₂(a + 1), v₂(a - 1)) + 1 ≤ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`. -/
theorem theorem1_multiplicity_of_odd {a b c d : ℕ} (ha1 : 1 < a) (hc1 : 1 < c) (hd0 : 0 < d)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    (hcond :
      max (multiplicity (2 : ℤ) ((a : ℤ) + 1)) (multiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          multiplicity (2 : ℤ) d) :
    multiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
      min (multiplicity (2 : ℤ) ((a : ℤ) - 1))
        (max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          multiplicity (2 : ℤ) d) := by
  have hecond :
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ≤
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d := by
    rw [← coe_max_add_one_multiplicity_two ha1, ← coe_max_add_multiplicity_two hc1 hd0]
    exact ENat.natCast_le_natCast.mpr hcond
  have hres := theorem1_of_odd ha hb hc hd hecond
  rw [← coe_multiplicity_two_eq (by omega : (a : ℤ) - 1 ≠ 0),
    ← coe_max_add_multiplicity_two hc1 hd0, ← enat_coe_min] at hres
  exact multiplicity_eq_of_emultiplicity_eq_some hres

/-! ### Section 3: Exact valuations when `m_c < max(v₂(a + 1), v₂(a - 1)) + 1` and tie locus -/

/-- For odd `a, c : ℕ` and even `b, d : ℕ`, if
`max(v₂(c + 1), v₂(c - 1)) + v₂(d) < max(v₂(a + 1), v₂(a - 1)) + 1`, then the extended 2-adic
valuation of `a ^ b - c ^ d` equals `max(v₂(c + 1), v₂(c - 1)) + v₂(d)`. -/
theorem theorem2_of_even {a b c d : ℕ} (ha : Odd a) (hb : Even b) (hc : Odd c) (hd : Even d)
    (hcond :
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d <
        max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1) :
    emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d := by
  have hab1 := max_add_one_le_emultiplicity_nat_pow_sub_one_of_even ha hb
  have hcd1 := emultiplicity_nat_pow_sub_one_of_even hc hd
  have hgt : emultiplicity (2 : ℤ) ((c : ℤ) ^ d - 1) < emultiplicity (2 : ℤ) ((a : ℤ) ^ b - 1) :=
    (hcd1 ▸ hcond).trans_le hab1
  have hsub : (a : ℤ) ^ b - (c : ℤ) ^ d = ((a : ℤ) ^ b - 1) - ((c : ℤ) ^ d - 1) := by ring
  rw [hsub, emultiplicity_sub_of_gt hgt, hcd1]

/-- For `1 < a` with odd `a, c : ℕ` and even `d : ℕ`, the identity
`v₂(a ^ b - c ^ d) = max(v₂(c + 1), v₂(c - 1)) + v₂(d)` holds for all even `b : ℕ` if and only if
`max(v₂(c + 1), v₂(c - 1)) + v₂(d) < max(v₂(a + 1), v₂(a - 1)) + 1`. -/
theorem theorem2_even_iff {a c d : ℕ} (ha1 : 1 < a) (ha : Odd a) (hc : Odd c) (hd : Even d) :
    (∀ b : ℕ, Even b →
        emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
          max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
            emultiplicity (2 : ℤ) d) ↔
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d <
        max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 := by
  refine ⟨fun h => ?_, fun hcond _ hb => theorem2_of_even ha hb hc hd hcond⟩
  by_contra hge
  rw [not_lt] at hge
  have hem2 : emultiplicity (2 : ℤ) (2 : ℕ) = 1 :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have ha2 : emultiplicity (2 : ℤ) ((a : ℤ) ^ 2 - 1) =
      max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 := by
    rw [emultiplicity_nat_pow_sub_one_of_even ha even_two, hem2]
  have hcd1 := emultiplicity_nat_pow_sub_one_of_even hc hd
  have hfin_add : emultiplicity (2 : ℤ) ((a : ℤ) + 1) < ⊤ :=
    emultiplicity_lt_top.mpr (finiteMultiplicity_two_int (by omega))
  have hfin_sub : emultiplicity (2 : ℤ) ((a : ℤ) - 1) < ⊤ :=
    emultiplicity_lt_top.mpr (finiteMultiplicity_two_int (by omega))
  have ha2_lt_top : emultiplicity (2 : ℤ) ((a : ℤ) ^ 2 - 1) < ⊤ := by
    rw [ha2]
    exact ENat.add_lt_top.mpr ⟨max_lt hfin_add hfin_sub, ENat.one_lt_top⟩
  have h2 := h 2 even_two
  rw [← ha2, ← hcd1] at hge
  rw [← hcd1] at h2
  have hsub : (a : ℤ) ^ 2 - (c : ℤ) ^ d = ((a : ℤ) ^ 2 - 1) - ((c : ℤ) ^ d - 1) := by ring
  rcases hge.eq_or_lt with heq | hlt
  · have hsucc := add_one_le_emultiplicity_two_sub_of_eq heq
    rw [← hsub, h2, ← heq] at hsucc
    exact not_le_of_gt (enat_lt_add_one ha2_lt_top) hsucc
  · have hne' :
        emultiplicity (2 : ℤ) ((a : ℤ) ^ 2 - 1) ≠
          emultiplicity (2 : ℤ) (-((c : ℤ) ^ d - 1)) := by
      rw [emultiplicity_neg]
      exact hlt.ne
    rw [hsub, sub_eq_add_neg ((a : ℤ) ^ 2 - 1), emultiplicity_add_eq_min hne',
      emultiplicity_neg, min_eq_left hlt.le] at h2
    exact hlt.ne h2

/-- For odd `a, b, c : ℕ` and even `d : ℕ`, the extended 2-adic valuation of `a ^ b - c ^ d` is
always at least `min(v₂(a - 1), max(v₂(c + 1), v₂(c - 1)) + v₂(d))`. -/
theorem min_le_emultiplicity_pow_sub_pow_of_odd {a b c d : ℕ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d) :
    min (emultiplicity (2 : ℤ) ((a : ℤ) - 1))
      (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d) ≤
      emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) := by
  have hsub : (a : ℤ) ^ b - (c : ℤ) ^ d = ((a : ℤ) ^ b - 1) + -((c : ℤ) ^ d - 1) := by ring
  rw [hsub, ← emultiplicity_nat_pow_sub_one_of_odd ha hb,
    ← emultiplicity_nat_pow_sub_one_of_even hc hd, ← emultiplicity_neg (2 : ℤ) ((c : ℤ) ^ d - 1)]
  exact _root_.min_le_emultiplicity_add

/-- For odd `a, b, c : ℕ` and even `d : ℕ` away from the tie locus
`v₂(a - 1) = max(v₂(c + 1), v₂(c - 1)) + v₂(d)`, the extended 2-adic valuation of `a ^ b - c ^ d`
equals `min(v₂(a - 1), max(v₂(c + 1), v₂(c - 1)) + v₂(d))`. -/
theorem emultiplicity_pow_sub_pow_of_odd_of_ne {a b c d : ℕ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    (hne : emultiplicity (2 : ℤ) ((a : ℤ) - 1) ≠
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d) :
    emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
      min (emultiplicity (2 : ℤ) ((a : ℤ) - 1))
        (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d) := by
  have hne' :
      emultiplicity (2 : ℤ) ((a : ℤ) ^ b - 1) ≠
        emultiplicity (2 : ℤ) (-((c : ℤ) ^ d - 1)) := by
    rwa [emultiplicity_neg, emultiplicity_nat_pow_sub_one_of_odd ha hb,
      emultiplicity_nat_pow_sub_one_of_even hc hd]
  have hsub : (a : ℤ) ^ b - (c : ℤ) ^ d = ((a : ℤ) ^ b - 1) + -((c : ℤ) ^ d - 1) := by ring
  rw [hsub, emultiplicity_add_eq_min hne', emultiplicity_neg,
    emultiplicity_nat_pow_sub_one_of_odd ha hb, emultiplicity_nat_pow_sub_one_of_even hc hd]

/-- At the tie locus `v₂(a - 1) = max(v₂(c + 1), v₂(c - 1)) + v₂(d)`, for odd `a, b, c : ℕ` and
even `d : ℕ`, the odd parts of `(a ^ b - 1) / 2 ^ m` and `(c ^ d - 1) / 2 ^ m` cancel modulo `2`,
raising the extended 2-adic valuation of `a ^ b - c ^ d` to at least `m + 1`. -/
theorem succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq {a b c d : ℕ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    (heq : emultiplicity (2 : ℤ) ((a : ℤ) - 1) =
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d) :
    (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        emultiplicity (2 : ℤ) d) + 1 ≤
      emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) := by
  have hcd1 := emultiplicity_nat_pow_sub_one_of_even hc hd
  have hsub : (a : ℤ) ^ b - (c : ℤ) ^ d = ((a : ℤ) ^ b - 1) - ((c : ℤ) ^ d - 1) := by ring
  rw [hsub, ← hcd1]
  exact add_one_le_emultiplicity_two_sub_of_eq
    (by rw [emultiplicity_nat_pow_sub_one_of_odd ha hb, hcd1, heq])

/-- Exact necessary and sufficient characterization over all exponents `b : ℕ` for `1 < a` with
odd `a, c : ℕ` and even `d : ℕ`: `v₂(a ^ b - c ^ d)` equals
`m_c := max(v₂(c + 1), v₂(c - 1)) + v₂(d)` for every even `b` and `min(v₂(a - 1), m_c)` for every
odd `b` if and only if `m_c < max(v₂(a + 1), v₂(a - 1)) + 1` and `v₂(a - 1) ≠ m_c`. -/
theorem theorem2_repaired_iff {a c d : ℕ} (ha1 : 1 < a) (ha : Odd a) (hc : Odd c) (hd : Even d) :
    (∀ b : ℕ,
      (Even b →
        emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
          max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
            emultiplicity (2 : ℤ) d) ∧
      (Odd b →
        emultiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
          min (emultiplicity (2 : ℤ) ((a : ℤ) - 1))
            (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
              emultiplicity (2 : ℤ) d))) ↔
      (max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d <
        max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 ∧
      emultiplicity (2 : ℤ) ((a : ℤ) - 1) ≠
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d) := by
  constructor
  · intro h
    refine ⟨(theorem2_even_iff ha1 ha hc hd).mp (fun b hb => (h b).1 hb), fun heq => ?_⟩
    have h1 := (h 1).2 odd_one
    rw [← heq, min_self] at h1
    have hsucc := succ_le_emultiplicity_pow_sub_pow_of_odd_of_eq ha odd_one hc hd heq
    rw [← heq, h1] at hsucc
    have hfin : emultiplicity (2 : ℤ) ((a : ℤ) - 1) < ⊤ :=
      emultiplicity_lt_top.mpr (finiteMultiplicity_two_int (by omega))
    exact not_le_of_gt (enat_lt_add_one hfin) hsucc
  · rintro ⟨hcond, hne⟩ _
    exact ⟨fun hb => theorem2_of_even ha hb hc hd hcond,
      fun hb => emultiplicity_pow_sub_pow_of_odd_of_ne ha hb hc hd hne⟩

/-- Finite `ℕ`-valued specialization of the even-`b` exact valuation formula for `1 < a`, `1 < c`,
and `0 < d` when `max(v₂(c + 1), v₂(c - 1)) + v₂(d) < max(v₂(a + 1), v₂(a - 1)) + 1`. -/
theorem theorem2_multiplicity_of_even {a b c d : ℕ} (ha1 : 1 < a) (hc1 : 1 < c) (hd0 : 0 < d)
    (ha : Odd a) (hb : Even b) (hc : Odd c) (hd : Even d)
    (hcond :
      max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          multiplicity (2 : ℤ) d <
        max (multiplicity (2 : ℤ) ((a : ℤ) + 1)) (multiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1) :
    multiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
      max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        multiplicity (2 : ℤ) d := by
  have hecond :
      max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d <
        max (emultiplicity (2 : ℤ) ((a : ℤ) + 1)) (emultiplicity (2 : ℤ) ((a : ℤ) - 1)) + 1 := by
    rw [← coe_max_add_multiplicity_two hc1 hd0, ← coe_max_add_one_multiplicity_two ha1]
    exact ENat.natCast_lt_natCast.mpr hcond
  have hres := theorem2_of_even ha hb hc hd hecond
  rw [← coe_max_add_multiplicity_two hc1 hd0] at hres
  exact multiplicity_eq_of_emultiplicity_eq_some hres

/-- Finite `ℕ`-valued specialization of the odd-`b` exact valuation formula for `1 < a`, `1 < c`,
and `0 < d` when `v₂(a - 1) ≠ max(v₂(c + 1), v₂(c - 1)) + v₂(d)`. -/
theorem theorem2_multiplicity_of_odd_of_ne {a b c d : ℕ} (ha1 : 1 < a) (hc1 : 1 < c) (hd0 : 0 < d)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    (hne : multiplicity (2 : ℤ) ((a : ℤ) - 1) ≠
      max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
        multiplicity (2 : ℤ) d) :
    multiplicity (2 : ℤ) ((a : ℤ) ^ b - (c : ℤ) ^ d) =
      min (multiplicity (2 : ℤ) ((a : ℤ) - 1))
        (max (multiplicity (2 : ℤ) ((c : ℤ) + 1)) (multiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          multiplicity (2 : ℤ) d) := by
  have hene :
      emultiplicity (2 : ℤ) ((a : ℤ) - 1) ≠
        max (emultiplicity (2 : ℤ) ((c : ℤ) + 1)) (emultiplicity (2 : ℤ) ((c : ℤ) - 1)) +
          emultiplicity (2 : ℤ) d := by
    rw [← coe_multiplicity_two_eq (by omega : (a : ℤ) - 1 ≠ 0),
      ← coe_max_add_multiplicity_two hc1 hd0]
    exact ENat.natCast_inj.not.mpr hne
  have hres := emultiplicity_pow_sub_pow_of_odd_of_ne ha hb hc hd hene
  rw [← coe_multiplicity_two_eq (by omega : (a : ℤ) - 1 ≠ 0),
    ← coe_max_add_multiplicity_two hc1 hd0, ← enat_coe_min] at hres
  exact multiplicity_eq_of_emultiplicity_eq_some hres

/-- Concrete tie-locus counterexample at `(a, b, c, d) = (17, 3, 5, 4)`: `17, 3, 5` are odd, `4`
is even, `17 ^ 3 - 5 ^ 4 = 4288 ≠ 0`, and
`max(v₂(5 + 1), v₂(5 - 1)) + v₂(4) = 4 < 5 = max(v₂(17 + 1), v₂(17 - 1)) + 1`, while
`v₂(17 ^ 3 - 5 ^ 4) = 6` strictly exceeds `min(v₂(17 - 1), max(v₂(5 + 1), v₂(5 - 1)) + v₂(4)) = 4`.
-/
theorem counterexample_theorem2_odd_tie :
    Odd (17 : ℕ) ∧ Odd (3 : ℕ) ∧ Odd (5 : ℕ) ∧ Even (4 : ℕ) ∧
      (17 : ℤ) ^ 3 - (5 : ℤ) ^ 4 ≠ 0 ∧
      max (emultiplicity (2 : ℤ) ((5 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((5 : ℤ) - 1)) +
          emultiplicity (2 : ℤ) (4 : ℕ) <
        max (emultiplicity (2 : ℤ) ((17 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((17 : ℤ) - 1)) + 1 ∧
      emultiplicity (2 : ℤ) ((17 : ℤ) ^ 3 - (5 : ℤ) ^ 4) = 6 ∧
      min (emultiplicity (2 : ℤ) ((17 : ℤ) - 1))
          (max (emultiplicity (2 : ℤ) ((5 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((5 : ℤ) - 1)) +
            emultiplicity (2 : ℤ) (4 : ℕ)) = 4 ∧
      multiplicity (2 : ℤ) ((17 : ℤ) ^ 3 - (5 : ℤ) ^ 4) ≠
        min (multiplicity (2 : ℤ) ((17 : ℤ) - 1))
          (max (multiplicity (2 : ℤ) ((5 : ℤ) + 1)) (multiplicity (2 : ℤ) ((5 : ℤ) - 1)) +
            multiplicity (2 : ℤ) (4 : ℕ)) := by
  have he6 : emultiplicity (2 : ℤ) ((5 : ℤ) + 1) = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have he4 : emultiplicity (2 : ℤ) ((5 : ℤ) - 1) = (2 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hed : emultiplicity (2 : ℤ) (4 : ℕ) = (2 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have he18 : emultiplicity (2 : ℤ) ((17 : ℤ) + 1) = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have he16 : emultiplicity (2 : ℤ) ((17 : ℤ) - 1) = (4 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hediff : emultiplicity (2 : ℤ) ((17 : ℤ) ^ 3 - (5 : ℤ) ^ 4) = (6 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hm6 : multiplicity (2 : ℤ) ((5 : ℤ) + 1) = 1 :=
    multiplicity_eq_of_emultiplicity_eq_some he6
  have hm4 : multiplicity (2 : ℤ) ((5 : ℤ) - 1) = 2 :=
    multiplicity_eq_of_emultiplicity_eq_some he4
  have hmd : multiplicity (2 : ℤ) (4 : ℕ) = 2 :=
    multiplicity_eq_of_emultiplicity_eq_some hed
  have hm16 : multiplicity (2 : ℤ) ((17 : ℤ) - 1) = 4 :=
    multiplicity_eq_of_emultiplicity_eq_some he16
  have hmdiff : multiplicity (2 : ℤ) ((17 : ℤ) ^ 3 - (5 : ℤ) ^ 4) = 6 :=
    multiplicity_eq_of_emultiplicity_eq_some hediff
  refine ⟨⟨8, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨2, rfl⟩, by decide, ?_, ?_, ?_, ?_⟩
  · rw [he6, he4, hed, he18, he16]
    decide
  · exact hediff
  · rw [he16, he6, he4, hed]
    decide
  · rw [hmdiff, hm16, hm6, hm4, hmd]
    decide

end Papers.arxiv_2108_13471
