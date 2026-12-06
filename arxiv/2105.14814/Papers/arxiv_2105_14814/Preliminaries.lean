module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Keskin, Zafer Şiar, "A Note on
   Terai's Conjecture Concerning the Exponential Diophantine Equation x^{2}+b^{y}=c^{z}",
   arXiv:2105.14814, https://arxiv.org/abs/2105.14814. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialEquation.GaussianPowerSum

import PaperLib.NumberTheory.ExponentialEquation.PellPower

/-!
# Preliminaries for Terai's Conjecture When $b = m^2 - n^2$ Is a Product of Two Primes

This module formalizes the Euclid parametrization of positive primitive Pythagorean triples with
even first leg from Section 1 and all four preliminary results of Section 2 of Refik Keskin and
Zafer Şiar, *"A Note on Terai's Conjecture Concerning the Exponential Diophantine Equation
$x^{2}+b^{y}=c^{z}$"* (`arXiv:2105.14814v1`).

## Main declarations

* `Papers.arxiv_2105_14814.exists_euclid_of_isPosPrimitive`,
  `Papers.arxiv_2105_14814.isPosPrimitive_of_euclid`: bidirectional Euclid parametrization of
  positive primitive Pythagorean triples `(a, b, c)` in `ℕ` with `2 ∣ a`.
* `Papers.arxiv_2105_14814.mordell_sq_add_sq_eq_pow`: Mordell's Gaussian-integer parametrization
  of coprime integer solutions to `x ^ 2 + y ^ 2 = z ^ m` with `z > 0`, `m > 0`, and `2 ∣ y`.
* `Papers.arxiv_2105_14814.zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow`: the nonexistence
  result of Zhu, Le, and Togbé (2012) for `x ^ 2 + p ^ (2 * m) = 2 * y ^ n` when `p` and `n > 3`
  are primes and `y` is not a sum of two consecutive squares.
* `Papers.arxiv_2105_14814.cohn_two_mul_pow_eq_sq_add_one_iff`: Cohn's (1996) classification of
  solutions to `2 * z ^ k = y ^ 2 + 1` for `k > 2`.
* `Papers.arxiv_2105_14814.pow_ne_sq_add_succ_sq_of_odd`: impossibility of
  `y ^ q = a ^ 2 + (a + 1) ^ 2` in positive integers `y, a` for odd `q ≥ 3`, deduced directly from
  `cohn_two_mul_pow_eq_sq_add_one_iff`.

## Source correspondence

* `main.tex` (`arXiv:2105.14814v1`, using `tcilatex`'s shared theorem/lemma/corollary counter):
  * Section 1, Euclid parametrization remark (lines 83–88):
    `exists_euclid_of_isPosPrimitive`, `isPosPrimitive_of_euclid`.
  * Section 2, Lemma 2 (Mordell, 1969; lines 112–133): `mordell_sq_add_sq_eq_pow`.
  * Section 2, Lemma 3 (Zhu–Le–Togbé, 2012; lines 137–145):
    `zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow`.
  * Section 2, Lemma 4 (Cohn, 1996; lines 149–152): `cohn_two_mul_pow_eq_sq_add_one_iff`.
  * Section 2, Corollary 5 (lines 156–159): `pow_ne_sq_add_succ_sq_of_odd`.

## Formalization Notes

* Lemma 2 (`mordell_sq_add_sq_eq_pow`) makes explicit the standard positive-exponent hypothesis
  `hm : 0 < m`, since `m = 0` admits `1 ^ 2 + 0 ^ 2 = 3 ^ 0` while `z = 3` is not a sum of two
  squares.
-/

public section

namespace Papers.arxiv_2105_14814

/-- Every positive primitive Pythagorean triple `(a, b, c)` in `ℕ` with `2 ∣ a` admits coprime
positive integers `m > n > 0` of opposite parity such that `a = 2 * m * n`, `b = m ^ 2 - n ^ 2`,
and `c = m ^ 2 + n ^ 2`. -/
theorem exists_euclid_of_isPosPrimitive {a b c : ℕ}
    (hprim : PythagoreanTriple.IsPosPrimitive (a : ℤ) (b : ℤ) (c : ℤ)) (ha : 2 ∣ a) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧ m % 2 ≠ n % 2 ∧
      a = 2 * m * n ∧ b = m ^ 2 - n ^ 2 ∧ c = m ^ 2 + n ^ 2 := by
  have ha_even : (a : ℤ) % 2 = 0 := by rcases ha with ⟨k, rfl⟩; omega
  obtain ⟨mz, nz, hnz, hnmz, hcopz, hparz, ha_eq, hb_eq, hc_eq⟩ :=
    hprim.exists_euclid_of_even_left ha_even
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ mz)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ nz)
  have hn : 0 < n := by omega
  have hnm : n < m := by omega
  have hcop : m.Coprime n := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hcopz)
  have hpar : m % 2 ≠ n % 2 := by omega
  have hsub : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 :=
    Nat.cast_sub (Nat.pow_le_pow_left hnm.le 2)
  refine ⟨m, n, hn, hnm, hcop, hpar, ?_, ?_, ?_⟩
  · exact_mod_cast ha_eq
  · exact Int.ofNat.inj (hb_eq.trans hsub.symm)
  · exact_mod_cast hc_eq

/-- Converse Euclid parametrization: coprime natural numbers `m > n > 0` of opposite parity define
a positive primitive Pythagorean triple `(2 * m * n, m ^ 2 - n ^ 2, m ^ 2 + n ^ 2)`. -/
theorem isPosPrimitive_of_euclid {m n : ℕ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2) :
    PythagoreanTriple.IsPosPrimitive ((2 * m * n : ℕ) : ℤ)
      ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ((m ^ 2 + n ^ 2 : ℕ) : ℤ) := by
  have hprim := PythagoreanTriple.isPosPrimitive_euclid_even_left
    (m := (m : ℤ)) (n := (n : ℤ))
    (by exact_mod_cast hn) (by exact_mod_cast hmn)
    (by simpa using hcop.gcd_eq_one) (by omega)
  have ha : ((2 * m * n : ℕ) : ℤ) = 2 * (m : ℤ) * (n : ℤ) := by push_cast; ring
  have hb : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hmn.le 2)]
    push_cast
    rfl
  have hc : ((m ^ 2 + n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by push_cast; ring
  rwa [ha, hb, hc]

/-- Mordell's Gaussian-integer parametrization of coprime integer solutions `(x, y, z)` to
`x ^ 2 + y ^ 2 = z ^ m` with `z > 0`, `m > 0`, and `2 ∣ y`: there exist coprime natural numbers
`u, v` with `2 ∣ v` and signs `s₁, s₂ ∈ {-1, 1}` such that `z = u ^ 2 + v ^ 2` and
`x + I * y = s₁ * (u + s₂ * I * v) ^ m` in `ℂ`. -/
theorem mordell_sq_add_sq_eq_pow {x y z : ℤ} {m : ℕ}
    (hz : 0 < z) (hm : 0 < m) (hcop : IsCoprime x y) (hy : 2 ∣ y)
    (heq : x ^ 2 + y ^ 2 = z ^ m) :
    ∃ u v : ℕ, ∃ s₁ s₂ : ℤ,
      z = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 ∧
      u.Coprime v ∧
      2 ∣ v ∧
      (s₁ = -1 ∨ s₁ = 1) ∧
      (s₂ = -1 ∨ s₂ = 1) ∧
      (x : ℂ) + Complex.I * (y : ℂ) =
        (s₁ : ℂ) * ((u : ℂ) + (s₂ : ℂ) * Complex.I * (v : ℂ)) ^ m := by
  obtain ⟨u, v, s₁, s₂, hz_eq, huv, hv, hs₁, hs₂, hpow⟩ :=
    Int.exists_gaussianInt_pow_of_sq_add_sq_eq_pow hz hm hcop hy heq
  exact ⟨u, v, s₁, s₂, hz_eq, huv, hv, hs₁.symm, hs₂.symm,
    by rw [mul_comm Complex.I (y : ℂ)]; exact hpow⟩

/-- Theorem of Zhu, Le, and Togbé (2012): if `p` and `n > 3` are primes and `y` is not a sum of two
consecutive squares, then `x ^ 2 + p ^ (2 * m) = 2 * y ^ n` has no solution in positive integers
`x, y, m` with `Nat.Coprime x y`. -/
theorem zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow {p n x y m : ℕ}
    (hp : p.Prime) (hn : n.Prime) (hn3 : 3 < n)
    (hy_ns : ¬ Nat.IsSumOfConsecutiveSquares y)
    (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) (hcop : x.Coprime y) :
    x ^ 2 + p ^ (2 * m) ≠ 2 * y ^ n :=
  Nat.sq_add_prime_even_pow_ne_two_mul_pow hp hn hn3 hx hy hm hcop hy_ns

/-- Cohn's (1996) classification of perfect Pell powers: for `k > 2`, the Diophantine equation
`2 * z ^ k = y ^ 2 + 1` in natural numbers has only the solutions `(y, z) = (1, 1)` and
`(y, z, k) = (239, 13, 4)`. -/
theorem cohn_two_mul_pow_eq_sq_add_one_iff {y z k : ℕ} (hk : 2 < k) :
    2 * z ^ k = y ^ 2 + 1 ↔ (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13 ∧ k = 4) := by
  rw [Nat.two_mul_pow_eq_sq_add_one_iff hk]
  tauto

/-- For every odd exponent `q ≥ 3`, the equation `y ^ q = a ^ 2 + (a + 1) ^ 2` has no solutions in
positive integers `y` and `a`. -/
theorem pow_ne_sq_add_succ_sq_of_odd {q y a : ℕ}
    (hq : 3 ≤ q) (hq_odd : Odd q) (hy : 0 < y) (ha : 0 < a) :
    y ^ q ≠ a ^ 2 + (a + 1) ^ 2 := by
  intro heq
  rcases eq_or_lt_of_le (show 1 ≤ y from hy) with rfl | hy1
  · rw [one_pow] at heq
    have hge : 5 ≤ a ^ 2 + (a + 1) ^ 2 := by nlinarith [ha]
    omega
  · have h2 : 2 * y ^ q = (2 * a + 1) ^ 2 + 1 := by
      calc 2 * y ^ q = 2 * (a ^ 2 + (a + 1) ^ 2) := by rw [heq]
        _ = (2 * a + 1) ^ 2 + 1 := by ring
    rcases (cohn_two_mul_pow_eq_sq_add_one_iff (by omega : 2 < q)).mp h2 with
        ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact (lt_irrefl 1) hy1
    · exact absurd hq_odd (by decide)

end Papers.arxiv_2105_14814
