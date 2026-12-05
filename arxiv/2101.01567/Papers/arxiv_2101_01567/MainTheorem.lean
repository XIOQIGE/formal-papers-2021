module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem", arXiv:2101.01567, https://arxiv.org/abs/2101.01567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_01567.ResidueCounts

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre

/-!
# Main Theorem and Three-Squares Factorial Corollary

Formalization of the main congruence theorem and Legendre three-square factorial characterization
from Section 2 (``, lines 201–271) of Rob Burns, *Factorials and Legendre's
three-square theorem* (`arXiv:2101.01567v1`, https://arxiv.org/abs/2101.01567), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_01567.oddPart_factorial_eq_prod_pow_dyadicWeight`,
  `Papers.arxiv_2101_01567.factorial_eq_two_pow_mul_prod_odd`,
  `Papers.arxiv_2101_01567.resProd`,
  `Papers.arxiv_2101_01567.oddPart_factorial_eq_prod_resProd`,
  `Papers.arxiv_2101_01567.factorial_eq_two_pow_mul_prod_resProd`: odd/even factorization of
  $n!$ into residue-class products $Z_i(n) = \prod_{x \equiv i \pmod 8} x^{A(n, x)}$.
- `Papers.arxiv_2101_01567.resProd_zmod_eight`,
  `Papers.arxiv_2101_01567.zmod_eight_pow_eq_of_modEq_two`,
  `Papers.arxiv_2101_01567.resProd_zmod_eight_eq_pow_sum`: reduction of $Z_i(n) \bmod 8$ via
  $i^2 \equiv 1 \pmod 8$ and the modulo-$2$ weight-sum congruence.
- `Papers.arxiv_2101_01567.oddPart_factorial_zmod_eight`,
  `Papers.arxiv_2101_01567.oddPart_factorial_int_modEq_eight`,
  `Papers.arxiv_2101_01567.factorial_oddPart_modEq_eight_of_isBinaryRepresentation`,
  `Papers.arxiv_2101_01567.factorial_oddPart_mainthm`,
  `Papers.arxiv_2101_01567.factorial_oddPart_mainthm_of_isBinaryRepresentation`:
  the main theorem $Z \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod 8$.
- `Papers.arxiv_2101_01567.fourFreePart`,
  `Papers.arxiv_2101_01567.factorial_eq_four_pow_mul_fourFreePart`,
  `Papers.arxiv_2101_01567.fourFreePart_zmod_eight`,
  `Papers.arxiv_2101_01567.fourFreePart_zmod_eight_eq_pow_mod_two`,
  `Papers.arxiv_2101_01567.fourFreePart_int_modEq_eight`,
  `Papers.arxiv_2101_01567.fourFreePart_mod_eight_eq_seven_iff`: the $4$-free factorization
  $n! = 4^{\lfloor \gamma / 2 \rfloor} Z'$ and its modulo-$8$ congruence.
- `Papers.arxiv_2101_01567.factorial_isThreeSquareExceptional_iff`,
  `Papers.arxiv_2101_01567.not_factorial_isSumThreeSquares_iff`,
  `Papers.arxiv_2101_01567.not_exists_int_sq_add_sq_add_sq_factorial_iff`: $n!$ is not a sum of
  three squares iff $\nu_2(n!)$ and $\alpha_3(n)$ are even and $\alpha_5(n)$ is odd.

## Source correspondence

* `factorial.tex`, Section 2 (``, lines 201–271):
  * Lines 213–223 (odd/even factorization and $Z_i$): `oddPart_factorial_eq_prod_pow_dyadicWeight`,
    `factorial_eq_two_pow_mul_prod_odd`, `resProd`, `oddPart_factorial_eq_prod_resProd`,
    `factorial_eq_two_pow_mul_prod_resProd`.
  * Lines 225–235 ($Z_i \bmod 8$): `resProd_zmod_eight`, `zmod_eight_pow_eq_of_modEq_two`,
    `resProd_zmod_eight_eq_pow_sum`.
  * Theorem `` (lines 205–245): `oddPart_factorial_zmod_eight`,
    `oddPart_factorial_int_modEq_eight`, `factorial_oddPart_modEq_eight_of_isBinaryRepresentation`,
    `factorial_oddPart_mainthm`, `factorial_oddPart_mainthm_of_isBinaryRepresentation`.
  * Equations `` & `` (lines 252–266): `fourFreePart`, `fourFreePart_eq_div`,
    `factorial_eq_four_pow_mul_fourFreePart`, `fourFreePart_zmod_eight`,
    `fourFreePart_zmod_eight_eq_pow_mod_two`, `fourFreePart_int_modEq_eight`.
  * Unlabelled Corollary (lines 248–271): `fourFreePart_mod_eight_eq_seven_iff`,
    `factorial_isThreeSquareExceptional_iff`, `not_factorial_isSumThreeSquares_iff`,
    `not_exists_int_sq_add_sq_add_sq_factorial_iff`.

## Formalization Notes

None in the scope of lines 201–271 of `arXiv:2101.01567v1`.
-/

public section

namespace Papers.arxiv_2101_01567

section OddEvenFactorization

private lemma factorial_eq_prod_Icc (n : ℕ) : n.factorial = ∏ m ∈ Finset.Icc 1 n, m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), mul_comm]

/-- Grouping the odd parts of $1, \dots, n$ by their common odd core expresses the odd part of
$n!$ as $\prod_{\substack{1 \le x \le n \\ x \text{ odd}}} x^{A(n, x)}$. -/
theorem oddPart_factorial_eq_prod_pow_dyadicWeight (n : ℕ) :
    oddPart n.factorial = ∏ x ∈ (Finset.Icc 1 n).filter Odd, x ^ dyadicWeight n x := by
  rw [factorial_eq_prod_Icc, oddPart_prod]
  have hmaps : ∀ m ∈ Finset.Icc 1 n, oddPart m ∈ (Finset.Icc 1 n).filter Odd := by
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hm_pos : 0 < m := hm1
    have hle : oddPart m ≤ m := by
      have hmul := two_pow_mul_oddPart m
      exact (Nat.le_mul_of_pos_left (oddPart m) (pow_pos zero_lt_two _)).trans hmul.symm.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨oddPart_pos hm_pos, hle.trans hmn⟩,
      odd_oddPart hm_pos⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  obtain ⟨hx_icc, hx_odd⟩ := Finset.mem_filter.mp hx
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx_icc).1
  have hfiber : (Finset.Icc 1 n).filter (fun m ↦ oddPart m = x) =
      (Finset.range (dyadicWeight n x)).image (fun k ↦ 2 ^ k * x) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hmn⟩, hodd_eq⟩
      refine ⟨multiplicity 2 m, ?_, ?_⟩
      · rw [← two_pow_mul_le_iff_lt_dyadicWeight hx1, ← hodd_eq, ← two_pow_mul_oddPart m]
        exact hmn
      · rw [← hodd_eq, ← two_pow_mul_oddPart m]
    · rintro ⟨k, hk, rfl⟩
      have hle : 2 ^ k * x ≤ n := (two_pow_mul_le_iff_lt_dyadicWeight hx1).mpr hk
      have h1 : 1 ≤ 2 ^ k * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact ⟨⟨h1, hle⟩, by rw [oddPart_two_pow_mul, oddPart_of_odd hx_odd]⟩
  have hinner :
      ∏ m ∈ (Finset.Icc 1 n).filter (fun m ↦ oddPart m = x), oddPart m =
        ∏ _m ∈ (Finset.Icc 1 n).filter (fun m ↦ oddPart m = x), x :=
    Finset.prod_congr rfl fun m hm ↦ (Finset.mem_filter.mp hm).2
  have hinj : Function.Injective (fun k ↦ 2 ^ k * x) := fun k₁ k₂ h ↦
    Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_right hx1 h)
  rw [hinner, Finset.prod_const, hfiber, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Odd/even factorization of $n!$: $n! = 2^{\nu_2(n!)} \prod_{x \text{ odd},\, x \le n}
x^{A(n, x)}$. -/
theorem factorial_eq_two_pow_mul_prod_odd (n : ℕ) :
    n.factorial =
      2 ^ multiplicity 2 n.factorial *
        ∏ x ∈ (Finset.Icc 1 n).filter Odd, x ^ dyadicWeight n x := by
  rw [← oddPart_factorial_eq_prod_pow_dyadicWeight, ← two_pow_mul_oddPart]

/-- Residue-class product $Z_i(n) := \prod_{\substack{1 \le x \le n \\ x \equiv i \pmod 8}}
x^{A(n, x)}$. -/
noncomputable def resProd (i n : ℕ) : ℕ :=
  ∏ x ∈ (Finset.Icc 1 n).filter (fun x ↦ x % 8 = i), x ^ dyadicWeight n x

/-- Defining formula for `resProd`. -/
theorem resProd_def (i n : ℕ) :
    resProd i n =
      ∏ x ∈ (Finset.Icc 1 n).filter (fun x ↦ x % 8 = i), x ^ dyadicWeight n x := by rfl

@[simp, grind =] theorem resProd_zero (i : ℕ) : resProd i 0 = 1 := by
  simp [resProd_def]

/-- Decomposition of the odd part of $n!$ into the four odd residue-class products modulo $8$. -/
theorem oddPart_factorial_eq_prod_resProd (n : ℕ) :
    oddPart n.factorial = ∏ i ∈ ({1, 3, 5, 7} : Finset ℕ), resProd i n := by
  rw [oddPart_factorial_eq_prod_pow_dyadicWeight]
  have hmaps : ∀ x ∈ (Finset.Icc 1 n).filter Odd, x % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    intro x hx
    have hodd : x % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [resProd_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
  exact ⟨fun ⟨⟨hIcc, _⟩, hmod⟩ ↦ ⟨hIcc, hmod⟩,
    fun ⟨hIcc, hmod⟩ ↦ ⟨⟨hIcc, Nat.odd_iff.mpr (by omega)⟩, hmod⟩⟩

/-- Residue-class factorization of $n!$: $n! = 2^{\nu_2(n!)} \prod_{i \in \{1, 3, 5, 7\}}
Z_i(n)$. -/
theorem factorial_eq_two_pow_mul_prod_resProd (n : ℕ) :
    n.factorial =
      2 ^ multiplicity 2 n.factorial * ∏ i ∈ ({1, 3, 5, 7} : Finset ℕ), resProd i n := by
  rw [← oddPart_factorial_eq_prod_resProd, ← two_pow_mul_oddPart]

end OddEvenFactorization

section ResidueProductsModEight

private lemma zmod_eight_pow_eq_pow_mod_two {u : ZMod 8} (hu : u ^ 2 = 1) (k : ℕ) :
    u ^ k = u ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2]
  rw [pow_add, pow_mul, hu, one_pow, one_mul]

/-- Modulo $8$, each residue-class product $Z_i(n)$ reduces to $i^{A_i(n)}$. -/
theorem resProd_zmod_eight (i n : ℕ) :
    (resProd i n : ZMod 8) = (i : ZMod 8) ^ resWeightSum i n := by
  rw [resProd_def, resWeightSum_eq_sum_filter_Icc, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [Nat.cast_pow, ← ZMod.natCast_mod x 8, (Finset.mem_filter.mp hx).2]

/-- Since $i^2 \equiv 1 \pmod 8$ for every odd residue $i \in \{1, 3, 5, 7\}$, powers of $i$ in
$\mathbb{Z}/8\mathbb{Z}$ depend only on the exponent modulo $2$. -/
theorem zmod_eight_pow_eq_of_modEq_two {i a b : ℕ}
    (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (hab : Nat.ModEq 2 a b) :
    (i : ZMod 8) ^ a = (i : ZMod 8) ^ b := by
  have hsq : (i : ZMod 8) ^ 2 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  rw [zmod_eight_pow_eq_pow_mod_two hsq a, zmod_eight_pow_eq_pow_mod_two hsq b, hab]

/-- Reduction of $Z_i(n) \bmod 8$ ($i \in \{1, 3, 5, 7\}$) using the modulo-$2$ congruence for
$A_i(n)$. -/
theorem resProd_zmod_eight_eq_pow_sum {i : ℕ}
    (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (n : ℕ) :
    (resProd i n : ZMod 8) =
      (i : ZMod 8) ^
        ((∑' k : ℕ, binaryDigit n (k + 3)) + {k : ℕ | i ≤ threeBitWindow n k}.ncard) := by
  rw [resProd_zmod_eight, zmod_eight_pow_eq_of_modEq_two hi (resWeightSum_modEq_two hi n)]

end ResidueProductsModEight

section MainCongruenceTheorem

/-- Main congruence in $\mathbb{Z}/8\mathbb{Z}$: the odd part $Z$ of $n!$ satisfies
$Z \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod 8$. -/
theorem oddPart_factorial_zmod_eight (n : ℕ) :
    (oddPart n.factorial : ZMod 8) = (3 : ZMod 8) ^ alpha3 n * (-1 : ZMod 8) ^ alpha5 n := by
  rw [oddPart_factorial_eq_prod_resProd, Nat.cast_prod]
  have hprod :
      ∏ i ∈ ({1, 3, 5, 7} : Finset ℕ), (resProd i n : ZMod 8) =
        (resProd 1 n : ZMod 8) * (resProd 3 n : ZMod 8) *
          (resProd 5 n : ZMod 8) * (resProd 7 n : ZMod 8) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  rw [hprod,
    resProd_zmod_eight_eq_pow_sum (by decide) n,
    resProd_zmod_eight_eq_pow_sum (by decide) n,
    resProd_zmod_eight_eq_pow_sum (by decide) n,
    resProd_zmod_eight_eq_pow_sum (by decide) n,
    ncard_three_le_threeBitWindow n,
    ncard_five_le_threeBitWindow n,
    ncard_seven_le_threeBitWindow n]
  set S : ℕ := ∑' k : ℕ, binaryDigit n (k + 3)
  have h357 : (3 : ZMod 8) * 5 * 7 = 1 := by decide
  have h35 : (3 : ZMod 8) * 5 = -1 := by decide
  have hrearrange :
      (1 : ZMod 8) ^ (S + {k : ℕ | 1 ≤ threeBitWindow n k}.ncard) *
        (3 : ZMod 8) ^ (S + (alpha3 n + alpha5 n + alpha7 n)) *
        (5 : ZMod 8) ^ (S + (alpha5 n + alpha7 n)) *
        (7 : ZMod 8) ^ (S + alpha7 n) =
      ((3 : ZMod 8) * 5 * 7) ^ S *
        (3 : ZMod 8) ^ alpha3 n *
        ((3 : ZMod 8) * 5) ^ alpha5 n *
        ((3 : ZMod 8) * 5 * 7) ^ alpha7 n := by
    simp only [one_pow, one_mul, pow_add, mul_pow]
    ring
  rw [h357, h35] at hrearrange
  simpa only [Nat.cast_one, Nat.cast_ofNat, one_pow, one_mul, mul_one] using hrearrange

/-- Integer congruence form of the main theorem:
$\mathrm{oddPart}(n!) \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod 8$. -/
theorem oddPart_factorial_int_modEq_eight (n : ℕ) :
    Int.ModEq 8 (oddPart n.factorial : ℤ) ((3 : ℤ) ^ alpha3 n * (-1 : ℤ) ^ alpha5 n) := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 8).mp ?_
  push_cast
  exact oddPart_factorial_zmod_eight n

/-- Congruence for `oddPart n.factorial` modulo $8$ parameterized by an arbitrary binary
representation $n = \sum_{k \ge 0} a_k 2^k$, with window counts computed directly from $a$. -/
theorem factorial_oddPart_modEq_eight_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) :
    Int.ModEq 8 (oddPart n.factorial : ℤ)
      ((3 : ℤ) ^
          {k : ℕ |
            (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) ∈ ({3, 4} : Set ℕ)}.ncard *
        (-1 : ℤ) ^
          {k : ℕ |
            (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) ∈ ({5, 6} : Set ℕ)}.ncard) := by
  rw [← alpha3_eq_of_isBinaryRepresentation ha, ← alpha5_eq_of_isBinaryRepresentation ha]
  exact oddPart_factorial_int_modEq_eight n

/-- Main theorem: for every $n \in \mathbb{N}$ with $\gamma = \nu_2(n!)$, there is an odd
$Z \in \mathbb{N}$ with $n! = 2^\gamma Z$ and $Z \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)}
\pmod 8$. -/
theorem factorial_oddPart_mainthm (n : ℕ) :
    ∃ Z : ℕ, n.factorial = 2 ^ multiplicity 2 n.factorial * Z ∧ Odd Z ∧
      Int.ModEq 8 (Z : ℤ) ((3 : ℤ) ^ alpha3 n * (-1 : ℤ) ^ alpha5 n) :=
  ⟨oddPart n.factorial, two_pow_mul_oddPart n.factorial,
    odd_oddPart (Nat.factorial_pos n), oddPart_factorial_int_modEq_eight n⟩

/-- Main theorem parameterized by an arbitrary binary representation $n = \sum_{k \ge 0} a_k 2^k$:
there is an odd $Z \in \mathbb{N}$ with $n! = 2^{\nu_2(n!)} Z$ and
$Z \equiv 3^{\alpha_3(a)} (-1)^{\alpha_5(a)} \pmod 8$, with window counts computed directly from
the digits $a$. -/
theorem factorial_oddPart_mainthm_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) :
    ∃ Z : ℕ, n.factorial = 2 ^ multiplicity 2 n.factorial * Z ∧ Odd Z ∧
      Int.ModEq 8 (Z : ℤ)
        ((3 : ℤ) ^
            {k : ℕ |
              (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) ∈ ({3, 4} : Set ℕ)}.ncard *
          (-1 : ℤ) ^
            {k : ℕ |
              (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) ∈ ({5, 6} : Set ℕ)}.ncard) :=
  ⟨oddPart n.factorial, two_pow_mul_oddPart n.factorial,
    odd_oddPart (Nat.factorial_pos n),
    factorial_oddPart_modEq_eight_of_isBinaryRepresentation ha⟩

end MainCongruenceTheorem

section FourFreePartAndThreeSquaresCorollary

/-- The $4$-free factor $2^{\nu_2(n!) \bmod 2} \cdot \mathrm{oddPart}(n!)$ in the factorization
$n! = 4^{\lfloor \nu_2(n!) / 2 \rfloor} \cdot \mathrm{fourFreePart}(n)$. -/
noncomputable def fourFreePart (n : ℕ) : ℕ :=
  2 ^ (multiplicity 2 n.factorial % 2) * oddPart n.factorial

/-- Defining formula for `fourFreePart`. -/
theorem fourFreePart_def (n : ℕ) :
    fourFreePart n = 2 ^ (multiplicity 2 n.factorial % 2) * oddPart n.factorial := by rfl

@[simp, grind =] theorem fourFreePart_zero : fourFreePart 0 = 1 := by
  rw [fourFreePart_def, Nat.factorial_zero, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1)]
  simp

/-- Factorization $n! = 4^{\lfloor \nu_2(n!) / 2 \rfloor} \cdot \mathrm{fourFreePart}(n)$, where
$\lfloor \nu_2(n!) / 2 \rfloor = (\nu_2(n!) - (\nu_2(n!) \bmod 2)) / 2$. -/
theorem factorial_eq_four_pow_mul_fourFreePart (n : ℕ) :
    n.factorial = 4 ^ (multiplicity 2 n.factorial / 2) * fourFreePart n := by
  rw [fourFreePart_def, ← mul_assoc, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add,
    Nat.div_add_mod, ← two_pow_mul_oddPart]

/-- Quotient characterization of `fourFreePart n`. -/
theorem fourFreePart_eq_div (n : ℕ) :
    fourFreePart n = n.factorial / 4 ^ (multiplicity 2 n.factorial / 2) := by
  calc fourFreePart n
      = 4 ^ (multiplicity 2 n.factorial / 2) * fourFreePart n /
          4 ^ (multiplicity 2 n.factorial / 2) :=
        (Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 4) _)).symm
    _ = n.factorial / 4 ^ (multiplicity 2 n.factorial / 2) := by
        rw [← factorial_eq_four_pow_mul_fourFreePart n]

/-- The $4$-free factor of $n!$ is not divisible by $4$. -/
theorem not_four_dvd_fourFreePart (n : ℕ) : ¬ 4 ∣ fourFreePart n := by
  rw [fourFreePart_def]
  have hodd : oddPart n.factorial % 2 = 1 := Nat.odd_iff.mp (odd_oddPart (Nat.factorial_pos n))
  rcases Nat.mod_two_eq_zero_or_one (multiplicity 2 n.factorial) with hγ | hγ
  · rw [hγ, pow_zero, one_mul, Nat.dvd_iff_mod_eq_zero]; omega
  · rw [hγ, pow_one, Nat.dvd_iff_mod_eq_zero]; omega

/-- Congruence in $\mathbb{Z}/8\mathbb{Z}$ for the $4$-free factor of $n!$:
$\mathrm{fourFreePart}(n) \equiv 2^{\nu_2(n!) \bmod 2} \cdot 3^{\alpha_3(n)} \cdot
(-1)^{\alpha_5(n)} \pmod 8$. -/
theorem fourFreePart_zmod_eight (n : ℕ) :
    (fourFreePart n : ZMod 8) =
      (2 : ZMod 8) ^ (multiplicity 2 n.factorial % 2) *
        (3 : ZMod 8) ^ alpha3 n * (-1 : ZMod 8) ^ alpha5 n := by
  rw [fourFreePart_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    oddPart_factorial_zmod_eight, mul_assoc]

/-- Parity-reduced form of `fourFreePart_zmod_eight` in $\mathbb{Z}/8\mathbb{Z}$. -/
theorem fourFreePart_zmod_eight_eq_pow_mod_two (n : ℕ) :
    (fourFreePart n : ZMod 8) =
      (2 : ZMod 8) ^ (multiplicity 2 n.factorial % 2) *
        (3 : ZMod 8) ^ (alpha3 n % 2) * (-1 : ZMod 8) ^ (alpha5 n % 2) := by
  rw [fourFreePart_zmod_eight,
    zmod_eight_pow_eq_pow_mod_two (by decide : (3 : ZMod 8) ^ 2 = 1) (alpha3 n),
    zmod_eight_pow_eq_pow_mod_two (by decide : (-1 : ZMod 8) ^ 2 = 1) (alpha5 n)]

/-- Integer congruence form for the $4$-free factor of $n!$ modulo $8$. -/
theorem fourFreePart_int_modEq_eight (n : ℕ) :
    Int.ModEq 8 (fourFreePart n : ℤ)
      ((2 : ℤ) ^ (multiplicity 2 n.factorial % 2) *
        (3 : ℤ) ^ alpha3 n * (-1 : ℤ) ^ alpha5 n) := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 8).mp ?_
  push_cast
  exact fourFreePart_zmod_eight n

/-- The $4$-free factor of $n!$ is congruent to $7 \pmod 8$ iff $\nu_2(n!)$ and $\alpha_3(n)$ are
even and $\alpha_5(n)$ is odd. -/
theorem fourFreePart_mod_eight_eq_seven_iff (n : ℕ) :
    fourFreePart n % 8 = 7 ↔
      Even (multiplicity 2 n.factorial) ∧ Even (alpha3 n) ∧ Odd (alpha5 n) := by
  have hmod_iff : fourFreePart n % 8 = 7 ↔ (fourFreePart n : ZMod 8) = (7 : ZMod 8) := by
    rw [show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by rfl, ZMod.natCast_eq_natCast_iff]
    rfl
  rw [hmod_iff, fourFreePart_zmod_eight_eq_pow_mod_two, Nat.even_iff, Nat.even_iff, Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one (multiplicity 2 n.factorial) with hγ | hγ <;>
    rcases Nat.mod_two_eq_zero_or_one (alpha3 n) with h3 | h3 <;>
    rcases Nat.mod_two_eq_zero_or_one (alpha5 n) with h5 | h5 <;>
    simp only [hγ, h3, h5] <;> decide

/-- A factorial $n!$ is exceptional for Legendre's three-square theorem iff $\nu_2(n!)$ and
$\alpha_3(n)$ are even and $\alpha_5(n)$ is odd. -/
theorem factorial_isThreeSquareExceptional_iff (n : ℕ) :
    n.factorial.IsThreeSquareExceptional ↔
      Even (multiplicity 2 n.factorial) ∧ Even (alpha3 n) ∧ Odd (alpha5 n) := by
  conv_lhs =>
    rw [factorial_eq_four_pow_mul_fourFreePart n,
      show (4 : ℕ) ^ (multiplicity 2 n.factorial / 2) =
        (2 ^ (multiplicity 2 n.factorial / 2)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; rfl]
  rw [Nat.sq_mul_isThreeSquareExceptional_iff (pow_ne_zero _ (by decide)),
    Nat.isThreeSquareExceptional_iff_mod_eight_eq_seven (not_four_dvd_fourFreePart n),
    fourFreePart_mod_eight_eq_seven_iff]

/-- Characterization of factorials that are not sums of three squares: $n!$ cannot be written as a
sum of three squares iff $\nu_2(n!)$ and $\alpha_3(n)$ are even and $\alpha_5(n)$ is odd. -/
theorem not_factorial_isSumThreeSquares_iff (n : ℕ) :
    ¬ n.factorial.IsSumThreeSquares ↔
      Even (multiplicity 2 n.factorial) ∧ Even (alpha3 n) ∧ Odd (alpha5 n) := by
  rw [Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional, not_not,
    factorial_isThreeSquareExceptional_iff]

/-- Integer three-square form of the factorial characterization: $n!$ cannot be written as
$x^2 + y^2 + z^2$ with $x, y, z \in \mathbb{Z}$ iff $\nu_2(n!)$ and $\alpha_3(n)$ are even and
$\alpha_5(n)$ is odd. -/
theorem not_exists_int_sq_add_sq_add_sq_factorial_iff (n : ℕ) :
    (¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n.factorial : ℤ)) ↔
      Even (multiplicity 2 n.factorial) ∧ Even (alpha3 n) ∧ Odd (alpha5 n) := by
  rw [← Nat.isSumThreeSquares_iff_int, not_factorial_isSumThreeSquares_iff]

/-- Intended-domain witness where the parity obstruction holds: $10!$ is not a sum of three
squares ($\nu_2(10!) = 8$, $\alpha_3(10) = 0$, $\alpha_5(10) = 1$). -/
theorem not_factorial_isSumThreeSquares_ten : ¬ (10 : ℕ).factorial.IsSumThreeSquares := by
  rw [not_factorial_isSumThreeSquares_iff]
  have hγ : multiplicity 2 (10 : ℕ).factorial = 8 := by
    rw [multiplicity_two_factorial_eq_sub_sum_digits]; decide
  have h3 : alpha3 10 = 0 := by
    rw [alpha3_eq_card_filter_range (B := 4) (by decide)]
    simp only [threeBitWindow_eq_div_mod_eight]; decide
  rw [hγ, h3, alpha5_ten]
  exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩, odd_one⟩

/-- Intended-domain witness where the parity obstruction fails: $7! = 68^2 + 20^2 + 4^2$ is a sum
of three squares. -/
theorem factorial_isSumThreeSquares_seven : (7 : ℕ).factorial.IsSumThreeSquares := by
  rw [Nat.isSumThreeSquares_iff]
  exact ⟨68, 20, 4, by decide⟩

end FourFreePartAndThreeSquaresCorollary

end Papers.arxiv_2101_01567
