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

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre

/-!
# Binary Representations, Legendre's Formula, and Sliding 3-Bit Windows

Foundational definitions and lemmas from the first part of Section 2 (``,
lines 89–130) of Rob Burns, *Factorials and Legendre's three-square theorem*
(`arXiv:2101.01567v1`, https://arxiv.org/abs/2101.01567): Legendre's three-square theorem, unique
dyadic representation $2^\gamma Z$ with $Z \bmod 8 \in \{1, 3, 5, 7\}$, binary representations and
Legendre's base-$2$ factorial multiplicity formula, and the sliding $3$-bit window counts
$\alpha_3, \alpha_5, \alpha_7$.

## Main declarations

- `Papers.arxiv_2101_01567.exists_int_sq_add_sq_add_sq_iff_of_pos`: a positive integer
  $m \in \mathbb{Z}$ is a sum of three integer squares iff $m \ne 4^a (8b + 7)$ for integers
  $a, b \ge 0$.
- `Papers.arxiv_2101_01567.oddPart`, `Papers.arxiv_2101_01567.two_pow_mul_oddPart`,
  `Papers.arxiv_2101_01567.oddPart_mod_eight_mem`,
  `Papers.arxiv_2101_01567.existsUnique_two_pow_mul_oddPart`,
  `Papers.arxiv_2101_01567.existsUnique_int_two_pow_mul_emod_eight`: the odd part
  $m / 2^{\nu_2(m)}$ and unique representation $2^\gamma Z$ with $Z \bmod 8 \in \{1, 3, 5, 7\}$.
- `Papers.arxiv_2101_01567.binaryDigit`, `Papers.arxiv_2101_01567.IsBinaryRepresentation`,
  `Papers.arxiv_2101_01567.isBinaryRepresentation_iff`,
  `Papers.arxiv_2101_01567.multiplicity_two_factorial_of_isBinaryRepresentation`,
  `Papers.arxiv_2101_01567.multiplicity_two_factorial_eq_sub_tsum_binaryDigit`,
  `Papers.arxiv_2101_01567.multiplicity_two_factorial_eq_sub_sum_digits`: binary
  expansions and Legendre's base-$2$ factorial multiplicity formula
  $\nu_2(n!) = n - \sum_{k \ge 0} a_k$.
- `Papers.arxiv_2101_01567.threeBitWindow`, `Papers.arxiv_2101_01567.threeBitWindow_eq_add`,
  `Papers.arxiv_2101_01567.threeBitWindow_eq_div_mod_eight`,
  `Papers.arxiv_2101_01567.alpha3`, `Papers.arxiv_2101_01567.alpha5`,
  `Papers.arxiv_2101_01567.alpha7`, `Papers.arxiv_2101_01567.ncard_three_le_threeBitWindow`,
  `Papers.arxiv_2101_01567.ncard_five_le_threeBitWindow`,
  `Papers.arxiv_2101_01567.ncard_seven_le_threeBitWindow`: sliding $3$-bit windows, window
  counts $\alpha_3(n), \alpha_5(n), \alpha_7(n)$, and partition identities.

## Source correspondence

* `factorial.tex`, Section 2 (``, lines 89–130):
  * `` (lines 95–98): `exists_int_sq_add_sq_add_sq_iff_of_pos`.
  * `` (lines 102–106): `oddPart`, `two_pow_mul_oddPart`, `oddPart_mod_eight_mem`,
    `existsUnique_two_pow_mul_oddPart`, `existsUnique_int_two_pow_mul_emod_eight`.
  * `` (lines 112–115): `binaryDigit`, `IsBinaryRepresentation`,
    `isBinaryRepresentation_binaryDigit`, `IsBinaryRepresentation.eq_binaryDigit`,
    `isBinaryRepresentation_iff`, `multiplicity_two_factorial_of_isBinaryRepresentation`,
    `multiplicity_two_factorial_eq_sub_tsum_binaryDigit`,
    `multiplicity_two_factorial_eq_sub_sum_digits`.
  * ``, ``, `` (lines 121–130): `threeBitWindow`,
    `alpha3`, `alpha5`, `alpha7`, `alpha3_eq_of_isBinaryRepresentation`,
    `alpha5_eq_of_isBinaryRepresentation`, `alpha7_eq_of_isBinaryRepresentation`.

## Formalization Notes

None in the scope of lines 89–130 of `arXiv:2101.01567v1`; the tacit nonzero condition ($m \ne 0$
in `(\ref{rep})`) is made explicit.
-/

public section

namespace Papers.arxiv_2101_01567

section ThreeSquaresAndDyadicRep

/-- A positive integer $m$ is a sum of three integer squares iff $m$ is not of the form
$4^a (8b + 7)$ for integers $a, b \ge 0$. -/
theorem exists_int_sq_add_sq_add_sq_iff_of_pos {m : ℤ} (hm : 0 < m) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m) ↔
      ¬ ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ m = 4 ^ a.toNat * (8 * b + 7) := by
  rw [Int.exists_sq_add_sq_add_sq_iff]
  refine ⟨fun ⟨_, hne⟩ ⟨a, b, _, hb, hm_eq⟩ ↦ ?_, fun hnot ↦ ⟨hm.le, fun k l hm_eq ↦ hnot ?_⟩⟩
  · exact hne a.toNat b.toNat (by rwa [Int.toNat_of_nonneg hb])
  · exact ⟨(k : ℤ), (l : ℤ), Nat.cast_nonneg k, Nat.cast_nonneg l,
      by simpa only [Int.toNat_natCast] using hm_eq⟩

/-- The odd part $m / 2^{\nu_2(m)}$ of a natural number $m$ (with `oddPart 0 = 0`). -/
noncomputable def oddPart (m : ℕ) : ℕ := m / 2 ^ multiplicity 2 m

/-- Defining formula for `oddPart`. -/
theorem oddPart_def (m : ℕ) : oddPart m = m / 2 ^ multiplicity 2 m := by rfl

@[simp, grind =] theorem oddPart_zero : oddPart 0 = 0 := by simp [oddPart_def]

private lemma finiteMultiplicity_two {m : ℕ} (hm : 0 < m) : FiniteMultiplicity 2 m :=
  Nat.finiteMultiplicity_iff.mpr ⟨by decide, hm⟩

/-- Every natural number $m$ factors as $2^{\nu_2(m)} \cdot \mathrm{oddPart}(m)$. -/
theorem two_pow_mul_oddPart (m : ℕ) : m = 2 ^ multiplicity 2 m * oddPart m :=
  (Nat.mul_div_cancel' (pow_multiplicity_dvd 2 m)).symm

@[simp, grind =] theorem oddPart_eq_zero_iff {m : ℕ} : oddPart m = 0 ↔ m = 0 :=
  ⟨fun h ↦ by have hmul := two_pow_mul_oddPart m; rwa [h, mul_zero] at hmul, fun h ↦ by simp [h]⟩

/-- For positive $m \in \mathbb{N}$, `oddPart m` is strictly positive. -/
theorem oddPart_pos {m : ℕ} (hm : 0 < m) : 0 < oddPart m :=
  Nat.pos_of_ne_zero (oddPart_eq_zero_iff.not.mpr hm.ne')

/-- For positive $m \in \mathbb{N}$, `oddPart m` is odd. -/
theorem odd_oddPart {m : ℕ} (hm : 0 < m) : Odd (oddPart m) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; rintro ⟨k, hk⟩
  have hm_eq := two_pow_mul_oddPart m
  rw [hk, ← mul_assoc, ← pow_succ] at hm_eq
  exact (finiteMultiplicity_two hm).not_pow_dvd_of_multiplicity_lt (lt_add_one _) ⟨k, hm_eq⟩

/-- Every odd natural number equals its own `oddPart`. -/
theorem oddPart_of_odd {m : ℕ} (hm : Odd m) : oddPart m = m := by
  have hnot : ¬ 2 ∣ m := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  rw [oddPart_def, multiplicity_eq_zero_of_not_dvd hnot, pow_zero, Nat.div_one]

@[simp, grind =] theorem oddPart_one : oddPart 1 = 1 := oddPart_of_odd odd_one

/-- If $m = 2^\gamma z$ with $z$ odd, then $\gamma = \nu_2(m)$ and $z = \mathrm{oddPart}(m)$. -/
theorem eq_multiplicity_and_oddPart_of_two_pow_mul_odd {m γ z : ℕ}
    (hm : m = 2 ^ γ * z) (hz : Odd z) :
    γ = multiplicity 2 m ∧ z = oddPart m := by
  have hm_pos : 0 < m := hm ▸ mul_pos (pow_pos zero_lt_two γ) hz.pos
  have hnot_dvd : ¬ 2 ∣ z := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  have hemul : emultiplicity 2 m = γ := by
    rw [hm, Nat.Prime.emultiplicity_mul Nat.prime_two,
      Nat.Prime.emultiplicity_pow_self Nat.prime_two, emultiplicity_eq_zero.mpr hnot_dvd, add_zero]
  have hγ : multiplicity 2 m = γ := by
    rw [← ENat.natCast_inj, ← (finiteMultiplicity_two hm_pos).emultiplicity_eq_multiplicity, hemul]
  refine ⟨hγ.symm, Nat.mul_left_cancel (pow_pos zero_lt_two γ) ?_⟩
  rw [← hm, ← hγ, ← two_pow_mul_oddPart m]

/-- Complete multiplicativity of `oddPart`. -/
theorem oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hab : a * b = 2 ^ (multiplicity 2 a + multiplicity 2 b) * (oddPart a * oddPart b) := by
    conv_lhs => rw [two_pow_mul_oddPart a, two_pow_mul_oddPart b]
    rw [pow_add]; ring
  exact (eq_multiplicity_and_oddPart_of_two_pow_mul_odd hab
    ((odd_oddPart (Nat.pos_of_ne_zero ha)).mul (odd_oddPart (Nat.pos_of_ne_zero hb)))).2.symm

/-- Multiplicativity of `oddPart` over finite products. -/
theorem oddPart_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    oddPart (∏ i ∈ s, f i) = ∏ i ∈ s, oddPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, oddPart_mul, ih, Finset.prod_insert ha]

@[simp, grind =] theorem oddPart_two : oddPart 2 = 1 :=
  (eq_multiplicity_and_oddPart_of_two_pow_mul_odd (show (2 : ℕ) = 2 ^ 1 * 1 by ring) odd_one).2.symm

@[simp, grind =] theorem oddPart_two_mul (m : ℕ) : oddPart (2 * m) = oddPart m := by
  rw [oddPart_mul, oddPart_two, one_mul]

@[simp, grind =] theorem oddPart_two_pow_mul (k m : ℕ) : oddPart (2 ^ k * m) = oddPart m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, oddPart_two_mul, ih]

/-- For positive $m \in \mathbb{N}$, `oddPart m % 8` belongs to $\{1, 3, 5, 7\}$. -/
theorem oddPart_mod_eight_mem {m : ℕ} (hm : 0 < m) :
    oddPart m % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
  have hodd : oddPart m % 2 = 1 := Nat.odd_iff.mp (odd_oddPart hm)
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- If $m = 2^\gamma z$ with $z \bmod 8 \in \{1, 3, 5, 7\}$, then $\gamma = \nu_2(m)$ and
$z = \mathrm{oddPart}(m)$. -/
theorem eq_multiplicity_and_oddPart_of_two_pow_mul {m γ z : ℕ}
    (hm : m = 2 ^ γ * z) (hz : z % 8 ∈ ({1, 3, 5, 7} : Finset ℕ)) :
    γ = multiplicity 2 m ∧ z = oddPart m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  exact eq_multiplicity_and_oddPart_of_two_pow_mul_odd hm (Nat.odd_iff.mpr (by omega))

/-- Every positive natural number $m$ has a unique representation $m = 2^\gamma Z$ with
$\gamma \in \mathbb{N}$ and $Z \bmod 8 \in \{1, 3, 5, 7\}$. -/
theorem existsUnique_two_pow_mul_oddPart {m : ℕ} (hm : 0 < m) :
    ∃! p : ℕ × ℕ, m = 2 ^ p.1 * p.2 ∧ p.2 % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
  refine ⟨(multiplicity 2 m, oddPart m), ⟨two_pow_mul_oddPart m, oddPart_mod_eight_mem hm⟩, ?_⟩
  rintro ⟨γ, z⟩ ⟨hm_eq, hz⟩
  obtain ⟨hγ, hz_eq⟩ := eq_multiplicity_and_oddPart_of_two_pow_mul hm_eq hz
  exact Prod.ext hγ hz_eq

/-- Every nonzero integer $m$ has a unique representation $m = 2^\gamma Z$ with
$\gamma \in \mathbb{N}$ and Euclidean remainder $Z \bmod 8 \in \{1, 3, 5, 7\}$. -/
theorem existsUnique_int_two_pow_mul_emod_eight {m : ℤ} (hm : m ≠ 0) :
    ∃! p : ℕ × ℤ, m = (2 : ℤ) ^ p.1 * p.2 ∧ p.2 % 8 ∈ ({1, 3, 5, 7} : Finset ℤ) := by
  have habs_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  set γ : ℕ := multiplicity 2 m.natAbs
  set u : ℕ := oddPart m.natAbs
  set Z : ℤ := if 0 ≤ m then (u : ℤ) else -(u : ℤ)
  have hm_eq : m = (2 : ℤ) ^ γ * Z := by
    have hnat : (m.natAbs : ℤ) = (2 : ℤ) ^ γ * (u : ℤ) := by
      exact_mod_cast two_pow_mul_oddPart m.natAbs
    dsimp only [Z]; split_ifs with hnonneg
    · rw [← hnat, Int.natAbs_of_nonneg hnonneg]
    · have hneg : m = -(m.natAbs : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg); omega
      rw [mul_neg, ← hnat, ← hneg]
  have hZ_mod : Z % 8 ∈ ({1, 3, 5, 7} : Finset ℤ) := by
    have hu_cast : (u : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp (odd_oddPart habs_pos)
    have hZ_odd : Z % 2 = 1 := by dsimp only [Z]; split_ifs <;> omega
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  refine ⟨(γ, Z), ⟨hm_eq, hZ_mod⟩, ?_⟩
  rintro ⟨γ', Z'⟩ ⟨hm_eq', hZ'_mod⟩
  have hZ'_mod8 : Z'.natAbs % 8 ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ'_mod ⊢; omega
  have habs_eq : m.natAbs = 2 ^ γ' * Z'.natAbs := by
    have h1 := congrArg Int.natAbs hm_eq'
    rwa [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] at h1
  have hγ_eq : γ' = γ := (eq_multiplicity_and_oddPart_of_two_pow_mul habs_eq hZ'_mod8).1
  subst hγ_eq
  refine Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero γ (by decide : (2 : ℤ) ≠ 0)) ?_)
  rw [← hm_eq', ← hm_eq]

end ThreeSquaresAndDyadicRep

section BinaryRepresentationAndLegendre

/-- The $k$-th binary digit $\lfloor n / 2^k \rfloor \bmod 2$ of a natural number $n$. -/
def binaryDigit (n k : ℕ) : ℕ := (n / 2 ^ k) % 2

/-- Defining formula for `binaryDigit`. -/
theorem binaryDigit_def (n k : ℕ) : binaryDigit n k = (n / 2 ^ k) % 2 := by rfl

@[simp, grind =] theorem binaryDigit_zero_left (k : ℕ) : binaryDigit 0 k = 0 := by
  simp [binaryDigit_def]

@[simp, grind =] theorem binaryDigit_zero_right (n : ℕ) : binaryDigit n 0 = n % 2 := by
  simp [binaryDigit_def]

/-- Every binary digit of $n$ is strictly less than $2$. -/
theorem binaryDigit_lt_two (n k : ℕ) : binaryDigit n k < 2 := Nat.mod_lt _ zero_lt_two

/-- Shifting the bit index by $1$ divides the input by $2$. -/
theorem binaryDigit_succ (n k : ℕ) : binaryDigit n (k + 1) = binaryDigit (n / 2) k := by
  rw [binaryDigit_def, binaryDigit_def, Nat.div_div_eq_div_mul, ← pow_succ']

/-- Shifting the bit index by $k$ corresponds to dividing $n$ by $2^k$. -/
theorem binaryDigit_div_two_pow (n j k : ℕ) :
    binaryDigit (n / 2 ^ k) j = binaryDigit n (j + k) := by
  rw [binaryDigit_def, binaryDigit_def, Nat.div_div_eq_div_mul, ← pow_add, add_comm]

/-- Every binary digit of $n$ is either $0$ or $1$. -/
theorem binaryDigit_eq_zero_or_one (n k : ℕ) : binaryDigit n k = 0 ∨ binaryDigit n k = 1 := by
  have hlt := binaryDigit_lt_two n k; omega

/-- If $n < 2^k$, then the $k$-th binary digit of $n$ vanishes. -/
theorem binaryDigit_eq_zero_of_lt {n k : ℕ} (h : n < 2 ^ k) : binaryDigit n k = 0 := by
  rw [binaryDigit_def, Nat.div_eq_zero_iff.mpr (Or.inr h), Nat.zero_mod]

/-- The least significant binary digit of $2n$ is $0$. -/
@[grind =] theorem binaryDigit_two_mul_zero (n : ℕ) : binaryDigit (2 * n) 0 = 0 := by
  simp [binaryDigit_def]

@[simp, grind =] theorem binaryDigit_two_mul_succ (n k : ℕ) :
    binaryDigit (2 * n) (k + 1) = binaryDigit n k := by
  rw [binaryDigit_succ, Nat.mul_div_right n zero_lt_two]

/-- The partial binary expansion of $n$ below bit $B$ equals $n \bmod 2^B$. -/
theorem sum_binaryDigit_mul_two_pow_range (n B : ℕ) :
    ∑ k ∈ Finset.range B, binaryDigit n k * 2 ^ k = n % 2 ^ B := by
  induction B with
  | zero => simp [Nat.mod_one]
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, binaryDigit_def, pow_succ]
    have hmod_lt : n % 2 ^ B < 2 ^ B := Nat.mod_lt n (pow_pos zero_lt_two B)
    set q := n / 2 ^ B; set r := n % 2 ^ B
    have hn_eq : n = (2 ^ B * 2) * (q / 2) + (r + q % 2 * 2 ^ B) := by
      conv_lhs => rw [(Nat.div_add_mod n (2 ^ B)).symm]
      change 2 ^ B * q + r = _; conv_lhs => rw [(Nat.div_add_mod q 2).symm]
      ring
    have hrem_lt : r + q % 2 * 2 ^ B < 2 ^ B * 2 := by
      have hq2 : q % 2 < 2 := Nat.mod_lt q zero_lt_two; nlinarith
    conv_rhs => rw [hn_eq]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

/-- When $n < 2^B$, the finite binary sum over `Finset.range B` reconstructs $n$. -/
theorem sum_binaryDigit_mul_two_pow_eq_of_lt {n B : ℕ} (hB : n < 2 ^ B) :
    ∑ k ∈ Finset.range B, binaryDigit n k * 2 ^ k = n := by
  rw [sum_binaryDigit_mul_two_pow_range, Nat.mod_eq_of_lt hB]

/-- The support of `binaryDigit n` is finite for every $n \in \mathbb{N}$. -/
theorem finite_support_binaryDigit (n : ℕ) : {k : ℕ | binaryDigit n k ≠ 0}.Finite := by
  refine (Finset.range n).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  exact hk (binaryDigit_eq_zero_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt hge))))

/-- The sequence `binaryDigit n` is summable in $\mathbb{N}$. -/
theorem summable_binaryDigit (n : ℕ) : Summable (binaryDigit n) :=
  summable_of_ne_finset_zero (s := Finset.range n) fun _ hk ↦
    binaryDigit_eq_zero_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt (Finset.mem_range.not.mp hk))))

/-- Predicate asserting that $a : \mathbb{N} \to \mathbb{N}$ is a binary representation of $n$
($a_k < 2$, finite support, and $\sum_{k \ge 0} a_k 2^k = n$). -/
def IsBinaryRepresentation (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ k, a k < 2) ∧ {k : ℕ | a k ≠ 0}.Finite ∧ (∑' k : ℕ, a k * 2 ^ k) = n

/-- Defining formula for `IsBinaryRepresentation`. -/
theorem isBinaryRepresentation_def (n : ℕ) (a : ℕ → ℕ) :
    IsBinaryRepresentation n a =
      ((∀ k, a k < 2) ∧ {k : ℕ | a k ≠ 0}.Finite ∧ (∑' k : ℕ, a k * 2 ^ k) = n) := by rfl

/-- The canonical bit sequence `binaryDigit n` is a binary representation of $n$. -/
theorem isBinaryRepresentation_binaryDigit (n : ℕ) :
    IsBinaryRepresentation n (binaryDigit n) := by
  refine ⟨binaryDigit_lt_two n, finite_support_binaryDigit n, ?_⟩
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact sum_binaryDigit_mul_two_pow_eq_of_lt Nat.lt_two_pow_self
  · intro k hk
    rw [binaryDigit_eq_zero_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt (Finset.mem_range.not.mp hk)))), zero_mul]

private lemma sum_lt_two_pow_of_lt_two {a : ℕ → ℕ} (ha : ∀ i, a i < 2) (k : ℕ) :
    ∑ i ∈ Finset.range k, a i * 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hmul : a k * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) (Nat.lt_succ_iff.mp (ha k))
    omega

/-- Uniqueness of binary digits: any binary representation $a$ of $n$ agrees pointwise with
`binaryDigit n`. -/
theorem IsBinaryRepresentation.eq_binaryDigit {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) (k : ℕ) : a k = binaryDigit n k := by
  obtain ⟨hbound, hfin, htsum⟩ := ha
  set S := hfin.toFinset; set B := max (k + 1) (S.sup id + 1)
  have hzero : ∀ i, B ≤ i → a i = 0 := fun i hi ↦ by
    by_contra hne
    have hi_le : i ≤ S.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)
    have hB_le : S.sup id + 1 ≤ B := le_max_right _ _; omega
  have hn_sum : n = ∑ i ∈ Finset.range B, a i * 2 ^ i := by
    rw [← htsum, tsum_eq_sum (s := Finset.range B)]
    intro i hi; rw [hzero i (le_of_not_gt (Finset.mem_range.not.mp hi)), zero_mul]
  obtain ⟨M, hM⟩ : 2 ^ (k + 1) ∣ ∑ i ∈ Finset.Ico (k + 1) B, a i * 2 ^ i :=
    Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Finset.mem_Ico.mp hi).1) _
  have hlow_lt : ∑ i ∈ Finset.range k, a i * 2 ^ i < 2 ^ k := sum_lt_two_pow_of_lt_two hbound k
  have hn_decomp : n = (∑ i ∈ Finset.range k, a i * 2 ^ i) + (a k + 2 * M) * 2 ^ k := by
    rw [hn_sum, ← Finset.sum_range_add_sum_Ico _ (le_max_left (k + 1) _),
      Finset.sum_range_succ, hM, pow_succ]; ring
  have hdiv : n / 2 ^ k = a k + 2 * M := by
    rw [hn_decomp, Nat.add_mul_div_right _ _ (pow_pos zero_lt_two k),
      Nat.div_eq_zero_iff.mpr (Or.inr hlow_lt), zero_add]
  have hak_lt : a k < 2 := hbound k
  rw [binaryDigit_def, hdiv]; omega

@[simp, grind =] theorem isBinaryRepresentation_iff {n : ℕ} {a : ℕ → ℕ} :
    IsBinaryRepresentation n a ↔ a = binaryDigit n :=
  ⟨fun ha ↦ funext ha.eq_binaryDigit, fun h ↦ h ▸ isBinaryRepresentation_binaryDigit n⟩

/-- The infinite binary series $\sum_{k \ge 0} \mathrm{binaryDigit}(n, k) \cdot 2^k$ equals $n$. -/
theorem tsum_binaryDigit_mul_two_pow (n : ℕ) : (∑' k : ℕ, binaryDigit n k * 2 ^ k) = n :=
  (isBinaryRepresentation_binaryDigit n).2.2

/-- When $n < 2^B$, $\sum_{k \ge 0} \mathrm{binaryDigit}(n, k)$ equals the finite sum over
`Finset.range B`. -/
theorem tsum_binaryDigit_eq_sum_range {n B : ℕ} (hB : n < 2 ^ B) :
    (∑' k : ℕ, binaryDigit n k) = ∑ k ∈ Finset.range B, binaryDigit n k :=
  tsum_eq_sum fun _ hk ↦ binaryDigit_eq_zero_of_lt (lt_of_lt_of_le hB
    (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt (Finset.mem_range.not.mp hk))))

/-- Splitting off the $0$-th bit from $\sum_{k \ge 0} \mathrm{binaryDigit}(n, k)$. -/
theorem tsum_binaryDigit_eq_zero_add_shift (n : ℕ) :
    (∑' k : ℕ, binaryDigit n k) = binaryDigit n 0 + ∑' k : ℕ, binaryDigit n (k + 1) := by
  have h1 : (∑' k : ℕ, binaryDigit n k) = ∑ k ∈ Finset.range (n + 1), binaryDigit n k :=
    tsum_binaryDigit_eq_sum_range (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ n)))
  have h2 : (∑' k : ℕ, binaryDigit n (k + 1)) = ∑ k ∈ Finset.range n, binaryDigit n (k + 1) :=
    tsum_eq_sum fun k hk ↦ by
      have hge : n ≤ k := le_of_not_gt (Finset.mem_range.not.mp hk)
      exact binaryDigit_eq_zero_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right zero_lt_two (by omega)))
  rw [h1, h2, Finset.sum_range_succ', add_comm]

/-- The infinite sum of `binaryDigit n` equals `(Nat.digits 2 n).sum`. -/
@[grind =] theorem tsum_binaryDigit_eq_sum_digits (n : ℕ) :
    (∑' k : ℕ, binaryDigit n k) = (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [tsum_binaryDigit_eq_zero_add_shift,
      Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn0), List.sum_cons,
      binaryDigit_zero_right, ← ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
    exact congrArg (n % 2 + ·) (tsum_congr fun k ↦ binaryDigit_succ n k)

/-- The sum of the binary digits of $n$ never exceeds $n$. -/
theorem tsum_binaryDigit_le (n : ℕ) : (∑' k : ℕ, binaryDigit n k) ≤ n := by
  rw [tsum_binaryDigit_eq_sum_range Nat.lt_two_pow_self]
  conv_rhs => rw [← sum_binaryDigit_mul_two_pow_eq_of_lt (B := n) Nat.lt_two_pow_self]
  exact Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_right _ (pow_pos zero_lt_two k)

private lemma list_sum_map_range (a : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map a).sum = ∑ k ∈ Finset.range m, a k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

private lemma ofDigits_two_map_range (a : ℕ → ℕ) (m : ℕ) :
    Nat.ofDigits 2 ((List.range m).map a) = ∑ k ∈ Finset.range m, a k * 2 ^ k := by
  rw [Nat.ofDigits_eq_sum_mapIdx, ← list_sum_map_range (fun k ↦ a k * 2 ^ k) m]
  congr 1; apply List.ext_getElem <;> simp

/-- Legendre's formula in base $2$ for positive integers: if $n > 0$ has binary representation
$n = \sum_{k \ge 0} a_k 2^k$, then $\nu_2(n!) = n - \sum_{k \ge 0} a_k$. -/
theorem multiplicity_two_factorial_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (hn : 0 < n) (ha : IsBinaryRepresentation n a) :
    multiplicity 2 n.factorial = n - ∑' k : ℕ, a k := by
  obtain ⟨hbound, hfin, htsum⟩ := ha
  set S := hfin.toFinset
  have hS_nonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hall0 : ∀ k, a k = 0 := fun k ↦ by
      by_contra hne; exact Finset.notMem_empty k (hemp ▸ hfin.mem_toFinset.mpr hne)
    exact hn.ne' (by simpa [hall0] using htsum.symm)
  set m := S.max' hS_nonempty
  have ham_ne : a m ≠ 0 := hfin.mem_toFinset.mp (Finset.max'_mem S hS_nonempty)
  have hzero_gt : ∀ k, m < k → a k = 0 := fun k hmk ↦ by
    by_contra hne; exact not_le_of_gt hmk (Finset.le_max' S k (hfin.mem_toFinset.mpr hne))
  let L : List ℕ := (List.range (m + 1)).map a
  have hn_ofDigits : Nat.ofDigits 2 L = n := by
    rw [ofDigits_two_map_range, ← htsum, tsum_eq_sum (s := Finset.range (m + 1))]
    intro k hk; rw [hzero_gt k (by have := Finset.mem_range.not.mp hk; omega), zero_mul]
  have hdigits : Nat.digits 2 n = L := by
    rw [← hn_ofDigits]
    refine Nat.digits_ofDigits 2 (by decide) L (fun x hx ↦ ?_) (fun hL ↦ ?_)
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hbound k
    · simpa [L, List.getLast_eq_getElem] using ham_ne
  have hsum_L : L.sum = ∑' k : ℕ, a k := by
    rw [list_sum_map_range, tsum_eq_sum (s := Finset.range (m + 1))]
    intro k hk; exact hzero_gt k (by have := Finset.mem_range.not.mp hk; omega)
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  rw [show 2 - 1 = 1 from rfl, one_mul, hdigits, hsum_L] at hleg
  exact hleg

/-- Unconditional base-$2$ Legendre formula for $\nu_2(n!)$ in terms of `binaryDigit n`. -/
theorem multiplicity_two_factorial_eq_sub_tsum_binaryDigit (n : ℕ) :
    multiplicity 2 n.factorial = n - ∑' k : ℕ, binaryDigit n k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact multiplicity_two_factorial_of_isBinaryRepresentation
      (Nat.pos_of_ne_zero hn0) (isBinaryRepresentation_binaryDigit n)

/-- Base-$2$ Legendre formula in terms of `(Nat.digits 2 n).sum`. -/
theorem multiplicity_two_factorial_eq_sub_sum_digits (n : ℕ) :
    multiplicity 2 n.factorial = n - (Nat.digits 2 n).sum := by
  rw [multiplicity_two_factorial_eq_sub_tsum_binaryDigit, tsum_binaryDigit_eq_sum_digits]

end BinaryRepresentationAndLegendre

section SlidingWindows

/-- The $3$-bit sliding window $\sum_{i=k}^{k+2} \mathrm{binaryDigit}(n, i) \cdot 2^{i-k}$ of $n$
at bit position $k$. -/
def threeBitWindow (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc k (k + 2), binaryDigit n i * 2 ^ (i - k)

/-- Defining formula for `threeBitWindow`. -/
theorem threeBitWindow_def (n k : ℕ) :
    threeBitWindow n k = ∑ i ∈ Finset.Icc k (k + 2), binaryDigit n i * 2 ^ (i - k) := by rfl

/-- Explicit three-term expansion of `threeBitWindow n k`. -/
theorem threeBitWindow_eq_add (n k : ℕ) :
    threeBitWindow n k =
      binaryDigit n k + 2 * binaryDigit n (k + 1) + 4 * binaryDigit n (k + 2) := by
  rw [threeBitWindow_def, show k + 2 = (k + 1) + 1 by rfl,
    Finset.sum_Icc_succ_top (by omega : k ≤ k + 1 + 1),
    Finset.sum_Icc_succ_top (Nat.le_succ k), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, mul_one, show k + 1 - k = 1 by omega, pow_one,
    show k + 1 + 1 - k = 2 by omega, show k + 1 + 1 = k + 2 by rfl]; ring

/-- The $3$-bit window of $n$ at index $k$ equals $\lfloor n / 2^k \rfloor \bmod 8$. -/
@[grind =] theorem threeBitWindow_eq_div_mod_eight (n k : ℕ) :
    threeBitWindow n k = (n / 2 ^ k) % 8 := by
  rw [threeBitWindow_eq_add, binaryDigit_def, binaryDigit_def, binaryDigit_def]
  have h1 : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : n / 2 ^ (k + 2) = (n / 2 ^ k) / 4 := by rw [pow_add, ← Nat.div_div_eq_div_mul]; rfl
  rw [h1, h2]; omega

@[simp, grind =] theorem threeBitWindow_zero_left (k : ℕ) : threeBitWindow 0 k = 0 := by
  rw [threeBitWindow_eq_div_mod_eight, Nat.zero_div, Nat.zero_mod]

/-- Every $3$-bit window value lies strictly below $8$. -/
theorem threeBitWindow_lt_eight (n k : ℕ) : threeBitWindow n k < 8 := by
  rw [threeBitWindow_eq_div_mod_eight]; exact Nat.mod_lt _ (by decide)

/-- If $n < 2^k$, then `threeBitWindow n k = 0`. -/
theorem threeBitWindow_eq_zero_of_lt {n k : ℕ} (h : n < 2 ^ k) : threeBitWindow n k = 0 := by
  rw [threeBitWindow_eq_div_mod_eight, Nat.div_eq_zero_iff.mpr (Or.inr h), Nat.zero_mod]

/-- Shifting the bit index by $1$ on $2n + b$ ($b < 2$) recovers `threeBitWindow n k`. -/
theorem threeBitWindow_two_mul_add_bit_succ {n b : ℕ} (hb : b < 2) (k : ℕ) :
    threeBitWindow (2 * n + b) (k + 1) = threeBitWindow n k := by
  rw [threeBitWindow_eq_div_mod_eight, threeBitWindow_eq_div_mod_eight, pow_succ',
    ← Nat.div_div_eq_div_mul, show (2 * n + b) / 2 = n by omega]

@[simp, grind =] theorem threeBitWindow_two_mul_succ (n k : ℕ) :
    threeBitWindow (2 * n) (k + 1) = threeBitWindow n k := by
  simpa using threeBitWindow_two_mul_add_bit_succ (n := n) (b := 0) zero_lt_two k

/-- For any binary representation $a$ of $n$, $\sum_{i=k}^{k+2} a_i 2^{i-k}$ equals
`threeBitWindow n k`. -/
theorem threeBitWindow_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) (k : ℕ) :
    ∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k) = threeBitWindow n k := by
  rw [isBinaryRepresentation_iff.mp ha, threeBitWindow_def]

private lemma ncard_threeBitWindow_pred_eq_card_filter {p : ℕ → Prop} [DecidablePred p]
    (hp0 : ¬ p 0) {n B : ℕ} (hB : n < 2 ^ B) :
    {k : ℕ | p (threeBitWindow n k)}.ncard =
      ((Finset.range B).filter (fun k ↦ p (threeBitWindow n k))).card := by
  have hset : {k : ℕ | p (threeBitWindow n k)} =
      ↑((Finset.range B).filter (fun k ↦ p (threeBitWindow n k))) := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    refine ⟨fun hk ↦ ⟨?_, hk⟩, fun hk ↦ hk.2⟩; by_contra hge
    exact hp0 (threeBitWindow_eq_zero_of_lt
      (lt_of_lt_of_le hB (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt hge))) ▸ hk)
  rw [hset, Set.ncard_coe_finset]

/-- For every $i \ge 1$ and $n \in \mathbb{N}$, `{k | i ≤ threeBitWindow n k}` is finite. -/
theorem finite_le_threeBitWindow {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    {k : ℕ | i ≤ threeBitWindow n k}.Finite := by
  refine (Finset.range n).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  have hzero : threeBitWindow n k = 0 := threeBitWindow_eq_zero_of_lt
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt hge)))
  have hle : i ≤ 0 := hzero ▸ hk; omega

/-- Whenever $n < 2^B$ and $1 \le i$, `{k | i ≤ threeBitWindow n k}.ncard` equals the cardinality
of the filtered range `Finset.range B`. -/
theorem ncard_le_threeBitWindow_eq_card_filter {i n B : ℕ} (hi : 1 ≤ i) (hB : n < 2 ^ B) :
    {k : ℕ | i ≤ threeBitWindow n k}.ncard =
      ((Finset.range B).filter (fun k ↦ i ≤ threeBitWindow n k)).card :=
  ncard_threeBitWindow_pred_eq_card_filter (p := fun w ↦ i ≤ w) (by omega) hB

/-- Count $\alpha_3(n)$ of indices $k \ge 0$ with `threeBitWindow n k` in $\{3, 4\}$. -/
noncomputable def alpha3 (n : ℕ) : ℕ := {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Set ℕ)}.ncard

/-- Count $\alpha_5(n)$ of indices $k \ge 0$ with `threeBitWindow n k` in $\{5, 6\}$. -/
noncomputable def alpha5 (n : ℕ) : ℕ := {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Set ℕ)}.ncard

/-- Number $\alpha_7(n)$ of bit positions $k \ge 0$ whose $3$-bit window in $n$ equals $7$. -/
noncomputable def alpha7 (n : ℕ) : ℕ := {k : ℕ | threeBitWindow n k = 7}.ncard

/-- Defining formula for `alpha3`. -/
theorem alpha3_def (n : ℕ) :
    alpha3 n = {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Set ℕ)}.ncard := by rfl

/-- Defining formula for `alpha5`. -/
theorem alpha5_def (n : ℕ) :
    alpha5 n = {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Set ℕ)}.ncard := by rfl

/-- Defining formula for `alpha7`. -/
theorem alpha7_def (n : ℕ) : alpha7 n = {k : ℕ | threeBitWindow n k = 7}.ncard := by rfl

/-- Finiteness of the set of bit positions counted by `alpha3 n`. -/
theorem finite_threeBitWindow_mem_three_four (n : ℕ) :
    {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Set ℕ)}.Finite :=
  (finite_le_threeBitWindow le_rfl n).subset fun _ hk ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢; omega

/-- Finiteness of the set of bit positions counted by `alpha5 n`. -/
theorem finite_threeBitWindow_mem_five_six (n : ℕ) :
    {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Set ℕ)}.Finite :=
  (finite_le_threeBitWindow le_rfl n).subset fun _ hk ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢; omega

/-- Finiteness of the set of bit positions counted by `alpha7 n`. -/
theorem finite_threeBitWindow_eq_seven (n : ℕ) :
    {k : ℕ | threeBitWindow n k = 7}.Finite :=
  (finite_le_threeBitWindow le_rfl n).subset fun _ hk ↦ by
    simp only [Set.mem_ofPred_eq] at hk ⊢; omega

/-- Explicit bounded evaluation of `alpha3 n` over `Finset.range B` when $n < 2^B$. -/
theorem alpha3_eq_card_filter_range {n B : ℕ} (hB : n < 2 ^ B) :
    alpha3 n =
      ((Finset.range B).filter (fun k ↦ threeBitWindow n k ∈ ({3, 4} : Finset ℕ))).card := by
  have hconv : {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Set ℕ)} =
      {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Finset ℕ)} := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [alpha3_def, hconv]
  exact ncard_threeBitWindow_pred_eq_card_filter (p := (· ∈ ({3, 4} : Finset ℕ))) (by decide) hB

/-- Explicit bounded evaluation of `alpha5 n` over `Finset.range B` when $n < 2^B$. -/
theorem alpha5_eq_card_filter_range {n B : ℕ} (hB : n < 2 ^ B) :
    alpha5 n =
      ((Finset.range B).filter (fun k ↦ threeBitWindow n k ∈ ({5, 6} : Finset ℕ))).card := by
  have hconv : {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Set ℕ)} =
      {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Finset ℕ)} := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [alpha5_def, hconv]
  exact ncard_threeBitWindow_pred_eq_card_filter (p := (· ∈ ({5, 6} : Finset ℕ))) (by decide) hB

/-- Explicit bounded evaluation of `alpha7 n` over `Finset.range B` when $n < 2^B$. -/
theorem alpha7_eq_card_filter_range {n B : ℕ} (hB : n < 2 ^ B) :
    alpha7 n = ((Finset.range B).filter (fun k ↦ threeBitWindow n k = 7)).card :=
  ncard_threeBitWindow_pred_eq_card_filter (p := (· = 7)) (by decide) hB

/-- Characterization of `alpha3 n` in terms of any binary representation $a$ of $n$. -/
theorem alpha3_eq_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) :
    alpha3 n =
      {k : ℕ | (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) ∈ ({3, 4} : Set ℕ)}.ncard := by
  simp_rw [threeBitWindow_of_isBinaryRepresentation ha, alpha3_def]

/-- Characterization of `alpha5 n` in terms of any binary representation $a$ of $n$. -/
theorem alpha5_eq_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) :
    alpha5 n =
      {k : ℕ | (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) ∈ ({5, 6} : Set ℕ)}.ncard := by
  simp_rw [threeBitWindow_of_isBinaryRepresentation ha, alpha5_def]

/-- Characterization of `alpha7 n` in terms of any binary representation $a$ of $n$. -/
theorem alpha7_eq_of_isBinaryRepresentation {n : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) :
    alpha7 n =
      {k : ℕ | (∑ i ∈ Finset.Icc k (k + 2), a i * 2 ^ (i - k)) = 7}.ncard := by
  simp_rw [threeBitWindow_of_isBinaryRepresentation ha, alpha7_def]

/-- Partition identity: `{k | 7 ≤ threeBitWindow n k}.ncard = alpha7 n`. -/
theorem ncard_seven_le_threeBitWindow (n : ℕ) :
    {k : ℕ | 7 ≤ threeBitWindow n k}.ncard = alpha7 n := by
  rw [alpha7_def]; congr 1; ext k
  have hlt := threeBitWindow_lt_eight n k; simp only [Set.mem_ofPred_eq]; omega

/-- Partition identity: `{k | 5 ≤ threeBitWindow n k}.ncard = alpha5 n + alpha7 n`. -/
theorem ncard_five_le_threeBitWindow (n : ℕ) :
    {k : ℕ | 5 ≤ threeBitWindow n k}.ncard = alpha5 n + alpha7 n := by
  have hset : {k : ℕ | 5 ≤ threeBitWindow n k} =
      {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Set ℕ)} ∪ {k : ℕ | threeBitWindow n k = 7} := by
    ext k; have hlt := threeBitWindow_lt_eight n k
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint {k : ℕ | threeBitWindow n k ∈ ({5, 6} : Set ℕ)}
      {k : ℕ | threeBitWindow n k = 7} := by
    rw [Set.disjoint_left]; intro k hk1 hk2
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hk1 hk2; omega
  rw [hset, Set.ncard_union_eq hdisj (finite_threeBitWindow_mem_five_six n)
    (finite_threeBitWindow_eq_seven n), alpha5_def, alpha7_def]

/-- Partition identity: `{k | 3 ≤ threeBitWindow n k}.ncard = alpha3 n + alpha5 n + alpha7 n`. -/
theorem ncard_three_le_threeBitWindow (n : ℕ) :
    {k : ℕ | 3 ≤ threeBitWindow n k}.ncard = alpha3 n + alpha5 n + alpha7 n := by
  have hset : {k : ℕ | 3 ≤ threeBitWindow n k} =
      {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Set ℕ)} ∪ {k : ℕ | 5 ≤ threeBitWindow n k} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint {k : ℕ | threeBitWindow n k ∈ ({3, 4} : Set ℕ)}
      {k : ℕ | 5 ≤ threeBitWindow n k} := by
    rw [Set.disjoint_left]; intro k hk1 hk2
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hk1 hk2; omega
  rw [hset, Set.ncard_union_eq hdisj (finite_threeBitWindow_mem_three_four n)
    (finite_le_threeBitWindow (by decide) n), alpha3_def, ncard_five_le_threeBitWindow, add_assoc]

@[simp, grind =] theorem alpha3_zero : alpha3 0 = 0 := by
  rw [alpha3_eq_card_filter_range (B := 0) (by decide)]; rfl

@[simp, grind =] theorem alpha5_zero : alpha5 0 = 0 := by
  rw [alpha5_eq_card_filter_range (B := 0) (by decide)]; rfl

@[simp, grind =] theorem alpha7_zero : alpha7 0 = 0 := by
  rw [alpha7_eq_card_filter_range (B := 0) (by decide)]; rfl

/-- Concrete benchmark: $\alpha_3(3) = 1$. -/
theorem alpha3_three : alpha3 3 = 1 := by
  rw [alpha3_eq_card_filter_range (B := 2) (by decide)]
  simp only [threeBitWindow_eq_div_mod_eight]; decide

/-- Concrete benchmark: $\alpha_5(10) = 1$. -/
theorem alpha5_ten : alpha5 10 = 1 := by
  rw [alpha5_eq_card_filter_range (B := 4) (by decide)]
  simp only [threeBitWindow_eq_div_mod_eight]; decide

/-- Concrete benchmark: $\alpha_7(7) = 1$. -/
theorem alpha7_seven : alpha7 7 = 1 := by
  rw [alpha7_eq_card_filter_range (B := 3) (by decide)]
  simp only [threeBitWindow_eq_div_mod_eight]; decide

end SlidingWindows

end Papers.arxiv_2101_01567
