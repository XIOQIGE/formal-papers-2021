module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01512.EisensteinCores

/-!
# Characterization of Integers with Zero $3$-Core Partitions (Han's Question)

Analyzes and completes the arithmetic characterization of integers $N \in \mathbb{N}$ satisfying
$a_3(N) = 0$ under standard Lean axioms (`arXiv:2101.01512v1`):

1. **First vanishing family (`hanFamilyOne`)**: for $n \ge 0$ and $m \ge 1$,
   $N = 4^m n + \frac{1}{3}(10 \cdot 4^{m-1} - 1)$ satisfies $3N + 1 = 2^{2m-1}(6n + 5)$, so
   $\nu_2(3N + 1) = 2m - 1$ is odd and $a_3(N) = 0$ (`threeCoreCount_hanFamilyOne`).
2. **Second family (`hanFamilyTwo`), counterexamples at $N = 58$ and $N = 208$, and repaired
   vanishing criterion**:
   - $N = 58 = (6 \cdot 6 - 1) \cdot 1 + 4 \cdot 6 - 1$ satisfies $1 \not\equiv 11 \pmod{35}$ yet
     $a_3(58) = 2 \neq 0$ (`han_conjecture_part_two_counterexample_58`).
   - $N = 208 = (6 \cdot 21 - 1) \cdot 1 + 4 \cdot 21 - 1$ has $6 \cdot 21 - 1 = 125 = 5^3$ (whose
     sole prime divisor $5 \in \Pi_2$ has odd valuation $3$) and $1 \not\equiv 41 \pmod{125}$, yet
     $3 \cdot 208 + 1 = 625 = 5^4$ and $a_3(208) = 1 \neq 0$ (`erratum_han_part_two_unedited_208`).
   - Replacing the composite-modulus non-congruence by $m \not\equiv 2k - 1 \pmod p$ for a prime
     $p \in \Pi_2$ with $\nu_p(6k - 1)$ odd forces $p \nmid (3n(6k - 1) + 3m + 2)$, odd
     $\nu_p(3N + 1)$, and $a_3(N) = 0$ (`threeCoreCount_hanFamilyTwo_repaired`).
3. **Complete characterization of $a_3(N) = 0$**: every $M \equiv 1 \pmod 3$ admitting an
   odd-valuation prime in $\Pi_2$ has an even number ($\ge 2$) of such primes
   (`two_le_card_oddFactorsModTwo_of_mod_three_eq_one`), hence one $p \neq 2$
   (`exists_ne_two_odd_padicValNat_of_mod_three_eq_one`), yielding the exact characterization
   `threeCoreCount_eq_zero_iff_han` and contrapositive `threeCoreCount_ne_zero_iff_not_han`.

## Source correspondence (`3cores-brunat-nath.tex`, `arXiv:2101.01512v1`)

- Subsection 5.3 (lines 1334–1393):
  - Item (i) (lines 1339–1344): `one_le_ten_mul_four_pow`, `three_dvd_ten_mul_four_pow_sub_one`,
    `hanFamilyOne`, `three_mul_hanFamilyOne_add_one`,
    `padicValNat_two_three_mul_hanFamilyOne_add_one`, `threeCoreCount_hanFamilyOne`.
  - Item (ii) (lines 1345–1373): `one_le_six_mul`, `one_le_four_mul`, `hanFamilyTwo`,
    `han_conjecture_part_two_counterexample_58`, `erratum_han_part_two_unedited_208`,
    `dvd_hanFamilyTwo_cofactor_iff`, `threeCoreCount_hanFamilyTwo_repaired`.
  - Item (iii) (lines 1374–1393): `two_le_card_oddFactorsModTwo_of_mod_three_eq_one`,
    `exists_ne_two_odd_padicValNat_of_mod_three_eq_one`, `threeCoreCount_eq_zero_iff_han`,
    `threeCoreCount_ne_zero_iff_not_han`.

## Formalization Notes

- In `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`, Subsection 5.3, item (ii), lines 1366–1373),
  retaining the original composite-modulus hypothesis $m \not\equiv 2k - 1 \pmod{6k - 1}$ while
  requiring odd $\Pi_2$-valuations on prime divisors of $6k - 1$ does not prevent $m \equiv 2k - 1
  \pmod p$ at a prime $p \in \Pi_2$ dividing $6k - 1$ properly: at $n = 0, m = 1, k = 21$
  ($6k - 1 = 5^3$, $N = 208$), $a_3(208) = 1 \neq 0$ (`erratum_han_part_two_unedited_208`). Using
  the prime-modulus condition $m \not\equiv 2k - 1 \pmod p$ derived in item (iii) (line 1384) makes
  both item (ii) and item (iii) exact (`threeCoreCount_hanFamilyTwo_repaired`,
  `threeCoreCount_eq_zero_iff_han`).
-/

public section

namespace Papers.arxiv_2101_01512

open Finset
open scoped BigOperators

/-! ### First infinite vanishing family $N = 4^m n + \frac{1}{3}(10 \cdot 4^{m-1} - 1)$ -/

/-- Guard for natural subtraction in `hanFamilyOne`: $1 \le 10 \cdot 4^{m-1}$ for $m \ge 1$. -/
theorem one_le_ten_mul_four_pow {m : ℕ} (hm : 1 ≤ m) : 1 ≤ 10 * 4 ^ (m - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < 4 ^ t := pow_pos (by decide) t
  omega

/-- Guard for exact division by $3$ in `hanFamilyOne`: $3 \mid 10 \cdot 4^{m-1} - 1$. -/
theorem three_dvd_ten_mul_four_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : 3 ∣ 10 * 4 ^ (m - 1) - 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨c, hc⟩ := ih (Nat.le_add_left 1 t)
    have hpos : 1 ≤ 10 * 4 ^ t := by have := pow_pos (by decide : 0 < 4) t; omega
    refine ⟨4 * c + 1, ?_⟩; rw [pow_succ]; omega

/-- First infinite family $N = 4^m n + \frac{1}{3}(10 \cdot 4^{m-1} - 1)$ of integers having zero
$3$-core partitions ($m \ge 1$). -/
def hanFamilyOne (n m : ℕ) : ℕ := 4 ^ m * n + (10 * 4 ^ (m - 1) - 1) / 3
theorem hanFamilyOne_def (n m : ℕ) :
    hanFamilyOne n m = 4 ^ m * n + (10 * 4 ^ (m - 1) - 1) / 3 := (rfl)

/-- For $m \ge 1$, $3 \cdot \mathrm{hanFamilyOne}(n, m) + 1 = 2^{2m - 1}(6n + 5)$. -/
theorem three_mul_hanFamilyOne_add_one {n m : ℕ} (hm : 1 ≤ m) :
    3 * hanFamilyOne n m + 1 = 2 ^ (2 * m - 1) * (6 * n + 5) := by
  have h1 := one_le_ten_mul_four_pow hm
  have hd := Nat.mul_div_cancel' (three_dvd_ten_mul_four_pow_sub_one hm)
  have h4 : 4 ^ m = 4 * 4 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have h2 : 2 ^ (2 * m - 1) = 2 * 4 ^ (m - 1) := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, mul_comm, pow_mul]; norm_num
  rw [hanFamilyOne_def, mul_add, hd, add_assoc, Nat.sub_add_cancel h1, h4, h2]; ring

/-- For $m \ge 1$, the $2$-adic valuation of $3 \cdot \mathrm{hanFamilyOne}(n, m) + 1$ equals
$2m - 1$. -/
theorem padicValNat_two_three_mul_hanFamilyOne_add_one {n m : ℕ} (hm : 1 ≤ m) :
    padicValNat 2 (3 * hanFamilyOne n m + 1) = 2 * m - 1 := by
  rw [three_mul_hanFamilyOne_add_one hm, Nat.padicValNat_def,
    ← Nat.factorization_def _ Nat.prime_two, Nat.factorization_mul (by positivity) (by omega),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Nat.prime_two.factorization_self, mul_one,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 6 * n + 5), add_zero]

/-- Every integer in `hanFamilyOne n m` ($m \ge 1$) has zero $3$-core partitions. -/
theorem threeCoreCount_hanFamilyOne (n m : ℕ) (hm : 1 ≤ m) :
    threeCoreCount (hanFamilyOne n m) = 0 := by
  refine threeCoreCount_eq_zero_of_not_even fun hEven ↦ ?_
  obtain ⟨r, hr⟩ := hEven ⟨2, mem_primesModThreeTwo_iff.mpr ⟨Nat.prime_two, rfl⟩⟩
  dsimp only at hr; rw [padicValNat_two_three_mul_hanFamilyOne_add_one hm] at hr; omega

/-! ### Second family, counterexamples $N = 58$ and $N = 208$, and repaired vanishing theorem -/

/-- Guard for natural subtraction $6k - 1$ when $k \ge 1$. -/
theorem one_le_six_mul {k : ℕ} (hk : 1 ≤ k) : 1 ≤ 6 * k := by omega

/-- Guard for natural subtraction $4k - 1$ when $k \ge 1$. -/
theorem one_le_four_mul {k : ℕ} (hk : 1 ≤ k) : 1 ≤ 4 * k := by omega

/-- Second arithmetic family $N = (6k - 1)^2 n + (6k - 1) m + 4k - 1$. -/
def hanFamilyTwo (n m k : ℕ) : ℕ := (6 * k - 1) ^ 2 * n + (6 * k - 1) * m + 4 * k - 1
theorem hanFamilyTwo_def (n m k : ℕ) :
    hanFamilyTwo n m k = (6 * k - 1) ^ 2 * n + (6 * k - 1) * m + 4 * k - 1 := (rfl)

/-- Parenthesized form of `hanFamilyTwo` showing no underflow in $4k - 1$ when $k \ge 1$. -/
theorem hanFamilyTwo_eq_add_sub {n m k : ℕ} (hk : 1 ≤ k) :
    hanFamilyTwo n m k = (6 * k - 1) ^ 2 * n + (6 * k - 1) * m + (4 * k - 1) := by
  have h4 := one_le_four_mul hk; rw [hanFamilyTwo_def]; omega

/-- For $k \ge 1$, $3 \cdot \mathrm{hanFamilyTwo}(n, m, k) + 1 = (6k - 1)(3n(6k - 1) + 3m + 2)$. -/
theorem three_mul_hanFamilyTwo_add_one {n m k : ℕ} (hk : 1 ≤ k) :
    3 * hanFamilyTwo n m k + 1 = (6 * k - 1) * (3 * n * (6 * k - 1) + 3 * m + 2) := by
  rw [hanFamilyTwo_eq_add_sub hk]
  zify [one_le_six_mul hk, one_le_four_mul hk]; ring

/-- At $N = 58$ ($3 \cdot 58 + 1 = 175 = 5^2 \cdot 7$), there are $2$ $3$-core partitions. -/
theorem threeCoreCount_fiftyEight : threeCoreCount 58 = 2 := by
  have hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * 58 + 1)) :=
    (exists_eisensteinNorm_eq_three_mul_add_one_iff 58).mp
      ⟨⟨15, 5⟩, by rw [eisensteinNorm_mk]; norm_num⟩
  have hpf : primeFactorsModOne (3 * 58 + 1) = {7} := by
    have hp5 : Nat.Prime 5 := by decide
    have hp7 : Nat.Prime 7 := by decide
    ext p; simp only [mem_primeFactorsModOne_iff, mem_singleton]
    refine ⟨fun ⟨hp, hd, _, hp3⟩ ↦ ?_, fun h ↦ by subst h; decide⟩
    rw [show 3 * 58 + 1 = 5 * (5 * 7) by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h5 | hd'
    · have := ((Nat.dvd_prime hp5).mp h5).resolve_left hp.ne_one; omega
    · rcases hp.dvd_mul.mp hd' with h5 | h7
      · have := ((Nat.dvd_prime hp5).mp h5).resolve_left hp.ne_one; omega
      · exact ((Nat.dvd_prime hp7).mp h7).resolve_left hp.ne_one
  rw [threeCoreCount_eq_prod_of_even hEven, hpf, Finset.prod_singleton]
  have hv7 : padicValNat 7 (3 * 58 + 1) = 1 := by
    rw [show 3 * 58 + 1 = 7 * 25 by norm_num, Nat.padicValNat_def,
      ← Nat.factorization_def _ (by decide), Nat.factorization_mul (by decide) (by decide),
      Finsupp.coe_add, Pi.add_apply, (by decide : Nat.Prime 7).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  rw [hv7]

/-- Explicit counterexample $N = 58 = \mathrm{hanFamilyTwo}(0, 1, 6)$ to the unamended second
conjectural condition ($1 \not\equiv 11 \pmod{35}$ yet $a_3(58) = 2 \neq 0$). -/
theorem han_conjecture_part_two_counterexample_58 :
    hanFamilyTwo 0 1 6 = 58 ∧
      ¬ ((1 : ℤ) ≡ 2 * (6 : ℤ) - 1 [ZMOD (6 * (6 : ℤ) - 1)]) ∧
      threeCoreCount 58 = 2 ∧ threeCoreCount 58 ≠ 0 :=
  ⟨by decide, by rw [Int.modEq_iff_dvd]; decide, threeCoreCount_fiftyEight,
    by rw [threeCoreCount_fiftyEight]; decide⟩

/-- Existential witness that the unamended second condition does not imply $a_3(N) = 0$. -/
theorem exists_han_conjecture_part_two_counterexample :
    ∃ N n m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧
      ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (6 * (k : ℤ) - 1)]) ∧
      N = hanFamilyTwo n m k ∧ threeCoreCount N = 2 ∧ threeCoreCount N ≠ 0 :=
  ⟨58, 0, 1, 6, le_rfl, by decide, han_conjecture_part_two_counterexample_58.2.1, rfl,
    threeCoreCount_fiftyEight, han_conjecture_part_two_counterexample_58.2.2.2⟩

/-- At $N = 208$ ($3 \cdot 208 + 1 = 625 = 5^4$), there is $1$ $3$-core partition (corresponding
to $(0, 8) \in \mathcal{C}_{208}$). -/
theorem threeCoreCount_twoHundredEight : threeCoreCount 208 = 1 := by
  have hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * 208 + 1)) :=
    (exists_eisensteinNorm_eq_three_mul_add_one_iff 208).mp
      ⟨⟨25, 0⟩, by rw [eisensteinNorm_mk]; norm_num⟩
  have hpf : primeFactorsModOne (3 * 208 + 1) = ∅ := by
    have hp5 : Nat.Prime 5 := by decide
    ext p; simp only [mem_primeFactorsModOne_iff, notMem_empty, iff_false]
    rintro ⟨hp, hd, _, hp3⟩
    rw [show 3 * 208 + 1 = 5 ^ 4 by norm_num] at hd
    have := ((Nat.dvd_prime hp5).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one; omega
  rw [threeCoreCount_eq_prod_of_even hEven, hpf, Finset.prod_empty]

/-- Counterexample $N = 208 = \mathrm{hanFamilyTwo}(0, 1, 21)$ ($6 \cdot 21 - 1 = 125 = 5^3$)
showing that requiring odd $\Pi_2$-valuations on prime divisors of $6k - 1$ while keeping the
composite modulus $m \not\equiv 2k - 1 \pmod{6k - 1}$ allows $a_3(208) = 1 \neq 0$. -/
theorem erratum_han_part_two_unedited_208 :
    hanFamilyTwo 0 1 21 = 208 ∧
      ¬ ((1 : ℤ) ≡ 2 * (21 : ℤ) - 1 [ZMOD (6 * (21 : ℤ) - 1)]) ∧
      (∀ p : primesModThreeTwo, p.1 ∣ 6 * 21 - 1 → Odd (padicValNat p.1 (6 * 21 - 1))) ∧
      (0, 8) ∈ charVecSet 208 ∧
      threeCoreCount 208 = 1 ∧ threeCoreCount 208 ≠ 0 := by
  refine ⟨by decide, by rw [Int.modEq_iff_dvd]; decide, fun p hp ↦ ?_,
    by rw [mem_charVecSet_iff]; norm_num, threeCoreCount_twoHundredEight,
    by rw [threeCoreCount_twoHundredEight]; decide⟩
  obtain ⟨hp_prime, _⟩ := mem_primesModThreeTwo_iff.mp p.2
  have hp5 : Nat.Prime 5 := by decide
  rw [show 6 * 21 - 1 = 5 ^ 3 by norm_num] at hp ⊢
  have heq : p.1 = 5 :=
    ((Nat.dvd_prime hp5).mp (hp_prime.dvd_of_dvd_pow hp)).resolve_left hp_prime.ne_one
  rw [heq, Nat.padicValNat_def, ← Nat.factorization_def _ hp5, Nat.factorization_pow_self hp5]
  exact ⟨1, rfl⟩

/-- Existential form of `erratum_han_part_two_unedited_208`. -/
theorem exists_erratum_han_part_two_unedited :
    ∃ N n m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧
      ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (6 * (k : ℤ) - 1)]) ∧
      (∀ p : primesModThreeTwo, p.1 ∣ 6 * k - 1 → Odd (padicValNat p.1 (6 * k - 1))) ∧
      N = hanFamilyTwo n m k ∧ threeCoreCount N = 1 ∧ threeCoreCount N ≠ 0 :=
  ⟨208, 0, 1, 21, le_rfl, by decide, erratum_han_part_two_unedited_208.2.1,
    erratum_han_part_two_unedited_208.2.2.1, rfl, threeCoreCount_twoHundredEight,
    erratum_han_part_two_unedited_208.2.2.2.2.2⟩

/-- For any divisor $p$ of $6k - 1$ ($k \ge 1$), $p$ divides the cofactor $3n(6k - 1) + 3m + 2$
if and only if $m \equiv 2k - 1 \pmod p$. -/
theorem dvd_hanFamilyTwo_cofactor_iff {p n m k : ℕ} (hk : 1 ≤ k) (hp : p ∣ 6 * k - 1) :
    p ∣ 3 * n * (6 * k - 1) + 3 * m + 2 ↔ (m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p : ℤ)] := by
  rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ 6 * (k : ℤ) - 1 := by
    have h6 := one_le_six_mul hk; exact_mod_cast hp
  have hpush : ((3 * n * (6 * k - 1) + 3 * m + 2 : ℕ) : ℤ) =
      3 * (n : ℤ) * (6 * (k : ℤ) - 1) + 3 * (m : ℤ) + 2 := by
    push_cast [one_le_six_mul hk]; ring
  rw [hpush]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨c * (6 * (k : ℤ) * n + m + 1) - 2 * k * d, ?_⟩
    linear_combination (6 * (k : ℤ) * n + m + 1) * hc - 2 * (k : ℤ) * hd
  · rintro ⟨d, hd⟩
    refine ⟨c * (3 * (n : ℤ) + 1) - 3 * d, ?_⟩
    linear_combination (3 * (n : ℤ) + 1) * hc - 3 * hd

/-- Under $\nu_p(6k - 1)$ odd and $m \not\equiv 2k - 1 \pmod p$, $p$ does not divide the cofactor
$3n(6k - 1) + 3m + 2$. -/
theorem not_dvd_hanFamilyTwo_cofactor {n m k : ℕ} (hk : 1 ≤ k) {p : primesModThreeTwo}
    (hodd : Odd (padicValNat p.1 (6 * k - 1)))
    (hmod : ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p.1 : ℤ)])) :
    ¬ p.1 ∣ 3 * n * (6 * k - 1) + 3 * m + 2 := by
  obtain ⟨hp_prime, _⟩ := mem_primesModThreeTwo_iff.mp p.2
  have hdvd : p.1 ∣ 6 * k - 1 := by
    by_contra hnd
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp_prime,
      Nat.factorization_eq_zero_of_not_dvd hnd] at hodd
    exact Nat.not_odd_zero hodd
  exact mt (dvd_hanFamilyTwo_cofactor_iff hk hdvd).mp hmod

/-- Under $\nu_p(6k - 1)$ odd and $m \not\equiv 2k - 1 \pmod p$, $\nu_p(3N + 1)$ is odd for
$N = \mathrm{hanFamilyTwo}(n, m, k)$. -/
theorem odd_padicValNat_three_mul_hanFamilyTwo_add_one {n m k : ℕ} (hk : 1 ≤ k)
    {p : primesModThreeTwo} (hodd : Odd (padicValNat p.1 (6 * k - 1)))
    (hmod : ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p.1 : ℤ)])) :
    Odd (padicValNat p.1 (3 * hanFamilyTwo n m k + 1)) := by
  obtain ⟨hp_prime, _⟩ := mem_primesModThreeTwo_iff.mp p.2
  have hnd := not_dvd_hanFamilyTwo_cofactor (n := n) hk hodd hmod
  have h6 : 6 * k - 1 ≠ 0 := by omega
  rw [three_mul_hanFamilyTwo_add_one hk, Nat.padicValNat_def, ← Nat.factorization_def _ hp_prime,
    Nat.factorization_mul h6 (by omega), Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero, Nat.factorization_def _ hp_prime,
    ← Nat.padicValNat_def]
  exact hodd

/-- Repaired second vanishing criterion: for $k \ge 1$, if some prime $p \in \Pi_2$ has odd
$p$-adic valuation in $6k - 1$ and $m \not\equiv 2k - 1 \pmod p$, then
$a_3(\mathrm{hanFamilyTwo}(n, m, k)) = 0$. -/
theorem threeCoreCount_hanFamilyTwo_repaired {n m k : ℕ} (hk : 1 ≤ k) {p : primesModThreeTwo}
    (hodd : Odd (padicValNat p.1 (6 * k - 1)))
    (hmod : ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p.1 : ℤ)])) :
    threeCoreCount (hanFamilyTwo n m k) = 0 :=
  threeCoreCount_eq_zero_of_not_even fun hEven ↦
    (Nat.not_even_iff_odd.mpr (odd_padicValNat_three_mul_hanFamilyTwo_add_one hk hodd hmod))
      (hEven p)

/-! ### Parity of odd-valuation $\Pi_2$-primes and complete characterization of $a_3(N) = 0$ -/

/-- Finite set of primes $p \equiv 2 \pmod 3$ dividing $M$ to an odd power. -/
def oddFactorsModTwo (M : ℕ) : Finset ℕ :=
  (primeFactorsModTwo M).filter (fun p ↦ Odd (padicValNat p M))

@[simp, grind =] theorem mem_oddFactorsModTwo_iff {M p : ℕ} :
    p ∈ oddFactorsModTwo M ↔ p.Prime ∧ p ∣ M ∧ M ≠ 0 ∧ p % 3 = 2 ∧ Odd (padicValNat p M) := by
  simp [oddFactorsModTwo, mem_primeFactorsModTwo_iff, and_assoc]

private theorem pow_mod_three_eq_one_of_mod_one {p v : ℕ} (hp : p % 3 = 1) : p ^ v % 3 = 1 := by
  induction v with
  | zero => rfl
  | succ v ih => rw [pow_succ, Nat.mul_mod, ih, hp]

private theorem pow_mod_three_of_mod_two {p v : ℕ} (hp : p % 3 = 2) :
    p ^ v % 3 = if Odd v then 2 else 1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]
    rcases Nat.even_or_odd v with hv | hv
    · have hno : ¬ Odd v := Nat.not_odd_iff_even.mpr hv
      have ho : Odd (v + 1) := hv.add_one
      simp [hno, ho]
    · have hno : ¬ Odd (v + 1) := Nat.not_odd_iff_even.mpr (hv.add_odd odd_one)
      simp [hv, hno]

private theorem prod_mod_three_eq_one {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s has ih =>
    rw [prod_cons, Nat.mul_mod, hf a (mem_cons_self a s),
      ih fun x hx ↦ hf x (mem_cons.mpr (Or.inr hx))]

private theorem prod_mod_three_of_mod_two {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x % 3 = 2) : (∏ x ∈ s, f x) % 3 = if Even s.card then 1 else 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [prod_cons, card_cons, Nat.mul_mod, hf a (mem_cons_self a s),
      ih fun x hx ↦ hf x (mem_cons.mpr (Or.inr hx))]
    rcases Nat.even_or_odd s.card with hs | hs
    · have hne : ¬ Even (s.card + 1) := Nat.not_even_iff_odd.mpr hs.add_one
      simp [hs, hne]
    · have hns : ¬ Even s.card := Nat.not_even_iff_odd.mpr hs
      have he : Even (s.card + 1) := hs.add_odd odd_one
      simp [hns, he]

/-- For every $M \equiv 1 \pmod 3$, the number of primes $p \equiv 2 \pmod 3$ dividing $M$ to an
odd power is even. -/
theorem even_card_oddFactorsModTwo_of_mod_three_eq_one {M : ℕ} (hM : M % 3 = 1) :
    Even (oddFactorsModTwo M).card := by
  have hM0 : M ≠ 0 := by omega
  have h3 : ¬ 3 ∣ M := by omega
  have hunion : M.primeFactors = primeFactorsModOne M ∪ primeFactorsModTwo M := by
    ext p; simp only [Nat.mem_primeFactors, mem_union, mem_primeFactorsModOne_iff,
      mem_primeFactorsModTwo_iff]
    exact ⟨fun ⟨hp, hd, hm⟩ ↦ (prime_mem_one_or_two_of_ne_three hp fun e ↦ h3 (e ▸ hd)).imp
      (fun h1 ↦ ⟨hp, hd, hm, (mem_primesModThreeOne_iff.mp h1).2⟩)
      (fun h2 ↦ ⟨hp, hd, hm, (mem_primesModThreeTwo_iff.mp h2).2⟩),
      fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)⟩
  have hdisj : Disjoint (primeFactorsModOne M) (primeFactorsModTwo M) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega
  have hprod : M = (∏ p ∈ primeFactorsModOne M, p ^ padicValNat p M) *
      ((∏ p ∈ oddFactorsModTwo M, p ^ padicValNat p M) *
        ∏ p ∈ (primeFactorsModTwo M).filter (fun p ↦ ¬ Odd (padicValNat p M)),
          p ^ padicValNat p M) := by
    calc M = M.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hM0).symm
      _ = ∏ p ∈ M.primeFactors, p ^ padicValNat p M := by
          rw [Finsupp.prod, Nat.support_factorization]
          exact Finset.prod_congr rfl fun p hp ↦ by
            rw [Nat.padicValNat_def,
              ← Nat.factorization_def M (Nat.prime_of_mem_primeFactors hp)]
      _ = (∏ p ∈ primeFactorsModOne M, p ^ padicValNat p M) *
            ∏ p ∈ primeFactorsModTwo M, p ^ padicValNat p M := by
          rw [hunion, Finset.prod_union hdisj]
      _ = _ := by rw [oddFactorsModTwo, Finset.prod_filter_mul_prod_filter_not]
  have hm1 : (∏ p ∈ primeFactorsModOne M, p ^ padicValNat p M) % 3 = 1 :=
    prod_mod_three_eq_one _ _ fun p hp ↦
      pow_mod_three_eq_one_of_mod_one (mem_primeFactorsModOne_iff.mp hp).2.2.2
  have hm2e : (∏ p ∈ (primeFactorsModTwo M).filter (fun p ↦ ¬ Odd (padicValNat p M)),
      p ^ padicValNat p M) % 3 = 1 :=
    prod_mod_three_eq_one _ _ fun p hp ↦ by
      obtain ⟨hpM, hno⟩ := mem_filter.mp hp
      rw [pow_mod_three_of_mod_two (mem_primeFactorsModTwo_iff.mp hpM).2.2.2]; simp [hno]
  have hm2o : (∏ p ∈ oddFactorsModTwo M, p ^ padicValNat p M) % 3 =
      if Even (oddFactorsModTwo M).card then 1 else 2 :=
    prod_mod_three_of_mod_two _ _ fun p hp ↦ by
      obtain ⟨_, _, _, hp3, ho⟩ := mem_oddFactorsModTwo_iff.mp hp
      rw [pow_mod_three_of_mod_two hp3]; simp [ho]
  have hmod : M % 3 = if Even (oddFactorsModTwo M).card then 1 else 2 := by
    conv_lhs => rw [hprod]
    rw [Nat.mul_mod, hm1, one_mul, Nat.mod_mod, Nat.mul_mod, hm2o, hm2e, mul_one]
    split_ifs <;> rfl
  rw [hM] at hmod
  by_contra hne; simp [hne] at hmod

/-- If $M \equiv 1 \pmod 3$ admits at least one prime $p \in \Pi_2$ with odd valuation in $M$, then
at least two distinct primes in $\Pi_2$ divide $M$ to an odd power. -/
theorem two_le_card_oddFactorsModTwo_of_mod_three_eq_one {M : ℕ} (hM : M % 3 = 1)
    (h : ∃ p : primesModThreeTwo, Odd (padicValNat p.1 M)) :
    2 ≤ (oddFactorsModTwo M).card := by
  obtain ⟨p, ho⟩ := h
  obtain ⟨hp_prime, hp3⟩ := mem_primesModThreeTwo_iff.mp p.2
  have hdvd : p.1 ∣ M := by
    by_contra hnd
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp_prime,
      Nat.factorization_eq_zero_of_not_dvd hnd] at ho
    exact Nat.not_odd_zero ho
  have hmem : p.1 ∈ oddFactorsModTwo M :=
    mem_oddFactorsModTwo_iff.mpr ⟨hp_prime, hdvd, by omega, hp3, ho⟩
  have hpos : 1 ≤ (oddFactorsModTwo M).card := Finset.card_pos.mpr ⟨p.1, hmem⟩
  obtain ⟨t, ht⟩ := even_card_oddFactorsModTwo_of_mod_three_eq_one hM
  omega

/-- If $M \equiv 1 \pmod 3$ admits a prime in $\Pi_2$ with odd valuation in $M$, then there exists
an odd prime $p \in \Pi_2$ ($p \neq 2$) with odd valuation in $M$. -/
theorem exists_ne_two_odd_padicValNat_of_mod_three_eq_one {M : ℕ} (hM : M % 3 = 1)
    (h : ∃ p : primesModThreeTwo, Odd (padicValNat p.1 M)) :
    ∃ p : primesModThreeTwo, p.1 ≠ 2 ∧ Odd (padicValNat p.1 M) := by
  have h2 := two_le_card_oddFactorsModTwo_of_mod_three_eq_one hM h
  obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_ne (by omega : 1 < (oddFactorsModTwo M).card) 2
  obtain ⟨hqp, _, _, hq3, hqo⟩ := mem_oddFactorsModTwo_iff.mp hq
  exact ⟨⟨q, mem_primesModThreeTwo_iff.mpr ⟨hqp, hq3⟩⟩, hq2, hqo⟩

private theorem odd_pow_mod_two {p v : ℕ} (hp : p % 2 = 1) : p ^ v % 2 = 1 := by
  induction v with
  | zero => rfl
  | succ v ih => rw [pow_succ, Nat.mul_mod, ih, hp]

/-- Complete arithmetic characterization of integers $N \in \mathbb{N}$ having zero $3$-core
partitions ($a_3(N) = 0$). -/
theorem threeCoreCount_eq_zero_iff_han (N : ℕ) :
    threeCoreCount N = 0 ↔
      (∃ n m : ℕ, 1 ≤ m ∧ N = hanFamilyOne n m) ∨
        (∃ n m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧
          (∃ p : primesModThreeTwo, Odd (padicValNat p.1 (6 * k - 1)) ∧
            ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p.1 : ℤ)])) ∧
          N = hanFamilyTwo n m k) := by
  constructor
  · intro h0
    have hnotEven : ¬ ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * N + 1)) :=
      mt (threeCoreCount_ne_zero_iff N).mpr (not_not.mpr h0)
    obtain ⟨p₀, hp₀⟩ := not_forall.mp hnotEven
    have hexOdd : ∃ p : primesModThreeTwo, Odd (padicValNat p.1 (3 * N + 1)) :=
      ⟨p₀, Nat.not_even_iff_odd.mp hp₀⟩
    obtain ⟨p, hp2, hodd⟩ :=
      exists_ne_two_odd_padicValNat_of_mod_three_eq_one (by omega : (3 * N + 1) % 3 = 1) hexOdd
    obtain ⟨hp_prime, hp3⟩ := mem_primesModThreeTwo_iff.mp p.2
    have hp_ge5 : 5 ≤ p.1 := by have := hp_prime.two_le; omega
    have hp_odd : p.1 % 2 = 1 := by
      by_contra h2; have hd2 : 2 ∣ p.1 := by omega
      exact hp2 (((Nat.dvd_prime hp_prime).mp hd2).resolve_left (by decide)).symm
    set v := padicValNat p.1 (3 * N + 1)
    have hv_pos : 1 ≤ v := by obtain ⟨r, hr⟩ := hodd; omega
    have hpv_ge5 : 5 ≤ p.1 ^ v :=
      le_trans hp_ge5 (by simpa using Nat.pow_le_pow_right hp_prime.pos hv_pos)
    have hpv_mod3 : p.1 ^ v % 3 = 2 := by rw [pow_mod_three_of_mod_two hp3]; simp [hodd]
    have hpv_mod2 : p.1 ^ v % 2 = 1 := odd_pow_mod_two hp_odd
    set k := (p.1 ^ v + 1) / 6
    have hk1 : 1 ≤ k := by omega
    have hpv_eq : p.1 ^ v = 6 * k - 1 := by omega
    have hordProj : ordProj[p.1] (3 * N + 1) = 6 * k - 1 := by
      rw [Nat.factorization_def _ hp_prime, ← Nat.padicValNat_def]
      exact hpv_eq
    have hmul : (6 * k - 1) * ordCompl[p.1] (3 * N + 1) = 3 * N + 1 := by
      rw [← hordProj]; exact Nat.ordProj_mul_ordCompl_eq_self (3 * N + 1) p.1
    have hndvd_q : ¬ p.1 ∣ ordCompl[p.1] (3 * N + 1) := Nat.not_dvd_ordCompl hp_prime (by omega)
    generalize ordCompl[p.1] (3 * N + 1) = q at hmul hndvd_q
    have hq_mod3 : q % 3 = 2 := by
      have hm := congrArg (· % 3) hmul
      rw [Nat.mul_mod, show (6 * k - 1) % 3 = 2 by omega] at hm; omega
    rcases (by omega : q = 2 ∨ 5 ≤ q) with rfl | hq5
    · refine Or.inl ⟨k - 1, 1, le_rfl, ?_⟩
      have hf1 : 3 * hanFamilyOne (k - 1) 1 + 1 = (6 * k - 1) * 2 := by
        rw [three_mul_hanFamilyOne_add_one le_rfl]; omega
      omega
    · set m := (q - 2) / 3
      have hm1 : 1 ≤ m := by omega
      have hq_eq : q = 3 * m + 2 := by omega
      have hoddk : Odd (padicValNat p.1 (6 * k - 1)) := by
        rw [← hpv_eq, Nat.padicValNat_def, ← Nat.factorization_def _ hp_prime,
          Nat.factorization_pow_self hp_prime]
        exact hodd
      have hdvd_6k : p.1 ∣ 6 * k - 1 := ⟨p.1 ^ (v - 1), by
        rw [← hpv_eq]; conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']⟩
      have hnmod : ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p.1 : ℤ)]) :=
        mt (dvd_hanFamilyTwo_cofactor_iff (n := 0) hk1 hdvd_6k).mpr
          (by simpa [hq_eq] using hndvd_q)
      have hf2 : 3 * hanFamilyTwo 0 m k + 1 = 3 * N + 1 := by
        rw [three_mul_hanFamilyTwo_add_one hk1]; simpa [hq_eq] using hmul
      exact Or.inr ⟨0, m, k, hm1, hk1, ⟨p, hoddk, hnmod⟩, by omega⟩
  · rintro (⟨n, m, hm, rfl⟩ | ⟨n, m, k, -, hk, ⟨p, hodd, hmod⟩, rfl⟩)
    · exact threeCoreCount_hanFamilyOne n m hm
    · exact threeCoreCount_hanFamilyTwo_repaired hk hodd hmod

/-- Contrapositive formulation: $a_3(N) \neq 0$ if and only if $N$ belongs to neither
`hanFamilyOne` nor the repaired `hanFamilyTwo` family. -/
theorem threeCoreCount_ne_zero_iff_not_han (N : ℕ) :
    threeCoreCount N ≠ 0 ↔
      ¬ ((∃ n m : ℕ, 1 ≤ m ∧ N = hanFamilyOne n m) ∨
        (∃ n m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧
          (∃ p : primesModThreeTwo, Odd (padicValNat p.1 (6 * k - 1)) ∧
            ¬ ((m : ℤ) ≡ 2 * (k : ℤ) - 1 [ZMOD (p.1 : ℤ)])) ∧
          N = hanFamilyTwo n m k)) :=
  not_congr (threeCoreCount_eq_zero_iff_han N)

end Papers.arxiv_2101_01512

end
