module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Bouzalmat, Ahmed Sani, "A new
   characterization of prime Fermat's numbers", arXiv:2104.04875 (v1),
   https://arxiv.org/abs/2104.04875. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04875.MainTheorem

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Explicit Fermat Numbers, Non-Vacuity Witnesses, and Boundary Counterexamples

Formalizes the concrete Fermat-number evaluations and compositeness certificates from the
Introduction and Section 1 (`main.tex`, lines 140–159) of Ahmed Bouzalmat and Ahmed Sani,
*A new characterization of prime Fermat's numbers* (`arXiv:2104.04875v1`), verifies explicit
non-vacuity witnesses for all known prime Fermat numbers with $n \ge 2$ ($F_2 = 17$, $F_3 = 257$,
$F_4 = 65537$), verifies the compositeness stopping test on $F_5 = 4294967297$, and proves the
boundary counterexamples documented in `Papers/arxiv_2104_04875/README.md`
(`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2104_04875.fermatNumber_three_eq`,
  `Papers.arxiv_2104_04875.fermatNumber_four_eq`: explicit evaluations $F_3 = 257$ and
  $F_4 = 65537$.
- `Papers.arxiv_2104_04875.prime_fermatNumber_zero` .. `prime_fermatNumber_four`: primality of
  $F_0 = 3$, $F_1 = 5$, $F_2 = 17$, $F_3 = 257$, and $F_4 = 65537$.
- `Papers.arxiv_2104_04875.fermatNumber_five_eq_mul`,
  `Papers.arxiv_2104_04875.not_prime_fermatNumber_five`: Euler's factorization
  $F_5 = 641 \times 6700417$ and compositeness of $F_5$.
- `Papers.arxiv_2104_04875.unitU_pow_fermat_two_modEq`: intended-domain witness at $n = 2$
  ($F_2 = 17$) for the Frobenius congruence $u^{F_n} \equiv u \pmod{F_n}$.
- `Papers.arxiv_2104_04875.fermatNumber_two_dvd_seqA_two`,
  `Papers.arxiv_2104_04875.fermatNumber_three_dvd_seqA_five`,
  `Papers.arxiv_2104_04875.fermatNumber_four_dvd_seqA_eleven`: unique dividing indices
  $q = 2$ ($F_2 \mid A_2$), $q = 5$ ($F_3 \mid A_5$), and $q = 11$ ($F_4 \mid A_{11}$).
- `Papers.arxiv_2104_04875.forall_not_fermatNumber_five_dvd_seqA`,
  `Papers.arxiv_2104_04875.fermat_not_prime_witness_five`: verification that $F_5$ divides no
  $A_q$ for $1 < q < 32$ and the combined non-vacuity witness for
  `fermat_not_prime_of_forall_not_dvd_seqA` at $n = 5$.
- `Papers.arxiv_2104_04875.infinitely_many_primes_of_infinite_fermat_primes`,
  `Papers.arxiv_2104_04875.infinite_prime_of_infinite_fermat_primes`: derivation of infinitely
  many prime divisors of $(A_q)_{q > 1}$ and infinitely many primes from infinitely many Fermat
  primes (`main.tex:277`).
- `Papers.arxiv_2104_04875.not_unitU_pow_fermat_zero_modEq`,
  `Papers.arxiv_2104_04875.not_unitU_pow_fermat_one_modEq`,
  `Papers.arxiv_2104_04875.not_forall_fermat_prime_unitU_pow_modEq`: boundary counterexamples
  at $n = 0$ and $n = 1$ and universal negation for `` (`main.tex:189–192`).
- `Papers.arxiv_2104_04875.fermatNumber_zero_dvd_seqA_one`,
  `Papers.arxiv_2104_04875.not_exists_dvd_seqA_fermat_zero`,
  `Papers.arxiv_2104_04875.not_exists_dvd_seqA_bounds_fermat_zero`,
  `Papers.arxiv_2104_04875.forall_not_fermatNumber_one_dvd_seqA`,
  `Papers.arxiv_2104_04875.not_exists_dvd_seqA_fermat_one`,
  `Papers.arxiv_2104_04875.not_exists_dvd_seqA_bounds_fermat_one`,
  `Papers.arxiv_2104_04875.not_forall_fermat_prime_exists_dvd_seqA`,
  `Papers.arxiv_2104_04875.not_forall_fermat_prime_exists_dvd_seqA_bounds`: boundary witnesses,
  counterexamples at $n = 0$ and $n = 1$, and universal negations for ``
  (`main.tex:209–216`) and `main.tex:266–271`.
- `Papers.arxiv_2104_04875.not_exists_int_mul_of_zsqrtdModEq`,
  `Papers.arxiv_2104_04875.not_forall_zsqrtdModEq_iff_exists_int_mul`: counterexample and
  universal negation showing that scalar-integer divisibility $\exists k \in \mathbb{Z},\,
  x - y = k p$ (`main.tex:180`) is strictly stronger than coordinatewise congruence modulo $p$
  (`main.tex:185`).

## Source correspondence

- `main.tex:140–145, 156–158`: `fermatNumber_three_eq`, `fermatNumber_four_eq`,
  `prime_fermatNumber_zero`, `prime_fermatNumber_one`, `prime_fermatNumber_two`,
  `prime_fermatNumber_three`, `prime_fermatNumber_four`, `fermatNumber_five_eq_mul`,
  `not_prime_fermatNumber_five`.
- `main.tex:180–185`: `not_exists_int_mul_of_zsqrtdModEq`,
  `not_forall_zsqrtdModEq_iff_exists_int_mul`.
- `main.tex:189–204` (``): `unitU_pow_fermat_two_modEq`,
  `not_unitU_pow_fermat_zero_modEq`, `not_unitU_pow_fermat_one_modEq`,
  `not_forall_fermat_prime_unitU_pow_modEq`.
- `main.tex:209–218, 266–271`: `fermatNumber_two_dvd_seqA_two`,
  `fermatNumber_three_dvd_seqA_five`, `fermatNumber_four_dvd_seqA_eleven`,
  `forall_not_fermatNumber_five_dvd_seqA`, `fermat_not_prime_witness_five`,
  `fermatNumber_zero_dvd_seqA_one`, `not_exists_dvd_seqA_fermat_zero`,
  `not_exists_dvd_seqA_bounds_fermat_zero`, `forall_not_fermatNumber_one_dvd_seqA`,
  `not_exists_dvd_seqA_fermat_one`, `not_exists_dvd_seqA_bounds_fermat_one`,
  `not_forall_fermat_prime_exists_dvd_seqA`, `not_forall_fermat_prime_exists_dvd_seqA_bounds`.
- `main.tex:277`: `infinitely_many_primes_of_infinite_fermat_primes`,
  `infinite_prime_of_infinite_fermat_primes`.

## Formalization notes

Provides compiling Lean counterexamples and universal negations for the boundary discrepancies at
$n = 0$ and $n = 1$ and the scalar-vs-ring congruence typo on `main.tex:180`; see
`Papers/arxiv_2104_04875/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_04875

/-! ### Explicit Fermat Numbers $F_0, \dots, F_5$ -/

/-- The zeroth Fermat number $F_0 = 3$ is prime. -/
theorem prime_fermatNumber_zero : (Nat.fermatNumber 0).Prime := by
  rw [Nat.fermatNumber_zero]
  norm_num

/-- The first Fermat number $F_1 = 5$ is prime. -/
theorem prime_fermatNumber_one : (Nat.fermatNumber 1).Prime := by
  rw [Nat.fermatNumber_one]
  norm_num

/-- The second Fermat number $F_2 = 17$ is prime. -/
theorem prime_fermatNumber_two : (Nat.fermatNumber 2).Prime := by
  rw [Nat.fermatNumber_two]
  norm_num

/-- Explicit evaluation $F_3 = 2^{2^3} + 1 = 257$. -/
theorem fermatNumber_three_eq : Nat.fermatNumber 3 = 257 := by
  norm_num [Nat.fermatNumber]

/-- The third Fermat number $F_3 = 257$ is prime. -/
theorem prime_fermatNumber_three : (Nat.fermatNumber 3).Prime := by
  rw [fermatNumber_three_eq]
  norm_num

/-- Explicit evaluation $F_4 = 2^{2^4} + 1 = 65537$. -/
theorem fermatNumber_four_eq : Nat.fermatNumber 4 = 65537 := by
  norm_num [Nat.fermatNumber]

/-- The fourth Fermat number $F_4 = 65537$ is prime. -/
theorem prime_fermatNumber_four : (Nat.fermatNumber 4).Prime := by
  rw [fermatNumber_four_eq]
  norm_num

/-- Euler's factorization $F_5 = 641 \times 6700417$. -/
theorem fermatNumber_five_eq_mul : Nat.fermatNumber 5 = 641 * 6700417 := by
  norm_num [Nat.fermatNumber]

/-- The fifth Fermat number $F_5 = 2^{2^5} + 1$ is composite. -/
theorem not_prime_fermatNumber_five : ¬ (Nat.fermatNumber 5).Prime := by
  rw [fermatNumber_five_eq_mul]
  norm_num

/-! ### Intended-Domain Witnesses for Prime Fermat Numbers ($n = 2, 3, 4$) and Composite $F_5$ -/

/-- Intended-domain witness at $n = 2$ ($F_2 = 17$) for the Frobenius congruence
$u^{F_n} \equiv u \pmod{F_n}$. -/
theorem unitU_pow_fermat_two_modEq :
    2 ≤ 2 ∧ (Nat.fermatNumber 2).Prime ∧
      ZsqrtdModEq (Nat.fermatNumber 2 : ℤ) (unitU ^ Nat.fermatNumber 2) unitU :=
  ⟨le_rfl, prime_fermatNumber_two, unitU_pow_fermat_modEq le_rfl prime_fermatNumber_two⟩

private lemma seqA_mod_succ {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    seqA (n + 1) % m = ((seqA n % m) ^ 2 - 2) % m := by
  rw [seqA_succ hn]
  have h : ((seqA n) ^ 2 - 2) ≡ ((seqA n % m) ^ 2 - 2) [ZMOD m] :=
    (((Int.mod_modEq (seqA n) m).symm).pow 2).sub_right 2
  exact h

/-- For $n = 2$ ($F_2 = 17$), the unique index in $2 \le q < 4$ with $F_2 \mid A_q$ is $q = 2$
($A_2 = 34 = 2 \cdot 17$). -/
theorem fermatNumber_two_dvd_seqA_two :
    (2 ≤ 2 ∧ 2 < 2 ^ 2 ∧ (Nat.fermatNumber 2 : ℤ) ∣ seqA 2) ∧
      ∀ q : ℕ, 1 ≤ q → (Nat.fermatNumber 2 : ℤ) ∣ seqA q → q = 2 := by
  have hdvd : (Nat.fermatNumber 2 : ℤ) ∣ seqA 2 := by
    rw [Nat.fermatNumber_two, seqA_two]
    norm_num
  exact ⟨⟨le_rfl, by norm_num, hdvd⟩, fun q hq h ↦ eq_of_fermatNumber_dvd_seqA hq (by omega) h hdvd⟩

/-- For $n = 3$ ($F_3 = 257$), the unique index in $3 \le q < 8$ with $F_3 \mid A_q$ is $q = 5$. -/
theorem fermatNumber_three_dvd_seqA_five :
    (3 ≤ 5 ∧ 5 < 2 ^ 3 ∧ (Nat.fermatNumber 3 : ℤ) ∣ seqA 5) ∧
      ∀ q : ℕ, 1 ≤ q → (Nat.fermatNumber 3 : ℤ) ∣ seqA q → q = 5 := by
  have hF3 : (Nat.fermatNumber 3 : ℤ) = 257 := by norm_num [Nat.fermatNumber]
  have hdvd : (Nat.fermatNumber 3 : ℤ) ∣ seqA 5 := by
    rw [hF3]
    refine Int.dvd_of_emod_eq_zero ?_
    have h1 : seqA 1 % 257 = 6 := by simp
    have h2 : seqA 2 % 257 = 34 := by rw [seqA_mod_succ (by omega), h1]; norm_num
    have h3 : seqA 3 % 257 = 126 := by rw [seqA_mod_succ (by omega), h2]; norm_num
    have h4 : seqA 4 % 257 = 197 := by rw [seqA_mod_succ (by omega), h3]; norm_num
    have h5 : seqA 5 % 257 = 0 := by rw [seqA_mod_succ (by omega), h4]; norm_num
    exact h5
  exact ⟨⟨by omega, by norm_num, hdvd⟩,
    fun q hq h ↦ eq_of_fermatNumber_dvd_seqA hq (by omega) h hdvd⟩

/-- For $n = 4$ ($F_4 = 65537$), the unique index in $4 \le q < 16$ with $F_4 \mid A_q$ is
$q = 11$. -/
theorem fermatNumber_four_dvd_seqA_eleven :
    (4 ≤ 11 ∧ 11 < 2 ^ 4 ∧ (Nat.fermatNumber 4 : ℤ) ∣ seqA 11) ∧
      ∀ q : ℕ, 1 ≤ q → (Nat.fermatNumber 4 : ℤ) ∣ seqA q → q = 11 := by
  have hF4 : (Nat.fermatNumber 4 : ℤ) = 65537 := by norm_num [Nat.fermatNumber]
  have hdvd : (Nat.fermatNumber 4 : ℤ) ∣ seqA 11 := by
    rw [hF4]
    refine Int.dvd_of_emod_eq_zero ?_
    have h1 : seqA 1 % 65537 = 6 := by simp
    have h2 : seqA 2 % 65537 = 34 := by rw [seqA_mod_succ (by omega), h1]; norm_num
    have h3 : seqA 3 % 65537 = 1154 := by rw [seqA_mod_succ (by omega), h2]; norm_num
    have h4 : seqA 4 % 65537 = 20974 := by rw [seqA_mod_succ (by omega), h3]; norm_num
    have h5 : seqA 5 % 65537 = 24330 := by rw [seqA_mod_succ (by omega), h4]; norm_num
    have h6 : seqA 6 % 65537 = 18714 := by rw [seqA_mod_succ (by omega), h5]; norm_num
    have h7 : seqA 7 % 65537 = 49603 := by rw [seqA_mod_succ (by omega), h6]; norm_num
    have h8 : seqA 8 % 65537 = 2016 := by rw [seqA_mod_succ (by omega), h7]; norm_num
    have h9 : seqA 9 % 65537 = 960 := by rw [seqA_mod_succ (by omega), h8]; norm_num
    have h10 : seqA 10 % 65537 = 4080 := by rw [seqA_mod_succ (by omega), h9]; norm_num
    have h11 : seqA 11 % 65537 = 0 := by rw [seqA_mod_succ (by omega), h10]; norm_num
    exact h11
  exact ⟨⟨by omega, by norm_num, hdvd⟩,
    fun q hq h ↦ eq_of_fermatNumber_dvd_seqA hq (by omega) h hdvd⟩

private lemma seqA_mod_641_period {k : ℕ} :
    seqA (k + 1) % 641 ∈ ({6, 34, 513, 357, 529, 363, 362, 278} : Set ℤ) := by
  have h1 : seqA 1 % 641 = 6 := by simp
  have h2 : seqA 2 % 641 = 34 := by rw [seqA_mod_succ (by omega), h1]; norm_num
  have h3 : seqA 3 % 641 = 513 := by rw [seqA_mod_succ (by omega), h2]; norm_num
  have h4 : seqA 4 % 641 = 357 := by rw [seqA_mod_succ (by omega), h3]; norm_num
  have h5 : seqA 5 % 641 = 529 := by rw [seqA_mod_succ (by omega), h4]; norm_num
  have h6 : seqA 6 % 641 = 363 := by rw [seqA_mod_succ (by omega), h5]; norm_num
  have h7 : seqA 7 % 641 = 362 := by rw [seqA_mod_succ (by omega), h6]; norm_num
  have htail : ∀ j : ℕ, seqA (7 + j) % 641 = 362 ∨ seqA (7 + j) % 641 = 278 := by
    intro j
    induction j with
    | zero => exact Or.inl h7
    | succ j ih =>
      rw [show 7 + (j + 1) = (7 + j) + 1 from by omega, seqA_mod_succ (by omega)]
      rcases ih with h | h
      · right; rw [h]; norm_num
      · left; rw [h]; norm_num
  by_cases hlt : k < 6
  · interval_cases k
    · simp
    · change seqA 2 % 641 ∈ _; rw [h2]; simp
    · change seqA 3 % 641 ∈ _; rw [h3]; simp
    · change seqA 4 % 641 ∈ _; rw [h4]; simp
    · change seqA 5 % 641 ∈ _; rw [h5]; simp
    · change seqA 6 % 641 ∈ _; rw [h6]; simp
  · have hge : 7 ≤ k + 1 := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
    rw [hj]
    rcases htail j with h | h <;> rw [h] <;> simp

/-- For $n = 5$, $F_5$ divides no term $A_q$ with $q \ge 1$ (in particular for $1 < q < 2^5 = 32$),
witnessing the hypothesis of `fermat_not_prime_of_forall_not_dvd_seqA`. -/
theorem forall_not_fermatNumber_five_dvd_seqA {q : ℕ} (hq : 1 ≤ q) :
    ¬ ((Nat.fermatNumber 5 : ℤ) ∣ seqA q) := by
  intro hdvd
  have h641 : (641 : ℤ) ∣ (Nat.fermatNumber 5 : ℤ) := by
    rw [fermatNumber_five_eq_mul]
    exact ⟨6700417, by norm_num⟩
  have hd641 : (641 : ℤ) ∣ seqA q := dvd_trans h641 hdvd
  have hmod0 : seqA q % 641 = 0 := Int.emod_eq_zero_of_dvd hd641
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hmem := seqA_mod_641_period (k := k)
  rw [hmod0] at hmem
  norm_num at hmem

/-- Joint non-vacuity witness at $n = 5$ for the compositeness criterion
`fermat_not_prime_of_forall_not_dvd_seqA`: $2 \le 5$, $F_5$ divides no term $A_q$ for
$1 < q < 2^5$, and $F_5$ is composite. -/
theorem fermat_not_prime_witness_five :
    2 ≤ 5 ∧ (∀ q : ℕ, 1 < q → q < 2 ^ 5 → ¬ (Nat.fermatNumber 5 : ℤ) ∣ seqA q) ∧
      ¬ (Nat.fermatNumber 5).Prime := by
  have hndvd : ∀ q : ℕ, 1 < q → q < 2 ^ 5 → ¬ (Nat.fermatNumber 5 : ℤ) ∣ seqA q :=
    fun q hq1 _ ↦ forall_not_fermatNumber_five_dvd_seqA (by omega)
  exact ⟨by omega, hndvd, fermat_not_prime_of_forall_not_dvd_seqA (by omega) hndvd⟩

/-! ### Infinitely Many Primes from Fermat Primes via $(A_n)$ -/

/-- If infinitely many Fermat numbers $F_n$ are prime, then infinitely many primes divide terms
$A_q$ ($q > 1$) of $(A_q)_{q \ge 1}$. -/
theorem infinitely_many_primes_of_infinite_fermat_primes
    (hinf : {n : ℕ | (Nat.fermatNumber n).Prime}.Infinite) :
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, 1 < q ∧ (p : ℤ) ∣ seqA q}.Infinite := by
  have hinf2 : {n : ℕ | 2 ≤ n ∧ (Nat.fermatNumber n).Prime}.Infinite := by
    refine (hinf.sdiff (Set.finite_lt_nat 2)).mono ?_
    intro n hn
    have hge : ¬ n < 2 := hn.2
    exact ⟨by omega, hn.1⟩
  have hinj : Set.InjOn Nat.fermatNumber {n : ℕ | 2 ≤ n ∧ (Nat.fermatNumber n).Prime} :=
    fun _ _ _ _ h ↦ Nat.fermatNumber_strictMono.injective h
  refine (hinf2.image hinj).mono ?_
  rintro p ⟨n, ⟨hn2, hp⟩, rfl⟩
  obtain ⟨q, hq1, _, hdvd⟩ := fermat_prime_imp_exists_dvd_seqA hn2 hp
  exact ⟨hp, q, hq1, hdvd⟩

/-- If infinitely many Fermat numbers $F_n$ are prime, then there are infinitely many prime
numbers. -/
theorem infinite_prime_of_infinite_fermat_primes
    (hinf : {n : ℕ | (Nat.fermatNumber n).Prime}.Infinite) :
    {p : ℕ | p.Prime}.Infinite := by
  refine (infinitely_many_primes_of_infinite_fermat_primes hinf).mono ?_
  rintro p ⟨hp, _⟩
  exact hp

/-! ### Boundary Counterexamples ($n = 0$, $n = 1$, and Scalar Multiples) -/

/-- At $n = 0$, $F_0 = 3$ is prime while $u^3 = 99 + 70\sqrt{2} \not\equiv u \pmod 3$. -/
theorem not_unitU_pow_fermat_zero_modEq :
    (Nat.fermatNumber 0).Prime ∧
      ¬ ZsqrtdModEq (Nat.fermatNumber 0 : ℤ) (unitU ^ Nat.fermatNumber 0) unitU := by
  refine ⟨prime_fermatNumber_zero, ?_⟩
  rw [Nat.fermatNumber_zero, zsqrtdModEq_iff_re_im]
  intro h
  have him : (unitU ^ 3).im = 70 := by
    simp [pow_three, unitU_def]
  have hmod := h.2
  rw [him, unitU_im, Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨k, hk⟩
  omega

/-- At $n = 1$, $F_1 = 5$ is prime while $u^5 = 3363 + 2378\sqrt{2} \not\equiv u \pmod 5$. -/
theorem not_unitU_pow_fermat_one_modEq :
    (Nat.fermatNumber 1).Prime ∧
      ¬ ZsqrtdModEq (Nat.fermatNumber 1 : ℤ) (unitU ^ Nat.fermatNumber 1) unitU := by
  refine ⟨prime_fermatNumber_one, ?_⟩
  rw [Nat.fermatNumber_one, zsqrtdModEq_iff_re_im]
  intro h
  have him : (unitU ^ 5).im = 2378 := by
    have h2 : unitU ^ 2 = ⟨17, 12⟩ := by ext <;> simp [pow_two, unitU_def]
    have h4 : unitU ^ 4 = (unitU ^ 2) ^ 2 := by ring
    have h5 : unitU ^ 5 = unitU ^ 4 * unitU := by ring
    rw [h5, h4, h2, unitU_def]
    simp [pow_two]
  have hmod := h.2
  rw [him, unitU_im, Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨k, hk⟩
  omega

/-- At $n = 0$ ($F_0 = 3$), $F_0$ divides $A_1 = 6$, witnessing that the closed range
$1 \le q \le 2^0$ is satisfied at $n = 0$ via $q = 1$, even though the open range $1 < q < 2^0$
and the half-open range $1 \le q < 2^0$ are empty. -/
theorem fermatNumber_zero_dvd_seqA_one :
    1 ≤ 1 ∧ 1 ≤ 2 ^ 0 ∧ seqA 1 = (2 : ℤ) * (Nat.fermatNumber 0 : ℤ) := by
  simp [Nat.fermatNumber_zero]

/-- At $n = 0$, $F_0 = 3$ is prime whereas the open index range $1 < q < 2^0 = 1$ is empty. -/
theorem not_exists_dvd_seqA_fermat_zero :
    (Nat.fermatNumber 0).Prime ∧
      ¬ ∃ q : ℕ, 1 < q ∧ q < 2 ^ 0 ∧ (Nat.fermatNumber 0 : ℤ) ∣ seqA q := by
  refine ⟨prime_fermatNumber_zero, ?_⟩
  rintro ⟨q, hq1, hq2, _⟩
  omega

/-- At $n = 0$, $F_0 = 3$ is prime, yet there is no index $q \ge 1$ with $0 \le q < 2^0$ and
$F_0 \mid A_q$. -/
theorem not_exists_dvd_seqA_bounds_fermat_zero :
    (Nat.fermatNumber 0).Prime ∧
      ¬ ∃ q : ℕ, 1 ≤ q ∧ 0 ≤ q ∧ q < 2 ^ 0 ∧ (Nat.fermatNumber 0 : ℤ) ∣ seqA q := by
  refine ⟨prime_fermatNumber_zero, ?_⟩
  rintro ⟨q, hq1, _, hq2, _⟩
  omega

/-- For $n = 1$ ($F_1 = 5$), $A_1 \equiv 1 \pmod 5$ and $A_q \equiv 4 \pmod 5$ for every $q \ge 2$;
hence $F_1 = 5$ never divides $A_q$ for any $q \ge 1$. -/
theorem forall_not_fermatNumber_one_dvd_seqA {q : ℕ} (hq : 1 ≤ q) :
    ¬ ((Nat.fermatNumber 1 : ℤ) ∣ seqA q) := by
  rw [Nat.fermatNumber_one]
  have hmod : ∀ k : ℕ, seqA (k + 1) % 5 ∈ ({1, 4} : Set ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + 1 = (j + 1) + 1 from rfl, seqA_mod_succ (by omega)]
      rcases ih with h | h <;> rw [h] <;> simp
  intro hdvd
  have h0 : seqA q % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hm := hmod k
  rw [h0] at hm
  norm_num at hm

/-- At $n = 1$, $F_1 = 5$ is prime, yet no $q$ with $1 < q < 2^1$ (nor even $1 \le q \le 2^1$)
satisfies $F_1 \mid A_q$. -/
theorem not_exists_dvd_seqA_fermat_one :
    (Nat.fermatNumber 1).Prime ∧
      (¬ ∃ q : ℕ, 1 < q ∧ q < 2 ^ 1 ∧ (Nat.fermatNumber 1 : ℤ) ∣ seqA q) ∧
      (¬ ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ 1 ∧ (Nat.fermatNumber 1 : ℤ) ∣ seqA q) := by
  refine ⟨prime_fermatNumber_one, ?_, ?_⟩
  · rintro ⟨q, hq1, _, hdvd⟩
    exact forall_not_fermatNumber_one_dvd_seqA (by omega) hdvd
  · rintro ⟨q, hq1, _, hdvd⟩
    exact forall_not_fermatNumber_one_dvd_seqA hq1 hdvd

/-- At $n = 1$, $F_1 = 5$ is prime, yet there is no $q \in \mathbb{N}$ with $1 \le q < 2^1$ and
$F_1 \mid A_q$. -/
theorem not_exists_dvd_seqA_bounds_fermat_one :
    (Nat.fermatNumber 1).Prime ∧
      ¬ ∃ q : ℕ, 1 ≤ q ∧ q < 2 ^ 1 ∧ (Nat.fermatNumber 1 : ℤ) ∣ seqA q := by
  refine ⟨prime_fermatNumber_one, ?_⟩
  rintro ⟨q, hq1, _, hdvd⟩
  exact forall_not_fermatNumber_one_dvd_seqA hq1 hdvd

/-- For $x = 3 + 5\sqrt{2}$, $y = 3 + 2\sqrt{2}$, and $p = 3$, coordinatewise congruence modulo $3$
holds in $\mathbb{Z}[\sqrt{2}]$, whereas $x - y = 3\sqrt{2}$ is not an integer multiple $k \cdot 3$
for any $k \in \mathbb{Z}$. -/
theorem not_exists_int_mul_of_zsqrtdModEq :
    ZsqrtdModEq 3 (⟨3, 5⟩ : ℤ√2) ⟨3, 2⟩ ∧
      ¬ ∃ k : ℤ, (⟨3, 5⟩ : ℤ√2) - ⟨3, 2⟩ = (k : ℤ√2) * 3 := by
  refine ⟨?_, ?_⟩
  · rw [zsqrtdModEq_iff_re_im]
    refine ⟨Int.ModEq.refl 3, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by norm_num⟩
  · rintro ⟨k, hk⟩
    have him := congrArg Zsqrtd.im hk
    simp at him

/-- The unrestricted Frobenius congruence without $n \ge 2$ fails over all $n \in \mathbb{N}$
(witnessed at $n = 0$). -/
theorem not_forall_fermat_prime_unitU_pow_modEq :
    ¬ (∀ n : ℕ, (Nat.fermatNumber n).Prime →
      ZsqrtdModEq (Nat.fermatNumber n : ℤ) (unitU ^ Nat.fermatNumber n) unitU) := by
  intro h
  exact not_unitU_pow_fermat_zero_modEq.2 (h 0 not_unitU_pow_fermat_zero_modEq.1)

/-- The unrestricted divisibility characterization without $n \ge 2$ fails over all
$n \in \mathbb{N}$ (witnessed at $n = 0$). -/
theorem not_forall_fermat_prime_exists_dvd_seqA :
    ¬ (∀ n : ℕ, (Nat.fermatNumber n).Prime →
      ∃ q : ℕ, 1 < q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q) := by
  intro h
  exact not_exists_dvd_seqA_fermat_zero.2 (h 0 not_exists_dvd_seqA_fermat_zero.1)

/-- The unrestricted sharpened index-bound claim without $n \ge 2$ fails over all
$n \in \mathbb{N}$ (witnessed at $n = 1$). -/
theorem not_forall_fermat_prime_exists_dvd_seqA_bounds :
    ¬ (∀ n : ℕ, (Nat.fermatNumber n).Prime →
      ∃ q : ℕ, n ≤ q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q) := by
  intro h
  exact not_exists_dvd_seqA_bounds_fermat_one.2 (h 1 not_exists_dvd_seqA_bounds_fermat_one.1)

/-- Coordinatewise congruence modulo $p$ in $\mathbb{Z}[\sqrt{2}]$ is not universally equivalent
to scalar-integer divisibility $\exists k \in \mathbb{Z},\, x - y = k p$. -/
theorem not_forall_zsqrtdModEq_iff_exists_int_mul :
    ¬ (∀ (p : ℕ), p.Prime → ∀ (x y : ℤ√2),
      ZsqrtdModEq (p : ℤ) x y ↔ ∃ k : ℤ, x - y = (k : ℤ√2) * (p : ℤ√2)) := by
  intro h
  have h3 := (h 3 (by norm_num) ⟨3, 5⟩ ⟨3, 2⟩).mp not_exists_int_mul_of_zsqrtdModEq.1
  exact not_exists_int_mul_of_zsqrtdModEq.2 (by simpa using h3)

end Papers.arxiv_2104_04875
