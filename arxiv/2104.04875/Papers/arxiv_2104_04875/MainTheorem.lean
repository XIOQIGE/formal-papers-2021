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

public import Papers.arxiv_2104_04875.Preliminaries

import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Prime Fermat Numbers and Index Bounds

Formalizes Sections 2, 3, and 4 (`main.tex`, lines 206–283) of Ahmed Bouzalmat and Ahmed Sani,
*A new characterization of prime Fermat's numbers* (`arXiv:2104.04875v1`).

## Main declarations

- `Papers.arxiv_2104_04875.congruenceSet`: the index set
  $H = \{k \ge 1 \mid A_k \equiv 2 \pmod{F_n}\}$.
- `Papers.arxiv_2104_04875.seqA_two_pow_succ_modEq_two`: $A_{2^n + 1} \equiv 2 \pmod{F_n}$ for
  prime $F_n$ with $n \ge 2$.
- `Papers.arxiv_2104_04875.fermat_prime_imp_exists_dvd_seqA`: forward direction of the main
  characterization (Theorem 2.3, repaired with $n \ge 2$): if $F_n$ is prime ($n \ge 2$),
  then there exists $1 < q < 2^n$ with $F_n \mid A_q$.
- `Papers.arxiv_2104_04875.fermatLucasDivisibilityHypothesis_iff_seqA`,
  `Papers.arxiv_2104_04875.fermat_prime_iff_exists_dvd_seqA_of_conjecture`: equivalence of
  `LucasSequence.FermatLucasDivisibilityConjecture` with the `seqA` converse and the conditional
  biconditional characterization (Theorem 2.3, `main.tex:209–218`).
- `Papers.arxiv_2104_04875.exists_dvd_seqA_iff_contracted`,
  `Papers.arxiv_2104_04875.exists_dvd_seqA_iff_modEq_zero`,
  `Papers.arxiv_2104_04875.fermat_prime_imp_contracted`,
  `Papers.arxiv_2104_04875.fermat_prime_imp_modEq_zero`,
  `Papers.arxiv_2104_04875.fermat_prime_iff_contracted_of_conjecture`,
  `Papers.arxiv_2104_04875.fermat_prime_iff_modEq_zero_of_conjecture`: contracted expression
  implications and equivalences on $\{1, \dots, 2^n\}$ (`main.tex:216`).
- `Papers.arxiv_2104_04875.fermat_not_prime_of_forall_not_dvd_seqA`: contrapositive compositeness
  test (`main.tex:151, 218`).
- `Papers.arxiv_2104_04875.fermatNumber_lt_seqA_lt_fermatNumber_succ`,
  `Papers.arxiv_2104_04875.fermatNumber_le_seqA_iff`,
  `Papers.arxiv_2104_04875.sInf_fermatNumber_le_seqA`: strict interleaving
  $F_n < A_n < F_{n+1}$ and minimal-index characterization for all $n \ge 1$ (`main.tex:240–242`).
- `Papers.arxiv_2104_04875.le_of_fermatNumber_dvd_seqA`,
  `Papers.arxiv_2104_04875.lt_two_pow_of_fermatNumber_dvd_seqA`,
  `Papers.arxiv_2104_04875.bounds_of_fermatNumber_dvd_seqA`,
  `Papers.arxiv_2104_04875.bounds_of_seqA_modEq_zero`: necessary index bounds
  $n \le q < 2^n$ whenever $n \ge 2$, $q \ge 1$, and $F_n \mid A_q$ (`main.tex:239, 269`).
- `Papers.arxiv_2104_04875.fermat_prime_exists_dvd_seqA_bounds`,
  `Papers.arxiv_2104_04875.fermat_prime_existsUnique_dvd_seqA_bounds`,
  `Papers.arxiv_2104_04875.fermat_prime_exists_seqA_modEq_zero_bounds`: sharpened index bounds
  $n \le q < 2^n$ and uniqueness of $q$ (`main.tex:266–271`, repaired with $n \ge 2$).
- `Papers.arxiv_2104_04875.seqS`, `Papers.arxiv_2104_04875.seqS_succ_eq_halfLucasVTwoPow`,
  `Papers.arxiv_2104_04875.seqS_eq_halfLucasVTwoPow`,
  `Papers.arxiv_2104_04875.pairwise_coprime_seqS`,
  `Papers.arxiv_2104_04875.pairwise_coprime_seqS_of_ne`,
  `Papers.arxiv_2104_04875.natCoprime_seqS_of_ne`,
  `Papers.arxiv_2104_04875.not_dvd_seqS_of_prime_dvd`: the half sequence $S_n = A_n / 2$
  ($n \ge 1$), its identification with `LucasSequence.halfLucasVTwoPow 3`, and its pairwise
  coprimality (`main.tex:280`).

## Source correspondence

- `main.tex:209–218` (Theorem 2.3): `fermat_prime_imp_exists_dvd_seqA`,
  `fermat_prime_iff_exists_dvd_seqA_of_conjecture`, `exists_dvd_seqA_iff_contracted`,
  `exists_dvd_seqA_iff_modEq_zero`, `fermat_prime_imp_contracted`, `fermat_prime_imp_modEq_zero`,
  `fermat_prime_iff_contracted_of_conjecture`, `fermat_prime_iff_modEq_zero_of_conjecture`,
  `fermat_not_prime_of_forall_not_dvd_seqA`.
- `main.tex:219–235`: `congruenceSet`, `seqA_two_pow_succ_modEq_two`, `congruenceSet_nonempty`,
  `four_le_sInf_congruenceSet`, `sInf_congruenceSet_le`.
- `main.tex:240–262` (Proposition 3.4): `fermatNumber_lt_seqA_lt_fermatNumber_succ`,
  `fermatNumber_seqA_interleave`, `fermatNumber_le_seqA_iff`, `sInf_fermatNumber_le_seqA`.
- `main.tex:263–271` (Lemma 3.5): `fermatNumber_lt_seqA_of_dvd`, `le_of_fermatNumber_dvd_seqA`,
  `lt_two_pow_of_fermatNumber_dvd_seqA`, `bounds_of_fermatNumber_dvd_seqA`,
  `bounds_of_seqA_modEq_zero`, `eq_of_fermatNumber_dvd_seqA`,
  `fermat_prime_exists_dvd_seqA_bounds`, `fermat_prime_existsUnique_dvd_seqA_bounds`,
  `fermat_prime_exists_seqA_modEq_zero_bounds`.
- `main.tex:280`: `seqS`, `seqS_succ`, `odd_seqS`, `seqS_succ_eq_halfLucasVTwoPow`,
  `seqS_eq_halfLucasVTwoPow`, `pairwise_coprime_seqS`, `pairwise_coprime_seqS_of_ne`,
  `natCoprime_seqS_of_ne`, `not_dvd_seqS_of_prime_dvd`.

## Formalization notes

- Both Theorem 2.3 (`main.tex:209–213`) and the sharpened index-bound lemma (Lemma 3.5,
  `main.tex:266–271`) require $n \ge 2$: for $n = 0$ ($F_0 = 3$), $3 \mid A_1 = 6$ gives $q = 1$,
  which violates $1 < q < 2^0 = 1$ (and for $n = 1$, $F_1 = 5$ satisfies $A_1 \equiv 1 \pmod 5$
  and $A_q \equiv 4 \pmod 5$ for all $q \ge 2$, so $5 \nmid A_q$ for every $q \ge 1$).
- On `main.tex:233`, the proof of Theorem 2.3 checks only $m \notin \{1, 2\}$ (giving
  $m \ge 3$ and $q = m - 2 \ge 1$); `four_le_sInf_congruenceSet` also excludes $m = 3$
  ($A_3 - 2 = 1152 = 2^7 \cdot 3^2$ is coprime to $F_n$), yielding $m \ge 4$ and $q = m - 2 > 1$.
- The converse of Theorem 2.3 is stated as an equivalence on `main.tex:210` and explicitly
  noted as an open conjecture on `main.tex:218`; it is formalized via the canonical hypothesis
  `LucasSequence.FermatLucasDivisibilityConjecture`.
- Proposition 3.4 (`main.tex:240–246`) carries an explicit `1 ≤ n` hypothesis matching the
  positive-integer indexing of $(A_n)_{n \ge 1}$ (`main.tex:160`) and the proof base case $n = 1$
  (`main.tex:246`).
-/

public section

open PaperLib

namespace Papers.arxiv_2104_04875

/-! ### Minimal-Index Construction and Fermat-Prime Divisibility -/

/-- The congruence index set $H = \{k \ge 1 \mid A_k \equiv 2 \pmod{F_n}\}$. -/
def congruenceSet (n : ℕ) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ seqA k ≡ 2 [ZMOD (Nat.fermatNumber n : ℤ)]}

/-- Membership characterization for `congruenceSet`. -/
@[simp]
theorem mem_congruenceSet_iff {n k : ℕ} :
    k ∈ congruenceSet n ↔ 1 ≤ k ∧ seqA k ≡ 2 [ZMOD (Nat.fermatNumber n : ℤ)] :=
  Iff.rfl

/-- For every $n \ge 2$ such that $p = F_n$ is prime, $A_{2^n + 1} \equiv 2 \pmod p$. -/
theorem seqA_two_pow_succ_modEq_two {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    seqA (2 ^ n + 1) ≡ 2 [ZMOD (Nat.fermatNumber n : ℤ)] := by
  rw [← zsqrtdModEq_intCast_iff]
  have hclosed : ((seqA (2 ^ n + 1) : ℤ) : ℤ√2) =
      unitU ^ (2 ^ (2 ^ n)) + unitV ^ (2 ^ (2 ^ n)) :=
    seqA_succ_eq_pow_add_pow (2 ^ n)
  rw [hclosed]
  have hF : Nat.fermatNumber n = 2 ^ (2 ^ n) + 1 := by simp [Nat.fermatNumber]
  have hmul_id :
      unitU ^ (2 ^ (2 ^ n)) + unitV ^ (2 ^ (2 ^ n)) =
        unitV * unitU ^ (Nat.fermatNumber n) + unitU * unitV ^ (Nat.fermatNumber n) := by
    rw [hF, pow_succ', pow_succ']
    calc
      unitU ^ (2 ^ (2 ^ n)) + unitV ^ (2 ^ (2 ^ n))
          = (unitU * unitV) * (unitU ^ (2 ^ (2 ^ n)) + unitV ^ (2 ^ (2 ^ n))) := by
            rw [unitU_mul_unitV, one_mul]
      _ = unitV * (unitU * unitU ^ (2 ^ (2 ^ n))) +
            unitU * (unitV * unitV ^ (2 ^ (2 ^ n))) := by ring
  rw [hmul_id]
  have hu := zsqrtdModEq_mul (zsqrtdModEq_refl (Nat.fermatNumber n : ℤ) unitV)
    (unitU_pow_fermat_modEq hn hp)
  have hv := zsqrtdModEq_mul (zsqrtdModEq_refl (Nat.fermatNumber n : ℤ) unitU)
    (unitV_pow_fermat_modEq hn hp)
  refine zsqrtdModEq_trans (zsqrtdModEq_add hu hv) ?_
  have htwo : unitV * unitU + unitU * unitV = ((2 : ℤ) : ℤ√2) := by
    rw [unitV_mul_unitU, unitU_mul_unitV]
    norm_num
  rw [htwo]
  exact zsqrtdModEq_refl _ _

/-- The index $2^n + 1$ belongs to `congruenceSet n` whenever $n \ge 2$ and $F_n$ is prime. -/
theorem two_pow_succ_mem_congruenceSet {n : ℕ} (hn : 2 ≤ n)
    (hp : (Nat.fermatNumber n).Prime) :
    2 ^ n + 1 ∈ congruenceSet n :=
  ⟨Nat.le_add_left 1 _, seqA_two_pow_succ_modEq_two hn hp⟩

/-- Nonemptiness of `congruenceSet n` when $n \ge 2$ and $F_n$ is prime. -/
theorem congruenceSet_nonempty {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    (congruenceSet n).Nonempty :=
  ⟨2 ^ n + 1, two_pow_succ_mem_congruenceSet hn hp⟩

/-- Upper bound $\inf H \le 2^n + 1$ when $n \ge 2$ and $F_n$ is prime. -/
theorem sInf_congruenceSet_le {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    sInf (congruenceSet n) ≤ 2 ^ n + 1 :=
  Nat.sInf_le (two_pow_succ_mem_congruenceSet hn hp)

private lemma fermatNumber_mod_three {n : ℕ} (hn : 1 ≤ n) : Nat.fermatNumber n % 3 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpow : 2 ^ (2 ^ (m + 1)) ≡ 1 [MOD 3] := by
    rw [pow_succ', pow_mul]
    have h4 : (2 ^ 2) ≡ 1 [MOD 3] := by decide
    simpa using h4.pow (2 ^ m)
  have hF : Nat.fermatNumber (m + 1) = 2 ^ (2 ^ (m + 1)) + 1 := by simp [Nat.fermatNumber]
  rw [hF]
  have hsum := hpow.add_right 1
  change (2 ^ (2 ^ (m + 1)) + 1) % 3 = (1 + 1) % 3 at hsum
  simpa using hsum

private lemma not_fermatNumber_dvd_1152 {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((Nat.fermatNumber n : ℤ) ∣ 1152) := by
  intro hdvd
  have hnat : Nat.fermatNumber n ∣ 1152 := Int.ofNat_dvd.mp hdvd
  have hodd : Odd (Nat.fermatNumber n) := Nat.odd_fermatNumber n
  have hmod3 : Nat.fermatNumber n % 3 = 2 := fermatNumber_mod_three hn
  have hgt : 2 < Nat.fermatNumber n := Nat.two_lt_fermatNumber n
  have hcop2 : Nat.Coprime (Nat.fermatNumber n) 2 := hodd.coprime_two_right
  have hcop3 : Nat.Coprime (Nat.fermatNumber n) 3 := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_)
    intro hd3
    have h0 : Nat.fermatNumber n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3
    omega
  have hcop : Nat.Coprime (Nat.fermatNumber n) 1152 := by
    have h1152 : (1152 : ℕ) = 2 ^ 7 * 3 ^ 2 := by norm_num
    rw [h1152]
    exact Nat.Coprime.mul_right (hcop2.pow_right 7) (hcop3.pow_right 2)
  have hd1 : Nat.fermatNumber n ∣ 1 := by
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl _) hnat
  have heq1 : Nat.fermatNumber n = 1 := Nat.eq_one_of_dvd_one hd1
  omega

/-- The minimal index $m = \min H$ satisfies $m \ge 4$ (in particular $m \notin \{1, 2, 3\}$). -/
theorem four_le_sInf_congruenceSet {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    4 ≤ sInf (congruenceSet n) := by
  have hmem : sInf (congruenceSet n) ∈ congruenceSet n :=
    Nat.sInf_mem (congruenceSet_nonempty hn hp)
  rcases hmem with ⟨h1, hmod⟩
  rw [Int.modEq_iff_dvd] at hmod
  have hodd : Odd (Nat.fermatNumber n) := Nat.odd_fermatNumber n
  by_contra hlt
  push Not at hlt
  interval_cases hm : sInf (congruenceSet n)
  · rw [seqA_one] at hmod
    have hsub : (2 : ℤ) - 6 = -((2 ^ 2 : ℕ) : ℤ) := by norm_num
    rw [hsub] at hmod
    have hd_nat := Int.ofNat_dvd.mp (dvd_neg.mp hmod)
    have hcop := hodd.coprime_two_right.pow_right 2
    have heq1 := Nat.eq_one_of_dvd_one
      (by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl _) hd_nat)
    have hgt := Nat.two_lt_fermatNumber n
    omega
  · rw [seqA_two] at hmod
    have hsub : (2 : ℤ) - 34 = -((2 ^ 5 : ℕ) : ℤ) := by norm_num
    rw [hsub] at hmod
    have hd_nat := Int.ofNat_dvd.mp (dvd_neg.mp hmod)
    have hcop := hodd.coprime_two_right.pow_right 5
    have heq1 := Nat.eq_one_of_dvd_one
      (by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl _) hd_nat)
    have hgt := Nat.two_lt_fermatNumber n
    omega
  · rw [seqA_three] at hmod
    have hsub : (2 : ℤ) - 1154 = -1152 := by norm_num
    rw [hsub] at hmod
    exact not_fermatNumber_dvd_1152 (by omega) (dvd_neg.mp hmod)

/-- If $n \ge 2$ and the $n$-th Fermat number $F_n$ is prime, then there exists an index
$1 < q < 2^n$ such that $F_n \mid A_q$. -/
theorem fermat_prime_imp_exists_dvd_seqA {n : ℕ} (hn : 2 ≤ n)
    (hp : (Nat.fermatNumber n).Prime) :
    ∃ q : ℕ, 1 < q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q := by
  set m := sInf (congruenceSet n)
  have hm_mem : m ∈ congruenceSet n := Nat.sInf_mem (congruenceSet_nonempty hn hp)
  have hm_ge4 : 4 ≤ m := four_le_sInf_congruenceSet hn hp
  have hm_le : m ≤ 2 ^ n + 1 := sInf_congruenceSet_le hn hp
  set q := m - 2
  have hq_gt1 : 1 < q := by omega
  have hq_lt : q < 2 ^ n := by omega
  have hm_eq : m = q + 2 := by omega
  have hq1_eq : m - 1 = q + 1 := by omega
  have hp_int : Prime (Nat.fermatNumber n : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmod_m : (Nat.fermatNumber n : ℤ) ∣ (seqA (q + 2) - 2) := by
    have h := hm_mem.2
    rw [hm_eq, Int.modEq_iff_dvd] at h
    exact dvd_sub_comm.mp h
  have hfac : seqA (q + 2) - 2 = (seqA (q + 1) - 2) * (seqA (q + 1) + 2) := by
    rw [seqA_succ_succ]
    ring
  rw [hfac] at hmod_m
  have hor := hp_int.dvd_or_dvd hmod_m
  have hnot_sub : ¬ ((Nat.fermatNumber n : ℤ) ∣ (seqA (q + 1) - 2)) := by
    intro hd
    have hq1_mem : q + 1 ∈ congruenceSet n := by
      refine ⟨by omega, ?_⟩
      rw [Int.modEq_iff_dvd]
      exact dvd_sub_comm.mp hd
    have hle_min : m ≤ q + 1 := Nat.sInf_le hq1_mem
    omega
  have hadd2 : (Nat.fermatNumber n : ℤ) ∣ (seqA (q + 1) + 2) :=
    hor.resolve_left hnot_sub
  have hsq : seqA (q + 1) + 2 = (seqA q) ^ 2 := by
    rw [seqA_succ (by omega : 1 ≤ q)]
    ring
  rw [hsq] at hadd2
  exact ⟨q, hq_gt1, hq_lt, hp_int.dvd_of_dvd_pow hadd2⟩

/-- Equivalence between `LucasSequence.FermatLucasDivisibilityConjecture` and the `seqA`
divisibility converse stating that for every $n \ge 2$, if $F_n \mid A_q$ for some
$1 < q < 2^n$, then $F_n$ is prime. -/
theorem fermatLucasDivisibilityHypothesis_iff_seqA :
    LucasSequence.FermatLucasDivisibilityConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        (∃ q : ℕ, 1 < q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q) →
        (Nat.fermatNumber n).Prime := by
  rw [LucasSequence.fermatLucasDivisibilityConjecture_iff]
  constructor
  · intro h n hn ⟨q, hq1, hq2, hdvd⟩
    refine h n hn ⟨q - 1, by omega, by omega, ?_⟩
    have hq_eq : q = (q - 1) + 1 := by omega
    rwa [hq_eq, seqA_succ_eq_lucasV] at hdvd
  · intro h n hn ⟨k, hk1, hk2, hdvd⟩
    refine h n hn ⟨k + 1, by omega, by omega, ?_⟩
    rwa [seqA_succ_eq_lucasV]

/-- Assuming `LucasSequence.FermatLucasDivisibilityConjecture`, for every $n \ge 2$, the $n$-th
Fermat number $F_n$ is prime if and only if there exists $1 < q < 2^n$ such that $F_n \mid A_q$. -/
theorem fermat_prime_iff_exists_dvd_seqA_of_conjecture
    (hconj : LucasSequence.FermatLucasDivisibilityConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fermatNumber n).Prime ↔
      ∃ q : ℕ, 1 < q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q :=
  ⟨fermat_prime_imp_exists_dvd_seqA hn,
    fermatLucasDivisibilityHypothesis_iff_seqA.mp hconj n hn⟩

/-- Contrapositive compositeness criterion: if $n \ge 2$ and $F_n$ divides none of the terms $A_q$
for $1 < q < 2^n$, then $F_n$ is not prime. -/
theorem fermat_not_prime_of_forall_not_dvd_seqA {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ q : ℕ, 1 < q → q < 2 ^ n → ¬ (Nat.fermatNumber n : ℤ) ∣ seqA q) :
    ¬ (Nat.fermatNumber n).Prime := by
  intro hp
  obtain ⟨q, hq1, hq2, hdvd⟩ := fermat_prime_imp_exists_dvd_seqA hn hp
  exact h q hq1 hq2 hdvd

/-! ### Strict Interleaving and Sharpened Index Bounds -/

private lemma fermatNumber_succ_int (n : ℕ) :
    (Nat.fermatNumber (n + 1) : ℤ) = ((Nat.fermatNumber n : ℤ) - 1) ^ 2 + 1 := by
  have h1 : 1 ≤ Nat.fermatNumber n := le_trans (by norm_num) (Nat.three_le_fermatNumber n)
  have hnat := Nat.fermatNumber_succ n
  zify [h1] at hnat
  exact hnat

/-- Strict interleaving $F_n < A_n < F_{n+1}$ for every $n \ge 1$. -/
theorem fermatNumber_lt_seqA_lt_fermatNumber_succ {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fermatNumber n : ℤ) < seqA n ∧ seqA n < (Nat.fermatNumber (n + 1) : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Nat.fermatNumber_one, Nat.fermatNumber_two]
  | succ k hk ih =>
    rcases ih with ⟨hFk, hAk⟩
    have h6 : 6 ≤ seqA k := six_le_seqA hk
    have h3 : (3 : ℤ) ≤ Nat.fermatNumber k := by
      exact_mod_cast Nat.three_le_fermatNumber k
    rw [seqA_succ hk, fermatNumber_succ_int k, fermatNumber_succ_int (k + 1)]
    constructor
    · nlinarith
    · nlinarith

/-- Overlapping chain $F_n < A_n < F_{n+1} < A_{n+1} < F_{n+2}$ for all $n \ge 1$. -/
theorem fermatNumber_seqA_interleave {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fermatNumber n : ℤ) < seqA n ∧
      seqA n < (Nat.fermatNumber (n + 1) : ℤ) ∧
      (Nat.fermatNumber (n + 1) : ℤ) < seqA (n + 1) ∧
      seqA (n + 1) < (Nat.fermatNumber (n + 2) : ℤ) := by
  obtain ⟨h1, h2⟩ := fermatNumber_lt_seqA_lt_fermatNumber_succ hn
  obtain ⟨h3, h4⟩ := fermatNumber_lt_seqA_lt_fermatNumber_succ (Nat.le_succ_of_le hn)
  exact ⟨h1, h2, h3, h4⟩

/-- For all $n, q \ge 1$, the inequality $F_n \le A_q$ holds if and only if $n \le q$. -/
theorem fermatNumber_le_seqA_iff {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (Nat.fermatNumber n : ℤ) ≤ seqA q ↔ n ≤ q := by
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have h1 : seqA q < (Nat.fermatNumber (q + 1) : ℤ) :=
      (fermatNumber_lt_seqA_lt_fermatNumber_succ hq).2
    have h2 : (Nat.fermatNumber (q + 1) : ℤ) ≤ Nat.fermatNumber n := by
      exact_mod_cast Nat.fermatNumber_mono (Nat.succ_le_of_lt hlt)
    omega
  · intro hnq
    exact le_trans (fermatNumber_lt_seqA_lt_fermatNumber_succ hn).1.le
      (seqA_strictMonoOn.monotoneOn hn hq hnq)

/-- For every $n \ge 1$, the least index $q \ge 1$ satisfying $F_n \le A_q$ is $q = n$. -/
theorem sInf_fermatNumber_le_seqA {n : ℕ} (hn : 1 ≤ n) :
    sInf {q : ℕ | 1 ≤ q ∧ (Nat.fermatNumber n : ℤ) ≤ seqA q} = n := by
  let S : Set ℕ := {q : ℕ | 1 ≤ q ∧ (Nat.fermatNumber n : ℤ) ≤ seqA q}
  have hn_mem : n ∈ S := ⟨hn, (fermatNumber_lt_seqA_lt_fermatNumber_succ hn).1.le⟩
  have hle : sInf S ≤ n := Nat.sInf_le hn_mem
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨n, hn_mem⟩
  have hge : n ≤ sInf S := (fermatNumber_le_seqA_iff hn hmem.1).mp hmem.2
  exact le_antisymm hle hge

/-- If $q \ge 1$ and $F_n \mid A_q$, then $F_n < A_q$. -/
theorem fermatNumber_lt_seqA_of_dvd {n q : ℕ} (hq : 1 ≤ q)
    (hdvd : (Nat.fermatNumber n : ℤ) ∣ seqA q) :
    (Nat.fermatNumber n : ℤ) < seqA q := by
  have hle : (Nat.fermatNumber n : ℤ) ≤ seqA q := Int.le_of_dvd (seqA_pos hq) hdvd
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hodd : Odd (Nat.fermatNumber n) := Nat.odd_fermatNumber n
  have heven : Even (seqA q) := even_seqA hq
  rcases hodd with ⟨a, ha⟩
  rcases heven with ⟨b, hb⟩
  omega

/-- Lower bound $n \le q$ whenever $q \ge 1$ and $F_n \mid A_q$. -/
theorem le_of_fermatNumber_dvd_seqA {n q : ℕ} (hq : 1 ≤ q)
    (hdvd : (Nat.fermatNumber n : ℤ) ∣ seqA q) :
    n ≤ q := by
  by_contra hlt
  push Not at hlt
  have h1 : (Nat.fermatNumber n : ℤ) < seqA q := fermatNumber_lt_seqA_of_dvd hq hdvd
  have h2 : seqA q < (Nat.fermatNumber (q + 1) : ℤ) :=
    (fermatNumber_lt_seqA_lt_fermatNumber_succ hq).2
  have h3 : (Nat.fermatNumber (q + 1) : ℤ) ≤ Nat.fermatNumber n := by
    exact_mod_cast Nat.fermatNumber_mono (Nat.succ_le_of_lt hlt)
  omega

/-- Upper bound $q < 2^n$ whenever $n \ge 2$, $q \ge 1$, and $F_n \mid A_q$
(even without assuming $F_n$ is prime). -/
theorem lt_two_pow_of_fermatNumber_dvd_seqA {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hdvd : (Nat.fermatNumber n : ℤ) ∣ seqA q) :
    q < 2 ^ n := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.fermatNumber_ne_one n)
  have hp_pos : 0 < p := hp.pos
  have hp_le : p ≤ Nat.fermatNumber n :=
    Nat.le_of_dvd (lt_trans Nat.zero_lt_two (Nat.two_lt_fermatNumber n)) hpdvd
  have hp_dvd_seqA : (p : ℤ) ∣ seqA q := dvd_trans (Int.ofNat_dvd.mpr hpdvd) hdvd
  have hodd_p : Odd p := (Nat.odd_fermatNumber n).of_dvd_nat hpdvd
  have hp_ne_two : p ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hodd_p
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp_ne_two)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_pow_neg : (2 : ZMod p) ^ (2 ^ n) = -1 := by
    have hF0 : ((2 ^ (2 ^ n) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (Nat.fermatNumber n) p).mpr hpdvd
    push_cast at hF0
    exact eq_neg_of_add_eq_zero_left hF0
  have h2_pow_one : (2 : ZMod p) ^ (2 ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul, h2_pow_neg]; ring
  have h2_ord : orderOf (2 : ZMod p) = 2 ^ (n + 1) :=
    orderOf_eq_prime_pow (by rw [h2_pow_neg]; exact ZMod.neg_one_ne_one) h2_pow_one
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, zero_pow (by positivity)] at h2_pow_one; exact h2_pow_one)
  have h2_dvd_sub : 2 ^ (n + 1) ∣ p - 1 := by
    rw [← h2_ord]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne_zero)
  have hp_mod8 : p % 8 = 1 := by
    obtain ⟨t, ht⟩ :=
      dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ n + 1)) h2_dvd_sub
    omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hp_ne_two).mpr (Or.inl hp_mod8)
  let φ : ℤ√2 →+* ZMod p := Zsqrtd.lift ⟨s, by simpa using hs.symm⟩
  set α := φ unitU
  set β := φ unitV
  have hαβ : α * β = 1 := by rw [← map_mul, unitU_mul_unitV, map_one]
  have hα_ne_zero : α ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_mul] at hαβ; exact hαβ)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hsum_zero : α ^ (2 ^ k) + β ^ (2 ^ k) = 0 := by
    have hclosed := congrArg φ (seqA_succ_eq_pow_add_pow k)
    rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_seqA, map_add,
      map_pow, map_pow] at hclosed
    exact hclosed.symm
  have hα_pow_neg : α ^ (2 ^ (k + 1)) = -1 := by
    have hmul := congrArg (α ^ (2 ^ k) * ·) hsum_zero
    have hexp : α ^ (2 ^ k) * α ^ (2 ^ k) = α ^ (2 ^ (k + 1)) := by
      rw [← pow_add, ← two_mul, mul_comm, ← pow_succ]
    rw [mul_add, hexp, ← mul_pow, hαβ, one_pow, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hα_pow_one : α ^ (2 ^ (k + 1 + 1)) = 1 := by rw [pow_succ, pow_mul, hα_pow_neg]; ring
  have hα_ord : orderOf α = 2 ^ (k + 1 + 1) :=
    orderOf_eq_prime_pow (by rw [hα_pow_neg]; exact ZMod.neg_one_ne_one) hα_pow_one
  have hα_dvd_sub : 2 ^ (k + 1 + 1) ∣ p - 1 := by
    rw [← hα_ord]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hα_ne_zero)
  have hle1 : 2 ^ (k + 1 + 1) ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hα_dvd_sub
  have hF_sub : Nat.fermatNumber n - 1 = 2 ^ (2 ^ n) := by simp [Nat.fermatNumber]
  have hk_le : k + 1 + 1 ≤ 2 ^ n :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  omega

/-- Combined necessary bounds $n \le q < 2^n$ whenever $n \ge 2$, $q \ge 1$, and
$F_n \mid A_q$. -/
theorem bounds_of_fermatNumber_dvd_seqA {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hdvd : (Nat.fermatNumber n : ℤ) ∣ seqA q) :
    n ≤ q ∧ q < 2 ^ n :=
  ⟨le_of_fermatNumber_dvd_seqA hq hdvd, lt_two_pow_of_fermatNumber_dvd_seqA hn hq hdvd⟩

/-- Congruence form of the necessary index bounds: $n \le q < 2^n$ whenever $n \ge 2$, $q \ge 1$,
and $A_q \equiv 0 \pmod{F_n}$. -/
theorem bounds_of_seqA_modEq_zero {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hmod : seqA q ≡ 0 [ZMOD (Nat.fermatNumber n : ℤ)]) :
    n ≤ q ∧ q < 2 ^ n :=
  bounds_of_fermatNumber_dvd_seqA hn hq (Int.modEq_zero_iff_dvd.mp hmod)

private lemma seqA_modEq_two_of_dvd {m q : ℕ} (hq : 1 ≤ q)
    (hdvd : (m : ℤ) ∣ seqA q) (d : ℕ) :
    seqA (q + 2 + d) ≡ 2 [ZMOD (m : ℤ)] := by
  induction d with
  | zero =>
    have hq1 : seqA (q + 1) ≡ -2 [ZMOD (m : ℤ)] := by
      rw [seqA_succ hq, Int.modEq_iff_dvd]
      rcases hdvd with ⟨c, hc⟩
      refine ⟨-(m : ℤ) * c ^ 2, ?_⟩
      rw [hc]
      ring
    have hq2 : seqA (q + 2) ≡ 2 [ZMOD (m : ℤ)] := by
      rw [seqA_succ_succ]
      have hsq := hq1.pow 2
      have hsub := hsq.sub_right 2
      simpa using hsub
    simpa using hq2
  | succ k ih =>
    have hstep : q + 2 + (k + 1) = (q + 2 + k) + 1 := by omega
    rw [hstep, seqA_succ (by omega : 1 ≤ q + 2 + k)]
    have hsq := ih.pow 2
    have hsub := hsq.sub_right 2
    simpa using hsub

private lemma not_dvd_seqA_gt_of_dvd {m q k : ℕ} (hm_gt : 1 < m) (hm_odd : Odd m) (hq : 1 ≤ q)
    (hdvd : (m : ℤ) ∣ seqA q) (hgt : q < k) :
    ¬ ((m : ℤ) ∣ seqA k) := by
  have hnot2 : ¬ ((m : ℤ) ∣ 2) := by
    intro hd2
    have hd_nat : m ∣ 2 := Int.ofNat_dvd.mp hd2
    have hcop : Nat.Coprime m 2 := hm_odd.coprime_two_right
    have hd1 : m ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl _) hd_nat
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hd1
    omega
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = q + 1 + r := ⟨k - q - 1, by omega⟩
  cases r with
  | zero =>
    intro hdk
    have hq1 : seqA (q + 1) ≡ -2 [ZMOD (m : ℤ)] := by
      rw [seqA_succ hq, Int.modEq_iff_dvd]
      rcases hdvd with ⟨c, hc⟩
      refine ⟨-(m : ℤ) * c ^ 2, ?_⟩
      rw [hc]
      ring
    rw [Int.modEq_iff_dvd] at hq1
    have hsum := dvd_add hq1 hdk
    have heq : (-2 - seqA (q + 1)) + seqA (q + 1) = -2 := by ring
    rw [heq] at hsum
    exact hnot2 (dvd_neg.mp hsum)
  | succ d =>
    intro hdk
    have hmod2 : seqA (q + 2 + d) ≡ 2 [ZMOD (m : ℤ)] := seqA_modEq_two_of_dvd hq hdvd d
    have heq : q + 1 + (d + 1) = q + 2 + d := by omega
    rw [heq] at hdk
    rw [Int.modEq_iff_dvd] at hmod2
    have hsum := dvd_add hmod2 hdk
    have heq2 : (2 - seqA (q + 2 + d)) + seqA (q + 2 + d) = 2 := by ring
    rw [heq2] at hsum
    exact hnot2 hsum

/-- Uniqueness of the dividing index: for any $n \in \mathbb{N}$, at most one $q \ge 1$ satisfies
$F_n \mid A_q$. -/
theorem eq_of_fermatNumber_dvd_seqA {n q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hd₁ : (Nat.fermatNumber n : ℤ) ∣ seqA q₁)
    (hd₂ : (Nat.fermatNumber n : ℤ) ∣ seqA q₂) :
    q₁ = q₂ := by
  have hgt1 : 1 < Nat.fermatNumber n := lt_trans Nat.one_lt_two (Nat.two_lt_fermatNumber n)
  have hodd : Odd (Nat.fermatNumber n) := Nat.odd_fermatNumber n
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact False.elim (not_dvd_seqA_gt_of_dvd hgt1 hodd hq₁ hd₁ hlt hd₂)
  · exact heq
  · exact False.elim (not_dvd_seqA_gt_of_dvd hgt1 hodd hq₂ hd₂ hgt hd₁)

/-- Sharpened index bounds: if $n \ge 2$ and $F_n$ is prime, then there exists $q \in \mathbb{N}$
such that $n \le q < 2^n$ and $F_n \mid A_q$. -/
theorem fermat_prime_exists_dvd_seqA_bounds {n : ℕ} (hn : 2 ≤ n)
    (hp : (Nat.fermatNumber n).Prime) :
    ∃ q : ℕ, n ≤ q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q := by
  obtain ⟨q, hq1, hq2, hdvd⟩ := fermat_prime_imp_exists_dvd_seqA hn hp
  exact ⟨q, le_of_fermatNumber_dvd_seqA (by omega) hdvd, hq2, hdvd⟩

/-- Existence and uniqueness of the dividing index $q$ with $n \le q < 2^n$ when $n \ge 2$ and
$F_n$ is prime. -/
theorem fermat_prime_existsUnique_dvd_seqA_bounds {n : ℕ} (hn : 2 ≤ n)
    (hp : (Nat.fermatNumber n).Prime) :
    ∃! q : ℕ, n ≤ q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q := by
  obtain ⟨q, hnq, hq2, hdvd⟩ := fermat_prime_exists_dvd_seqA_bounds hn hp
  refine ⟨q, ⟨hnq, hq2, hdvd⟩, fun q' ⟨hnq', _, hdvd'⟩ ↦ ?_⟩
  exact eq_of_fermatNumber_dvd_seqA (by omega) (by omega) hdvd' hdvd

/-- Congruence form of the sharpened index bounds: if $n \ge 2$ and $F_n$ is prime, then there
exists $q \in \mathbb{N}$ such that $A_q \equiv 0 \pmod{F_n}$ and $n \le q < 2^n$. -/
theorem fermat_prime_exists_seqA_modEq_zero_bounds {n : ℕ} (hn : 2 ≤ n)
    (hp : (Nat.fermatNumber n).Prime) :
    ∃ q : ℕ, seqA q ≡ 0 [ZMOD (Nat.fermatNumber n : ℤ)] ∧ n ≤ q ∧ q < 2 ^ n := by
  obtain ⟨q, hnq, hq2, hdvd⟩ := fermat_prime_exists_dvd_seqA_bounds hn hp
  exact ⟨q, Int.modEq_zero_iff_dvd.mpr hdvd, hnq, hq2⟩

/-- For $n \ge 2$, the strict-range divisibility condition $1 < q < 2^n$ with $F_n \mid A_q$ is
equivalent to the contracted expression $\exists (q, k) \in \{1, \dots, 2^n\} \times \mathbb{N},\;
A_q = k F_n$. -/
theorem exists_dvd_seqA_iff_contracted {n : ℕ} (hn : 2 ≤ n) :
    (∃ q : ℕ, 1 < q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q) ↔
      ∃ q k : ℕ, 1 ≤ q ∧ q ≤ 2 ^ n ∧ seqA q = (k : ℤ) * (Nat.fermatNumber n : ℤ) := by
  refine ⟨fun ⟨q, hq1, hq2, ⟨c, hc⟩⟩ ↦ ?_, fun ⟨q, k, hq1, _, heq⟩ ↦ ?_⟩
  · have hq_pos : 0 < seqA q := seqA_pos (by omega)
    have hF_pos : (0 : ℤ) < Nat.fermatNumber n := by
      exact_mod_cast lt_trans Nat.zero_lt_two (Nat.two_lt_fermatNumber n)
    have hc_nonneg : 0 ≤ c := by nlinarith
    exact ⟨q, c.toNat, by omega, by omega, by rw [hc, Int.toNat_of_nonneg hc_nonneg, mul_comm]⟩
  · have hdvd : (Nat.fermatNumber n : ℤ) ∣ seqA q := ⟨(k : ℤ), by rw [heq, mul_comm]⟩
    obtain ⟨hnq, hq_lt⟩ := bounds_of_fermatNumber_dvd_seqA hn hq1 hdvd
    exact ⟨q, by omega, hq_lt, hdvd⟩

/-- For $n \ge 2$, the strict-range divisibility condition $1 < q < 2^n$ with $F_n \mid A_q$ is
equivalent to $\exists q \in \{1, \dots, 2^n\},\; A_q \equiv 0 \pmod{F_n}$. -/
theorem exists_dvd_seqA_iff_modEq_zero {n : ℕ} (hn : 2 ≤ n) :
    (∃ q : ℕ, 1 < q ∧ q < 2 ^ n ∧ (Nat.fermatNumber n : ℤ) ∣ seqA q) ↔
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ n ∧ seqA q ≡ 0 [ZMOD (Nat.fermatNumber n : ℤ)] := by
  simp only [Int.modEq_zero_iff_dvd]
  exact ⟨fun ⟨q, h1, h2, hd⟩ ↦ ⟨q, by omega, by omega, hd⟩, fun ⟨q, h1, _, hd⟩ ↦
    let ⟨hnq, hlt⟩ := bounds_of_fermatNumber_dvd_seqA hn h1 hd; ⟨q, by omega, hlt, hd⟩⟩

/-- Forward contracted expression: if $n \ge 2$ and $F_n$ is prime, then there exist
$1 \le q \le 2^n$ and $k \in \mathbb{N}$ such that $A_q = k F_n$. -/
theorem fermat_prime_imp_contracted {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    ∃ q k : ℕ, 1 ≤ q ∧ q ≤ 2 ^ n ∧ seqA q = (k : ℤ) * (Nat.fermatNumber n : ℤ) :=
  (exists_dvd_seqA_iff_contracted hn).mp (fermat_prime_imp_exists_dvd_seqA hn hp)

/-- Forward congruence expression: if $n \ge 2$ and $F_n$ is prime, then there exists
$1 \le q \le 2^n$ such that $A_q \equiv 0 \pmod{F_n}$. -/
theorem fermat_prime_imp_modEq_zero {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ n ∧ seqA q ≡ 0 [ZMOD (Nat.fermatNumber n : ℤ)] :=
  (exists_dvd_seqA_iff_modEq_zero hn).mp (fermat_prime_imp_exists_dvd_seqA hn hp)

/-- Conditional biconditional characterization under
`LucasSequence.FermatLucasDivisibilityConjecture`: for every $n \ge 2$, $F_n$ is prime iff there
exist $1 \le q \le 2^n$ and $k \in \mathbb{N}$ such that $A_q = k F_n$. -/
theorem fermat_prime_iff_contracted_of_conjecture
    (hconj : LucasSequence.FermatLucasDivisibilityConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fermatNumber n).Prime ↔
      ∃ q k : ℕ, 1 ≤ q ∧ q ≤ 2 ^ n ∧ seqA q = (k : ℤ) * (Nat.fermatNumber n : ℤ) :=
  (fermat_prime_iff_exists_dvd_seqA_of_conjecture hconj hn).trans
    (exists_dvd_seqA_iff_contracted hn)

/-- Conditional biconditional characterization under
`LucasSequence.FermatLucasDivisibilityConjecture`: for every $n \ge 2$, $F_n$ is prime iff there
exists $1 \le q \le 2^n$ such that $A_q \equiv 0 \pmod{F_n}$. -/
theorem fermat_prime_iff_modEq_zero_of_conjecture
    (hconj : LucasSequence.FermatLucasDivisibilityConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fermatNumber n).Prime ↔
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ n ∧ seqA q ≡ 0 [ZMOD (Nat.fermatNumber n : ℤ)] :=
  (fermat_prime_iff_exists_dvd_seqA_of_conjecture hconj hn).trans
    (exists_dvd_seqA_iff_modEq_zero hn)

/-! ### The Half Sequence $(S_n)_{n \ge 1}$ -/

/-- The half sequence $(S_n)_{n \ge 1}$ defined by $S_n = \lfloor A_n / 2 \rfloor$, satisfying
$A_n = 2 S_n$ for all $n \ge 1$. -/
def seqS (n : ℕ) : ℤ :=
  seqA n / 2

/-- Definitional equation for `seqS`. -/
theorem seqS_def (n : ℕ) : seqS n = seqA n / 2 := by rfl

/-- Identity $2 S_n = A_n$ for all $n \ge 1$. -/
theorem two_mul_seqS {n : ℕ} (hn : 1 ≤ n) : 2 * seqS n = seqA n := by
  rcases even_seqA hn with ⟨t, ht⟩
  have h2t : seqA n = 2 * t := by omega
  change 2 * (seqA n / 2) = seqA n
  omega

/-- Initial value $S_1 = 3$. -/
@[simp]
theorem seqS_one : seqS 1 = 3 := by
  have h := two_mul_seqS (le_rfl : 1 ≤ 1)
  rw [seqA_one] at h
  omega

/-- Recurrence $S_{n+1} = 2 S_n^2 - 1$ for all $n \ge 1$. -/
theorem seqS_succ {n : ℕ} (hn : 1 ≤ n) : seqS (n + 1) = 2 * (seqS n) ^ 2 - 1 := by
  have h1 := two_mul_seqS hn
  have h2 := two_mul_seqS (Nat.le_succ_of_le hn)
  rw [seqA_succ hn] at h2
  have hsq : (seqA n) ^ 2 = 4 * (seqS n) ^ 2 := by
    rw [← h1]
    ring
  linarith

/-- Every term $S_n$ ($n \ge 1$) is odd. -/
theorem odd_seqS {n : ℕ} (hn : 1 ≤ n) : Odd (seqS n) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by simp⟩
  | succ k hk _ =>
    rw [seqS_succ hk]
    exact ⟨(seqS k) ^ 2 - 1, by ring⟩

/-- Identification of $S_{n+1}$ ($n \ge 0$) with the canonical scaled dyadic companion Lucas
iterate `LucasSequence.halfLucasVTwoPow (3 : ℤ) n`. -/
theorem seqS_succ_eq_halfLucasVTwoPow (n : ℕ) :
    seqS (n + 1) = LucasSequence.halfLucasVTwoPow (3 : ℤ) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [seqS_succ (Nat.le_add_left 1 _), ih, LucasSequence.halfLucasVTwoPow_succ]

/-- Identification of $S_n$ ($n \ge 1$) with the canonical scaled dyadic companion Lucas iterate
`LucasSequence.halfLucasVTwoPow (3 : ℤ) (n - 1)`. -/
theorem seqS_eq_halfLucasVTwoPow {n : ℕ} (hn : 1 ≤ n) :
    seqS n = LucasSequence.halfLucasVTwoPow (3 : ℤ) (n - 1) := by
  have h := seqS_succ_eq_halfLucasVTwoPow (n - 1)
  rwa [Nat.sub_add_cancel hn] at h

/-- The terms of $(S_n)_{n \ge 1}$ are pairwise coprime; hence every $S_n$ ($n \ge 1$) shares no
prime factor with any $S_k$ for $k \ge 1$ with $k \ne n$. -/
theorem pairwise_coprime_seqS {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    IsCoprime (seqS m) (seqS n) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn1 : 1 ≤ n := le_trans hm (Nat.le_of_lt hmn)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [seqS_succ_eq_halfLucasVTwoPow, seqS_succ_eq_halfLucasVTwoPow]
  exact LucasSequence.isCoprime_halfLucasVTwoPow (3 : ℤ) (by omega : a < b)

/-- Symmetric pairwise coprimality: $S_m$ and $S_n$ are coprime for all distinct $m, n \ge 1$. -/
theorem pairwise_coprime_seqS_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    IsCoprime (seqS m) (seqS n) := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact pairwise_coprime_seqS hm hlt
  · exact absurd rfl hne
  · exact (pairwise_coprime_seqS hn hgt).symm

/-- Natural-number pairwise coprimality of $|S_m|$ and $|S_n|$ for distinct $m, n \ge 1$. -/
theorem natCoprime_seqS_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    Nat.Coprime (seqS m).natAbs (seqS n).natAbs :=
  Int.isCoprime_iff_nat_coprime.mp (pairwise_coprime_seqS_of_ne hm hn hne)

/-- Any prime dividing $S_m$ does not divide $S_n$ for any distinct $n \ge 1$. -/
theorem not_dvd_seqS_of_prime_dvd {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : m ≠ n) (hdvd : (p : ℤ) ∣ seqS m) :
    ¬ (p : ℤ) ∣ seqS n := by
  intro hdvd'
  have hunit : IsUnit (p : ℤ) :=
    (pairwise_coprime_seqS_of_ne hm hn hne).isUnit_of_dvd' hdvd hdvd'
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit hunit

end Papers.arxiv_2104_04875
