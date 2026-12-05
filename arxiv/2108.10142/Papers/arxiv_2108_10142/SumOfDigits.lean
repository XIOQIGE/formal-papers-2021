module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Rudnick, "On the sum of digits of
   $1/M$ in $\mathbb{F}_q[x]$", arXiv:2108.10142v1, https://arxiv.org/abs/2108.10142v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2108_10142.PolynomialExpansion

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Card

/-!
# Sum of Digits of $1/M$ in $\mathbb{F}_q[x]$ and Vanishing Theorem

This module formalizes Subsection 3 (Sum of digits, lines 241–330) and Tables 1
and 2 (lines 187–240) of Zeev Rudnick,
*"On the sum of digits of $1/M$ in $\mathbb{F}_q[x]$"*, `arXiv:2108.10142v1`.

For a finite field $\mathbb{F}_q$, a base polynomial $B \in \mathbb{F}_q[x]$ of positive degree,
and $M \in \mathbb{F}_q[x]$ of positive degree coprime to $B$, the sum of digits
$S_B(M)(x) = \sum_{j=1}^T a_j(x)$ over one minimal period $T = \mathrm{ord}(B, M)$ satisfies
$\deg S_B(M) < \deg B$. When $M = P$ is irreducible, $T \mid (|P| - 1)$ is coprime to
$\mathrm{char}(\mathbb{F}_q)$, so the average digit $A_B(P)(x) = T^{-1} S_B(P)(x)$ is well
defined in $\mathbb{F}_q[x]$ and equals $(|P| - 1)^{-1} \sum_{j=1}^{|P|-1} a_j(x)$.

If $M \mid (B - 1)$ with $B - 1 = K M$, the expansion has period $T = 1$ and $S_B(M) = K \neq 0$.
In all remaining cases where $\gcd(M, B(B - 1)) = 1$, expressing $K = (B^T - 1)/M$ in base $B$
reverses the digits of $1/M$ (Eq. (2)), forcing $(B - 1) \mid S_B(M)$ and hence
$S_B(M) = 0$ (Theorem 1).

## Main declarations

- `sumDigits`, `sumDigits_def`, `sumDigits_eq_sum_Icc`, `degree_sumDigits_lt`,
  `natDegree_sumDigits_lt`: sum of digits $S_B(M)(x)$ over one minimal period and its degree bound.
- `avgDigit`, `avgDigit_def`, `recipPeriod_dvd_polyNorm_sub_one`,
  `coprime_ringChar_polyNorm_sub_one`, `natCast_polyNorm_sub_one_ne_zero`,
  `natCast_recipPeriod_ne_zero`, `avgDigit_eq_inv_norm_sub_one_mul_sum`, `degree_avgDigit_lt`,
  `natDegree_avgDigit_lt`: average digit $A_B(P)(x)$ for irreducible $P$ and characteristic
  coprimality.
- `recipPeriod_eq_one_of_dvd_sub_one`, `recipDigit_of_sub_one_eq_mul`,
  `sumDigits_of_sub_one_eq_mul`, `avgDigit_of_sub_one_eq_mul`: non-vanishing period-one case
  $B - 1 = K M$.
- `recipQuot`, `recipQuot_def`, `mul_recipQuot_eq`, `natDegree_recipQuot_lt`,
  `recipQuot_eq_sum_qExpansionCoeff`, `recipDigit_eq_qExpansionCoeff_recipQuot`,
  `sumDigits_eq_sum_qExpansionCoeff`: base-$B$ expansion of $K = (B^T - 1)/M$ and digit-reversal
  identity.
- `sumDigits_eq_zero_of_isCoprime`, `avgDigit_eq_zero_of_irreducible`,
  `irreducible_sumDigits_and_avgDigit_dichotomy`: main vanishing theorem and irreducible dichotomy.
- `table1_row1`, `table1_row2`, `table1_row3`, `table1_row4`, `table1_row5`, `table1_row6`,
  `table1_row7`: explicit verification of all 7 entries of Table 1 ($B(x) = x$ over $\mathbb{F}_2$).
- `table2_row1`, `table2_row2`, `table2_row3`, `table2_row4`, `table2_row5`: explicit verification
  of all 5 entries of Table 2 ($B(x) = x(x - 1)$ over $\mathbb{F}_2$).
- `period_one_nonvanishing_witness_zmod3`: non-vanishing period-1 witness over $\mathbb{F}_3$ with
  $B(x) = x^2$ and $P(x) = x + 1$.

## Source correspondence

- `main.tex`:
  - Table 1 (lines 187–213): `table1_row1`–`table1_row7`.
  - Table 2 (lines 215–239): `table2_row1`–`table2_row5`.
  - Subsection 3 (Sum of digits, lines 241–250): `sumDigits`, `sumDigits_eq_sum_Icc`,
    `degree_sumDigits_lt`, `avgDigit`, `recipPeriod_dvd_polyNorm_sub_one`,
    `coprime_ringChar_polyNorm_sub_one`, `avgDigit_eq_inv_norm_sub_one_mul_sum`,
    `degree_avgDigit_lt`.
  - Period-one case $B \equiv 1 \pmod M$ (lines 252–256): `recipPeriod_eq_one_of_dvd_sub_one`,
    `recipDigit_of_sub_one_eq_mul`, `sumDigits_of_sub_one_eq_mul`, `avgDigit_of_sub_one_eq_mul`,
    `period_one_nonvanishing_witness_zmod3`.
  - Eq. (2) (lines 263–300): `recipQuot`, `mul_recipQuot_eq`,
    `natDegree_recipQuot_lt`, `recipQuot_eq_sum_qExpansionCoeff`,
    `recipDigit_eq_qExpansionCoeff_recipQuot`, `sumDigits_eq_sum_qExpansionCoeff`.
  - Theorem 1 (lines 258–329): `sumDigits_eq_zero_of_isCoprime`,
    `avgDigit_eq_zero_of_irreducible`, `irreducible_sumDigits_and_avgDigit_dichotomy`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2108_10142

private lemma ne_zero_of_natDegree_pos {Fq : Type*} [Field Fq] {p : Fq[X]}
    (hp : 0 < p.natDegree) : p ≠ 0 :=
  fun h ↦ by subst h; simp at hp

private lemma natDegree_lt_of_degree_lt {Fq : Type*} [Field Fq] {p B : Fq[X]}
    (hB : 0 < B.natDegree) (hp : p.degree < B.degree) : p.natDegree < B.natDegree := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  by_cases hp0 : p = 0
  · simpa [hp0] using hB
  · rw [degree_eq_natDegree hp0, degree_eq_natDegree hB0] at hp
    exact WithBot.coe_lt_coe.mp hp

private lemma natDegree_pos_of_irreducible {Fq : Type*} [Field Fq] {P : Fq[X]}
    (hP : Irreducible P) : 0 < P.natDegree := by
  by_contra! h0
  have hdeg0 : P.natDegree = 0 := by omega
  have hC : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP.ne_zero (by rw [hC, hc, map_zero])
  exact hP.not_isUnit (by rw [hC]; exact isUnit_C.mpr (Ne.isUnit hc0))

private lemma poly_div_mod_eq_of_add_mul {Fq : Type*} [Field Fq] {P M Q R : Fq[X]}
    (hM : M ≠ 0) (heq : R + M * Q = P) (hdeg : R.degree < M.degree) :
    P / M = Q ∧ P % M = R := by
  have hdm := EuclideanDomain.div_add_mod P M
  have hdvd : M ∣ (P % M - R) := by
    refine ⟨Q - P / M, ?_⟩
    rw [mul_sub, ← sub_eq_of_eq_add hdm.symm, ← sub_eq_of_eq_add' heq.symm]
    ring
  have hsub_deg : (P % M - R).degree < M.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_mod_lt P hM) hdeg)
  have hrem : P % M = R := sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hsub_deg)
  have hmul : M * (Q - P / M) = 0 := by
    rw [mul_sub, ← sub_eq_of_eq_add hdm.symm, ← sub_eq_of_eq_add' heq.symm, hrem, sub_self]
  have hquot : P / M = Q := (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hM)).symm
  exact ⟨hquot, hrem⟩

private lemma degree_sum_lt_of_forall_lt {Fq : Type*} [Field Fq] {ι : Type*}
    (s : Finset ι) (f : ι → Fq[X]) {B : Fq[X]} (hB : 0 < B.natDegree)
    (hf : ∀ i ∈ s, (f i).degree < B.degree) :
    (∑ i ∈ s, f i).degree < B.degree := by
  classical
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hB0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-! ### 1. Sum of Digits $S_B(M)(x)$ -/

section SumOfDigits

/-- The sum of digits `S_B(M)(x) = a_1(x) + ⋯ + a_T(x)` over one minimal period `T = ord(B, M)`
of the base-`B` expansion of `1 / M`. -/
noncomputable def sumDigits {Fq : Type*} [Field Fq] (B M : Fq[X]) : Fq[X] :=
  ∑ k ∈ Finset.range (recipPeriod B M), recipDigit B M k

lemma sumDigits_def {Fq : Type*} [Field Fq] (B M : Fq[X]) :
    sumDigits B M = ∑ k ∈ Finset.range (recipPeriod B M), recipDigit B M k := rfl

/-- One-indexed representation of `sumDigits B M` as the sum of `recipDigitOne B M j` over
`1 ≤ j ≤ recipPeriod B M`. -/
theorem sumDigits_eq_sum_Icc {Fq : Type*} [Field Fq] (B M : Fq[X]) :
    sumDigits B M = ∑ j ∈ Finset.Icc 1 (recipPeriod B M), recipDigitOne B M j := by
  rw [sumDigits_def]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [recipDigitOne_succ]

/-- The sum of digits `sumDigits B M` has degree strictly less than `deg(B)` whenever
`0 < B.natDegree` and `0 < M.natDegree`. -/
theorem degree_sumDigits_lt {Fq : Type*} [Field Fq] {B M : Fq[X]}
    (hB : 0 < B.natDegree) (hM : 0 < M.natDegree) :
    (sumDigits B M).degree < B.degree := by
  rw [sumDigits_def]
  exact degree_sum_lt_of_forall_lt _ _ hB fun k _ ↦ degree_recipDigit_lt hB hM k

/-- The sum of digits `sumDigits B M` has `natDegree < B.natDegree` whenever
`0 < B.natDegree` and `0 < M.natDegree`. -/
theorem natDegree_sumDigits_lt {Fq : Type*} [Field Fq] {B M : Fq[X]}
    (hB : 0 < B.natDegree) (hM : 0 < M.natDegree) :
    (sumDigits B M).natDegree < B.natDegree :=
  natDegree_lt_of_degree_lt hB (degree_sumDigits_lt hB hM)

end SumOfDigits

/-! ### 2. Average Digit $A_B(P)(x)$ for Irreducible $P$ -/

section AverageDigit

/-- The average base-`B` digit `A_B(P)(x) = T⁻¹ S_B(P)(x)` for an irreducible polynomial
`P ∈ 𝔽_q[x]`. -/
noncomputable def avgDigit {Fq : Type*} [Field Fq] (B P : Fq[X]) : Fq[X] :=
  C ((recipPeriod B P : Fq)⁻¹) * sumDigits B P

lemma avgDigit_def {Fq : Type*} [Field Fq] (B P : Fq[X]) :
    avgDigit B P = C ((recipPeriod B P : Fq)⁻¹) * sumDigits B P := rfl

/-- For an irreducible polynomial `P` coprime to `B`, the period `recipPeriod B P` divides
`|P| - 1`. -/
theorem recipPeriod_dvd_polyNorm_sub_one {Fq : Type*} [Field Fq] [Finite Fq]
    {B P : Fq[X]} (hP : Irreducible P) (hcop : IsCoprime P B) :
    recipPeriod B P ∣ polyNorm P - 1 := by
  rw [← polyTotient_irreducible hP]
  exact recipPeriod_dvd_polyTotient (natDegree_pos_of_irreducible hP) hcop

/-- For an irreducible polynomial `P` over a finite field `Fq`, `|P| - 1` is nonzero in `Fq`. -/
theorem natCast_polyNorm_sub_one_ne_zero {Fq : Type*} [Field Fq] [Finite Fq]
    {P : Fq[X]} (hP : Irreducible P) :
    ((polyNorm P - 1 : ℕ) : Fq) ≠ 0 := by
  let _ := Fintype.ofFinite Fq
  have hPdeg : 0 < P.natDegree := natDegree_pos_of_irreducible hP
  have hnorm : polyNorm P = (Fintype.card Fq) ^ P.natDegree :=
    polyNorm_eq_card_pow_natDegree hP.ne_zero
  have h1 : 1 ≤ polyNorm P :=
    Nat.le_of_lt (one_lt_polyNorm_of_natDegree_pos hPdeg)
  have hchar : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨k, _, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  rw [Nat.cast_sub h1, hnorm, hcard, Nat.cast_pow, Nat.cast_pow,
    (ringChar.spec Fq (ringChar Fq)).mpr dvd_rfl, zero_pow k.ne_zero,
    zero_pow (Nat.ne_of_gt hPdeg), Nat.cast_one, zero_sub, neg_ne_zero]
  exact one_ne_zero

/-- For an irreducible polynomial `P` over a finite field `Fq`, `ringChar Fq` is coprime to
`|P| - 1`. -/
theorem coprime_ringChar_polyNorm_sub_one {Fq : Type*} [Field Fq] [Finite Fq]
    {P : Fq[X]} (hP : Irreducible P) :
    (ringChar Fq).Coprime (polyNorm P - 1) := by
  have hne : ((polyNorm P - 1 : ℕ) : Fq) ≠ 0 := natCast_polyNorm_sub_one_ne_zero hP
  have hcard_cop : (Nat.card Fq).Coprime (polyNorm P - 1) :=
    TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero hne
  let _ := Fintype.ofFinite Fq
  have hchar : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨k, _, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  rw [Nat.card_eq_fintype_card, hcard] at hcard_cop
  exact Nat.Coprime.coprime_dvd_left (dvd_pow_self (ringChar Fq) k.ne_zero) hcard_cop

/-- For an irreducible polynomial `P` coprime to `B`, `recipPeriod B P` is invertible in `Fq`. -/
theorem natCast_recipPeriod_ne_zero {Fq : Type*} [Field Fq] [Finite Fq]
    {B P : Fq[X]} (hP : Irreducible P) (hcop : IsCoprime P B) :
    ((recipPeriod B P : ℕ) : Fq) ≠ 0 := by
  obtain ⟨m, hm⟩ := recipPeriod_dvd_polyNorm_sub_one hP hcop
  intro h0
  apply natCast_polyNorm_sub_one_ne_zero hP
  rw [hm, Nat.cast_mul, h0, zero_mul]

private lemma sum_range_mul_of_periodic {M : Type*} [AddCommMonoid M] {f : ℕ → M} {T : ℕ}
    (hper : ∀ k : ℕ, f (k + T) = f k) (m : ℕ) :
    ∑ k ∈ Finset.range (T * m), f k = m • ∑ k ∈ Finset.range T, f k := by
  have hshift : ∀ q r : ℕ, f (q * T + r) = f r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_assoc, add_comm T r, ← add_assoc, hper, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hblock : ∑ x ∈ Finset.range T, f (T * m + x) = ∑ x ∈ Finset.range T, f x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_comm T m, hshift m x]
    rw [hblock, succ_nsmul]

/-- For irreducible `P` coprime to `B`, the average digit equals `(|P| - 1)⁻¹` times the sum of
the first `|P| - 1` digits. -/
theorem avgDigit_eq_inv_norm_sub_one_mul_sum {Fq : Type*} [Field Fq] [Finite Fq]
    {B P : Fq[X]} (hP : Irreducible P) (hcop : IsCoprime P B) :
    avgDigit B P = C (((polyNorm P - 1 : ℕ) : Fq)⁻¹) *
      ∑ k ∈ Finset.range (polyNorm P - 1), recipDigit B P k := by
  obtain ⟨m, hm⟩ := recipPeriod_dvd_polyNorm_sub_one hP hcop
  have hPdeg : 0 < P.natDegree := natDegree_pos_of_irreducible hP
  have hsum : ∑ k ∈ Finset.range (polyNorm P - 1), recipDigit B P k =
      C (m : Fq) * sumDigits B P := by
    rw [hm, sum_range_mul_of_periodic (recipDigit_periodic hPdeg hcop) m,
      nsmul_eq_mul, ← map_natCast C m, sumDigits_def]
  have hm0 : (m : Fq) ≠ 0 := by
    intro h0
    apply natCast_polyNorm_sub_one_ne_zero hP
    rw [hm, Nat.cast_mul, h0, mul_zero]
  rw [hsum, ← mul_assoc, ← C_mul, hm, Nat.cast_mul, mul_inv, mul_assoc,
    inv_mul_cancel₀ hm0, mul_one, avgDigit_def]

/-- The average digit `avgDigit B P` has degree strictly less than `deg(B)` whenever
`0 < B.natDegree` and `P` is irreducible. -/
theorem degree_avgDigit_lt {Fq : Type*} [Field Fq] {B P : Fq[X]}
    (hB : 0 < B.natDegree) (hP : Irreducible P) :
    (avgDigit B P).degree < B.degree := by
  rw [avgDigit_def]
  exact ((Polynomial.degree_mul_le _ _).trans
    (add_le_of_nonpos_left Polynomial.degree_C_le)).trans_lt
    (degree_sumDigits_lt hB (natDegree_pos_of_irreducible hP))

/-- The average digit `avgDigit B P` has `natDegree < B.natDegree` whenever `0 < B.natDegree` and
`P` is irreducible. -/
theorem natDegree_avgDigit_lt {Fq : Type*} [Field Fq] {B P : Fq[X]}
    (hB : 0 < B.natDegree) (hP : Irreducible P) :
    (avgDigit B P).natDegree < B.natDegree :=
  natDegree_lt_of_degree_lt hB (degree_avgDigit_lt hB hP)

end AverageDigit

/-! ### 3. Period-One Case $B \equiv 1 \pmod M$ -/

section PeriodOne

/-- If `M` divides `B - 1`, then the base-`B` expansion of `1 / M` has period `1`. -/
theorem recipPeriod_eq_one_of_dvd_sub_one {Fq : Type*} [Field Fq] {B M : Fq[X]}
    (hdvd : M ∣ (B - 1)) :
    recipPeriod B M = 1 := by
  rw [recipPeriod_def]
  have hmk : Ideal.Quotient.mk (Ideal.span {M}) B = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {M})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdvd
  rw [hmk, orderOf_one]

/-- When `B - 1 = K * M` with `0 < M.natDegree`, every base-`B` digit of `1 / M` equals `K`. -/
theorem recipDigit_of_sub_one_eq_mul {Fq : Type*} [Field Fq] {B M K : Fq[X]}
    (hM : 0 < M.natDegree) (hK : B - 1 = K * M) (k : ℕ) :
    recipDigit B M k = K := by
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hdeg1 : (1 : Fq[X]).degree < M.degree := by
    rw [Polynomial.degree_one, degree_eq_natDegree hM0]
    exact WithBot.coe_lt_coe.mpr hM
  have hB_eq : 1 + M * K = B := by linear_combination -hK
  obtain ⟨hdiv, hmod⟩ := poly_div_mod_eq_of_add_mul hM0 hB_eq hdeg1
  have hrem : ∀ n : ℕ, recipRem B M n = 1 := by
    intro n
    induction n with
    | zero => exact recipRem_zero_of_natDegree_pos B hM
    | succ n ih => rw [recipRem_succ, ih, one_mul, hmod]
  rw [recipDigit_eq_mul_div, hrem k, one_mul, hdiv]

/-- When `B - 1 = K * M` with `0 < B.natDegree` and `0 < M.natDegree`, `sumDigits B M = K` and
`sumDigits B M ≠ 0`. -/
theorem sumDigits_of_sub_one_eq_mul {Fq : Type*} [Field Fq] {B M K : Fq[X]}
    (hB : 0 < B.natDegree) (hM : 0 < M.natDegree) (hK : B - 1 = K * M) :
    sumDigits B M = K ∧ sumDigits B M ≠ 0 := by
  have hdvd : M ∣ (B - 1) := ⟨K, by rw [mul_comm, ← hK]⟩
  have hT : recipPeriod B M = 1 := recipPeriod_eq_one_of_dvd_sub_one hdvd
  have hsum : sumDigits B M = K := by
    rw [sumDigits_def, hT, Finset.sum_range_one, recipDigit_of_sub_one_eq_mul hM hK 0]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  intro hK0
  rw [hK0, zero_mul, sub_eq_zero] at hK
  rw [hK, Polynomial.natDegree_one] at hB
  omega

/-- When `B - 1 = K * P` with `0 < B.natDegree` and `P` irreducible, `avgDigit B P = K` and
`avgDigit B P ≠ 0`. -/
theorem avgDigit_of_sub_one_eq_mul {Fq : Type*} [Field Fq] {B P K : Fq[X]}
    (hB : 0 < B.natDegree) (hP : Irreducible P) (hK : B - 1 = K * P) :
    avgDigit B P = K ∧ avgDigit B P ≠ 0 := by
  have hPdeg : 0 < P.natDegree := natDegree_pos_of_irreducible hP
  have hdvd : P ∣ (B - 1) := ⟨K, by rw [mul_comm, ← hK]⟩
  have hT : recipPeriod B P = 1 := recipPeriod_eq_one_of_dvd_sub_one hdvd
  obtain ⟨hsum, hne⟩ := sumDigits_of_sub_one_eq_mul hB hPdeg hK
  have havg : avgDigit B P = K := by
    rw [avgDigit_def, hT, Nat.cast_one, inv_one, C_1, one_mul, hsum]
  exact ⟨havg, by rw [havg, ← hsum]; exact hne⟩

end PeriodOne

/-! ### 4. Quotient $K = (B^T - 1)/M$ Expansion and Digit-Sum Identity -/

section QuotientExpansion

/-- The quotient polynomial `K = (B ^ T - 1) / M`, where `T = recipPeriod B M`. -/
noncomputable def recipQuot {Fq : Type*} [Field Fq] (B M : Fq[X]) : Fq[X] :=
  (B ^ recipPeriod B M - 1) / M

lemma recipQuot_def {Fq : Type*} [Field Fq] (B M : Fq[X]) :
    recipQuot B M = (B ^ recipPeriod B M - 1) / M := rfl

/-- Exact factorization `M * recipQuot B M = B ^ recipPeriod B M - 1`. -/
theorem mul_recipQuot_eq {Fq : Type*} [Field Fq] (B M : Fq[X]) :
    M * recipQuot B M = B ^ recipPeriod B M - 1 := by
  rw [recipQuot_def]
  have hdiv := EuclideanDomain.div_add_mod (B ^ recipPeriod B M - 1) M
  rw [EuclideanDomain.mod_eq_zero.mpr (dvd_pow_recipPeriod_sub_one B M), add_zero] at hdiv
  exact hdiv

/-- Degree bound `(recipQuot B M).natDegree < recipPeriod B M * B.natDegree` when
`0 < B.natDegree`, `0 < M.natDegree`, and `IsCoprime M B`. -/
theorem natDegree_recipQuot_lt {Fq : Type*} [Field Fq] [Finite Fq] {B M : Fq[X]}
    (hB : 0 < B.natDegree) (hM : 0 < M.natDegree) (hcop : IsCoprime M B) :
    (recipQuot B M).natDegree < recipPeriod B M * B.natDegree := by
  set T : ℕ := recipPeriod B M
  have hT : 0 < T := recipPeriod_pos hM hcop
  have hTB_pos : 0 < T * B.natDegree := Nat.mul_pos hT hB
  have hdeg_pow : (B ^ T).natDegree = T * B.natDegree := Polynomial.natDegree_pow B T
  have hlt1 : (1 : Fq[X]).natDegree < (B ^ T).natDegree := by
    rw [Polynomial.natDegree_one, hdeg_pow]
    exact hTB_pos
  have hdeg_sub : (B ^ T - 1).natDegree = T * B.natDegree := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt1, hdeg_pow]
  have hsub0 : B ^ T - 1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_sub
    omega
  have hmul : M * recipQuot B M = B ^ T - 1 := mul_recipQuot_eq B M
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hK0 : recipQuot B M ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hsub0 hmul.symm
  have hdeg_mul : M.natDegree + (recipQuot B M).natDegree = T * B.natDegree := by
    rw [← Polynomial.natDegree_mul hM0 hK0, hmul, hdeg_sub]
  omega

/-- Base-`B` expansion of `recipQuot B M` over `Finset.range (recipPeriod B M)`. -/
theorem recipQuot_eq_sum_qExpansionCoeff {Fq : Type*} [Field Fq] [Finite Fq]
    {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (hcop : IsCoprime M B) :
    recipQuot B M =
      ∑ j ∈ Finset.range (recipPeriod B M), qExpansionCoeff B (recipQuot B M) j * B ^ j := by
  set T : ℕ := recipPeriod B M
  have hT : 0 < T := recipPeriod_pos hM hcop
  have hT1 : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hlt : (recipQuot B M).natDegree < ((T - 1) + 1) * B.natDegree := by
    rw [hT1]
    exact natDegree_recipQuot_lt hB hM hcop
  have hqdeg : qDeg B (recipQuot B M) ≤ T - 1 := (qDeg_le_iff_natDegree_lt hB).mpr hlt
  have hsum := sum_qExpansionCoeff_mul_pow hB (recipQuot B M) hqdeg
  rw [hT1] at hsum
  exact hsum.symm

private lemma natDegree_sum_range_mul_pow_lt {Fq : Type*} [Field Fq] {B : Fq[X]}
    (hB : 0 < B.natDegree) (c : ℕ → Fq[X]) (hc : ∀ i, (c i).natDegree < B.natDegree)
    {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, c i * B ^ i).natDegree < n * B.natDegree := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  refine (Polynomial.natDegree_sum_le_of_forall_le (s := Finset.range n)
    (f := fun i ↦ c i * B ^ i) (n := n * B.natDegree - 1) ?_).trans_lt
    (Nat.sub_lt (Nat.mul_pos hn hB) Nat.one_pos)
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hci : c i = 0
  · simp [hci]
  · have hpow0 : B ^ i ≠ 0 := pow_ne_zero i hB0
    rw [Polynomial.natDegree_mul hci hpow0, Polynomial.natDegree_pow]
    have hci_lt : (c i).natDegree < B.natDegree := hc i
    have hle : (i + 1) * B.natDegree ≤ n * B.natDegree :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
    have hmul : (i + 1) * B.natDegree = i * B.natDegree + B.natDegree := by ring
    have hpos : 0 < n * B.natDegree := Nat.mul_pos hn hB
    omega

/-- Digit-reversal identity: for `k < recipPeriod B M`, the `k`-th digit of `1 / M` equals the
`(recipPeriod B M - 1 - k)`-th base-`B` expansion coefficient of `recipQuot B M`. -/
theorem recipDigit_eq_qExpansionCoeff_recipQuot {Fq : Type*} [Field Fq] [Finite Fq]
    {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (hcop : IsCoprime M B) {k : ℕ} (hk : k < recipPeriod B M) :
    recipDigit B M k = qExpansionCoeff B (recipQuot B M) (recipPeriod B M - 1 - k) := by
  set T : ℕ := recipPeriod B M
  set K : Fq[X] := recipQuot B M
  set c : ℕ → Fq[X] := qExpansionCoeff B K
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  let R : ℕ → Fq[X] := fun m ↦
    B ^ m - M * ∑ j ∈ Finset.range m, c (T - 1 - j) * B ^ (m - 1 - j)
  have hR_mul_pow : ∀ m ≤ T,
      R m * B ^ (T - m) = 1 + M * ∑ i ∈ Finset.range (T - m), c i * B ^ i := by
    intro m hm
    have hpow_T : B ^ m * B ^ (T - m) = B ^ T := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
    have hsum_shift :
        (∑ j ∈ Finset.range m, c (T - 1 - j) * B ^ (m - 1 - j)) * B ^ (T - m) =
          ∑ i ∈ Finset.Ico (T - m) T, c i * B ^ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun j _ ↦ T - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_range] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨T - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have hexp : m - 1 - j + (T - m) = T - 1 - j := by omega
        rw [mul_assoc, ← pow_add, hexp]
    have hK_split : (∑ i ∈ Finset.range (T - m), c i * B ^ i) +
        (∑ i ∈ Finset.Ico (T - m) T, c i * B ^ i) = K := by
      rw [Finset.sum_range_add_sum_Ico (fun i ↦ c i * B ^ i) (Nat.sub_le T m)]
      exact (recipQuot_eq_sum_qExpansionCoeff hB hM hcop).symm
    have hMK : M * K = B ^ T - 1 := mul_recipQuot_eq B M
    dsimp only [R]
    rw [sub_mul, hpow_T, mul_assoc, hsum_shift]
    linear_combination -hMK - M * hK_split
  have hR_deg : ∀ m ≤ T, (R m).degree < M.degree := by
    intro m hm
    by_cases hRm0 : R m = 0
    · rw [hRm0, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hM0)
    · have hpow0 : B ^ (T - m) ≠ 0 := pow_ne_zero (T - m) hB0
      have hdeg_lhs : (R m * B ^ (T - m)).natDegree =
          (R m).natDegree + (T - m) * B.natDegree := by
        rw [Polynomial.natDegree_mul hRm0 hpow0, Polynomial.natDegree_pow]
      set S : Fq[X] := ∑ i ∈ Finset.range (T - m), c i * B ^ i
      have hdeg_rhs : (1 + M * S).natDegree < M.natDegree + (T - m) * B.natDegree := by
        have h1_le : (1 + M * S).natDegree ≤ (M * S).natDegree := by
          have h := Polynomial.natDegree_add_le (1 : Fq[X]) (M * S)
          rw [Polynomial.natDegree_one] at h
          omega
        refine h1_le.trans_lt ?_
        by_cases hS0 : S = 0
        · rw [hS0, mul_zero, Polynomial.natDegree_zero]
          omega
        · have hTm_pos : 0 < T - m := by
            by_contra! h0
            have hTm0 : T - m = 0 := by omega
            simp [S, hTm0] at hS0
          have hS_lt : S.natDegree < (T - m) * B.natDegree :=
            natDegree_sum_range_mul_pow_lt hB c (natDegree_qExpansionCoeff_lt hB K) hTm_pos
          rw [Polynomial.natDegree_mul hM0 hS0]
          omega
      have heq : (R m).natDegree + (T - m) * B.natDegree = (1 + M * S).natDegree := by
        rw [← hdeg_lhs]
        exact congrArg Polynomial.natDegree (hR_mul_pow m hm)
      have hnat_lt : (R m).natDegree < M.natDegree := by omega
      rw [degree_eq_natDegree hRm0, degree_eq_natDegree hM0]
      exact WithBot.coe_lt_coe.mpr hnat_lt
  have hR_step : ∀ m : ℕ, R (m + 1) + M * c (T - 1 - m) = R m * B := by
    intro m
    dsimp only [R]
    rw [pow_succ, sub_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ j ∈ Finset.range m, c (T - 1 - j) * B ^ (m - j) =
        (∑ j ∈ Finset.range m, c (T - 1 - j) * B ^ (m - 1 - j)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hexp : m - 1 - j + 1 = m - j := by omega
      rw [mul_assoc, ← pow_succ, hexp]
    rw [hcongr]
    ring
  have hR_rem : ∀ m ≤ T, R m = recipRem B M m := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only [R]
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
      exact (recipRem_zero_of_natDegree_pos B hM).symm
    | succ m ih =>
      intro hm1
      have hm : m ≤ T := by omega
      have heq : R (m + 1) + M * c (T - 1 - m) = recipRem B M m * B := by
        rw [hR_step m, ih hm]
      have hmod := (poly_div_mod_eq_of_add_mul hM0 heq (hR_deg (m + 1) hm1)).2
      rw [← recipRem_succ] at hmod
      exact hmod.symm
  have heq_k : R (k + 1) + M * c (T - 1 - k) = recipRem B M k * B := by
    rw [hR_step k, hR_rem k (by omega)]
  have hdiv := (poly_div_mod_eq_of_add_mul hM0 heq_k (hR_deg (k + 1) (by omega))).1
  rw [← recipDigit_eq_mul_div] at hdiv
  exact hdiv

/-- Digit-sum identity: for `0 < B.natDegree`, `0 < M.natDegree`, and `IsCoprime M B`,
`sumDigits B M` equals the sum of the base-`B` expansion coefficients of `recipQuot B M`. -/
theorem sumDigits_eq_sum_qExpansionCoeff {Fq : Type*} [Field Fq] [Finite Fq]
    {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (hcop : IsCoprime M B) :
    sumDigits B M =
      ∑ j ∈ Finset.range (recipPeriod B M), qExpansionCoeff B (recipQuot B M) j := by
  rw [sumDigits_def]
  have hcongr : ∑ k ∈ Finset.range (recipPeriod B M), recipDigit B M k =
      ∑ k ∈ Finset.range (recipPeriod B M),
        qExpansionCoeff B (recipQuot B M) (recipPeriod B M - 1 - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact recipDigit_eq_qExpansionCoeff_recipQuot hB hM hcop (Finset.mem_range.mp hk)
  rw [hcongr, Finset.sum_range_reflect]

end QuotientExpansion

/-! ### 5. Main Vanishing Theorem and Irreducible Dichotomy -/

section VanishingTheorem

/-- Main vanishing theorem: if `M` is coprime to `B * (B - 1)`, then `sumDigits B M = 0`. -/
theorem sumDigits_eq_zero_of_isCoprime {Fq : Type*} [Field Fq] [Finite Fq]
    {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (hcop : IsCoprime M (B * (B - 1))) :
    sumDigits B M = 0 := by
  obtain ⟨hcopB, hcopB1⟩ := IsCoprime.mul_right_iff.mp hcop
  set T : ℕ := recipPeriod B M
  set K : Fq[X] := recipQuot B M
  set c : ℕ → Fq[X] := qExpansionCoeff B K
  have hK_eq : K = ∑ j ∈ Finset.range T, c j * B ^ j :=
    recipQuot_eq_sum_qExpansionCoeff hB hM hcopB
  have hS_eq : sumDigits B M = ∑ j ∈ Finset.range T, c j :=
    sumDigits_eq_sum_qExpansionCoeff hB hM hcopB
  have hdvd_diff : (B - 1) ∣ (K - sumDigits B M) := by
    have hdiff : K - sumDigits B M = ∑ j ∈ Finset.range T, c j * (B ^ j - 1) := by
      rw [hK_eq, hS_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiff]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one B j) (c j)
  have hdvd_MK : (B - 1) ∣ M * K := by
    rw [mul_recipQuot_eq]
    exact sub_one_dvd_pow_sub_one B T
  have hdvd_K : (B - 1) ∣ K := hcopB1.symm.dvd_of_dvd_mul_left hdvd_MK
  have hdvd_S : (B - 1) ∣ sumDigits B M := by
    have hsub : K - (K - sumDigits B M) = sumDigits B M := sub_sub_cancel K (sumDigits B M)
    rw [← hsub]
    exact dvd_sub hdvd_K hdvd_diff
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  have h1_lt : (1 : Fq[X]).degree < B.degree := by
    rw [Polynomial.degree_one, degree_eq_natDegree hB0]
    exact WithBot.coe_lt_coe.mpr hB
  have hdeg_B1 : (B - 1).degree = B.degree :=
    Polynomial.degree_sub_eq_left_of_degree_lt h1_lt
  have hdeg_lt : (sumDigits B M).degree < (B - 1).degree := by
    rw [hdeg_B1]
    exact degree_sumDigits_lt hB hM
  exact Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_S hdeg_lt

/-- For an irreducible polynomial `P` coprime to `B * (B - 1)`, the average digit `avgDigit B P`
vanishes. -/
theorem avgDigit_eq_zero_of_irreducible {Fq : Type*} [Field Fq] [Finite Fq]
    {B P : Fq[X]} (hB : 0 < B.natDegree) (hP : Irreducible P)
    (hcop : IsCoprime P (B * (B - 1))) :
    avgDigit B P = 0 := by
  rw [avgDigit_def, sumDigits_eq_zero_of_isCoprime hB (natDegree_pos_of_irreducible hP) hcop,
    mul_zero]

/-- Complete dichotomy for irreducible `P` coprime to `B`: either `P ∣ (B - 1)`, in which case
`sumDigits B P = avgDigit B P = (B - 1) / P ≠ 0`, or `¬ (P ∣ (B - 1))`, in which case
`sumDigits B P = avgDigit B P = 0`. -/
theorem irreducible_sumDigits_and_avgDigit_dichotomy {Fq : Type*} [Field Fq] [Finite Fq]
    {B P : Fq[X]} (hB : 0 < B.natDegree) (hP : Irreducible P)
    (hcop : IsCoprime P B) :
    (P ∣ (B - 1) →
      sumDigits B P = (B - 1) / P ∧ sumDigits B P ≠ 0 ∧
      avgDigit B P = (B - 1) / P ∧ avgDigit B P ≠ 0) ∧
    (¬ (P ∣ (B - 1)) → sumDigits B P = 0 ∧ avgDigit B P = 0) := by
  have hPdeg : 0 < P.natDegree := natDegree_pos_of_irreducible hP
  constructor
  · intro hdvd
    obtain ⟨K, hK⟩ := hdvd
    have hdiv : (B - 1) / P = K := by
      rw [hK, mul_div_cancel_left₀ K hP.ne_zero]
    have hK' : B - 1 = K * P := by rw [hK, mul_comm]
    obtain ⟨hS, hSne⟩ := sumDigits_of_sub_one_eq_mul hB hPdeg hK'
    obtain ⟨hA, hAne⟩ := avgDigit_of_sub_one_eq_mul hB hP hK'
    rw [hdiv]
    exact ⟨hS, hSne, hA, hAne⟩
  · intro hndvd
    have hcopB1 : IsCoprime P (B - 1) := hP.coprime_iff_not_dvd.mpr hndvd
    have hcop' : IsCoprime P (B * (B - 1)) := hcop.mul_right hcopB1
    exact ⟨sumDigits_eq_zero_of_isCoprime hB hPdeg hcop',
      avgDigit_eq_zero_of_irreducible hB hP hcop'⟩

end VanishingTheorem

/-! ### 6. Concrete Verification Helpers, Tables 1 & 2, and Period-1 Witness -/

section ConcreteVerification

private noncomputable def polyEval {Fq : Type*} [CommSemiring Fq] : List Fq → Fq[X]
  | [] => 0
  | a :: as => C a + X * polyEval as

private def polyTrim {Fq : Type*} [Zero Fq] [DecidableEq Fq] : List Fq → List Fq
  | [] => []
  | a :: as =>
    let t := polyTrim as
    if t = [] ∧ a = 0 then [] else a :: t

private def polyAdd {Fq : Type*} [Add Fq] : List Fq → List Fq → List Fq
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a + b) :: polyAdd u v

private def polyScale {Fq : Type*} [Mul Fq] (c : Fq) : List Fq → List Fq
  | [] => []
  | a :: u => (c * a) :: polyScale c u

private def polyShift {Fq : Type*} [Zero Fq] : ℕ → List Fq → List Fq
  | 0, u => u
  | n + 1, u => 0 :: polyShift n u

private def polySub {Fq : Type*} [Ring Fq] (u v : List Fq) : List Fq :=
  polyAdd u (polyScale (-1) v)

private def polyMul {Fq : Type*} [Semiring Fq] : List Fq → List Fq → List Fq
  | [], _ => []
  | a :: u, v => polyAdd (polyScale a v) (0 :: polyMul u v)

private def polyListSum {Fq : Type*} [Zero Fq] [Add Fq] : List (List Fq) → List Fq
  | [] => []
  | u :: us => polyAdd u (polyListSum us)

private def polyDivModAux {Fq : Type*} [CommRing Fq] [DecidableEq Fq] (m : List Fq) :
    ℕ → List Fq → List Fq → List Fq × List Fq
  | 0, q, r => (q, r)
  | fuel + 1, q, r =>
    let r' := polyTrim r
    if r'.length < m.length then (q, r')
    else
      let k := r'.length - m.length
      let c := r'.getLastD 0
      let term := polyShift k [c]
      let r'' := polyTrim (polySub r' (polyShift k (polyScale c m)))
      polyDivModAux m fuel (polyAdd q term) r''

private def polyDivMod {Fq : Type*} [CommRing Fq] [DecidableEq Fq] (u m : List Fq) :
    List Fq × List Fq :=
  let u' := polyTrim u
  let m' := polyTrim m
  polyDivModAux m' (u'.length + 1) [] u'

private lemma polyEval_polyTrim {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq] (u : List Fq) :
    polyEval (polyTrim u) = polyEval u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    dsimp [polyTrim]
    split_ifs with h
    · change polyTrim as = [] ∧ a = 0 at h
      rw [polyEval, polyEval, ← ih, h.1, h.2, polyEval, map_zero, mul_zero, add_zero]
    · rw [polyEval, polyEval, ih]

private lemma polyEval_polyAdd {Fq : Type*} [CommSemiring Fq] (u v : List Fq) :
    polyEval (polyAdd u v) = polyEval u + polyEval v := by
  induction u generalizing v with
  | nil => simp [polyAdd, polyEval]
  | cons a u ih =>
    cases v with
    | nil => simp [polyAdd, polyEval]
    | cons b v =>
      rw [polyAdd, polyEval, polyEval, polyEval, ih v, map_add, mul_add]
      ring

private lemma polyEval_polyScale {Fq : Type*} [CommSemiring Fq] (c : Fq) (u : List Fq) :
    polyEval (polyScale c u) = C c * polyEval u := by
  induction u with
  | nil => simp [polyScale, polyEval]
  | cons a u ih =>
    rw [polyScale, polyEval, polyEval, ih, map_mul]
    ring

private lemma polyEval_polyShift {Fq : Type*} [CommSemiring Fq] (n : ℕ) (u : List Fq) :
    polyEval (polyShift n u) = X ^ n * polyEval u := by
  induction n with
  | zero => simp [polyShift]
  | succ n ih =>
    rw [polyShift, polyEval, ih, map_zero, zero_add, pow_succ]
    ring

private lemma polyEval_polySub {Fq : Type*} [CommRing Fq] (u v : List Fq) :
    polyEval (polySub u v) = polyEval u - polyEval v := by
  rw [polySub, polyEval_polyAdd, polyEval_polyScale, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

private lemma polyEval_polyMul {Fq : Type*} [CommSemiring Fq] (u v : List Fq) :
    polyEval (polyMul u v) = polyEval u * polyEval v := by
  induction u with
  | nil => simp [polyMul, polyEval]
  | cons a u ih =>
    rw [polyMul, polyEval_polyAdd, polyEval_polyScale, polyEval, ih, polyEval, map_zero, zero_add]
    ring

private lemma polyEval_polyListSum {Fq : Type*} [CommSemiring Fq] (us : List (List Fq)) :
    polyEval (polyListSum us) = ∑ k ∈ Finset.range us.length, polyEval (us.getD k []) := by
  induction us with
  | nil => simp [polyListSum, polyEval]
  | cons u us ih =>
    rw [polyListSum, polyEval_polyAdd, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private lemma polyEval_polyDivModAux {Fq : Type*} [CommRing Fq] [DecidableEq Fq] (m : List Fq)
    (fuel : ℕ) (q r : List Fq) :
    let res := polyDivModAux m fuel q r
    polyEval res.1 * polyEval m + polyEval res.2 = polyEval q * polyEval m + polyEval r := by
  induction fuel generalizing q r with
  | zero => rfl
  | succ fuel ih =>
    dsimp [polyDivModAux]
    split_ifs with hlen
    · rw [polyEval_polyTrim]
    · set r' := polyTrim r
      set k := r'.length - m.length
      set c := r'.getLastD 0
      set term := polyShift k [c]
      set r'' := polyTrim (polySub r' (polyShift k (polyScale c m)))
      rw [ih (polyAdd q term) r'']
      have hr'' : polyEval r'' = polyEval r - X ^ k * (C c * polyEval m) := by
        rw [polyEval_polyTrim, polyEval_polySub, polyEval_polyTrim, polyEval_polyShift,
          polyEval_polyScale]
      have hterm : polyEval term = X ^ k * C c := by
        rw [polyEval_polyShift, polyEval, polyEval, mul_zero, add_zero]
      rw [polyEval_polyAdd, hterm, hr'']
      ring

private lemma polyEval_polyDivMod {Fq : Type*} [CommRing Fq] [DecidableEq Fq] (u m : List Fq) :
    let res := polyDivMod u m
    polyEval res.1 * polyEval m + polyEval res.2 = polyEval u := by
  dsimp [polyDivMod]
  have h := polyEval_polyDivModAux (polyTrim m) ((polyTrim u).length + 1) [] (polyTrim u)
  simpa [polyEval, polyEval_polyTrim] using h

private lemma polyTrim_eq_nil_of_polyEval_eq_zero {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq]
    {u : List Fq} (h : polyEval u = 0) : polyTrim u = [] := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    have ha : a = 0 := by simpa [polyEval] using congrArg (fun p : Fq[X] ↦ p.coeff 0) h
    have has : polyEval as = 0 := by
      ext n
      simpa [polyEval] using congrArg (fun p : Fq[X] ↦ p.coeff (n + 1)) h
    simp [polyTrim, ih has, ha]

private lemma polyTrim_eq_of_polyEval_eq {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq]
    {u v : List Fq} (h : polyEval u = polyEval v) : polyTrim u = polyTrim v := by
  induction u generalizing v with
  | nil =>
    exact (polyTrim_eq_nil_of_polyEval_eq_zero (by simpa [polyEval] using h.symm)).symm
  | cons a as ih =>
    cases v with
    | nil => exact polyTrim_eq_nil_of_polyEval_eq_zero (by simpa [polyEval] using h)
    | cons b bs =>
      have hab : a = b := by
        simpa [polyEval] using congrArg (fun p : Fq[X] ↦ p.coeff 0) h
      have has : polyEval as = polyEval bs := by
        ext n
        simpa [polyEval] using congrArg (fun p : Fq[X] ↦ p.coeff (n + 1)) h
      simp [polyTrim, hab, ih has]

private lemma polyTrim_idem {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq] (u : List Fq) :
    polyTrim (polyTrim u) = polyTrim u :=
  polyTrim_eq_of_polyEval_eq (polyEval_polyTrim u)

private lemma polyTrim_eq_iff {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq] (u v : List Fq) :
    polyTrim u = polyTrim v ↔ polyEval u = polyEval v :=
  ⟨fun h ↦ by rw [← polyEval_polyTrim u, ← polyEval_polyTrim v, h], polyTrim_eq_of_polyEval_eq⟩

private lemma natDegree_polyEval_lt_of_length_le {Fq : Type*} [CommSemiring Fq]
    {u : List Fq} {d : ℕ} (hd : 0 < d) (hlen : u.length ≤ d) :
    (polyEval u).natDegree < d := by
  induction u generalizing d with
  | nil => simpa [polyEval] using hd
  | cons a as ih =>
    rw [polyEval]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · simpa using hd
    · cases as with
      | nil => simpa [polyEval] using hd
      | cons b bs =>
        have hd1 : 0 < d - 1 := by simp at hlen; omega
        have hlen1 : (b :: bs).length ≤ d - 1 := by simp at hlen ⊢; omega
        have hlt := ih hd1 hlen1
        have hmul : (X * polyEval (b :: bs)).natDegree ≤
            (X : Fq[X]).natDegree + (polyEval (b :: bs)).natDegree :=
          Polynomial.natDegree_mul_le
        have hX : (X : Fq[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
        omega

private lemma natDegree_polyEval_eq_of_getLastD_ne_zero {Fq : Type*} [Field Fq]
    {u : List Fq} (hu : u.getLastD 0 ≠ 0) :
    (polyEval u).natDegree = u.length - 1 ∧ polyEval u ≠ 0 := by
  induction u with
  | nil => simp at hu
  | cons a as ih =>
    cases as with
    | nil =>
      have ha : a ≠ 0 := by simpa using hu
      simp [polyEval, ha]
    | cons b bs =>
      obtain ⟨hdeg, hnz⟩ := ih (by simpa using hu)
      have hmul_deg : (X * polyEval (b :: bs)).natDegree =
          1 + (polyEval (b :: bs)).natDegree := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hnz, Polynomial.natDegree_X]
      have hlt : (C a).natDegree < (X * polyEval (b :: bs)).natDegree := by
        rw [Polynomial.natDegree_C, hmul_deg]
        omega
      rw [polyEval, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hmul_deg, hdeg]
      refine ⟨by simp only [List.length_cons]; omega, fun h0 ↦ ?_⟩
      have hdeg0 := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hmul_deg, hdeg,
        Polynomial.natDegree_zero] at hdeg0
      simp at hdeg0

private def checkRecipLoop {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (B m : List Fq) : Bool → List Fq → List (List Fq) → Bool
  | _, r, [] => polyTrim r == polyTrim [1]
  | checkNeOne, r, d :: ds =>
    let step := polyDivMod (polyMul r B) m
    let rNext := polyTrim step.2
    (!checkNeOne || (polyTrim r != polyTrim [1])) &&
      (polyTrim step.1 == polyTrim d) &&
      (rNext.length < m.length) &&
      checkRecipLoop B m true rNext ds

private def checkRecipChain {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (B M : List Fq) (ds : List (List Fq)) : Bool :=
  let m := polyTrim M
  (1 < m.length) && (m.getLastD 0 != 0) && (!ds.isEmpty) &&
    checkRecipLoop B m false [1] ds && (polyTrim (polyListSum ds) == [])

private lemma checkRecipLoop_spec {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (B m : List Fq) (hm_last : m.getLastD 0 ≠ 0) (hm_len : 1 < m.length)
    (checkNeOne : Bool) (r : List Fq) (ds : List (List Fq)) (k : ℕ)
    (hr : polyEval r = recipRem (polyEval B) (polyEval m) k)
    (hloop : checkRecipLoop B m checkNeOne r ds = true) :
    recipRem (polyEval B) (polyEval m) (k + ds.length) = 1 ∧
      (∀ j, j < ds.length →
        recipDigit (polyEval B) (polyEval m) (k + j) = polyEval (ds.getD j [])) ∧
      (checkNeOne = true → ds ≠ [] → recipRem (polyEval B) (polyEval m) k ≠ 1) ∧
      (∀ j, 0 < j → j < ds.length → recipRem (polyEval B) (polyEval m) (k + j) ≠ 1) := by
  set B' : Fq[X] := polyEval B
  set M' : Fq[X] := polyEval m
  obtain ⟨hM_deg, hM0⟩ := natDegree_polyEval_eq_of_getLastD_ne_zero hm_last
  have hM_deg' : M'.natDegree = m.length - 1 := hM_deg
  have hM_pos : 0 < M'.natDegree := by omega
  induction ds generalizing checkNeOne r k with
  | nil =>
    dsimp [checkRecipLoop] at hloop
    rw [beq_iff_eq, polyTrim_eq_iff, polyEval, polyEval, map_one, mul_zero, add_zero] at hloop
    exact ⟨by simpa [hr] using hloop, fun _ hj ↦ by simp at hj,
      fun _ hne ↦ absurd rfl hne, fun _ _ hj ↦ by simp at hj⟩
  | cons d ds ih =>
    dsimp [checkRecipLoop] at hloop
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
      beq_iff_eq, decide_eq_true_eq] at hloop
    rcases hloop with ⟨⟨⟨hne1, hd⟩, hlen⟩, hrec⟩
    set step := polyDivMod (polyMul r B) m
    set rNext := polyTrim step.2
    have hdiv_eq : polyEval rNext + M' * polyEval step.1 = recipRem B' M' k * B' := by
      have h := polyEval_polyDivMod (polyMul r B) m
      change polyEval step.1 * M' + polyEval step.2 = polyEval (polyMul r B) at h
      rw [polyEval_polyMul, hr] at h
      rw [polyEval_polyTrim]
      linear_combination h
    have hrNext_deg : (polyEval rNext).degree < M'.degree := by
      have hlt : (polyEval rNext).natDegree < M'.natDegree := by
        rw [hM_deg']
        exact natDegree_polyEval_lt_of_length_le (by omega) (by omega)
      by_cases hr0 : polyEval rNext = 0
      · rw [hr0, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hM0)
      · rw [degree_eq_natDegree hr0, degree_eq_natDegree hM0]
        exact WithBot.coe_lt_coe.mpr hlt
    obtain ⟨hdig_eq, hrem_eq⟩ := poly_div_mod_eq_of_add_mul hM0 hdiv_eq hrNext_deg
    rw [← recipDigit_eq_mul_div] at hdig_eq
    rw [← recipRem_succ] at hrem_eq
    have hd_eval : polyEval step.1 = polyEval d := (polyTrim_eq_iff step.1 d).mp hd
    obtain ⟨ih_end, ih_dig, ih_ne_head, ih_ne_tail⟩ :=
      ih true rNext (k + 1) hrec hrem_eq.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [show k + (d :: ds).length = k + 1 + ds.length by simp only [List.length_cons]; omega]
    · intro j hj
      cases j with
      | zero => simpa [hdig_eq] using hd_eval
      | succ j =>
        rw [show k + (j + 1) = (k + 1) + j by omega]
        exact ih_dig j (by simpa using hj)
    · intro hc _
      rcases hne1 with hc0 | hne
      · simp [hc] at hc0
      · intro hr1
        apply hne
        rw [polyTrim_eq_iff, hr, hr1, polyEval, polyEval, map_one, mul_zero, add_zero]
    · intro j hj0 hj
      rcases j with _ | j
      · omega
      · rw [show k + (j + 1) = (k + 1) + j by omega]
        cases j with
        | zero =>
          have hds_ne : ds ≠ [] := by
            intro hnil
            simp [hnil] at hj
          exact ih_ne_head rfl hds_ne
        | succ j =>
          exact ih_ne_tail (j + 1) (by omega) (by simpa using hj)

private lemma quotient_pow_eq_one_iff_recipRem_eq_one {Fq : Type*} [Field Fq]
    {B M : Fq[X]} (hM : 0 < M.natDegree) (n : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {M}) B) ^ n = 1 ↔ recipRem B M n = 1 := by
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {M})), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← EuclideanDomain.mod_eq_zero]
  have hdiv := EuclideanDomain.div_add_mod (B ^ n) M
  have hsub : (recipRem B M n - 1) + M * (B ^ n / M) = B ^ n - 1 := by
    rw [recipRem_def]
    linear_combination hdiv
  have h1_lt : (1 : Fq[X]).degree < M.degree := by
    rw [Polynomial.degree_one, degree_eq_natDegree hM0]
    exact WithBot.coe_lt_coe.mpr hM
  have hrem_lt : (recipRem B M n - 1).degree < M.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_recipRem_lt B hM0 n) h1_lt)
  rw [(poly_div_mod_eq_of_add_mul hM0 hsub hrem_lt).2, sub_eq_zero]

private lemma recipChain_spec {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (B M : Fq[X]) (Bl Ml : List Fq) (ds : List (List Fq))
    (hB : B = polyEval Bl) (hM : M = polyEval Ml)
    (hchain : checkRecipChain Bl Ml ds = true) :
    0 < M.natDegree ∧ recipPeriod B M = ds.length ∧
      (List.range ds.length).map (recipDigit B M) = ds.map polyEval ∧
      sumDigits B M = 0 := by
  dsimp [checkRecipChain] at hchain
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
    beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchain
  rcases hchain with ⟨⟨⟨⟨hm_len, hm_last⟩, ⟨d₀, hd₀⟩⟩, hloop⟩, hsum0⟩
  set m := polyTrim Ml
  have hM_eq : M = polyEval m := by rw [hM, polyEval_polyTrim]
  obtain ⟨hM_deg, _⟩ := natDegree_polyEval_eq_of_getLastD_ne_zero hm_last
  have hM_pos : 0 < M.natDegree := by rw [hM_eq, hM_deg]; omega
  have hr0 : polyEval ([1] : List Fq) = recipRem (polyEval Bl) (polyEval m) 0 := by
    rw [← hB, ← hM_eq, recipRem_zero_of_natDegree_pos B hM_pos, polyEval, polyEval,
      map_one, mul_zero, add_zero]
  obtain ⟨hend, hdig, _, hne⟩ :=
    checkRecipLoop_spec Bl m hm_last hm_len false [1] ds 0 hr0 hloop
  rw [← hB, ← hM_eq] at hend hdig hne
  simp_rw [zero_add] at hend hdig hne
  have hds_pos : 0 < ds.length := List.length_pos_iff_exists_mem.mpr ⟨d₀, hd₀⟩
  have hT : recipPeriod B M = ds.length := by
    rw [recipPeriod_def, orderOf_eq_iff hds_pos]
    refine ⟨(quotient_pow_eq_one_iff_recipRem_eq_one hM_pos ds.length).mpr hend, ?_⟩
    intro k hk hk0 hpow
    exact hne k hk0 hk ((quotient_pow_eq_one_iff_recipRem_eq_one hM_pos k).mp hpow)
  have hlist : (List.range ds.length).map (recipDigit B M) = ds.map polyEval := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < ds.length := by simpa using hi1
    simpa [List.getD_eq_getElem?_getD, hi] using hdig i hi
  have hsum : sumDigits B M = 0 := by
    rw [sumDigits_def, hT]
    have hcongr : ∑ k ∈ Finset.range ds.length, recipDigit B M k =
        ∑ k ∈ Finset.range ds.length, polyEval (ds.getD k []) :=
      Finset.sum_congr rfl fun k hk ↦ hdig k (Finset.mem_range.mp hk)
    rw [hcongr, ← polyEval_polyListSum, ← polyEval_polyTrim, hsum0, polyEval]
  exact ⟨hM_pos, hT, hlist, hsum⟩

private def checkIrredZMod2 (P : List (ZMod 2)) : Bool :=
  let p := polyTrim P
  (2 ≤ p.length) && (p.length ≤ 5) && (p.getLastD 0 != 0) &&
    (p.headD 0 != 0) && (p.foldl (· + ·) 0 != 0) &&
    (let rem := polyTrim (polyDivMod p [1, 1, 1]).2
     (p.length < 5) || ((rem.length < 3) && (rem != [])))

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨n, hn⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn1 | rfl
  · rcases Nat.lt_one_iff.mp hn1 with rfl
    exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_monic_of_ne_zero {D : (ZMod 2)[X]} (hD : D ≠ 0) : D.leadingCoeff = 1 := by
  rcases zmod2_eq_zero_or_one D.leadingCoeff with h0 | h1
  · exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hD)
  · exact h1

private lemma zmod2_deg_one_cases {D : (ZMod 2)[X]} (hD : D.natDegree = 1) :
    D = X ∨ D = X + 1 := by
  have hD0 : D ≠ 0 := fun h ↦ by simp [h] at hD
  have h1 : D.coeff 1 = 1 := by
    have hl : D.coeff 1 = D.leadingCoeff := by rw [Polynomial.leadingCoeff, hD]
    rw [hl, zmod2_monic_of_ne_zero hD0]
  have hD_eq : D = C (D.coeff 0) + X := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp [h1]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by compute_degree!)]
  rcases zmod2_eq_zero_or_one (D.coeff 0) with c0 | c0
  · exact Or.inl (by rw [hD_eq, c0, map_zero, zero_add])
  · exact Or.inr (by rw [hD_eq, c0, map_one, add_comm])

private lemma zmod2_deg_two_dvd {D : (ZMod 2)[X]} (hD : D.natDegree = 2) :
    X ∣ D ∨ (X + 1) ∣ D ∨ (X ^ 2 + X + 1) ∣ D := by
  have hD0 : D ≠ 0 := fun h ↦ by simp [h] at hD
  have h2 : D.coeff 2 = 1 := by
    have hl : D.coeff 2 = D.leadingCoeff := by rw [Polynomial.leadingCoeff, hD]
    rw [hl, zmod2_monic_of_ne_zero hD0]
  have hD_eq : D = C (D.coeff 0) + C (D.coeff 1) * X + X ^ 2 := by
    ext i
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp [h2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by compute_degree!)]
  rw [hD_eq]
  rcases zmod2_eq_zero_or_one (D.coeff 0) with c0 | c0 <;>
    rcases zmod2_eq_zero_or_one (D.coeff 1) with c1 | c1 <;>
    simp only [c0, c1, map_zero, map_one]
  · exact Or.inl ⟨X, by ring⟩
  · exact Or.inl ⟨X + 1, by ring⟩
  · refine Or.inr (Or.inl ⟨X + 1, ?_⟩)
    have htwo : (2 : (ZMod 2)[X]) = 0 := map_zero C
    calc (1 : (ZMod 2)[X]) + 0 * X + X ^ 2 = (X + 1) * (X + 1) - 2 * X := by ring
      _ = (X + 1) * (X + 1) := by rw [htwo, zero_mul, sub_zero]
  · exact Or.inr (Or.inr ⟨1, by ring⟩)

private lemma eval_polyEval_zero {Fq : Type*} [CommSemiring Fq] (u : List Fq) :
    (polyEval u).eval 0 = u.headD 0 := by
  cases u with
  | nil => simp [polyEval]
  | cons a u => simp [polyEval]

private lemma eval_polyEval_one_aux {Fq : Type*} [CommSemiring Fq] (u : List Fq) (acc : Fq) :
    acc + (polyEval u).eval 1 = u.foldl (· + ·) acc := by
  induction u generalizing acc with
  | nil => simp [polyEval]
  | cons a u ih =>
    simp only [polyEval, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, one_mul, List.foldl_cons]
    rw [← add_assoc, ih (acc + a)]

private lemma irreducible_of_checkIrredZMod2 {P : (ZMod 2)[X]} {Pl : List (ZMod 2)}
    (hP : P = polyEval Pl) (hirred : checkIrredZMod2 Pl = true) :
    Irreducible P := by
  dsimp [checkIrredZMod2] at hirred
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hirred
  rcases hirred with ⟨⟨⟨⟨⟨hlen2, hlen5⟩, hp_last⟩, h0⟩, h1⟩, hquad⟩
  set p := polyTrim Pl
  have hP_eq : P = polyEval p := by rw [hP, polyEval_polyTrim]
  obtain ⟨hP_deg, hP0⟩ := natDegree_polyEval_eq_of_getLastD_ne_zero hp_last
  have hP_deg' : P.natDegree = p.length - 1 := by rw [hP_eq, hP_deg]
  have hdeg1 : 1 ≤ P.natDegree := by omega
  have hdeg4 : P.natDegree ≤ 4 := by omega
  have heval0 : P.eval 0 ≠ 0 := by rw [hP_eq, eval_polyEval_zero]; exact h0
  have heval1 : P.eval 1 ≠ 0 := by
    have hfold := eval_polyEval_one_aux p 0
    rw [zero_add] at hfold
    rw [hP_eq, hfold]
    exact h1
  have hnot_X : ¬ (X ∣ P) := fun hdvd ↦
    heval0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd Polynomial.eval_X)
  have hnot_X1 : ¬ ((X + 1) ∣ P) := fun hdvd ↦
    heval1 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by
      have htwo : (1 + 1 : ZMod 2) = 0 := rfl
      simp [htwo]))
  have hnot_quad : p.length = 5 → ¬ ((X ^ 2 + X + 1) ∣ P) := by
    intro hp5 hdvd
    rcases hquad with hlt5 | ⟨hrem_len, hrem_ne⟩
    · omega
    · set step := polyDivMod p [1, 1, 1]
      set rem := polyTrim step.2
      have hdiv_eq : polyEval p = (X ^ 2 + X + 1) * polyEval step.1 + polyEval rem := by
        have h := polyEval_polyDivMod p [1, 1, 1]
        change polyEval step.1 * polyEval [1, 1, 1] + polyEval step.2 = polyEval p at h
        have hq : polyEval ([1, 1, 1] : List (ZMod 2)) = X ^ 2 + X + 1 := by
          simp only [polyEval, map_one, mul_zero, add_zero]
          ring
        rw [hq, ← polyEval_polyTrim step.2] at h
        linear_combination -h
      have hdvd_rem : (X ^ 2 + X + 1) ∣ polyEval rem := by
        have hsub : polyEval rem = P - (X ^ 2 + X + 1) * polyEval step.1 := by
          rw [hP_eq, hdiv_eq, add_sub_cancel_left]
        rw [hsub]
        exact dvd_sub hdvd (dvd_mul_right _ _)
      have hrem_deg : (polyEval rem).degree < (X ^ 2 + X + 1 : (ZMod 2)[X]).degree := by
        have hnat : (polyEval rem).natDegree < 2 :=
          natDegree_polyEval_lt_of_length_le (by omega) (by omega)
        have hq_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        have hq0 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by
          intro h
          rw [h, Polynomial.natDegree_zero] at hq_deg
          omega
        by_cases hr0 : polyEval rem = 0
        · rw [hr0, Polynomial.degree_zero]
          exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hq0)
        · rw [degree_eq_natDegree hr0, degree_eq_natDegree hq0, hq_deg]
          exact WithBot.coe_lt_coe.mpr hnat
      have hrem0 : polyEval rem = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_rem hrem_deg
      have hrem_nil := polyTrim_eq_nil_of_polyEval_eq_zero hrem0
      dsimp [rem] at hrem_nil
      rw [polyTrim_idem] at hrem_nil
      exact hrem_ne hrem_nil
  by_contra hnirr
  have hnu : ¬ IsUnit P := fun hu ↦ by
    have h0' := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hfact := not_and.mp (mt irreducible_iff.mpr hnirr) hnu
  push Not at hfact
  obtain ⟨A, C, hAC, hAu, hCu⟩ := hfact
  have hA0 : A ≠ 0 := fun h ↦ hP0 (by rw [← hP_eq, hAC, h, zero_mul])
  have hC0 : C ≠ 0 := fun h ↦ hP0 (by rw [← hP_eq, hAC, h, mul_zero])
  have hA_deg : 1 ≤ A.natDegree := by
    by_contra! h0
    have hdeg0 : A.natDegree = 0 := by omega
    exact hAu ((Polynomial.eq_one_of_monic_natDegree_zero
      (zmod2_monic_of_ne_zero hA0) hdeg0) ▸ isUnit_one)
  have hC_deg : 1 ≤ C.natDegree := by
    by_contra! h0
    have hdeg0 : C.natDegree = 0 := by omega
    exact hCu ((Polynomial.eq_one_of_monic_natDegree_zero
      (zmod2_monic_of_ne_zero hC0) hdeg0) ▸ isUnit_one)
  have hsum_deg : A.natDegree + C.natDegree = P.natDegree := by
    rw [hAC, Polynomial.natDegree_mul hA0 hC0]
  have hdvd_of_deg1 : ∀ D : (ZMod 2)[X], D ∣ P → D.natDegree = 1 → False := by
    intro D hDP hD1
    rcases zmod2_deg_one_cases hD1 with rfl | rfl
    · exact hnot_X hDP
    · exact hnot_X1 hDP
  rcases Nat.eq_or_lt_of_le hA_deg with hA1 | hA2
  · exact hdvd_of_deg1 A ⟨C, hAC⟩ hA1.symm
  · rcases Nat.eq_or_lt_of_le hC_deg with hC1 | hC2
    · exact hdvd_of_deg1 C ⟨A, by rw [hAC, mul_comm]⟩ hC1.symm
    · have hA2' : A.natDegree = 2 := by omega
      have hp5 : p.length = 5 := by omega
      rcases zmod2_deg_two_dvd hA2' with hX | hX1 | hQ
      · exact hnot_X (hX.trans ⟨C, hAC⟩)
      · exact hnot_X1 (hX1.trans ⟨C, hAC⟩)
      · exact hnot_quad hp5 (hQ.trans ⟨C, hAC⟩)

private lemma zmod2_irred_recip_row (B M : (ZMod 2)[X]) (Bl Ml : List (ZMod 2))
    (ds : List (List (ZMod 2)))
    (hB : B = polyEval Bl) (hM : M = polyEval Ml)
    (hirred : checkIrredZMod2 Ml = true)
    (hchain : checkRecipChain Bl Ml ds = true) :
    Irreducible M ∧ recipPeriod B M = ds.length ∧
      (List.range ds.length).map (recipDigit B M) = ds.map polyEval ∧
      sumDigits B M = 0 ∧ avgDigit B M = 0 := by
  obtain ⟨_, hT, hlist, hsum⟩ := recipChain_spec B M Bl Ml ds hB hM hchain
  have havg : avgDigit B M = 0 := by rw [avgDigit_def, hsum, mul_zero]
  exact ⟨irreducible_of_checkIrredZMod2 hM hirred, hT, hlist, hsum, havg⟩

private lemma zmod2_X_mul_X_sub_one :
    (X * (X - 1) : (ZMod 2)[X]) = polyEval [0, 1, 1] := by
  have hneg : (-1 : ZMod 2) = 1 := rfl
  simp only [polyEval, map_zero, map_one, mul_zero, add_zero]
  rw [sub_eq_add_neg, ← C_1, ← C_neg, hneg, C_1]
  ring

private lemma zmod2_x_irred_row (M : (ZMod 2)[X]) (Ml : List (ZMod 2))
    (ds : List (List (ZMod 2))) (hM : M = polyEval Ml)
    (hirred : checkIrredZMod2 Ml = true)
    (hchain : checkRecipChain [0, 1] Ml ds = true) :
    Irreducible M ∧ recipPeriod (X : (ZMod 2)[X]) M = ds.length ∧
      (List.range ds.length).map (recipDigit (X : (ZMod 2)[X]) M) = ds.map polyEval ∧
      sumDigits (X : (ZMod 2)[X]) M = 0 := by
  obtain ⟨h1, h2, h3, h4, _⟩ :=
    zmod2_irred_recip_row X M [0, 1] Ml ds (by simp [polyEval]) hM hirred hchain
  exact ⟨h1, h2, h3, h4⟩

private lemma zmod2_x_sub_one_irred_row (M : (ZMod 2)[X]) (Ml : List (ZMod 2))
    (ds : List (List (ZMod 2))) (hM : M = polyEval Ml)
    (hirred : checkIrredZMod2 Ml = true)
    (hchain : checkRecipChain [0, 1, 1] Ml ds = true) :
    Irreducible M ∧ recipPeriod (X * (X - 1) : (ZMod 2)[X]) M = ds.length ∧
      (List.range ds.length).map (recipDigit (X * (X - 1) : (ZMod 2)[X]) M) =
        ds.map polyEval ∧
      sumDigits (X * (X - 1) : (ZMod 2)[X]) M = 0 ∧
      avgDigit (X * (X - 1) : (ZMod 2)[X]) M = 0 :=
  zmod2_irred_recip_row _ M [0, 1, 1] Ml ds zmod2_X_mul_X_sub_one hM hirred hchain

@[simp] private lemma polyEval_digit_nil : (polyEval ([] : List (ZMod 2))) = 0 := rfl
@[simp] private lemma polyEval_digit_one : (polyEval ([1] : List (ZMod 2))) = 1 := by
  simp [polyEval]
@[simp] private lemma polyEval_digit_X : (polyEval ([0, 1] : List (ZMod 2))) = X := by
  simp [polyEval]
@[simp] private lemma polyEval_digit_X_add_one : (polyEval ([1, 1] : List (ZMod 2))) = X + 1 := by
  simp [polyEval, add_comm]

/-! #### Table 1 (`B = x` over `𝔽_2`) -/

/-- Table 1 (`B = x` over `𝔽_2`), row 1: `M = x^2 + x + 1` is irreducible with period `3`,
digits `[0, 1, 1]`, and `sumDigits = 0`. -/
theorem table1_row1 :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 2 + X + 1) = 3 ∧
      (List.range 3).map (recipDigit (X : (ZMod 2)[X]) (X ^ 2 + X + 1)) = [0, 1, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 2 + X + 1) = 0 := by
  simpa using zmod2_x_irred_row (X ^ 2 + X + 1) [1, 1, 1] [[], [1], [1]]
    (by simp only [polyEval, map_one, mul_zero, add_zero]; ring) (by decide) (by decide)

/-- Table 1 (`B = x` over `𝔽_2`), row 2: `M = x^3 + x + 1` is irreducible with period `7`,
digits `[0, 0, 1, 0, 1, 1, 1]`, and `sumDigits = 0`. -/
theorem table1_row2 :
    Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 3 + X + 1) = 7 ∧
      (List.range 7).map (recipDigit (X : (ZMod 2)[X]) (X ^ 3 + X + 1)) =
        [0, 0, 1, 0, 1, 1, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 3 + X + 1) = 0 := by
  simpa using zmod2_x_irred_row (X ^ 3 + X + 1) [1, 1, 0, 1]
    [[], [], [1], [], [1], [1], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 1 (`B = x` over `𝔽_2`), row 3: `M = x^3 + x^2 + 1` is irreducible with period `7`,
digits `[0, 0, 1, 1, 1, 0, 1]`, and `sumDigits = 0`. -/
theorem table1_row3 :
    Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1) = 7 ∧
      (List.range 7).map (recipDigit (X : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1)) =
        [0, 0, 1, 1, 1, 0, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1) = 0 := by
  simpa using zmod2_x_irred_row (X ^ 3 + X ^ 2 + 1) [1, 0, 1, 1]
    [[], [], [1], [1], [1], [], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 1 (`B = x` over `𝔽_2`), row 4: `M = x^4 + x^3 + 1` is irreducible with period `15`,
digits `[0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1]`, and `sumDigits = 0`. -/
theorem table1_row4 :
    Irreducible (X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1) = 15 ∧
      (List.range 15).map (recipDigit (X : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1)) =
        [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1) = 0 := by
  simpa using zmod2_x_irred_row (X ^ 4 + X ^ 3 + 1) [1, 0, 0, 1, 1]
    [[], [], [], [1], [1], [1], [1], [], [1], [], [1], [1], [], [], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 1 (`B = x` over `𝔽_2`), row 5: `M = x^4 + x + 1` is irreducible with period `15`,
digits `[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1]`, and `sumDigits = 0`. -/
theorem table1_row5 :
    Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 4 + X + 1) = 15 ∧
      (List.range 15).map (recipDigit (X : (ZMod 2)[X]) (X ^ 4 + X + 1)) =
        [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 4 + X + 1) = 0 := by
  simpa using zmod2_x_irred_row (X ^ 4 + X + 1) [1, 1, 0, 0, 1]
    [[], [], [], [1], [], [], [1], [1], [], [1], [], [1], [1], [1], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 1 (`B = x` over `𝔽_2`), row 6: `M = x^4 + x^3 + x^2 + x + 1` is irreducible with period
`5`, digits `[0, 0, 0, 1, 1]`, and `sumDigits = 0`. -/
theorem table1_row6 :
    Irreducible (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 5 ∧
      (List.range 5).map (recipDigit (X : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
        [0, 0, 0, 1, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 0 := by
  simpa using zmod2_x_irred_row (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) [1, 1, 1, 1, 1]
    [[], [], [], [1], [1]]
    (by simp only [polyEval, map_one, mul_zero, add_zero]; ring) (by decide) (by decide)

/-- Table 1 (`B = x` over `𝔽_2`), row 7: `M = x^4 + x^2 + 1 = (x^2 + x + 1)^2` is reducible with
period `6`, digits `[0, 0, 0, 1, 0, 1]`, and `sumDigits = 0`. -/
theorem table1_row7 :
    ¬ Irreducible (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
      (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) = (X ^ 2 + X + 1) ^ 2 ∧
      recipPeriod (X : (ZMod 2)[X]) (X ^ 4 + X ^ 2 + 1) = 6 ∧
      (List.range 6).map (recipDigit (X : (ZMod 2)[X]) (X ^ 4 + X ^ 2 + 1)) =
        [0, 0, 0, 1, 0, 1] ∧
      sumDigits (X : (ZMod 2)[X]) (X ^ 4 + X ^ 2 + 1) = 0 := by
  have hsq : (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) = (X ^ 2 + X + 1) ^ 2 := by
    have h := congrArg polyEval (by decide :
      polyTrim ([1, 0, 1, 0, 1] : List (ZMod 2)) = polyTrim (polyMul [1, 1, 1] [1, 1, 1]))
    rw [polyEval_polyTrim, polyEval_polyTrim, polyEval_polyMul] at h
    have hL : polyEval ([1, 0, 1, 0, 1] : List (ZMod 2)) = X ^ 4 + X ^ 2 + 1 := by
      simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring
    have hR : polyEval ([1, 1, 1] : List (ZMod 2)) = X ^ 2 + X + 1 := by
      simp only [polyEval, map_one, mul_zero, add_zero]; ring
    rw [hL, hR, ← sq] at h
    exact h
  have hnirr : ¬ Irreducible (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) := by
    rw [hsq, sq]
    have hnu : ¬ IsUnit (X ^ 2 + X + 1 : (ZMod 2)[X]) := fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      omega
    intro hirr
    rcases (irreducible_iff.mp hirr).2 rfl with hu | hu <;> exact hnu hu
  obtain ⟨_, hT, hlist, hsum⟩ := recipChain_spec (X : (ZMod 2)[X]) (X ^ 4 + X ^ 2 + 1)
    [0, 1] [1, 0, 1, 0, 1] [[], [], [], [1], [], [1]]
    (by simp [polyEval]) (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide)
  exact ⟨hnirr, hsq, hT, by simpa using hlist, hsum⟩

/-! #### Table 2 (`B = x(x - 1)` over `𝔽_2`) -/

/-- Table 2 (`B = x(x - 1)` over `𝔽_2`), row 1: `P = x^3 + x + 1` is irreducible with period `7`,
digits `[0, x, 1, x, x + 1, x + 1, 1]`, `sumDigits = 0`, and `avgDigit = 0`. -/
theorem table2_row1 :
    Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X + 1) = 7 ∧
      (List.range 7).map (recipDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X + 1)) =
        [0, X, 1, X, X + 1, X + 1, 1] ∧
      sumDigits (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X + 1) = 0 ∧
      avgDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X + 1) = 0 := by
  simpa using zmod2_x_sub_one_irred_row (X ^ 3 + X + 1) [1, 1, 0, 1]
    [[], [0, 1], [1], [0, 1], [1, 1], [1, 1], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 2 (`B = x(x - 1)` over `𝔽_2`), row 2: `P = x^3 + x^2 + 1` is irreducible with period
`7`, digits `[0, x + 1, 1, x + 1, x, x, 1]`, `sumDigits = 0`, and `avgDigit = 0`. -/
theorem table2_row2 :
    Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1) = 7 ∧
      (List.range 7).map (recipDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1)) =
        [0, X + 1, 1, X + 1, X, X, 1] ∧
      sumDigits (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1) = 0 ∧
      avgDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1) = 0 := by
  simpa using zmod2_x_sub_one_irred_row (X ^ 3 + X ^ 2 + 1) [1, 0, 1, 1]
    [[], [1, 1], [1], [1, 1], [0, 1], [0, 1], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 2 (`B = x(x - 1)` over `𝔽_2`), row 3: `P = x^4 + x^3 + 1` is irreducible with period
`15`, digits `[0, 1, x + 1, 1, 1, x, x, 0, x + 1, 0, x, x + 1, x + 1, x, 1]`, `sumDigits = 0`,
and `avgDigit = 0`. -/
theorem table2_row3 :
    Irreducible (X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1) = 15 ∧
      (List.range 15).map (recipDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1)) =
        [0, 1, X + 1, 1, 1, X, X, 0, X + 1, 0, X, X + 1, X + 1, X, 1] ∧
      sumDigits (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1) = 0 ∧
      avgDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + 1) = 0 := by
  simpa using zmod2_x_sub_one_irred_row (X ^ 4 + X ^ 3 + 1) [1, 0, 0, 1, 1]
    [[], [1], [1, 1], [1], [1], [0, 1], [0, 1], [], [1, 1], [], [0, 1],
      [1, 1], [1, 1], [0, 1], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 2 (`B = x(x - 1)` over `𝔽_2`), row 4: `P = x^4 + x + 1` is irreducible with period `3`,
digits `[0, 1, 1]`, `sumDigits = 0`, and `avgDigit = 0`. -/
theorem table2_row4 :
    Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X + 1) = 3 ∧
      (List.range 3).map (recipDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X + 1)) = [0, 1, 1] ∧
      sumDigits (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X + 1) = 0 ∧
      avgDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X + 1) = 0 := by
  simpa using zmod2_x_sub_one_irred_row (X ^ 4 + X + 1) [1, 1, 0, 0, 1]
    [[], [1], [1]]
    (by simp only [polyEval, map_zero, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-- Table 2 (`B = x(x - 1)` over `𝔽_2`), row 5: `P = x^4 + x^3 + x^2 + x + 1` is irreducible with
period `15`, digits `[0, 1, x, 1, 1, x + 1, x + 1, 0, x, 0, x + 1, x, x, x + 1, 1]`,
`sumDigits = 0`, and `avgDigit = 0`. -/
theorem table2_row5 :
    Irreducible (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      recipPeriod (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 15 ∧
      (List.range 15).map
        (recipDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
        [0, 1, X, 1, 1, X + 1, X + 1, 0, X, 0, X + 1, X, X, X + 1, 1] ∧
      sumDigits (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 0 ∧
      avgDigit (X * (X - 1) : (ZMod 2)[X]) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 0 := by
  simpa using zmod2_x_sub_one_irred_row (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) [1, 1, 1, 1, 1]
    [[], [1], [0, 1], [1], [1], [1, 1], [1, 1], [], [0, 1], [], [1, 1],
      [0, 1], [0, 1], [1, 1], [1]]
    (by simp only [polyEval, map_one, mul_zero, add_zero]; ring)
    (by decide) (by decide)

/-! #### Period-One Non-Vanishing Witness over `𝔽_3` -/

/-- Non-vanishing period-1 witness over `𝔽_3` with `B = x^2` and `P = x + 1`: `P` is irreducible,
`recipPeriod B P = 1`, `sumDigits B P = x - 1 ≠ 0`, and `avgDigit B P = x - 1`. -/
theorem period_one_nonvanishing_witness_zmod3 :
    Irreducible (X + 1 : (ZMod 3)[X]) ∧
      recipPeriod (X ^ 2 : (ZMod 3)[X]) (X + 1) = 1 ∧
      sumDigits (X ^ 2 : (ZMod 3)[X]) (X + 1) = X - 1 ∧
      sumDigits (X ^ 2 : (ZMod 3)[X]) (X + 1) ≠ 0 ∧
      avgDigit (X ^ 2 : (ZMod 3)[X]) (X + 1) = X - 1 := by
  have hB : 0 < (X ^ 2 : (ZMod 3)[X]).natDegree := by simp
  have hP : Irreducible (X + 1 : (ZMod 3)[X]) :=
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (1 : ZMod 3))
  have hPdeg : 0 < (X + 1 : (ZMod 3)[X]).natDegree := natDegree_pos_of_irreducible hP
  have hK : (X ^ 2 : (ZMod 3)[X]) - 1 = (X - 1) * (X + 1) := by ring
  have hT : recipPeriod (X ^ 2 : (ZMod 3)[X]) (X + 1) = 1 :=
    recipPeriod_eq_one_of_dvd_sub_one ⟨X - 1, by rw [mul_comm, ← hK]⟩
  obtain ⟨hS, hSne⟩ := sumDigits_of_sub_one_eq_mul hB hPdeg hK
  obtain ⟨hA, _⟩ := avgDigit_of_sub_one_eq_mul hB hP hK
  exact ⟨hP, hT, hS, hSne, hA⟩

end ConcreteVerification

end Papers.arxiv_2108_10142
