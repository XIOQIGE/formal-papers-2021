module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
"Integration in semirings", arXiv:2110.00245 (v1), https://arxiv.org/abs/2110.00245.
Original paper copyright (c) 2021 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2110_00245.IntegralSemiring

import Papers.arxiv_2110_00245.IntegrationRules

/-!
# Formal Polynomial Derivation, Integral Sets, and Characteristic Dichotomy

This module formalizes the polynomial derivation example and its multiplicative-closure
characterization from Ivan Chajda and Helmut Länger, *Integration in semirings*
(arXiv:2110.00245v1).

Over any commutative semiring `R`, the formal derivative on `R[X]` defines a bundled semiring
derivation `SemiringDerivation.polyDeriv R`. Specializing to a field `F`, we determine the set of
integrable polynomials $\mathrm{Int}_d(F[X])$, the constant subring $\mathrm{Const}_d(F[X])$, the
inclusion $\mathrm{Const}_d(F[X]) \subseteq \mathrm{Int}_d(F[X])$, and the integral sets $I_d(q)$
both in characteristic zero and in positive characteristic `p`. Finally, we prove that
$\mathrm{Int}_d(F[X])$ is closed under multiplication if and only if
$\mathrm{char}(F) \in \{0, 2\}$, yielding `NonUnitalSemiring` structures on
`(polyDeriv F).IntegralFamily` in characteristics `0` and `2`, an explicit counterexample witness
in odd prime characteristic `p ≥ 3`, and concrete integration-by-parts and additivity checks on
`ℚ[X]`.

## Main declarations

- `SemiringDerivation.polyDeriv`, `SemiringDerivation.polyDeriv_sum_range`: the formal derivative
  on `R[X]` as a `SemiringDerivation` and its explicit action on finite polynomial sums
  $\sum_{i=0}^n a_i X^i$.
- `SemiringDerivation.polyAntideriv`, `SemiringDerivation.polyDeriv_polyAntideriv`: canonical
  support-summed antiderivative $\sum_{i \in \mathrm{supp}(q)} \frac{q_i}{i+1} X^{i+1}$ over a
  field `F`, avoiding division by zero at vanishing coefficients.
- `SemiringDerivation.polyDeriv_integrableSet_of_charZero`,
  `SemiringDerivation.polyDeriv_integrableSet_of_charP`,
  `SemiringDerivation.polyDeriv_integrableSet_of_charP_modEq`: characterization of
  $\mathrm{Int}_d(F[X])$ in characteristic zero and characteristic `p`.
- `SemiringDerivation.polyDeriv_constSet_of_charZero`,
  `SemiringDerivation.polyDeriv_constSet_of_charP`,
  `SemiringDerivation.polyDeriv_constSet_of_charP_modEq`,
  `SemiringDerivation.polyDeriv_constSet_subset_integrableSet`: characterization of
  $\mathrm{Const}_d(F[X])$ and the inclusion
  $\mathrm{Const}_d(F[X]) \subseteq \mathrm{Int}_d(F[X])$.
- `SemiringDerivation.polyDeriv_integralSet_sum_of_charZero`,
  `SemiringDerivation.polyDeriv_integralSet_of_mem_integrableSet`,
  `SemiringDerivation.polyDeriv_integralSet_charTwo_ne_add_const`: the `d`-integral sets $I_d(q)$
  in characteristic zero, over an arbitrary field via cosets of $\mathrm{Const}_d(F[X])$, and a
  characteristic-`2` counterexample showing that $I_d(0)$ over `ZMod 2` strictly contains the set
  of constant polynomials.
- `SemiringDerivation.polyDeriv_integrableSet_of_charTwo`,
  `SemiringDerivation.polyDeriv_integrableSet_mul_subset_of_charZero`,
  `SemiringDerivation.polyDeriv_integrableSet_mul_subset_of_charTwo`,
  `SemiringDerivation.polyDeriv_oddPrime_witness`,
  `SemiringDerivation.polyDeriv_integrableSet_mul_subset_iff_charP`,
  `SemiringDerivation.polyDeriv_integrableSet_mul_subset_iff`: characterization of when
  $\mathrm{Int}_d(F[X])$ is closed under multiplication ($\mathrm{char}(F) \in \{0, 2\}$).
- `SemiringDerivation.polyIntegralSemiringOfCharZero`,
  `SemiringDerivation.polyIntegralSemiringOfCharTwo`: induced `NonUnitalSemiring` structures on
  `(polyDeriv F).IntegralFamily` in characteristics `0` and `2`.
- `SemiringDerivation.polyDeriv_rat_parts_X_mul_X`,
  `SemiringDerivation.polyDeriv_rat_integralSet_X_add_one`: concrete integration-by-parts and
  integral-set additivity verifications on `ℚ[X]`.

## Source correspondence

- Example 4 (`main.tex`, lines 188–210): `SemiringDerivation.polyDeriv`,
  `SemiringDerivation.polyDeriv_sum_range`,
  `SemiringDerivation.polyDeriv_integrableSet_of_charZero`,
  `SemiringDerivation.polyDeriv_integrableSet_of_charP`,
  `SemiringDerivation.polyDeriv_integrableSet_of_charP_modEq`,
  `SemiringDerivation.polyAntideriv`,
  `SemiringDerivation.polyDeriv_polyAntideriv`,
  `SemiringDerivation.polyDeriv_integralSet_sum_of_charZero`,
  `SemiringDerivation.polyDeriv_integralSet_of_mem_integrableSet`,
  `SemiringDerivation.polyDeriv_constSet_of_charZero`,
  `SemiringDerivation.polyDeriv_constSet_of_charP`,
  `SemiringDerivation.polyDeriv_constSet_of_charP_modEq`,
  `SemiringDerivation.polyDeriv_constSet_subset_integrableSet`.
- Multiplicative closure of $\mathrm{Int}_d(F[x])$ and Theorem 16 / condition (1)
  instantiation (`main.tex`, Example 19, lines 536–548, and Theorem 16, lines 434–453):
  `SemiringDerivation.polyDeriv_integrableSet_of_charTwo`,
  `SemiringDerivation.polyDeriv_oddPrime_witness`,
  `SemiringDerivation.polyDeriv_integrableSet_mul_subset_iff_charP`,
  `SemiringDerivation.polyDeriv_integrableSet_mul_subset_iff`,
  `SemiringDerivation.polyIntegralSemiringOfCharZero`,
  `SemiringDerivation.polyIntegralSemiringOfCharTwo`.

## Formalization notes

- Positive-characteristic note for `arXiv:2110.00245v1`, Example 4 (`main.tex`, line 201): the
  displayed formula
  $I_d(\sum_{i=0}^n a_i x^i) = \{\sum_{i=0}^n \frac{a_i}{i+1} x^{i+1} + b \mid b \in F\}$ for
  $\sum_{i=0}^n a_i x^i \in \mathrm{Int}_d(F[x])$ holds verbatim when $\mathrm{char}(F) = 0$
  (`SemiringDerivation.polyDeriv_integralSet_sum_of_charZero`), whereas in positive characteristic
  $p$, $\mathrm{Const}_d(F[x]) = F[x^p]$ (as recorded on line 205 of `main.tex`), so $I_d(q)$ is
  a coset of $\mathrm{Const}_d(F[x])$ rather than of $F$ (for instance, for $F = \mathbb{F}_2$,
  $n = 0$, and $a_0 = 0$, the denominator $0 + 1 = 1$ is nonzero in $F$ and
  $x^2 \in I_d(0) \setminus \{b \mid b \in \mathbb{F}_2\}$, proved in
  `SemiringDerivation.polyDeriv_integralSet_charTwo_ne_add_const`). In addition, when $p > 0$ and
  $n \ge p - 1$, indices with $i \equiv -1 \pmod p$ have $a_i = 0$ and $i + 1 = 0$ in $F$;
  summing over `q.support` (`SemiringDerivation.polyAntideriv`) avoids undefined $0 / 0$ terms and
  yields the general-characteristic formula
  `SemiringDerivation.polyDeriv_integralSet_of_mem_integrableSet`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial Pointwise

namespace Papers.arxiv_2110_00245

namespace SemiringDerivation

section FormalDerivative

/-- The formal polynomial derivative `Polynomial.derivative` on `R[X]` over a commutative semiring
`R`, bundled as a `SemiringDerivation`. -/
noncomputable def polyDeriv (R : Type*) [CommSemiring R] : SemiringDerivation R[X] where
  toAddMonoidHom := Polynomial.derivative.toAddMonoidHom
  leibniz' _ _ := Polynomial.derivative_mul

/-- Explicit definition of `SemiringDerivation.polyDeriv`. -/
theorem polyDeriv_def (R : Type*) [CommSemiring R] :
    polyDeriv R =
      { toAddMonoidHom := Polynomial.derivative.toAddMonoidHom
        leibniz' := fun _ _ ↦ Polynomial.derivative_mul } :=
  rfl

/-- Applying `SemiringDerivation.polyDeriv R` to `p : R[X]` computes `Polynomial.derivative p`. -/
@[simp, grind =]
theorem polyDeriv_apply {R : Type*} [CommSemiring R] (p : R[X]) :
    polyDeriv R p = Polynomial.derivative p :=
  rfl

/-- Action of `SemiringDerivation.polyDeriv R` on a finite polynomial sum
$\sum_{i=0}^n a_i X^i = \sum_{i=1}^n i a_i X^{i-1}$ over any commutative semiring `R`. -/
theorem polyDeriv_sum_range {R : Type*} [CommSemiring R] (n : ℕ) (a : ℕ → R) :
    polyDeriv R (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) =
      ∑ i ∈ Finset.Icc 1 n, C ((i : R) * a i) * X ^ (i - 1) := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by
    simp
  rw [polyDeriv_apply, derivative_sum, hrange, Finset.sum_insert h0]
  simp only [pow_zero, mul_one, derivative_C, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_C_mul_X_pow, mul_comm (a i)]

end FormalDerivative

section FieldIntegralsAndConstants

/-- Canonical support-summed formal antiderivative of a polynomial `q : F[X]` over a field `F`,
defined by $\sum_{i \in \mathrm{supp}(q)} \frac{q_i}{i + 1} X^{i + 1}$ with zero constant term.
Summing over `q.support` ensures that when `q` is integrable, every denominator `(i + 1 : F)` in
the sum is nonzero in `F`. -/
noncomputable def polyAntideriv {F : Type*} [Field F] (q : F[X]) : F[X] :=
  ∑ i ∈ q.support, C (q.coeff i / ((i + 1 : ℕ) : F)) * X ^ (i + 1)

/-- Explicit definition of `SemiringDerivation.polyAntideriv`. -/
theorem polyAntideriv_def {F : Type*} [Field F] (q : F[X]) :
    polyAntideriv q = ∑ i ∈ q.support, C (q.coeff i / ((i + 1 : ℕ) : F)) * X ^ (i + 1) :=
  rfl

/-- The canonical antiderivative of the zero polynomial is `0`. -/
@[simp, grind =]
theorem polyAntideriv_zero {F : Type*} [Field F] : polyAntideriv (0 : F[X]) = 0 := by
  simp [polyAntideriv]

private lemma polyDeriv_polyAntideriv_of_forall_coeff {F : Type*} [Field F] {q : F[X]}
    (hq : ∀ i : ℕ, ((i + 1 : ℕ) : F) = 0 → q.coeff i = 0) :
    polyDeriv F (polyAntideriv q) = q := by
  rw [polyDeriv_apply, polyAntideriv_def, derivative_sum]
  conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcoeff : q.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hcast_ne : ((i + 1 : ℕ) : F) ≠ 0 := fun h0 ↦ hcoeff (hq i h0)
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, div_mul_cancel₀ _ hcast_ne]

private lemma mem_polyDeriv_integrableSet_iff_coeff {F : Type*} [Field F] {q : F[X]} :
    q ∈ (polyDeriv F).integrableSet ↔
      ∀ i : ℕ, ((i + 1 : ℕ) : F) = 0 → q.coeff i = 0 := by
  rw [mem_integrableSet_iff_exists]
  constructor
  · rintro ⟨P, rfl⟩ i hi
    rw [polyDeriv_apply, coeff_derivative, ← Nat.cast_add_one, hi, mul_zero]
  · intro hq
    exact ⟨polyAntideriv q, polyDeriv_polyAntideriv_of_forall_coeff hq⟩

/-- For every integrable polynomial `q ∈ (polyDeriv F).integrableSet` over a field `F`, the
canonical antiderivative `polyAntideriv q` differentiates to `q`. -/
theorem polyDeriv_polyAntideriv {F : Type*} [Field F] {q : F[X]}
    (hq : q ∈ (polyDeriv F).integrableSet) :
    polyDeriv F (polyAntideriv q) = q :=
  polyDeriv_polyAntideriv_of_forall_coeff (mem_polyDeriv_integrableSet_iff_coeff.mp hq)

/-- Over a field `F` of characteristic zero, every polynomial in `F[X]` is integrable with respect
to `polyDeriv F`: $\mathrm{Int}_d(F[X]) = F[X]$. -/
theorem polyDeriv_integrableSet_of_charZero (F : Type*) [Field F] [CharZero F] :
    (polyDeriv F).integrableSet = Set.univ := by
  ext q
  simp only [mem_polyDeriv_integrableSet_iff_coeff, Set.mem_univ, iff_true]
  intro i hi
  exact False.elim (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i) hi)

/-- Over a field `F` of characteristic `p`, a polynomial `q : F[X]` belongs to
$\mathrm{Int}_d(F[X])$ if and only if `q.coeff i = 0` whenever `p ∣ (i + 1)`. -/
theorem polyDeriv_integrableSet_of_charP (F : Type*) [Field F] (p : ℕ) [CharP F p] :
    (polyDeriv F).integrableSet = {q : F[X] | ∀ i : ℕ, p ∣ (i + 1) → q.coeff i = 0} := by
  ext q
  simp only [mem_polyDeriv_integrableSet_iff_coeff, Set.mem_ofPred_eq,
    CharP.cast_eq_zero_iff F p]

/-- Over a field `F` of characteristic `p`, a polynomial `q : F[X]` belongs to
$\mathrm{Int}_d(F[X])$ if and only if `q.coeff i = 0` whenever $i \equiv -1 \pmod p$. -/
theorem polyDeriv_integrableSet_of_charP_modEq (F : Type*) [Field F] (p : ℕ) [CharP F p] :
    (polyDeriv F).integrableSet =
      {q : F[X] | ∀ i : ℕ, (i : ℤ) ≡ -1 [ZMOD (p : ℤ)] → q.coeff i = 0} := by
  rw [polyDeriv_integrableSet_of_charP F p]
  ext q
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ imp_congr_left ?_
  rw [Int.modEq_iff_dvd]
  have hsub : (-1 : ℤ) - (i : ℤ) = -(((i + 1 : ℕ) : ℤ)) := by push_cast; ring
  rw [hsub, Int.dvd_neg, Int.ofNat_dvd]

/-- Over a field `F` of characteristic zero, the set $\mathrm{Const}_d(F[X])$ of constants of
`polyDeriv F` is the set `Set.range Polynomial.C` of constant polynomials. -/
theorem polyDeriv_constSet_of_charZero (F : Type*) [Field F] [CharZero F] :
    (polyDeriv F).constSet = Set.range Polynomial.C := by
  ext q
  simp only [mem_constSet_iff, polyDeriv_apply, Set.mem_range]
  constructor
  · intro hq
    refine ⟨q.coeff 0, ?_⟩
    have hsucc : ∀ j : ℕ, q.coeff (j + 1) = 0 := by
      intro j
      have hcoeff : (derivative q).coeff j = 0 := by rw [hq, coeff_zero]
      rw [coeff_derivative, ← Nat.cast_add_one, mul_eq_zero] at hcoeff
      exact hcoeff.resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    by_cases hq0 : q.coeff 0 = 0
    · have hsum : q = 0 := by
        calc
          q = ∑ i ∈ q.support, C (q.coeff i) * X ^ i := q.as_sum_support_C_mul_X_pow
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            cases i with
            | zero => rw [hq0, map_zero, zero_mul]
            | succ j => rw [hsucc j, map_zero, zero_mul]
      rw [hq0, map_zero, hsum]
    · have hsupp : q.support = {0} := by
        ext i
        simp only [Polynomial.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hi
          cases i with
          | zero => rfl
          | succ j => exact False.elim (hi (hsucc j))
        · intro hi
          subst hi
          exact hq0
      calc
        C (q.coeff 0) = ∑ i ∈ ({0} : Finset ℕ), C (q.coeff i) * X ^ i := by
          rw [Finset.sum_singleton, pow_zero, mul_one]
        _ = ∑ i ∈ q.support, C (q.coeff i) * X ^ i := by rw [hsupp]
        _ = q := q.as_sum_support_C_mul_X_pow.symm
  · rintro ⟨b, rfl⟩
    exact derivative_C

private lemma polynomial_eq_zero_iff_coeff {F : Type*} [Field F] (p : F[X]) :
    p = 0 ↔ ∀ i : ℕ, p.coeff i = 0 := by
  constructor
  · intro hp i
    rw [hp, coeff_zero]
  · intro hp
    calc
      p = ∑ i ∈ p.support, C (p.coeff i) * X ^ i := p.as_sum_support_C_mul_X_pow
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hp i, map_zero, zero_mul]

private lemma mem_polyDeriv_constSet_iff_coeff {F : Type*} [Field F] {q : F[X]} :
    q ∈ (polyDeriv F).constSet ↔ ∀ i : ℕ, (i : F) ≠ 0 → q.coeff i = 0 := by
  rw [mem_constSet_iff, polyDeriv_apply, polynomial_eq_zero_iff_coeff]
  simp only [coeff_derivative, ← Nat.cast_add_one, mul_eq_zero]
  constructor
  · intro h i hi
    cases i with
    | zero => exact False.elim (hi Nat.cast_zero)
    | succ j => exact (h j).resolve_right hi
  · intro h j
    by_cases hj : ((j + 1 : ℕ) : F) = 0
    · exact Or.inr hj
    · exact Or.inl (h (j + 1) hj)

/-- Over a field `F` of characteristic `p`, a polynomial `q : F[X]` belongs to
$\mathrm{Const}_d(F[X])$ if and only if `q.coeff i = 0` whenever `¬ (p ∣ i)`. -/
theorem polyDeriv_constSet_of_charP (F : Type*) [Field F] (p : ℕ) [CharP F p] :
    (polyDeriv F).constSet = {q : F[X] | ∀ i : ℕ, ¬ (p ∣ i) → q.coeff i = 0} := by
  ext q
  simp only [mem_polyDeriv_constSet_iff_coeff, Set.mem_ofPred_eq, ne_eq,
    CharP.cast_eq_zero_iff F p]

/-- Over a field `F` of characteristic `p`, a polynomial `q : F[X]` belongs to
$\mathrm{Const}_d(F[X])$ if and only if `q.coeff i = 0` whenever $i \not\equiv 0 \pmod p$. -/
theorem polyDeriv_constSet_of_charP_modEq (F : Type*) [Field F] (p : ℕ) [CharP F p] :
    (polyDeriv F).constSet =
      {q : F[X] | ∀ i : ℕ, ¬ ((i : ℤ) ≡ 0 [ZMOD (p : ℤ)]) → q.coeff i = 0} := by
  rw [polyDeriv_constSet_of_charP F p]
  ext q
  simp only [Set.mem_ofPred_eq, Int.modEq_zero_iff_dvd, Int.ofNat_dvd]

/-- Over any field `F` and any integrable polynomial `q ∈ (polyDeriv F).integrableSet`, the
`d`-integral set $I_d(q)$ is the coset of `(polyDeriv F).constSet` translated by `polyAntideriv q`:
$I_d(q) = \{\mathrm{polyAntideriv}(q) + c \mid c \in \mathrm{Const}_d(F[X])\}$. -/
theorem polyDeriv_integralSet_of_mem_integrableSet {F : Type*} [Field F] {q : F[X]}
    (hq : q ∈ (polyDeriv F).integrableSet) :
    (polyDeriv F).integralSet q = {polyAntideriv q + c | c ∈ (polyDeriv F).constSet} := by
  ext P
  simp only [mem_integralSet_iff, Set.mem_ofPred_eq, mem_constSet_iff]
  constructor
  · intro hP
    refine ⟨P - polyAntideriv q, ?_, add_sub_cancel _ _⟩
    rw [polyDeriv_apply, derivative_sub, ← polyDeriv_apply, ← polyDeriv_apply, hP,
      polyDeriv_polyAntideriv hq, sub_self]
  · rintro ⟨c, hc, rfl⟩
    rw [map_add, polyDeriv_polyAntideriv hq, hc, add_zero]

/-- Over a field `F` of characteristic zero, the `d`-integral set of any finite polynomial sum
$\sum_{i=0}^n a_i X^i$ is given explicitly by
$\{\sum_{i=0}^n \frac{a_i}{i+1} X^{i+1} + b \mid b \in F\}$. -/
theorem polyDeriv_integralSet_sum_of_charZero {F : Type*} [Field F] [CharZero F]
    (n : ℕ) (a : ℕ → F) :
    (polyDeriv F).integralSet (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) =
      {(∑ i ∈ Finset.range (n + 1), C (a i / ((i + 1 : ℕ) : F)) * X ^ (i + 1)) + C b | b : F} := by
  set P₀ : F[X] := ∑ i ∈ Finset.range (n + 1), C (a i / ((i + 1 : ℕ) : F)) * X ^ (i + 1)
  have hP₀ : polyDeriv F P₀ = ∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i := by
    rw [polyDeriv_apply, derivative_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : ((i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, div_mul_cancel₀ _ hne]
  ext P
  simp only [mem_integralSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hP
    have hconst : P - P₀ ∈ (polyDeriv F).constSet := by
      rw [mem_constSet_iff, polyDeriv_apply, derivative_sub, ← polyDeriv_apply,
        ← polyDeriv_apply, hP, hP₀, sub_self]
    rw [polyDeriv_constSet_of_charZero F] at hconst
    obtain ⟨b, hb⟩ := hconst
    exact ⟨b, by rw [hb, add_sub_cancel]⟩
  · rintro ⟨b, rfl⟩
    rw [map_add, hP₀, polyDeriv_apply, derivative_C, add_zero]

/-- Over the prime field `ZMod 2`, the zero polynomial belongs to
`(polyDeriv (ZMod 2)).integrableSet`. -/
theorem polyDeriv_charTwo_zero_mem_integrableSet :
    (0 : (ZMod 2)[X]) ∈ (polyDeriv (ZMod 2)).integrableSet :=
  (polyDeriv (ZMod 2)).zero_mem_integrableSet

/-- Over the prime field `ZMod 2` of characteristic `2`, the non-constant polynomial `X ^ 2`
belongs to the integral set `(polyDeriv (ZMod 2)).integralSet 0`. -/
theorem polyDeriv_charTwo_X_sq_mem_integralSet_zero :
    (X ^ 2 : (ZMod 2)[X]) ∈ (polyDeriv (ZMod 2)).integralSet 0 := by
  rw [mem_integralSet_iff, polyDeriv_apply, derivative_X_sq]
  have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
  rw [h2, map_zero, zero_mul]

/-- Over `ZMod 2`, for `n = 0` and `a = 0` (where the polynomial $\sum_{i=0}^0 0 \cdot X^i = 0$ is
integrable and the denominator `((0 + 1 : ℕ) : ZMod 2) = 1` is nonzero), the `d`-integral set
$I_d(0)$ is strictly larger than the set of constant polynomials
$\{\sum_{i=0}^0 \frac{0}{i+1} X^{i+1} + b \mid b \in \mathrm{ZMod}\,2\}$ because in positive
characteristic `p`, $I_d(q)$ is a coset of $\mathrm{Const}_d(F[X]) = F[X^p]$ rather than of `F`
(witnessed by `X ^ 2 ∈ I_d(0)`). -/
theorem polyDeriv_integralSet_charTwo_ne_add_const :
    (polyDeriv (ZMod 2)).integralSet (∑ i ∈ Finset.range 1, C (0 : ZMod 2) * X ^ i) ≠
      {(∑ i ∈ Finset.range 1, C ((0 : ZMod 2) / ((i + 1 : ℕ) : ZMod 2)) * X ^ (i + 1)) + C b |
        b : ZMod 2} := by
  intro h_eq
  have hmem : (X ^ 2 : (ZMod 2)[X]) ∈
      (polyDeriv (ZMod 2)).integralSet (∑ i ∈ Finset.range 1, C (0 : ZMod 2) * X ^ i) := by
    simpa using polyDeriv_charTwo_X_sq_mem_integralSet_zero
  rw [h_eq] at hmem
  rcases hmem with ⟨b, hb⟩
  simp only [Finset.range_one, Finset.sum_singleton, zero_div, map_zero, zero_mul, zero_add] at hb
  have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hb
  simp only [coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0), coeff_X_pow_self] at hcoeff
  exact zero_ne_one hcoeff

/-- Over any field `F`, every `d`-constant polynomial is `d`-integrable:
$\mathrm{Const}_d(F[X]) \subseteq \mathrm{Int}_d(F[X])$. -/
theorem polyDeriv_constSet_subset_integrableSet (F : Type*) [Field F] :
    (polyDeriv F).constSet ⊆ (polyDeriv F).integrableSet := by
  intro q hq
  rw [mem_polyDeriv_constSet_iff_coeff] at hq
  rw [mem_polyDeriv_integrableSet_iff_coeff]
  intro i hi
  refine hq i fun hi0 ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, hi0, zero_add] at hi
  exact one_ne_zero hi

end FieldIntegralsAndConstants

section MultiplicativeClosureAndSemiring

/-- Over a field `F` of characteristic `2`, a polynomial `q : F[X]` belongs to
$\mathrm{Int}_d(F[X])$ if and only if all of its odd-degree coefficients vanish
(`∀ i : ℕ, i % 2 = 1 → q.coeff i = 0`). -/
theorem polyDeriv_integrableSet_of_charTwo (F : Type*) [Field F] [CharP F 2] :
    (polyDeriv F).integrableSet = {q : F[X] | ∀ i : ℕ, i % 2 = 1 → q.coeff i = 0} := by
  rw [polyDeriv_integrableSet_of_charP F 2]
  ext q
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ imp_congr_left ?_
  omega

/-- Over a field `F` of characteristic zero, $\mathrm{Int}_d(F[X])$ is closed under
multiplication. -/
theorem polyDeriv_integrableSet_mul_subset_of_charZero (F : Type*) [Field F] [CharZero F] :
    (polyDeriv F).integrableSet * (polyDeriv F).integrableSet ⊆ (polyDeriv F).integrableSet := by
  rw [polyDeriv_integrableSet_of_charZero F]
  exact Set.subset_univ _

/-- Over a field `F` of characteristic `2`, $\mathrm{Int}_d(F[X])$ is closed under
multiplication. -/
theorem polyDeriv_integrableSet_mul_subset_of_charTwo (F : Type*) [Field F] [CharP F 2] :
    (polyDeriv F).integrableSet * (polyDeriv F).integrableSet ⊆ (polyDeriv F).integrableSet := by
  rintro _ ⟨q₁, hq₁, q₂, hq₂, rfl⟩
  rw [polyDeriv_integrableSet_of_charTwo F] at hq₁ hq₂ ⊢
  intro k hk
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  have hodd : x.1 % 2 = 1 ∨ x.2 % 2 = 1 := by omega
  rcases hodd with h₁ | h₂
  · rw [hq₁ x.1 h₁, zero_mul]
  · rw [hq₂ x.2 h₂, mul_zero]

/-- Over a field `F` of characteristic `p ≥ 3`, both `X` and `X ^ (p - 2)` are integrable with
respect to `polyDeriv F`, whereas their product `X * X ^ (p - 2) = X ^ (p - 1)` is not
integrable. -/
theorem polyDeriv_oddPrime_witness (F : Type*) [Field F] (p : ℕ) [CharP F p] (hp : 3 ≤ p) :
    (X : F[X]) ∈ (polyDeriv F).integrableSet ∧
      (X ^ (p - 2) : F[X]) ∈ (polyDeriv F).integrableSet ∧
      (X : F[X]) * X ^ (p - 2) = X ^ (p - 1) ∧
      (X ^ (p - 1) : F[X]) ∉ (polyDeriv F).integrableSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [polyDeriv_integrableSet_of_charP F p]
    intro i hdiv
    rw [coeff_X]
    split_ifs with hi
    · subst hi
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
      omega
    · rfl
  · rw [polyDeriv_integrableSet_of_charP F p]
    intro i hdiv
    rw [coeff_X_pow]
    split_ifs with hi
    · subst hi
      have hpos : 0 < p - 2 + 1 := by omega
      have hle : p ≤ p - 2 + 1 := Nat.le_of_dvd hpos hdiv
      omega
    · rfl
  · rw [← pow_succ']
    congr 1
    omega
  · rw [polyDeriv_integrableSet_of_charP F p]
    intro hmem
    have hdiv : p ∣ (p - 1 + 1) := by
      have hp1 : p - 1 + 1 = p := by omega
      rw [hp1]
    have h0 := hmem (p - 1) hdiv
    rw [coeff_X_pow_self] at h0
    exact one_ne_zero h0

/-- Over a field `F` of characteristic `p`, the set $\mathrm{Int}_d(F[X])$ of `d`-integrable
polynomials is closed under multiplication if and only if `p = 0` or `p = 2`. -/
theorem polyDeriv_integrableSet_mul_subset_iff_charP (F : Type*) [Field F] (p : ℕ) [CharP F p] :
    (polyDeriv F).integrableSet * (polyDeriv F).integrableSet ⊆ (polyDeriv F).integrableSet ↔
      p = 0 ∨ p = 2 := by
  constructor
  · intro hMul
    rcases CharP.char_is_prime_or_zero F p with hp_prime | rfl
    · have hp2 : 2 ≤ p := hp_prime.two_le
      rcases eq_or_lt_of_le hp2 with rfl | hgt
      · exact Or.inr rfl
      · obtain ⟨hX, hXp2, hprod, hnot⟩ := polyDeriv_oddPrime_witness F p hgt
        exact False.elim (hnot (hprod ▸ hMul (Set.mul_mem_mul hX hXp2)))
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · have : CharZero F := CharP.charP_to_charZero F
      exact polyDeriv_integrableSet_mul_subset_of_charZero F
    · exact polyDeriv_integrableSet_mul_subset_of_charTwo F

/-- Over any field `F`, the set $\mathrm{Int}_d(F[X])$ of `d`-integrable polynomials is closed
under multiplication if and only if `ringChar F = 0` or `ringChar F = 2`. -/
theorem polyDeriv_integrableSet_mul_subset_iff (F : Type*) [Field F] :
    (polyDeriv F).integrableSet * (polyDeriv F).integrableSet ⊆ (polyDeriv F).integrableSet ↔
      ringChar F = 0 ∨ ringChar F = 2 :=
  polyDeriv_integrableSet_mul_subset_iff_charP F (ringChar F)

/-- Over a field `F` of characteristic zero, the family `(polyDeriv F).IntegralFamily` of
polynomial `d`-integral sets forms a `NonUnitalSemiring`. -/
@[instance_reducible]
noncomputable def polyIntegralSemiringOfCharZero (F : Type*) [Field F] [CharZero F] :
    NonUnitalSemiring (polyDeriv F).IntegralFamily :=
  (polyDeriv F).integralFamilyNonUnitalSemiring
    (polyDeriv_integrableSet_mul_subset_of_charZero F)

/-- Explicit definition of `SemiringDerivation.polyIntegralSemiringOfCharZero`. -/
theorem polyIntegralSemiringOfCharZero_def (F : Type*) [Field F] [CharZero F] :
    polyIntegralSemiringOfCharZero F =
      (polyDeriv F).integralFamilyNonUnitalSemiring
        (polyDeriv_integrableSet_mul_subset_of_charZero F) :=
  rfl

/-- Over a field `F` of characteristic `2`, the family `(polyDeriv F).IntegralFamily` of
polynomial `d`-integral sets forms a `NonUnitalSemiring`. -/
@[instance_reducible]
noncomputable def polyIntegralSemiringOfCharTwo (F : Type*) [Field F] [CharP F 2] :
    NonUnitalSemiring (polyDeriv F).IntegralFamily :=
  (polyDeriv F).integralFamilyNonUnitalSemiring
    (polyDeriv_integrableSet_mul_subset_of_charTwo F)

/-- Explicit definition of `SemiringDerivation.polyIntegralSemiringOfCharTwo`. -/
theorem polyIntegralSemiringOfCharTwo_def (F : Type*) [Field F] [CharP F 2] :
    polyIntegralSemiringOfCharTwo F =
      (polyDeriv F).integralFamilyNonUnitalSemiring
        (polyDeriv_integrableSet_mul_subset_of_charTwo F) :=
  rfl

end MultiplicativeClosureAndSemiring

section RationalPolynomialExamples

/-- Concrete integration-by-parts verification on `ℚ[X]` applying
`SemiringDerivation.mul_add_neg_mem_integralSet_mul` to `a = X`, `b = X`,
`e = C (1 / 2) * X ^ 2 ∈ I_d(X)`, and `f = C (1 / 6) * X ^ 3 ∈ I_d(e * d(X))` to obtain
`C (1 / 3) * X ^ 3 ∈ I_d(X * X)`. -/
theorem polyDeriv_rat_parts_X_mul_X :
    (C (1 / 3 : ℚ) * X ^ 3 : ℚ[X]) ∈ (polyDeriv ℚ).integralSet (X * X) := by
  let e : ℚ[X] := C (1 / 2 : ℚ) * X ^ 2
  let f : ℚ[X] := C (1 / 6 : ℚ) * X ^ 3
  have he : e ∈ (polyDeriv ℚ).integralSet X := by
    rw [mem_integralSet_iff, polyDeriv_apply, derivative_C_mul_X_sq]
    norm_num
  have hf : f ∈ (polyDeriv ℚ).integralSet (e * polyDeriv ℚ X) := by
    dsimp [e, f]
    rw [mem_integralSet_iff, polyDeriv_apply, derivative_X, mul_one, derivative_C_mul_X_pow]
    norm_num
  have hf_add : IsAddUnit f := ⟨⟨f, -f, add_neg_cancel f, neg_add_cancel f⟩, rfl⟩
  have hparts := (polyDeriv ℚ).mul_add_neg_mem_integralSet_mul he hf hf_add
  have hneg : (↑(-hf_add.addUnit) : ℚ[X]) = -f :=
    add_eq_zero_iff_eq_neg.mp hf_add.addUnit.neg_add
  have hsimpl : e * X + (↑(-hf_add.addUnit) : ℚ[X]) = C (1 / 3 : ℚ) * X ^ 3 := by
    rw [hneg]
    dsimp [e, f]
    calc
      C (1 / 2 : ℚ) * X ^ 2 * X + -(C (1 / 6 : ℚ) * X ^ 3)
          = C (1 / 2 : ℚ) * X ^ 3 - C (1 / 6 : ℚ) * X ^ 3 := by ring
      _ = C ((1 / 2 : ℚ) - (1 / 6 : ℚ)) * X ^ 3 := by rw [← sub_mul, ← map_sub]
      _ = C (1 / 3 : ℚ) * X ^ 3 := by norm_num
  rwa [hsimpl] at hparts

/-- Concrete additivity verification on `ℚ[X]` applying `SemiringDerivation.integralSet_add_eq` to
show that $I_d(X + 1) = I_d(X) + I_d(1)$. -/
theorem polyDeriv_rat_integralSet_X_add_one :
    (polyDeriv ℚ).integralSet ((X : ℚ[X]) + 1) =
      (polyDeriv ℚ).integralSet X + (polyDeriv ℚ).integralSet 1 := by
  let e : ℚ[X] := C (1 / 2 : ℚ) * X ^ 2
  have he : e ∈ (polyDeriv ℚ).integralSet X := by
    rw [mem_integralSet_iff, polyDeriv_apply, derivative_C_mul_X_sq]
    norm_num
  have he_add : IsAddUnit e := ⟨⟨e, -e, add_neg_cancel e, neg_add_cancel e⟩, rfl⟩
  exact (polyDeriv ℚ).integralSet_add_eq X 1 ⟨e, he, he_add⟩

end RationalPolynomialExamples

end SemiringDerivation

end Papers.arxiv_2110_00245
