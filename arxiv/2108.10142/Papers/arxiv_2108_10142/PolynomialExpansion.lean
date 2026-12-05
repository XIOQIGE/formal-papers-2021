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

public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Polynomial Norms, Rational-Function Base-$B$ Expansions, and Reciprocal Periods

This module formalizes Subsection 2 (Polynomials, lines 161–240) of Zeev Rudnick,
*"On the sum of digits of $1/M$ in $\mathbb{F}_q[x]$"*, `arXiv:2108.10142v1`.

Given a finite field $\mathbb{F}_q$ and a base polynomial $B \in \mathbb{F}_q[x]$ of positive
degree, every rational function $f \in \mathbb{F}_q(x)$ admits a unique base-$B$ Laurent expansion
converging in the completion $\mathbb{F}_q((x^{-1}))$ at infinity. Specializing to $f = 1/M(x)$
for a polynomial $M \in \mathbb{F}_q[x]$ of positive degree coprime to $B$, the digit sequence is
purely periodic with minimal period $T = \mathrm{ord}(B, M)$ dividing $\Phi(M)$, and $T \ge 2$
whenever $M \nmid (B - 1)$.

## Main declarations

- `polyNorm`, `polyNorm_eq_card_pow_natDegree`, `one_lt_polyNorm_of_natDegree_pos`:
  polynomial norm $|f| = \#(\mathbb{F}_q[x]/(f))$ and its formula $|f| = q^{\deg f}$ for $f \neq 0$.
- `polyTotient`, `polyTotient_irreducible`:
  polynomial Euler totient $\Phi(f) = \#(\mathbb{F}_q[x]/(f))^\times$ and $\Phi(P) = |P| - 1$ for
  irreducible $P$.
- `qExpansionCoeff`, `qDeg`, `natDegree_qExpansionCoeff_lt`, `qDeg_le_iff_natDegree_lt`,
  `sum_qExpansionCoeff_mul_pow`: base-$B$ polynomial expansion digits and base-$B$ degree.
- `ratFuncRem`, `ratFuncDigit`, `degree_ratFuncDigit_lt`, `natDegree_ratFuncDigit_lt`,
  `ratFuncDigit_eq_zero_of_lt`, `ratFunc_sub_partialSum_eq`,
  `inftyValuation_ratFunc_sub_partialSum_lt`, `hasSum_ratFuncDigit`, `ratFuncDigit_unique`:
  remainder recursion, base-$B$ digits of $f \in \mathbb{F}_q(x)$, degree bounds, exact partial-sum
  remainders, convergence in `RatFunc.CompletionAtInfty`, and uniqueness.
- `recipRem`, `recipDigit`, `recipDigitOne`, `degree_recipDigit_lt`, `natDegree_recipDigit_lt`,
  `ratFuncDigit_inv_algebraMap`, `inv_algebraMap_sub_partialSum_eq`, `hasSum_recipDigit`:
  base-$B$ expansion of $1/M(x)$ and agreement with `ratFuncDigit`.
- `recipPeriod`, `recipPeriod_pos`, `recipPeriod_dvd_polyTotient`, `dvd_pow_recipPeriod_sub_one`,
  `two_le_recipPeriod_of_not_dvd_sub_one`, `recipDigit_periodic`, `recipPeriod_dvd_of_periodic`:
  multiplicative order $T = \mathrm{ord}(B, M)$, divisibility $T \mid \Phi(M)$, pure periodicity
  of $1/M(x)$, and minimality of $T$ among positive periods.

## Source correspondence

- `main.tex` (Subsection 2, lines 161–240):
  - Polynomial norm $|f|$ and Euler totient $\Phi(f)$ (lines 165–170): `polyNorm`,
    `polyNorm_eq_card_pow_natDegree`, `polyTotient`, `polyTotient_irreducible`.
  - Base-$B$ expansion of $f \in \mathbb{F}_q(x)$ (lines 171–179): `ratFuncRem`, `ratFuncDigit`,
    `degree_ratFuncDigit_lt`, `ratFunc_sub_partialSum_eq`, `hasSum_ratFuncDigit`,
    `ratFuncDigit_unique`.
  - Base-$B$ expansion and minimal period $T = \mathrm{ord}(B, M)$ of $1/M(x)$ (lines 180–186,
    illustrated in Tables 1 and 2): `recipRem`, `recipDigit`,
    `recipDigitOne`, `ratFuncDigit_inv_algebraMap`, `inv_algebraMap_sub_partialSum_eq`,
    `hasSum_recipDigit`, `recipPeriod`, `recipPeriod_pos`, `recipPeriod_dvd_polyTotient`,
    `dvd_pow_recipPeriod_sub_one`, `two_le_recipPeriod_of_not_dvd_sub_one`,
    `recipDigit_periodic`, `recipPeriod_dvd_of_periodic`.
-/

@[expose] public section

open Finset Polynomial Topology
open scoped WithZero

namespace Papers.arxiv_2108_10142

/-! ### 1. Polynomial Norm and Euler Totient -/

section NormAndTotient

/-- The norm `|f| = #(𝔽_q[x] / (f))` of a polynomial `f ∈ 𝔽_q[x]`. -/
noncomputable def polyNorm {Fq : Type*} [Field Fq] (f : Fq[X]) : ℕ :=
  Nat.card (Fq[X] ⧸ Ideal.span {f})

lemma polyNorm_def {Fq : Type*} [Field Fq] (f : Fq[X]) :
    polyNorm f = Nat.card (Fq[X] ⧸ Ideal.span {f}) := rfl

@[simp]
lemma polyNorm_eq_card {Fq : Type*} [Field Fq] (f : Fq[X])
    [Fintype (Fq[X] ⧸ Ideal.span {f})] :
    polyNorm f = Fintype.card (Fq[X] ⧸ Ideal.span {f}) :=
  Nat.card_eq_fintype_card

/-- For a nonzero polynomial `f ∈ 𝔽_q[x]`, `|f| = q ^ deg(f)`. -/
theorem polyNorm_eq_card_pow_natDegree {Fq : Type*} [Field Fq] [Fintype Fq]
    {f : Fq[X]} (hf : f ≠ 0) :
    polyNorm f = (Fintype.card Fq) ^ f.natDegree := by
  have hfin : Module.Finite Fq (Fq[X] ⧸ Ideal.span {f}) :=
    (AdjoinRoot.powerBasis hf).finite
  rw [polyNorm, Module.natCard_eq_pow_finrank (K := Fq), finrank_quotient_span_eq_natDegree,
    Nat.card_eq_fintype_card]

lemma polyNorm_pos {Fq : Type*} [Field Fq] [Finite Fq] {f : Fq[X]} (hf : f ≠ 0) :
    0 < polyNorm f := by
  obtain ⟨hFq⟩ := nonempty_fintype Fq
  rw [@polyNorm_eq_card_pow_natDegree Fq _ hFq f hf]
  exact pow_pos (@Fintype.card_pos Fq hFq _) _

private lemma finite_quotient_span {Fq : Type*} [Field Fq] [Finite Fq]
    {f : Fq[X]} (hf : f ≠ 0) :
    Finite (Fq[X] ⧸ Ideal.span {f}) :=
  (Nat.card_pos_iff.mp (polyNorm_pos hf)).2

/-- Any polynomial of positive degree has norm strictly greater than `1`. -/
theorem one_lt_polyNorm_of_natDegree_pos {Fq : Type*} [Field Fq] [Finite Fq]
    {f : Fq[X]} (hf : 0 < f.natDegree) :
    1 < polyNorm f := by
  obtain ⟨hFq⟩ := nonempty_fintype Fq
  have hf0 : f ≠ 0 := fun h ↦ by subst h; simp at hf
  rw [@polyNorm_eq_card_pow_natDegree Fq _ hFq f hf0]
  exact one_lt_pow₀ (@Fintype.one_lt_card Fq hFq _) (Nat.ne_of_gt hf)

/-- The polynomial Euler totient `Φ(f) = #(𝔽_q[x] / (f))ˣ`. -/
noncomputable def polyTotient {Fq : Type*} [Field Fq] (f : Fq[X]) : ℕ :=
  Nat.card (Fq[X] ⧸ Ideal.span {f})ˣ

lemma polyTotient_def {Fq : Type*} [Field Fq] (f : Fq[X]) :
    polyTotient f = Nat.card (Fq[X] ⧸ Ideal.span {f})ˣ := rfl

@[simp]
lemma polyTotient_eq_card {Fq : Type*} [Field Fq] (f : Fq[X])
    [Fintype (Fq[X] ⧸ Ideal.span {f})ˣ] :
    polyTotient f = Fintype.card (Fq[X] ⧸ Ideal.span {f})ˣ :=
  Nat.card_eq_fintype_card

lemma polyTotient_pos {Fq : Type*} [Field Fq] [Finite Fq] {f : Fq[X]} (hf : f ≠ 0) :
    0 < polyTotient f := by
  have hfin : Finite (Fq[X] ⧸ Ideal.span {f}) := finite_quotient_span hf
  have hfinU : Finite (Fq[X] ⧸ Ideal.span {f})ˣ := Finite.of_injective _ Units.val_injective
  exact Nat.card_pos

private lemma natCard_units_of_isField {R : Type*} [CommRing R] [Finite R]
    (hR : IsField R) : Nat.card Rˣ = Nat.card R - 1 := by
  classical
  have hnt : Nontrivial R := hR.nontrivial
  have eU : Rˣ ≃ {x : R // x ≠ 0} :=
    { toFun := fun u ↦ ⟨u.1, u.ne_zero⟩
      invFun := fun x ↦
        let y := Classical.choose (hR.mul_inv_cancel x.2)
        have hy : x.1 * y = 1 := Classical.choose_spec (hR.mul_inv_cancel x.2)
        ⟨x.1, y, hy, by rw [mul_comm]; exact hy⟩
      left_inv := fun u ↦ Units.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  have eS : {x : R // x ≠ 0} ⊕ Unit ≃ R :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
      invFun := fun x ↦ if hx : x = 0 then Sum.inr Unit.unit else Sum.inl ⟨x, hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨⟩)
        · simp [hx]
        · simp
      right_inv := fun x ↦ by
        by_cases hx : x = 0 <;> simp [hx] }
  have hcard := Nat.card_congr eS
  simp [Nat.card_sum, Nat.card_congr eU.symm] at hcard
  omega

/-- For an irreducible polynomial `P ∈ 𝔽_q[x]`, `Φ(P) = |P| - 1`. -/
theorem polyTotient_irreducible {Fq : Type*} [Field Fq] [Finite Fq]
    {P : Fq[X]} (hP : Irreducible P) :
    polyTotient P = polyNorm P - 1 := by
  have hfin : Finite (Fq[X] ⧸ Ideal.span {P}) := finite_quotient_span hP.ne_zero
  have hisField : IsField (Fq[X] ⧸ Ideal.span {P}) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      (PrincipalIdealRing.isMaximal_of_irreducible hP)
  exact natCard_units_of_isField hisField

/-- For an irreducible polynomial `P ∈ 𝔽_q[x]`, `Φ(P) = q ^ deg(P) - 1`. -/
theorem polyTotient_irreducible_eq_card_pow {Fq : Type*} [Field Fq] [Fintype Fq]
    {P : Fq[X]} (hP : Irreducible P) :
    polyTotient P = (Fintype.card Fq) ^ P.natDegree - 1 := by
  rw [polyTotient_irreducible hP, polyNorm_eq_card_pow_natDegree hP.ne_zero]

end NormAndTotient

/-! ### 2. Base-$B$ Expansions of Rational Functions in `RatFunc Fq` -/

section RatFuncExpansion

variable {Fq : Type*} [Field Fq]

private lemma ne_zero_of_natDegree_pos {p : Fq[X]} (hp : 0 < p.natDegree) : p ≠ 0 :=
  fun h ↦ by subst h; simp at hp

private lemma poly_mod_mod (A M : Fq[X]) : (A % M) % M = A % M := by
  by_cases hM : M = 0
  · simp [hM]
  · exact (Polynomial.mod_eq_self_iff hM).mpr (Polynomial.degree_mod_lt A hM)

private lemma degree_lt_of_natDegree_lt {p B : Fq[X]} (hB : 0 < B.natDegree)
    (hp : p.natDegree < B.natDegree) : p.degree < B.degree := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  by_cases hp0 : p = 0
  · simp [hp0, degree_eq_natDegree hB0]
  · rw [degree_eq_natDegree hp0, degree_eq_natDegree hB0]
    exact WithBot.coe_lt_coe.mpr hp

private lemma natDegree_lt_of_degree_lt {p B : Fq[X]} (hB : 0 < B.natDegree)
    (hp : p.degree < B.degree) : p.natDegree < B.natDegree := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  by_cases hp0 : p = 0
  · simpa [hp0] using hB
  · rw [degree_eq_natDegree hp0, degree_eq_natDegree hB0] at hp
    exact WithBot.coe_lt_coe.mp hp

private lemma degree_mul_div_lt {p q B : Fq[X]}
    (hp : p.degree < q.degree) (hB : 0 < B.natDegree) :
    ((p * B) / q).degree < B.degree := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hp
  by_cases hle : q.degree ≤ (p * B).degree
  · by_cases hd0 : (p * B) / q = 0
    · rw [hd0, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hB0)
    · have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hd0
      have hadd := Polynomial.degree_add_div hq0 hle
      rw [Polynomial.degree_mul, degree_eq_natDegree hq0, degree_eq_natDegree hd0,
        degree_eq_natDegree hp0, degree_eq_natDegree hB0] at hadd
      have hadd' : q.natDegree + ((p * B) / q).natDegree = p.natDegree + B.natDegree := by
        exact_mod_cast hadd
      rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0] at hp
      have hp' : p.natDegree < q.natDegree := WithBot.coe_lt_coe.mp hp
      rw [degree_eq_natDegree hd0, degree_eq_natDegree hB0]
      exact_mod_cast (by omega : ((p * B) / q).natDegree < B.natDegree)
  · rw [(Polynomial.div_eq_zero_iff hq0).mpr (lt_of_not_ge hle), Polynomial.degree_zero]
    exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hB0)

/-- The `i`-th base-`B` polynomial digit of `p ∈ Fq[X]`, obtained by iterated Euclidean
division by `B`. Returns `0` when `B.natDegree = 0`. -/
noncomputable def qExpansionCoeff (B : Fq[X]) : Fq[X] → ℕ → Fq[X]
  | p, 0 => if 0 < B.natDegree then p % B else 0
  | p, i + 1 => if 0 < B.natDegree then qExpansionCoeff B (p / B) i else 0

/-- The base-`B` degree `⌊deg(p) / deg(B)⌋` of a polynomial `p ∈ Fq[X]`. -/
noncomputable def qDeg (B p : Fq[X]) : ℕ :=
  p.natDegree / B.natDegree

/-- All base-`B` polynomial digits vanish when `B` has degree `0`. -/
theorem qExpansionCoeff_eq_zero_of_natDegree_eq_zero {B : Fq[X]} (hB : B.natDegree = 0)
    (p : Fq[X]) (i : ℕ) : qExpansionCoeff B p i = 0 := by
  cases i with
  | zero => rw [qExpansionCoeff, ite_eq_right (by omega)]
  | succ _ => rw [qExpansionCoeff, ite_eq_right (by omega)]

/-- All base-`B` polynomial digits of `0` vanish. -/
theorem qExpansionCoeff_zero {B : Fq[X]} (hB : 0 < B.natDegree) (i : ℕ) :
    qExpansionCoeff B 0 i = 0 := by
  induction i with
  | zero =>
    rw [qExpansionCoeff, ite_eq_left hB]
    simp
  | succ _ ih =>
    rw [qExpansionCoeff, ite_eq_left hB]
    simp [ih]

/-- Every base-`B` polynomial digit of `p` has `natDegree < B.natDegree` when
`0 < B.natDegree`. -/
theorem natDegree_qExpansionCoeff_lt {B : Fq[X]} (hB : 0 < B.natDegree) (p : Fq[X]) (i : ℕ) :
    (qExpansionCoeff B p i).natDegree < B.natDegree := by
  induction i generalizing p with
  | zero =>
    rw [qExpansionCoeff, ite_eq_left hB]
    exact natDegree_lt_of_degree_lt hB (Polynomial.degree_mod_lt p (ne_zero_of_natDegree_pos hB))
  | succ _ ih =>
    rw [qExpansionCoeff, ite_eq_left hB]
    exact ih (p / B)

/-- Characterization of `qDeg B p ≤ n` by `p.natDegree < (n + 1) * B.natDegree`. -/
theorem qDeg_le_iff_natDegree_lt {B p : Fq[X]} (hB : 0 < B.natDegree) {n : ℕ} :
    qDeg B p ≤ n ↔ p.natDegree < (n + 1) * B.natDegree :=
  Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul hB)

private lemma natDegree_add_div_eq {B p : Fq[X]} (hB : 0 < B.natDegree) (hdiv : p / B ≠ 0) :
    B.natDegree + (p / B).natDegree = p.natDegree := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  have hp0 : p ≠ 0 := fun h ↦ hdiv (by simp [h])
  have hle : B.degree ≤ p.degree := by
    by_contra hlt
    exact hdiv ((Polynomial.div_eq_zero_iff hB0).mpr (lt_of_not_ge hlt))
  have hadd := Polynomial.degree_add_div hB0 hle
  rw [degree_eq_natDegree hB0, degree_eq_natDegree hdiv, degree_eq_natDegree hp0] at hadd
  exact_mod_cast hadd

private lemma qExpansionCoeff_eq_zero_of_natDegree_lt {B : Fq[X]} (hB : 0 < B.natDegree)
    {p : Fq[X]} {i : ℕ} (hi : p.natDegree < i * B.natDegree) :
    qExpansionCoeff B p i = 0 := by
  induction i generalizing p with
  | zero => simp at hi
  | succ i ih =>
    rw [qExpansionCoeff, ite_eq_left hB]
    by_cases hdiv0 : p / B = 0
    · rw [hdiv0, qExpansionCoeff_zero hB]
    · have hadd := natDegree_add_div_eq hB hdiv0
      have hmul : (i + 1) * B.natDegree = i * B.natDegree + B.natDegree := by ring
      exact ih (by omega)

/-- All base-`B` polynomial digits above `qDeg B p` vanish. -/
theorem qExpansionCoeff_eq_zero_of_gt_qDeg {B : Fq[X]} (hB : 0 < B.natDegree)
    (p : Fq[X]) {i : ℕ} (hi : qDeg B p < i) :
    qExpansionCoeff B p i = 0 := by
  apply qExpansionCoeff_eq_zero_of_natDegree_lt hB
  have h1 : qDeg B p ≤ i - 1 := by omega
  have h2 : p.natDegree < (i - 1 + 1) * B.natDegree := (qDeg_le_iff_natDegree_lt hB).mp h1
  rwa [Nat.sub_add_cancel (by omega)] at h2

/-- Reconstructing a polynomial `p` from its base-`B` polynomial digits up to `n ≥ qDeg B p`. -/
theorem sum_qExpansionCoeff_mul_pow {B : Fq[X]} (hB : 0 < B.natDegree)
    (p : Fq[X]) {n : ℕ} (hn : qDeg B p ≤ n) :
    ∑ i ∈ Finset.range (n + 1), qExpansionCoeff B p i * B ^ i = p := by
  have hlt : p.natDegree < (n + 1) * B.natDegree := (qDeg_le_iff_natDegree_lt hB).mp hn
  clear hn
  induction n generalizing p with
  | zero =>
    rw [zero_add, one_mul] at hlt
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, qExpansionCoeff, ite_eq_left hB]
    exact (Polynomial.mod_eq_self_iff (ne_zero_of_natDegree_pos hB)).mpr
      (degree_lt_of_natDegree_lt hB hlt)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, qExpansionCoeff, ite_eq_left hB]
    have hpow : ∀ i ∈ Finset.range (n + 1),
        qExpansionCoeff B (p / B) i * B ^ (i + 1) =
          (qExpansionCoeff B (p / B) i * B ^ i) * B := fun i _ ↦ by
      rw [pow_succ, mul_assoc]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
    have hdiv_lt : (p / B).natDegree < (n + 1) * B.natDegree := by
      by_cases hdiv0 : p / B = 0
      · rw [hdiv0, Polynomial.natDegree_zero]
        exact Nat.mul_pos (Nat.succ_pos n) hB
      · have hadd := natDegree_add_div_eq hB hdiv0
        have hmul : (n + 1 + 1) * B.natDegree = (n + 1) * B.natDegree + B.natDegree := by ring
        omega
    rw [ih (p / B) hdiv_lt, mul_comm (p / B) B]
    exact EuclideanDomain.div_add_mod p B

/-- Remainder sequence in the base-`B` long division of the fractional part of `f : RatFunc Fq`. -/
noncomputable def ratFuncRem (B : Fq[X]) (f : RatFunc Fq) : ℕ → Fq[X]
  | 0 => f.num % f.denom
  | k + 1 => (ratFuncRem B f k * B) % f.denom

@[simp]
lemma ratFuncRem_zero (B : Fq[X]) (f : RatFunc Fq) :
    ratFuncRem B f 0 = f.num % f.denom := rfl

@[simp]
lemma ratFuncRem_succ (B : Fq[X]) (f : RatFunc Fq) (k : ℕ) :
    ratFuncRem B f (k + 1) = (ratFuncRem B f k * B) % f.denom := rfl

lemma degree_ratFuncRem_lt (B : Fq[X]) (f : RatFunc Fq) (k : ℕ) :
    (ratFuncRem B f k).degree < f.denom.degree := by
  cases k with
  | zero => exact Polynomial.degree_mod_lt f.num (RatFunc.denom_ne_zero f)
  | succ k => exact Polynomial.degree_mod_lt _ (RatFunc.denom_ne_zero f)

/-- Base-`B` digits `ratFuncDigit B f j` of a rational function `f : RatFunc Fq`, indexed by
`j : ℤ` so that `ratFuncDigit B f j` is the coefficient of `B ^ (-j)`. -/
noncomputable def ratFuncDigit (B : Fq[X]) (f : RatFunc Fq) (j : ℤ) : Fq[X] :=
  if j ≤ 0 then qExpansionCoeff B (f.num / f.denom) (-j).toNat
  else (ratFuncRem B f (j.toNat - 1) * B) / f.denom

lemma ratFuncDigit_def (B : Fq[X]) (f : RatFunc Fq) (j : ℤ) :
    ratFuncDigit B f j =
      if j ≤ 0 then qExpansionCoeff B (f.num / f.denom) (-j).toNat
      else (ratFuncRem B f (j.toNat - 1) * B) / f.denom := rfl

@[simp]
lemma ratFuncDigit_nonpos (B : Fq[X]) (f : RatFunc Fq) {j : ℤ} (hj : j ≤ 0) :
    ratFuncDigit B f j = qExpansionCoeff B (f.num / f.denom) (-j).toNat :=
  ite_eq_left hj

@[simp]
lemma ratFuncDigit_pos (B : Fq[X]) (f : RatFunc Fq) {j : ℤ} (hj : 0 < j) :
    ratFuncDigit B f j = (ratFuncRem B f (j.toNat - 1) * B) / f.denom :=
  ite_eq_right (not_le_of_gt hj)

/-- Every base-`B` digit of `f : RatFunc Fq` has degree strictly less than `deg(B)` whenever
`0 < B.natDegree`. -/
theorem degree_ratFuncDigit_lt {B : Fq[X]} (hB : 0 < B.natDegree) (f : RatFunc Fq) (j : ℤ) :
    (ratFuncDigit B f j).degree < B.degree := by
  by_cases hj : j ≤ 0
  · rw [ratFuncDigit_nonpos B f hj]
    exact degree_lt_of_natDegree_lt hB (natDegree_qExpansionCoeff_lt hB (f.num / f.denom) _)
  · rw [ratFuncDigit_pos B f (lt_of_not_ge hj)]
    exact degree_mul_div_lt (degree_ratFuncRem_lt B f _) hB

/-- Every base-`B` digit of `f : RatFunc Fq` has `natDegree < B.natDegree` whenever
`0 < B.natDegree`. -/
theorem natDegree_ratFuncDigit_lt {B : Fq[X]} (hB : 0 < B.natDegree) (f : RatFunc Fq) (j : ℤ) :
    (ratFuncDigit B f j).natDegree < B.natDegree :=
  natDegree_lt_of_degree_lt hB (degree_ratFuncDigit_lt hB f j)

/-- All base-`B` digits of `f` vanish below `-qDeg B (f.num / f.denom)`. -/
theorem ratFuncDigit_eq_zero_of_lt (B : Fq[X]) (f : RatFunc Fq) {j : ℤ}
    (hj : j < -(qDeg B (f.num / f.denom) : ℤ)) : ratFuncDigit B f j = 0 := by
  have hj0 : j ≤ 0 := by omega
  rw [ratFuncDigit_nonpos B f hj0]
  by_cases hB : 0 < B.natDegree
  · exact qExpansionCoeff_eq_zero_of_gt_qDeg hB (f.num / f.denom) (by omega)
  · exact qExpansionCoeff_eq_zero_of_natDegree_eq_zero (by omega) (f.num / f.denom) _

private lemma sum_Icc_nonpos_ratFuncDigit {B : Fq[X]} (hB : 0 < B.natDegree) (f : RatFunc Fq) :
    ∑ j ∈ Finset.Icc (-(qDeg B (f.num / f.denom) : ℤ)) 0,
      algebraMap Fq[X] (RatFunc Fq) (ratFuncDigit B f j) *
        (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j) =
      algebraMap Fq[X] (RatFunc Fq) (f.num / f.denom) := by
  set J := qDeg B (f.num / f.denom)
  set φ := algebraMap Fq[X] (RatFunc Fq)
  have hsum : ∑ j ∈ Finset.Icc (-(J : ℤ)) 0, φ (ratFuncDigit B f j) * φ B ^ (-j) =
      ∑ i ∈ Finset.range (J + 1), φ (qExpansionCoeff B (f.num / f.denom) i * B ^ i) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ -(i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨(-j).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have hi0 : -(i : ℤ) ≤ 0 := by omega
      rw [ratFuncDigit_nonpos B f hi0, neg_neg, Int.toNat_natCast, zpow_natCast, map_mul, map_pow]
  rw [hsum, ← map_sum φ _ (Finset.range (J + 1)),
    sum_qExpansionCoeff_mul_pow hB (f.num / f.denom) le_rfl]

private lemma sum_Icc_ratFuncDigit_eq {B : Fq[X]} (hB : 0 < B.natDegree)
    (f : RatFunc Fq) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(qDeg B (f.num / f.denom) : ℤ)) N,
      algebraMap Fq[X] (RatFunc Fq) (ratFuncDigit B f j) *
        (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j) =
      algebraMap Fq[X] (RatFunc Fq) (f.num / f.denom) +
        ∑ k ∈ Finset.range N,
          algebraMap Fq[X] (RatFunc Fq) (ratFuncDigit B f (k + 1 : ℕ)) /
            (algebraMap Fq[X] (RatFunc Fq) B) ^ (k + 1) := by
  set J := qDeg B (f.num / f.denom)
  set φ := algebraMap Fq[X] (RatFunc Fq)
  have hunion : Finset.Icc (-(J : ℤ)) (N : ℤ) =
      Finset.Icc (-(J : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-(J : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  rw [hunion, Finset.sum_union hdisj, sum_Icc_nonpos_ratFuncDigit hB f]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ ↦ ((k + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j.toNat - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Exact remainder identity for the base-`B` partial sums of any `f : RatFunc Fq`. -/
theorem ratFunc_sub_partialSum_eq {B : Fq[X]} (hB : 0 < B.natDegree) (f : RatFunc Fq) (N : ℕ) :
    f - ∑ j ∈ Finset.Icc (-(qDeg B (f.num / f.denom) : ℤ)) N,
      algebraMap Fq[X] (RatFunc Fq) (ratFuncDigit B f j) *
        (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j) =
      algebraMap Fq[X] (RatFunc Fq) (ratFuncRem B f N) /
        (algebraMap Fq[X] (RatFunc Fq) f.denom *
          (algebraMap Fq[X] (RatFunc Fq) B) ^ N) := by
  set φ := algebraMap Fq[X] (RatFunc Fq)
  have hB0 : φ B ≠ 0 := RatFunc.algebraMap_ne_zero (ne_zero_of_natDegree_pos hB)
  have hd0 : φ f.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  rw [sum_Icc_ratFuncDigit_eq hB f N]
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, ratFuncRem_zero, pow_zero, mul_one]
    nth_rw 1 [← RatFunc.num_div_denom f]
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0, ← map_mul, ← map_sub]
    have hsub : f.num - f.denom * (f.num / f.denom) = f.num % f.denom :=
      (eq_sub_of_add_eq' (EuclideanDomain.div_add_mod f.num f.denom)).symm
    rw [mul_comm (f.num / f.denom), hsub]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, sub_add_eq_sub_sub, ih]
    have hpos : (0 : ℤ) < (N + 1 : ℕ) := by omega
    rw [ratFuncDigit_pos B f hpos, Int.toNat_natCast, Nat.add_sub_cancel, ratFuncRem_succ]
    have hpowS : φ B ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hB0
    rw [eq_div_iff (mul_ne_zero hd0 hpowS), sub_mul]
    have h1 : φ (ratFuncRem B f N) / (φ f.denom * φ B ^ N) * (φ f.denom * φ B ^ (N + 1)) =
        φ (ratFuncRem B f N * B) := by
      rw [map_mul]
      field_simp [hd0, hB0]
      ring
    have h2 : φ ((ratFuncRem B f N * B) / f.denom) / φ B ^ (N + 1) *
        (φ f.denom * φ B ^ (N + 1)) =
        φ (f.denom * ((ratFuncRem B f N * B) / f.denom)) := by
      rw [map_mul]
      field_simp [hd0, hB0]
    have hsub : ratFuncRem B f N * B - f.denom * ((ratFuncRem B f N * B) / f.denom) =
        (ratFuncRem B f N * B) % f.denom :=
      (eq_sub_of_add_eq' (EuclideanDomain.div_add_mod (ratFuncRem B f N * B) f.denom)).symm
    rw [h1, h2, ← map_sub, hsub]

private lemma inftyValuation_algebraMap_div_lt [DecidableEq (RatFunc Fq)] {r q B : Fq[X]}
    (hr : r.degree < q.degree) (hB : 0 < B.natDegree) (N : ℕ) :
    RatFunc.inftyValuation Fq
      (algebraMap Fq[X] (RatFunc Fq) r /
        (algebraMap Fq[X] (RatFunc Fq) q * (algebraMap Fq[X] (RatFunc Fq) B) ^ N)) <
      WithZero.exp (-(N : ℤ) * B.natDegree) := by
  by_cases hr0 : r = 0
  · rw [hr0, map_zero, zero_div, map_zero]
    exact WithZero.zero_lt_coe _
  · have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hr
    have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
    have hrq : r.natDegree < q.natDegree := by
      rw [degree_eq_natDegree hr0, degree_eq_natDegree hq0] at hr
      exact_mod_cast hr
    rw [map_div₀, map_mul, map_pow]
    change RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) r) /
      (RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) q) *
        RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) B) ^ N) <
      WithZero.exp (-(N : ℤ) * B.natDegree)
    rw [RatFunc.inftyValuation.polynomial Fq hr0, RatFunc.inftyValuation.polynomial Fq hq0,
      RatFunc.inftyValuation.polynomial Fq hB0, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_sub, WithZero.exp_lt_exp]
    simp only [nsmul_eq_mul, neg_mul]
    omega

/-- Valuation-at-infinity bound for the remainder of the base-`B` expansion of `f`. -/
theorem inftyValuation_ratFunc_sub_partialSum_lt [DecidableEq (RatFunc Fq)]
    {B : Fq[X]} (hB : 0 < B.natDegree) (f : RatFunc Fq) (N : ℕ) :
    RatFunc.inftyValuation Fq
      (f - ∑ j ∈ Finset.Icc (-(qDeg B (f.num / f.denom) : ℤ)) N,
        algebraMap Fq[X] (RatFunc Fq) (ratFuncDigit B f j) *
          (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j)) <
      WithZero.exp (-(N : ℤ) * B.natDegree) := by
  rw [ratFunc_sub_partialSum_eq hB f N]
  exact inftyValuation_algebraMap_div_lt (degree_ratFuncRem_lt B f N) hB N

private lemma valued_algebraMap_ratFunc [DecidableEq (RatFunc Fq)] (x : RatFunc Fq) :
    Valued.v (algebraMap (RatFunc Fq) (RatFunc.CompletionAtInfty Fq) x) =
      RatFunc.inftyValuation Fq x :=
  @Valued.extensionValuation_apply_coe (RatFunc Fq) _ ℤᵐ⁰ _ (RatFunc.inftyValued Fq) x

private lemma hasSum_of_valued [DecidableEq (RatFunc Fq)] {u : ℕ → RatFunc Fq} {a : RatFunc Fq}
    (hu : ∀ M : ℤ, ∃ N₀ : ℕ,
      RatFunc.inftyValuation Fq (∑ n ∈ Finset.range N₀, u n - a) < WithZero.exp M ∧
      ∀ m ≥ N₀, RatFunc.inftyValuation Fq (u m) < WithZero.exp M) :
    HasSum (fun n : ℕ ↦ (u n : RatFunc.CompletionAtInfty Fq)) a := by
  set ι : RatFunc Fq →+* RatFunc.CompletionAtInfty Fq :=
    algebraMap (RatFunc Fq) (RatFunc.CompletionAtInfty Fq)
  change Filter.Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, ι (u n)) Filter.atTop (𝓝 (ι a))
  rw [Filter.tendsto_atTop']
  intro U hU
  rw [Valued.mem_nhds] at hU
  obtain ⟨γ, hγ⟩ := hU
  set δ : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hδ0 : δ ≠ 0 := by simp [δ]
  obtain ⟨N₀, hsum, hterm⟩ := hu (WithZero.log δ)
  have hexp : WithZero.exp (WithZero.log δ) = δ := WithZero.exp_log hδ0
  rw [hexp] at hsum hterm
  refine ⟨Finset.range N₀, fun s hs ↦ hγ ?_⟩
  simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  have hsplit : ∑ n ∈ s, ι (u n) - ι a =
      ι (∑ n ∈ Finset.range N₀, u n - a) + ∑ m ∈ s \ Finset.range N₀, ι (u m) := by
    rw [← Finset.sum_sdiff hs, map_sub, map_sum]
    ring
  change Valued.v (∑ n ∈ s, ι (u n) - ι a) < δ
  rw [hsplit]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [valued_algebraMap_ratFunc]
    exact hsum
  · refine Valuation.map_sum_lt _ hδ0 fun m hm ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
    rw [valued_algebraMap_ratFunc]
    exact hterm m hm.2

private lemma inftyValuation_digit_mul_zpow_lt [DecidableEq (RatFunc Fq)]
    {B d : Fq[X]} (hB : 0 < B.natDegree) (hd : d.degree < B.degree) (j : ℤ) :
    RatFunc.inftyValuation Fq
      (algebraMap Fq[X] (RatFunc Fq) d * (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j)) <
      WithZero.exp (-(j - 1) * B.natDegree) := by
  by_cases hd0 : d = 0
  · rw [hd0, map_zero, zero_mul, map_zero]
    exact WithZero.zero_lt_coe _
  · have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
    have hdB : d.natDegree < B.natDegree := natDegree_lt_of_degree_lt hB hd
    rw [map_mul, map_zpow₀]
    change RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) d) *
      RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j) <
      WithZero.exp (-(j - 1) * B.natDegree)
    rw [RatFunc.inftyValuation.polynomial Fq hd0, RatFunc.inftyValuation.polynomial Fq hB0,
      ← WithZero.exp_zsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
    simp only [zsmul_eq_mul, Int.cast_id]
    nlinarith

/-- Convergence of the base-`B` expansion of `f` in `RatFunc.CompletionAtInfty Fq`. -/
theorem hasSum_ratFuncDigit [DecidableEq (RatFunc Fq)] {B : Fq[X]} (hB : 0 < B.natDegree)
    (f : RatFunc Fq) :
    HasSum (fun n : ℕ ↦
      let j : ℤ := (n : ℤ) - qDeg B (f.num / f.denom)
      (algebraMap Fq[X] (RatFunc Fq) (ratFuncDigit B f j) *
        (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j) : RatFunc.CompletionAtInfty Fq)) f := by
  set J := qDeg B (f.num / f.denom)
  set φ := algebraMap Fq[X] (RatFunc Fq)
  set u : ℕ → RatFunc Fq := fun n ↦
    let j : ℤ := (n : ℤ) - J
    φ (ratFuncDigit B f j) * φ B ^ (-j)
  have hfun : (fun n : ℕ ↦
      let j : ℤ := (n : ℤ) - J
      (φ (ratFuncDigit B f j) : RatFunc.CompletionAtInfty Fq) *
        (φ B : RatFunc.CompletionAtInfty Fq) ^ (-j)) =
      fun n : ℕ ↦ (u n : RatFunc.CompletionAtInfty Fq) := by
    funext n
    set ι := algebraMap (RatFunc Fq) (RatFunc.CompletionAtInfty Fq)
    change ι (φ (ratFuncDigit B f _)) * ι (φ B) ^ _ = ι (u n)
    rw [← map_zpow₀ ι, ← map_mul ι]
  rw [hfun]
  refine hasSum_of_valued (u := u) (a := f) fun M ↦ ?_
  set N : ℕ := (-M).toNat
  refine ⟨J + 1 + N, ?_, ?_⟩
  · have hsum_eq : ∑ n ∈ Finset.range (J + 1 + N), u n =
        ∑ j ∈ Finset.Icc (-(J : ℤ)) N, φ (ratFuncDigit B f j) * φ B ^ (-j) := by
      refine Finset.sum_bij (fun n _ ↦ (n : ℤ) - J) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Icc]
        omega
      · intro n₁ _ n₂ _ h
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨(j + J).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _
        rfl
    have hle : WithZero.exp (-(N : ℤ) * B.natDegree) ≤ WithZero.exp M := by
      rw [WithZero.exp_le_exp]
      have h1 : (1 : ℤ) ≤ B.natDegree := by omega
      have hN : -(N : ℤ) ≤ M := by omega
      nlinarith
    calc RatFunc.inftyValuation Fq (∑ n ∈ Finset.range (J + 1 + N), u n - f)
        = RatFunc.inftyValuation Fq
            (f - ∑ j ∈ Finset.Icc (-(J : ℤ)) N, φ (ratFuncDigit B f j) * φ B ^ (-j)) := by
          rw [hsum_eq, Valuation.map_sub_swap]
      _ < WithZero.exp (-(N : ℤ) * B.natDegree) :=
          inftyValuation_ratFunc_sub_partialSum_lt hB f N
      _ ≤ WithZero.exp M := hle
  · intro m hm
    set j : ℤ := (m : ℤ) - J
    have hlt := inftyValuation_digit_mul_zpow_lt hB (degree_ratFuncDigit_lt hB f j) j
    have hle : WithZero.exp (-(j - 1) * B.natDegree) ≤ WithZero.exp M := by
      rw [WithZero.exp_le_exp]
      have h1 : (1 : ℤ) ≤ B.natDegree := by omega
      have hjm : -(j - 1) ≤ M := by omega
      nlinarith
    exact hlt.trans_le hle

/-- Uniqueness of the base-`B` expansion of `f : RatFunc Fq`. -/
theorem ratFuncDigit_unique [DecidableEq (RatFunc Fq)] {B : Fq[X]} (hB : 0 < B.natDegree)
    (f : RatFunc Fq) (d : ℤ → Fq[X]) (J : ℕ)
    (hdeg : ∀ j, (d j).degree < B.degree)
    (hvan : ∀ j < -(J : ℤ), d j = 0)
    (hval : ∀ N : ℕ, RatFunc.inftyValuation Fq
      (f - ∑ j ∈ Finset.Icc (-(J : ℤ)) N,
        algebraMap Fq[X] (RatFunc Fq) (d j) *
          (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j)) <
      WithZero.exp (-(N : ℤ) * B.natDegree)) :
    d = ratFuncDigit B f := by
  set J₀ := qDeg B (f.num / f.denom)
  set M := max J J₀
  set φ := algebraMap Fq[X] (RatFunc Fq)
  set v := RatFunc.inftyValuation Fq
  let c : ℤ → Fq[X] := fun j ↦ d j - ratFuncDigit B f j
  have hc_deg : ∀ j, (c j).degree < B.degree := fun j ↦
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt (hdeg j) (degree_ratFuncDigit_lt hB f j))
  have hc_van : ∀ j < -(M : ℤ), c j = 0 := fun j hj ↦ by
    have hjJ : j < -(J : ℤ) := by omega
    have hjJ₀ : j < -(J₀ : ℤ) := by omega
    simp [c, hvan j hjJ, ratFuncDigit_eq_zero_of_lt B f hjJ₀]
  have hc_sum : ∀ N : ℕ,
      v (∑ j ∈ Finset.Icc (-(M : ℤ)) N, φ (c j) * φ B ^ (-j)) <
        WithZero.exp (-(N : ℤ) * B.natDegree) := by
    intro N
    have hd_sub : Finset.Icc (-(J : ℤ)) N ⊆ Finset.Icc (-(M : ℤ)) N := by
      intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have hd_eq : ∑ j ∈ Finset.Icc (-(M : ℤ)) N, φ (d j) * φ B ^ (-j) =
        ∑ j ∈ Finset.Icc (-(J : ℤ)) N, φ (d j) * φ B ^ (-j) := by
      refine (Finset.sum_subset hd_sub fun j hj₁ hj₂ ↦ ?_).symm
      rw [Finset.mem_Icc] at hj₁ hj₂
      rw [hvan j (by omega), map_zero, zero_mul]
    have hr_sub : Finset.Icc (-(J₀ : ℤ)) N ⊆ Finset.Icc (-(M : ℤ)) N := by
      intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have hr_eq : ∑ j ∈ Finset.Icc (-(M : ℤ)) N, φ (ratFuncDigit B f j) * φ B ^ (-j) =
        ∑ j ∈ Finset.Icc (-(J₀ : ℤ)) N, φ (ratFuncDigit B f j) * φ B ^ (-j) := by
      refine (Finset.sum_subset hr_sub fun j hj₁ hj₂ ↦ ?_).symm
      rw [Finset.mem_Icc] at hj₁ hj₂
      rw [ratFuncDigit_eq_zero_of_lt B f (by omega), map_zero, zero_mul]
    have hrew : ∑ j ∈ Finset.Icc (-(M : ℤ)) N, φ (c j) * φ B ^ (-j) =
        (f - ∑ j ∈ Finset.Icc (-(J₀ : ℤ)) N, φ (ratFuncDigit B f j) * φ B ^ (-j)) -
          (f - ∑ j ∈ Finset.Icc (-(J : ℤ)) N, φ (d j) * φ B ^ (-j)) := by
      rw [← hd_eq, ← hr_eq, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c, sub_mul]
    rw [hrew]
    exact Valuation.map_sub_lt v (inftyValuation_ratFunc_sub_partialSum_lt hB f N) (hval N)
  have hc_nonneg : ∀ k : ℕ, c (-(M : ℤ) + k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_contra hck
      set j₀ : ℤ := -(M : ℤ) + k
      have hj₀_mem : j₀ ∈ Finset.Icc (-(M : ℤ)) (k : ℤ) := by
        rw [Finset.mem_Icc]
        omega
      have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
      have hterm0 : v (φ (c j₀) * φ B ^ (-j₀)) =
          WithZero.exp (((c j₀).natDegree : ℤ) - j₀ * B.natDegree) := by
        rw [map_mul, map_zpow₀]
        change RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) (c j₀)) *
          RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j₀) = _
        rw [RatFunc.inftyValuation.polynomial Fq hck, RatFunc.inftyValuation.polynomial Fq hB0,
          ← WithZero.exp_zsmul, ← WithZero.exp_add]
        simp [sub_eq_add_neg]
      have hlt_other : ∀ j ∈ Finset.Icc (-(M : ℤ)) (k : ℤ) \ {j₀},
          v (φ (c j) * φ B ^ (-j)) < v (φ (c j₀) * φ B ^ (-j₀)) := by
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hj
        rcases lt_or_gt_of_ne hj.2 with hlt | hgt
        · have hm : (j + M).toNat < k := by omega
          have hj_eq : -(M : ℤ) + (j + M).toNat = j := by omega
          have hcj : c j = 0 := hj_eq ▸ ih _ hm
          rw [hcj, map_zero, zero_mul, map_zero, hterm0]
          exact WithZero.zero_lt_coe _
        · have h2 : v (φ (c j) * φ B ^ (-j)) < WithZero.exp (-j₀ * B.natDegree) := by
            by_cases hcj : c j = 0
            · rw [hcj, map_zero, zero_mul, map_zero]
              exact WithZero.zero_lt_coe _
            · rw [map_mul, map_zpow₀]
              change RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) (c j)) *
                RatFunc.inftyValuationDef Fq (algebraMap Fq[X] (RatFunc Fq) B) ^ (-j) < _
              rw [RatFunc.inftyValuation.polynomial Fq hcj,
                RatFunc.inftyValuation.polynomial Fq hB0,
                ← WithZero.exp_zsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
              have hdegj : (c j).natDegree < B.natDegree :=
                natDegree_lt_of_degree_lt hB (hc_deg j)
              have hB1 : (1 : ℤ) ≤ B.natDegree := by omega
              simp only [zsmul_eq_mul, Int.cast_id]
              nlinarith
          have h3 : WithZero.exp (-j₀ * B.natDegree) ≤ v (φ (c j₀) * φ B ^ (-j₀)) := by
            rw [hterm0, WithZero.exp_le_exp, neg_mul]
            omega
          exact h2.trans_le h3
      have heq := Valuation.map_sum_eq_of_lt v hj₀_mem hlt_other
      have hlt_sum := hc_sum k
      rw [heq, hterm0, WithZero.exp_lt_exp] at hlt_sum
      have hB1 : (1 : ℤ) ≤ B.natDegree := by omega
      have hjk : -j₀ ≥ -(k : ℤ) := by omega
      nlinarith
  funext j
  rw [← sub_eq_zero]
  change c j = 0
  by_cases hj : j < -(M : ℤ)
  · exact hc_van j hj
  · have hj_eq : -(M : ℤ) + (j + M).toNat = j := by omega
    exact hj_eq ▸ hc_nonneg (j + M).toNat

end RatFuncExpansion

/-! ### 3. Reciprocal $1/M(x)$ Digits, Period $T = \mathrm{ord}(B, M)$, and Minimality -/

section ReciprocalExpansion

variable {Fq : Type*} [Field Fq]

/-- Remainder `(B ^ k) % M` at step `k` in the base-`B` expansion of `1 / M`. -/
noncomputable def recipRem (B M : Fq[X]) (k : ℕ) : Fq[X] :=
  (B ^ k) % M

lemma recipRem_def (B M : Fq[X]) (k : ℕ) :
    recipRem B M k = (B ^ k) % M := rfl

@[simp]
lemma recipRem_zero (B M : Fq[X]) :
    recipRem B M 0 = 1 % M := by
  simp [recipRem]

lemma recipRem_zero_of_natDegree_pos (B : Fq[X]) {M : Fq[X]} (hM : 0 < M.natDegree) :
    recipRem B M 0 = 1 := by
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  rw [recipRem_zero, Polynomial.mod_eq_self_iff hM0]
  exact degree_lt_of_natDegree_lt hM (by simpa using hM)

lemma recipRem_succ (B M : Fq[X]) (k : ℕ) :
    recipRem B M (k + 1) = (recipRem B M k * B) % M := by
  rw [recipRem, recipRem, pow_succ, Polynomial.mul_mod,
    Polynomial.mul_mod (B ^ k % M) B M, poly_mod_mod]

lemma degree_recipRem_lt (B : Fq[X]) {M : Fq[X]} (hM : M ≠ 0) (k : ℕ) :
    (recipRem B M k).degree < M.degree :=
  Polynomial.degree_mod_lt (B ^ k) hM

lemma natDegree_recipRem_lt (B : Fq[X]) {M : Fq[X]} (hM : 0 < M.natDegree) (k : ℕ) :
    (recipRem B M k).natDegree < M.natDegree :=
  natDegree_lt_of_degree_lt hM (degree_recipRem_lt B (ne_zero_of_natDegree_pos hM) k)

/-- Zero-indexed base-`B` digit `a_{k+1} = (((B ^ k) % M) * B) / M` of `1 / M`. -/
noncomputable def recipDigit (B M : Fq[X]) (k : ℕ) : Fq[X] :=
  (((B ^ k) % M) * B) / M

lemma recipDigit_def (B M : Fq[X]) (k : ℕ) :
    recipDigit B M k = (((B ^ k) % M) * B) / M := rfl

lemma recipDigit_eq_mul_div (B M : Fq[X]) (k : ℕ) :
    recipDigit B M k = (recipRem B M k * B) / M := rfl

/-- One-indexed base-`B` digit `a_j = recipDigit B M (j - 1)` of `1 / M` (for `j ≥ 1`). -/
noncomputable def recipDigitOne (B M : Fq[X]) (j : ℕ) : Fq[X] :=
  recipDigit B M (j - 1)

@[simp]
lemma recipDigitOne_def (B M : Fq[X]) (j : ℕ) :
    recipDigitOne B M j = recipDigit B M (j - 1) := rfl

lemma recipDigitOne_succ (B M : Fq[X]) (k : ℕ) :
    recipDigitOne B M (k + 1) = recipDigit B M k := rfl

private lemma recipRem_mul_B_eq (B M : Fq[X]) (k : ℕ) :
    M * recipDigit B M k + recipRem B M (k + 1) = recipRem B M k * B := by
  rw [recipDigit_eq_mul_div, recipRem_succ]
  exact EuclideanDomain.div_add_mod (recipRem B M k * B) M

/-- Every base-`B` digit of `1 / M` has degree strictly less than `deg(B)`. -/
theorem degree_recipDigit_lt {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree) (k : ℕ) :
    (recipDigit B M k).degree < B.degree :=
  degree_mul_div_lt (Polynomial.degree_mod_lt (B ^ k) (ne_zero_of_natDegree_pos hM)) hB

/-- Every base-`B` digit of `1 / M` has `natDegree < B.natDegree`. -/
theorem natDegree_recipDigit_lt {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (k : ℕ) : (recipDigit B M k).natDegree < B.natDegree :=
  natDegree_lt_of_degree_lt hB (degree_recipDigit_lt hB hM k)

private lemma num_denom_inv_algebraMap {M : Fq[X]} (hM : 0 < M.natDegree) :
    let f : RatFunc Fq := 1 / algebraMap Fq[X] (RatFunc Fq) M
    f.num = C M.leadingCoeff⁻¹ ∧ f.denom = M * C M.leadingCoeff⁻¹ := by
  intro f
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hlc : M.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hM0
  set p : Fq[X] := C M.leadingCoeff⁻¹
  set q : Fq[X] := M * C M.leadingCoeff⁻¹
  have hq_mon : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hM0
  have hq0 : q ≠ 0 := hq_mon.ne_zero
  have hpq : IsCoprime p q := ⟨C M.leadingCoeff, 0, by
    rw [zero_mul, add_zero, ← C_mul, mul_inv_cancel₀ hlc, C_1]⟩
  have hf : f = algebraMap Fq[X] (RatFunc Fq) p / algebraMap Fq[X] (RatFunc Fq) q := by
    have hp0 : algebraMap Fq[X] (RatFunc Fq) p ≠ 0 :=
      RatFunc.algebraMap_ne_zero (C_ne_zero.mpr (inv_ne_zero hlc))
    rw [map_mul, mul_comm (algebraMap Fq[X] (RatFunc Fq) M)]
    have h := (mul_div_mul_left (1 : RatFunc Fq) (algebraMap Fq[X] (RatFunc Fq) M) hp0).symm
    rw [mul_one] at h
    exact h
  have hmul : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr hf
  have hdvd₁ : f.denom ∣ q :=
    (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left ⟨p, by rw [hmul, mul_comm]⟩
  have hdvd₂ : q ∣ f.denom :=
    hpq.symm.dvd_of_dvd_mul_left ⟨f.num, by rw [← hmul, mul_comm]⟩
  have hdenom : f.denom = q :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom f) hq_mon
      (associated_of_dvd_dvd hdvd₁ hdvd₂)
  rw [hdenom] at hmul
  exact ⟨mul_right_cancel₀ hq0 hmul, hdenom⟩

private lemma mod_mul_C_eq {A M : Fq[X]} (c : Fq) :
    (A * C c) % (M * C c) = (A % M) * C c := by
  rw [mul_comm A (C c), mul_comm M (C c), Polynomial.mul_mod_mul_left, mul_comm]

private lemma div_mul_C_eq {A M : Fq[X]} {c : Fq} (hc : c ≠ 0) :
    (A * C c) / (M * C c) = A / M := by
  by_cases hM : M = 0
  · simp [hM]
  · have hMc : M * C c ≠ 0 := mul_ne_zero hM (C_ne_zero.mpr hc)
    have hdiv₁ := EuclideanDomain.div_add_mod (A * C c) (M * C c)
    have hdiv₂ := EuclideanDomain.div_add_mod A M
    rw [mod_mul_C_eq c] at hdiv₁
    have hmul : (M * C c) * ((A * C c) / (M * C c)) = (M * C c) * (A / M) := by
      linear_combination hdiv₁ - C c * hdiv₂
    exact mul_left_cancel₀ hMc hmul

private lemma ratFuncRem_inv_algebraMap (B : Fq[X]) {M : Fq[X]} (hM : 0 < M.natDegree) (k : ℕ) :
    ratFuncRem B (1 / algebraMap Fq[X] (RatFunc Fq) M) k =
      (B ^ k % M) * C M.leadingCoeff⁻¹ := by
  obtain ⟨hnum, hdenom⟩ := num_denom_inv_algebraMap hM
  induction k with
  | zero =>
    rw [ratFuncRem_zero, hnum, hdenom, pow_zero]
    simpa using mod_mul_C_eq (A := 1) (M := M) M.leadingCoeff⁻¹
  | succ k ih =>
    rw [ratFuncRem_succ, ih, hdenom, pow_succ, mul_right_comm]
    rw [mod_mul_C_eq (A := (B ^ k % M) * B) (M := M) M.leadingCoeff⁻¹, Polynomial.mul_mod,
      Polynomial.mul_mod (B ^ k) B M, poly_mod_mod]

/-- For `0 < B.natDegree` and `0 < M.natDegree`, the `j`-th base-`B` digit of `1 / M` equals
`recipDigit B M (j.toNat - 1)` for `j > 0` and `0` for `j ≤ 0`. -/
theorem ratFuncDigit_inv_algebraMap {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (j : ℤ) :
    ratFuncDigit B (1 / algebraMap Fq[X] (RatFunc Fq) M) j =
      if 0 < j then recipDigit B M (j.toNat - 1) else 0 := by
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hcinv : M.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hM0)
  obtain ⟨hnum, hdenom⟩ := num_denom_inv_algebraMap hM
  split_ifs with hj
  · rw [ratFuncDigit_pos B _ hj, ratFuncRem_inv_algebraMap B hM, hdenom, recipDigit,
      mul_right_comm, div_mul_C_eq hcinv]
  · have hj0 : j ≤ 0 := le_of_not_gt hj
    rw [ratFuncDigit_nonpos B _ hj0, hnum, hdenom]
    have hq0 : M * C M.leadingCoeff⁻¹ ≠ 0 := mul_ne_zero hM0 (C_ne_zero.mpr hcinv)
    have hlt : (C M.leadingCoeff⁻¹).degree < (M * C M.leadingCoeff⁻¹).degree := by
      rw [Polynomial.degree_C hcinv, Polynomial.degree_mul, Polynomial.degree_C hcinv, add_zero,
        degree_eq_natDegree hM0]
      exact WithBot.coe_lt_coe.mpr hM
    rw [(Polynomial.div_eq_zero_iff hq0).mpr hlt, qExpansionCoeff_zero hB]

/-- Exact remainder identity for the base-`B` partial sums of `1 / M`. -/
theorem inv_algebraMap_sub_partialSum_eq {B M : Fq[X]} (hB : 0 < B.natDegree)
    (hM : 0 < M.natDegree) (N : ℕ) :
    (1 : RatFunc Fq) / algebraMap Fq[X] (RatFunc Fq) M -
      ∑ k ∈ Finset.range N,
        algebraMap Fq[X] (RatFunc Fq) (recipDigit B M k) /
          (algebraMap Fq[X] (RatFunc Fq) B) ^ (k + 1) =
      algebraMap Fq[X] (RatFunc Fq) (B ^ N % M) /
        (algebraMap Fq[X] (RatFunc Fq) M * (algebraMap Fq[X] (RatFunc Fq) B) ^ N) := by
  set φ := algebraMap Fq[X] (RatFunc Fq)
  have hB0 : φ B ≠ 0 := RatFunc.algebraMap_ne_zero (ne_zero_of_natDegree_pos hB)
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hφM0 : φ M ≠ 0 := RatFunc.algebraMap_ne_zero hM0
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    have hlt : (1 : Fq[X]).degree < M.degree := by
      rw [Polynomial.degree_one, degree_eq_natDegree hM0]
      exact WithBot.coe_lt_coe.mpr hM
    rw [(Polynomial.mod_eq_self_iff hM0).mpr hlt, map_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    have hpowS : φ B ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hB0
    rw [eq_div_iff (mul_ne_zero hφM0 hpowS), sub_mul]
    have h1 : φ (B ^ N % M) / (φ M * φ B ^ N) * (φ M * φ B ^ (N + 1)) =
        φ ((B ^ N % M) * B) := by
      rw [map_mul]
      field_simp [hφM0, hB0]
      ring
    have h2 : φ (recipDigit B M N) / φ B ^ (N + 1) * (φ M * φ B ^ (N + 1)) =
        φ (M * recipDigit B M N) := by
      rw [map_mul]
      field_simp [hφM0, hB0]
    have hsub : (B ^ N % M) * B - M * ((B ^ N % M) * B / M) = ((B ^ N % M) * B) % M :=
      (eq_sub_of_add_eq' (EuclideanDomain.div_add_mod ((B ^ N % M) * B) M)).symm
    have hmod : ((B ^ N % M) * B) % M = B ^ (N + 1) % M := by
      rw [pow_succ, Polynomial.mul_mod, Polynomial.mul_mod (B ^ N) B M, poly_mod_mod]
    rw [h1, h2, ← map_sub, recipDigit, hsub, hmod]

/-- Convergence of the base-`B` expansion of `1 / M` in `RatFunc.CompletionAtInfty Fq`. -/
theorem hasSum_recipDigit [DecidableEq (RatFunc Fq)] {B M : Fq[X]} (hB : 0 < B.natDegree)
    (hM : 0 < M.natDegree) :
    HasSum (fun k : ℕ ↦
      (algebraMap Fq[X] (RatFunc Fq) (recipDigit B M k) /
        (algebraMap Fq[X] (RatFunc Fq) B) ^ (k + 1) : RatFunc.CompletionAtInfty Fq))
      (1 / algebraMap Fq[X] (RatFunc Fq) M : RatFunc.CompletionAtInfty Fq) := by
  set φ := algebraMap Fq[X] (RatFunc Fq)
  set f : RatFunc Fq := 1 / φ M
  set u : ℕ → RatFunc Fq := fun k ↦ φ (recipDigit B M k) / φ B ^ (k + 1)
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hfun : (fun k : ℕ ↦
      (φ (recipDigit B M k) : RatFunc.CompletionAtInfty Fq) /
        (φ B : RatFunc.CompletionAtInfty Fq) ^ (k + 1)) =
      fun k : ℕ ↦ (u k : RatFunc.CompletionAtInfty Fq) := by
    funext k
    set ι := algebraMap (RatFunc Fq) (RatFunc.CompletionAtInfty Fq)
    change ι (φ (recipDigit B M k)) / ι (φ B) ^ (k + 1) = ι (u k)
    rw [← map_pow ι, ← map_div₀ ι]
  have hf_eq : (1 / (φ M : RatFunc.CompletionAtInfty Fq)) = (f : RatFunc.CompletionAtInfty Fq) := by
    set ι := algebraMap (RatFunc Fq) (RatFunc.CompletionAtInfty Fq)
    change 1 / ι (φ M) = ι (1 / φ M)
    rw [map_div₀ ι, map_one ι]
  rw [hfun, hf_eq]
  refine hasSum_of_valued (u := u) (a := f) fun K ↦ ?_
  set N : ℕ := (-K).toNat
  refine ⟨N, ?_, ?_⟩
  · have hle : WithZero.exp (-(N : ℤ) * B.natDegree) ≤ WithZero.exp K := by
      rw [WithZero.exp_le_exp]
      have h1 : (1 : ℤ) ≤ B.natDegree := by omega
      have hN : -(N : ℤ) ≤ K := by omega
      nlinarith
    calc RatFunc.inftyValuation Fq (∑ k ∈ Finset.range N, u k - f)
        = RatFunc.inftyValuation Fq (f - ∑ k ∈ Finset.range N, u k) :=
          Valuation.map_sub_swap _ _ _
      _ = RatFunc.inftyValuation Fq (φ (B ^ N % M) / (φ M * φ B ^ N)) := by
          rw [inv_algebraMap_sub_partialSum_eq hB hM N]
      _ < WithZero.exp (-(N : ℤ) * B.natDegree) :=
          inftyValuation_algebraMap_div_lt (Polynomial.degree_mod_lt (B ^ N) hM0) hB N
      _ ≤ WithZero.exp K := hle
  · intro m hm
    have hrew : u m = φ (recipDigit B M m) * φ B ^ (-((m + 1 : ℕ) : ℤ)) := by
      change φ (recipDigit B M m) / φ B ^ (m + 1) = _
      rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
    rw [hrew]
    have hlt := inftyValuation_digit_mul_zpow_lt hB (degree_recipDigit_lt hB hM m) (m + 1 : ℕ)
    have hle : WithZero.exp (-(((m + 1 : ℕ) : ℤ) - 1) * B.natDegree) ≤ WithZero.exp K := by
      rw [WithZero.exp_le_exp]
      have h1 : (1 : ℤ) ≤ B.natDegree := by omega
      have hm0 : (0 : ℤ) ≤ (((m + 1 : ℕ) : ℤ) - 1) := by omega
      have hmK : -(((m + 1 : ℕ) : ℤ) - 1) ≤ K := by omega
      nlinarith
    exact hlt.trans_le hle

/-- The period `T = ord(B, M)` of the base-`B` expansion of `1 / M`, defined as the
multiplicative order of `B mod M` in `𝔽_q[x] / (M)`. -/
noncomputable def recipPeriod (B M : Fq[X]) : ℕ :=
  orderOf (Ideal.Quotient.mk (Ideal.span {M}) B)

lemma recipPeriod_def (B M : Fq[X]) :
    recipPeriod B M = orderOf (Ideal.Quotient.mk (Ideal.span {M}) B) := rfl

private noncomputable def recipUnit (B M : Fq[X]) (hcop : IsCoprime M B) :
    (Fq[X] ⧸ Ideal.span {M})ˣ := by
  classical
  have hisUnit : IsUnit (Ideal.Quotient.mk (Ideal.span {M}) B) := by
    obtain ⟨a, b, hab⟩ := hcop
    have hM0 : Ideal.Quotient.mk (Ideal.span {M}) M = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {M})) hab
    simp only [map_add, map_mul, map_one, hM0, mul_zero, zero_add] at h1
    exact ⟨⟨Ideal.Quotient.mk (Ideal.span {M}) B, Ideal.Quotient.mk (Ideal.span {M}) b,
      by rw [mul_comm]; exact h1, h1⟩, rfl⟩
  exact hisUnit.unit

private lemma recipUnit_val (B M : Fq[X]) (hcop : IsCoprime M B) :
    (recipUnit B M hcop : Fq[X] ⧸ Ideal.span {M}) = Ideal.Quotient.mk (Ideal.span {M}) B := by
  classical
  simp [recipUnit]

private lemma orderOf_recipUnit (B M : Fq[X]) (hcop : IsCoprime M B) :
    orderOf (recipUnit B M hcop) = recipPeriod B M := by
  rw [recipPeriod, ← recipUnit_val B M hcop]
  exact (orderOf_injective (Units.coeHom (Fq[X] ⧸ Ideal.span {M})) Units.val_injective
    (recipUnit B M hcop)).symm

/-- When `0 < M.natDegree` and `IsCoprime M B`, the period `recipPeriod B M` is positive. -/
theorem recipPeriod_pos {B M : Fq[X]} (hM : 0 < M.natDegree) (hcop : IsCoprime M B)
    [Finite Fq] : 0 < recipPeriod B M := by
  have hfin : Finite (Fq[X] ⧸ Ideal.span {M}) :=
    finite_quotient_span (ne_zero_of_natDegree_pos hM)
  have hfinU : Finite (Fq[X] ⧸ Ideal.span {M})ˣ := Finite.of_injective _ Units.val_injective
  rw [← orderOf_recipUnit B M hcop]
  exact (isOfFinOrder_of_finite (recipUnit B M hcop)).orderOf_pos

/-- Lagrange's theorem for `T = ord(B, M)`: `recipPeriod B M ∣ polyTotient M`. -/
theorem recipPeriod_dvd_polyTotient {B M : Fq[X]} (hM : 0 < M.natDegree) (hcop : IsCoprime M B)
    [Finite Fq] : recipPeriod B M ∣ polyTotient M := by
  have hfin : Finite (Fq[X] ⧸ Ideal.span {M}) :=
    finite_quotient_span (ne_zero_of_natDegree_pos hM)
  have hfinU : Finite (Fq[X] ⧸ Ideal.span {M})ˣ := Finite.of_injective _ Units.val_injective
  rw [← orderOf_recipUnit B M hcop, polyTotient]
  exact orderOf_dvd_natCard (recipUnit B M hcop)

/-- By definition of `T = ord(B, M)`, `M` divides `B ^ T - 1`. -/
theorem dvd_pow_recipPeriod_sub_one (B M : Fq[X]) :
    M ∣ (B ^ recipPeriod B M - 1) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one,
    recipPeriod, pow_orderOf_eq_one, sub_self]

/-- If `M` does not divide `B - 1`, then `recipPeriod B M ≥ 2`. -/
theorem two_le_recipPeriod_of_not_dvd_sub_one {B M : Fq[X]} (hM : 0 < M.natDegree)
    (hcop : IsCoprime M B) (hdvd : ¬ (M ∣ (B - 1))) [Finite Fq] :
    2 ≤ recipPeriod B M := by
  have hpos := recipPeriod_pos hM hcop
  by_contra! hlt
  have h1 : recipPeriod B M = 1 := by omega
  have hdiv := dvd_pow_recipPeriod_sub_one B M
  rw [h1, pow_one] at hdiv
  exact hdvd hdiv

private lemma mod_eq_mod_of_mk_eq {p q M : Fq[X]} (hM : M ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {M}) p = Ideal.Quotient.mk (Ideal.span {M}) q) :
    p % M = q % M := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨k, hk⟩ := h
  have hdvd : M ∣ p % M - q % M := by
    have hp := EuclideanDomain.div_add_mod p M
    have hq := EuclideanDomain.div_add_mod q M
    exact ⟨k - (p / M - q / M), by linear_combination hk + hp - hq⟩
  have hdeg : (p % M - q % M).degree < M.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (Polynomial.degree_mod_lt p hM) (Polynomial.degree_mod_lt q hM))
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg)

/-- Pure periodicity of the base-`B` digits of `1 / M`: `a_{k + T} = a_k` for all `k`. -/
theorem recipDigit_periodic {B M : Fq[X]} (hM : 0 < M.natDegree) (hcop : IsCoprime M B) (k : ℕ) :
    recipDigit B M (k + recipPeriod B M) = recipDigit B M k := by
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hu_pow : (recipUnit B M hcop : Fq[X] ⧸ Ideal.span {M}) ^ recipPeriod B M = 1 := by
    rw [← orderOf_recipUnit B M hcop, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      Units.val_one]
  have hpowB : Ideal.Quotient.mk (Ideal.span {M}) (B ^ recipPeriod B M) = 1 := by
    rw [map_pow, ← recipUnit_val B M hcop, hu_pow]
  have hmk : Ideal.Quotient.mk (Ideal.span {M}) (B ^ (k + recipPeriod B M)) =
      Ideal.Quotient.mk (Ideal.span {M}) (B ^ k) := by
    rw [pow_add, map_mul, hpowB, mul_one]
  rw [recipDigit, recipDigit, mod_eq_mod_of_mk_eq hM0 hmk]

/-- One-indexed periodicity of the base-`B` digits of `1 / M`: for `0 < j`,
`recipDigitOne B M (j + recipPeriod B M) = recipDigitOne B M j`. -/
theorem recipDigitOne_periodic {B M : Fq[X]} (hM : 0 < M.natDegree) (hcop : IsCoprime M B)
    {j : ℕ} (hj : 0 < j) :
    recipDigitOne B M (j + recipPeriod B M) = recipDigitOne B M j := by
  rw [recipDigitOne, recipDigitOne, Nat.sub_add_comm hj]
  exact recipDigit_periodic hM hcop (j - 1)

/-- Minimality of `T = recipPeriod B M` among all positive periods `p` of `recipDigit B M`. -/
theorem recipPeriod_dvd_of_periodic {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (hcop : IsCoprime M B) {p : ℕ} (hp : 0 < p)
    (hper : ∀ k : ℕ, recipDigit B M (k + p) = recipDigit B M k) :
    recipPeriod B M ∣ p := by
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_pos hB
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_pos hM
  have hdiff : ∀ k : ℕ,
      recipRem B M (k + p) - recipRem B M k = (recipRem B M p - recipRem B M 0) * B ^ k := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_zero, mul_one]
    | succ k ih =>
      have h1 := recipRem_mul_B_eq B M (k + p)
      have h2 := recipRem_mul_B_eq B M k
      rw [hper k] at h1
      have hstep : recipRem B M (k + 1 + p) - recipRem B M (k + 1) =
          (recipRem B M (k + p) - recipRem B M k) * B := by
        rw [show k + 1 + p = k + p + 1 by omega]
        linear_combination h1 - h2
      rw [hstep, ih, pow_succ, mul_assoc]
  have hrp : recipRem B M p = recipRem B M 0 := by
    by_contra hne
    have hsub0 : recipRem B M p - recipRem B M 0 ≠ 0 := sub_ne_zero.mpr hne
    set k : ℕ := M.natDegree
    have hpow0 : B ^ k ≠ 0 := pow_ne_zero k hB0
    have hdeg_rhs : ((recipRem B M p - recipRem B M 0) * B ^ k).natDegree =
        (recipRem B M p - recipRem B M 0).natDegree + k * B.natDegree := by
      rw [Polynomial.natDegree_mul hsub0 hpow0, Polynomial.natDegree_pow]
    have hdeg_lhs : (recipRem B M (k + p) - recipRem B M k).degree < M.degree :=
      (Polynomial.degree_sub_le _ _).trans_lt
        (max_lt (degree_recipRem_lt B hM0 (k + p)) (degree_recipRem_lt B hM0 k))
    have hnat_lhs : (recipRem B M (k + p) - recipRem B M k).natDegree < M.natDegree :=
      natDegree_lt_of_degree_lt hM hdeg_lhs
    rw [hdiff k, hdeg_rhs] at hnat_lhs
    have hle : k ≤ (recipRem B M p - recipRem B M 0).natDegree + k * B.natDegree := by
      nlinarith
    omega
  rw [recipRem, recipRem_zero_of_natDegree_pos B hM] at hrp
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hu_pow : (recipUnit B M hcop) ^ p = 1 := by
    ext
    push_cast
    rw [recipUnit_val, ← map_pow, ← hp1, pow_succ, ← pow_succ, hp1,
      ← map_one (Ideal.Quotient.mk (Ideal.span {M})), ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdiv := EuclideanDomain.div_add_mod (B ^ p) M
    rw [hrp] at hdiv
    exact ⟨B ^ p / M, by linear_combination hdiv.symm⟩
  rw [← orderOf_recipUnit B M hcop, orderOf_dvd_iff_pow_eq_one]
  exact hu_pow

/-- Every positive period `p` of `recipDigit B M` satisfies `recipPeriod B M ≤ p`. -/
theorem recipPeriod_le_of_periodic {B M : Fq[X]} (hB : 0 < B.natDegree) (hM : 0 < M.natDegree)
    (hcop : IsCoprime M B) {p : ℕ} (hp : 0 < p)
    (hper : ∀ k : ℕ, recipDigit B M (k + p) = recipDigit B M k) :
    recipPeriod B M ≤ p :=
  Nat.le_of_dvd hp (recipPeriod_dvd_of_periodic hB hM hcop hp hper)

end ReciprocalExpansion

end Papers.arxiv_2108_10142
