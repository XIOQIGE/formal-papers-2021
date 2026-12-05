module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Noncommutative
   Henselizations", arXiv:2101.08098 (v1), https://arxiv.org/abs/2101.08098. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Opposite-Ring Polynomial Duality and Subset-Coefficient Polynomials $S[x]$

This module provides the polynomial infrastructure for Subsections 2.2–2.4 and 2.12 of Masood
Aryapoor, *Noncommutative Henselizations* (`arXiv:2101.08098v1`):

1. **Opposite-ring duality for univariate polynomials**: the canonical ring isomorphism
   `mulOppositeRingEquiv : (A[X])ᵐᵒᵖ ≃+* (Aᵐᵒᵖ)[X]` acting coefficientwise via
   `MulOpposite.op`, together with its full `@[simp]` API for coefficients, monomials, constants,
   `X`, degrees, monicity, `Polynomial.map`, and quotient rings
   `quotientMulOppositeRingEquiv : (A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal`.
2. **Subset-coefficient polynomials $S[x]$** (Subsection 2.2): `MemCoeffs S p` asserting
   `∀ n : ℕ, p.coeff n ∈ S`, closure under ring and ideal operations, quotient-map vanishing
   modulo two-sided ideals, and commutator-ideal coefficient bounds for polynomial products.

## Main declarations

* `Papers.«arxiv-2101.08098».mulOppositeRingEquiv`: canonical ring isomorphism
  `(A[X])ᵐᵒᵖ ≃+* (Aᵐᵒᵖ)[X]`.
* `Papers.«arxiv-2101.08098».quotientMulOppositeRingEquiv`: canonical ring isomorphism
  `(A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal` for a two-sided ideal `I : Ideal A`.
* `Papers.«arxiv-2101.08098».MemCoeffs`: predicate $p \in S[x]$ (`∀ n : ℕ, p.coeff n ∈ S`).
* `Papers.«arxiv-2101.08098».map_quotient_mk_eq_zero_iff`,
  `Papers.«arxiv-2101.08098».map_quotient_mk_eq_iff`: vanishing and congruence modulo
  `Ideal.Quotient.mk I` in terms of `MemCoeffs`.
* `Papers.«arxiv-2101.08098».memCoeffs_commutator_of_memCoeffs`,
  `Papers.«arxiv-2101.08098».memCoeffs_mul_commutator_of_memCoeffs`: commutator-ideal coefficient
  bounds for polynomial products.

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 2.2 (*Coprime polynomials*): `MemCoeffs`, `map_quotient_mk_eq_zero_iff`,
    `map_quotient_mk_eq_iff`.
  - Subsection 2.12 (`\label{HenselianRings}`): `memCoeffs_commutator_of_memCoeffs`,
    `memCoeffs_mul_commutator_of_memCoeffs`.
-/

@[expose] public section

namespace Papers.arxiv_2101_08098

open Polynomial MulOpposite

/-! ### 1. Opposite-ring duality for univariate polynomials -/

section MulOpposite

variable {A B : Type*} [Ring A] [Ring B]

variable (A) in
/-- Canonical ring isomorphism `(A[X])ᵐᵒᵖ ≃+* (Aᵐᵒᵖ)[X]` sending `MulOpposite.op p` to the
polynomial whose `n`-th coefficient is `MulOpposite.op (p.coeff n)`. -/
noncomputable def mulOppositeRingEquiv : (A[X])ᵐᵒᵖ ≃+* (Aᵐᵒᵖ)[X] :=
  opRingEquiv A

variable (A) in
/-- Unfolding equation identifying `mulOppositeRingEquiv A` with `Polynomial.opRingEquiv A`. -/
theorem mulOppositeRingEquiv_def :
    mulOppositeRingEquiv A = opRingEquiv A :=
  rfl

/-- Coefficient formula for `mulOppositeRingEquiv`. -/
@[simp, grind =]
theorem coeff_mulOppositeRingEquiv (p : (A[X])ᵐᵒᵖ) (n : ℕ) :
    (mulOppositeRingEquiv A p).coeff n = op ((unop p).coeff n) :=
  coeff_opRingEquiv p n

/-- Coefficient formula for `mulOppositeRingEquiv` applied to `MulOpposite.op p`. -/
theorem coeff_mulOppositeRingEquiv_op (p : A[X]) (n : ℕ) :
    (mulOppositeRingEquiv A (op p)).coeff n = op (p.coeff n) :=
  coeff_opRingEquiv (op p) n

/-- Coefficient formula for `(mulOppositeRingEquiv A).symm`. -/
@[simp, grind =]
theorem coeff_mulOppositeRingEquiv_symm (q : (Aᵐᵒᵖ)[X]) (n : ℕ) :
    (unop ((mulOppositeRingEquiv A).symm q)).coeff n = unop (q.coeff n) := by
  apply op_injective
  rw [← coeff_mulOppositeRingEquiv, RingEquiv.apply_symm_apply, op_unop]

/-- `mulOppositeRingEquiv` sends `op (monomial n a)` to `monomial n (op a)`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_op_monomial (n : ℕ) (a : A) :
    mulOppositeRingEquiv A (op (monomial n a)) = monomial n (op a) :=
  opRingEquiv_op_monomial n a

/-- `mulOppositeRingEquiv` sends `op (C a)` to `C (op a)`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_op_C (a : A) :
    mulOppositeRingEquiv A (op (C a)) = C (op a) :=
  opRingEquiv_op_C a

/-- `mulOppositeRingEquiv` sends `op X` to `X`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_op_X :
    mulOppositeRingEquiv A (op (X : A[X])) = X :=
  opRingEquiv_op_X

/-- `(mulOppositeRingEquiv A).symm` sends `monomial n a` to `op (monomial n (unop a))`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_symm_monomial (n : ℕ) (a : Aᵐᵒᵖ) :
    (mulOppositeRingEquiv A).symm (monomial n a) = op (monomial n (unop a)) :=
  opRingEquiv_symm_monomial n a

/-- `(mulOppositeRingEquiv A).symm` sends `C a` to `op (C (unop a))`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_symm_C (a : Aᵐᵒᵖ) :
    (mulOppositeRingEquiv A).symm (C a) = op (C (unop a)) :=
  opRingEquiv_symm_C a

/-- `(mulOppositeRingEquiv A).symm` sends `X` to `op X`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_symm_X :
    (mulOppositeRingEquiv A).symm (X : (Aᵐᵒᵖ)[X]) = op X :=
  opRingEquiv_symm_X

/-- `mulOppositeRingEquiv` preserves the support of a polynomial. -/
@[simp, grind =]
theorem support_mulOppositeRingEquiv (p : (A[X])ᵐᵒᵖ) :
    (mulOppositeRingEquiv A p).support = (unop p).support :=
  support_opRingEquiv p

/-- `mulOppositeRingEquiv` preserves `Polynomial.degree`. -/
@[simp, grind =]
theorem degree_mulOppositeRingEquiv (p : (A[X])ᵐᵒᵖ) :
    (mulOppositeRingEquiv A p).degree = (unop p).degree := by
  simp only [degree, support_mulOppositeRingEquiv]

/-- `mulOppositeRingEquiv` preserves `Polynomial.natDegree`. -/
@[simp, grind =]
theorem natDegree_mulOppositeRingEquiv (p : (A[X])ᵐᵒᵖ) :
    (mulOppositeRingEquiv A p).natDegree = (unop p).natDegree :=
  natDegree_opRingEquiv p

/-- `mulOppositeRingEquiv` maps leading coefficients via `MulOpposite.op`. -/
@[simp, grind =]
theorem leadingCoeff_mulOppositeRingEquiv (p : (A[X])ᵐᵒᵖ) :
    (mulOppositeRingEquiv A p).leadingCoeff = op (unop p).leadingCoeff :=
  leadingCoeff_opRingEquiv p

/-- `mulOppositeRingEquiv` preserves and reflects monicity. -/
@[simp, grind =]
theorem monic_mulOppositeRingEquiv_iff {p : (A[X])ᵐᵒᵖ} :
    (mulOppositeRingEquiv A p).Monic ↔ (unop p).Monic := by
  rw [Monic.def, Monic.def, leadingCoeff_mulOppositeRingEquiv, op_eq_one_iff]

/-- Compatibility of `mulOppositeRingEquiv` with `Polynomial.map` along any ring homomorphism
`f : A →+* B`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_op_map (f : A →+* B) (p : A[X]) :
    mulOppositeRingEquiv B (op (p.map f)) =
      (mulOppositeRingEquiv A (op p)).map (RingHom.op f) := by
  ext n
  simp

/-- Compatibility of `(mulOppositeRingEquiv B).symm` with `Polynomial.map` along `RingHom.op f`. -/
@[simp, grind =]
theorem mulOppositeRingEquiv_symm_map (f : A →+* B) (q : (Aᵐᵒᵖ)[X]) :
    (mulOppositeRingEquiv B).symm (q.map (RingHom.op f)) =
      op ((unop ((mulOppositeRingEquiv A).symm q)).map f) := by
  apply (mulOppositeRingEquiv B).injective
  rw [RingEquiv.apply_symm_apply, mulOppositeRingEquiv_op_map]
  simp

/-- Canonical ring isomorphism `(A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal` for a two-sided
ideal `I : Ideal A`, identifying `op (Ideal.Quotient.mk I a)` with
`Ideal.Quotient.mk I.toTwoSided.op.asIdeal (op a)`. -/
def quotientMulOppositeRingEquiv (I : Ideal A) [I.IsTwoSided] :
    (A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal :=
  RingEquiv.ofRingHom
    ((RingEquiv.opOp (Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal)).symm.toRingHom.comp
      (RingHom.op (Ideal.Quotient.lift I
        ((RingHom.op (Ideal.Quotient.mk I.toTwoSided.op.asIdeal)).comp
          (RingEquiv.opOp A).toRingHom)
        fun a ha ↦ by
          change op (Ideal.Quotient.mk I.toTwoSided.op.asIdeal (op a)) = 0
          rw [op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
          simpa using ha)))
    (Ideal.Quotient.lift I.toTwoSided.op.asIdeal
      (RingHom.op (Ideal.Quotient.mk I)) fun x hx ↦ by
        have hxI : unop x ∈ I := by simpa using hx
        change op (Ideal.Quotient.mk I (unop x)) = 0
        rw [op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
        exact hxI)
    (by
      ext x
      induction x using MulOpposite.rec' with
      | _ a => rfl)
    (by
      apply RingHom.ext
      intro y
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (unop y)
      rw [← op_unop y, ← ha]
      rfl)

/-- Forward evaluation of `quotientMulOppositeRingEquiv` on `op (Ideal.Quotient.mk I a)`. -/
@[simp, grind =]
theorem quotientMulOppositeRingEquiv_op_mk (I : Ideal A) [I.IsTwoSided] (a : A) :
    quotientMulOppositeRingEquiv I (op (Ideal.Quotient.mk I a)) =
      Ideal.Quotient.mk I.toTwoSided.op.asIdeal (op a) :=
  rfl

/-- Inverse evaluation of `quotientMulOppositeRingEquiv` on
`Ideal.Quotient.mk I.toTwoSided.op.asIdeal (op a)`. -/
@[simp, grind =]
theorem quotientMulOppositeRingEquiv_symm_mk_op (I : Ideal A) [I.IsTwoSided] (a : A) :
    (quotientMulOppositeRingEquiv I).symm
        (Ideal.Quotient.mk I.toTwoSided.op.asIdeal (op a)) =
      op (Ideal.Quotient.mk I a) :=
  rfl

/-- Composition of `quotientMulOppositeRingEquiv I` with `RingHom.op (Ideal.Quotient.mk I)` equals
`Ideal.Quotient.mk I.toTwoSided.op.asIdeal`. -/
@[simp, grind =]
theorem quotientMulOppositeRingEquiv_comp_op_mk (I : Ideal A) [I.IsTwoSided] :
    (quotientMulOppositeRingEquiv I :
        (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal).comp
      (RingHom.op (Ideal.Quotient.mk I)) =
    Ideal.Quotient.mk I.toTwoSided.op.asIdeal :=
  rfl

/-- Mapping a polynomial in `(Aᵐᵒᵖ)[X]` along `RingHom.op (Ideal.Quotient.mk I)` and then
`quotientMulOppositeRingEquiv I` equals mapping along
`Ideal.Quotient.mk I.toTwoSided.op.asIdeal`. -/
@[simp, grind =]
theorem map_quotientMulOppositeRingEquiv_map_op_mk (I : Ideal A) [I.IsTwoSided]
    (q : (Aᵐᵒᵖ)[X]) :
    (q.map (RingHom.op (Ideal.Quotient.mk I))).map
        (quotientMulOppositeRingEquiv I :
          (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal) =
      q.map (Ideal.Quotient.mk I.toTwoSided.op.asIdeal) := by
  rw [Polynomial.map_map, quotientMulOppositeRingEquiv_comp_op_mk]

/-- Compatibility of `mulOppositeRingEquiv` with reduction modulo a two-sided ideal `I : Ideal A`
across `quotientMulOppositeRingEquiv`. -/
@[grind =]
theorem map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv (I : Ideal A) [I.IsTwoSided]
    (p : A[X]) :
    (mulOppositeRingEquiv (A ⧸ I) (op (p.map (Ideal.Quotient.mk I)))).map
        (quotientMulOppositeRingEquiv I :
          (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal) =
      (mulOppositeRingEquiv A (op p)).map (Ideal.Quotient.mk I.toTwoSided.op.asIdeal) := by
  simp

end MulOpposite

/-! ### 2. Subset-coefficient polynomials $S[x]$ and commutator bounds -/

section MemCoeffsSemiring

variable {A : Type*} [Semiring A]

/-- For a subset `S : Set A` of a semiring `A`, `MemCoeffs S p` asserts that every coefficient of
`p : A[X]` belongs to `S` (representing $p \in S[x]$ when $0 \in S$). -/
def MemCoeffs (S : Set A) (p : A[X]) : Prop :=
  ∀ n : ℕ, p.coeff n ∈ S

/-- Unfolding equation for `MemCoeffs`. -/
theorem memCoeffs_def (S : Set A) (p : A[X]) :
    MemCoeffs S p = (∀ n : ℕ, p.coeff n ∈ S) :=
  rfl

/-- Elementwise coefficient characterization of `MemCoeffs`. -/
@[simp, grind =]
theorem memCoeffs_iff {S : Set A} {p : A[X]} :
    MemCoeffs S p ↔ ∀ n : ℕ, p.coeff n ∈ S :=
  Iff.rfl

/-- Monotonicity of `MemCoeffs` in the coefficient set `S`. -/
theorem MemCoeffs.mono {S T : Set A} (hST : S ⊆ T) {p : A[X]} (hp : MemCoeffs S p) :
    MemCoeffs T p :=
  fun n ↦ hST (hp n)

/-- The zero polynomial satisfies `MemCoeffs S 0` whenever `0 ∈ S`. -/
theorem memCoeffs_zero {S : Set A} (h0 : (0 : A) ∈ S) : MemCoeffs S (0 : A[X]) :=
  fun _ ↦ by simpa using h0

/-- `MemCoeffs S 0` holds if and only if `0 ∈ S`. -/
theorem memCoeffs_zero_iff {S : Set A} : MemCoeffs S (0 : A[X]) ↔ (0 : A) ∈ S :=
  ⟨fun h ↦ by simpa using h 0, memCoeffs_zero⟩

/-- A constant polynomial `C a` satisfies `MemCoeffs S (C a)` when `0 ∈ S` and `a ∈ S`. -/
theorem memCoeffs_C {S : Set A} (h0 : (0 : A) ∈ S) {a : A} (ha : a ∈ S) :
    MemCoeffs S (C a) := by
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact h0

/-- A monomial `monomial n a` satisfies `MemCoeffs S (monomial n a)` when `0 ∈ S` and `a ∈ S`. -/
theorem memCoeffs_monomial {S : Set A} (h0 : (0 : A) ∈ S) (n : ℕ) {a : A} (ha : a ∈ S) :
    MemCoeffs S (monomial n a) := by
  intro k
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact h0

/-- A single term `C a * X ^ n` satisfies `MemCoeffs S (C a * X ^ n)` when `0 ∈ S` and `a ∈ S`. -/
theorem memCoeffs_C_mul_X_pow {S : Set A} (h0 : (0 : A) ∈ S) {a : A} (ha : a ∈ S) (n : ℕ) :
    MemCoeffs S (C a * X ^ n) := by
  rw [C_mul_X_pow_eq_monomial]
  exact memCoeffs_monomial h0 n ha

/-- Closure of `MemCoeffs S` under addition when `S` is closed under addition. -/
theorem MemCoeffs.add {S : Set A} (hadd : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a + b ∈ S)
    {p q : A[X]} (hp : MemCoeffs S p) (hq : MemCoeffs S q) :
    MemCoeffs S (p + q) :=
  fun n ↦ coeff_add p q n ▸ hadd (hp n) (hq n)

/-- Closure of `MemCoeffs` under addition for any additive submonoid-like carrier `I`. -/
theorem MemCoeffs.add_of_addSubmonoidClass {σ : Type*} [SetLike σ A] [AddSubmonoidClass σ A]
    (I : σ) {p q : A[X]} (hp : MemCoeffs (I : Set A) p) (hq : MemCoeffs (I : Set A) q) :
    MemCoeffs (I : Set A) (p + q) :=
  hp.add (fun _ _ ha hb ↦ add_mem ha hb) hq

/-- Closure of `MemCoeffs` under finite sums for any additive submonoid-like carrier. -/
theorem memCoeffs_sum {σ ι : Type*} [SetLike σ A] [AddSubmonoidClass σ A] (I : σ)
    (s : Finset ι) (f : ι → A[X]) (hf : ∀ i ∈ s, MemCoeffs (I : Set A) (f i)) :
    MemCoeffs (I : Set A) (∑ i ∈ s, f i) := by
  intro n
  rw [finsetSum_coeff]
  exact sum_mem fun i hi ↦ hf i hi n

/-- Product of two polynomials with coefficients in `S₁` and `S₂` has coefficients in `J` whenever
`S₁ * S₂ ⊆ J` for an additive submonoid-like carrier `J`. -/
theorem MemCoeffs.mul_of_mul_mem {σ : Type*} [SetLike σ A] [AddSubmonoidClass σ A]
    {S₁ S₂ : Set A} (J : σ) (hmul : ∀ ⦃x y⦄, x ∈ S₁ → y ∈ S₂ → x * y ∈ J)
    {p q : A[X]} (hp : MemCoeffs S₁ p) (hq : MemCoeffs S₂ q) :
    MemCoeffs (J : Set A) (p * q) := by
  intro n
  rw [coeff_mul]
  exact sum_mem fun uv _ ↦ hmul (hp uv.1) (hq uv.2)

/-- For a left ideal `I : Ideal A`, `I[X]` is closed under left multiplication by arbitrary
polynomials in `A[X]`. -/
theorem MemCoeffs.mul_left (I : Ideal A) (p : A[X]) {q : A[X]}
    (hq : MemCoeffs (I : Set A) q) :
    MemCoeffs (I : Set A) (p * q) :=
  MemCoeffs.mul_of_mul_mem I (fun x _ _ hy ↦ I.mul_mem_left x hy) (fun _ ↦ Set.mem_univ _) hq

/-- For a right ideal `I : Submodule Aᵐᵒᵖ A`, `I[X]` is closed under right multiplication by
arbitrary polynomials in `A[X]`. -/
theorem MemCoeffs.mul_right (I : Submodule Aᵐᵒᵖ A) {p : A[X]}
    (hp : MemCoeffs (I : Set A) p) (q : A[X]) :
    MemCoeffs (I : Set A) (p * q) :=
  MemCoeffs.mul_of_mul_mem I (fun _ y hx _ ↦ I.smul_mem (op y) hx) hp (fun _ ↦ Set.mem_univ _)

/-- For a two-sided ideal `I : Ideal A`, `I[X]` is closed under right multiplication by arbitrary
polynomials in `A[X]`. -/
theorem MemCoeffs.mul_right_of_isTwoSided (I : Ideal A) [I.IsTwoSided] {p : A[X]}
    (hp : MemCoeffs (I : Set A) p) (q : A[X]) :
    MemCoeffs (I : Set A) (p * q) :=
  MemCoeffs.mul_of_mul_mem I (fun _ y hx _ ↦ I.mul_mem_right y hx) hp (fun _ ↦ Set.mem_univ _)

end MemCoeffsSemiring

section MemCoeffsRing

variable {A : Type*} [Ring A]

/-- Closure of `MemCoeffs S` under negation when `S` is closed under negation. -/
theorem MemCoeffs.neg {S : Set A} (hneg : ∀ ⦃a⦄, a ∈ S → -a ∈ S) {p : A[X]}
    (hp : MemCoeffs S p) : MemCoeffs S (-p) :=
  fun n ↦ coeff_neg p n ▸ hneg (hp n)

/-- Closure of `MemCoeffs` under negation for any additive subgroup-like carrier `I`. -/
theorem MemCoeffs.neg_of_addSubgroupClass {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (I : σ) {p : A[X]} (hp : MemCoeffs (I : Set A) p) :
    MemCoeffs (I : Set A) (-p) :=
  hp.neg fun _ ha ↦ neg_mem ha

/-- Closure of `MemCoeffs S` under subtraction when `S` is closed under subtraction. -/
theorem MemCoeffs.sub {S : Set A} (hsub : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a - b ∈ S)
    {p q : A[X]} (hp : MemCoeffs S p) (hq : MemCoeffs S q) :
    MemCoeffs S (p - q) :=
  fun n ↦ coeff_sub p q n ▸ hsub (hp n) (hq n)

/-- Closure of `MemCoeffs` under subtraction for any additive subgroup-like carrier. -/
theorem MemCoeffs.sub_of_addSubgroupClass {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (I : σ) {p q : A[X]} (hp : MemCoeffs (I : Set A) p) (hq : MemCoeffs (I : Set A) q) :
    MemCoeffs (I : Set A) (p - q) :=
  hp.sub (fun _ _ ha hb ↦ sub_mem ha hb) hq

/-- Transport of `MemCoeffs` across `mulOppositeRingEquiv`. -/
theorem memCoeffs_mulOppositeRingEquiv_op_iff {S : Set A} {p : A[X]} :
    MemCoeffs (unop ⁻¹' S) (mulOppositeRingEquiv A (op p)) ↔ MemCoeffs S p := by
  simp

/-- For a two-sided ideal `I : Ideal A`, `p.map (Ideal.Quotient.mk I) = 0` if and only if
`MemCoeffs (I : Set A) p`. -/
@[simp]
theorem map_quotient_mk_eq_zero_iff {I : Ideal A} [I.IsTwoSided] {p : A[X]} :
    p.map (Ideal.Quotient.mk I) = 0 ↔ MemCoeffs (I : Set A) p := by
  constructor
  · intro h n
    have hn := congr_arg (fun q : (A ⧸ I)[X] ↦ q.coeff n) h
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hn
  · intro h
    ext n
    simpa [Ideal.Quotient.eq_zero_iff_mem] using h n

/-- Two polynomials have the same image in `(A ⧸ I)[X]` if and only if their difference has all
coefficients in `I`. -/
theorem map_quotient_mk_eq_iff {I : Ideal A} [I.IsTwoSided] {p q : A[X]} :
    p.map (Ideal.Quotient.mk I) = q.map (Ideal.Quotient.mk I) ↔
      MemCoeffs (I : Set A) (p - q) := by
  rw [← sub_eq_zero, ← Polynomial.map_sub, map_quotient_mk_eq_zero_iff]

/-- Coefficient formula for the polynomial commutator `P * Q - Q * P`. -/
theorem coeff_commutator_eq_sum_antidiagonal (P Q : A[X]) (n : ℕ) :
    (P * Q - Q * P).coeff n =
      ∑ uv ∈ Finset.antidiagonal n,
        (P.coeff uv.1 * Q.coeff uv.2 - Q.coeff uv.2 * P.coeff uv.1) := by
  rw [coeff_sub, coeff_mul, coeff_mul]
  have hswap :
      ∑ uv ∈ Finset.antidiagonal n, Q.coeff uv.1 * P.coeff uv.2 =
        ∑ uv ∈ Finset.antidiagonal n, Q.coeff uv.2 * P.coeff uv.1 := by
    refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ fun _ _ ↦ rfl
    intro uv
    simp [add_comm]
  rw [hswap, ← Finset.sum_sub_distrib]

/-- If `[A, I] ⊆ J` for ideals `I, J : Ideal A`, then `P * Q - Q * P ∈ J[X]` for every `P : A[X]`
and `Q ∈ I[X]`. -/
theorem memCoeffs_commutator_of_memCoeffs {I J : Ideal A}
    (hIJ : ∀ a : A, ∀ x ∈ I, a * x - x * a ∈ J) (P : A[X]) {Q : A[X]}
    (hQ : MemCoeffs (I : Set A) Q) :
    MemCoeffs (J : Set A) (P * Q - Q * P) := by
  intro n
  rw [coeff_commutator_eq_sum_antidiagonal]
  exact J.sum_mem fun uv _ ↦ hIJ (P.coeff uv.1) (Q.coeff uv.2) (hQ uv.2)

/-- If `I * [A, A] ⊆ J` for ideals `I, J : Ideal A`, then `Q * (F₂ * F₁ - F₁ * F₂) ∈ J[X]` for
every `Q ∈ I[X]` and `F₁, F₂ : A[X]`. -/
theorem memCoeffs_mul_commutator_of_memCoeffs {I J : Ideal A}
    (hIJ : ∀ x ∈ I, ∀ a b : A, x * (a * b - b * a) ∈ J) {Q : A[X]} (F₁ F₂ : A[X])
    (hQ : MemCoeffs (I : Set A) Q) :
    MemCoeffs (J : Set A) (Q * (F₂ * F₁ - F₁ * F₂)) := by
  intro n
  rw [coeff_mul]
  refine J.sum_mem fun km _ ↦ ?_
  rw [coeff_commutator_eq_sum_antidiagonal, Finset.mul_sum]
  exact J.sum_mem fun uv _ ↦ hIJ (Q.coeff km.1) (hQ km.1) (F₂.coeff uv.1) (F₁.coeff uv.2)

end MemCoeffsRing

end Papers.arxiv_2101_08098
