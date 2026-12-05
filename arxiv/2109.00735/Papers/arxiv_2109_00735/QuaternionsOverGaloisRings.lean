module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lance Tan, Virgilio Sison,
   "Quaternions over Galois rings and their codes", arXiv:2109.00735 (v1),
   https://arxiv.org/abs/2109.00735. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Papers.arxiv_2109_00735.GaloisFrobenius
public import Papers.arxiv_2109_00735.QuaternionPreliminaries
public import TauCeti.Algebra.Quaternion.SplittingCriterion

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Henselian.BinaryForm

/-!
# Quaternions over Galois Rings and Odd-Characteristic Splitting

Formalization of the first part of Section 3.1 (Theorems 3.1, 3.3 and Corollaries 3.2, 3.4, 3.5,
3.6, 3.7) of Pierre Lance A. Tan and Virgilio P. Sison, *Quaternions over Galois rings and their
codes* (`arXiv:2109.00735v1`), under standard Lean axioms.

## Main declarations
- `quaternionGeneratingChar`, `isLeftGeneratingChar_quaternionGeneratingChar`,
  `isRightGeneratingChar_quaternionGeneratingChar`, `isFrobeniusRing_quaternionRing`,
  `card_quaternionRing`, `fintype_card_quaternionRing`,
  `isFrobeniusRing_quaternionRing_galoisRing`,
  `isFrobeniusRing_hamiltonQuaternionRing_galoisRing`, `card_quaternionRing_galoisRing`.
- `quaternionRing_field_algEquiv_matrix_iff_not_division`, `quaternionRing_field_dichotomy`,
  `nonempty_quaternionRing_finiteField_algEquiv_matrix`,
  `nonempty_quaternionRing_galoisField_algEquiv_matrix`,
  `nonempty_quaternionRing_galoisRing_r_eq_one_algEquiv_matrix`.
- `IsNonzeroZeroDivisor`, `isNonzeroZeroDivisor_iff_ne_zero_and_not_isUnit`,
  `card_nonzeroZeroDivisors_quaternionRing_finiteField`,
  `card_idempotents_quaternionRing_finiteField`.
- `IsProperNontrivialLeftIdeal`, `IsProperNontrivialRightIdeal`,
  `isSemisimpleRing_quaternionRing_finiteField`, `isSimpleRing_quaternionRing_finiteField`,
  `card_properNontrivialLeftIdeals_quaternionRing_finiteField`,
  `properNontrivialLeftIdeal_quaternionRing_finiteField_properties`,
  `card_properNontrivialRightIdeals_quaternionRing_finiteField`,
  `properNontrivialRightIdeal_quaternionRing_finiteField_properties`,
  `exists_isIdempotentElem_principalLeftIdeal_quaternionRing_finiteField`,
  `exists_isIdempotentElem_principalRightIdeal_quaternionRing_finiteField`,
  `exists_isProperNontrivialLeftIdeal_mem_iff_quaternionRing_finiteField`,
  `exists_isProperNontrivialRightIdeal_mem_iff_quaternionRing_finiteField`,
  `socle_quaternionRing_finiteField_eq_top`,
  `isFrobeniusRing_quaternionRing_finiteField_via_socle`.
- `oddFieldQuaternionHomogeneousWeight`,
  `isLeftHomogeneousWeight_oddFieldQuaternionHomogeneousWeight`,
  `isHomogeneousWeight_oddFieldQuaternionHomogeneousWeight`,
  `eq_oddFieldQuaternionHomogeneousWeight`.

## Source correspondence
- Section 3.1, Theorem 3.1 and Corollary 3.2 (lines 154–165): `quaternionGeneratingChar`,
  `isFrobeniusRing_quaternionRing`, `card_quaternionRing`,
  `isFrobeniusRing_quaternionRing_galoisRing`.
- Section 3.1, Theorem 3.3 and Corollary 3.4 (lines 168–176): `quaternionRing_field_dichotomy`,
  `nonempty_quaternionRing_finiteField_algEquiv_matrix`,
  `nonempty_quaternionRing_galoisField_algEquiv_matrix`.
- Section 3.1, Corollaries 3.5, 3.6, and 3.7 (lines 180–201, 265):
  `card_nonzeroZeroDivisors_quaternionRing_finiteField`,
  `card_idempotents_quaternionRing_finiteField`,
  `exists_isIdempotentElem_principalLeftIdeal_quaternionRing_finiteField`,
  `exists_isIdempotentElem_principalRightIdeal_quaternionRing_finiteField`,
  `exists_isProperNontrivialLeftIdeal_mem_iff_quaternionRing_finiteField`,
  `exists_isProperNontrivialRightIdeal_mem_iff_quaternionRing_finiteField`,
  `card_properNontrivialLeftIdeals_quaternionRing_finiteField`,
  `properNontrivialLeftIdeal_quaternionRing_finiteField_properties`,
  `socle_quaternionRing_finiteField_eq_top`,
  `isFrobeniusRing_quaternionRing_finiteField_via_socle`,
  `oddFieldQuaternionHomogeneousWeight`,
  `isLeftHomogeneousWeight_oddFieldQuaternionHomogeneousWeight`,
  `isHomogeneousWeight_oddFieldQuaternionHomogeneousWeight`.
-/

public section

open scoped Matrix Quaternion
open Polynomial

namespace Papers.arxiv_2109_00735

/-! ### Theorem 3.1 and Corollary 3.2: Quaternion rings over Frobenius and Galois rings -/

/-- The additive monoid homomorphism extracting the scalar part `x.re` of a quaternion
`x ∈ QuaternionRing R a b`. -/
def quatReAddMonoidHom (R : Type*) [CommRing R] (a b : R) : QuaternionRing R a b →+ R where
  toFun := QuaternionAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem quatReAddMonoidHom_apply {R : Type*} [CommRing R] (a b : R) (x : QuaternionRing R a b) :
    quatReAddMonoidHom R a b x = x.re := by rfl

/-- Given an additive character `χ` on a commutative ring `R`, the induced character
`χ^*(x) = χ(x_0)` on `QuaternionRing R a b` sending a quaternion to `χ` of its scalar part. -/
noncomputable def quaternionGeneratingChar {R : Type*} [CommRing R] (a b : R)
    (χ : AddChar R Circle) : AddChar (QuaternionRing R a b) Circle :=
  χ.compAddMonoidHom (quatReAddMonoidHom R a b)

@[simp, grind =]
theorem quaternionGeneratingChar_apply {R : Type*} [CommRing R] (a b : R)
    (χ : AddChar R Circle) (x : QuaternionRing R a b) :
    quaternionGeneratingChar a b χ x = χ x.re := by rfl

/-- If `χ` is a left generating character of a commutative ring `R` and `a, b ∈ Rˣ`, then
`quaternionGeneratingChar a b χ` is a left generating character of `QuaternionRing R a b`. -/
theorem isLeftGeneratingChar_quaternionGeneratingChar {R : Type*} [CommRing R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) {χ : AddChar R Circle} (hχ : IsLeftGeneratingChar χ) :
    IsLeftGeneratingChar (quaternionGeneratingChar a b χ) := by
  rw [isLeftGeneratingChar_iff_forall] at hχ ⊢
  intro x hx
  have hre : x.re = 0 := hχ x.re fun r ↦ by
    simpa [quaternionGeneratingChar_apply] using hx (algebraMap R (QuaternionRing R a b) r)
  have himI : x.imI = 0 := by
    have haI : a * x.imI = 0 := hχ (a * x.imI) fun r ↦ by
      have h := hx (r • (quatI : QuaternionRing R a b))
      rw [quaternionGeneratingChar_apply, quatI_def] at h
      simpa [show a * r * x.imI = r * (a * x.imI) by ring] using h
    exact ha.mul_right_eq_zero.mp haI
  have himJ : x.imJ = 0 := by
    have hbJ : b * x.imJ = 0 := hχ (b * x.imJ) fun r ↦ by
      have h := hx (r • (quatJ : QuaternionRing R a b))
      rw [quaternionGeneratingChar_apply, quatJ_def] at h
      simpa [show b * r * x.imJ = r * (b * x.imJ) by ring] using h
    exact hb.mul_right_eq_zero.mp hbJ
  have himK : x.imK = 0 := by
    have habK : -(a * b) * x.imK = 0 := hχ (-(a * b) * x.imK) fun r ↦ by
      have h := hx (r • (quatK : QuaternionRing R a b))
      rw [quaternionGeneratingChar_apply, quatK_def] at h
      simpa [show -(a * b * r * x.imK) = r * (-(a * b) * x.imK) by ring] using h
    exact (ha.mul hb).neg.mul_right_eq_zero.mp habK
  exact QuaternionAlgebra.ext hre himI himJ himK

/-- If `χ` is a right generating character of a commutative ring `R` and `a, b ∈ Rˣ`, then
`quaternionGeneratingChar a b χ` is a right generating character of `QuaternionRing R a b`. -/
theorem isRightGeneratingChar_quaternionGeneratingChar {R : Type*} [CommRing R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) {χ : AddChar R Circle} (hχ : IsRightGeneratingChar χ) :
    IsRightGeneratingChar (quaternionGeneratingChar a b χ) := by
  rw [isRightGeneratingChar_iff_forall] at hχ ⊢
  intro x hx
  have hre : x.re = 0 := hχ x.re fun r ↦ by
    simpa [quaternionGeneratingChar_apply] using hx (algebraMap R (QuaternionRing R a b) r)
  have himI : x.imI = 0 := by
    have haI : x.imI * a = 0 := hχ (x.imI * a) fun r ↦ by
      have h := hx (r • (quatI : QuaternionRing R a b))
      rw [quaternionGeneratingChar_apply, quatI_def] at h
      simpa [show a * x.imI * r = x.imI * a * r by ring] using h
    exact ha.mul_left_eq_zero.mp haI
  have himJ : x.imJ = 0 := by
    have hbJ : x.imJ * b = 0 := hχ (x.imJ * b) fun r ↦ by
      have h := hx (r • (quatJ : QuaternionRing R a b))
      rw [quaternionGeneratingChar_apply, quatJ_def] at h
      simpa [show b * x.imJ * r = x.imJ * b * r by ring] using h
    exact hb.mul_left_eq_zero.mp hbJ
  have himK : x.imK = 0 := by
    have habK : x.imK * -(a * b) = 0 := hχ (x.imK * -(a * b)) fun r ↦ by
      have h := hx (r • (quatK : QuaternionRing R a b))
      rw [quaternionGeneratingChar_apply, quatK_def] at h
      simpa [show -(a * b * x.imK * r) = x.imK * -(a * b) * r by ring] using h
    exact (ha.mul hb).neg.mul_left_eq_zero.mp habK
  exact QuaternionAlgebra.ext hre himI himJ himK

/-- `QuaternionRing R a b` is finite whenever `R` is finite. -/
scoped instance finite_quaternionRing (R : Type*) [CommRing R] [Finite R] (a b : R) :
    Finite (QuaternionRing R a b) :=
  Finite.of_equiv _ (QuaternionAlgebra.equivProd a 0 b).symm

/-- The cardinality of `QuaternionRing R a b` over a finite commutative ring `R` is `|R|^4`. -/
theorem card_quaternionRing (R : Type*) [CommRing R] (a b : R) :
    Nat.card (QuaternionRing R a b) = Nat.card R ^ 4 := by
  rw [Nat.card_congr (QuaternionAlgebra.equivProd a 0 b), Nat.card_prod, Nat.card_prod,
    Nat.card_prod]
  ring

/-- `Fintype.card` form of `card_quaternionRing`: `|QuaternionRing R a b| = |R|^4`. -/
theorem fintype_card_quaternionRing (R : Type*) [CommRing R] [Fintype R] (a b : R)
    [Fintype (QuaternionRing R a b)] :
    Fintype.card (QuaternionRing R a b) = Fintype.card R ^ 4 := by
  simpa only [Nat.card_eq_fintype_card] using card_quaternionRing R a b

/-- If `R` is a commutative Frobenius ring and `a, b ∈ Rˣ`, then the quaternion ring
`QuaternionRing R a b` is also a Frobenius ring. -/
theorem isFrobeniusRing_quaternionRing {R : Type*} [CommRing R] {a b : R}
    (hR : IsFrobeniusRing R) (ha : IsUnit a) (hb : IsUnit b) :
    IsFrobeniusRing (QuaternionRing R a b) := by
  obtain ⟨hfin, χ, hχ⟩ := (isFrobeniusRing_iff_exists_isLeftGeneratingChar R).mp hR
  exact (isFrobeniusRing_iff_exists_isLeftGeneratingChar (QuaternionRing R a b)).mpr
    ⟨finite_quaternionRing R a b, quaternionGeneratingChar a b χ,
      isLeftGeneratingChar_quaternionGeneratingChar ha hb hχ⟩

/-- For any Galois ring `GaloisRing h` and units `a, b ∈ (GaloisRing h)ˣ`, the quaternion ring
`QuaternionRing (GaloisRing h) a b` is a Frobenius ring. -/
theorem isFrobeniusRing_quaternionRing_galoisRing {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h)
    {a b : GaloisRing h} (ha : IsUnit a) (hb : IsUnit b) :
    IsFrobeniusRing (QuaternionRing (GaloisRing h) a b) :=
  isFrobeniusRing_quaternionRing (isFrobeniusRing_galoisRing hh) ha hb

/-- Hamilton's quaternion ring `HamiltonQuaternionRing (GaloisRing h)` over any Galois ring is a
Frobenius ring. -/
theorem isFrobeniusRing_hamiltonQuaternionRing_galoisRing {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) :
    IsFrobeniusRing (HamiltonQuaternionRing (GaloisRing h)) :=
  isFrobeniusRing_quaternionRing_galoisRing hh isUnit_one.neg isUnit_one.neg

/-- The cardinality of `QuaternionRing (GaloisRing h) a b` over `GR(p^r, m)` is
`p ^ (4 * r * m)`. -/
theorem card_quaternionRing_galoisRing {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) (a b : GaloisRing h) :
    Nat.card (QuaternionRing (GaloisRing h) a b) = p ^ (4 * r * m) := by
  have := finite_galoisRing hh
  rw [card_quaternionRing, card_galoisRing hh, ← pow_mul]
  ring_nf

/-! ### Theorem 3.3 and Corollary 3.4: Splitting over fields of odd characteristic -/

/-- Over a field `F` of characteristic different from `2`, a quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` is isomorphic to `Matrix (Fin 2) (Fin 2) F` if
and only if it is not a division ring. -/
theorem quaternionRing_field_algEquiv_matrix_iff_not_division {F : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    Nonempty (QuaternionRing F (a : F) (b : F) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔
      ¬ ∀ x : QuaternionRing F (a : F) (b : F), x ≠ 0 → IsUnit x := by
  let _ : Invertible (2 : F) := invertibleOfNonzero hchar
  exact TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit a b

/-- Over a field `F` of characteristic different from `2`, every quaternion ring
`QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) is either a division ring or isomorphic to
`Matrix (Fin 2) (Fin 2) F` (structural dichotomy; see `README.md` for isomorphism counts). -/
theorem quaternionRing_field_dichotomy {F : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    (∀ x : QuaternionRing F (a : F) (b : F), x ≠ 0 → IsUnit x) ∨
      Nonempty (QuaternionRing F (a : F) (b : F) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero hchar
  exact TauCeti.QuaternionAlgebra.forall_isUnit_or_nonempty_algEquiv_matrix a b

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), every quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` is isomorphic as an `F`-algebra to the matrix
ring `Matrix (Fin 2) (Fin 2) F`. -/
theorem nonempty_quaternionRing_finiteField_algEquiv_matrix {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    Nonempty (QuaternionRing F (a : F) (b : F) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero hchar
  let _ : IsArtinianRing F := isArtinian_of_finite
  let _ : Finite (IsLocalRing.ResidueField F) :=
    Finite.of_surjective (IsLocalRing.residue F) IsLocalRing.residue_surjective
  rw [TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq]
  obtain ⟨x, y, hxy⟩ := TauCeti.exists_mul_sq_add_mul_sq_eq_of_isUnit
    hchar.isUnit (a := 1) (b := -(a : F)) isUnit_one a.isUnit.neg b.isUnit
  exact ⟨x, y, by linear_combination -hxy⟩

/-- Specialization of `nonempty_quaternionRing_finiteField_algEquiv_matrix` to `GaloisField p m`
for an odd prime `p`. -/
theorem nonempty_quaternionRing_galoisField_algEquiv_matrix (p m : ℕ) [Fact p.Prime]
    (hp : Odd p) (a b : (GaloisField p m)ˣ) :
    Nonempty (QuaternionRing (GaloisField p m) (a : GaloisField p m)
      (b : GaloisField p m) ≃ₐ[GaloisField p m]
      Matrix (Fin 2) (Fin 2) (GaloisField p m)) := by
  have h2 : (2 : GaloisField p m) ≠ 0 := fun h0 ↦ by
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p m) p 2).mp h0
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
    · exact Nat.not_prime_one Fact.out
    · exact Nat.not_odd_iff_even.mpr even_two hp
  exact nonempty_quaternionRing_finiteField_algEquiv_matrix h2 a b

/-- Specialization of `nonempty_quaternionRing_finiteField_algEquiv_matrix` to `GaloisRing h` with
`r = 1` and odd prime `p`. -/
theorem nonempty_quaternionRing_galoisRing_r_eq_one_algEquiv_matrix {p r m : ℕ} [Fact p.Prime]
    (hp : Odd p) {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) (hr1 : r = 1)
    (a b : (GaloisRing h)ˣ) :
    Nonempty (QuaternionRing (GaloisRing h) (a : GaloisRing h) (b : GaloisRing h) ≃ₐ[GaloisRing h]
      Matrix (Fin 2) (Fin 2) (GaloisRing h)) := by
  have : Fact (p ^ r).Prime := ⟨by simpa [hr1] using (Fact.out : p.Prime)⟩
  have : Fact (Irreducible h) := ⟨hh.irreducible_of_r_eq_one hr1⟩
  have := finite_galoisRing hh
  have hchar := charP_galoisRing hh
  have h2 : (2 : GaloisRing h) ≠ 0 := fun h0 ↦ by
    have hdvd : p ^ r ∣ 2 := (@CharP.cast_eq_zero_iff (GaloisRing h) _ (p ^ r) hchar 2).mp h0
    rw [hr1, pow_one] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
    · exact Nat.not_prime_one Fact.out
    · exact Nat.not_odd_iff_even.mpr even_two hp
  exact nonempty_quaternionRing_finiteField_algEquiv_matrix h2 a b

/-! ### Corollary 3.5: Zero divisors and idempotents over finite fields of odd characteristic -/

/-- An element `x` of a ring `R` is a nonzero zero-divisor if `x ≠ 0` and there exists `y ≠ 0` such
that `x * y = 0` or `y * x = 0`. -/
def IsNonzeroZeroDivisor {R : Type*} [Ring R] (x : R) : Prop :=
  x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)

theorem isNonzeroZeroDivisor_def {R : Type*} [Ring R] (x : R) :
    IsNonzeroZeroDivisor x ↔ x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) := Iff.rfl

/-- In any finite ring `R`, an element `x` is a nonzero zero-divisor if and only if `x ≠ 0` and
`x` is not a unit. -/
theorem isNonzeroZeroDivisor_iff_ne_zero_and_not_isUnit {R : Type*} [Ring R] [Finite R] {x : R} :
    IsNonzeroZeroDivisor x ↔ x ≠ 0 ∧ ¬ IsUnit x := by
  refine ⟨fun ⟨hx, y, hy, hxy⟩ ↦ ⟨hx, fun hu ↦ hy ?_⟩, fun ⟨hx, hnu⟩ ↦ ⟨hx, ?_⟩⟩
  · rcases hxy with h | h
    · rw [← one_mul y, ← hu.val_inv_mul, mul_assoc, h, mul_zero]
    · rw [← mul_one y, ← hu.mul_val_inv, ← mul_assoc, h, zero_mul]
  · by_cases hinj : Function.Injective (fun y : R ↦ x * y)
    · obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hinj) 1
      dsimp only at hu
      have hux : u * x ≠ 1 := fun h1 ↦ hnu ⟨⟨x, u, hu, h1⟩, rfl⟩
      exact ⟨u * x - 1, sub_ne_zero.mpr hux,
        Or.inl (by rw [mul_sub, mul_one, ← mul_assoc, hu, one_mul, sub_self])⟩
    · simp only [Function.Injective, not_forall, exists_prop] at hinj
      obtain ⟨y₁, y₂, h12, hne⟩ := hinj
      exact ⟨y₁ - y₂, sub_ne_zero.mpr hne, Or.inl (by rw [mul_sub, h12, sub_self])⟩

theorem isUnit_of_mul_eq_one_left_finite {R : Type*} [Ring R] [Finite R] {u x : R}
    (h : u * x = 1) : IsUnit x := by
  have hinj : Function.Injective (fun y : R ↦ x * y) := fun y₁ y₂ hy ↦ by
    dsimp only at hy
    calc y₁ = 1 * y₁ := (one_mul y₁).symm
      _ = u * (x * y₁) := by rw [← mul_assoc, h]
      _ = u * (x * y₂) := by rw [hy]
      _ = 1 * y₂ := by rw [← mul_assoc, h]
      _ = y₂ := one_mul y₂
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.mp hinj) 1
  dsimp only at hv
  exact ⟨⟨x, v, hv, by
    calc v * x = 1 * (v * x) := (one_mul _).symm
      _ = (u * x) * (v * x) := by rw [h]
      _ = u * (x * v) * x := by simp [mul_assoc]
      _ = u * 1 * x := by rw [hv]
      _ = 1 := by rw [mul_one, h]⟩, rfl⟩

theorem isNonzeroZeroDivisor_map_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) {x : R} : IsNonzeroZeroDivisor (e x) ↔ IsNonzeroZeroDivisor x := by
  refine ⟨fun ⟨hx, y, hy, hxy⟩ ↦ ⟨fun h ↦ hx (by simp [h]), e.symm y,
    fun h ↦ hy (by simpa using congrArg e h), ?_⟩,
    fun ⟨hx, y, hy, hxy⟩ ↦ ⟨fun h ↦ hx (e.injective (by simpa using h)), e y,
      fun h ↦ hy (e.injective (by simpa using h)), ?_⟩⟩
  · rcases hxy with h | h
    · exact Or.inl (e.injective (by simpa using h))
    · exact Or.inr (e.injective (by simpa using h))
  · rcases hxy with h | h
    · exact Or.inl (by rw [← map_mul, h, map_zero])
    · exact Or.inr (by rw [← map_mul, h, map_zero])

private theorem isIdempotentElem_map_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) {x : R} : IsIdempotentElem (e x) ↔ IsIdempotentElem x := by
  simp only [IsIdempotentElem, ← map_mul, e.injective.eq_iff]

/-- In any finite nontrivial ring `R`, the number of nonzero zero-divisors equals
`Nat.card R - Nat.card Rˣ - 1`. -/
theorem card_nonzeroZeroDivisors_eq {R : Type*} [Ring R] [Finite R] [Nontrivial R] :
    Nat.card {x : R // IsNonzeroZeroDivisor x} = Nat.card R - Nat.card Rˣ - 1 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  have h1 : Nat.card {x : R // IsNonzeroZeroDivisor x} =
      (Finset.univ.filter (fun x : R ↦ x ≠ 0 ∧ ¬ IsUnit x)).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
      isNonzeroZeroDivisor_iff_ne_zero_and_not_isUnit)
  have h2 : (Finset.univ.filter (fun x : R ↦ IsUnit x)).card = Nat.card Rˣ := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x ↦ x.2.unit
        invFun := fun u ↦ ⟨u, u.isUnit⟩
        left_inv := fun x ↦ Subtype.ext x.2.unit_spec
        right_inv := fun u ↦ Units.ext rfl }
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : R ↦ IsUnit x)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h2] at hpart
  have h0 : (0 : R) ∈ Finset.univ.filter (fun x : R ↦ ¬ IsUnit x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, not_isUnit_zero⟩
  have herase : Finset.univ.filter (fun x : R ↦ x ≠ 0 ∧ ¬ IsUnit x) =
      (Finset.univ.filter (fun x : R ↦ ¬ IsUnit x)).erase 0 := by
    ext x; simp [and_comm]
  rw [h1, herase, Finset.card_erase_of_mem h0]; omega

/-- Over any finite field `F`, the number of nonzero zero-divisors in `Matrix (Fin 2) (Fin 2) F`
is `q^3 + q^2 - q - 1` where `q = Nat.card F`. -/
theorem card_nonzeroZeroDivisors_matrix_fin_two (F : Type*) [Field F] [Finite F] :
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // IsNonzeroZeroDivisor M} =
      Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F - 1 := by
  rw [card_nonzeroZeroDivisors_eq, Matrix.card_matrix, Nat.card_fin,
    show 2 * 2 = 4 by rfl,
    show Nat.card (Matrix (Fin 2) (Fin 2) F)ˣ = Nat.card (GL (Fin 2) F) from rfl,
    TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul F]
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  set q := Nat.card F
  have h1 : (q ^ 2 - 1) * (q * (q - 1)) + (q ^ 3 + q ^ 2 - q - 1) + 1 = q ^ 4 := by
    have hle1 : 1 ≤ q := by omega
    have hle2 : 1 ≤ q ^ 2 := by nlinarith
    have hle3 : q + 1 ≤ q ^ 3 + q ^ 2 := by nlinarith
    rw [Nat.sub_sub]
    zify [hle1, hle2, hle3]; ring
  omega

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` has `q^3 + q^2 - q - 1` nonzero zero-divisors,
where `q = Nat.card F`. -/
theorem card_nonzeroZeroDivisors_quaternionRing_finiteField {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    Nat.card {x : QuaternionRing F (a : F) (b : F) // IsNonzeroZeroDivisor x} =
      Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F - 1 := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  rw [← card_nonzeroZeroDivisors_matrix_fin_two F]
  exact Nat.card_congr (Equiv.subtypeEquiv e.toRingEquiv.toEquiv
    fun _ ↦ (isNonzeroZeroDivisor_map_iff e.toRingEquiv).symm)

/-- Classification of idempotent `2 × 2` matrices over a field `F`: `M` is idempotent if and only
if `M = 0`, `M = 1`, or `M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0`. -/
theorem isIdempotentElem_matrix_fin_two_iff {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    IsIdempotentElem M ↔
      M = 0 ∨ M = 1 ∨ (M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) := by
  have hentries : IsIdempotentElem M ↔
      M 0 0 * M 0 0 + M 0 1 * M 1 0 = M 0 0 ∧
      (M 0 0 + M 1 1 - 1) * M 0 1 = 0 ∧
      (M 0 0 + M 1 1 - 1) * M 1 0 = 0 ∧
      M 1 0 * M 0 1 + M 1 1 * M 1 1 = M 1 1 := by
    rw [IsIdempotentElem, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    exact ⟨fun ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ ↦
        ⟨h00, by linear_combination h01, by linear_combination h10, h11⟩,
      fun ⟨h00, h01, h10, h11⟩ ↦
        ⟨⟨h00, by linear_combination h01⟩, ⟨by linear_combination h10, h11⟩⟩⟩
  constructor
  · intro hM
    obtain ⟨h00, h01, h10, h11⟩ := hentries.mp hM
    by_cases htr : M 0 0 + M 1 1 = 1
    · right; right
      refine ⟨htr, ?_⟩
      have hd : M 1 1 = 1 - M 0 0 := by linear_combination htr
      rw [hd]; linear_combination -h00
    · have htr' : M 0 0 + M 1 1 - 1 ≠ 0 := sub_ne_zero.mpr htr
      have hb : M 0 1 = 0 := (mul_eq_zero.mp h01).resolve_left htr'
      have hc : M 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left htr'
      have ha : M 0 0 = 0 ∨ M 0 0 = 1 := by
        rw [← sub_eq_zero (b := (1 : F)), ← mul_eq_zero]
        linear_combination h00 - M 0 1 * hc
      have hd : M 1 1 = 0 ∨ M 1 1 = 1 := by
        rw [← sub_eq_zero (b := (1 : F)), ← mul_eq_zero]
        linear_combination h11 - M 1 0 * hb
      rcases ha with ha0 | ha1 <;> rcases hd with hd0 | hd1
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb, hc, hd0]
      · exact (htr (by rw [ha0, hd1, zero_add])).elim
      · exact (htr (by rw [ha1, hd0, add_zero])).elim
      · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, hd1]
  · rintro (rfl | rfl | ⟨htr, hdet⟩)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · rw [hentries]
      refine ⟨by linear_combination -hdet + M 0 0 * htr,
        by rw [htr, sub_self, zero_mul], by rw [htr, sub_self, zero_mul],
        by linear_combination -hdet + M 1 1 * htr⟩

/-- Over any finite field `F`, the number of rank-1 idempotent `2 × 2` matrices (satisfying
`M 0 0 + M 1 1 = 1` and `M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0`) is `q^2 + q`, where
`q = Nat.card F`. -/
private lemma card_rankOneIdempotents_matrix_fin_two (F : Type*) [Field F] [Finite F] :
    Nat.card {M : Matrix (Fin 2) (Fin 2) F //
      M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0} =
      Nat.card F ^ 2 + Nat.card F := by
  classical
  let P (M : Matrix (Fin 2) (Fin 2) F) : Prop :=
    M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0
  let eZero : {x : {M : Matrix (Fin 2) (Fin 2) F // P M} // x.1 0 1 = 0} ≃ Bool × F :=
    { toFun := fun ⟨⟨M, _⟩, _⟩ ↦ (decide (M 0 0 = 1), M 1 0)
      invFun := fun (b, c) ↦
        let a : F := if b then 1 else 0
        ⟨⟨!![a, 0; c, 1 - a], ⟨by dsimp [a]; ring, by rcases b <;> simp [a]⟩⟩, rfl⟩
      left_inv := fun ⟨⟨M, htr, hdet⟩, hb⟩ ↦ by
        dsimp at hb
        have hd : M 1 1 = 1 - M 0 0 := by linear_combination htr
        have ha : M 0 0 = 0 ∨ M 0 0 = 1 := by
          have h0 : M 0 0 * (1 - M 0 0) = 0 := by
            rw [← hd]; linear_combination hdet + hb * M 1 0
          exact (mul_eq_zero.mp h0).imp id fun h ↦ by linear_combination -h
        ext i j
        rcases ha with ha0 | ha1
        · fin_cases i <;> fin_cases j <;> simp [ha0, hb, hd]
        · fin_cases i <;> fin_cases j <;> simp [ha1, hb, hd]
      right_inv := fun ⟨b, c⟩ ↦ by rcases b <;> simp }
  let eNonzero : {x : {M : Matrix (Fin 2) (Fin 2) F // P M} // ¬ x.1 0 1 = 0} ≃ F × Fˣ :=
    { toFun := fun ⟨⟨M, _⟩, hb⟩ ↦ (M 0 0, Units.mk0 (M 0 1) hb)
      invFun := fun (a, u) ↦
        ⟨⟨!![a, (u : F); ↑u⁻¹ * (a * (1 - a)), 1 - a],
          ⟨by dsimp; ring, by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul, sub_self]⟩⟩,
          u.ne_zero⟩
      left_inv := fun ⟨⟨M, htr, hdet⟩, hb⟩ ↦ by
        dsimp at hb
        have hd : M 1 1 = 1 - M 0 0 := by linear_combination htr
        have hc : (M 0 1)⁻¹ * (M 0 0 * (1 - M 0 0)) = M 1 0 := by
          apply mul_left_cancel₀ hb
          rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul, ← hd]
          linear_combination hdet
        ext i j; fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact hc
        · exact hd.symm
      right_inv := fun ⟨a, u⟩ ↦ by ext <;> rfl }
  rw [← Nat.card_congr (Equiv.sumCompl (fun x : {M // P M} ↦ x.1 0 1 = 0)),
    Nat.card_sum, Nat.card_congr eZero, Nat.card_congr eNonzero, Nat.card_prod, Nat.card_prod,
    Nat.card_units, show Nat.card Bool = 2 by simp]
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  zify [hq]; ring

/-- Over any finite field `F`, the number of idempotent `2 × 2` matrices in
`Matrix (Fin 2) (Fin 2) F` is `q^2 + q + 2`, where `q = Nat.card F`. -/
theorem card_idempotents_matrix_fin_two (F : Type*) [Field F] [Finite F] :
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // IsIdempotentElem M} =
      Nat.card F ^ 2 + Nat.card F + 2 := by
  classical
  let P (M : Matrix (Fin 2) (Fin 2) F) : Prop :=
    M 0 0 + M 1 1 = 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0
  have hP0 : ¬ P (0 : Matrix (Fin 2) (Fin 2) F) := fun h ↦ zero_ne_one (α := F) (by simpa using h.1)
  have hP1 : ¬ P (1 : Matrix (Fin 2) (Fin 2) F) := fun h ↦ one_ne_zero (α := F) (by simpa using h.2)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) F) ≠ 0 := fun h ↦ one_ne_zero (congrFun₂ h 0 0)
  let e : {M : Matrix (Fin 2) (Fin 2) F // IsIdempotentElem M} ≃
      {M : Matrix (Fin 2) (Fin 2) F // P M} ⊕ Bool :=
    { toFun := fun ⟨M, hM⟩ ↦
        if h0 : M = 0 then Sum.inr false
        else if h1 : M = 1 then Sum.inr true
        else Sum.inl ⟨M, ((isIdempotentElem_matrix_fin_two_iff M).mp hM).resolve_left h0
          |>.resolve_left h1⟩
      invFun := fun s ↦
        match s with
        | Sum.inl ⟨M, hP⟩ => ⟨M, (isIdempotentElem_matrix_fin_two_iff M).mpr (Or.inr (Or.inr hP))⟩
        | Sum.inr false => ⟨0, IsIdempotentElem.zero⟩
        | Sum.inr true => ⟨1, IsIdempotentElem.one⟩
      left_inv := fun ⟨M, hM⟩ ↦ by
        by_cases h0 : M = 0
        · subst h0; simp
        · by_cases h1 : M = 1
          · subst h1; simp [h10]
          · simp [h0, h1]
      right_inv := fun s ↦ by
        rcases s with ⟨M, hP⟩ | (_ | _)
        · have h0 : M ≠ 0 := fun h ↦ hP0 (h ▸ hP)
          have h1 : M ≠ 1 := fun h ↦ hP1 (h ▸ hP)
          simp [h0, h1]
        · simp
        · simp [h10] }
  rw [Nat.card_congr e, Nat.card_sum, card_rankOneIdempotents_matrix_fin_two F,
    show Nat.card Bool = 2 by simp]

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` has `q^2 + q + 2` idempotents, where
`q = Nat.card F`. -/
theorem card_idempotents_quaternionRing_finiteField {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    Nat.card {x : QuaternionRing F (a : F) (b : F) // IsIdempotentElem x} =
      Nat.card F ^ 2 + Nat.card F + 2 := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  rw [← card_idempotents_matrix_fin_two F]
  exact Nat.card_congr (Equiv.subtypeEquiv e.toRingEquiv.toEquiv
    fun _ ↦ (isIdempotentElem_map_iff e.toRingEquiv).symm)

/-! ### Corollary 3.6 and Corollary 3.7: Ideal structure and homogeneous weight over odd fields -/

/-- A left ideal `I : Submodule R R` of a ring `R` is a proper nontrivial left ideal if
`I ≠ ⊥` and `I ≠ ⊤`. -/
def IsProperNontrivialLeftIdeal {R : Type*} [Ring R] (I : Submodule R R) : Prop :=
  I ≠ ⊥ ∧ I ≠ ⊤

/-- A right ideal `I : Submodule Rᵐᵒᵖ R` of a ring `R` is a proper nontrivial right ideal if
`I ≠ ⊥` and `I ≠ ⊤`. -/
def IsProperNontrivialRightIdeal {R : Type*} [Ring R] (I : Submodule Rᵐᵒᵖ R) : Prop :=
  I ≠ ⊥ ∧ I ≠ ⊤

theorem isProperNontrivialLeftIdeal_def {R : Type*} [Ring R] (I : Submodule R R) :
    IsProperNontrivialLeftIdeal I ↔ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

theorem isProperNontrivialRightIdeal_def {R : Type*} [Ring R] (I : Submodule Rᵐᵒᵖ R) :
    IsProperNontrivialRightIdeal I ↔ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` is a simple ring. -/
theorem isSimpleRing_quaternionRing_finiteField {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    IsSimpleRing (QuaternionRing F (a : F) (b : F)) := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` is a semisimple ring. -/
theorem isSemisimpleRing_quaternionRing_finiteField {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    IsSemisimpleRing (QuaternionRing F (a : F) (b : F)) := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact e.symm.toRingEquiv.isSemisimpleRing

/-- The `q + 1` canonical rank-1 idempotent generators of the proper nontrivial left ideals of
`Matrix (Fin 2) (Fin 2) F`, indexed by `Option F`. -/
def matrixLeftIdealGen {F : Type*} [Zero F] [One F] : Option F → Matrix (Fin 2) (Fin 2) F
  | some c => !![1, c; 0, 0]
  | none => !![0, 1; 0, 0]

private lemma mem_principalLeftIdeal_matrixLeftIdealGen_some {F : Type*} [Ring F]
    (c : F) (A : Matrix (Fin 2) (Fin 2) F) :
    A ∈ principalLeftIdeal (matrixLeftIdealGen (some c)) ↔
      A 0 1 = A 0 0 * c ∧ A 1 1 = A 1 0 * c := by
  rw [mem_principalLeftIdeal_iff]
  constructor
  · rintro ⟨B, rfl⟩
    simp [matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨h0, h1⟩
    refine ⟨!![A 0 0, 0; A 1 0, 0], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

private lemma mem_principalLeftIdeal_matrixLeftIdealGen_none {F : Type*} [Ring F]
    (A : Matrix (Fin 2) (Fin 2) F) :
    A ∈ principalLeftIdeal (matrixLeftIdealGen (none : Option F)) ↔
      A 0 0 = 0 ∧ A 1 0 = 0 := by
  rw [mem_principalLeftIdeal_iff]
  constructor
  · rintro ⟨B, rfl⟩
    simp [matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨h0, h1⟩
    refine ⟨!![A 0 1, 0; A 1 1, 0], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- For every `t : Option F`, the principal left ideal of `Matrix (Fin 2) (Fin 2) F` generated by
`matrixLeftIdealGen t` has cardinality `|F|^2`. -/
theorem card_principalLeftIdeal_matrixLeftIdealGen (F : Type*) [Field F]
    (t : Option F) :
    Nat.card (principalLeftIdeal (matrixLeftIdealGen t)) = Nat.card F ^ 2 := by
  rcases t with _ | c
  · let e : principalLeftIdeal (matrixLeftIdealGen (none : Option F)) ≃ F × F :=
      { toFun := fun ⟨A, _⟩ ↦ (A 0 1, A 1 1)
        invFun := fun (u, v) ↦
          ⟨!![0, u; 0, v], (mem_principalLeftIdeal_matrixLeftIdealGen_none _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨A, hA⟩ ↦ by
          obtain ⟨h0, h1⟩ := (mem_principalLeftIdeal_matrixLeftIdealGen_none A).mp hA
          ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
        right_inv := fun ⟨u, v⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, sq]
  · let e : principalLeftIdeal (matrixLeftIdealGen (some c)) ≃ F × F :=
      { toFun := fun ⟨A, _⟩ ↦ (A 0 0, A 1 0)
        invFun := fun (u, v) ↦
          ⟨!![u, u * c; v, v * c],
            (mem_principalLeftIdeal_matrixLeftIdealGen_some c _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨A, hA⟩ ↦ by
          obtain ⟨h0, h1⟩ := (mem_principalLeftIdeal_matrixLeftIdealGen_some c A).mp hA
          ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
        right_inv := fun ⟨u, v⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, sq]

private lemma isProperNontrivialLeftIdeal_matrixLeftIdealGen {F : Type*} [Field F]
    (t : Option F) :
    IsProperNontrivialLeftIdeal (principalLeftIdeal (matrixLeftIdealGen t)) := by
  refine ⟨principalLeftIdeal_eq_bot_iff.not.mpr ?_, fun htop ↦ ?_⟩
  · rcases t with _ | c
    · intro h; exact one_ne_zero (congrFun₂ h 0 1)
    · intro h; exact one_ne_zero (congrFun₂ h 0 0)
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ principalLeftIdeal (matrixLeftIdealGen t) := by
      rw [htop]; exact Submodule.mem_top
    rcases t with _ | c
    · exact one_ne_zero ((mem_principalLeftIdeal_matrixLeftIdealGen_none 1).mp h1).1
    · have h := (mem_principalLeftIdeal_matrixLeftIdealGen_some c 1).mp h1
      have hc0 : c = 0 := by simpa using h.1.symm
      have hc1 : (1 : F) = 0 := by simpa [hc0] using h.2
      exact one_ne_zero hc1

private lemma principalLeftIdeal_matrixLeftIdealGen_injective {F : Type*} [Field F] :
    Function.Injective (fun t : Option F ↦ principalLeftIdeal (matrixLeftIdealGen t)) := by
  intro t₁ t₂ h12
  dsimp only at h12
  rcases t₁ with _ | c₁ <;> rcases t₂ with _ | c₂
  · rfl
  · have hmem : matrixLeftIdealGen (some c₂) ∈
        principalLeftIdeal (matrixLeftIdealGen (none : Option F)) := by
      rw [h12]; exact self_mem_principalLeftIdeal _
    exact (one_ne_zero ((mem_principalLeftIdeal_matrixLeftIdealGen_none _).mp hmem).1).elim
  · have hmem : matrixLeftIdealGen (some c₁) ∈
        principalLeftIdeal (matrixLeftIdealGen (none : Option F)) := by
      rw [← h12]; exact self_mem_principalLeftIdeal _
    exact (one_ne_zero ((mem_principalLeftIdeal_matrixLeftIdealGen_none _).mp hmem).1).elim
  · have hmem : matrixLeftIdealGen (some c₁) ∈
        principalLeftIdeal (matrixLeftIdealGen (some c₂)) := by
      rw [← h12]; exact self_mem_principalLeftIdeal _
    have hc := ((mem_principalLeftIdeal_matrixLeftIdealGen_some c₂ _).mp hmem).1
    rw [show (matrixLeftIdealGen (some c₁)) 0 1 = c₁ from rfl,
      show (matrixLeftIdealGen (some c₁)) 0 0 = 1 from rfl, one_mul] at hc
    rw [hc]

private lemma exists_matrixLeftIdealGen_of_ne_zero_not_isUnit {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hA0 : A ≠ 0) (hAnu : ¬ IsUnit A) :
    ∃ t : Option F, principalLeftIdeal A = principalLeftIdeal (matrixLeftIdealGen t) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two, not_not] at hAnu
    exact hAnu
  by_cases h00 : A 0 0 ≠ 0
  · let c := (A 0 0)⁻¹ * A 0 1
    refine ⟨some c, le_antisymm ?_ ?_⟩
    · rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_matrixLeftIdealGen_some]
      have h01 : A 0 1 = A 0 0 * c := (mul_inv_cancel_left₀ h00 (A 0 1)).symm
      have h11 : A 1 1 = A 1 0 * c := by
        apply mul_left_cancel₀ h00
        calc A 0 0 * A 1 1 = A 0 1 * A 1 0 := sub_eq_zero.mp hdet
          _ = A 0 0 * (A 1 0 * c) := by rw [h01]; ring
      exact ⟨h01, h11⟩
    · rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_iff]
      refine ⟨!![(A 0 0)⁻¹, 0; 0, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixLeftIdealGen, c, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ h00]
  · push Not at h00
    by_cases h10 : A 1 0 ≠ 0
    · let c := (A 1 0)⁻¹ * A 1 1
      have h01 : A 0 1 = 0 := by
        have h : A 0 1 * A 1 0 = 0 := by linear_combination -hdet + h00 * A 1 1
        exact (mul_eq_zero.mp h).resolve_right h10
      refine ⟨some c, le_antisymm ?_ ?_⟩
      · rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_matrixLeftIdealGen_some]
        exact ⟨by simp [h00, h01], (mul_inv_cancel_left₀ h10 (A 1 1)).symm⟩
      · rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_iff]
        refine ⟨!![0, (A 1 0)⁻¹; 0, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixLeftIdealGen, c, Matrix.mul_apply, Fin.sum_univ_two, h00,
            inv_mul_cancel₀ h10]
    · push Not at h10
      refine ⟨none, le_antisymm ?_ ?_⟩
      · rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_matrixLeftIdealGen_none]
        exact ⟨h00, h10⟩
      · rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_iff]
        by_cases h01 : A 0 1 ≠ 0
        · refine ⟨!![(A 0 1)⁻¹, 0; 0, 0], ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two, h00,
              inv_mul_cancel₀ h01]
        · push Not at h01
          have h11 : A 1 1 ≠ 0 := fun h11 ↦ hA0 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11])
          refine ⟨!![0, (A 1 1)⁻¹; 0, 0], ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two, h10,
              inv_mul_cancel₀ h11]

private lemma sup_principalLeftIdeal_matrixLeftIdealGen_eq_top {F : Type*} [Field F]
    {t₁ t₂ : Option F} (hne : t₁ ≠ t₂) :
    principalLeftIdeal (matrixLeftIdealGen t₁) ⊔
      principalLeftIdeal (matrixLeftIdealGen t₂) = ⊤ := by
  let I := principalLeftIdeal (matrixLeftIdealGen t₁) ⊔
    principalLeftIdeal (matrixLeftIdealGen t₂)
  have h1 : matrixLeftIdealGen t₁ ∈ I :=
    Submodule.mem_sup_left (self_mem_principalLeftIdeal _)
  have h2 : matrixLeftIdealGen t₂ ∈ I :=
    Submodule.mem_sup_right (self_mem_principalLeftIdeal _)
  have htop_of_some_none : ∀ c : F,
      matrixLeftIdealGen (some c) ∈ I → matrixLeftIdealGen (none : Option F) ∈ I → I = ⊤ := by
    intro c hc hnone
    rw [Submodule.eq_top_iff']
    intro M
    have he1 : !![1, (0 : F); 0, 0] ∈ I := by
      have hsub' := I.sub_mem hc (I.smul_mem !![c, 0; 0, 0] hnone)
      convert hsub' using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixLeftIdealGen]
    have he2 : !![(0 : F), 0; 0, 1] ∈ I := by
      have hmul' := I.smul_mem !![(0 : F), 0; 1, 0] hnone
      convert hmul' using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixLeftIdealGen]
    have hone : (1 : Matrix (Fin 2) (Fin 2) F) ∈ I := by
      convert I.add_mem he1 he2 using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simpa using I.smul_mem M hone
  rcases t₁ with _ | c₁ <;> rcases t₂ with _ | c₂
  · exact (hne rfl).elim
  · exact htop_of_some_none c₂ h2 h1
  · exact htop_of_some_none c₁ h1 h2
  · have hc : c₁ ≠ c₂ := fun h ↦ hne (congrArg some h)
    have hnone : matrixLeftIdealGen (none : Option F) ∈ I := by
      have hsub := I.smul_mem !![(c₁ - c₂)⁻¹, 0; 0, 0] (I.sub_mem h1 h2)
      convert hsub using 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixLeftIdealGen, inv_mul_cancel₀ (sub_ne_zero.mpr hc)]
    exact htop_of_some_none c₁ h1 hnone

private lemma principalLeftIdeal_eq_top_of_isUnit {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    principalLeftIdeal x = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  rw [mem_principalLeftIdeal_iff]
  exact ⟨y * ↑hx.unit⁻¹, by rw [mul_assoc, IsUnit.val_inv_mul, mul_one]⟩

/-- Classification of proper nontrivial left ideals of `Matrix (Fin 2) (Fin 2) F`: a left ideal `I`
is proper and nontrivial if and only if `I = principalLeftIdeal (matrixLeftIdealGen t)` for some
`t : Option F`. -/
theorem isProperNontrivialLeftIdeal_matrix_fin_two_iff {F : Type*} [Field F]
    (I : Submodule (Matrix (Fin 2) (Fin 2) F) (Matrix (Fin 2) (Fin 2) F)) :
    IsProperNontrivialLeftIdeal I ↔
      ∃ t : Option F, I = principalLeftIdeal (matrixLeftIdealGen t) := by
  refine ⟨fun ⟨hne_bot, hne_top⟩ ↦ ?_, ?_⟩
  · obtain ⟨A, hAI, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hAnu : ¬ IsUnit A := fun hu ↦ hne_top <| top_unique <| by
      rw [← principalLeftIdeal_eq_top_of_isUnit hu, principalLeftIdeal_le_iff]; exact hAI
    obtain ⟨t, ht⟩ := exists_matrixLeftIdealGen_of_ne_zero_not_isUnit hA0 hAnu
    have hle : principalLeftIdeal (matrixLeftIdealGen t) ≤ I := by
      rw [← ht, principalLeftIdeal_le_iff]; exact hAI
    refine ⟨t, le_antisymm (fun B hBI ↦ ?_) hle⟩
    by_cases hB0 : B = 0
    · rw [hB0]; exact Submodule.zero_mem _
    · have hBnu : ¬ IsUnit B := fun hu ↦ hne_top <| top_unique <| by
        rw [← principalLeftIdeal_eq_top_of_isUnit hu, principalLeftIdeal_le_iff]; exact hBI
      obtain ⟨t', ht'⟩ := exists_matrixLeftIdealGen_of_ne_zero_not_isUnit hB0 hBnu
      by_cases htt' : t = t'
      · subst htt'; rw [← ht']; exact self_mem_principalLeftIdeal B
      · have hsup : principalLeftIdeal (matrixLeftIdealGen t) ⊔
            principalLeftIdeal (matrixLeftIdealGen t') ≤ I :=
          sup_le hle (by rw [← ht', principalLeftIdeal_le_iff]; exact hBI)
        rw [sup_principalLeftIdeal_matrixLeftIdealGen_eq_top htt'] at hsup
        exact (hne_top (top_unique hsup)).elim
  · rintro ⟨t, rfl⟩
    exact isProperNontrivialLeftIdeal_matrixLeftIdealGen t

/-- Order isomorphism between left ideals of `R` and left ideals of `S` induced by a ring
isomorphism `e : R ≃+* S`. -/
def mapLeftIdealOrderIso {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Submodule R R ≃o Submodule S S where
  toFun I :=
    { carrier := {y : S | e.symm y ∈ I}
      add_mem' := fun {a b} ha hb ↦ by
        change e.symm (a + b) ∈ I; rw [map_add]; exact I.add_mem ha hb
      zero_mem' := by change e.symm 0 ∈ I; rw [map_zero]; exact I.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change e.symm (c * a) ∈ I; rw [map_mul]; exact I.smul_mem (e.symm c) ha }
  invFun J :=
    { carrier := {x : R | e x ∈ J}
      add_mem' := fun {a b} ha hb ↦ by
        change e (a + b) ∈ J; rw [map_add]; exact J.add_mem ha hb
      zero_mem' := by change e 0 ∈ J; rw [map_zero]; exact J.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change e (c * a) ∈ J; rw [map_mul]; exact J.smul_mem (e c) ha }
  left_inv I := by ext x; change e.symm (e x) ∈ I ↔ x ∈ I; simp
  right_inv J := by ext y; change e (e.symm y) ∈ J ↔ y ∈ J; simp
  map_rel_iff' := by
    intro I₁ I₂
    exact ⟨fun h x hx ↦ by
        have h1 : e.symm (e x) ∈ I₁ := by simpa using hx
        have h2 : e.symm (e x) ∈ I₂ := h h1
        simpa using h2,
      fun h y hy ↦ h hy⟩

@[simp]
theorem mem_mapLeftIdealOrderIso {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (I : Submodule R R) (y : S) :
    y ∈ mapLeftIdealOrderIso e I ↔ e.symm y ∈ I := Iff.rfl

@[simp]
theorem mapLeftIdealOrderIso_principalLeftIdeal {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (x : R) :
    mapLeftIdealOrderIso e (principalLeftIdeal x) = principalLeftIdeal (e x) := by
  ext y
  rw [mem_mapLeftIdealOrderIso, mem_principalLeftIdeal_iff, mem_principalLeftIdeal_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, by rw [← map_mul, hr, e.apply_symm_apply]⟩,
    fun ⟨s, hs⟩ ↦ ⟨e.symm s, by rw [← hs, map_mul, e.symm_apply_apply]⟩⟩

theorem card_mapLeftIdealOrderIso {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (I : Submodule R R) :
    Nat.card (mapLeftIdealOrderIso e I) = Nat.card I :=
  Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, y.2⟩
      invFun := fun x ↦ ⟨e x.1, by change e.symm (e x.1) ∈ I; simp [x.2]⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }

/-- Order isomorphism between right ideals of `R` (`Submodule Rᵐᵒᵖ R`) and left ideals of `Rᵐᵒᵖ`
(`Submodule Rᵐᵒᵖ Rᵐᵒᵖ`). -/
def rightIdealEquivOpLeftIdeal (R : Type*) [Ring R] :
    Submodule Rᵐᵒᵖ R ≃o Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  toFun I :=
    { carrier := {y : Rᵐᵒᵖ | y.unop ∈ I}
      add_mem' := fun {a b} ha hb ↦ I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun c {a} ha ↦ I.smul_mem c ha }
  invFun J :=
    { carrier := {x : R | MulOpposite.op x ∈ J}
      add_mem' := fun {a b} ha hb ↦ J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun c {a} ha ↦ J.smul_mem c ha }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro I₁ I₂
    exact ⟨fun h x hx ↦ @h (MulOpposite.op x) hx, fun h y hy ↦ h hy⟩

@[simp]
theorem mem_rightIdealEquivOpLeftIdeal {R : Type*} [Ring R]
    (I : Submodule Rᵐᵒᵖ R) (y : Rᵐᵒᵖ) :
    y ∈ rightIdealEquivOpLeftIdeal R I ↔ y.unop ∈ I := Iff.rfl

@[simp]
theorem rightIdealEquivOpLeftIdeal_principalRightIdeal {R : Type*} [Ring R] (x : R) :
    rightIdealEquivOpLeftIdeal R (principalRightIdeal x) =
      principalLeftIdeal (MulOpposite.op x) := by
  ext y
  rw [mem_rightIdealEquivOpLeftIdeal, mem_principalRightIdeal_iff, mem_principalLeftIdeal_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, by rw [← MulOpposite.op_mul, hr, MulOpposite.op_unop]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.unop, by simpa using congrArg MulOpposite.unop hr⟩⟩

theorem card_rightIdealEquivOpLeftIdeal {R : Type*} [Ring R] (I : Submodule Rᵐᵒᵖ R) :
    Nat.card (rightIdealEquivOpLeftIdeal R I) = Nat.card I :=
  Nat.card_congr
    { toFun := fun y ↦ ⟨y.1.unop, y.2⟩
      invFun := fun x ↦ ⟨MulOpposite.op x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The matrix transpose ring isomorphism `(Matrix n n R)ᵐᵒᵖ ≃+* Matrix n n R` over a commutative
ring `R`. -/
def matrixTransposeRingEquiv (n R : Type*) [Fintype n] [CommRing R] :
    (Matrix n n R)ᵐᵒᵖ ≃+* Matrix n n R where
  toFun M := M.unopᵀ
  invFun M := MulOpposite.op Mᵀ
  left_inv M := by simp
  right_inv M := by simp
  map_mul' M N := by simp [Matrix.transpose_mul]
  map_add' M N := by simp [Matrix.transpose_add]

private lemma natCard_submodule_eq_ncard {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (I : Submodule R M) : Nat.card I = (I : Set M).ncard :=
  Nat.card_coe_set_eq (I : Set M)

private lemma card_lt_of_submodule_lt_of_finite {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Finite M] {I J : Submodule R M} (h : I < J) :
    Nat.card I < Nat.card J := by
  have : Finite (J : Set M) := Set.toFinite _
  rw [natCard_submodule_eq_ncard, natCard_submodule_eq_ncard]
  exact Set.ncard_lt_ncard (show (I : Set M) ⊂ (J : Set M) from h)

private lemma card_and_props_leftIdeals_of_ringEquiv_matrix {R F : Type*} [Ring R]
    [Field F] [Finite F] (e : R ≃+* Matrix (Fin 2) (Fin 2) F) :
    Nat.card {I : Submodule R R // IsProperNontrivialLeftIdeal I} = Nat.card F + 1 ∧
      ∀ I : Submodule R R, IsProperNontrivialLeftIdeal I →
        (∃ x : R, I = principalLeftIdeal x) ∧ IsAtom I ∧ IsCoatom I ∧
          Nat.card I = Nat.card F ^ 2 := by
  let o := mapLeftIdealOrderIso e
  have hprop_iff : ∀ I : Submodule R R,
      IsProperNontrivialLeftIdeal I ↔ IsProperNontrivialLeftIdeal (o I) := fun I ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (o.injective (h.trans o.map_bot.symm)),
        fun h ↦ h2 (o.injective (h.trans o.map_top.symm))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (h ▸ o.map_bot), fun h ↦ h2 (h ▸ o.map_top)⟩⟩
  refine ⟨?_, fun I hI ↦ ?_⟩
  · have hbij : Function.Bijective (fun t : Option F ↦
        (⟨o.symm (principalLeftIdeal (matrixLeftIdealGen t)),
          (hprop_iff _).mpr (by
            rw [OrderIso.apply_symm_apply]
            exact isProperNontrivialLeftIdeal_matrixLeftIdealGen t)⟩ :
          {I : Submodule R R // IsProperNontrivialLeftIdeal I})) := by
      refine ⟨fun t₁ t₂ h12 ↦ principalLeftIdeal_matrixLeftIdealGen_injective
        (o.symm.injective (congrArg Subtype.val h12)), fun ⟨I, hI⟩ ↦ ?_⟩
      obtain ⟨t, ht⟩ := (isProperNontrivialLeftIdeal_matrix_fin_two_iff (o I)).mp
        ((hprop_iff I).mp hI)
      exact ⟨t, Subtype.ext (o.injective (by rw [OrderIso.apply_symm_apply, ht]))⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    classical
    let _ : Fintype F := Fintype.ofFinite F
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨t, ht⟩ := (isProperNontrivialLeftIdeal_matrix_fin_two_iff (o I)).mp
      ((hprop_iff I).mp hI)
    have hI_gen : I = principalLeftIdeal (e.symm (matrixLeftIdealGen t)) := by
      apply o.injective
      rw [ht, mapLeftIdealOrderIso_principalLeftIdeal, e.apply_symm_apply]
    have hatom : IsAtom I := by
      refine ⟨hI.1, fun J hJI ↦ ?_⟩
      by_contra hJ_ne
      have hJ_prop : IsProperNontrivialLeftIdeal J :=
        ⟨hJ_ne, fun hJtop ↦ hI.2 (top_unique (hJtop ▸ hJI.le))⟩
      obtain ⟨t', ht'⟩ := (isProperNontrivialLeftIdeal_matrix_fin_two_iff (o J)).mp
        ((hprop_iff J).mp hJ_prop)
      have hcard_lt : Nat.card (o J) < Nat.card (o I) :=
        card_lt_of_submodule_lt_of_finite (o.strictMono hJI)
      rw [ht, ht', card_principalLeftIdeal_matrixLeftIdealGen,
        card_principalLeftIdeal_matrixLeftIdealGen] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have hcoatom : IsCoatom I := by
      refine ⟨hI.2, fun J hIJ ↦ ?_⟩
      by_contra hJ_ne
      have hJ_prop : IsProperNontrivialLeftIdeal J :=
        ⟨fun hJbot ↦ hI.1 (bot_unique (hJbot ▸ hIJ.le)), hJ_ne⟩
      obtain ⟨t', ht'⟩ := (isProperNontrivialLeftIdeal_matrix_fin_two_iff (o J)).mp
        ((hprop_iff J).mp hJ_prop)
      have hcard_lt : Nat.card (o I) < Nat.card (o J) :=
        card_lt_of_submodule_lt_of_finite (o.strictMono hIJ)
      rw [ht, ht', card_principalLeftIdeal_matrixLeftIdealGen,
        card_principalLeftIdeal_matrixLeftIdealGen] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have hcard : Nat.card I = Nat.card F ^ 2 := by
      rw [← card_mapLeftIdealOrderIso e I, ht, card_principalLeftIdeal_matrixLeftIdealGen]
    exact ⟨⟨e.symm (matrixLeftIdealGen t), hI_gen⟩, hatom, hcoatom, hcard⟩

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` has `q + 1` proper nontrivial left ideals,
where `q = Nat.card F`. -/
theorem card_properNontrivialLeftIdeals_quaternionRing_finiteField
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    Nat.card {I : Submodule (QuaternionRing F (a : F) (b : F))
      (QuaternionRing F (a : F) (b : F)) // IsProperNontrivialLeftIdeal I} =
      Nat.card F + 1 := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact (card_and_props_leftIdeals_of_ringEquiv_matrix e.toRingEquiv).1

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), every proper nontrivial left
ideal `I` of `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) is principal, minimal (`IsAtom`),
maximal (`IsCoatom`), and has `q^2` elements, where `q = Nat.card F`. -/
theorem properNontrivialLeftIdeal_quaternionRing_finiteField_properties
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ)
    (I : Submodule (QuaternionRing F (a : F) (b : F)) (QuaternionRing F (a : F) (b : F)))
    (hI : IsProperNontrivialLeftIdeal I) :
    (∃ x : QuaternionRing F (a : F) (b : F), I = principalLeftIdeal x) ∧
      IsAtom I ∧ IsCoatom I ∧ Nat.card I = Nat.card F ^ 2 := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact (card_and_props_leftIdeals_of_ringEquiv_matrix e.toRingEquiv).2 I hI

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the quaternion ring
`QuaternionRing F (a : F) (b : F)` with `a, b ∈ Fˣ` has `q + 1` proper nontrivial right ideals,
where `q = Nat.card F`. -/
theorem card_properNontrivialRightIdeals_quaternionRing_finiteField
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    Nat.card {I : Submodule (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ
      (QuaternionRing F (a : F) (b : F)) // IsProperNontrivialRightIdeal I} =
      Nat.card F + 1 := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  let eOp := e.toRingEquiv.op.trans (matrixTransposeRingEquiv (Fin 2) F)
  let o := rightIdealEquivOpLeftIdeal (QuaternionRing F (a : F) (b : F))
  have h1 := (card_and_props_leftIdeals_of_ringEquiv_matrix eOp).1
  rw [← h1]
  refine Nat.card_congr (Equiv.subtypeEquiv o.toEquiv fun I ↦ ?_)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (o.injective (h.trans o.map_bot.symm)),
      fun h ↦ h2 (o.injective (h.trans o.map_top.symm))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (h ▸ o.map_bot), fun h ↦ h2 (h ▸ o.map_top)⟩⟩

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), every proper nontrivial right
ideal `I` of `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) is principal, minimal (`IsAtom`),
maximal (`IsCoatom`), and has `q^2` elements, where `q = Nat.card F`. -/
theorem properNontrivialRightIdeal_quaternionRing_finiteField_properties
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ)
    (I : Submodule (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ (QuaternionRing F (a : F) (b : F)))
    (hI : IsProperNontrivialRightIdeal I) :
    (∃ x : QuaternionRing F (a : F) (b : F), I = principalRightIdeal x) ∧
      IsAtom I ∧ IsCoatom I ∧ Nat.card I = Nat.card F ^ 2 := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  let eOp := e.toRingEquiv.op.trans (matrixTransposeRingEquiv (Fin 2) F)
  let o := rightIdealEquivOpLeftIdeal (QuaternionRing F (a : F) (b : F))
  have hIo : IsProperNontrivialLeftIdeal (o I) :=
    ⟨fun h ↦ hI.1 (o.injective (h.trans o.map_bot.symm)),
      fun h ↦ hI.2 (o.injective (h.trans o.map_top.symm))⟩
  obtain ⟨⟨y, hy⟩, hatom, hcoatom, hcard⟩ :=
    (card_and_props_leftIdeals_of_ringEquiv_matrix eOp).2 (o I) hIo
  have hprinc : I = principalRightIdeal y.unop := o.injective <| by
    rw [hy, rightIdealEquivOpLeftIdeal_principalRightIdeal, MulOpposite.op_unop]
  rw [card_rightIdealEquivOpLeftIdeal] at hcard
  have hatom' : IsAtom I := by
    have h := (OrderIso.isAtom_iff o.symm (o I)).mpr hatom
    rwa [OrderIso.symm_apply_apply] at h
  have hcoatom' : IsCoatom I := by
    have h := (OrderIso.isCoatom_iff o.symm (o I)).mpr hcoatom
    rwa [OrderIso.symm_apply_apply] at h
  exact ⟨⟨y.unop, hprinc⟩, hatom', hcoatom', hcard⟩

private def matrixLeftIdealIdemGen {F : Type*} [Zero F] [One F] :
    Option F → Matrix (Fin 2) (Fin 2) F
  | some c => !![1, c; 0, 0]
  | none => !![0, 0; 0, 1]

private lemma isIdempotentElem_matrixLeftIdealIdemGen {F : Type*} [Ring F] (t : Option F) :
    IsIdempotentElem (matrixLeftIdealIdemGen t) := by
  rcases t with _ | c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matrixLeftIdealIdemGen, Matrix.mul_apply, Fin.sum_univ_two])

private lemma principalLeftIdeal_matrixLeftIdealIdemGen {F : Type*} [Ring F] (t : Option F) :
    principalLeftIdeal (matrixLeftIdealIdemGen t) = principalLeftIdeal (matrixLeftIdealGen t) := by
  rcases t with _ | c
  · refine le_antisymm ?_ ?_ <;> rw [principalLeftIdeal_le_iff, mem_principalLeftIdeal_iff]
    · refine ⟨!![0, 0; 1, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixLeftIdealIdemGen, matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨!![0, 1; 0, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixLeftIdealIdemGen, matrixLeftIdealGen, Matrix.mul_apply, Fin.sum_univ_two]
  · rfl

private lemma exists_isIdempotentElem_leftIdeal_of_ringEquiv_matrix {R F : Type*} [Ring R]
    [Field F] (e : R ≃+* Matrix (Fin 2) (Fin 2) F) {I : Submodule R R}
    (hI : IsProperNontrivialLeftIdeal I) :
    ∃ p : R, IsIdempotentElem p ∧ I = principalLeftIdeal p := by
  let o := mapLeftIdealOrderIso e
  have hIo : IsProperNontrivialLeftIdeal (o I) :=
    ⟨fun h ↦ hI.1 (o.injective (h.trans o.map_bot.symm)),
      fun h ↦ hI.2 (o.injective (h.trans o.map_top.symm))⟩
  obtain ⟨t, ht⟩ := (isProperNontrivialLeftIdeal_matrix_fin_two_iff (o I)).mp hIo
  refine ⟨e.symm (matrixLeftIdealIdemGen t),
    (isIdempotentElem_map_iff e.symm).mpr (isIdempotentElem_matrixLeftIdealIdemGen t),
    o.injective ?_⟩
  rw [ht, mapLeftIdealOrderIso_principalLeftIdeal, e.apply_symm_apply,
    principalLeftIdeal_matrixLeftIdealIdemGen]

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), every proper nontrivial left
ideal of `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) is generated by an idempotent. -/
theorem exists_isIdempotentElem_principalLeftIdeal_quaternionRing_finiteField
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ)
    (I : Submodule (QuaternionRing F (a : F) (b : F)) (QuaternionRing F (a : F) (b : F)))
    (hI : IsProperNontrivialLeftIdeal I) :
    ∃ p : QuaternionRing F (a : F) (b : F), IsIdempotentElem p ∧ I = principalLeftIdeal p := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact exists_isIdempotentElem_leftIdeal_of_ringEquiv_matrix e.toRingEquiv hI

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), every proper nontrivial right
ideal of `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) is generated by an idempotent. -/
theorem exists_isIdempotentElem_principalRightIdeal_quaternionRing_finiteField
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ)
    (I : Submodule (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ (QuaternionRing F (a : F) (b : F)))
    (hI : IsProperNontrivialRightIdeal I) :
    ∃ p : QuaternionRing F (a : F) (b : F), IsIdempotentElem p ∧ I = principalRightIdeal p := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  let eOp := e.toRingEquiv.op.trans (matrixTransposeRingEquiv (Fin 2) F)
  let o := rightIdealEquivOpLeftIdeal (QuaternionRing F (a : F) (b : F))
  have hIo : IsProperNontrivialLeftIdeal (o I) :=
    ⟨fun h ↦ hI.1 (o.injective (h.trans o.map_bot.symm)),
      fun h ↦ hI.2 (o.injective (h.trans o.map_top.symm))⟩
  obtain ⟨y, hy_idem, hy_eq⟩ := exists_isIdempotentElem_leftIdeal_of_ringEquiv_matrix eOp hIo
  refine ⟨y.unop, ?_, o.injective ?_⟩
  · change y.unop * y.unop = y.unop
    rw [← MulOpposite.unop_mul, hy_idem.eq]
  · rw [hy_eq, rightIdealEquivOpLeftIdeal_principalRightIdeal, MulOpposite.op_unop]

private lemma exists_properNontrivialLeftIdeal_mem_iff_of_ringEquiv_matrix {R F : Type*} [Ring R]
    [Finite R] [Field F] (e : R ≃+* Matrix (Fin 2) (Fin 2) F) (x : R) :
    (∃ I : Submodule R R, IsProperNontrivialLeftIdeal I ∧ x ∈ I) ↔
      (x = 0 ∨ IsNonzeroZeroDivisor x) := by
  have : Nontrivial R := e.toEquiv.nontrivial
  have hiff : (x = 0 ∨ IsNonzeroZeroDivisor x) ↔ ¬ IsUnit x := by
    rw [isNonzeroZeroDivisor_iff_ne_zero_and_not_isUnit]
    by_cases hx0 : x = 0 <;> simp [hx0]
  rw [hiff]
  refine ⟨fun ⟨I, hI, hxI⟩ hu ↦ hI.2 <| top_unique <| by
      rw [← principalLeftIdeal_eq_top_of_isUnit hu, principalLeftIdeal_le_iff]; exact hxI,
    fun hnu ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    let o := mapLeftIdealOrderIso e
    refine ⟨o.symm (principalLeftIdeal (matrixLeftIdealGen (none : Option F))), ?_,
      Submodule.zero_mem _⟩
    have hnone := isProperNontrivialLeftIdeal_matrixLeftIdealGen (F := F) none
    exact ⟨fun h ↦ hnone.1 (o.symm.injective (h.trans o.symm.map_bot.symm)),
      fun h ↦ hnone.2 (o.symm.injective (h.trans o.symm.map_top.symm))⟩
  · refine ⟨principalLeftIdeal x, ⟨principalLeftIdeal_eq_bot_iff.not.mpr hx0, fun htop ↦ hnu ?_⟩,
      self_mem_principalLeftIdeal x⟩
    obtain ⟨u, hu⟩ := mem_principalLeftIdeal_iff.mp
      (htop.symm ▸ Submodule.mem_top : (1 : R) ∈ principalLeftIdeal x)
    exact isUnit_of_mul_eq_one_left_finite hu

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the union of all proper
nontrivial left ideals of `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) equals the set of all
zero divisors (including `0`). -/
theorem exists_isProperNontrivialLeftIdeal_mem_iff_quaternionRing_finiteField
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ)
    (x : QuaternionRing F (a : F) (b : F)) :
    (∃ I : Submodule (QuaternionRing F (a : F) (b : F)) (QuaternionRing F (a : F) (b : F)),
      IsProperNontrivialLeftIdeal I ∧ x ∈ I) ↔ (x = 0 ∨ IsNonzeroZeroDivisor x) := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact exists_properNontrivialLeftIdeal_mem_iff_of_ringEquiv_matrix e.toRingEquiv x

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the union of all proper
nontrivial right ideals of `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) equals the set of all
zero divisors (including `0`). -/
theorem exists_isProperNontrivialRightIdeal_mem_iff_quaternionRing_finiteField
    {F : Type*} [Field F] [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ)
    (x : QuaternionRing F (a : F) (b : F)) :
    (∃ I : Submodule (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ (QuaternionRing F (a : F) (b : F)),
      IsProperNontrivialRightIdeal I ∧ x ∈ I) ↔ (x = 0 ∨ IsNonzeroZeroDivisor x) := by
  have : Finite (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  let eOp := e.toRingEquiv.op.trans (matrixTransposeRingEquiv (Fin 2) F)
  let o := rightIdealEquivOpLeftIdeal (QuaternionRing F (a : F) (b : F))
  have h1 := exists_properNontrivialLeftIdeal_mem_iff_of_ringEquiv_matrix eOp (MulOpposite.op x)
  have h2 : (∃ I : Submodule (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ
        (QuaternionRing F (a : F) (b : F)), IsProperNontrivialRightIdeal I ∧ x ∈ I) ↔
      (∃ J : Submodule (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ
        (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ,
        IsProperNontrivialLeftIdeal J ∧ MulOpposite.op x ∈ J) :=
    ⟨fun ⟨I, hI, hxI⟩ ↦ ⟨o I, ⟨fun h ↦ hI.1 (o.injective (h.trans o.map_bot.symm)),
        fun h ↦ hI.2 (o.injective (h.trans o.map_top.symm))⟩, hxI⟩,
      fun ⟨J, hJ, hxJ⟩ ↦ ⟨o.symm J, ⟨fun h ↦ hJ.1 (o.symm.injective (h.trans o.symm.map_bot.symm)),
        fun h ↦ hJ.2 (o.symm.injective (h.trans o.symm.map_top.symm))⟩, hxJ⟩⟩
  have h3 : (MulOpposite.op x = 0 ∨ IsNonzeroZeroDivisor (MulOpposite.op x)) ↔
      (x = 0 ∨ IsNonzeroZeroDivisor x) := by
    have : Nontrivial (QuaternionRing F (a : F) (b : F)) := e.toEquiv.nontrivial
    have : Nontrivial (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ := eOp.toEquiv.nontrivial
    rw [isNonzeroZeroDivisor_iff_ne_zero_and_not_isUnit,
      isNonzeroZeroDivisor_iff_ne_zero_and_not_isUnit]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hox : MulOpposite.op x ≠ 0 := fun h ↦ hx0 (MulOpposite.op_injective (by simpa using h))
      simp [hx0, hox, isUnit_op]
  exact h2.trans (h1.trans h3)

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), the left socle of the
semisimple quaternion ring `QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) is the entire ring. -/
theorem socle_quaternionRing_finiteField_eq_top {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    TauCeti.socle (QuaternionRing F (a : F) (b : F)) (QuaternionRing F (a : F) (b : F)) = ⊤ := by
  have : IsSemisimpleRing (QuaternionRing F (a : F) (b : F)) :=
    isSemisimpleRing_quaternionRing_finiteField hchar a b
  exact TauCeti.socle_eq_top

/-- Socle proof that `QuaternionRing F (a : F) (b : F)` (`(2 : F) ≠ 0`, `a, b ∈ Fˣ`) is a
Frobenius ring: its left socle is the principal left ideal `R = principalLeftIdeal 1`. -/
theorem isFrobeniusRing_quaternionRing_finiteField_via_socle {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) :
    IsFrobeniusRing (QuaternionRing F (a : F) (b : F)) :=
  (isFrobeniusRing_iff_exists_leftSocle_eq_principal (R := QuaternionRing F (a : F) (b : F))).mpr
    ⟨1, by
      rw [socle_quaternionRing_finiteField_eq_top hchar a b,
        principalLeftIdeal_eq_top_of_isUnit isUnit_one]⟩

/-- The homogeneous weight on `QuaternionRing F a b` over a finite field `F` of odd characteristic
with average value `Γ`, assigning `0` to `0`, `Γ * q^2 / (q^2 - 1)` to nonzero zero-divisors, and
`Γ * (1 - 1 / ((q - 1) * (q^2 - 1)))` to units, where `q = Nat.card F`. -/
noncomputable def oddFieldQuaternionHomogeneousWeight {F : Type*} [Field F]
    {a b : F} (Γ : ℝ) (x : QuaternionRing F a b) : ℝ := by
  classical
  let q : ℝ := Nat.card F
  exact if x = 0 then 0
    else if IsUnit x then Γ * (1 - 1 / ((q - 1) * (q ^ 2 - 1)))
    else Γ * (q ^ 2 / (q ^ 2 - 1))

/-- `oddFieldQuaternionHomogeneousWeight Γ` vanishes at `0`. -/
@[simp] theorem oddFieldQuaternionHomogeneousWeight_zero {F : Type*} [Field F] {a b : F}
    (Γ : ℝ) : oddFieldQuaternionHomogeneousWeight (a := a) (b := b) Γ 0 = 0 := by
  simp [oddFieldQuaternionHomogeneousWeight]

/-- Value of `oddFieldQuaternionHomogeneousWeight Γ` on nonzero units. -/
theorem oddFieldQuaternionHomogeneousWeight_of_isUnit {F : Type*} [Field F] {a b : F}
    (Γ : ℝ) {x : QuaternionRing F a b} (hx0 : x ≠ 0) (hu : IsUnit x) :
    oddFieldQuaternionHomogeneousWeight (a := a) (b := b) Γ x =
      Γ * (1 - 1 / (((Nat.card F : ℝ) - 1) * ((Nat.card F : ℝ) ^ 2 - 1))) := by
  simp [oddFieldQuaternionHomogeneousWeight, hx0, hu]

/-- Value of `oddFieldQuaternionHomogeneousWeight Γ` on nonzero zero-divisors. -/
theorem oddFieldQuaternionHomogeneousWeight_of_not_isUnit {F : Type*} [Field F] {a b : F}
    (Γ : ℝ) {x : QuaternionRing F a b} (hx0 : x ≠ 0) (hu : ¬ IsUnit x) :
    oddFieldQuaternionHomogeneousWeight (a := a) (b := b) Γ x =
      Γ * ((Nat.card F : ℝ) ^ 2 / ((Nat.card F : ℝ) ^ 2 - 1)) := by
  simp [oddFieldQuaternionHomogeneousWeight, hx0, hu]

private noncomputable def matrixTypeWeight {R : Type*} [Ring R] (q : ℕ) (Γ : ℝ) (x : R) : ℝ := by
  classical
  exact if x = 0 then 0
    else if IsUnit x then Γ * (1 - 1 / (((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 1)))
    else Γ * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1))

private lemma isLeftHomogeneousWeight_matrixTypeWeight {R F : Type*} [Ring R] [Finite R]
    [Field F] [Finite F] (e : R ≃+* Matrix (Fin 2) (Fin 2) F) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsLeftHomogeneousWeight (matrixTypeWeight (R := R) (Nat.card F) Γ) Γ := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  let _ : Fintype (Submodule R R) := Fintype.ofFinite (Submodule R R)
  let q_nat := Nat.card F
  let q : ℝ := q_nat
  have hq_ge : 2 ≤ q_nat := Finite.one_lt_card
  have hq_gt1 : (1 : ℝ) < q := Nat.one_lt_cast.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq_sub_ne : q - 1 ≠ 0 := by linarith
  have hq2_sub_ne : q ^ 2 - 1 ≠ 0 := by nlinarith
  have : Nontrivial R := e.toEquiv.nontrivial
  have hmob : IsLeftHomogeneousWeight (mobiusHomogeneousWeight (R := R) Γ) Γ :=
    isLeftHomogeneousWeight_mobiusHomogeneousWeight hΓ
  have hunit_iff_top : ∀ y : R, principalLeftIdeal y = ⊤ ↔ IsUnit y := fun y ↦
    ⟨fun htop ↦ by
        obtain ⟨u, hu⟩ := mem_principalLeftIdeal_iff.mp
          (htop.symm ▸ Submodule.mem_top : (1 : R) ∈ principalLeftIdeal y)
        exact isUnit_of_mul_eq_one_left_finite hu,
      principalLeftIdeal_eq_top_of_isUnit⟩
  have hprinc_all : ∀ K : Submodule R R, ∃ z : R, K = principalLeftIdeal z := fun K ↦ by
    by_cases hbot : K = ⊥
    · exact ⟨0, by rw [hbot, principalLeftIdeal_zero]⟩
    · by_cases htop : K = ⊤
      · exact ⟨1, by rw [htop, principalLeftIdeal_eq_top_of_isUnit isUnit_one]⟩
      · exact ((card_and_props_leftIdeals_of_ringEquiv_matrix e).2 K ⟨hbot, htop⟩).1
  have hmob_coatom : ∀ J : Submodule R R, IsProperNontrivialLeftIdeal J →
      principalLeftIdealMobius J ⊤ = -1 := fun J hJ ↦ by
    have hco : IsCoatom J := ((card_and_props_leftIdeals_of_ringEquiv_matrix e).2 J hJ).2.2.1
    have hlt : J < ⊤ := lt_top_iff_ne_top.mpr hJ.2
    rw [principalLeftIdealMobius_of_lt hlt]
    have hstrict : principalLeftIdealStrictInterval J ⊤ = {⊤} := by
      ext K
      rw [mem_principalLeftIdealStrictInterval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, hJK, _⟩ ↦ hco.2 K hJK,
        fun hK ↦ ⟨⟨1, by rw [hK, principalLeftIdeal_eq_top_of_isUnit isUnit_one]⟩,
          hK ▸ hlt, le_top⟩⟩
    rw [hstrict, Finset.sum_singleton, principalLeftIdealMobius_self]
  have hmob_top : principalLeftIdealMobius (⊥ : Submodule R R) ⊤ = q := by
    have hlt : (⊥ : Submodule R R) < ⊤ := bot_lt_top
    rw [principalLeftIdealMobius_of_lt hlt]
    let S_prop := Finset.univ.filter (fun K : Submodule R R ↦ IsProperNontrivialLeftIdeal K)
    have htop_not : (⊤ : Submodule R R) ∉ S_prop := by
      dsimp only [S_prop]; rw [Finset.mem_filter]; simp [IsProperNontrivialLeftIdeal]
    have hstrict : principalLeftIdealStrictInterval (⊥ : Submodule R R) ⊤ =
        insert ⊤ S_prop := by
      ext K
      dsimp only [S_prop]
      rw [mem_principalLeftIdealStrictInterval_iff, Finset.mem_insert, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, IsProperNontrivialLeftIdeal,
        bot_lt_iff_ne_bot, le_top, and_true]
      refine ⟨fun ⟨_, hne⟩ ↦ by tauto, fun h ↦ ⟨hprinc_all K, ?_⟩⟩
      rcases h with rfl | ⟨h1, _⟩
      · exact top_ne_bot
      · exact h1
    have hcard_prop : (S_prop.card : ℝ) = q + 1 := by
      have hc : S_prop.card = Nat.card {K : Submodule R R // IsProperNontrivialLeftIdeal K} := by
        rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
      rw [hc, (card_and_props_leftIdeals_of_ringEquiv_matrix e).1, Nat.cast_add, Nat.cast_one]
    rw [hstrict, Finset.sum_insert htop_not, principalLeftIdealMobius_self,
      Finset.sum_congr rfl (fun K hK ↦ hmob_coatom K (Finset.mem_filter.mp hK).2),
      Finset.sum_const, nsmul_eq_mul, hcard_prop]
    ring
  have heq : matrixTypeWeight q_nat Γ = mobiusHomogeneousWeight (R := R) Γ := by
    ext x
    rw [hmob.apply_eq_mobius x]
    by_cases hx0 : x = 0
    · subst hx0
      have : Unique {y : R // principalLeftIdeal y = principalLeftIdeal (0 : R)} :=
        ⟨⟨⟨0, rfl⟩⟩, fun ⟨y, hy⟩ ↦ Subtype.ext <| by
          rwa [principalLeftIdeal_zero, principalLeftIdeal_eq_bot_iff] at hy⟩
      rw [Nat.card_unique, principalLeftIdeal_zero, principalLeftIdealMobius_self, Nat.cast_one,
        div_one, sub_self, mul_zero]
      simp [matrixTypeWeight]
    · by_cases hux : IsUnit x
      · have htop : principalLeftIdeal x = ⊤ := principalLeftIdeal_eq_top_of_isUnit hux
        have hcard_gen : (Nat.card {y : R // principalLeftIdeal y = ⊤} : ℝ) =
            (q ^ 2 - 1) * (q * (q - 1)) := by
          have hequiv : {y : R // principalLeftIdeal y = ⊤} ≃ Rˣ :=
            (Equiv.subtypeEquivRight hunit_iff_top).trans
              { toFun := fun y ↦ y.2.unit
                invFun := fun u ↦ ⟨u, u.isUnit⟩
                left_inv := fun y ↦ Subtype.ext y.2.unit_spec
                right_inv := fun u ↦ Units.ext rfl }
          have hgl : Nat.card Rˣ = (q_nat ^ 2 - 1) * (q_nat * (q_nat - 1)) := by
            rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv]
            exact TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul F
          rw [Nat.card_congr hequiv, hgl]
          have hle1 : 1 ≤ q_nat := by omega
          have hle2 : 1 ≤ q_nat ^ 2 := by nlinarith
          push_cast [hle1, hle2]; rfl
        rw [htop, hmob_top, hcard_gen]
        simp only [matrixTypeWeight, hx0, ↓reduceIte, hux]
        have hdiv : q / ((q ^ 2 - 1) * (q * (q - 1))) = 1 / ((q - 1) * (q ^ 2 - 1)) := by
          rw [show (q ^ 2 - 1) * (q * (q - 1)) = q * ((q - 1) * (q ^ 2 - 1)) by ring,
            ← div_div, div_self hq_pos.ne']
        rw [hdiv]
      · have hI : IsProperNontrivialLeftIdeal (principalLeftIdeal x) :=
          ⟨principalLeftIdeal_eq_bot_iff.not.mpr hx0, (hunit_iff_top x).not.mpr hux⟩
        obtain ⟨_, hatom, _, hcard_I⟩ :=
          (card_and_props_leftIdeals_of_ringEquiv_matrix e).2 (principalLeftIdeal x) hI
        have hlt : ⊥ < principalLeftIdeal x := bot_lt_iff_ne_bot.mpr hI.1
        have hmob_I : principalLeftIdealMobius ⊥ (principalLeftIdeal x) = -1 := by
          rw [principalLeftIdealMobius_of_lt hlt]
          have hstrict : principalLeftIdealStrictInterval ⊥ (principalLeftIdeal x) =
              {principalLeftIdeal x} := by
            ext K
            rw [mem_principalLeftIdealStrictInterval_iff, Finset.mem_singleton]
            exact ⟨fun ⟨_, hKbot, hKI⟩ ↦ (hatom.le_iff.mp hKI).resolve_left hKbot.ne',
              fun hK ↦ ⟨⟨x, hK⟩, hK ▸ hlt, hK.le⟩⟩
          rw [hstrict, Finset.sum_singleton, principalLeftIdealMobius_self]
        have hcard_gen : (Nat.card {y : R // principalLeftIdeal y = principalLeftIdeal x} : ℝ) =
            q ^ 2 - 1 := by
          have hiff : ∀ y : R, principalLeftIdeal y = principalLeftIdeal x ↔
              y ∈ principalLeftIdeal x ∧ y ≠ 0 := fun y ↦
            ⟨fun hy ↦ ⟨hy ▸ self_mem_principalLeftIdeal y,
                fun hy0 ↦ hI.1 (by rw [← hy, hy0, principalLeftIdeal_zero])⟩,
              fun ⟨hyI, hy0⟩ ↦ (hatom.le_iff.mp (principalLeftIdeal_le_iff.mpr hyI)).resolve_left
                (principalLeftIdeal_eq_bot_iff.not.mpr hy0)⟩
          have hc1 : Nat.card {y : R // principalLeftIdeal y = principalLeftIdeal x} =
              ((Finset.univ.filter (· ∈ principalLeftIdeal x)).erase 0).card := by
            rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
              Fintype.card_subtype]
            congr 1; ext y; simp [and_comm]
          have h0 : (0 : R) ∈ Finset.univ.filter (· ∈ principalLeftIdeal x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Submodule.zero_mem _⟩
          have hc2 : (Finset.univ.filter (· ∈ principalLeftIdeal x)).card = q_nat ^ 2 := by
            rw [← Fintype.card_subtype (· ∈ principalLeftIdeal x), ← Nat.card_eq_fintype_card,
              hcard_I]
          have hle2 : 1 ≤ (Finset.univ.filter (· ∈ principalLeftIdeal x)).card :=
            Finset.card_pos.mpr ⟨0, h0⟩
          rw [hc1, Finset.card_erase_of_mem h0, Nat.cast_sub hle2, hc2, Nat.cast_pow, Nat.cast_one]
        rw [hmob_I, hcard_gen]
        simp only [matrixTypeWeight, hx0, ↓reduceIte, hux]
        congr 1
        apply mul_right_cancel₀ hq2_sub_ne
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hq2_sub_ne, div_mul_cancel₀ _ hq2_sub_ne]
        ring
  rwa [heq]

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`),
`oddFieldQuaternionHomogeneousWeight Γ` is a left homogeneous weight on
`QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) with average value `Γ ≥ 0`. -/
theorem isLeftHomogeneousWeight_oddFieldQuaternionHomogeneousWeight {F : Type*} [Field F]
    [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsLeftHomogeneousWeight
      (oddFieldQuaternionHomogeneousWeight (a := (a : F)) (b := (b : F)) Γ) Γ := by
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  exact isLeftHomogeneousWeight_matrixTypeWeight e.toRingEquiv hΓ

/-- Over any finite field `F` of odd characteristic (`(2 : F) ≠ 0`),
`oddFieldQuaternionHomogeneousWeight Γ` is a two-sided homogeneous weight on
`QuaternionRing F (a : F) (b : F)` (`a, b ∈ Fˣ`) with average value `Γ ≥ 0`. -/
theorem isHomogeneousWeight_oddFieldQuaternionHomogeneousWeight {F : Type*} [Field F]
    [Finite F] (hchar : (2 : F) ≠ 0) (a b : Fˣ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsHomogeneousWeight
      (oddFieldQuaternionHomogeneousWeight (a := (a : F)) (b := (b : F)) Γ) Γ := by
  rw [isHomogeneousWeight_def]
  refine ⟨isLeftHomogeneousWeight_oddFieldQuaternionHomogeneousWeight hchar a b hΓ, ?_⟩
  have : Finite (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  obtain ⟨e⟩ := nonempty_quaternionRing_finiteField_algEquiv_matrix hchar a b
  let eOp := e.toRingEquiv.op.trans (matrixTransposeRingEquiv (Fin 2) F)
  let o := rightIdealEquivOpLeftIdeal (QuaternionRing F (a : F) (b : F))
  have hleftOp := isLeftHomogeneousWeight_matrixTypeWeight eOp hΓ
  have hwt_eq : ∀ x : QuaternionRing F (a : F) (b : F),
      oddFieldQuaternionHomogeneousWeight (a := (a : F)) (b := (b : F)) Γ x =
        matrixTypeWeight (R := (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ) (Nat.card F) Γ
          (MulOpposite.op x) := fun x ↦ by
    classical
    dsimp [oddFieldQuaternionHomogeneousWeight, matrixTypeWeight]
    have h0 : x = 0 ↔ MulOpposite.op x = 0 :=
      ⟨fun h ↦ by simp [h], fun h ↦ MulOpposite.op_injective (by simpa using h)⟩
    have hu : IsUnit x ↔ IsUnit (MulOpposite.op x) := isUnit_op.symm
    simp only [h0, hu]; split_ifs <;> rfl
  refine ⟨by simp [oddFieldQuaternionHomogeneousWeight], fun x y hxy ↦ ?_, hΓ, fun x hx ↦ ?_⟩
  · rw [hwt_eq x, hwt_eq y]
    have hop : principalLeftIdeal (MulOpposite.op x) = principalLeftIdeal (MulOpposite.op y) := by
      rw [← rightIdealEquivOpLeftIdeal_principalRightIdeal,
        ← rightIdealEquivOpLeftIdeal_principalRightIdeal, hxy]
    exact hleftOp.eq_of_principalLeftIdeal_eq _ _ hop
  · have hx' : principalLeftIdeal (MulOpposite.op x) ≠ ⊥ := fun h ↦ hx <| by
      apply o.injective
      rw [rightIdealEquivOpLeftIdeal_principalRightIdeal, h, OrderIso.map_bot]
    have hsum : rightIdealWeightSum
          (oddFieldQuaternionHomogeneousWeight (a := (a : F)) (b := (b : F)) Γ)
          (principalRightIdeal x) =
        leftIdealWeightSum
          (matrixTypeWeight (R := (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ) (Nat.card F) Γ)
          (principalLeftIdeal (MulOpposite.op x)) := by
      classical
      let _ : Fintype (QuaternionRing F (a : F) (b : F)) :=
        Fintype.ofFinite (QuaternionRing F (a : F) (b : F))
      let _ : Fintype (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ :=
        Fintype.ofFinite (QuaternionRing F (a : F) (b : F))ᵐᵒᵖ
      rw [rightIdealWeightSum_def, leftIdealWeightSum_def]
      refine Finset.sum_bij (fun y _ ↦ MulOpposite.op y)
        (fun y hy ↦ by
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← rightIdealEquivOpLeftIdeal_principalRightIdeal]
          exact hy.2)
        (fun _ _ _ _ h ↦ MulOpposite.op_injective h)
        (fun y hy ↦ ⟨y.unop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.mem_filter, ← rightIdealEquivOpLeftIdeal_principalRightIdeal] at hy
          exact hy.2⟩, MulOpposite.op_unop y⟩)
        (fun y _ ↦ hwt_eq y)
    rw [hsum, ← card_rightIdealEquivOpLeftIdeal, rightIdealEquivOpLeftIdeal_principalRightIdeal]
    exact hleftOp.average_eq (MulOpposite.op x) hx'

/-- Uniqueness of the homogeneous weight on `QuaternionRing F (a : F) (b : F)` over a finite field
`F` of odd characteristic: every left homogeneous weight `w` with average value `Γ` equals
`oddFieldQuaternionHomogeneousWeight Γ`. -/
theorem eq_oddFieldQuaternionHomogeneousWeight {F : Type*} [Field F] [Finite F]
    (hchar : (2 : F) ≠ 0) (a b : Fˣ) {w : QuaternionRing F (a : F) (b : F) → ℝ} {Γ : ℝ}
    (hw : IsLeftHomogeneousWeight w Γ) :
    w = oddFieldQuaternionHomogeneousWeight Γ :=
  hw.eq_of_isLeftHomogeneousWeight
    (isLeftHomogeneousWeight_oddFieldQuaternionHomogeneousWeight hchar a b hw.average_nonneg)

end Papers.arxiv_2109_00735
