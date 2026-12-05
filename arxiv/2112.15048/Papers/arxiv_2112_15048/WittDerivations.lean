module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudemir Fidelis, Plamen Koshlukov,
   "Z-graded identities of the Lie algebras U_1 in characteristic 2", arXiv:2112.15048,
   https://arxiv.org/abs/2112.15048, DOI: https://doi.org/10.1017/s0305004122000123. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Witt Lie Algebras of Polynomial and Laurent Polynomial Derivations

Over a commutative ring `R`, the Lie algebra `LaurentWitt R = Derivation R R[T;T⁻¹] R[T;T⁻¹]` of
derivations of the Laurent polynomial algebra `R[T;T⁻¹]` and the Lie algebra
`PolyWitt R = Derivation R R[X] R[X]` of derivations of the polynomial algebra `R[X]` model the
algebras `U_1` and `W_1`.

Every `R`-derivation `D` of `R[T;T⁻¹]` is uniquely determined by `D (T 1)` via
`D = D (T 1) • d/dT`, giving an `R`-linear isomorphism `laurentWittEquiv R` between `R[T;T⁻¹]` and
`LaurentWitt R`. The derivations `e_n = T^{n+1} d/dT` (`n : ℤ`) form an `R`-basis
`laurentWittBasis R` of `LaurentWitt R` satisfying `[e_i, e_j] = (j - i) • e_{i+j}`, so the
rank-one submodules `laurentWittGrade R i = R ∙ e_i` endow `LaurentWitt R` with an internal
`ℤ`-grading of full support over nontrivial rings. In characteristic `2`, `[e_i, e_j]` vanishes
whenever `i ≡ j [ZMOD 2]` and equals `e_{i+j}` otherwise.

Analogously, the derivations `e_n = X^{n+1} d/dX` (`n ≥ -1`, extended by `0` for `n ≤ -2`) form an
`R`-basis `polyWittBasis R` of `PolyWitt R` satisfying `[e_i, e_j] = (j - i) • e_{i+j}` for
`i, j ≥ -1`, endowing `PolyWitt R` with an internal `ℤ`-grading `polyWittGrade R` supported on
`{i : ℤ | -1 ≤ i}` and a canonical injective `ℤ`-graded Lie algebra homomorphism
`polyToLaurentWitt R : PolyWitt R →ₗ⁅R⁆ LaurentWitt R`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_15048`:

* `LaurentWitt`, `laurentWittMk`, `laurentWitt_ext`, `laurentWittEquiv`: the Laurent Witt Lie
  algebra `U_1 = \mathrm{Der}_R(R[t, t^{-1}])`, its vector-field constructor `g ↦ g • d/dt`,
  extensionality on `t`, and `R`-linear equivalence with `R[T;T⁻¹]`.
* `laurentWittBasisElem`, `laurentWittBasis`, `lie_laurentWittBasisElem`: the `ℤ`-indexed basis
  `e_n = t^{n+1} d/dt` of `U_1` and its Lie bracket `[e_i, e_j] = (j - i) • e_{i+j}`.
* `lie_laurentWittBasisElem_eq_zero_of_modEq`, `lie_laurentWittBasisElem_of_not_modEq`,
  `lie_laurentWittBasisElem_eq_zero_iff`: parity rules for `[e_i, e_j]` in characteristic `2`.
* `laurentWittGrade`, `isInternal_laurentWittGrade`, `instGradedLieAlgebraLaurentWittGrade`,
  `finrank_laurentWittGrade`, `support_laurentWittGrade`: the internal `ℤ`-grading on `U_1`, its
  component rank, and its support.
* `PolyWitt`, `polyWittBasisElem`, `polyWittBasis`, `lie_polyWittBasisElem`,
  `lie_polyWittBasisElem_eq_zero_of_modEq`, `lie_polyWittBasisElem_of_not_modEq`,
  `lie_polyWittBasisElem_eq_zero_iff`: the polynomial Witt Lie algebra `W_1 = \mathrm{Der}_R(R[t])`,
  its `{n : ℤ // -1 ≤ n}`-indexed basis `e_n = t^{n+1} d/dt`, its Lie bracket formula, and its
  characteristic-`2` parity rules.
* `polyWittGrade`, `isInternal_polyWittGrade`, `instGradedLieAlgebraPolyWittGrade`,
  `finrank_polyWittGrade_of_ge`, `support_polyWittGrade`: the internal `ℤ`-grading on `W_1`, its
  vanishing below degree `-1`, component rank, and support.
* `polyToLaurentWitt`, `polyToLaurentWitt_injective`, `polyToLaurentWitt_polyWittBasisElem`,
  `map_polyWittGrade_of_ge`, `map_polyWittGrade_le`, `polyToLaurentWitt_mem_laurentWittGrade`: the
  canonical injective `ℤ`-graded Lie algebra embedding of `W_1` into `U_1`.

## Source correspondence

In Section 2:

* Lines 100–106 and `\eqref{multiwitt}` (`W_1 = \mathrm{Der}(K[t])`, basis `e_n = t^{n+1} d/dt`
  for `n ≥ -1`, Lie bracket `[e_i, e_j] = (j - i) e_{i+j}`, and `ℤ`-grading with `L_i = 0` for
  `i ≤ -2` and `L_i = \mathrm{span}(e_i)` for `i ≥ -1`): `PolyWitt`, `polyWittBasisElem`,
  `polyWittBasis`, `lie_polyWittBasisElem`, `lie_polyWittBasisElem_eq_zero_of_modEq`,
  `lie_polyWittBasisElem_of_not_modEq`, `lie_polyWittBasisElem_eq_zero_iff`, `polyWittGrade`,
  `polyWittGrade_eq_bot_of_le`, `finrank_polyWittGrade_of_ge`, `support_polyWittGrade`,
  `isInternal_polyWittGrade`, `instGradedLieAlgebraPolyWittGrade`, `polyToLaurentWitt`,
  `map_polyWittGrade_of_ge`, `map_polyWittGrade_le`, and `polyToLaurentWitt_mem_laurentWittGrade`.
* Lines 107–108 and `\eqref{multiwitt}` (`U_1 = \mathrm{Der}(K[t, t^{-1}])`, basis
  `e_n = t^{n+1} d/dt` for `n ∈ ℤ`, Lie bracket `[e_i, e_j] = (j - i) e_{i+j}`, `ℤ`-grading with
  `L_i = \mathrm{span}(e_i)`, and `\mathrm{supp}\, U_1 = ℤ`), together with the characteristic-`2`
  parity vanishing on `\eqref{Cbasis1}`: `LaurentWitt`, `laurentWittMk`, `laurentWitt_ext`,
  `laurentWittEquiv`, `laurentWittBasisElem`, `laurentWittBasis`, `lie_laurentWittBasisElem`,
  `lie_laurentWittBasisElem_eq_zero_of_modEq`, `lie_laurentWittBasisElem_of_not_modEq`,
  `lie_laurentWittBasisElem_eq_zero_iff`, `laurentWittGrade`, `isInternal_laurentWittGrade`,
  `instGradedLieAlgebraLaurentWittGrade`, `finrank_laurentWittGrade`, and
  `support_laurentWittGrade`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_15048

open Polynomial (toLaurent)
open scoped Polynomial LaurentPolynomial

/-! ### The Laurent Witt Lie algebra `U_1 = \mathrm{Der}_R(R[t, t^{-1}])` -/

section LaurentWitt

/-- The Laurent Witt Lie algebra `U_1 = \mathrm{Der}_R(R[T;T⁻¹])` of `R`-derivations of the Laurent
polynomial ring `R[T;T⁻¹]`. -/
abbrev LaurentWitt (R : Type*) [CommRing R] :=
  Derivation R (LaurentPolynomial R) (LaurentPolynomial R)

/-- Definitional unfolding of `LaurentWitt R` as `Derivation R R[T;T⁻¹] R[T;T⁻¹]`. -/
theorem laurentWitt_def (R : Type*) [CommRing R] :
    LaurentWitt R = Derivation R (LaurentPolynomial R) (LaurentPolynomial R) :=
  rfl

/-- The `R`-linear map sending a Laurent polynomial `g` to the derivation `g • d/dT` in
`LaurentWitt R`. -/
noncomputable def laurentWittMk (R : Type*) [CommRing R] :
    LaurentPolynomial R →ₗ[R] LaurentWitt R where
  toFun g := g • LaurentPolynomial.derivative' R
  map_add' g₁ g₂ := add_smul g₁ g₂ (LaurentPolynomial.derivative' R)
  map_smul' r g := smul_assoc r g (LaurentPolynomial.derivative' R)

/-- Definitional unfolding of `laurentWittMk R g` as `g • LaurentPolynomial.derivative' R`. -/
theorem laurentWittMk_def (R : Type*) [CommRing R] (g : LaurentPolynomial R) :
    laurentWittMk R g = g • LaurentPolynomial.derivative' R := by
  rw [laurentWittMk]
  rfl

/-- Evaluating `laurentWittMk R g` on a Laurent polynomial `f` multiplies `g` by the formal
derivative of `f`. -/
@[simp, grind =]
theorem laurentWittMk_apply {R : Type*} [CommRing R] (g f : LaurentPolynomial R) :
    laurentWittMk R g f = g * LaurentPolynomial.derivative f := by
  rw [laurentWittMk_def, smul_apply, LaurentPolynomial.derivative'_apply, smul_eq_mul]

/-- Evaluating `laurentWittMk R g` at the generator `T 1` recovers `g`. -/
@[grind =]
theorem laurentWittMk_T_one {R : Type*} [CommRing R] (g : LaurentPolynomial R) :
    laurentWittMk R g (LaurentPolynomial.T 1) = g := by
  simp

private lemma derivation_apply_T_nat {R : Type*} [CommRing R] (D : LaurentWitt R) (n : ℕ) :
    D (LaurentPolynomial.T (n : ℤ)) =
      (n : R) • (LaurentPolynomial.T (n - 1 : ℤ) * D (LaurentPolynomial.T 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [LaurentPolynomial.T_add, D.leibniz, ih, show (n : ℤ) + 1 - 1 = (n : ℤ) by omega]
    rcases n with _ | m
    · simp
    · push_cast
      rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by omega, smul_eq_mul (a := LaurentPolynomial.T _),
        smul_eq_mul (a := LaurentPolynomial.T _), mul_smul_comm, ← mul_assoc,
        ← LaurentPolynomial.T_add, add_comm (1 : ℤ), add_smul, add_smul, add_smul, one_smul]
      abel

private lemma derivation_apply_T {R : Type*} [CommRing R] (D : LaurentWitt R) (n : ℤ) :
    D (LaurentPolynomial.T n) =
      (n : R) • (LaurentPolynomial.T (n - 1) * D (LaurentPolynomial.T 1)) := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast]
    exact derivation_apply_T_nat D k
  · have hmul : (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) * LaurentPolynomial.T (k : ℤ) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have hleib := congrArg D hmul
    rw [D.map_one_eq_zero, D.leibniz, derivation_apply_T_nat D k] at hleib
    simp only [smul_eq_mul] at hleib
    have hmulT := congrArg (LaurentPolynomial.T (-(k : ℤ)) * ·) hleib
    simp only [mul_zero, mul_add] at hmulT
    have h1 :
        LaurentPolynomial.T (-(k : ℤ)) *
            (LaurentPolynomial.T (-(k : ℤ)) *
              ((k : R) • (LaurentPolynomial.T ((k : ℤ) - 1) * D (LaurentPolynomial.T 1)))) =
          (k : R) • (LaurentPolynomial.T (-(k : ℤ) - 1) * D (LaurentPolynomial.T 1)) := by
      rw [mul_smul_comm, mul_smul_comm]
      congr 1
      calc
        LaurentPolynomial.T (-(k : ℤ)) *
            (LaurentPolynomial.T (-(k : ℤ)) *
              (LaurentPolynomial.T ((k : ℤ) - 1) * D (LaurentPolynomial.T 1)))
          = (LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-(k : ℤ)) *
              LaurentPolynomial.T ((k : ℤ) - 1)) * D (LaurentPolynomial.T 1) := by ring
        _ = LaurentPolynomial.T (-(k : ℤ) - 1) * D (LaurentPolynomial.T 1) := by
          rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
          congr 2
          omega
    have h2 :
        LaurentPolynomial.T (-(k : ℤ)) *
            (LaurentPolynomial.T (k : ℤ) * D (LaurentPolynomial.T (-(k : ℤ)))) =
          D (LaurentPolynomial.T (-(k : ℤ))) := by
      rw [← mul_assoc, hmul, one_mul]
    rw [h1, h2] at hmulT
    have hneg := eq_neg_of_add_eq_zero_right hmulT
    rw [hneg, Int.cast_neg, Int.cast_natCast, neg_smul]

/-- An `R`-derivation of `R[T;T⁻¹]` is uniquely determined by its value on `T 1`. -/
theorem laurentWitt_ext {R : Type*} [CommRing R] {D₁ D₂ : LaurentWitt R}
    (h : D₁ (LaurentPolynomial.T 1) = D₂ (LaurentPolynomial.T 1)) : D₁ = D₂ := by
  ext f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, D₁.map_smul, D₂.map_smul,
      derivation_apply_T D₁ n, derivation_apply_T D₂ n, h]

/-- The `R`-linear equivalence `R[T;T⁻¹] ≃ₗ[R] LaurentWitt R` identifying `g` with `g • d/dT` and
recovering `g` by evaluation at `T 1`. -/
noncomputable def laurentWittEquiv (R : Type*) [CommRing R] :
    LaurentPolynomial R ≃ₗ[R] LaurentWitt R :=
  LinearEquiv.ofLinearMap (laurentWittMk R)
    { toFun := fun D ↦ D (LaurentPolynomial.T 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (LinearMap.ext fun D ↦ laurentWitt_ext (laurentWittMk_T_one (D (LaurentPolynomial.T 1))))
    (LinearMap.ext laurentWittMk_T_one)

/-- Definitional unfolding of the forward map of `laurentWittEquiv R` as `laurentWittMk R`. -/
theorem laurentWittEquiv_def (R : Type*) [CommRing R] :
    (laurentWittEquiv R).toLinearMap = laurentWittMk R := by
  rw [laurentWittEquiv]
  rfl

/-- Evaluating `laurentWittEquiv R` agrees with `laurentWittMk R`. -/
@[simp, grind =]
theorem laurentWittEquiv_apply {R : Type*} [CommRing R] (g : LaurentPolynomial R) :
    laurentWittEquiv R g = laurentWittMk R g := by
  rw [laurentWittEquiv]
  rfl

/-- The inverse of `laurentWittEquiv R` evaluates a derivation `D` at `T 1`. -/
@[simp, grind =]
theorem laurentWittEquiv_symm_apply {R : Type*} [CommRing R] (D : LaurentWitt R) :
    (laurentWittEquiv R).symm D = D (LaurentPolynomial.T 1) := by
  rw [laurentWittEquiv]
  rfl

/-- The `n`-th standard basis derivation `e_n = T^{n+1} d/dT` of `LaurentWitt R` (`n : ℤ`). -/
noncomputable def laurentWittBasisElem (R : Type*) [CommRing R] (n : ℤ) : LaurentWitt R :=
  laurentWittMk R (LaurentPolynomial.T (n + 1))

/-- Definitional unfolding of `laurentWittBasisElem R n` as `laurentWittMk R (T (n + 1))`. -/
theorem laurentWittBasisElem_def (R : Type*) [CommRing R] (n : ℤ) :
    laurentWittBasisElem R n = laurentWittMk R (LaurentPolynomial.T (n + 1)) := by
  rw [laurentWittBasisElem]

/-- Action of `laurentWittBasisElem R n` on the Laurent monomial `T m`. -/
@[simp, grind =]
theorem laurentWittBasisElem_apply_T {R : Type*} [CommRing R] (n m : ℤ) :
    laurentWittBasisElem R n (LaurentPolynomial.T m) =
      (m : R) • LaurentPolynomial.T (n + m) := by
  rw [laurentWittBasisElem_def, laurentWittMk_apply, LaurentPolynomial.derivative_T]
  have hcast : ((m : R[T;T⁻¹]) : R[T;T⁻¹]) = LaurentPolynomial.C (m : R) := by
    rw [LaurentPolynomial.C_eq_algebraMap, map_intCast]
  rw [hcast, LaurentPolynomial.smul_eq_C_mul]
  calc
    LaurentPolynomial.T (n + 1) * (LaurentPolynomial.C (m : R) * LaurentPolynomial.T (m - 1))
      = LaurentPolynomial.C (m : R) * (LaurentPolynomial.T (n + 1) * LaurentPolynomial.T (m - 1)) :=
        by ring
    _ = LaurentPolynomial.C (m : R) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.T_add]
        congr 2
        omega

/-- Over a nontrivial commutative ring, each basis derivation `e_n` of `LaurentWitt R` is
nonzero. -/
theorem laurentWittBasisElem_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (n : ℤ) :
    laurentWittBasisElem R n ≠ 0 := by
  intro h
  have h1 := congrArg (fun D : LaurentWitt R ↦ (D (LaurentPolynomial.T 1)).coeff (n + 1)) h
  simp [laurentWittBasisElem_apply_T] at h1

/-- The `ℤ`-indexed `R`-basis `(e_n)_{n ∈ ℤ}` of `LaurentWitt R`, where `e_n = T^{n+1} d/dT`. -/
noncomputable def laurentWittBasis (R : Type*) [CommRing R] :
    Module.Basis ℤ R (LaurentWitt R) :=
  ((AddMonoidAlgebra.basis ℤ R).reindex (Equiv.addRight (1 : ℤ)).symm).map (laurentWittEquiv R)

/-- Characterization of `laurentWittBasis R` on indices via `laurentWittBasisElem R`. -/
theorem laurentWittBasis_def (R : Type*) [CommRing R] :
    ⇑(laurentWittBasis R) = laurentWittBasisElem R := by
  ext n
  rw [laurentWittBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, AddMonoidAlgebra.basis_apply, laurentWittEquiv_apply,
    laurentWittBasisElem_def]
  rfl

/-- The `n`-th vector of `laurentWittBasis R` is `laurentWittBasisElem R n`. -/
@[simp, grind =]
theorem laurentWittBasis_apply {R : Type*} [CommRing R] (n : ℤ) :
    laurentWittBasis R n = laurentWittBasisElem R n :=
  congrFun (laurentWittBasis_def R) n

/-- Multiplication law in `LaurentWitt R`: `[e_i, e_j] = (j - i) • e_{i+j}` for all `i, j : ℤ`. -/
@[simp, grind =]
theorem lie_laurentWittBasisElem {R : Type*} [CommRing R] (i j : ℤ) :
    ⁅laurentWittBasisElem R i, laurentWittBasisElem R j⁆ =
      (j - i) • laurentWittBasisElem R (i + j) := by
  apply laurentWitt_ext
  rw [Derivation.commutator_apply]
  have hi1 := laurentWittBasisElem_apply_T (R := R) i 1
  have hj1 := laurentWittBasisElem_apply_T (R := R) j 1
  simp only [Int.cast_one, one_smul] at hi1 hj1
  rw [hj1, hi1, laurentWittBasisElem_apply_T, laurentWittBasisElem_apply_T, smul_apply,
    laurentWittBasisElem_apply_T]
  simp only [Int.cast_add, Int.cast_one, one_smul]
  rw [show i + (j + 1) = i + j + 1 by omega, show j + (i + 1) = i + j + 1 by omega,
    ← Int.cast_smul_eq_zsmul R, ← sub_smul]
  congr 1
  push_cast
  ring

/-- Over a commutative ring of characteristic `2`, `[e_i, e_j] = 0` whenever `i ≡ j [ZMOD 2]`. -/
theorem lie_laurentWittBasisElem_eq_zero_of_modEq {R : Type*} [CommRing R] [CharP R 2] {i j : ℤ}
    (h : i ≡ j [ZMOD 2]) :
    ⁅laurentWittBasisElem R i, laurentWittBasisElem R j⁆ = 0 := by
  rw [lie_laurentWittBasisElem, ← Int.cast_smul_eq_zsmul R]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hcast : ((j - i : ℤ) : R) = 0 := by
    rw [hk, Int.cast_mul, Int.cast_two, CharTwo.two_eq_zero, zero_mul]
  rw [hcast, zero_smul]

/-- Over a commutative ring of characteristic `2`, `[e_i, e_j] = e_{i+j}` whenever
`¬ i ≡ j [ZMOD 2]`. -/
theorem lie_laurentWittBasisElem_of_not_modEq {R : Type*} [CommRing R] [CharP R 2] {i j : ℤ}
    (h : ¬ i ≡ j [ZMOD 2]) :
    ⁅laurentWittBasisElem R i, laurentWittBasisElem R j⁆ = laurentWittBasisElem R (i + j) := by
  rw [lie_laurentWittBasisElem, ← Int.cast_smul_eq_zsmul R]
  have hne : ¬ Even (j - i) := by
    rw [even_iff_two_dvd, ← Int.modEq_iff_dvd]
    exact h
  have hcast : ((j - i : ℤ) : R) = 1 := by
    rw [CharTwo.intCast_eq_ite, ite_eq_right hne]
  rw [hcast, one_smul]

/-- Over a nontrivial commutative ring of characteristic `2`, `[e_i, e_j] = 0` if and only if `i`
and `j` have the same parity. -/
theorem lie_laurentWittBasisElem_eq_zero_iff {R : Type*} [CommRing R] [Nontrivial R] [CharP R 2]
    (i j : ℤ) :
    ⁅laurentWittBasisElem R i, laurentWittBasisElem R j⁆ = 0 ↔ i ≡ j [ZMOD 2] := by
  refine ⟨fun h ↦ ?_, lie_laurentWittBasisElem_eq_zero_of_modEq⟩
  by_contra hnot
  rw [lie_laurentWittBasisElem_of_not_modEq hnot] at h
  exact laurentWittBasisElem_ne_zero (i + j) h

/-- The degree-`i` homogeneous component `R ∙ e_i` of `LaurentWitt R`. -/
noncomputable def laurentWittGrade (R : Type*) [CommRing R] (i : ℤ) :
    Submodule R (LaurentWitt R) :=
  R ∙ laurentWittBasisElem R i

/-- Definitional unfolding of `laurentWittGrade R i` as `R ∙ laurentWittBasisElem R i`. -/
theorem laurentWittGrade_def (R : Type*) [CommRing R] (i : ℤ) :
    laurentWittGrade R i = R ∙ laurentWittBasisElem R i := by
  rw [laurentWittGrade]

/-- Membership in `laurentWittGrade R i` is scalar multiples of `laurentWittBasisElem R i`. -/
@[simp, grind =]
theorem mem_laurentWittGrade_iff {R : Type*} [CommRing R] {i : ℤ} {x : LaurentWitt R} :
    x ∈ laurentWittGrade R i ↔ ∃ c : R, c • laurentWittBasisElem R i = x := by
  rw [laurentWittGrade_def, Submodule.mem_span_singleton]

/-- The basis derivation `e_i` belongs to `laurentWittGrade R i`. -/
theorem laurentWittBasisElem_mem_laurentWittGrade {R : Type*} [CommRing R] (i : ℤ) :
    laurentWittBasisElem R i ∈ laurentWittGrade R i :=
  mem_laurentWittGrade_iff.mpr ⟨1, one_smul R _⟩

/-- The `ℤ`-indexed family `laurentWittGrade R` forms an internal direct sum decomposition of
`LaurentWitt R`. -/
theorem isInternal_laurentWittGrade {R : Type*} [CommRing R] :
    DirectSum.IsInternal (laurentWittGrade R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hb : laurentWittGrade R = fun i : ℤ ↦ R ∙ laurentWittBasis R i := by
    ext i x
    simp [laurentWittGrade_def]
  rw [hb]
  refine ⟨(laurentWittBasis R).linearIndependent.iSupIndep_span_singleton, ?_⟩
  rw [Submodule.iSup_span, Set.iUnion_singleton_eq_range, (laurentWittBasis R).span_eq]

/-- Internal `ℤ`-graded Lie algebra instance on `LaurentWitt R` via `laurentWittGrade R`. -/
noncomputable scoped instance instGradedLieAlgebraLaurentWittGrade {R : Type*} [CommRing R] :
    GradedLieAlgebra (laurentWittGrade R) :=
  { (isInternal_laurentWittGrade (R := R)).chooseDecomposition with
    bracket_mem := by
      intro i j gi hj hgi hhj
      obtain ⟨c, rfl⟩ := mem_laurentWittGrade_iff.mp hgi
      obtain ⟨d, rfl⟩ := mem_laurentWittGrade_iff.mp hhj
      rw [smul_lie, lie_smul, lie_laurentWittBasisElem, vadd_eq_add, mem_laurentWittGrade_iff]
      exact ⟨c * d * ((j - i : ℤ) : R), by
        rw [← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, mul_assoc]⟩ }

/-- Over a commutative ring satisfying `StrongRankCondition`, every homogeneous component
`laurentWittGrade R i` has `finrank` equal to `1`. -/
theorem finrank_laurentWittGrade {R : Type*} [CommRing R] [StrongRankCondition R] (i : ℤ) :
    Module.finrank R (laurentWittGrade R i) = 1 := by
  have hli := (laurentWittBasis R).linearIndependent
  refine Module.finrank_of_bijective_toSpanSingleton (x := ⟨laurentWittBasisElem R i,
    laurentWittBasisElem_mem_laurentWittGrade i⟩) ⟨fun a b hab ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hab' : a • laurentWittBasis R i = b • laurentWittBasis R i := by
      simpa [laurentWittBasis_apply] using congrArg Subtype.val hab
    have hsingle : Finsupp.single i a = Finsupp.single i b :=
      hli (by simpa [Finsupp.linearCombination_single] using hab')
    simpa using congrArg (fun g : ℤ →₀ R ↦ g i) hsingle
  · obtain ⟨c, rfl⟩ := mem_laurentWittGrade_iff.mp hy
    exact ⟨c, rfl⟩

/-- Over a nontrivial commutative ring, `laurentWittGrade R` has full support `Set.univ` in `ℤ`. -/
theorem support_laurentWittGrade {R : Type*} [CommRing R] [Nontrivial R] :
    {i : ℤ | laurentWittGrade R i ≠ ⊥} = Set.univ := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ne_eq]
  intro hbot
  have hmem : laurentWittBasisElem R i ∈ (⊥ : Submodule R (LaurentWitt R)) :=
    hbot ▸ laurentWittBasisElem_mem_laurentWittGrade i
  exact laurentWittBasisElem_ne_zero (R := R) i ((Submodule.mem_bot R).mp hmem)

end LaurentWitt

/-! ### The polynomial Witt Lie algebra `W_1 = \mathrm{Der}_R(R[t])` and embedding into `U_1` -/

section PolyWitt

/-- The polynomial Witt Lie algebra `W_1 = \mathrm{Der}_R(R[X])` of `R`-derivations of the
polynomial ring `R[X]`. -/
abbrev PolyWitt (R : Type*) [CommRing R] :=
  Derivation R (Polynomial R) (Polynomial R)

/-- Definitional unfolding of `PolyWitt R` as `Derivation R R[X] R[X]`. -/
theorem polyWitt_def (R : Type*) [CommRing R] :
    PolyWitt R = Derivation R (Polynomial R) (Polynomial R) :=
  rfl

/-- The `n`-th homogeneous generator `e_n = X^{n+1} d/dX` of `PolyWitt R` for `-1 ≤ n`, extended by
`0` for `n < -1`. -/
noncomputable def polyWittBasisElem (R : Type*) [CommRing R] (n : ℤ) : PolyWitt R :=
  if -1 ≤ n then Polynomial.mkDerivation R (Polynomial.X ^ (n + 1).toNat) else 0

/-- Definitional unfolding of `polyWittBasisElem R n`. -/
theorem polyWittBasisElem_def (R : Type*) [CommRing R] (n : ℤ) :
    polyWittBasisElem R n =
      if -1 ≤ n then Polynomial.mkDerivation R (Polynomial.X ^ (n + 1).toNat) else 0 := by
  rw [polyWittBasisElem]

/-- Explicit formula for `polyWittBasisElem R n` when `-1 ≤ n`. -/
theorem polyWittBasisElem_of_ge {R : Type*} [CommRing R] {n : ℤ} (hn : -1 ≤ n) :
    polyWittBasisElem R n = Polynomial.mkDerivation R (Polynomial.X ^ (n + 1).toNat) := by
  rw [polyWittBasisElem_def, ite_eq_left hn]

/-- Below degree `-1`, `polyWittBasisElem R n` vanishes. -/
@[simp, grind =]
theorem polyWittBasisElem_of_lt {R : Type*} [CommRing R] {n : ℤ} (hn : n < -1) :
    polyWittBasisElem R n = 0 := by
  rw [polyWittBasisElem_def, ite_eq_right (not_le.mpr hn)]

/-- Evaluating `polyWittBasisElem R n` at `X` for `-1 ≤ n` yields `X ^ (n + 1).toNat`. -/
@[simp, grind =]
theorem polyWittBasisElem_apply_X_of_ge {R : Type*} [CommRing R] {n : ℤ} (hn : -1 ≤ n) :
    polyWittBasisElem R n Polynomial.X = Polynomial.X ^ (n + 1).toNat := by
  rw [polyWittBasisElem_of_ge hn, Polynomial.mkDerivation_X]

/-- Over a nontrivial commutative ring, `polyWittBasisElem R n` is nonzero for every `-1 ≤ n`. -/
theorem polyWittBasisElem_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℤ}
    (hn : -1 ≤ n) : polyWittBasisElem R n ≠ 0 := by
  intro h
  have hX := congrArg (fun D : PolyWitt R ↦ (D Polynomial.X).coeff (n + 1).toNat) h
  simp [polyWittBasisElem_apply_X_of_ge hn] at hX

private def intGeNegOneEquivNat : {n : ℤ // -1 ≤ n} ≃ ℕ where
  toFun n := (n.1 + 1).toNat
  invFun k := ⟨(k : ℤ) - 1, by omega⟩
  left_inv n := Subtype.ext (by
    dsimp only
    have hn := n.2
    omega)
  right_inv k := by
    dsimp only
    omega

/-- The `{n : ℤ // -1 ≤ n}`-indexed `R`-basis `(e_n)_{n ≥ -1}` of `PolyWitt R`, where
`e_n = X^{n+1} d/dX`. -/
noncomputable def polyWittBasis (R : Type*) [CommRing R] :
    Module.Basis {n : ℤ // -1 ≤ n} R (PolyWitt R) :=
  ((Polynomial.basisMonomials R).reindex intGeNegOneEquivNat.symm).map
    (Polynomial.mkDerivationEquiv R)

/-- Characterization of `polyWittBasis R` on indices `{n : ℤ // -1 ≤ n}` via
`polyWittBasisElem R`. -/
theorem polyWittBasis_def (R : Type*) [CommRing R] :
    ⇑(polyWittBasis R) = fun n : {n : ℤ // -1 ≤ n} ↦ polyWittBasisElem R n.1 := by
  ext n : 1
  rw [polyWittBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
    Polynomial.coe_basisMonomials, Polynomial.mkDerivationEquiv_apply,
    polyWittBasisElem_of_ge n.2]
  congr 1
  simp [intGeNegOneEquivNat, Polynomial.monomial_one_right_eq_X_pow]

/-- The `n`-th vector of `polyWittBasis R` is `polyWittBasisElem R n.1`. -/
@[simp, grind =]
theorem polyWittBasis_apply {R : Type*} [CommRing R] (n : {n : ℤ // -1 ≤ n}) :
    polyWittBasis R n = polyWittBasisElem R n.1 :=
  congrFun (polyWittBasis_def R) n

/-- Canonical `R`-Lie algebra homomorphism `polyToLaurentWitt R : PolyWitt R →ₗ⁅R⁆ LaurentWitt R`
extending a polynomial derivation `D` to `toLaurent (D X) • d/dT` on `R[T;T⁻¹]`. -/
noncomputable def polyToLaurentWitt (R : Type*) [CommRing R] :
    PolyWitt R →ₗ⁅R⁆ LaurentWitt R where
  toLinearMap :=
    (laurentWittMk R).comp
      (Polynomial.toLaurentAlg.toLinearMap.comp (Polynomial.mkDerivationEquiv R).symm.toLinearMap)
  map_lie' {D₁ D₂} := by
    have hcompat : ∀ (D : PolyWitt R) (p : Polynomial R),
        laurentWittMk R (toLaurent (D Polynomial.X)) (toLaurent p) = toLaurent (D p) := by
      intro D p
      conv_rhs => rw [← (Polynomial.mkDerivationEquiv R).apply_symm_apply D]
      simp only [Polynomial.mkDerivationEquiv_apply, Polynomial.mkDerivationEquiv_symm_apply,
        Polynomial.mkDerivation_apply, smul_eq_mul]
      rw [laurentWittMk_apply, LaurentPolynomial.derivative_toLaurent, map_mul, mul_comm]
    apply laurentWitt_ext
    change laurentWittMk R (toLaurent (⁅D₁, D₂⁆ Polynomial.X)) (LaurentPolynomial.T 1) =
      laurentWittMk R (toLaurent (D₁ Polynomial.X))
          (laurentWittMk R (toLaurent (D₂ Polynomial.X)) (LaurentPolynomial.T 1)) -
        laurentWittMk R (toLaurent (D₂ Polynomial.X))
          (laurentWittMk R (toLaurent (D₁ Polynomial.X)) (LaurentPolynomial.T 1))
    rw [laurentWittMk_T_one, laurentWittMk_T_one, laurentWittMk_T_one, Derivation.commutator_apply,
      hcompat D₁ (D₂ Polynomial.X), hcompat D₂ (D₁ Polynomial.X), map_sub]

/-- Definitional unfolding of `polyToLaurentWitt R` on a polynomial derivation `D`. -/
theorem polyToLaurentWitt_def (R : Type*) [CommRing R] (D : PolyWitt R) :
    polyToLaurentWitt R D = laurentWittMk R (toLaurent (D Polynomial.X)) := by
  rw [polyToLaurentWitt]
  rfl

/-- Evaluating `polyToLaurentWitt R D` at `T 1` yields `toLaurent (D X)`. -/
@[simp, grind =]
theorem polyToLaurentWitt_apply_T_one {R : Type*} [CommRing R] (D : PolyWitt R) :
    polyToLaurentWitt R D (LaurentPolynomial.T 1) = toLaurent (D Polynomial.X) := by
  rw [polyToLaurentWitt_def, laurentWittMk_T_one]

/-- The canonical Lie algebra homomorphism `polyToLaurentWitt R` is injective. -/
theorem polyToLaurentWitt_injective {R : Type*} [CommRing R] :
    Function.Injective (polyToLaurentWitt R) := by
  intro D₁ D₂ h
  apply Polynomial.derivation_ext
  apply Polynomial.toLaurent_injective
  have hT := congrArg (fun D : LaurentWitt R ↦ D (LaurentPolynomial.T 1)) h
  simpa only [polyToLaurentWitt_apply_T_one] using hT

/-- Action of `polyToLaurentWitt R` on `polyWittBasisElem R n` for arbitrary `n : ℤ`. -/
@[simp, grind =]
theorem polyToLaurentWitt_polyWittBasisElem {R : Type*} [CommRing R] (n : ℤ) :
    polyToLaurentWitt R (polyWittBasisElem R n) =
      if -1 ≤ n then laurentWittBasisElem R n else 0 := by
  split_ifs with hn
  · apply laurentWitt_ext
    rw [polyToLaurentWitt_apply_T_one, polyWittBasisElem_apply_X_of_ge hn,
      Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg (by omega), laurentWittBasisElem_def,
      laurentWittMk_T_one]
  · rw [polyWittBasisElem_of_lt (not_le.mp hn), map_zero]

/-- On degrees `n ≥ -1`, `polyToLaurentWitt R` sends `polyWittBasisElem R n` to
`laurentWittBasisElem R n`. -/
theorem polyToLaurentWitt_polyWittBasisElem_of_ge {R : Type*} [CommRing R] {n : ℤ}
    (hn : -1 ≤ n) :
    polyToLaurentWitt R (polyWittBasisElem R n) = laurentWittBasisElem R n := by
  rw [polyToLaurentWitt_polyWittBasisElem, ite_eq_left hn]

/-- Multiplication law in `PolyWitt R`: `[e_i, e_j] = (j - i) • e_{i+j}` for all `i, j ≥ -1`. -/
theorem lie_polyWittBasisElem {R : Type*} [CommRing R] {i j : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j) :
    ⁅polyWittBasisElem R i, polyWittBasisElem R j⁆ =
      (j - i) • polyWittBasisElem R (i + j) := by
  apply polyToLaurentWitt_injective (R := R)
  rw [LieHom.map_lie, map_zsmul, polyToLaurentWitt_polyWittBasisElem_of_ge hi,
    polyToLaurentWitt_polyWittBasisElem_of_ge hj, lie_laurentWittBasisElem,
    polyToLaurentWitt_polyWittBasisElem]
  split_ifs with hij
  · rfl
  · have hi_eq : i = -1 := by omega
    have hj_eq : j = -1 := by omega
    subst hi_eq hj_eq
    simp

/-- Over a commutative ring of characteristic `2`, `[e_i, e_j] = 0` in `PolyWitt R` whenever
`i ≡ j [ZMOD 2]`. -/
theorem lie_polyWittBasisElem_eq_zero_of_modEq {R : Type*} [CommRing R] [CharP R 2] {i j : ℤ}
    (h : i ≡ j [ZMOD 2]) :
    ⁅polyWittBasisElem R i, polyWittBasisElem R j⁆ = 0 := by
  apply polyToLaurentWitt_injective (R := R)
  rw [LieHom.map_lie, map_zero, polyToLaurentWitt_polyWittBasisElem,
    polyToLaurentWitt_polyWittBasisElem]
  split_ifs
  · exact lie_laurentWittBasisElem_eq_zero_of_modEq h
  · exact lie_zero _
  · exact zero_lie _
  · exact zero_lie _

/-- Over a commutative ring of characteristic `2`, `[e_i, e_j] = e_{i+j}` in `PolyWitt R` for
`i, j ≥ -1` with `¬ i ≡ j [ZMOD 2]`. -/
theorem lie_polyWittBasisElem_of_not_modEq {R : Type*} [CommRing R] [CharP R 2] {i j : ℤ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (h : ¬ i ≡ j [ZMOD 2]) :
    ⁅polyWittBasisElem R i, polyWittBasisElem R j⁆ = polyWittBasisElem R (i + j) := by
  have hij : -1 ≤ i + j := by
    have hne : i ≠ j := fun heq ↦ h (heq ▸ Int.ModEq.rfl)
    omega
  apply polyToLaurentWitt_injective (R := R)
  rw [LieHom.map_lie, polyToLaurentWitt_polyWittBasisElem_of_ge hi,
    polyToLaurentWitt_polyWittBasisElem_of_ge hj, polyToLaurentWitt_polyWittBasisElem_of_ge hij,
    lie_laurentWittBasisElem_of_not_modEq h]

/-- Over a nontrivial commutative ring of characteristic `2`, for `i, j ≥ -1`, `[e_i, e_j] = 0` in
`PolyWitt R` if and only if `i ≡ j [ZMOD 2]`. -/
theorem lie_polyWittBasisElem_eq_zero_iff {R : Type*} [CommRing R] [Nontrivial R] [CharP R 2]
    {i j : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j) :
    ⁅polyWittBasisElem R i, polyWittBasisElem R j⁆ = 0 ↔ i ≡ j [ZMOD 2] := by
  refine ⟨fun h ↦ ?_, lie_polyWittBasisElem_eq_zero_of_modEq⟩
  by_contra hnot
  have hij : -1 ≤ i + j := by
    have hne : i ≠ j := fun heq ↦ hnot (heq ▸ Int.ModEq.rfl)
    omega
  rw [lie_polyWittBasisElem_of_not_modEq hi hj hnot] at h
  exact polyWittBasisElem_ne_zero hij h

/-- The degree-`i` homogeneous component `R ∙ e_i` of `PolyWitt R`. -/
noncomputable def polyWittGrade (R : Type*) [CommRing R] (i : ℤ) :
    Submodule R (PolyWitt R) :=
  R ∙ polyWittBasisElem R i

/-- Definitional unfolding of `polyWittGrade R i` as `R ∙ polyWittBasisElem R i`. -/
theorem polyWittGrade_def (R : Type*) [CommRing R] (i : ℤ) :
    polyWittGrade R i = R ∙ polyWittBasisElem R i := by
  rw [polyWittGrade]

/-- Membership in `polyWittGrade R i` is scalar multiples of `polyWittBasisElem R i`. -/
@[simp, grind =]
theorem mem_polyWittGrade_iff {R : Type*} [CommRing R] {i : ℤ} {x : PolyWitt R} :
    x ∈ polyWittGrade R i ↔ ∃ c : R, c • polyWittBasisElem R i = x := by
  rw [polyWittGrade_def, Submodule.mem_span_singleton]

/-- The generator `polyWittBasisElem R i` belongs to `polyWittGrade R i`. -/
theorem polyWittBasisElem_mem_polyWittGrade {R : Type*} [CommRing R] (i : ℤ) :
    polyWittBasisElem R i ∈ polyWittGrade R i :=
  mem_polyWittGrade_iff.mpr ⟨1, one_smul R _⟩

/-- Every homogeneous component `polyWittGrade R i` of degree `i ≤ -2` is trivial. -/
theorem polyWittGrade_eq_bot_of_le {R : Type*} [CommRing R] {i : ℤ} (hi : i ≤ -2) :
    polyWittGrade R i = ⊥ := by
  rw [polyWittGrade_def, polyWittBasisElem_of_lt (by omega : i < -1), Submodule.span_zero_singleton]

/-- Over a commutative ring satisfying `StrongRankCondition`, every homogeneous component
`polyWittGrade R i` with `-1 ≤ i` has `finrank` equal to `1`. -/
theorem finrank_polyWittGrade_of_ge {R : Type*} [CommRing R] [StrongRankCondition R] {i : ℤ}
    (hi : -1 ≤ i) : Module.finrank R (polyWittGrade R i) = 1 := by
  have hli := (polyWittBasis R).linearIndependent
  let idx : {n : ℤ // -1 ≤ n} := ⟨i, hi⟩
  refine Module.finrank_of_bijective_toSpanSingleton (x := ⟨polyWittBasisElem R i,
    polyWittBasisElem_mem_polyWittGrade i⟩) ⟨fun a b hab ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hab' : a • polyWittBasis R idx = b • polyWittBasis R idx := by
      simpa [idx, polyWittBasis_apply] using congrArg Subtype.val hab
    have hsingle : Finsupp.single idx a = Finsupp.single idx b :=
      hli (by simpa [Finsupp.linearCombination_single] using hab')
    simpa using congrArg (fun g : {n : ℤ // -1 ≤ n} →₀ R ↦ g idx) hsingle
  · obtain ⟨c, rfl⟩ := mem_polyWittGrade_iff.mp hy
    exact ⟨c, rfl⟩

/-- Over a nontrivial commutative ring, the support `{i : ℤ | polyWittGrade R i ≠ ⊥}` of
`PolyWitt R` is `{i : ℤ | -1 ≤ i}`. -/
theorem support_polyWittGrade {R : Type*} [CommRing R] [Nontrivial R] :
    {i : ℤ | polyWittGrade R i ≠ ⊥} = {i : ℤ | -1 ≤ i} := by
  ext i
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun hi hbot ↦ ?_⟩
  · by_contra hlt
    exact h (polyWittGrade_eq_bot_of_le (by omega))
  · have hmem : polyWittBasisElem R i ∈ (⊥ : Submodule R (PolyWitt R)) :=
      hbot ▸ polyWittBasisElem_mem_polyWittGrade i
    exact polyWittBasisElem_ne_zero (R := R) hi ((Submodule.mem_bot R).mp hmem)

/-- The `ℤ`-indexed family `polyWittGrade R` forms an internal direct sum decomposition of
`PolyWitt R`. -/
theorem isInternal_polyWittGrade {R : Type*} [CommRing R] :
    DirectSum.IsInternal (polyWittGrade R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hsub_indep : iSupIndep (fun n : {n : ℤ // -1 ≤ n} ↦ polyWittGrade R n.1) := by
    have hb : (fun n : {n : ℤ // -1 ≤ n} ↦ polyWittGrade R n.1) =
        fun n : {n : ℤ // -1 ≤ n} ↦ R ∙ polyWittBasis R n := by
      ext n x
      simp [polyWittGrade_def]
    rw [hb]
    exact (polyWittBasis R).linearIndependent.iSupIndep_span_singleton
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : -1 ≤ i
    · rw [disjoint_iff_inf_le]
      rintro x ⟨hxi, hxs⟩
      have hle :
          (⨆ (j : ℤ) (_ : j ≠ i), polyWittGrade R j) ≤
            ⨆ (n : {n : ℤ // -1 ≤ n}) (_ : n ≠ ⟨i, hi⟩), polyWittGrade R n.1 := by
        refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
        by_cases hj : -1 ≤ j
        · exact le_iSup₂_of_le ⟨j, hj⟩ (fun hEq ↦ hji (congrArg Subtype.val hEq)) le_rfl
        · rw [polyWittGrade_eq_bot_of_le (by omega)]
          exact bot_le
      exact disjoint_iff_inf_le.mp (hsub_indep ⟨i, hi⟩) ⟨hxi, hle hxs⟩
    · rw [polyWittGrade_eq_bot_of_le (by omega)]
      exact disjoint_bot_left
  · rw [eq_top_iff, ← (polyWittBasis R).span_eq, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [polyWittBasis_apply]
    exact Submodule.mem_iSup_of_mem n.1 (polyWittBasisElem_mem_polyWittGrade n.1)

/-- Internal `ℤ`-graded Lie algebra instance on `PolyWitt R` via `polyWittGrade R`. -/
noncomputable scoped instance instGradedLieAlgebraPolyWittGrade {R : Type*} [CommRing R] :
    GradedLieAlgebra (polyWittGrade R) :=
  { (isInternal_polyWittGrade (R := R)).chooseDecomposition with
    bracket_mem := by
      intro i j gi hj hgi hhj
      obtain ⟨c, rfl⟩ := mem_polyWittGrade_iff.mp hgi
      obtain ⟨d, rfl⟩ := mem_polyWittGrade_iff.mp hhj
      rw [vadd_eq_add]
      by_cases hi : -1 ≤ i
      · by_cases hj : -1 ≤ j
        · rw [smul_lie, lie_smul, lie_polyWittBasisElem hi hj, mem_polyWittGrade_iff]
          exact ⟨c * d * ((j - i : ℤ) : R), by
            rw [← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, mul_assoc]⟩
        · rw [polyWittBasisElem_of_lt (not_le.mp hj), smul_zero, lie_zero]
          exact Submodule.zero_mem _
      · rw [polyWittBasisElem_of_lt (not_le.mp hi), smul_zero, zero_lie]
        exact Submodule.zero_mem _ }

/-- For every `n ≥ -1`, `polyToLaurentWitt R` maps `polyWittGrade R n` onto
`laurentWittGrade R n`. -/
theorem map_polyWittGrade_of_ge {R : Type*} [CommRing R] {n : ℤ} (hn : -1 ≤ n) :
    (polyWittGrade R n).map (polyToLaurentWitt R).toLinearMap = laurentWittGrade R n := by
  rw [polyWittGrade_def, laurentWittGrade_def, Submodule.map_span, Set.image_singleton,
    LieHom.coe_toLinearMap, polyToLaurentWitt_polyWittBasisElem_of_ge hn]

/-- For every `n < -1`, `polyToLaurentWitt R` maps `polyWittGrade R n` to `⊥`. -/
@[simp, grind =]
theorem map_polyWittGrade_of_lt {R : Type*} [CommRing R] {n : ℤ} (hn : n < -1) :
    (polyWittGrade R n).map (polyToLaurentWitt R).toLinearMap = ⊥ := by
  rw [polyWittGrade_eq_bot_of_le (by omega), Submodule.map_bot]

/-- The Lie algebra homomorphism `polyToLaurentWitt R` preserves homogeneous degrees for every
`n : ℤ`. -/
theorem map_polyWittGrade_le {R : Type*} [CommRing R] (n : ℤ) :
    (polyWittGrade R n).map (polyToLaurentWitt R).toLinearMap ≤ laurentWittGrade R n := by
  by_cases hn : -1 ≤ n
  · exact (map_polyWittGrade_of_ge hn).le
  · rw [map_polyWittGrade_of_lt (not_le.mp hn)]
    exact bot_le

/-- If `x ∈ polyWittGrade R n`, then `polyToLaurentWitt R x ∈ laurentWittGrade R n`. -/
theorem polyToLaurentWitt_mem_laurentWittGrade {R : Type*} [CommRing R] {n : ℤ} {x : PolyWitt R}
    (hx : x ∈ polyWittGrade R n) :
    polyToLaurentWitt R x ∈ laurentWittGrade R n :=
  map_polyWittGrade_le n (Submodule.mem_map_of_mem hx)

end PolyWitt

end Papers.arxiv_2112_15048
