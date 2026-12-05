module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "On the partial sums of Riordan
   arrays", arXiv:2108.13537, https://arxiv.org/abs/2108.13537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13537.Defs
public import PaperLib.Combinatorics.Riordan.QuasiRiordan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Section 8: A Variant — Phyllotaxis

Formalization of Section 8 ("A variant: phyllotaxis") of `arXiv:2108.13537v1` over a
commutative ring `R` (with generating-function and Fibonacci identities over `ℤ`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence (`main.tex`, §8)

- **Almost Riordan group (`L838`, `L925-926`)**: `AlmostRiordanArray`, `.toMatrix`,
  `.leadPrincipal`, `.ofRiordanArray`, `.blockOne`, `.blockOneNeg`, `.instGroup`,
  `.cleared_mk_diagonalSum`.
- **Variant summation & principal inverses (`L816-903`)**: `sigmaTilde`, `sigmaTildeTranspose`,
  `transpose_sigmaTilde_eq`, `pascal_ltMul_sigmaTilde`, `pascal_ltMul_sigmaTilde_witness`,
  `phyllotaxisA`, `leadPrincipal_pascal_mul_sigmaTilde_inv_zero`,
  `leadPrincipal_pascal_mul_sigmaTilde_inv_succ`, `phyllotaxisA_matrix_witness`.
- **Factorizations, diagonals, `A⁻¹`, `A²` (`L905-1022`)**:
  `phyllotaxisA_eq_leftA_mul_blockOne_inv_pascal`, `phyllotaxisA_eq_leftB_mul_inv_pascal`,
  `phyllotaxisA_eq_triple_product`, `cleared_mk_diagonalSum_phyllotaxisA`,
  `diagonalSum_phyllotaxisA_eq_sum_signedFib`, `signedFibSeq_witness`, `inv_phyllotaxisA_eq`,
  `inv_phyllotaxisA_matrix_witness`, `diagonalSum_inv_phyllotaxisA_eq_fib_add_one`,
  `phyllotaxisB`, `phyllotaxisC`, `phyllotaxisC_sq`, `phyllotaxisA_eq_B_mul_C`,
  `phyllotaxisA_sq`, `phyllotaxisA_sq_eq_inv_pascal_mul`, `phyllotaxisA_sq_typo_ne_int`.
- **Production matrix `\overline{A}`, conjecture, `Q` (`L1023-1050`)**: `phyllotaxisG`,
  `phyllotaxisG_matrix_witness`, `phyllotaxisRowPoly`, `phyllotaxisRowPoly_witness`,
  `phyllotaxis_conjecture_proved`, `phyllotaxisGInv`, `phyllotaxisQ`,
  `X_mul_phyllotaxisRowPoly`, `phyllotaxisG_ltMul_shiftRow_GInv`,
  `phyllotaxisGInv_ltMul_phyllotaxisQ`, `leadPrincipal_phyllotaxisGInv_mul_phyllotaxisQ`,
  `phyllotaxisQ_matrix_witness`.

## Formalization Notes

At `main.tex:1006`, `A^2` prints `(1 - 2x)` in the first-component denominator, whereas Prop.
(`main.tex:1007`) and `B⁻¹ (1/(1 - 2x), x) B⁻¹` have `(1 + 2x)`; `phyllotaxisA_sq` and
`phyllotaxisA_sq_eq_inv_pascal_mul` prove `(1 + 2x)`, and `phyllotaxisA_sq_typo_ne_int`
witnesses `(1 + x)/((1 - x)(1 - 2x)) ≠ ((phyllotaxisA ℤ) ^ 2).a`. The conjecture at
`main.tex:1036-1038` is proved unconditionally in `phyllotaxis_conjecture_proved`.
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### 1. Auxiliary Rational Power Series -/

section AuxiliarySeries

variable (R : Type*) [CommRing R]

private theorem invOneAddC_mul (c : R) : (1 + C c * X) * mk (fun n ↦ (-c) ^ n) = 1 := by
  ext n; cases n with
  | zero => simp
  | succ n => rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mk,
      coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero n), pow_succ']; ring

/-- The formal geometric series `(1 + X)⁻¹ = ∑ n, (-1)ⁿ Xⁿ` in `R⟦X⟧`. -/
def invOneAddX : R⟦X⟧ := mk fun n ↦ (-1 : R) ^ n
/-- Unfolding formula for `invOneAddX`. -/
theorem invOneAddX_def : invOneAddX R = mk fun n ↦ (-1 : R) ^ n := by rfl
@[simp, grind =] theorem coeff_invOneAddX (n : ℕ) : coeff n (invOneAddX R) = (-1 : R) ^ n := by
  rw [invOneAddX_def, coeff_mk]
@[simp, grind =] theorem constantCoeff_invOneAddX : constantCoeff (invOneAddX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneAddX, pow_zero]
@[simp] theorem one_add_X_mul_invOneAddX : (1 + X) * invOneAddX R = 1 := by
  rw [invOneAddX_def, mul_comm]; exact mk_neg_one_pow_mul_one_add_eq_one R
@[simp] theorem invOneAddX_mul_one_add_X : invOneAddX R * (1 + X) = 1 := by
  rw [mul_comm, one_add_X_mul_invOneAddX]
@[simp] theorem shift_invOneAddX : shift (invOneAddX R) = -invOneAddX R := by
  ext n; simp [pow_succ']
@[simp] theorem shift_invOneSubX : shift (invOneSubX R) = invOneSubX R := by ext n; simp

/-- The formal geometric series `(1 + 2 X)⁻¹ = ∑ n, (-2)ⁿ Xⁿ` in `R⟦X⟧`. -/
def invOneAddTwoX : R⟦X⟧ := mk fun n ↦ (-2 : R) ^ n
/-- Unfolding formula for `invOneAddTwoX`. -/
theorem invOneAddTwoX_def : invOneAddTwoX R = mk fun n ↦ (-2 : R) ^ n := by rfl
@[simp, grind =] theorem coeff_invOneAddTwoX (n : ℕ) :
    coeff n (invOneAddTwoX R) = (-2 : R) ^ n := by rw [invOneAddTwoX_def, coeff_mk]
@[simp, grind =] theorem constantCoeff_invOneAddTwoX : constantCoeff (invOneAddTwoX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneAddTwoX, pow_zero]
@[simp] theorem one_add_two_X_mul_invOneAddTwoX : (1 + 2 * X) * invOneAddTwoX R = 1 := by
  rw [invOneAddTwoX_def, ← map_ofNat (C (R := R)) 2]; exact invOneAddC_mul R 2
@[simp] theorem invOneAddTwoX_mul_one_add_two_X : invOneAddTwoX R * (1 + 2 * X) = 1 := by
  rw [mul_comm, one_add_two_X_mul_invOneAddTwoX]

/-- The formal geometric series `(1 - 2 X)⁻¹ = ∑ n, 2ⁿ Xⁿ` in `R⟦X⟧`. -/
def invOneSubTwoX : R⟦X⟧ := mk fun n ↦ (2 : R) ^ n
/-- Unfolding formula for `invOneSubTwoX`. -/
theorem invOneSubTwoX_def : invOneSubTwoX R = mk fun n ↦ (2 : R) ^ n := by rfl
@[simp, grind =] theorem coeff_invOneSubTwoX (n : ℕ) :
    coeff n (invOneSubTwoX R) = (2 : R) ^ n := by rw [invOneSubTwoX_def, coeff_mk]
@[simp, grind =] theorem constantCoeff_invOneSubTwoX : constantCoeff (invOneSubTwoX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubTwoX, pow_zero]
@[simp] theorem one_sub_two_X_mul_invOneSubTwoX : (1 - 2 * X) * invOneSubTwoX R = 1 := by
  rw [invOneSubTwoX_def, sub_eq_add_neg, show -(2 * X : R⟦X⟧) = C (-2 : R) * X by
    rw [map_neg, map_ofNat, neg_mul]]; simpa using invOneAddC_mul R (-2)
@[simp] theorem invOneSubTwoX_mul_one_sub_two_X : invOneSubTwoX R * (1 - 2 * X) = 1 := by
  rw [mul_comm, one_sub_two_X_mul_invOneSubTwoX]

variable {R}

private theorem invOneAddC_subst_eq {c : R} {f u : R⟦X⟧} (hf : constantCoeff f = 0)
    (hu : (1 + C c * f) * u = 1) : (mk fun n ↦ (-c) ^ n).subst f = u := by
  have hs : HasSubst f := .of_constantCoeff_zero' hf
  have h1 : (1 + C c * f) * (mk fun n ↦ (-c) ^ n).subst f = 1 := by
    have hsub := congrArg (subst f) (invOneAddC_mul R c)
    rwa [← coe_substAlgHom hs, map_mul, map_add, map_one, map_mul, coe_substAlgHom, subst_C,
      subst_X hs] at hsub
  rw [← one_mul ((mk fun n ↦ (-c) ^ n).subst f), ← hu, mul_comm (1 + C c * f) u, mul_assoc, h1,
    mul_one]

end AuxiliarySeries

/-! ### 2. Almost Riordan Arrays and the Almost Riordan Group -/

/-- A first-order almost Riordan array `(a; g, f)` over a commutative ring `R`, whose column `0`
has generating series `a` with `a(0) ∈ Rˣ` and whose column `k + 1` has generating series
`X * g * f ^ k` with `g(0) ∈ Rˣ`, `f(0) = 0`, and `[X¹] f ∈ Rˣ`. -/
@[ext]
structure AlmostRiordanArray (R : Type*) [CommRing R] where
  /-- Column-`0` generating series `a`. -/
  a : R⟦X⟧
  /-- Sub-block column-`1` factor series `g`. -/
  g : R⟦X⟧
  /-- Sub-block multiplier series `f` with `f(0) = 0`. -/
  f : R⟦X⟧
  /-- Invertibility of `a(0)` in `R`. -/
  isUnit_constantCoeff_a : IsUnit (PowerSeries.constantCoeff a)
  /-- Invertibility of `g(0)` in `R`. -/
  isUnit_constantCoeff_g : IsUnit (PowerSeries.constantCoeff g)
  /-- Vanishing of `f(0)`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0
  /-- Invertibility of `[X¹] f` in `R`. -/
  isUnit_coeff_one_f : IsUnit (PowerSeries.coeff 1 f)

namespace AlmostRiordanArray

section Basic

variable {R : Type*} [CommRing R]

/-- Substitutability of `A.f` in `R⟦X⟧`. -/
theorem hasSubst_f (A : AlmostRiordanArray R) : HasSubst A.f :=
  .of_constantCoeff_zero' A.constantCoeff_f

/-- Invertibility of `A.g` as a power series. -/
theorem isUnit_g (A : AlmostRiordanArray R) : IsUnit A.g :=
  isUnit_iff_constantCoeff.mpr A.isUnit_constantCoeff_g

/-- The underlying Riordan array `(A.g, A.f)` of an almost Riordan array `A = (a; g, f)`. -/
def toRiordanArray (A : AlmostRiordanArray R) : RiordanArray R :=
  ⟨A.g, A.f, A.isUnit_constantCoeff_g, A.constantCoeff_f, A.isUnit_coeff_one_f⟩
/-- Unfolding formula for `AlmostRiordanArray.toRiordanArray`. -/
theorem toRiordanArray_def (A : AlmostRiordanArray R) : A.toRiordanArray =
    ⟨A.g, A.f, A.isUnit_constantCoeff_g, A.constantCoeff_f, A.isUnit_coeff_one_f⟩ := by rfl
@[simp, grind =] theorem toRiordanArray_g (A : AlmostRiordanArray R) :
    A.toRiordanArray.g = A.g := by rfl
@[simp, grind =] theorem toRiordanArray_f (A : AlmostRiordanArray R) :
    A.toRiordanArray.f = A.f := by rfl

/-- The infinite `ℕ × ℕ` matrix representation of `A = (a; g, f)`. -/
noncomputable def toMatrix (A : AlmostRiordanArray R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ match k with | 0 => coeff n A.a | k + 1 => coeff n (X * A.g * A.f ^ k)
/-- Unfolding formula for `AlmostRiordanArray.toMatrix`. -/
theorem toMatrix_def (A : AlmostRiordanArray R) : A.toMatrix = Matrix.of fun n k ↦ match k with
    | 0 => coeff n A.a | k + 1 => coeff n (X * A.g * A.f ^ k) := by rfl
@[simp, grind =] theorem toMatrix_zero (A : AlmostRiordanArray R) (n : ℕ) :
    A.toMatrix n 0 = coeff n A.a := by rfl
@[simp, grind =] theorem toMatrix_succ (A : AlmostRiordanArray R) (n k : ℕ) :
    A.toMatrix n (k + 1) = coeff n (X * A.g * A.f ^ k) := by rfl

/-- Entries strictly above the main diagonal of `A.toMatrix` vanish. -/
theorem toMatrix_eq_zero_of_lt (A : AlmostRiordanArray R) {n k : ℕ} (h : n < k) :
    A.toMatrix n k = 0 := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k => cases n with
    | zero => rw [toMatrix_succ, mul_assoc, coeff_zero_X_mul]
    | succ n => rw [toMatrix_succ, mul_assoc, coeff_succ_X_mul]; exact
        A.toRiordanArray.entry_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h)

/-- `A.toMatrix` is lower triangular. -/
theorem isLowerTriangular_toMatrix (A : AlmostRiordanArray R) : A.toMatrix.IsLowerTriangular :=
  fun _ _ hij ↦ A.toMatrix_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)

/-- The `(n + 1) × (n + 1)` leading principal submatrix of `A.toMatrix`. -/
noncomputable def leadPrincipal (A : AlmostRiordanArray R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := A.toMatrix.leadPrincipal n
/-- Unfolding formula for `AlmostRiordanArray.leadPrincipal`. -/
theorem leadPrincipal_def (A : AlmostRiordanArray R) (n : ℕ) :
    A.leadPrincipal n = A.toMatrix.leadPrincipal n := by rfl
@[simp, grind =] theorem leadPrincipal_apply (A : AlmostRiordanArray R) (n : ℕ)
    (i j : Fin (n + 1)) : A.leadPrincipal n i j = A.toMatrix i.1 j.1 := by rfl

/-- An almost Riordan array is uniquely determined by its infinite matrix. -/
theorem toMatrix_injective : Function.Injective (AlmostRiordanArray.toMatrix (R := R)) := by
  intro A₁ A₂ h
  have ha : A₁.a = A₂.a := by
    ext n; simpa only [toMatrix_zero] using congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) h
  have h1 : X * A₁.g = X * A₂.g := by
    ext n; simpa only [toMatrix_succ, pow_zero, mul_one] using
      congrArg (fun M : Matrix ℕ ℕ R ↦ M n 1) h
  have hg : A₁.g = A₂.g := by simpa only [shift_X_mul] using congrArg shift h1
  have h2 : X * (A₁.g * A₁.f) = X * (A₂.g * A₂.f) := by
    ext n; simpa only [toMatrix_succ, pow_one, mul_assoc] using
      congrArg (fun M : Matrix ℕ ℕ R ↦ M n 2) h
  have hgf : A₁.g * A₁.f = A₂.g * A₂.f := by simpa only [shift_X_mul] using congrArg shift h2
  exact AlmostRiordanArray.ext ha hg (A₂.isUnit_g.mul_left_cancel (hg ▸ hgf))

/-- When `A.f = X`, `A.toMatrix` equals `quasiRiordanMatrix A.a (X * A.g)`. -/
theorem toMatrix_eq_quasiRiordanMatrix_of_f_eq_X {A : AlmostRiordanArray R} (hf : A.f = X) :
    A.toMatrix = quasiRiordanMatrix A.a (X * A.g) := by
  ext n k; cases k with
  | zero => simp [quasiRiordanMatrix_apply_zero]
  | succ k => rw [toMatrix_succ, hf, quasiRiordanMatrix_apply_succ]; congr 1; ring

/-- Embedding of a Riordan array `(g, f)` as `(g; g * shift f, f)`. -/
noncomputable def ofRiordanArray (D : RiordanArray R) : AlmostRiordanArray R :=
  ⟨D.g, D.g * shift D.f, D.f, D.isUnit_constantCoeff_g, by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (shift D.f), coeff_shift]
    exact D.isUnit_constantCoeff_g.mul D.isUnit_coeff_one_f, D.constantCoeff_f,
    D.isUnit_coeff_one_f⟩
/-- Unfolding formula for `AlmostRiordanArray.ofRiordanArray`. -/
theorem ofRiordanArray_def (D : RiordanArray R) : (ofRiordanArray D).a = D.g ∧
    (ofRiordanArray D).g = D.g * shift D.f ∧ (ofRiordanArray D).f = D.f :=
  ⟨by rfl, by rfl, by rfl⟩
@[simp, grind =] theorem ofRiordanArray_a (D : RiordanArray R) :
    (ofRiordanArray D).a = D.g := by rfl
@[simp, grind =] theorem ofRiordanArray_g (D : RiordanArray R) :
    (ofRiordanArray D).g = D.g * shift D.f := by rfl
@[simp, grind =] theorem ofRiordanArray_f (D : RiordanArray R) :
    (ofRiordanArray D).f = D.f := by rfl
/-- The matrix of `ofRiordanArray D` agrees with `D.toMatrix`. -/
@[simp] theorem toMatrix_ofRiordanArray (D : RiordanArray R) :
    (ofRiordanArray D).toMatrix = D.toMatrix := by
  ext n k; cases k with
  | zero => simp [RiordanArray.entry_def]
  | succ k =>
    rw [toMatrix_succ, ofRiordanArray_g, ofRiordanArray_f, RiordanArray.toMatrix_apply,
      RiordanArray.entry_def]; congr 1
    rw [mul_left_comm X D.g, X_mul_shift_of_constantCoeff_zero D.constantCoeff_f, pow_succ']; ring

/-- Block direct sum `[1] ⊕ D` as `(1; D.g, D.f)`. -/
noncomputable def blockOne (D : RiordanArray R) : AlmostRiordanArray R :=
  ⟨1, D.g, D.f, by simp, D.isUnit_constantCoeff_g, D.constantCoeff_f, D.isUnit_coeff_one_f⟩
/-- Unfolding formula for `AlmostRiordanArray.blockOne`. -/
theorem blockOne_def (D : RiordanArray R) :
    (blockOne D).a = 1 ∧ (blockOne D).g = D.g ∧ (blockOne D).f = D.f := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem blockOne_a (D : RiordanArray R) : (blockOne D).a = 1 := by rfl
@[simp] theorem blockOne_g (D : RiordanArray R) : (blockOne D).g = D.g := by rfl
@[simp] theorem blockOne_f (D : RiordanArray R) : (blockOne D).f = D.f := by rfl
/-- The matrix of `blockOne D` equals `Combinatorics.blockOneMatrix D.toMatrix`. -/
@[simp] theorem toMatrix_blockOne (D : RiordanArray R) :
    (blockOne D).toMatrix = blockOneMatrix D.toMatrix := by
  ext n k; cases n <;> cases k <;> simp [mul_assoc, RiordanArray.entry_def]

/-- Signed block direct sum `[1] ⊕ (-D)` as `(1; -D.g, D.f)`. -/
noncomputable def blockOneNeg (D : RiordanArray R) : AlmostRiordanArray R :=
  ⟨1, -D.g, D.f, by simp, by rw [map_neg]; exact D.isUnit_constantCoeff_g.neg,
    D.constantCoeff_f, D.isUnit_coeff_one_f⟩
/-- Unfolding formula for `AlmostRiordanArray.blockOneNeg`. -/
theorem blockOneNeg_def (D : RiordanArray R) : (blockOneNeg D).a = 1 ∧
    (blockOneNeg D).g = -D.g ∧ (blockOneNeg D).f = D.f := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem blockOneNeg_a (D : RiordanArray R) : (blockOneNeg D).a = 1 := by rfl
@[simp] theorem blockOneNeg_g (D : RiordanArray R) : (blockOneNeg D).g = -D.g := by rfl
@[simp] theorem blockOneNeg_f (D : RiordanArray R) : (blockOneNeg D).f = D.f := by rfl
/-- The matrix of `blockOneNeg D` equals `Combinatorics.blockOneMatrix (-D.toMatrix)`. -/
@[simp] theorem toMatrix_blockOneNeg (D : RiordanArray R) :
    (blockOneNeg D).toMatrix = blockOneMatrix (-D.toMatrix) := by
  ext n k; cases n <;> cases k <;> simp [mul_assoc, RiordanArray.entry_def]

/-- Entrywise action of `A.toMatrix.ltMulVec` on power series coefficients. -/
theorem ltMulVec_toMatrix_apply (A : AlmostRiordanArray R) (h : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), A.toMatrix n k * coeff k h =
      coeff n (constantCoeff h • A.a + X * A.g * (shift h).subst A.f) := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, smul_eq_mul, mul_comm, mul_assoc]
  | succ n => rw [Finset.sum_range_succ', toMatrix_zero, show ∑ m ∈ Finset.range (n + 1),
        A.toMatrix (n + 1) (m + 1) * coeff (m + 1) h =
        ∑ m ∈ Finset.range (n + 1), A.toRiordanArray.entry n m * coeff m (shift h) from
      Finset.sum_congr rfl fun m _ ↦ by
        rw [toMatrix_succ, mul_assoc, coeff_succ_X_mul, coeff_shift, RiordanArray.entry_def,
          toRiordanArray_g, toRiordanArray_f],
      A.toRiordanArray.ltMulVec_toMatrix_apply (shift h) n, toRiordanArray_g, toRiordanArray_f,
      map_add, coeff_smul, smul_eq_mul, mul_assoc, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply, add_comm, mul_comm (coeff (n + 1) A.a)]

end Basic

section Group

variable {R : Type*} [CommRing R]

private theorem constantCoeff_subst_eq {φ ψ : R⟦X⟧} (hψ : constantCoeff ψ = 0) :
    constantCoeff (φ.subst ψ) = constantCoeff φ := by
  simpa [constantCoeff_eq] using constantCoeff_subst_of_constantCoeff_zero hψ φ

/-- Identity almost Riordan array `(1; 1, X)`. -/
noncomputable instance instOne : One (AlmostRiordanArray R) where
  one := ⟨1, 1, X, by simp, by simp, constantCoeff_X, by simp⟩
/-- Inhabited instance on `AlmostRiordanArray R`. -/
noncomputable instance instInhabited : Inhabited (AlmostRiordanArray R) := ⟨1⟩
@[simp] theorem one_a : (1 : AlmostRiordanArray R).a = 1 := by rfl
@[simp] theorem one_g : (1 : AlmostRiordanArray R).g = 1 := by rfl
@[simp] theorem one_f : (1 : AlmostRiordanArray R).f = X := by rfl
/-- The infinite matrix of `1 : AlmostRiordanArray R` is `1`. -/
@[simp] theorem toMatrix_one : (1 : AlmostRiordanArray R).toMatrix = 1 := by
  rw [toMatrix_eq_quasiRiordanMatrix_of_f_eq_X one_f, one_a, one_g, mul_one]; exact
    quasiRiordanMatrix_one_X

/-- Multiplication in `AlmostRiordanArray R`. -/
noncomputable instance instMul : Mul (AlmostRiordanArray R) where
  mul A₁ A₂ := ⟨constantCoeff A₂.a • A₁.a + X * A₁.g * (shift A₂.a).subst A₁.f,
    A₁.g * A₂.g.subst A₁.f, A₂.f.subst A₁.f,
    by simpa [constantCoeff_smul, smul_eq_mul] using
      A₂.isUnit_constantCoeff_a.mul A₁.isUnit_constantCoeff_a,
    by rw [map_mul, constantCoeff_subst_eq A₁.constantCoeff_f]
       exact A₁.isUnit_constantCoeff_g.mul A₂.isUnit_constantCoeff_g,
    constantCoeff_subst_eq_zero A₁.constantCoeff_f A₂.f A₂.constantCoeff_f,
    by rw [coeff_one_subst A₁.constantCoeff_f A₂.f, Algebra.algebraMap_self, RingHom.id_apply]
       exact A₂.isUnit_coeff_one_f.mul A₁.isUnit_coeff_one_f⟩
@[simp] theorem mul_a (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).a = constantCoeff A₂.a • A₁.a + X * A₁.g * (shift A₂.a).subst A₁.f := by rfl
@[simp] theorem mul_g (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).g = A₁.g * A₂.g.subst A₁.f := by rfl
@[simp] theorem mul_f (A₁ A₂ : AlmostRiordanArray R) : (A₁ * A₂).f = A₂.f.subst A₁.f := by rfl
/-- Almost Riordan multiplication corresponds to `Matrix.ltMul`. -/
@[simp] theorem toMatrix_mul (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).toMatrix = A₁.toMatrix.ltMul A₂.toMatrix := by
  ext n k; rw [Matrix.ltMul_apply]; cases k with
  | zero => simpa only [toMatrix_zero, mul_a] using (A₁.ltMulVec_toMatrix_apply A₂.a n).symm
  | succ k =>
    have hlt := A₁.ltMulVec_toMatrix_apply (X * A₂.g * A₂.f ^ k) n
    rw [show constantCoeff (X * A₂.g * A₂.f ^ k) = 0 by simp [mul_assoc], zero_smul, zero_add,
      mul_assoc X, shift_X_mul, subst_mul A₁.hasSubst_f, subst_pow A₁.hasSubst_f] at hlt
    simpa only [toMatrix_succ, mul_g, mul_f, mul_assoc] using hlt.symm

/-- Inverse element `(a; g, f)⁻¹` in `AlmostRiordanArray R`. -/
noncomputable instance instInv : Inv (AlmostRiordanArray R) where
  inv A := ⟨C ((A.isUnit_constantCoeff_a.unit⁻¹ : Rˣ) : R) + X * ((A.toRiordanArray⁻¹).g *
      (shift (1 - ((A.isUnit_constantCoeff_a.unit⁻¹ : Rˣ) : R) • A.a)).subst
        (A.toRiordanArray⁻¹).f),
    (A.toRiordanArray⁻¹).g, (A.toRiordanArray⁻¹).f, by simp,
    (A.toRiordanArray⁻¹).isUnit_constantCoeff_g, (A.toRiordanArray⁻¹).constantCoeff_f,
    (A.toRiordanArray⁻¹).isUnit_coeff_one_f⟩
theorem inv_a (A : AlmostRiordanArray R) :
    (A⁻¹).a = C ((A.isUnit_constantCoeff_a.unit⁻¹ : Rˣ) : R) + X * (((A.toRiordanArray)⁻¹).g *
      (shift (1 - ((A.isUnit_constantCoeff_a.unit⁻¹ : Rˣ) : R) • A.a)).subst
        ((A.toRiordanArray)⁻¹).f) := by rfl
@[simp] theorem inv_g (A : AlmostRiordanArray R) : (A⁻¹).g = ((A.toRiordanArray)⁻¹).g := by rfl
@[simp] theorem inv_f (A : AlmostRiordanArray R) : (A⁻¹).f = ((A.toRiordanArray)⁻¹).f := by rfl

private theorem almostRiordan_mul_inv_cancel (A : AlmostRiordanArray R) : A * A⁻¹ = 1 := by
  let D := A.toRiordanArray; let a₀Inv : R := (A.isUnit_constantCoeff_a.unit⁻¹ : Rˣ)
  have ha₀ : a₀Inv * constantCoeff A.a = 1 := by
    rw [← IsUnit.unit_spec A.isUnit_constantCoeff_a]; exact Units.inv_mul _
  have hDg : A.g * (D⁻¹).g.subst A.f = 1 := by
    simpa only [D, RiordanArray.mul_g, RiordanArray.one_g, toRiordanArray_g,
      toRiordanArray_f] using congrArg RiordanArray.g (mul_inv_cancel D)
  have hDf : (D⁻¹).f.subst A.f = X := by
    simpa only [D, RiordanArray.mul_f, RiordanArray.one_f, toRiordanArray_f] using
      congrArg RiordanArray.f (mul_inv_cancel D)
  ext : 1
  · rw [mul_a, inv_a, map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero,
      shift_add, shift_C, zero_add, shift_X_mul, subst_mul A.hasSubst_f,
      subst_comp_subst_apply (D⁻¹).hasSubst_f A.hasSubst_f, hDf, X_subst,
      show a₀Inv • A.a + X * A.g * ((D⁻¹).g.subst A.f * shift (1 - a₀Inv • A.a)) =
        a₀Inv • A.a + (A.g * (D⁻¹).g.subst A.f) * (X * shift (1 - a₀Inv • A.a)) by ring,
      hDg, one_mul, X_mul_shift_of_constantCoeff_zero (by simp [ha₀]), one_a]; ring
  · exact hDg
  · exact hDf

private theorem almostRiordan_mul_one (A : AlmostRiordanArray R) : A * 1 = A := by
  ext : 1 <;> simp [subst_X A.hasSubst_f]

private theorem almostRiordan_mul_assoc (A₁ A₂ A₃ : AlmostRiordanArray R) :
    A₁ * A₂ * A₃ = A₁ * (A₂ * A₃) := toMatrix_injective (by rw [toMatrix_mul, toMatrix_mul,
  toMatrix_mul, toMatrix_mul, Matrix.IsLowerTriangular.ltMul_assoc A₂.isLowerTriangular_toMatrix])

/-- The group structure on `AlmostRiordanArray R`. -/
noncomputable instance instGroup : Group (AlmostRiordanArray R) where
  one_mul A := by
    ext : 1
    · rw [mul_a, one_a, one_g, one_f, mul_one, X_subst, Algebra.smul_def, mul_one,
        ← C_eq_algebraMap, add_comm, X_mul_shift_add_C]
    · simp [X_subst]
    · simp [X_subst]
  mul_one := by exact almostRiordan_mul_one
  mul_assoc := by exact almostRiordan_mul_assoc
  inv_mul_cancel A := by
    have h1 := almostRiordan_mul_inv_cancel A; have h2 := almostRiordan_mul_inv_cancel A⁻¹
    rw [← almostRiordan_mul_one (A⁻¹ * A)]; nth_rw 1 [← h2]
    rw [almostRiordan_mul_assoc A⁻¹ A _, ← almostRiordan_mul_assoc A A⁻¹ _,
      ← almostRiordan_mul_assoc, h1, almostRiordan_mul_one, h2]

/-- Matrix inverse identity on the right: `A.toMatrix.ltMul (A⁻¹).toMatrix = 1`. -/
theorem toMatrix_mul_inv (A : AlmostRiordanArray R) : A.toMatrix.ltMul (A⁻¹).toMatrix = 1 := by
  rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one]
/-- Matrix inverse identity on the left: `(A⁻¹).toMatrix.ltMul A.toMatrix = 1`. -/
theorem toMatrix_inv_mul (A : AlmostRiordanArray R) : (A⁻¹).toMatrix.ltMul A.toMatrix = 1 := by
  rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]
/-- The `(n + 1) × (n + 1)` leading principal submatrix of `1 : AlmostRiordanArray R` is `1`. -/
@[simp] theorem leadPrincipal_one (n : ℕ) : (1 : AlmostRiordanArray R).leadPrincipal n = 1 := by
  rw [leadPrincipal_def, toMatrix_one, Matrix.leadPrincipal_one]
/-- Leading principal submatrices preserve multiplication of almost Riordan arrays. -/
@[simp] theorem leadPrincipal_mul (A₁ A₂ : AlmostRiordanArray R) (n : ℕ) :
    (A₁ * A₂).leadPrincipal n = A₁.leadPrincipal n * A₂.leadPrincipal n := by
  rw [leadPrincipal_def, toMatrix_mul, A₁.isLowerTriangular_toMatrix.leadPrincipal_ltMul n]; rfl
/-- Leading principal submatrices preserve inversion of almost Riordan arrays. -/
@[simp] theorem leadPrincipal_inv (A : AlmostRiordanArray R) (n : ℕ) :
    (A⁻¹).leadPrincipal n = (A.leadPrincipal n)⁻¹ := (Matrix.inv_eq_left_inv (by
  rw [← leadPrincipal_mul, inv_mul_cancel, leadPrincipal_one])).symm
@[simp] theorem ofRiordanArray_one : ofRiordanArray (1 : RiordanArray R) = 1 := by
  apply toMatrix_injective; rw [toMatrix_ofRiordanArray, RiordanArray.toMatrix_one, toMatrix_one]
@[simp] theorem ofRiordanArray_mul (D₁ D₂ : RiordanArray R) :
    ofRiordanArray (D₁ * D₂) = ofRiordanArray D₁ * ofRiordanArray D₂ :=
  toMatrix_injective (by simp)
@[simp] theorem ofRiordanArray_inv (D : RiordanArray R) :
    ofRiordanArray (D⁻¹) = (ofRiordanArray D)⁻¹ := by
  rw [_root_.eq_inv_iff_mul_eq_one, ← ofRiordanArray_mul, inv_mul_cancel, ofRiordanArray_one]

private lemma coeff_subst_invOneSubX_mul_almost (g ψ : R⟦X⟧) (hψ : constantCoeff ψ = 0) (n : ℕ) :
    coeff n (g * (invOneSubX R).subst ψ) = ∑ k ∈ Finset.range (n + 1), coeff n (g * ψ ^ k) := by
  have hsub : ∀ m ≤ n, coeff m ((invOneSubX R).subst ψ) =
      ∑ k ∈ Finset.range (n + 1), coeff m (ψ ^ k) := fun m hm ↦ by
    rw [coeff_subst_eq_sum_range (invOneSubX R) hψ m]; simp_rw [coeff_invOneSubX, one_smul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hk ↦
      coeff_of_lt_order m (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.not_lt.mp
        (Finset.mem_range.not.mp hk))) (le_order_pow_of_constantCoeff_eq_zero k hψ))
  rw [coeff_mul, Finset.sum_congr rfl fun p hp ↦
    congrArg (coeff p.1 g * ·) (hsub p.2 (by have := Finset.mem_antidiagonal.mp hp; omega))]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (coeff_mul _ _ _).symm

/-- Cleared-denominator generating function for the diagonal sums of `A`:
`(1 - X * A.f) * PowerSeries.mk (diagonalSum A.toMatrix) = (1 - X * A.f) * A.a + X ^ 2 * A.g`. -/
theorem cleared_mk_diagonalSum (A : AlmostRiordanArray R) :
    (1 - X * A.f) * PowerSeries.mk (diagonalSum A.toMatrix) =
      (1 - X * A.f) * A.a + X ^ 2 * A.g := by
  have hmk : PowerSeries.mk (diagonalSum A.toMatrix) =
      A.a + X ^ 2 * A.g * (invOneSubX R).subst (X * A.f) := by
    ext n; rw [coeff_mk, diagonalSum_def, map_add,
      coeff_subst_invOneSubX_mul_almost (X ^ 2 * A.g) (X * A.f) (by simp)]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', Nat.sub_zero, toMatrix_zero, add_comm]; congr 1
      conv_rhs =>
        rw [Finset.sum_range_succ, mul_pow, show X ^ 2 * A.g * (X ^ (n + 1) * A.f ^ (n + 1)) =
            X ^ (n + 3) * (A.g * A.f ^ (n + 1)) by ring,
          coeff_X_pow_mul', ite_eq_right (by omega : ¬ n + 3 ≤ n + 1), add_zero]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [toMatrix_succ, mul_pow, show X ^ 2 * A.g * (X ^ m * A.f ^ m) =
            X ^ (m + 1) * (X * A.g * A.f ^ m) by ring,
          coeff_X_pow_mul', ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hm))]
  have hs : HasSubst (X * A.f) := .of_constantCoeff_zero' (by simp)
  have hsub := congrArg (subst (X * A.f)) (one_sub_X_mul_invOneSubX R)
  rw [← coe_substAlgHom hs, map_mul, map_sub, map_one, coe_substAlgHom, subst_X hs] at hsub
  rw [hmk, mul_add, mul_left_comm (1 - X * A.f), hsub, mul_one]

end Group

end AlmostRiordanArray

/-! ### 3. The Variant Matrix `\tilde{\Sigma}`, `phyllotaxisA`, and Principal Inverses -/

section SigmaTildeAndA

variable (R : Type*) [CommRing R]

/-- The upper-triangular variant summation matrix `\tilde{\Sigma}` whose `(i, j)`-entry is `1`
if `i = 0` or `i = j`, and `0` otherwise. -/
def sigmaTilde : Matrix ℕ ℕ R := Matrix.of fun i j ↦ if i = 0 ∨ i = j then 1 else 0
/-- Unfolding formula for `sigmaTilde`. -/
theorem sigmaTilde_def :
    sigmaTilde R = Matrix.of fun i j ↦ if i = 0 ∨ i = j then 1 else 0 := by rfl
@[simp, grind =] theorem sigmaTilde_apply (i j : ℕ) :
    sigmaTilde R i j = if i = 0 ∨ i = j then 1 else 0 := by rfl

/-- The transpose `\tilde{\Sigma}^T` as `((1 - x)⁻¹; 1, x)`. -/
noncomputable def sigmaTildeTranspose : AlmostRiordanArray R :=
  ⟨invOneSubX R, 1, X, by simp, by simp, constantCoeff_X, by simp⟩
/-- Unfolding formula for `sigmaTildeTranspose`. -/
theorem sigmaTildeTranspose_def : (sigmaTildeTranspose R).a = invOneSubX R ∧
    (sigmaTildeTranspose R).g = 1 ∧ (sigmaTildeTranspose R).f = X := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem sigmaTildeTranspose_a : (sigmaTildeTranspose R).a = invOneSubX R := by rfl
@[simp] theorem sigmaTildeTranspose_g : (sigmaTildeTranspose R).g = 1 := by rfl
@[simp] theorem sigmaTildeTranspose_f : (sigmaTildeTranspose R).f = X := by rfl

/-- The transpose of `sigmaTilde R` equals `(sigmaTildeTranspose R).toMatrix`. -/
theorem transpose_sigmaTilde_eq :
    Matrix.transpose (sigmaTilde R) = (sigmaTildeTranspose R).toMatrix := by
  ext n k; rw [Matrix.transpose_apply, sigmaTilde_apply]; cases k with
  | zero => simp [eq_comm]
  | succ k => rw [AlmostRiordanArray.toMatrix_succ, sigmaTildeTranspose_g,
      sigmaTildeTranspose_f, mul_one, ← pow_succ', coeff_X_pow]; split_ifs <;> simp_all [eq_comm]

/-- Entry formula for `(pascal R).toMatrix.ltMul (sigmaTilde R)`. -/
theorem pascal_ltMul_sigmaTilde (n k : ℕ) :
    ((RiordanArray.pascal R).toMatrix.ltMul (sigmaTilde R)) n k =
      if k = 0 ∨ n < k then 1 else 1 + (n.choose k : R) := by
  rw [Matrix.ltMul_apply]; split_ifs with h
  · rw [Finset.sum_eq_single 0 (fun j hj hj0 ↦ by
      have := Finset.mem_range.mp hj; simp [hj0, show j ≠ k by omega]) (by simp)]
    simp [RiordanArray.pascal_entry]
  · push Not at h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2)),
      Finset.sum_eq_single 0 (fun j hj hj0 ↦ by simp [hj0, (Finset.mem_erase.mp hj).1])
        (by simp [Ne.symm h.1])]
    simp [RiordanArray.pascal_entry]

/-- Concrete entry verification for `pascal * sigmaTilde` over `ℤ`. -/
theorem pascal_ltMul_sigmaTilde_witness :
    ((RiordanArray.pascal ℤ).toMatrix.ltMul (sigmaTilde ℤ)) 3 2 = 4 ∧
      ((RiordanArray.pascal ℤ).toMatrix.ltMul (sigmaTilde ℤ)) 4 2 = 7 ∧
      ((RiordanArray.pascal ℤ).toMatrix.ltMul (sigmaTilde ℤ)) 5 2 = 11 ∧
      ((RiordanArray.pascal ℤ).toMatrix.ltMul (sigmaTilde ℤ)) 5 3 = 11 ∧
      ((RiordanArray.pascal ℤ).toMatrix.ltMul (sigmaTilde ℤ)) 5 5 = 2 := by
  simp only [pascal_ltMul_sigmaTilde]; decide

/-- The phyllotaxis almost Riordan array `((1 + 2x)/(1 - x²); 1/((x - 1)(1 + x)²), x/(1 + x))`. -/
noncomputable def phyllotaxisA : AlmostRiordanArray R :=
  ⟨(1 + 2 * X) * invOneSubX R * invOneAddX R, -(invOneSubX R * invOneAddX R ^ 2),
    X * invOneAddX R, by simp, by simp, by simp, by simp [coeff_succ_X_mul]⟩
/-- Unfolding formula for `phyllotaxisA`. -/
theorem phyllotaxisA_def :
    (phyllotaxisA R).a = (1 + 2 * X) * invOneSubX R * invOneAddX R ∧
      (phyllotaxisA R).g = -(invOneSubX R * invOneAddX R ^ 2) ∧
      (phyllotaxisA R).f = X * invOneAddX R := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem phyllotaxisA_a :
    (phyllotaxisA R).a = (1 + 2 * X) * invOneSubX R * invOneAddX R := by rfl
@[simp] theorem phyllotaxisA_g : (phyllotaxisA R).g = -(invOneSubX R * invOneAddX R ^ 2) := by rfl
@[simp] theorem phyllotaxisA_f : (phyllotaxisA R).f = X * invOneAddX R := by rfl

/-- Left factor `((1 - x)⁻¹; -(1 - x)⁻¹, x)` in `A = leftB * B⁻¹`. -/
noncomputable def phyllotaxisLeftB : AlmostRiordanArray R :=
  ⟨invOneSubX R, -invOneSubX R, X, by simp, by simp, constantCoeff_X, by simp⟩
/-- Unfolding formula for `phyllotaxisLeftB`. -/
theorem phyllotaxisLeftB_def : (phyllotaxisLeftB R).a = invOneSubX R ∧
    (phyllotaxisLeftB R).g = -invOneSubX R ∧ (phyllotaxisLeftB R).f = X :=
  ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem phyllotaxisLeftB_a : (phyllotaxisLeftB R).a = invOneSubX R := by rfl
@[simp] theorem phyllotaxisLeftB_g : (phyllotaxisLeftB R).g = -invOneSubX R := by rfl
@[simp] theorem phyllotaxisLeftB_f : (phyllotaxisLeftB R).f = X := by rfl

/-- Factorization `phyllotaxisA R = phyllotaxisLeftB R * ofRiordanArray (pascal R)⁻¹`. -/
theorem phyllotaxisA_eq_leftB_mul_inv_pascal : phyllotaxisA R =
    phyllotaxisLeftB R * AlmostRiordanArray.ofRiordanArray (RiordanArray.pascal R)⁻¹ := by
  ext : 1
  · rw [AlmostRiordanArray.mul_a, phyllotaxisLeftB_a, phyllotaxisLeftB_g, phyllotaxisLeftB_f,
      AlmostRiordanArray.ofRiordanArray_a, RiordanArray.inv_pascal_g, ← invOneAddX_def,
      constantCoeff_invOneAddX, one_smul, X_subst, shift_invOneAddX, phyllotaxisA_a,
      show (1 + 2 * X) * invOneSubX R * invOneAddX R = invOneSubX R * ((1 + X) * invOneAddX R) +
        X * invOneSubX R * invOneAddX R by ring, one_add_X_mul_invOneAddX, mul_one]; ring
  · rw [AlmostRiordanArray.mul_g, phyllotaxisLeftB_g, phyllotaxisLeftB_f,
      AlmostRiordanArray.ofRiordanArray_g, RiordanArray.inv_pascal_g, RiordanArray.inv_pascal_f,
      ← invOneAddX_def, shift_X_mul, X_subst, phyllotaxisA_g]; ring
  · rw [AlmostRiordanArray.mul_f, phyllotaxisLeftB_f, AlmostRiordanArray.ofRiordanArray_f,
      RiordanArray.inv_pascal_f, ← invOneAddX_def, X_subst, phyllotaxisA_f]

/-- Matrix form of `phyllotaxisA_eq_leftB_mul_inv_pascal`. -/
theorem toMatrix_phyllotaxisA_eq_leftB_mul_inv_pascal : (phyllotaxisA R).toMatrix =
    (phyllotaxisLeftB R).toMatrix.ltMul (RiordanArray.pascal R)⁻¹.toMatrix := by
  rw [phyllotaxisA_eq_leftB_mul_inv_pascal, AlmostRiordanArray.toMatrix_mul,
    AlmostRiordanArray.toMatrix_ofRiordanArray]

private lemma phyllotaxisA_entry_eq_sum (n k : ℕ) :
    (phyllotaxisA R).toMatrix n k = ∑ l ∈ Finset.range (n + 1),
      (if l = 0 then (1 : R) else -1) * ((RiordanArray.pascal R)⁻¹.entry l k) := by
  rw [toMatrix_phyllotaxisA_eq_leftB_mul_inv_pascal, Matrix.ltMul_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [RiordanArray.toMatrix_apply]; congr 1
  cases l with
  | zero => simp
  | succ l =>
    rw [AlmostRiordanArray.toMatrix_succ, phyllotaxisLeftB_g, phyllotaxisLeftB_f,
      show X * -invOneSubX R * X ^ l = -(X ^ (l + 1) * invOneSubX R) by ring, map_neg,
      coeff_X_pow_mul', ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
      coeff_invOneSubX]; simp

/-- Explicit inverse of the `(m + 1) × (m + 1)` leading principal submatrix of `sigmaTilde R`. -/
theorem inv_leadPrincipal_sigmaTilde (m : ℕ) :
    ((sigmaTilde R).leadPrincipal m)⁻¹ = Matrix.of fun i j : Fin (m + 1) ↦
      if i.1 = 0 then (if j.1 = 0 then 1 else -1) else (if i = j then 1 else 0) := by
  refine Matrix.inv_eq_right_inv ?_; ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true })
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
        show (sigmaTilde R).leadPrincipal m 0 0 * Matrix.of (fun i j : Fin (m + 1) ↦
          if i.1 = 0 then (if j.1 = 0 then (1 : R) else -1) else if i = j then 1 else 0) 0 k = -1
          by simp [hk], Finset.sum_eq_single k (fun j hj hjk ↦ by
            simp [(Finset.mem_erase.mp hj).1, hjk]) (by simp [hk])]
      simp [hk, hk.symm]
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hi, Fin.val_ne_of_ne hji.symm]) (by simp)]
    simp [hi]

private lemma inv_leadPrincipal_pascal (m : ℕ) :
    ((RiordanArray.pascal R).leadPrincipal m)⁻¹ = (RiordanArray.pascal R)⁻¹.leadPrincipal m := by
  refine Matrix.inv_eq_right_inv ?_
  change (RiordanArray.pascal R).leadPrincipal m * (RiordanArray.pascal R)⁻¹.leadPrincipal m = 1
  rw [RiordanArray.leadPrincipal_def, RiordanArray.leadPrincipal_def,
    ← (RiordanArray.pascal R).isLowerTriangular_toMatrix.leadPrincipal_ltMul m,
    (RiordanArray.pascal R).toMatrix_mul_inv, Matrix.leadPrincipal_one]

/-- General leading-principal inverse theorem (row `0`): for every `m : ℕ` and `j : Fin (m + 1)`,
row `0` of `((pascal R).leadPrincipal m * (sigmaTilde R).leadPrincipal m)⁻¹` equals row `m` of
`(phyllotaxisA R).toMatrix`. -/
theorem leadPrincipal_pascal_mul_sigmaTilde_inv_zero (m : ℕ) (j : Fin (m + 1)) :
    (((RiordanArray.pascal R).leadPrincipal m * (sigmaTilde R).leadPrincipal m)⁻¹) 0 j =
      (phyllotaxisA R).toMatrix m j.1 := by
  rw [Matrix.mul_inv_rev, inv_leadPrincipal_pascal, inv_leadPrincipal_sigmaTilde,
    Matrix.mul_apply, Finset.sum_fin_eq_sum_range, phyllotaxisA_entry_eq_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_range.mp hl, ↓reduceDIte, Matrix.of_apply, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, RiordanArray.leadPrincipal_apply]; split_ifs <;> rfl

/-- General leading-principal inverse theorem (rows `1..m`): for `i ≠ 0`, row `i` of
`((pascal R).leadPrincipal m * (sigmaTilde R).leadPrincipal m)⁻¹` equals row `i` of
`(RiordanArray.pascal R)⁻¹.toMatrix`. -/
theorem leadPrincipal_pascal_mul_sigmaTilde_inv_succ (m : ℕ) {i : Fin (m + 1)} (hi : i ≠ 0)
    (j : Fin (m + 1)) :
    (((RiordanArray.pascal R).leadPrincipal m * (sigmaTilde R).leadPrincipal m)⁻¹) i j =
      (RiordanArray.pascal R)⁻¹.toMatrix i.1 j.1 := by
  rw [Matrix.mul_inv_rev, inv_leadPrincipal_pascal, inv_leadPrincipal_sigmaTilde,
    Matrix.mul_apply, Finset.sum_eq_single i (fun l _ hli ↦ by simp [hi, hli.symm]) (by simp)]
  simp [hi]

/-- Concrete `7 × 7` entry witnesses for `phyllotaxisA ℤ`. -/
theorem phyllotaxisA_matrix_witness :
    (phyllotaxisA ℤ).toMatrix 0 0 = 1 ∧ (phyllotaxisA ℤ).toMatrix 1 0 = 2 ∧
      (phyllotaxisA ℤ).toMatrix 1 1 = -1 ∧ (phyllotaxisA ℤ).toMatrix 2 0 = 1 ∧
      (phyllotaxisA ℤ).toMatrix 2 1 = 1 ∧ (phyllotaxisA ℤ).toMatrix 2 2 = -1 ∧
      (phyllotaxisA ℤ).toMatrix 4 2 = -4 ∧ (phyllotaxisA ℤ).toMatrix 5 3 = -7 ∧
      (phyllotaxisA ℤ).toMatrix 6 2 = -9 ∧ (phyllotaxisA ℤ).toMatrix 6 3 = 13 ∧
      (phyllotaxisA ℤ).toMatrix 6 4 = -11 := by
  simp only [phyllotaxisA_entry_eq_sum, RiordanArray.inv_pascal_entry]; decide

end SigmaTildeAndA

/-! ### 4. Factorizations, Diagonal Sums, Inverse, and Square of `A` -/

section FactorizationsAndSquare

variable (R : Type*) [CommRing R]

/-- Left factor `((1 + 2x)/(1 - x²); -1/(1 - x²), x)` in `[1] ⊕ B⁻¹` factorization of `A`. -/
noncomputable def phyllotaxisLeftA : AlmostRiordanArray R :=
  ⟨(1 + 2 * X) * invOneSubX R * invOneAddX R, -(invOneSubX R * invOneAddX R), X,
    by simp, by simp, constantCoeff_X, by simp⟩
/-- Unfolding formula for `phyllotaxisLeftA`. -/
theorem phyllotaxisLeftA_def :
    (phyllotaxisLeftA R).a = (1 + 2 * X) * invOneSubX R * invOneAddX R ∧
      (phyllotaxisLeftA R).g = -(invOneSubX R * invOneAddX R) ∧
      (phyllotaxisLeftA R).f = X := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem phyllotaxisLeftA_a :
    (phyllotaxisLeftA R).a = (1 + 2 * X) * invOneSubX R * invOneAddX R := by rfl
@[simp] theorem phyllotaxisLeftA_g :
    (phyllotaxisLeftA R).g = -(invOneSubX R * invOneAddX R) := by rfl
@[simp] theorem phyllotaxisLeftA_f : (phyllotaxisLeftA R).f = X := by rfl

/-- First factorization: `phyllotaxisA R = phyllotaxisLeftA R * blockOne (pascal R)⁻¹`. -/
theorem phyllotaxisA_eq_leftA_mul_blockOne_inv_pascal : phyllotaxisA R =
    phyllotaxisLeftA R * AlmostRiordanArray.blockOne (RiordanArray.pascal R)⁻¹ := by
  ext : 1
  · simp
  · rw [AlmostRiordanArray.mul_g, phyllotaxisLeftA_g, phyllotaxisLeftA_f,
      AlmostRiordanArray.blockOne_g, RiordanArray.inv_pascal_g, ← invOneAddX_def, X_subst,
      phyllotaxisA_g]; ring
  · rw [AlmostRiordanArray.mul_f, phyllotaxisLeftA_f, AlmostRiordanArray.blockOne_f,
      RiordanArray.inv_pascal_f, ← invOneAddX_def, X_subst, phyllotaxisA_f]

/-- Matrix form of `phyllotaxisA_eq_leftA_mul_blockOne_inv_pascal`. -/
theorem toMatrix_phyllotaxisA_eq_leftA_mul_blockOne_inv_pascal :
    (phyllotaxisA R).toMatrix = (phyllotaxisLeftA R).toMatrix.ltMul
      (blockOneMatrix (RiordanArray.pascal R)⁻¹.toMatrix) := by
  rw [phyllotaxisA_eq_leftA_mul_blockOne_inv_pascal, AlmostRiordanArray.toMatrix_mul,
    AlmostRiordanArray.toMatrix_blockOne]

/-- Triple product factorization `B * ([1] ⊕ -B⁻¹) * B⁻¹ = A`. -/
theorem phyllotaxisA_eq_triple_product :
    phyllotaxisA R = AlmostRiordanArray.ofRiordanArray (RiordanArray.pascal R) *
      AlmostRiordanArray.blockOneNeg (RiordanArray.pascal R)⁻¹ *
      AlmostRiordanArray.ofRiordanArray (RiordanArray.pascal R)⁻¹ := by
  have hleft : AlmostRiordanArray.ofRiordanArray (RiordanArray.pascal R) *
      AlmostRiordanArray.blockOneNeg (RiordanArray.pascal R)⁻¹ = phyllotaxisLeftB R := by
    have hm := mul_inv_cancel (RiordanArray.pascal R)
    have hg : (RiordanArray.pascal R).g *
        ((RiordanArray.pascal R)⁻¹).g.subst (RiordanArray.pascal R).f = 1 := by
      simpa only [RiordanArray.mul_g, RiordanArray.one_g] using congrArg RiordanArray.g hm
    have hf : ((RiordanArray.pascal R)⁻¹).f.subst (RiordanArray.pascal R).f = X := by
      simpa only [RiordanArray.mul_f, RiordanArray.one_f] using congrArg RiordanArray.f hm
    ext : 1
    · simp [RiordanArray.pascal_g]
    · rw [AlmostRiordanArray.mul_g, AlmostRiordanArray.ofRiordanArray_g,
        AlmostRiordanArray.ofRiordanArray_f, AlmostRiordanArray.blockOneNeg_g,
        ← coe_substAlgHom (RiordanArray.pascal R).hasSubst_f, map_neg, coe_substAlgHom,
        phyllotaxisLeftB_g, mul_neg, mul_right_comm (RiordanArray.pascal R).g, hg, one_mul,
        RiordanArray.pascal_f, shift_X_mul]
    · rw [AlmostRiordanArray.mul_f, AlmostRiordanArray.ofRiordanArray_f,
        AlmostRiordanArray.blockOneNeg_f, hf, phyllotaxisLeftB_f]
  rw [hleft, ← phyllotaxisA_eq_leftB_mul_inv_pascal]

/-- Signed Fibonacci sequence `1, 1, -2, 3, -5, 8, -13, 21, -34, 55, -89, ...`. -/
def signedFibSeq : ℕ → ℤ
  | 0 => 1
  | k + 1 => (-1 : ℤ) ^ k * (Nat.fib (k + 2) : ℤ)
/-- Unfolding formula for `signedFibSeq`. -/
theorem signedFibSeq_def : signedFibSeq = fun n ↦ match n with
    | 0 => 1 | k + 1 => (-1 : ℤ) ^ k * (Nat.fib (k + 2) : ℤ) := by rfl
@[simp] theorem signedFibSeq_zero : signedFibSeq 0 = 1 := by rfl
@[simp] theorem signedFibSeq_succ (k : ℕ) :
    signedFibSeq (k + 1) = (-1 : ℤ) ^ k * (Nat.fib (k + 2) : ℤ) := by rfl

/-- Cleared-denominator diagonal-sum generating function of `phyllotaxisA R`. -/
theorem cleared_mk_diagonalSum_phyllotaxisA :
    (1 - 2 * X ^ 2 + X ^ 3) * mk (diagonalSum (phyllotaxisA R).toMatrix) =
      1 + 2 * X - 2 * X ^ 2 := by
  have hd := congrArg ((1 - X) * (1 + X) ^ 2 * ·) (phyllotaxisA R).cleared_mk_diagonalSum
  have hg1 := one_sub_X_mul_invOneSubX R; have hg2 := one_add_X_mul_invOneAddX R
  have hL : (1 - X) * (1 + X) ^ 2 * (1 - X * (phyllotaxisA R).f) =
      (1 + X) * (1 - 2 * X ^ 2 + X ^ 3) := by
    rw [phyllotaxisA_f, show (1 - X) * (1 + X) ^ 2 * (1 - X * (X * invOneAddX R)) =
      (1 - X) * (1 + X) * ((1 + X) - X ^ 2 * ((1 + X) * invOneAddX R)) by ring, hg2]; ring
  have hR : (1 - X) * (1 + X) ^ 2 * ((1 - X * (phyllotaxisA R).f) * (phyllotaxisA R).a +
      X ^ 2 * (phyllotaxisA R).g) = (1 + X) * (1 + 2 * X - 2 * X ^ 2) := by
    rw [phyllotaxisA_a, phyllotaxisA_g, phyllotaxisA_f, show (1 - X) * (1 + X) ^ 2 *
        ((1 - X * (X * invOneAddX R)) * ((1 + 2 * X) * invOneSubX R * invOneAddX R) +
          X ^ 2 * -(invOneSubX R * invOneAddX R ^ 2)) =
      ((1 + X) * invOneAddX R) * ((1 - X) * invOneSubX R) * ((1 + X) - X ^ 2 *
        ((1 + X) * invOneAddX R)) * (1 + 2 * X) - ((1 - X) * invOneSubX R) *
        ((1 + X) * invOneAddX R) ^ 2 * X ^ 2 by ring, hg1, hg2]; ring
  rw [← mul_assoc, hL, hR, mul_assoc] at hd
  exact (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + X : R⟦X⟧)).mul_left_cancel hd

/-- The diagonal sums of `phyllotaxisA ℤ` are the partial sums of `signedFibSeq`. -/
theorem diagonalSum_phyllotaxisA_eq_sum_signedFib (n : ℕ) :
    diagonalSum (phyllotaxisA ℤ).toMatrix n = ∑ k ∈ Finset.range (n + 1), signedFibSeq k := by
  have hs : (1 + X - X ^ 2 : ℤ⟦X⟧) * mk signedFibSeq = 1 + 2 * X - 2 * X ^ 2 := by
    ext k; rcases k with _ | _ | _ | k
    · simp
    · simp [sub_mul, add_mul, coeff_succ_X_mul, coeff_X_pow_mul']
    · rw [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_mk, coeff_succ_X_mul, coeff_mk,
        coeff_X_pow_mul']; simp [Nat.fib_two, two_mul, coeff_X, coeff_X_pow]
      norm_num [Nat.fib_add_two]
    · rw [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_mk, coeff_succ_X_mul, coeff_mk,
        coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ k + 3), coeff_mk,
        show k + 3 - 2 = k + 1 by omega]
      simp only [signedFibSeq_succ, show coeff (k + 3) (1 + 2 * X - 2 * X ^ 2 : ℤ⟦X⟧) = 0 by
        simp [two_mul, coeff_X, coeff_X_pow, show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega]]
      rw [Nat.fib_add_two (n := k + 2), show k + 1 + 2 = k + 2 + 1 by omega, pow_succ', pow_succ',
        Nat.cast_add]; ring
  have hd := cleared_mk_diagonalSum_phyllotaxisA ℤ
  rw [show (1 - 2 * X ^ 2 + X ^ 3 : ℤ⟦X⟧) = (1 + X - X ^ 2) * (1 - X) by ring, mul_assoc] at hd
  have h1 : (1 - X) * mk (diagonalSum (phyllotaxisA ℤ).toMatrix) = mk signedFibSeq :=
    (isUnit_iff_constantCoeff.mpr (by simp) :
      IsUnit (1 + X - X ^ 2 : ℤ⟦X⟧)).mul_left_cancel (hd.trans hs.symm)
  have h2 := congrArg (coeff n) (congrArg (invOneSubX ℤ * ·) h1)
  rw [← mul_assoc, invOneSubX_mul_one_sub_X, one_mul, mul_comm (invOneSubX ℤ), coeff_mk,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (mk signedFibSeq) * coeff j (invOneSubX ℤ)) n] at h2
  rw [h2]; exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_mk, coeff_invOneSubX, mul_one]

/-- Concrete witness for `signedFibSeq` and diagonal sums of `phyllotaxisA ℤ`. -/
theorem signedFibSeq_witness :
    signedFibSeq 0 = 1 ∧ signedFibSeq 1 = 1 ∧ signedFibSeq 2 = -2 ∧ signedFibSeq 3 = 3 ∧
      signedFibSeq 4 = -5 ∧ signedFibSeq 5 = 8 ∧ signedFibSeq 6 = -13 ∧
      signedFibSeq 7 = 21 ∧ signedFibSeq 8 = -34 ∧ signedFibSeq 9 = 55 ∧
      signedFibSeq 10 = -89 ∧ diagonalSum (phyllotaxisA ℤ).toMatrix 0 = 1 ∧
      diagonalSum (phyllotaxisA ℤ).toMatrix 1 = 2 ∧ diagonalSum (phyllotaxisA ℤ).toMatrix 2 = 0 ∧
      diagonalSum (phyllotaxisA ℤ).toMatrix 3 = 3 ∧
      diagonalSum (phyllotaxisA ℤ).toMatrix 4 = -2 ∧
      diagonalSum (phyllotaxisA ℤ).toMatrix 5 = 6 ∧
      diagonalSum (phyllotaxisA ℤ).toMatrix 6 = -7 := by
  simp only [diagonalSum_phyllotaxisA_eq_sum_signedFib, signedFibSeq_def]; decide

/-- Right factor `(1 + x; -1 + x, x)` in `A⁻¹ = B * (1 + x; -1 + x, x)`. -/
noncomputable def phyllotaxisAInvRhs : AlmostRiordanArray R :=
  ⟨1 + X, -1 + X, X, by simp, by simp, constantCoeff_X, by simp⟩
/-- Unfolding formula for `phyllotaxisAInvRhs`. -/
theorem phyllotaxisAInvRhs_def : (phyllotaxisAInvRhs R).a = 1 + X ∧
    (phyllotaxisAInvRhs R).g = -1 + X ∧ (phyllotaxisAInvRhs R).f = X := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem phyllotaxisAInvRhs_a : (phyllotaxisAInvRhs R).a = 1 + X := by rfl
@[simp] theorem phyllotaxisAInvRhs_g : (phyllotaxisAInvRhs R).g = -1 + X := by rfl
@[simp] theorem phyllotaxisAInvRhs_f : (phyllotaxisAInvRhs R).f = X := by rfl

/-- Factorization `(phyllotaxisA R)⁻¹ = ofRiordanArray (pascal R) * phyllotaxisAInvRhs R`. -/
theorem inv_phyllotaxisA_eq : (phyllotaxisA R)⁻¹ =
    AlmostRiordanArray.ofRiordanArray (RiordanArray.pascal R) * phyllotaxisAInvRhs R := by
  refine (_root_.eq_inv_of_mul_eq_one_right ?_).symm
  rw [phyllotaxisA_eq_leftB_mul_inv_pascal, mul_assoc (phyllotaxisLeftB R),
    ← mul_assoc (AlmostRiordanArray.ofRiordanArray (RiordanArray.pascal R)⁻¹),
    ← AlmostRiordanArray.ofRiordanArray_mul, inv_mul_cancel,
    AlmostRiordanArray.ofRiordanArray_one, one_mul]
  ext : 1
  · rw [AlmostRiordanArray.mul_a, phyllotaxisAInvRhs_a, map_add, constantCoeff_one,
      constantCoeff_X, add_zero, phyllotaxisLeftB_a, one_smul, phyllotaxisLeftB_g,
      phyllotaxisLeftB_f, shift_add, shift_one, shift_X, zero_add, subst_one, mul_one,
      AlmostRiordanArray.one_a, show invOneSubX R + X * -invOneSubX R =
        (1 - X) * invOneSubX R by ring, one_sub_X_mul_invOneSubX]
  · rw [AlmostRiordanArray.mul_g, phyllotaxisLeftB_g, phyllotaxisLeftB_f,
      phyllotaxisAInvRhs_g, X_subst, AlmostRiordanArray.one_g,
      show -invOneSubX R * (-1 + X) = (1 - X) * invOneSubX R by ring, one_sub_X_mul_invOneSubX]
  · rw [AlmostRiordanArray.mul_f, phyllotaxisLeftB_f, phyllotaxisAInvRhs_f, X_subst,
      AlmostRiordanArray.one_f]

/-- Matrix form of `inv_phyllotaxisA_eq`. -/
theorem toMatrix_inv_phyllotaxisA_eq : ((phyllotaxisA R)⁻¹).toMatrix =
    (RiordanArray.pascal R).toMatrix.ltMul (phyllotaxisAInvRhs R).toMatrix := by
  rw [inv_phyllotaxisA_eq, AlmostRiordanArray.toMatrix_mul,
    AlmostRiordanArray.toMatrix_ofRiordanArray]

/-- Concrete `6 × 6` entry witnesses for `(phyllotaxisA ℤ)⁻¹`. -/
theorem inv_phyllotaxisA_matrix_witness :
    ((phyllotaxisA ℤ)⁻¹).toMatrix 0 0 = 1 ∧ ((phyllotaxisA ℤ)⁻¹).toMatrix 1 0 = 2 ∧
      ((phyllotaxisA ℤ)⁻¹).toMatrix 1 1 = -1 ∧ ((phyllotaxisA ℤ)⁻¹).toMatrix 3 1 = 0 ∧
      ((phyllotaxisA ℤ)⁻¹).toMatrix 3 2 = -2 ∧ ((phyllotaxisA ℤ)⁻¹).toMatrix 4 1 = 2 ∧
      ((phyllotaxisA ℤ)⁻¹).toMatrix 5 0 = 6 ∧ ((phyllotaxisA ℤ)⁻¹).toMatrix 5 1 = 5 ∧
      ((phyllotaxisA ℤ)⁻¹).toMatrix 5 3 = -5 ∧ ((phyllotaxisA ℤ)⁻¹).toMatrix 5 4 = -4 ∧
      ((phyllotaxisA ℤ)⁻¹).toMatrix 5 5 = -1 := by
  have hcol : ∀ n k, ((phyllotaxisA ℤ)⁻¹).toMatrix n k = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℤ) * match k with
        | 0 => if j = 0 ∨ j = 1 then 1 else 0
        | k + 1 => if j = k + 1 then -1 else if j = k + 2 then 1 else 0 := fun n k ↦ by
    rw [toMatrix_inv_phyllotaxisA_eq, Matrix.ltMul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RiordanArray.toMatrix_apply, RiordanArray.pascal_entry]; congr 1
    rcases k with _ | k
    · rw [AlmostRiordanArray.toMatrix_zero, phyllotaxisAInvRhs_a, map_add, coeff_one, coeff_X]
      rcases j with _ | _ | j <;> simp
    · rw [AlmostRiordanArray.toMatrix_succ, phyllotaxisAInvRhs_g, phyllotaxisAInvRhs_f,
        show (X * (-1 + X) * X ^ k : ℤ⟦X⟧) = X ^ (k + 2) - X ^ (k + 1) by ring, map_sub,
        coeff_X_pow, coeff_X_pow]; dsimp only; split_ifs <;> omega
  simp only [hcol]; decide

/-- The diagonal sums of `(phyllotaxisA ℤ)⁻¹` are `F_n + 1`. -/
theorem diagonalSum_inv_phyllotaxisA_eq_fib_add_one (n : ℕ) :
    diagonalSum ((phyllotaxisA ℤ)⁻¹).toMatrix n = (Nat.fib n : ℤ) + 1 := by
  have hc := one_sub_X_mul_invOneSubX ℤ
  have hs : HasSubst (X * invOneSubX ℤ) := by
    rw [← RiordanArray.pascal_f]; exact (RiordanArray.pascal ℤ).hasSubst_f
  have hAinv_a : ((phyllotaxisA ℤ)⁻¹).a = invOneSubX ℤ ^ 2 := by
    rw [inv_phyllotaxisA_eq, AlmostRiordanArray.mul_a, AlmostRiordanArray.ofRiordanArray_a,
      AlmostRiordanArray.ofRiordanArray_g, AlmostRiordanArray.ofRiordanArray_f,
      phyllotaxisAInvRhs_a, RiordanArray.pascal_g, RiordanArray.pascal_f, shift_X_mul, map_add,
      constantCoeff_one, constantCoeff_X, add_zero, Algebra.smul_def, map_one, one_mul,
      shift_add, shift_one, shift_X, zero_add, subst_one, mul_one,
      show invOneSubX ℤ + X * (invOneSubX ℤ * invOneSubX ℤ) =
        invOneSubX ℤ * ((1 - X) * invOneSubX ℤ + X * invOneSubX ℤ) by rw [hc]; ring]; ring
  have hAinv_g : ((phyllotaxisA ℤ)⁻¹).g = (2 * X - 1) * invOneSubX ℤ ^ 3 := by
    rw [inv_phyllotaxisA_eq, AlmostRiordanArray.mul_g, AlmostRiordanArray.ofRiordanArray_g,
      AlmostRiordanArray.ofRiordanArray_f, phyllotaxisAInvRhs_g, RiordanArray.pascal_g,
      RiordanArray.pascal_f, shift_X_mul, ← coe_substAlgHom hs, map_add, map_neg, map_one,
      coe_substAlgHom, subst_X hs, show (-1 : ℤ⟦X⟧) + X * invOneSubX ℤ =
        -((1 - X) * invOneSubX ℤ) + X * invOneSubX ℤ by rw [hc]]; ring
  have hAinv_f : ((phyllotaxisA ℤ)⁻¹).f = X * invOneSubX ℤ := by
    rw [inv_phyllotaxisA_eq, AlmostRiordanArray.mul_f, AlmostRiordanArray.ofRiordanArray_f,
      phyllotaxisAInvRhs_f, subst_X (RiordanArray.pascal ℤ).hasSubst_f, RiordanArray.pascal_f]
  have hcleared : (1 - X) * (1 - X - X ^ 2) * mk (diagonalSum ((phyllotaxisA ℤ)⁻¹).toMatrix) =
      1 - 2 * X ^ 2 := by
    have hmul := congrArg ((1 - X) ^ 3 * ·) ((phyllotaxisA ℤ)⁻¹).cleared_mk_diagonalSum
    rw [hAinv_a, hAinv_g, hAinv_f, ← mul_assoc, show (1 - X) ^ 3 * (1 - X * (X * invOneSubX ℤ)) =
        (1 - X) ^ 2 * ((1 - X) - X ^ 2 * ((1 - X) * invOneSubX ℤ)) by ring,
      show (1 - X) ^ 3 * ((1 - X * (X * invOneSubX ℤ)) * invOneSubX ℤ ^ 2 + X ^ 2 * ((2 * X - 1) *
        invOneSubX ℤ ^ 3)) = (1 - X) * ((1 - X) * invOneSubX ℤ) ^ 2 + X ^ 2 * (2 * X - 2) *
        ((1 - X) * invOneSubX ℤ) ^ 3 by ring, hc, mul_one, one_pow] at hmul
    exact (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 - X : ℤ⟦X⟧)).mul_left_cancel (by
      rw [show (1 - X) * ((1 - X) * (1 - X - X ^ 2) *
        mk (diagonalSum ((phyllotaxisA ℤ)⁻¹).toMatrix)) = (1 - X) ^ 2 * (1 - X - X ^ 2) *
          mk (diagonalSum ((phyllotaxisA ℤ)⁻¹).toMatrix) by ring, hmul]; ring)
  have hfib0 : (1 - X - X ^ 2 : ℤ⟦X⟧) * mk (fun k ↦ (Nat.fib k : ℤ)) = X := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp [sub_mul, coeff_succ_X_mul, coeff_X_pow_mul']
    · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_mk, coeff_succ_X_mul, coeff_mk,
        coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ k + 2), coeff_mk,
        show k + 2 - 2 = k by omega, coeff_X, ite_eq_right (by omega : k + 2 ≠ 1),
        Nat.fib_add_two, Nat.cast_add]; ring
  have hfib : (1 - X) * (1 - X - X ^ 2) * mk (fun k ↦ (Nat.fib k : ℤ) + 1) = 1 - 2 * X ^ 2 := by
    rw [show mk (fun k ↦ (Nat.fib k : ℤ) + 1) = mk (fun k ↦ (Nat.fib k : ℤ)) + invOneSubX ℤ by
      ext k; simp, mul_add, mul_assoc, hfib0, show (1 - X) * (1 - X - X ^ 2) * invOneSubX ℤ =
        (1 - X - X ^ 2) * ((1 - X) * invOneSubX ℤ) by ring, hc, mul_one]; ring
  simpa only [coeff_mk] using congrArg (coeff n) ((isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit ((1 - X) * (1 - X - X ^ 2) : ℤ⟦X⟧)).mul_left_cancel (hcleared.trans hfib.symm))

/-- The Riordan array `B = (1/(1 - x²), x/(1 + x))` in `A = B * C`. -/
noncomputable def phyllotaxisB : RiordanArray R :=
  ⟨invOneSubX R * invOneAddX R, X * invOneAddX R, by simp, by simp, by simp [coeff_succ_X_mul]⟩
/-- Unfolding formula for `phyllotaxisB`. -/
theorem phyllotaxisB_def : (phyllotaxisB R).g = invOneSubX R * invOneAddX R ∧
    (phyllotaxisB R).f = X * invOneAddX R := ⟨by rfl, by rfl⟩
@[simp] theorem phyllotaxisB_g : (phyllotaxisB R).g = invOneSubX R * invOneAddX R := by rfl
@[simp] theorem phyllotaxisB_f : (phyllotaxisB R).f = X * invOneAddX R := by rfl

/-- The involutive almost Riordan array `C = ((1 + x)/(1 - x); -1, x)`. -/
noncomputable def phyllotaxisC : AlmostRiordanArray R :=
  ⟨(1 + X) * invOneSubX R, -1, X, by simp, by simp, constantCoeff_X, by simp⟩
/-- Unfolding formula for `phyllotaxisC`. -/
theorem phyllotaxisC_def : (phyllotaxisC R).a = (1 + X) * invOneSubX R ∧
    (phyllotaxisC R).g = -1 ∧ (phyllotaxisC R).f = X := ⟨by rfl, by rfl, by rfl⟩
@[simp] theorem phyllotaxisC_a : (phyllotaxisC R).a = (1 + X) * invOneSubX R := by rfl
@[simp] theorem phyllotaxisC_g : (phyllotaxisC R).g = -1 := by rfl
@[simp] theorem phyllotaxisC_f : (phyllotaxisC R).f = X := by rfl

/-- `C` is an involution: `C ^ 2 = 1`. -/
theorem phyllotaxisC_sq : phyllotaxisC R ^ 2 = 1 := by
  rw [sq]; ext : 1
  · rw [AlmostRiordanArray.mul_a, phyllotaxisC_a, phyllotaxisC_g, phyllotaxisC_f, X_subst,
      AlmostRiordanArray.one_a]
    have hc : constantCoeff ((1 + X) * invOneSubX R) = 1 := by simp
    have h := X_mul_shift_add_C ((1 + X) * invOneSubX R)
    rw [hc, map_one] at h; rw [hc, one_smul]; nth_rw 1 [← h]; ring
  · simp [X_subst]
  · simp [X_subst]

private lemma invOneSubX_subst_X_invOneAddX :
    (invOneSubX R).subst (X * invOneAddX R) = 1 + X := by
  rw [invOneSubX_def, show (mk fun _ : ℕ ↦ (1 : R)) = mk fun n ↦ (-(-1 : R)) ^ n by ext n; simp]
  refine invOneAddC_subst_eq (by simp) ?_
  rw [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg,
    show (1 - X * invOneAddX R) * (1 + X) = (1 + X) - X * (invOneAddX R * (1 + X)) by ring,
    invOneAddX_mul_one_add_X, mul_one]; ring

private lemma invOneAddX_subst_X_invOneAddX :
    (invOneAddX R).subst (X * invOneAddX R) = (1 + X) * invOneAddTwoX R := by
  nth_rw 2 [invOneAddX_def]; refine invOneAddC_subst_eq (by simp) ?_
  rw [map_one, one_mul, show (1 + X * invOneAddX R) * ((1 + X) * invOneAddTwoX R) =
    ((1 + X) + X * (invOneAddX R * (1 + X))) * invOneAddTwoX R by ring,
    invOneAddX_mul_one_add_X, mul_one,
    show (1 + X + X) * invOneAddTwoX R = (1 + 2 * X) * invOneAddTwoX R by ring,
    one_add_two_X_mul_invOneAddTwoX]

private lemma shift_phyllotaxisA_a :
    shift (phyllotaxisA R).a = (2 + X) * invOneSubX R * invOneAddX R := by
  have hX : (phyllotaxisA R).a =
      X * ((2 + X) * invOneSubX R * invOneAddX R) + C (constantCoeff (phyllotaxisA R).a) := by
    rw [phyllotaxisA_a, show constantCoeff ((1 + 2 * X) * invOneSubX R * invOneAddX R) = 1 by
      simp, map_one, show (1 + 2 * X) * invOneSubX R * invOneAddX R = (2 * X + X ^ 2) *
        invOneSubX R * invOneAddX R + ((1 - X) * invOneSubX R) * ((1 + X) * invOneAddX R) by ring,
      one_sub_X_mul_invOneSubX, one_add_X_mul_invOneAddX, mul_one]; ring
  simpa only [shift_add, shift_X_mul, shift_C, add_zero] using congrArg shift hX

/-- Factorization `phyllotaxisA R = ofRiordanArray (phyllotaxisB R) * phyllotaxisC R`. -/
theorem phyllotaxisA_eq_B_mul_C :
    phyllotaxisA R = AlmostRiordanArray.ofRiordanArray (phyllotaxisB R) * phyllotaxisC R := by
  have hs : HasSubst (X * invOneAddX R) := (phyllotaxisB R).hasSubst_f
  have hshiftC : shift ((1 + X) * invOneSubX R) = 2 * invOneSubX R := by
    ext n; simp [add_mul, two_mul]
  ext : 1
  · rw [AlmostRiordanArray.mul_a, AlmostRiordanArray.ofRiordanArray_a,
      AlmostRiordanArray.ofRiordanArray_g, AlmostRiordanArray.ofRiordanArray_f, phyllotaxisB_g,
      phyllotaxisB_f, shift_X_mul, phyllotaxisC_a, show constantCoeff ((1 + X) * invOneSubX R) = 1
        by simp, one_smul, hshiftC, ← coe_substAlgHom hs, map_mul, map_ofNat, coe_substAlgHom,
      invOneSubX_subst_X_invOneAddX, phyllotaxisA_a, show invOneSubX R * invOneAddX R + X *
        (invOneSubX R * invOneAddX R * invOneAddX R) * (2 * (1 + X)) = invOneSubX R * invOneAddX R
        + 2 * X * invOneSubX R * invOneAddX R * (invOneAddX R * (1 + X)) by ring,
      invOneAddX_mul_one_add_X, mul_one]; ring
  · simp [← coe_substAlgHom hs]; ring
  · simp [subst_X hs]

/-- The Riordan array `((1 + x)/((1 - x)(1 + 2x)), x/(1 + 2x))`. -/
noncomputable def phyllotaxisASq : RiordanArray R :=
  ⟨(1 + X) * invOneSubX R * invOneAddTwoX R, X * invOneAddTwoX R, by simp, by simp,
    by simp [coeff_succ_X_mul]⟩
/-- Unfolding formula for `phyllotaxisASq`. -/
theorem phyllotaxisASq_def : (phyllotaxisASq R).g = (1 + X) * invOneSubX R * invOneAddTwoX R ∧
    (phyllotaxisASq R).f = X * invOneAddTwoX R := ⟨by rfl, by rfl⟩
@[simp] theorem phyllotaxisASq_g :
    (phyllotaxisASq R).g = (1 + X) * invOneSubX R * invOneAddTwoX R := by rfl
@[simp] theorem phyllotaxisASq_f : (phyllotaxisASq R).f = X * invOneAddTwoX R := by rfl

/-- The square of `phyllotaxisA R` equals `ofRiordanArray (phyllotaxisASq R)`. -/
theorem phyllotaxisA_sq :
    phyllotaxisA R ^ 2 = AlmostRiordanArray.ofRiordanArray (phyllotaxisASq R) := by
  have hs : HasSubst (X * invOneAddX R) := (phyllotaxisA R).hasSubst_f
  have h1s := invOneSubX_subst_X_invOneAddX R; have h1a := invOneAddX_subst_X_invOneAddX R
  have hi := invOneAddX_mul_one_add_X R; have h2 := one_add_two_X_mul_invOneAddTwoX R
  rw [sq]; ext : 1
  · rw [AlmostRiordanArray.mul_a, AlmostRiordanArray.ofRiordanArray_a, phyllotaxisASq_g,
      shift_phyllotaxisA_a, phyllotaxisA_a, phyllotaxisA_g, phyllotaxisA_f, subst_mul hs,
      subst_mul hs, ← coe_substAlgHom hs, map_add, map_ofNat, coe_substAlgHom, subst_X hs, h1s,
      h1a, show constantCoeff ((1 + 2 * X) * invOneSubX R * invOneAddX R) = 1 by simp, one_smul]
    calc (1 + 2 * X) * invOneSubX R * invOneAddX R + X * -(invOneSubX R * invOneAddX R ^ 2) *
          ((2 + X * invOneAddX R) * (1 + X) * ((1 + X) * invOneAddTwoX R))
        = (1 + 2 * X) * invOneSubX R * invOneAddX R * ((1 + 2 * X) * invOneAddTwoX R) -
            X * invOneSubX R * invOneAddX R * (invOneAddX R * (1 + X)) * (2 * (1 + X) +
            X * (invOneAddX R * (1 + X))) * invOneAddTwoX R := by rw [h2, mul_one]; ring
      _ = ((1 + 2 * X) ^ 2 - X * (2 + 3 * X)) * invOneSubX R * invOneAddX R *
            invOneAddTwoX R := by rw [hi, mul_one]; ring
      _ = (1 + X) * invOneSubX R * ((1 + X) * invOneAddX R) * invOneAddTwoX R := by ring
      _ = (1 + X) * invOneSubX R * invOneAddTwoX R := by rw [one_add_X_mul_invOneAddX, mul_one]
  · rw [AlmostRiordanArray.mul_g, AlmostRiordanArray.ofRiordanArray_g, phyllotaxisASq_g,
      phyllotaxisASq_f, shift_X_mul, phyllotaxisA_g, phyllotaxisA_f, ← coe_substAlgHom hs,
      map_neg, map_mul, map_pow, coe_substAlgHom, h1s, h1a,
      show -(invOneSubX R * invOneAddX R ^ 2) * -((1 + X) * ((1 + X) * invOneAddTwoX R) ^ 2) =
        invOneSubX R * (invOneAddX R * (1 + X)) ^ 2 * (1 + X) * invOneAddTwoX R ^ 2 by ring,
      hi, one_pow, mul_one]; ring
  · rw [AlmostRiordanArray.mul_f, AlmostRiordanArray.ofRiordanArray_f, phyllotaxisASq_f,
      phyllotaxisA_f, subst_mul hs, subst_X hs, h1a, mul_assoc X, ← mul_assoc (invOneAddX R), hi,
      one_mul]

/-- The sequence array `(1/(1 - 2x), x)` of `2 ^ n`. -/
noncomputable def seqTwoArray : RiordanArray R :=
  ⟨invOneSubTwoX R, X, by simp, constantCoeff_X, by simp⟩
/-- Unfolding formula for `seqTwoArray`. -/
theorem seqTwoArray_def :
    (seqTwoArray R).g = invOneSubTwoX R ∧ (seqTwoArray R).f = X := ⟨by rfl, by rfl⟩
@[simp] theorem seqTwoArray_g : (seqTwoArray R).g = invOneSubTwoX R := by rfl
@[simp] theorem seqTwoArray_f : (seqTwoArray R).f = X := by rfl

/-- Triple Riordan identity `phyllotaxisASq R = (pascal R)⁻¹ * seqTwoArray R * (pascal R)⁻¹`. -/
theorem phyllotaxisASq_eq_inv_pascal_mul :
    phyllotaxisASq R = (RiordanArray.pascal R)⁻¹ * seqTwoArray R * (RiordanArray.pascal R)⁻¹ := by
  have hs0 := ((RiordanArray.pascal R)⁻¹).hasSubst_f
  have hs : HasSubst (X * invOneAddX R) := by
    rwa [RiordanArray.inv_pascal_f, ← invOneAddX_def] at hs0
  have hsub2 :
      (invOneSubTwoX R).subst ((RiordanArray.pascal R)⁻¹).f = (1 + X) * invOneSubX R := by
    rw [invOneSubTwoX_def, show (mk fun n ↦ (2 : R) ^ n) = mk fun n ↦ (-(-2 : R)) ^ n by
      ext n; simp]
    refine invOneAddC_subst_eq ((RiordanArray.pascal R)⁻¹).constantCoeff_f ?_
    rw [map_neg, map_ofNat, neg_mul, ← sub_eq_add_neg, RiordanArray.inv_pascal_f,
      ← invOneAddX_def, show (1 - 2 * (X * invOneAddX R)) * ((1 + X) * invOneSubX R) =
        ((1 + X) - 2 * X * (invOneAddX R * (1 + X))) * invOneSubX R by ring,
      invOneAddX_mul_one_add_X, mul_one, show (1 + X - 2 * X) * invOneSubX R =
        (1 - X) * invOneSubX R by ring, one_sub_X_mul_invOneSubX]
  have hsuba : (invOneAddX R).subst ((RiordanArray.pascal R)⁻¹).f = (1 + X) * invOneAddTwoX R :=
    by rw [RiordanArray.inv_pascal_f, ← invOneAddX_def]; exact invOneAddX_subst_X_invOneAddX R
  symm; ext : 1
  · rw [RiordanArray.mul_g, RiordanArray.mul_g, RiordanArray.mul_f, seqTwoArray_g, seqTwoArray_f,
      subst_X hs0, hsub2, RiordanArray.inv_pascal_g, ← invOneAddX_def, hsuba, phyllotaxisASq_g,
      show invOneAddX R * ((1 + X) * invOneSubX R) * ((1 + X) * invOneAddTwoX R) =
        (invOneAddX R * (1 + X)) * ((1 + X) * invOneSubX R * invOneAddTwoX R) by ring,
      invOneAddX_mul_one_add_X, one_mul]
  · rw [RiordanArray.mul_f, RiordanArray.mul_f, seqTwoArray_f, subst_X hs0,
      RiordanArray.inv_pascal_f, ← invOneAddX_def, subst_mul hs, subst_X hs,
      invOneAddX_subst_X_invOneAddX, phyllotaxisASq_f, mul_assoc X, ← mul_assoc (invOneAddX R),
      invOneAddX_mul_one_add_X, one_mul]

/-- Triple product identity `phyllotaxisA R ^ 2 = ofRiordanArray (B⁻¹ * seqTwoArray * B⁻¹)`. -/
theorem phyllotaxisA_sq_eq_inv_pascal_mul : phyllotaxisA R ^ 2 = AlmostRiordanArray.ofRiordanArray
    ((RiordanArray.pascal R)⁻¹ * seqTwoArray R * (RiordanArray.pascal R)⁻¹) := by
  rw [phyllotaxisA_sq, phyllotaxisASq_eq_inv_pascal_mul]

/-- Disproof witness over `ℤ` for the displayed sign typo `(1 - 2x)` in `A^2`. -/
theorem phyllotaxisA_sq_typo_ne_int :
    (1 + X) * invOneSubX ℤ * invOneSubTwoX ℤ ≠ ((phyllotaxisA ℤ) ^ 2).a := by
  intro h; have hc := congrArg (coeff 1) h
  rw [phyllotaxisA_sq, AlmostRiordanArray.ofRiordanArray_a, phyllotaxisASq_g] at hc
  have hc1 : ∀ u : ℤ⟦X⟧, coeff 1 ((1 + X) * invOneSubX ℤ * u) = coeff 1 u + 2 * coeff 0 u :=
    fun u ↦ by rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i ((1 + X) * invOneSubX ℤ) * coeff j u) 1, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [add_mul, coeff_succ_X_mul]
  simp only [hc1, coeff_invOneSubTwoX, coeff_invOneAddTwoX] at hc; norm_num at hc

end FactorizationsAndSquare

/-! ### 5. Production Matrix `\overline{A}`, Conjecture Proof, and `Q` -/

section ProductionMatrixAndConjecture

private lemma coeff_finset_sum {S ι : Type*} [Semiring S] (s : Finset ι)
    (f : ι → Polynomial S) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change (Polynomial.lcoeff S k) _ = _; rw [map_sum]; rfl

variable (R : Type*) [CommRing R]

private noncomputable def phyllotaxisGRow : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ j ∈ Finset.range (n + 1),
      phyllotaxisGRow n j * shiftRowMatrix (phyllotaxisA R).toMatrix j k

/-- The infinite lower-triangular matrix `G` generated by `\overline{A} = shiftRowMatrix A`. -/
noncomputable def phyllotaxisG : Matrix ℕ ℕ R := Matrix.of (phyllotaxisGRow R)
/-- Unfolding formula for `phyllotaxisG`. -/
theorem phyllotaxisG_def : (∀ k, phyllotaxisG R 0 k = if k = 0 then 1 else 0) ∧
    (∀ n k, phyllotaxisG R (n + 1) k = ∑ j ∈ Finset.range (n + 1),
      phyllotaxisG R n j * shiftRowMatrix (phyllotaxisA R).toMatrix j k) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem phyllotaxisG_zero (k : ℕ) : phyllotaxisG R 0 k = if k = 0 then 1 else 0 := by rfl
@[simp] theorem phyllotaxisG_succ (n k : ℕ) :
    phyllotaxisG R (n + 1) k = ∑ j ∈ Finset.range (n + 1),
      phyllotaxisG R n j * shiftRowMatrix (phyllotaxisA R).toMatrix j k := by rfl
/-- Entries strictly above the main diagonal of `phyllotaxisG R` vanish. -/
theorem phyllotaxisG_eq_zero_of_lt {n k : ℕ} (h : n < k) : phyllotaxisG R n k = 0 := by
  induction n generalizing k with
  | zero => rw [phyllotaxisG_zero, ite_eq_right (Nat.ne_of_gt h)]
  | succ n _ =>
    rw [phyllotaxisG_succ]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [shiftRowMatrix_apply, (phyllotaxisA R).toMatrix_eq_zero_of_lt
      (by have := Finset.mem_range.mp hj; omega : j + 1 < k), mul_zero]
/-- `phyllotaxisG R` is lower triangular. -/
theorem isLowerTriangular_phyllotaxisG : (phyllotaxisG R).IsLowerTriangular :=
  fun _ _ hij ↦ phyllotaxisG_eq_zero_of_lt R (OrderDual.toDual_lt_toDual.mp hij)
/-- Every diagonal entry `(n + 1, n + 1)` of `phyllotaxisA R` equals `-1`. -/
theorem phyllotaxisA_diag_succ (n : ℕ) : (phyllotaxisA R).toMatrix (n + 1) (n + 1) = -1 := by
  rw [AlmostRiordanArray.toMatrix_succ, mul_assoc, coeff_succ_X_mul]
  simpa only [RiordanArray.entry_def, AlmostRiordanArray.toRiordanArray_g,
    AlmostRiordanArray.toRiordanArray_f] using show (phyllotaxisA R).toRiordanArray.entry n n =
      (-1 : R) by simp [RiordanArray.entry_diag, coeff_succ_X_mul]
/-- Diagonal entries of `phyllotaxisG R` are `(-1) ^ n`. -/
@[simp] theorem phyllotaxisG_diag (n : ℕ) : phyllotaxisG R n n = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [phyllotaxisG_succ, Finset.sum_range_succ, ih, shiftRowMatrix_apply,
      phyllotaxisA_diag_succ, pow_succ, Finset.sum_eq_zero (fun j hj ↦ by
        rw [shiftRowMatrix_apply, (phyllotaxisA R).toMatrix_eq_zero_of_lt
          (Nat.succ_lt_succ (Finset.mem_range.mp hj)), mul_zero]), zero_add]
/-- Production matrix identity `G.ltMul (shiftRowMatrix A) = shiftRowMatrix G`. -/
theorem phyllotaxisG_ltMul_shiftRow_A : (phyllotaxisG R).ltMul
    (shiftRowMatrix (phyllotaxisA R).toMatrix) = shiftRowMatrix (phyllotaxisG R) := by
  ext n k; rw [Matrix.ltMul_apply, shiftRowMatrix_apply, phyllotaxisG_succ]
/-- Concrete `6 × 6` entry witnesses for `phyllotaxisG ℤ`. -/
theorem phyllotaxisG_matrix_witness :
    phyllotaxisG ℤ 0 0 = 1 ∧ phyllotaxisG ℤ 1 0 = 2 ∧ phyllotaxisG ℤ 1 1 = -1 ∧
      phyllotaxisG ℤ 2 0 = 3 ∧ phyllotaxisG ℤ 2 1 = -3 ∧ phyllotaxisG ℤ 2 2 = 1 ∧
      phyllotaxisG ℤ 3 0 = 5 ∧ phyllotaxisG ℤ 3 1 = -8 ∧ phyllotaxisG ℤ 3 2 = 5 ∧
      phyllotaxisG ℤ 4 0 = 11 ∧ phyllotaxisG ℤ 4 1 = -25 ∧ phyllotaxisG ℤ 4 2 = 22 ∧
      phyllotaxisG ℤ 5 0 = 35 ∧ phyllotaxisG ℤ 5 1 = -99 ∧ phyllotaxisG ℤ 5 2 = 107 := by
  simp only [phyllotaxisG_succ, phyllotaxisG_zero, shiftRowMatrix_apply,
    phyllotaxisA_entry_eq_sum, RiordanArray.inv_pascal_entry, Finset.sum_range_succ,
    Finset.sum_range_zero]; decide

/-- The `n`-th row polynomial `P_n(x) = ∑ k ≤ n, G_{n, k} x ^ k` of `phyllotaxisG R`. -/
noncomputable def phyllotaxisRowPoly (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (phyllotaxisG R n k) * Polynomial.X ^ k
/-- Unfolding formula for `phyllotaxisRowPoly`. -/
theorem phyllotaxisRowPoly_def (n : ℕ) : phyllotaxisRowPoly R n =
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (phyllotaxisG R n k) * Polynomial.X ^ k := by rfl
/-- Coefficient extraction for `phyllotaxisRowPoly`. -/
@[simp] theorem coeff_phyllotaxisRowPoly (n k : ℕ) :
    (phyllotaxisRowPoly R n).coeff k = phyllotaxisG R n k := by
  rw [phyllotaxisRowPoly_def, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (phyllotaxisG_eq_zero_of_lt R (Nat.lt_of_not_ge (Nat.lt_succ_iff.not.mp h))).symm
/-- Concrete witness for the first five row polynomials `P_0, …, P_4` over `ℤ`. -/
theorem phyllotaxisRowPoly_witness :
    phyllotaxisRowPoly ℤ 0 = 1 ∧ phyllotaxisRowPoly ℤ 1 = 2 - Polynomial.X ∧
      phyllotaxisRowPoly ℤ 2 = Polynomial.X ^ 2 - 3 * Polynomial.X + 3 ∧
      phyllotaxisRowPoly ℤ 3 = -Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 - 8 * Polynomial.X + 5 ∧
      phyllotaxisRowPoly ℤ 4 = Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 22 * Polynomial.X ^ 2 -
        25 * Polynomial.X + 11 := by
  have h43 : phyllotaxisG ℤ 4 3 = -8 := by simp only [phyllotaxisG_succ, phyllotaxisG_zero,
    shiftRowMatrix_apply, phyllotaxisA_entry_eq_sum, RiordanArray.inv_pascal_entry,
    Finset.sum_range_succ, Finset.sum_range_zero]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [phyllotaxisRowPoly_def, Finset.sum_range_succ,
    Finset.sum_range_zero, phyllotaxisG_matrix_witness, phyllotaxisG_diag, h43, map_neg,
    map_one, map_pow, map_ofNat, pow_zero, pow_one, mul_one, zero_add] <;> ring

private noncomputable def phyllotaxisAbarRowPoly (k : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range (k + 2),
    Polynomial.C ((phyllotaxisA R).toMatrix (k + 1) j) * Polynomial.X ^ j

private noncomputable def phyllotaxisStepOp (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k) * phyllotaxisAbarRowPoly R k

private lemma two_sub_X_mul_phyllotaxisAbarRowPoly (k : ℕ) :
    (2 - Polynomial.X) * phyllotaxisAbarRowPoly R k =
      (3 - 2 * Polynomial.X) + (1 - Polynomial.X) ^ 2 * (Polynomial.X - 1) ^ k := by
  let fMap : R →+* Polynomial R := Polynomial.C; let xP : Polynomial R := Polynomial.X
  let geom : (Polynomial R)⟦X⟧ := mk fun m ↦ (-(1 - xP)) ^ m
  have hgeom : (1 + C (1 - xP) * X) * geom = 1 := invOneAddC_mul (Polynomial R) (1 - xP)
  let aS := (shift (phyllotaxisA R).a).map fMap; let gS := (phyllotaxisA R).g.map fMap
  let fS := (phyllotaxisA R).f.map fMap
  have hXf0 : constantCoeff (C xP * fS) = 0 := by rw [map_mul, ← coeff_zero_eq_constantCoeff_apply
    fS, coeff_map, coeff_zero_eq_constantCoeff_apply, (phyllotaxisA R).constantCoeff_f, map_zero,
    mul_zero]
  have hgen : mk (phyllotaxisAbarRowPoly R) =
      aS + C xP * (gS * (invOneSubX (Polynomial R)).subst (C xP * fS)) := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [coeff_mk, map_add, coeff_C_mul, phyllotaxisAbarRowPoly, Finset.sum_range_succ',
      show coeff m aS = Polynomial.C ((phyllotaxisA R).toMatrix (m + 1) 0) by
        rw [coeff_map, coeff_shift, AlmostRiordanArray.toMatrix_zero], pow_zero, mul_one,
      add_comm]; congr 1
    rw [AlmostRiordanArray.coeff_subst_invOneSubX_mul_almost gS (C xP * fS) hXf0 m,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ht : gS * (C xP * fS) ^ j = C (xP ^ j) * (gS * fS ^ j) := by rw [map_pow]; ring
    rw [AlmostRiordanArray.toMatrix_succ, mul_assoc, coeff_succ_X_mul, ht, coeff_C_mul,
      ← coeff_map fMap, map_mul, map_pow, pow_succ']; ring
  let u₁ : (Polynomial R)⟦X⟧ := 1 - X; let u₂ : (Polynomial R)⟦X⟧ := 1 + X
  let u₃ : (Polynomial R)⟦X⟧ := 1 + C (1 - xP) * X
  have h1s := one_sub_X_mul_invOneSubX R; have h1a := one_add_X_mul_invOneAddX R
  have hfS : u₂ * fS = X := by
    simpa [fS, u₂] using congrArg (PowerSeries.map fMap) (show (1 + X : R⟦X⟧) *
      (phyllotaxisA R).f = X by rw [phyllotaxisA_f, mul_left_comm, h1a, mul_one])
  have hgS : u₁ * u₂ ^ 2 * gS = -1 := by
    simpa [gS, u₁, u₂] using congrArg (PowerSeries.map fMap) (show (1 - X : R⟦X⟧) * (1 + X) ^ 2 *
      (phyllotaxisA R).g = -1 by rw [phyllotaxisA_g, mul_neg, show (1 - X) * (1 + X) ^ 2 *
        (invOneSubX R * invOneAddX R ^ 2) = ((1 - X) * invOneSubX R) *
        ((1 + X) * invOneAddX R) ^ 2 by ring, h1s, h1a]; ring)
  have haS : u₁ * u₂ * aS = 2 + X := by
    simpa [aS, u₁, u₂, map_ofNat] using congrArg (PowerSeries.map fMap) (show (1 - X : R⟦X⟧) *
      (1 + X) * shift (phyllotaxisA R).a = 2 + X by rw [shift_phyllotaxisA_a, show (1 - X) *
        (1 + X) * ((2 + X) * invOneSubX R * invOneAddX R) = ((1 - X) * invOneSubX R) *
        ((1 + X) * invOneAddX R) * (2 + X) by ring, h1s, h1a]; ring)
  have hsubst : u₃ * (invOneSubX (Polynomial R)).subst (C xP * fS) = u₂ := by
    have hsXf : HasSubst (C xP * fS) := .of_constantCoeff_zero' hXf0
    have hinv := congrArg (subst (C xP * fS)) (one_sub_X_mul_invOneSubX (Polynomial R))
    rw [← coe_substAlgHom hsXf, map_mul, map_sub, map_one, coe_substAlgHom, subst_X hsXf] at hinv
    rw [show u₃ = u₂ * (1 - C xP * fS) by
      rw [mul_sub, mul_one, mul_left_comm, hfS]; dsimp [u₂, u₃]; simp [map_sub]; ring,
      mul_assoc, hinv, mul_one]
  have hcleared : u₁ * u₃ * mk (phyllotaxisAbarRowPoly R) = C (2 - xP) + C (1 - xP) * X := by
    refine (isUnit_iff_constantCoeff.mpr (by simp [u₂]) : IsUnit (u₂ ^ 2)).mul_left_cancel ?_
    rw [show u₂ ^ 2 * (u₁ * u₃ * mk (phyllotaxisAbarRowPoly R)) = (u₂ * u₃) * (u₁ * u₂ * aS) +
        C xP * (u₁ * u₂ ^ 2 * gS) * (u₃ * (invOneSubX (Polynomial R)).subst (C xP * fS)) by
      rw [hgen]; dsimp [u₁, u₂, u₃]; ring, haS, hgS, hsubst]
    dsimp [u₂, u₃]; simp only [map_sub, map_ofNat, map_one]; ring
  have hmul2 : u₁ * u₃ * (C (2 - xP) * mk (phyllotaxisAbarRowPoly R)) =
      u₁ * u₃ * (C (3 - 2 * xP) * invOneSubX (Polynomial R) + C ((1 - xP) ^ 2) * geom) := by
    rw [mul_left_comm (u₁ * u₃), hcleared, show C (2 - xP) * (C (2 - xP) + C (1 - xP) * X) =
        C (3 - 2 * xP) * u₃ + C ((1 - xP) ^ 2) * u₁ by
        dsimp [u₁, u₃]; simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]; ring,
      mul_add (u₁ * u₃), show u₁ * u₃ * (C (3 - 2 * xP) * invOneSubX (Polynomial R)) =
        C (3 - 2 * xP) * u₃ * (u₁ * invOneSubX (Polynomial R)) by ring,
      show u₁ * u₃ * (C ((1 - xP) ^ 2) * geom) = C ((1 - xP) ^ 2) * u₁ * (u₃ * geom) by ring,
      one_sub_X_mul_invOneSubX, hgeom, mul_one, mul_one]
  simpa only [coeff_C_mul, coeff_mk, map_add, coeff_invOneSubX, mul_one, geom, neg_sub] using
    congrArg (coeff k) ((isUnit_iff_constantCoeff.mpr (by simp [u₁, u₃]) :
      IsUnit (u₁ * u₃)).mul_left_cancel hmul2)

private lemma two_sub_X_mul_phyllotaxisStepOp (p : Polynomial R) :
    (2 - Polynomial.X) * phyllotaxisStepOp R p =
      Polynomial.C (p.eval 1) * (3 - 2 * Polynomial.X) +
        (1 - Polynomial.X) ^ 2 * p.comp (Polynomial.X - 1) := by
  rw [phyllotaxisStepOp, Finset.mul_sum]
  simp_rw [fun k ↦ show (2 - Polynomial.X) * (Polynomial.C (p.coeff k) *
      phyllotaxisAbarRowPoly R k) = Polynomial.C (p.coeff k) * (3 - 2 * Polynomial.X) +
      (1 - Polynomial.X) ^ 2 * (Polynomial.C (p.coeff k) * (Polynomial.X - 1) ^ k) from by
      rw [mul_left_comm, two_sub_X_mul_phyllotaxisAbarRowPoly]; ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have he := congrArg (Polynomial.evalRingHom 1) p.as_sum_range
  simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow,
    mul_one] at he
  have hc := congrArg (fun q ↦ q.comp (Polynomial.X - 1)) p.as_sum_range
  simp only [Polynomial.sum_comp, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp] at hc
  rw [he, map_sum, ← hc]

private lemma phyllotaxisStepOp_rowPoly (n : ℕ) :
    phyllotaxisStepOp R (phyllotaxisRowPoly R n) = phyllotaxisRowPoly R (n + 1) := by
  have hdeg : (phyllotaxisRowPoly R n).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_phyllotaxisRowPoly]; exact phyllotaxisG_eq_zero_of_lt R hk
  rw [phyllotaxisStepOp]; simp_rw [coeff_phyllotaxisRowPoly]
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hk ↦ by
    rw [show phyllotaxisG R n k = 0 from by rw [← coeff_phyllotaxisRowPoly]; exact
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp (Finset.mem_range.not.mp hk)),
      map_zero, zero_mul]]
  ext j; simp only [coeff_finset_sum, Polynomial.coeff_C_mul, coeff_phyllotaxisRowPoly,
    phyllotaxisAbarRowPoly, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hjn : j ≤ n + 1
  · rw [phyllotaxisG_succ]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [shiftRowMatrix_apply]
    split_ifs <;> [rfl; rw [(phyllotaxisA R).toMatrix_eq_zero_of_lt (by omega : k + 1 < j),
      mul_zero]]
  · rw [phyllotaxisG_eq_zero_of_lt R (Nat.lt_of_not_ge hjn), Finset.sum_eq_zero]
    exact fun k hk ↦ by simp [show ¬ j < k + 2 by have := Finset.mem_range.mp hk; omega]

/-- Unconditional proof of the phyllotaxis conjecture: for every `n : ℕ`,
`P_n(x) = 1 + (1 - x) * ∑ i ∈ Finset.range n, (ascPochhammer R i).comp (1 - x)`. -/
theorem phyllotaxis_conjecture_proved (n : ℕ) : phyllotaxisRowPoly R n = 1 + (1 - Polynomial.X) *
    ∑ i ∈ Finset.range n, (ascPochhammer R i).comp (1 - Polynomial.X) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]; ext j; simp only
      [coeff_phyllotaxisRowPoly, Polynomial.coeff_one, phyllotaxisG_zero]
  | succ n ih =>
    let Q : ℕ → Polynomial R := fun m ↦ 1 + (1 - Polynomial.X) *
      ∑ i ∈ Finset.range m, (ascPochhammer R i).comp (1 - Polynomial.X)
    change phyllotaxisRowPoly R (n + 1) = Q (n + 1); rw [← phyllotaxisStepOp_rowPoly, ih]
    change phyllotaxisStepOp R (Q n) = Q (n + 1)
    have h1x : (1 - Polynomial.X : Polynomial R).comp (Polynomial.X - 1) = 2 - Polynomial.X := by
      rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]; ring
    have hs : (1 - Polynomial.X) * ∑ i ∈ Finset.range n, (ascPochhammer R i).comp
        (2 - Polynomial.X) = ∑ i ∈ Finset.range n, (ascPochhammer R (i + 1)).comp
        (1 - Polynomial.X) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ascPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]; congr 2; ring
    have hmul :
        (2 - Polynomial.X) * phyllotaxisStepOp R (Q n) = (2 - Polynomial.X) * Q (n + 1) := by
      rw [two_sub_X_mul_phyllotaxisStepOp, show (Q n).eval 1 = 1 by simp [Q], map_one, one_mul,
        show (Q n).comp (Polynomial.X - 1) = 1 + (2 - Polynomial.X) * ∑ i ∈ Finset.range n,
          (ascPochhammer R i).comp (2 - Polynomial.X) by
          dsimp [Q]
          simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, h1x,
            Polynomial.sum_comp, Polynomial.comp_assoc],
        show (3 - 2 * Polynomial.X) + (1 - Polynomial.X) ^ 2 * (1 + (2 - Polynomial.X) *
          ∑ i ∈ Finset.range n, (ascPochhammer R i).comp (2 - Polynomial.X)) =
          (2 - Polynomial.X) * (1 + (1 - Polynomial.X) * (1 + (1 - Polynomial.X) *
          ∑ i ∈ Finset.range n, (ascPochhammer R i).comp (2 - Polynomial.X))) by ring, hs]
      dsimp [Q]; rw [Finset.sum_range_succ', ascPochhammer_zero, Polynomial.one_comp]; ring
    exact (Polynomial.monic_X_sub_C (2 : R)).isRegular.left
      (by dsimp only; rw [map_ofNat, ← neg_sub (2 : Polynomial R), neg_mul, neg_mul, hmul])

private noncomputable def phyllotaxisGInvAux (n k : ℕ) : R :=
  if n < k then 0 else if n = k then (-1 : R) ^ n else -((-1 : R) ^ n *
    (Finset.range n).attach.sum fun j ↦ phyllotaxisG R n j.1 * phyllotaxisGInvAux j.1 k)
termination_by n
decreasing_by exact Finset.mem_range.mp j.2

/-- The lower-triangular matrix inverse `G⁻¹` of `phyllotaxisG R`. -/
noncomputable def phyllotaxisGInv : Matrix ℕ ℕ R := Matrix.of (phyllotaxisGInvAux R)
/-- Unfolding formula for `phyllotaxisGInv`. -/
theorem phyllotaxisGInv_def (n k : ℕ) : phyllotaxisGInv R n k =
    if n < k then 0 else if n = k then (-1 : R) ^ n else -((-1 : R) ^ n *
      ∑ j ∈ Finset.range n, phyllotaxisG R n j * phyllotaxisGInv R j k) := by
  change phyllotaxisGInvAux R n k = _; rw [phyllotaxisGInvAux.eq_1, Finset.sum_attach
    (Finset.range n) (fun j ↦ phyllotaxisG R n j * phyllotaxisGInvAux R j k)]; rfl
/-- Entries strictly above the main diagonal of `phyllotaxisGInv R` vanish. -/
theorem phyllotaxisGInv_eq_zero_of_lt {n k : ℕ} (h : n < k) : phyllotaxisGInv R n k = 0 := by
  rw [phyllotaxisGInv_def, ite_eq_left h]
/-- `phyllotaxisGInv R` is lower triangular. -/
theorem isLowerTriangular_phyllotaxisGInv : (phyllotaxisGInv R).IsLowerTriangular :=
  fun _ _ hij ↦ phyllotaxisGInv_eq_zero_of_lt R (OrderDual.toDual_lt_toDual.mp hij)
/-- Right inverse identity `G.ltMul G⁻¹ = 1`. -/
theorem phyllotaxisG_ltMul_GInv : (phyllotaxisG R).ltMul (phyllotaxisGInv R) = 1 := by
  ext n k; rw [Matrix.ltMul_apply, Matrix.one_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [phyllotaxisGInv_eq_zero_of_lt R (lt_of_le_of_lt (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj)) hlt), mul_zero]
  · rw [ite_eq_left rfl, Finset.sum_range_succ, phyllotaxisG_diag, phyllotaxisGInv_def,
      ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl, Finset.sum_eq_zero (fun j hj ↦ by
        rw [phyllotaxisGInv_eq_zero_of_lt R (Finset.mem_range.mp hj), mul_zero]), zero_add,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · rw [ite_eq_right (Nat.ne_of_gt hgt), Finset.sum_range_succ, phyllotaxisG_diag,
      phyllotaxisGInv_def, ite_eq_right (Nat.not_lt_of_gt hgt), ite_eq_right (Nat.ne_of_gt hgt),
      mul_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, add_neg_cancel]
/-- Left inverse identity `G⁻¹.ltMul G = 1`. -/
theorem phyllotaxisGInv_ltMul_G : (phyllotaxisGInv R).ltMul (phyllotaxisG R) = 1 := by
  ext n k; let m := max n k
  have hr : (phyllotaxisG R).leadPrincipal m * (phyllotaxisGInv R).leadPrincipal m = 1 := by
    rw [← (isLowerTriangular_phyllotaxisG R).leadPrincipal_ltMul m, phyllotaxisG_ltMul_GInv,
      Matrix.leadPrincipal_one]
  have hl := Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hr)
  rw [Matrix.inv_eq_right_inv hr, ← (isLowerTriangular_phyllotaxisGInv R).leadPrincipal_ltMul m]
    at hl
  simpa only [Matrix.leadPrincipal_apply, Matrix.one_apply, Fin.ext_iff] using congrArg
    (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) R ↦
      M ⟨n, Nat.lt_succ_of_le (le_max_left n k)⟩ ⟨k, Nat.lt_succ_of_le (le_max_right n k)⟩) hl
/-- Inverse of the leading principal submatrix of `phyllotaxisG R` is `leadPrincipal` of `G⁻¹`. -/
theorem leadPrincipal_phyllotaxisGInv (m : ℕ) :
    ((phyllotaxisG R).leadPrincipal m)⁻¹ = (phyllotaxisGInv R).leadPrincipal m :=
  Matrix.inv_eq_right_inv (by rw [← (isLowerTriangular_phyllotaxisG R).leadPrincipal_ltMul m,
    phyllotaxisG_ltMul_GInv, Matrix.leadPrincipal_one])

/-- The upper-Hessenberg production array `Q` of `G⁻¹`. -/
def phyllotaxisQ : Matrix ℕ ℕ R :=
  Matrix.of fun (n k : ℕ) ↦ if k = n + 1 then -1 else if n = 0 ∧ k = 0 then 2
    else if n = k then (n : R) else if k = 0 then 1 else if k < n then -1 else 0
/-- Unfolding formula for `phyllotaxisQ`. -/
theorem phyllotaxisQ_def : phyllotaxisQ R = Matrix.of fun (n k : ℕ) ↦ if k = n + 1 then -1
    else if n = 0 ∧ k = 0 then 2 else if n = k then (n : R)
    else if k = 0 then 1 else if k < n then -1 else 0 := by rfl
@[simp, grind =] theorem phyllotaxisQ_apply (n k : ℕ) :
    phyllotaxisQ R n k = if k = n + 1 then -1 else if n = 0 ∧ k = 0 then 2
      else if n = k then (n : R) else if k = 0 then 1 else if k < n then -1 else 0 := by rfl
/-- Multiplication by `X` on the phyllotaxis row polynomials `P_n(X)` is given by `Q`. -/
theorem X_mul_phyllotaxisRowPoly (n : ℕ) :
    Polynomial.X * phyllotaxisRowPoly R n =
      ∑ k ∈ Finset.range (n + 2), phyllotaxisQ R n k • phyllotaxisRowPoly R k := by
  let P : ℕ → Polynomial R := fun m ↦ phyllotaxisRowPoly R m
  let D : ℕ → Polynomial R := fun m ↦ P (m + 1) - P m
  have hD : ∀ m, D m = (1 - Polynomial.X) * (ascPochhammer R m).comp (1 - Polynomial.X) :=
    fun m ↦ by dsimp [D, P]; rw [phyllotaxis_conjecture_proved R (m + 1),
      phyllotaxis_conjecture_proved R m, Finset.sum_range_succ, mul_add]; ring
  have hXD : ∀ m, Polynomial.X * D m = ((m : R) + 1) • D m - D (m + 1) := fun m ↦ by
    rw [hD m, hD (m + 1), ascPochhammer_succ_right, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.natCast_comp, Polynomial.smul_eq_C_mul, map_add, map_natCast,
      map_one]; ring
  have hsum_succ : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 3), phyllotaxisQ R (r + 1) k • P k =
      P 0 - ∑ k ∈ Finset.range r, P (k + 1) + ((r : R) + 1) • P (r + 1) - P (r + 2) := fun r ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ',
      show phyllotaxisQ R (r + 1) (r + 2) = -1 by simp, show phyllotaxisQ R (r + 1) (r + 1) =
      (r : R) + 1 by simp, show phyllotaxisQ R (r + 1) 0 = 1 by simp, neg_smul, one_smul,
      one_smul, show ∑ k ∈ Finset.range r, phyllotaxisQ R (r + 1) (k + 1) • P (k + 1) =
        -∑ k ∈ Finset.range r, P (k + 1) from by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt := Finset.mem_range.mp hk; rw [show phyllotaxisQ R (r + 1) (k + 1) = -1 by
          simp [show k ≠ r + 1 by omega, show r ≠ k by omega, hlt], neg_smul, one_smul]]; ring
  have hstep : ∀ m, (∑ k ∈ Finset.range (m + 3), phyllotaxisQ R (m + 1) k • P k) -
      ∑ k ∈ Finset.range (m + 2), phyllotaxisQ R m k • P k = ((m : R) + 1) • D m - D (m + 1) := by
    intro m; cases m with
    | zero =>
      rw [hsum_succ 0, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_add,
        one_smul, Finset.sum_range_succ, Finset.sum_range_one,
        show phyllotaxisQ R 0 0 = 2 by simp, show phyllotaxisQ R 0 1 = -1 by simp]
      dsimp [D]; rw [neg_smul, one_smul, one_smul, two_smul]; ring
    | succ r =>
      rw [hsum_succ (r + 1), hsum_succ r, Finset.sum_range_succ, Nat.cast_succ]
      dsimp [D]; simp only [Polynomial.smul_eq_C_mul, map_add, map_natCast, map_one]; ring
  induction n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change Polynomial.X * P 0 = phyllotaxisQ R 0 0 • P 0 + phyllotaxisQ R 0 1 • P 1
    rw [show phyllotaxisQ R 0 0 = 2 by simp, show phyllotaxisQ R 0 1 = -1 by simp,
      show P 0 = 1 by dsimp [P]; rw [phyllotaxis_conjecture_proved]; simp, show P 1 =
      2 - Polynomial.X by dsimp [P]; rw [phyllotaxis_conjecture_proved]; simp; ring,
      two_smul, neg_smul, one_smul]; ring
  | succ n ih =>
    change Polynomial.X * P (n + 1) = ∑ k ∈ Finset.range (n + 3), phyllotaxisQ R (n + 1) k • P k
    rw [show P (n + 1) = P n + D n by dsimp [D]; ring, mul_add,
      show Polynomial.X * P n = _ from ih, hXD n, ← hstep n]; ring
/-- Infinite production identity `G.ltMul (shiftRowMatrix G⁻¹) = phyllotaxisQ R`. -/
theorem phyllotaxisG_ltMul_shiftRow_GInv :
    (phyllotaxisG R).ltMul (shiftRowMatrix (phyllotaxisGInv R)) = phyllotaxisQ R := by
  ext n m; by_cases hmn : n + 1 < m
  · rw [show phyllotaxisQ R n m = 0 by simp [show m ≠ n + 1 by omega, show n ≠ m by omega,
        show m ≠ 0 by omega, show ¬ m < n by omega], Matrix.ltMul_apply, Finset.sum_eq_zero]
    exact fun r hr ↦ by rw [shiftRowMatrix_apply, phyllotaxisGInv_eq_zero_of_lt R
      (by have := Finset.mem_range.mp hr; omega), mul_zero]
  · have hcoeff : ∀ j, ∑ k ∈ Finset.range (n + 2), phyllotaxisQ R n k * phyllotaxisG R k j =
        if j = 0 then 0 else phyllotaxisG R n (j - 1) := fun j ↦ by
      have h := congrArg (fun p : Polynomial R ↦ p.coeff j) (X_mul_phyllotaxisRowPoly R n)
      simp only [coeff_finset_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        coeff_phyllotaxisRowPoly] at h
      rw [← h]; cases j <;> simp [Polynomial.coeff_X_mul]
    have hinner : ∀ k ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        phyllotaxisG R k j * phyllotaxisGInv R j m = if k = m then 1 else 0 := fun k hk ↦ by
      have hlt := congrArg (fun M : Matrix ℕ ℕ R ↦ M k m) (phyllotaxisG_ltMul_GInv R)
      rw [Matrix.ltMul_apply, Matrix.one_apply] at hlt; rw [← hlt]
      exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) fun j _ hj2 ↦ by
        rw [phyllotaxisG_eq_zero_of_lt R (by simp only [Finset.mem_range, not_lt] at hj2; omega),
          zero_mul]).symm
    have hL : ∑ j ∈ Finset.range (n + 2), (∑ k ∈ Finset.range (n + 2), phyllotaxisQ R n k *
        phyllotaxisG R k j) * phyllotaxisGInv R j m = phyllotaxisQ R n m := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [← Finset.mul_sum, hinner k hk],
        Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm]) fun hm' ↦ by
          simp only [Finset.mem_range, not_lt] at hm'; omega]; simp
    rw [← hL, Finset.sum_congr rfl fun j _ ↦ congrArg (· * phyllotaxisGInv R j m) (hcoeff j),
      Finset.sum_range_succ', ite_eq_left rfl, zero_mul, add_zero, Matrix.ltMul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [shiftRowMatrix_apply]
/-- Production matrix equation for `G⁻¹`:
`(phyllotaxisGInv R).ltMul (phyllotaxisQ R) = shiftRowMatrix (phyllotaxisGInv R)`. -/
theorem phyllotaxisGInv_ltMul_phyllotaxisQ :
    (phyllotaxisGInv R).ltMul (phyllotaxisQ R) = shiftRowMatrix (phyllotaxisGInv R) := by
  rw [← phyllotaxisG_ltMul_shiftRow_GInv,
    ← Matrix.IsLowerTriangular.ltMul_assoc (isLowerTriangular_phyllotaxisG R),
    phyllotaxisGInv_ltMul_G, Matrix.IsLowerTriangular.one_ltMul]
/-- Finite leading-principal production identity for `G⁻¹`. -/
theorem leadPrincipal_phyllotaxisGInv_mul_phyllotaxisQ (m : ℕ) :
    ((phyllotaxisG R).leadPrincipal m)⁻¹ * (phyllotaxisQ R).leadPrincipal m =
      (shiftRowMatrix (phyllotaxisGInv R)).leadPrincipal m := by
  rw [leadPrincipal_phyllotaxisGInv,
    ← (isLowerTriangular_phyllotaxisGInv R).leadPrincipal_ltMul m,
    phyllotaxisGInv_ltMul_phyllotaxisQ]
/-- Concrete `6 × 6` entry witnesses for `phyllotaxisQ ℤ`. -/
theorem phyllotaxisQ_matrix_witness :
    phyllotaxisQ ℤ 0 0 = 2 ∧ phyllotaxisQ ℤ 0 1 = -1 ∧ phyllotaxisQ ℤ 1 0 = 1 ∧
      phyllotaxisQ ℤ 1 1 = 1 ∧ phyllotaxisQ ℤ 1 2 = -1 ∧ phyllotaxisQ ℤ 2 0 = 1 ∧
      phyllotaxisQ ℤ 2 1 = -1 ∧ phyllotaxisQ ℤ 2 2 = 2 ∧ phyllotaxisQ ℤ 2 3 = -1 ∧
      phyllotaxisQ ℤ 5 0 = 1 ∧ phyllotaxisQ ℤ 5 4 = -1 ∧ phyllotaxisQ ℤ 5 5 = 5 ∧
      phyllotaxisQ ℤ 5 6 = -1 := by simp only [phyllotaxisQ_apply]; decide

end ProductionMatrixAndConjecture

end Papers.arxiv_2108_13537
