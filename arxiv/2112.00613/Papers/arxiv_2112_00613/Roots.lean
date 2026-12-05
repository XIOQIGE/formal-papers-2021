module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Polynomial in Non-Commutative
   Algebra", arXiv:2112.00613 (v1), https://arxiv.org/abs/2112.00613. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00613.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Equations, Left-Sided Polynomials, Square Roots, and Polynomials with Given Roots

Formalization of Sections 4–7 (and the abstract's commutator examples) of Aleks Kleyn,
*Polynomial in Non-Commutative Algebra* (`arXiv:2112.00613v1`), proved under standard Lean axioms.

## Main declarations

- `qi`, `qj`, `qk`: canonical real quaternion imaginary units in `ℍ[ℝ]` and their multiplication.
- `commITensor`, `mulLeftRight_commITensor`, `toMatrix_commITensor`, `det_toMatrix_commITensor`,
  `no_root_ix_sub_xi_sub_one`, `roots_ix_sub_xi_sub_k`, `infinite_roots_ix_sub_xi_sub_k`:
  singular matrix and root-set analysis for `i ⊗ 1 - 1 ⊗ i`.
- `IsAlphaDerivation`, `rightSidedLinear_unique_root`, `rightSidedLinear_no_root`,
  `rightSidedLinear_all_roots`, `not_exists_rightSidedLinear_eq_roots_pk`: `α`-derivations and
  inadequacy of right-sided linear polynomials over `ℍ[ℝ]`.
- `xTilde`, `P₁`, `inv_qi_sub_qj`, `xTilde_eq_conj`, `example_leftSided_P_eval`,
  `example_leftSided_P1_eval`, `example_leftSided_P_ne_P1`, `leftSided_cauchy_prod_eval`:
  left-sided Cauchy product evaluation counterexample and true `x`-dependent conjugation formula.
- `IsSquareRoot`, `quaternion_sq_roots_two`, `quaternion_re_sqrt_ne_zero_iff`,
  `quaternion_sq_roots_zero`, `quaternion_sq_roots_neg_real`,
  `quaternion_sq_roots_neg_real_infinite`, `quaternion_sqrt_of_sq_add_one_eq_zero`: complete
  trichotomy for square roots in `ℍ[ℝ]` and explicit square roots when `a ^ 2 + 1 = 0`.
- `quadPoly12`, `quadPoly21`, `quadPoly12_ne_quadPoly21`, `tensorCombo_quad_roots`,
  `example_quad_roots_ij`, `not_exists_linearMap_combo_eq_sq_add_one`,
  `not_exists_tensor_combo_eq_sq_add_one`: non-uniqueness of quadratic polynomials with given
  non-commuting roots and impossibility of expressing `x ^ 2 + 1` as a tensor-linear combination
  of `(x - i)(x - j)` and `(x - j)(x - i)`.
-/

public section

namespace Papers.arxiv_2112_00613

open scoped TensorProduct Quaternion

/-! ### Canonical Quaternion Units -/

section QuaternionUnits

/-- The imaginary unit `i` in `ℍ[ℝ]`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- The imaginary unit `j` in `ℍ[ℝ]`. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- The imaginary unit `k` in `ℍ[ℝ]`. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem qi_def : qi = ⟨0, 1, 0, 0⟩ := by rfl
theorem qj_def : qj = ⟨0, 0, 1, 0⟩ := by rfl
theorem qk_def : qk = ⟨0, 0, 0, 1⟩ := by rfl

@[simp] theorem qi_re : qi.re = 0 := by rfl
@[simp] theorem qi_imI : qi.imI = 1 := by rfl
@[simp] theorem qi_imJ : qi.imJ = 0 := by rfl
@[simp] theorem qi_imK : qi.imK = 0 := by rfl
@[simp] theorem qj_re : qj.re = 0 := by rfl
@[simp] theorem qj_imI : qj.imI = 0 := by rfl
@[simp] theorem qj_imJ : qj.imJ = 1 := by rfl
@[simp] theorem qj_imK : qj.imK = 0 := by rfl
@[simp] theorem qk_re : qk.re = 0 := by rfl
@[simp] theorem qk_imI : qk.imI = 0 := by rfl
@[simp] theorem qk_imJ : qk.imJ = 0 := by rfl
@[simp] theorem qk_imK : qk.imK = 1 := by rfl

theorem qi_sq : qi ^ 2 = -1 := by rw [sq]; ext <;> simp
theorem qj_sq : qj ^ 2 = -1 := by rw [sq]; ext <;> simp
theorem qk_sq : qk ^ 2 = -1 := by rw [sq]; ext <;> simp
theorem qi_mul_qj : qi * qj = qk := by ext <;> simp
theorem qj_mul_qk : qj * qk = qi := by ext <;> simp
theorem qk_mul_qi : qk * qi = qj := by ext <;> simp
theorem qj_mul_qi : qj * qi = -qk := by ext <;> simp
theorem qk_mul_qj : qk * qj = -qi := by ext <;> simp
theorem qi_mul_qk : qi * qk = -qj := by ext <;> simp

private theorem basisOneIJK_eval (i : Fin 4) (q : ℍ[ℝ])
    (h : ∀ k : Fin 4,
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr q k = (if i = k then 1 else 0)) :
    QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) i = q := by
  apply (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr.injective
  ext k; rw [Module.Basis.repr_self]; simpa [Finsupp.single_apply] using (h k).symm

private theorem basisOneIJK_zero : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 0 = 1 :=
  basisOneIJK_eval 0 1 fun k ↦ by fin_cases k <;> simp
private theorem basisOneIJK_one : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 1 = qi :=
  basisOneIJK_eval 1 qi fun k ↦ by fin_cases k <;> simp
private theorem basisOneIJK_two : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 2 = qj :=
  basisOneIJK_eval 2 qj fun k ↦ by fin_cases k <;> simp
private theorem basisOneIJK_three : QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 3 = qk :=
  basisOneIJK_eval 3 qk fun k ↦ by fin_cases k <;> simp

end QuaternionUnits

/-! ### Part 1: Singular Commutator Tensor and Root Sets -/

section CommutatorTensor

/-- The commutator tensor `i ⊗ 1 - 1 ⊗ i ∈ ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ`. -/
noncomputable def commITensor : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ :=
  qi ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qi

theorem commITensor_def : commITensor = qi ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qi := by rfl

/-- Evaluating `AlgHom.mulLeftRight` on `commITensor` produces `x ↦ i * x - x * i`. -/
theorem mulLeftRight_commITensor (x : ℍ[ℝ]) :
    AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor x = qi * x - x * qi := by
  simp [commITensor, map_sub, AlgHom.mulLeftRight_apply]

/-- Degree-one tensor evaluation of `commITensor` agrees with `x ↦ i * x - x * i`. -/
theorem tensorEvalHomog_commITensor (x : ℍ[ℝ]) :
    tensorEvalHomog ℝ ℍ[ℝ] 1 ((tensorTwoEquiv ℝ ℍ[ℝ]).symm commITensor) x =
      qi * x - x * qi := by
  rw [tensorEvalHomog_one_eq_mulLeftRight, LinearEquiv.apply_symm_apply, mulLeftRight_commITensor]

/-- The matrix of `x ↦ i * x - x * i` in the standard basis `(1, i, j, k)` of `ℍ[ℝ]`. -/
theorem toMatrix_commITensor :
    LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor) =
      Matrix.of (fun r c : Fin 4 ↦
        if r = 2 ∧ c = 3 then (-2 : ℝ) else if r = 3 ∧ c = 2 then 2 else 0) := by
  ext r c
  rw [LinearMap.toMatrix_apply, mulLeftRight_commITensor, Matrix.of_apply]
  fin_cases c
  · dsimp only; rw [Fin.zero_eta, basisOneIJK_zero, mul_one, one_mul, sub_self, map_zero]
    fin_cases r <;> simp
  · dsimp only; rw [Fin.mk_one, basisOneIJK_one, sub_self, map_zero]
    fin_cases r <;> simp
  · dsimp only
    change ((QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr
        (qi * QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 2 -
          QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 2 * qi)) r =
      if r = 2 ∧ (2 : Fin 4) = 3 then (-2 : ℝ) else if r = 3 ∧ (2 : Fin 4) = 2 then 2 else 0
    rw [basisOneIJK_two, qi_mul_qj, qj_mul_qi, sub_neg_eq_add,
      QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases r <;> simp; ring
  · dsimp only
    change ((QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr
        (qi * QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 3 -
          QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) 3 * qi)) r =
      if r = 2 ∧ (3 : Fin 4) = 3 then (-2 : ℝ) else if r = 3 ∧ (3 : Fin 4) = 2 then 2 else 0
    rw [basisOneIJK_three, qi_mul_qk, qk_mul_qi, QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases r <;> simp; ring

/-- The commutator tensor `i ⊗ 1 - 1 ⊗ i` is singular: its matrix determinant is zero. -/
theorem det_toMatrix_commITensor :
    (LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor)).det = 0 := by
  rw [toMatrix_commITensor]; exact Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 4) (fun _ ↦ by simp)

/-- The polynomial `i * x - x * i - 1` has no roots in `ℍ[ℝ]`. -/
theorem no_root_ix_sub_xi_sub_one (x : ℍ[ℝ]) : qi * x - x * qi - 1 ≠ 0 := by
  intro h; have hre := congrArg QuaternionAlgebra.re h; simp at hre

/-- The root set of `i * x - x * i - k` in `ℍ[ℝ]` consists of `c₁ + c₂ i + (1 / 2) j`. -/
theorem roots_ix_sub_xi_sub_k :
    {x : ℍ[ℝ] | qi * x - x * qi - qk = 0} =
      {x : ℍ[ℝ] | ∃ c₁ c₂ : ℝ, x = ⟨c₁, c₂, 1 / 2, 0⟩} := by
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx
    have hj := congrArg QuaternionAlgebra.imJ hx
    have hk := congrArg QuaternionAlgebra.imK hx
    simp at hj hk
    exact ⟨x.re, x.imI, Quaternion.ext _ _ rfl rfl (by linarith) (by linarith)⟩
  · rintro ⟨c₁, c₂, rfl⟩
    exact Quaternion.ext _ _ (by simp) (by simp) (by simp) (by simp; norm_num)

/-- The polynomial `i * x - x * i - k` has infinitely many roots in `ℍ[ℝ]`. -/
theorem infinite_roots_ix_sub_xi_sub_k :
    {x : ℍ[ℝ] | qi * x - x * qi - qk = 0}.Infinite := by
  rw [roots_ix_sub_xi_sub_k]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (⟨(n : ℝ), 0, 1 / 2, 0⟩ : ℍ[ℝ]))
    (fun m n h ↦ Nat.cast_injective (congrArg QuaternionAlgebra.re h)) (fun n ↦ ⟨(n : ℝ), 0, rfl⟩)

end CommutatorTensor

/-! ### Part 2: `α`-Derivations and Left- and Right-Sided Polynomials -/

section OneSidedPolynomials

/-- An additive endomorphism `δ` of a ring `A` is an `α`-derivation with respect to `α : A →+* A`
if `δ (a * b) = δ a * α b + a * δ b` for all `a, b ∈ A`. -/
def IsAlphaDerivation {A : Type*} [Ring A] (α : A →+* A) (δ : A →+ A) : Prop :=
  ∀ a b : A, δ (a * b) = δ a * α b + a * δ b

@[simp]
theorem isAlphaDerivation_iff {A : Type*} [Ring A] (α : A →+* A) (δ : A →+ A) :
    IsAlphaDerivation α δ ↔ ∀ a b : A, δ (a * b) = δ a * α b + a * δ b := Iff.rfl

/-- Over a division ring, `t * a₁ + a₀` with `a₁ ≠ 0` has a unique root. -/
theorem rightSidedLinear_unique_root {A : Type*} [DivisionRing A] {a₁ a₀ : A} (ha₁ : a₁ ≠ 0) :
    ∃! t : A, t * a₁ + a₀ = 0 := by
  refine ⟨-a₀ * a₁⁻¹, by dsimp only; rw [mul_assoc, inv_mul_cancel₀ ha₁, mul_one, neg_add_cancel],
    fun t ht ↦ ?_⟩
  have h1 : t * a₁ = -a₀ := eq_neg_of_add_eq_zero_left ht
  calc t = t * (a₁ * a₁⁻¹) := by rw [mul_inv_cancel₀ ha₁, mul_one]
    _ = (t * a₁) * a₁⁻¹ := (mul_assoc t a₁ a₁⁻¹).symm
    _ = -a₀ * a₁⁻¹ := by rw [h1]

/-- Over a division ring, `t * 0 + a₀` with `a₀ ≠ 0` has no root. -/
theorem rightSidedLinear_no_root {A : Type*} [DivisionRing A] {a₁ a₀ : A}
    (ha₁ : a₁ = 0) (ha₀ : a₀ ≠ 0) : ∀ t : A, t * a₁ + a₀ ≠ 0 := by
  intro t; subst ha₁; simpa using ha₀

/-- Over a division ring, every element is a root of `t * 0 + 0`. -/
theorem rightSidedLinear_all_roots {A : Type*} [DivisionRing A] {a₁ a₀ : A}
    (ha₁ : a₁ = 0) (ha₀ : a₀ = 0) : ∀ t : A, t * a₁ + a₀ = 0 := by
  intro t; subst ha₁; subst ha₀; simp

/-- No right-sided linear polynomial `x * a₁ + a₀` over `ℍ[ℝ]` has the same root set as
`i * x - x * i - k`. -/
theorem not_exists_rightSidedLinear_eq_roots_pk :
    ¬ ∃ a₁ a₀ : ℍ[ℝ],
      {x : ℍ[ℝ] | x * a₁ + a₀ = 0} = {x : ℍ[ℝ] | qi * x - x * qi - qk = 0} := by
  rintro ⟨a₁, a₀, h⟩
  have hmem0 : (⟨0, 0, 1 / 2, 0⟩ : ℍ[ℝ]) ∈ {x : ℍ[ℝ] | qi * x - x * qi - qk = 0} := by
    rw [roots_ix_sub_xi_sub_k]; exact ⟨0, 0, rfl⟩
  have hmem1 : (⟨1, 0, 1 / 2, 0⟩ : ℍ[ℝ]) ∈ {x : ℍ[ℝ] | qi * x - x * qi - qk = 0} := by
    rw [roots_ix_sub_xi_sub_k]; exact ⟨1, 0, rfl⟩
  by_cases ha₁ : a₁ = 0
  · by_cases ha₀ : a₀ = 0
    · have h0 : (0 : ℍ[ℝ]) ∈ {x : ℍ[ℝ] | x * a₁ + a₀ = 0} :=
        rightSidedLinear_all_roots ha₁ ha₀ 0
      rw [h] at h0
      simp only [Set.mem_ofPred_eq, mul_zero, zero_mul, sub_self, zero_sub, neg_eq_zero] at h0
      have hk := congrArg QuaternionAlgebra.imK h0; simp at hk
    · rw [← h] at hmem0
      exact rightSidedLinear_no_root ha₁ ha₀ ⟨0, 0, 1 / 2, 0⟩ hmem0
  · obtain ⟨t, _, huniq⟩ := rightSidedLinear_unique_root (a₀ := a₀) ha₁
    rw [← h] at hmem0 hmem1
    have heq := (huniq _ hmem0).trans (huniq _ hmem1).symm
    have hre : (0 : ℝ) = 1 := congrArg QuaternionAlgebra.re heq
    linarith

/-- Explicit inverse of `i - j` in `ℍ[ℝ]`: `(i - j)⁻¹ = (1 / 2) • (j - i)`. -/
theorem inv_qi_sub_qj : (qi - qj)⁻¹ = (1 / 2 : ℝ) • (qj - qi) :=
  inv_eq_of_mul_eq_one_right (Quaternion.ext _ _ (by simp; norm_num) (by simp) (by simp) (by simp))

/-- Conjugation by the fixed quaternion `h = i - j`: `x ↦ (1 / 2) • ((i - j) * x * (j - i))`. -/
noncomputable def xTilde (x : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • ((qi - qj) * x * (qj - qi))

theorem xTilde_def : xTilde = fun x ↦ (1 / 2 : ℝ) • ((qi - qj) * x * (qj - qi)) := by rfl

@[simp]
theorem xTilde_apply (x : ℍ[ℝ]) : xTilde x = (1 / 2 : ℝ) • ((qi - qj) * x * (qj - qi)) := by rfl

/-- `xTilde x` equals conjugation `(i - j) * x * (i - j)⁻¹`. -/
theorem xTilde_eq_conj (x : ℍ[ℝ]) : xTilde x = (qi - qj) * x * (qi - qj)⁻¹ := by
  rw [xTilde_apply, inv_qi_sub_qj, mul_smul_comm]

/-- The candidate factorization `P₁(x) = (xTilde x - i) * (x - j)` with fixed `h = i - j`. -/
noncomputable def P₁ (x : ℍ[ℝ]) : ℍ[ℝ] := (xTilde x - qi) * (x - qj)

theorem P₁_def : P₁ = fun x ↦ (xTilde x - qi) * (x - qj) := by rfl

@[simp]
theorem P₁_apply (x : ℍ[ℝ]) : P₁ x = (xTilde x - qi) * (x - qj) := by rfl

/-- Evaluating `P(x) = x ^ 2 - (i + j) * x + k` at `x = i + j` yields `k`. -/
theorem example_leftSided_P_eval :
    (qi + qj) ^ 2 - (qi + qj) * (qi + qj) + qk = qk := by
  rw [sq, sub_self, zero_add]

/-- Evaluating `P₁(x) = (xTilde x - i) * (x - j)` at `x = i + j` yields `2 + k`. -/
theorem example_leftSided_P1_eval : P₁ (qi + qj) = (2 : ℍ[ℝ]) + qk := by
  rw [P₁_apply, xTilde_apply]
  have htwo : (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) := by norm_cast
  rw [htwo]
  exact Quaternion.ext _ _ (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)

/-- `P₁` does not coincide with the left-sided product `x ↦ x ^ 2 - (i + j) * x + k`. -/
theorem example_leftSided_P_ne_P1 :
    (fun x : ℍ[ℝ] ↦ x ^ 2 - (qi + qj) * x + qk) ≠ P₁ := by
  intro h
  have hval : (qi + qj) ^ 2 - (qi + qj) * (qi + qj) + qk = P₁ (qi + qj) :=
    congrFun h (qi + qj)
  rw [example_leftSided_P_eval, example_leftSided_P1_eval] at hval
  have htwo : (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) := by norm_cast
  rw [htwo] at hval
  have hre := congrArg QuaternionAlgebra.re hval; simp at hre

/-- True `x`-dependent conjugation formula for the left-sided product of `x - i` and `x - j`. -/
theorem leftSided_cauchy_prod_eval (x : ℍ[ℝ]) (hx : x ≠ qj) :
    ((x - qj) * x * (x - qj)⁻¹ - qi) * (x - qj) = x ^ 2 - (qi + qj) * x + qk := by
  rw [sub_mul, inv_mul_cancel_right₀ (sub_ne_zero.mpr hx), sub_mul, mul_sub, add_mul, sq,
    qi_mul_qj]
  abel

end OneSidedPolynomials

/-! ### Part 3: Square Roots in `ℍ[ℝ]` -/

section SquareRoots

/-- An element `x` of a monoid `A` is a square root of `a` if `x ^ 2 = a`. -/
def IsSquareRoot {A : Type*} [Monoid A] (a x : A) : Prop := x ^ 2 = a

@[simp]
theorem isSquareRoot_iff {A : Type*} [Monoid A] (a x : A) :
    IsSquareRoot a x ↔ x ^ 2 = a := Iff.rfl

private theorem normSq_add_re_sq (x : ℍ[ℝ]) :
    Quaternion.normSq x + (x ^ 2).re = 2 * x.re ^ 2 := by
  rw [Quaternion.normSq_def', sq x, Quaternion.re_mul]; ring

private theorem im_eq_zero_iff (a : ℍ[ℝ]) :
    a.im = 0 ↔ a.imI = 0 ∧ a.imJ = 0 ∧ a.imK = 0 :=
  ⟨fun h ↦ ⟨by simpa using congrArg QuaternionAlgebra.imI h,
    by simpa using congrArg QuaternionAlgebra.imJ h,
    by simpa using congrArg QuaternionAlgebra.imK h⟩,
   fun ⟨hi, hj, hk⟩ ↦ Quaternion.ext _ _ (by simp) (by simpa using hi) (by simpa using hj)
    (by simpa using hk)⟩

private theorem normSq_eq_sqrt_of_sq {a x : ℍ[ℝ]} (hx : x ^ 2 = a) :
    Quaternion.normSq x = Real.sqrt (Quaternion.normSq a) := by
  have h1 : Quaternion.normSq x ^ 2 = Quaternion.normSq a := by rw [← map_pow, hx]
  rw [← h1, Real.sqrt_sq Quaternion.normSq_nonneg]

private theorem sqrt_normSq_add_re_pos {a : ℍ[ℝ]} (ha : a.im ≠ 0 ∨ 0 < a.re) :
    0 < Real.sqrt (Quaternion.normSq a) + a.re := by
  have hsqrt_nn : 0 ≤ Real.sqrt (Quaternion.normSq a) := Real.sqrt_nonneg _
  rcases ha with him | hre
  · have him_pos : 0 < a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
      rcases lt_or_eq_of_le (by positivity : 0 ≤ a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) with hlt | heq
      · exact hlt
      · refine False.elim (him ((im_eq_zero_iff a).mpr ⟨?_, ?_, ?_⟩))
        · nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
        · nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
        · nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
    have hnorm : a.re ^ 2 < Quaternion.normSq a := by rw [Quaternion.normSq_def']; linarith
    have hsq : Real.sqrt (Quaternion.normSq a) ^ 2 = Quaternion.normSq a :=
      Real.sq_sqrt Quaternion.normSq_nonneg
    by_contra hle; push Not at hle; nlinarith
  · linarith

/-- If `a.im ≠ 0 ∨ 0 < a.re`, then `x ^ 2 = a` has exactly two roots `± x₁` with `0 < x₁.re`. -/
theorem quaternion_sq_roots_two {a : ℍ[ℝ]} (ha : a.im ≠ 0 ∨ 0 < a.re) :
    ∃ x₁ : ℍ[ℝ], 0 < x₁.re ∧ {x : ℍ[ℝ] | x ^ 2 = a} = {x₁, -x₁} := by
  set r : ℝ := Real.sqrt (Quaternion.normSq a)
  have hr_add_pos : 0 < r + a.re := sqrt_normSq_add_re_pos ha
  have hr_sq : r ^ 2 = Quaternion.normSq a := Real.sq_sqrt Quaternion.normSq_nonneg
  set u : ℝ := Real.sqrt ((r + a.re) / 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hu_sq : u ^ 2 = (r + a.re) / 2 := Real.sq_sqrt (by linarith)
  set x₁ : ℍ[ℝ] := ⟨u, a.imI / (2 * u), a.imJ / (2 * u), a.imK / (2 * u)⟩
  have hx₁_sq : x₁ ^ 2 = a := by
    rw [sq]; ext
    · simp only [x₁, Quaternion.re_mul]
      have hsum : a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = r ^ 2 - a.re ^ 2 := by
        rw [hr_sq, Quaternion.normSq_def']; ring
      have h2u : (2 * u) ^ 2 = 2 * (r + a.re) := by nlinarith
      have hnum : (a.imI / (2 * u)) * (a.imI / (2 * u)) +
          (a.imJ / (2 * u)) * (a.imJ / (2 * u)) +
          (a.imK / (2 * u)) * (a.imK / (2 * u)) =
          (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) / (2 * u) ^ 2 := by ring
      have hfrac : (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) / (2 * u) ^ 2 = (r - a.re) / 2 := by
        rw [hsum, h2u]
        have hpos : r + a.re ≠ 0 := ne_of_gt hr_add_pos
        field_simp; ring
      nlinarith
    · simp only [x₁, Quaternion.imI_mul]; field_simp; ring
    · simp only [x₁, Quaternion.imJ_mul]; field_simp; ring
    · simp only [x₁, Quaternion.imK_mul]; field_simp; ring
  refine ⟨x₁, hu_pos, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hnorm : Quaternion.normSq x = r := normSq_eq_sqrt_of_sq hx
    have hre2 : x.re ^ 2 = u ^ 2 := by
      have h := normSq_add_re_sq x; rw [hnorm, hx] at h; linarith
    have himI : 2 * x.re * x.imI = a.imI := by
      have h := congrArg QuaternionAlgebra.imI hx; rw [sq] at h; simp at h; linarith
    have himJ : 2 * x.re * x.imJ = a.imJ := by
      have h := congrArg QuaternionAlgebra.imJ hx; rw [sq] at h; simp at h; linarith
    have himK : 2 * x.re * x.imK = a.imK := by
      have h := congrArg QuaternionAlgebra.imK hx; rw [sq] at h; simp at h; linarith
    have h2u_ne : (2 * u : ℝ) ≠ 0 := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre2 with hre | hre
    · left; refine Quaternion.ext _ _ hre ?_ ?_ ?_
      · simp only [x₁]; rw [hre] at himI; exact (eq_div_iff h2u_ne).mpr (by linarith)
      · simp only [x₁]; rw [hre] at himJ; exact (eq_div_iff h2u_ne).mpr (by linarith)
      · simp only [x₁]; rw [hre] at himK; exact (eq_div_iff h2u_ne).mpr (by linarith)
    · right; refine Quaternion.ext _ _ (by simpa [x₁] using hre) ?_ ?_ ?_
      · simp only [x₁, Quaternion.imI_neg]; rw [hre] at himI
        rw [(eq_div_iff h2u_ne).mpr (by linarith : x.imI * (2 * u) = -a.imI)]; ring
      · simp only [x₁, Quaternion.imJ_neg]; rw [hre] at himJ
        rw [(eq_div_iff h2u_ne).mpr (by linarith : x.imJ * (2 * u) = -a.imJ)]; ring
      · simp only [x₁, Quaternion.imK_neg]; rw [hre] at himK
        rw [(eq_div_iff h2u_ne).mpr (by linarith : x.imK * (2 * u) = -a.imK)]; ring
  · rintro (rfl | rfl)
    · exact hx₁_sq
    · rw [sq, neg_mul_neg, ← sq]; exact hx₁_sq

/-- `a ∈ ℍ[ℝ]` admits a square root with nonzero real part iff `a.im ≠ 0 ∨ 0 < a.re`. -/
theorem quaternion_re_sqrt_ne_zero_iff (a : ℍ[ℝ]) :
    (∃ x : ℍ[ℝ], x ^ 2 = a ∧ x.re ≠ 0) ↔ a.im ≠ 0 ∨ 0 < a.re := by
  constructor
  · rintro ⟨x, hx, hre⟩
    by_contra h; push Not at h
    rcases h with ⟨him, hle⟩
    rcases (im_eq_zero_iff a).mp him with ⟨hai, haj, hak⟩
    have himI : 2 * x.re * x.imI = 0 := by
      have h1 := congrArg QuaternionAlgebra.imI hx; rw [sq] at h1; simp [hai] at h1; linarith
    have himJ : 2 * x.re * x.imJ = 0 := by
      have h1 := congrArg QuaternionAlgebra.imJ hx; rw [sq] at h1; simp [haj] at h1; linarith
    have himK : 2 * x.re * x.imK = 0 := by
      have h1 := congrArg QuaternionAlgebra.imK hx; rw [sq] at h1; simp [hak] at h1; linarith
    have h2ne : 2 * x.re ≠ 0 := mul_ne_zero two_ne_zero hre
    have hxi : x.imI = 0 := (mul_eq_zero.mp himI).resolve_left h2ne
    have hxj : x.imJ = 0 := (mul_eq_zero.mp himJ).resolve_left h2ne
    have hxk : x.imK = 0 := (mul_eq_zero.mp himK).resolve_left h2ne
    have hare : a.re = x.re ^ 2 := by
      have h1 := congrArg QuaternionAlgebra.re hx; rw [sq] at h1
      simp only [Quaternion.re_mul, hxi, hxj, hxk] at h1; linarith
    linarith [sq_pos_of_ne_zero hre]
  · intro ha
    obtain ⟨x₁, hx₁_pos, hset⟩ := quaternion_sq_roots_two ha
    have hx₁_mem : x₁ ∈ {x : ℍ[ℝ] | x ^ 2 = a} := by rw [hset]; exact Set.mem_insert x₁ {-x₁}
    exact ⟨x₁, hx₁_mem, ne_of_gt hx₁_pos⟩

/-- The only square root of `0` in `ℍ[ℝ]` is `0`. -/
theorem quaternion_sq_roots_zero : {x : ℍ[ℝ] | x ^ 2 = 0} = {0} := by ext x; simp

private theorem sq_eq_neg_coe_normSq {x : ℍ[ℝ]} (hxre : x.re = 0) :
    x ^ 2 = -((Quaternion.normSq x : ℝ) : ℍ[ℝ]) := by
  rw [sq]; refine Quaternion.ext _ _ ?_ (by simp [hxre]; ring) (by simp [hxre]; ring)
    (by simp [hxre]; ring)
  rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_coe, Quaternion.normSq_def', hxre]; ring

/-- For a negative real quaternion `a` (`a.im = 0` and `a.re < 0`), the square roots of `a` are
precisely the pure imaginary quaternions of squared norm `-a.re`. -/
theorem quaternion_sq_roots_neg_real {a : ℍ[ℝ]} (him : a.im = 0) (hre : a.re < 0) :
    {x : ℍ[ℝ] | x ^ 2 = a} = {x : ℍ[ℝ] | x.re = 0 ∧ Quaternion.normSq x = -a.re} := by
  have ha_eq : a = (a.re : ℍ[ℝ]) := by
    have h := Quaternion.re_add_im a; rw [him, add_zero] at h; exact h.symm
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx
    have hxre : x.re = 0 := by
      by_contra hne
      rcases (quaternion_re_sqrt_ne_zero_iff a).mp ⟨x, hx, hne⟩ with h1 | h2
      · exact h1 him
      · linarith
    have hsq := sq_eq_neg_coe_normSq hxre; rw [hx] at hsq
    have hre_eq : a.re = -Quaternion.normSq x := by simpa using congrArg QuaternionAlgebra.re hsq
    exact ⟨hxre, by linarith⟩
  · rintro ⟨hxre, hnorm⟩
    rw [sq_eq_neg_coe_normSq hxre, hnorm, Quaternion.coe_neg, neg_neg, ← ha_eq]

/-- Equivalent norm characterization for square roots of a negative real quaternion. -/
theorem quaternion_sq_roots_neg_real_sqrt {a : ℍ[ℝ]} (him : a.im = 0) (hre : a.re < 0) :
    {x : ℍ[ℝ] | x ^ 2 = a} =
      {x : ℍ[ℝ] | x.re = 0 ∧ Real.sqrt (Quaternion.normSq x) = Real.sqrt (-a.re)} := by
  rw [quaternion_sq_roots_neg_real him hre]
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hxre, hnorm⟩; exact ⟨hxre, by rw [hnorm]⟩
  · rintro ⟨hxre, hsqrt⟩
    have hsq : Real.sqrt (Quaternion.normSq x) ^ 2 = Real.sqrt (-a.re) ^ 2 := by rw [hsqrt]
    rw [Real.sq_sqrt Quaternion.normSq_nonneg, Real.sq_sqrt (by linarith)] at hsq
    exact ⟨hxre, hsq⟩

/-- Every negative real quaternion has infinitely many square roots in `ℍ[ℝ]`. -/
theorem quaternion_sq_roots_neg_real_infinite {a : ℍ[ℝ]} (him : a.im = 0) (hre : a.re < 0) :
    {x : ℍ[ℝ] | x ^ 2 = a}.Infinite := by
  rw [quaternion_sq_roots_neg_real him hre]
  set s : ℝ := Real.sqrt (-a.re)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = -a.re := Real.sq_sqrt (by linarith)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦
      (⟨0, s * (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2),
        s * (2 * (n : ℝ)) / (1 + (n : ℝ) ^ 2), 0⟩ : ℍ[ℝ])) ?_ ?_
  · intro m n h
    have hi : s * (1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) =
        s * (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2) := congrArg QuaternionAlgebra.imI h
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hm_ne : 1 + (m : ℝ) ^ 2 ≠ 0 := by positivity
    have hn_ne : 1 + (n : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp at hi
    have hsq_eq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by nlinarith
    exact Nat.cast_injective
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n] : (m : ℝ) = n)
  · intro n; refine ⟨rfl, ?_⟩
    rw [Quaternion.normSq_def']
    have hden : 1 + (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hcalc : (0 : ℝ) ^ 2 + (s * (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ^ 2 +
        (s * (2 * (n : ℝ)) / (1 + (n : ℝ) ^ 2)) ^ 2 + 0 ^ 2 = s ^ 2 := by field_simp; ring
    simpa [hs_sq] using hcalc

/-- If `a ∈ ℍ[ℝ]` satisfies `a ^ 2 + 1 = 0`, then its square roots are `± (1 / √2) • (1 + a)`. -/
theorem quaternion_sqrt_of_sq_add_one_eq_zero {a : ℍ[ℝ]} (ha : a ^ 2 + 1 = 0) :
    {x : ℍ[ℝ] | x ^ 2 = a} =
      {(1 / Real.sqrt 2) • (1 + a), -((1 / Real.sqrt 2) • (1 + a))} := by
  have ha_sq : a ^ 2 = -1 := eq_neg_of_add_eq_zero_left ha
  have h1a_sq : (1 + a) ^ 2 = (2 : ℝ) • a := by
    rw [sq, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, ← sq, ha_sq, two_smul]; abel
  set r₀ : ℍ[ℝ] := (1 / Real.sqrt 2) • (1 + a)
  have hr₀_sq : r₀ ^ 2 = a := by
    rw [sq, smul_mul_smul_comm, ← sq (1 + a), h1a_sq, smul_smul]
    have h2 : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 2 = 1 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp; linarith
    rw [h2, one_smul]
  have ha_mem : a ∈ {x : ℍ[ℝ] | x ^ 2 = -1} := ha_sq
  rw [quaternion_sq_roots_neg_real (by simp) (by simp)] at ha_mem
  rcases ha_mem with ⟨ha_re, ha_norm⟩
  have ha_im_ne : a.im ≠ 0 := fun him ↦ by
    have h := Quaternion.re_add_im a; rw [ha_re, him, Quaternion.coe_zero, add_zero] at h
    rw [← h, map_zero] at ha_norm; simp at ha_norm
  have hr₀_re_pos : 0 < r₀.re := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [r₀, Quaternion.re_smul, Quaternion.re_add, Quaternion.re_one, ha_re, add_zero,
      smul_eq_mul, mul_one]; positivity
  obtain ⟨x₁, hx₁_pos, hset⟩ := quaternion_sq_roots_two (Or.inl ha_im_ne)
  have hr₀_mem : r₀ ∈ ({x₁, -x₁} : Set ℍ[ℝ]) := by rw [← hset]; exact hr₀_sq
  rcases hr₀_mem with hpos_eq | hneg
  · rw [← hpos_eq] at hset; exact hset
  · have hre_neg : r₀.re = -x₁.re := by simpa using congrArg QuaternionAlgebra.re hneg
    linarith

end SquareRoots

/-! ### Part 4: Polynomials with Given Roots -/

section PolynomialsWithGivenRoots

/-- The quadratic polynomial `p₁₂(x) = (x - x₁)(x - x₂)` over a ring `A`. -/
def quadPoly12 {A : Type*} [Ring A] (x₁ x₂ : A) : A → A := fun x ↦ (x - x₁) * (x - x₂)

/-- The quadratic polynomial `p₂₁(x) = (x - x₂)(x - x₁)` over a ring `A`. -/
def quadPoly21 {A : Type*} [Ring A] (x₁ x₂ : A) : A → A := fun x ↦ (x - x₂) * (x - x₁)

theorem quadPoly12_def {A : Type*} [Ring A] (x₁ x₂ : A) :
    quadPoly12 x₁ x₂ = fun x ↦ (x - x₁) * (x - x₂) := by rfl

theorem quadPoly21_def {A : Type*} [Ring A] (x₁ x₂ : A) :
    quadPoly21 x₁ x₂ = fun x ↦ (x - x₂) * (x - x₁) := by rfl

@[simp]
theorem quadPoly12_apply {A : Type*} [Ring A] (x₁ x₂ x : A) :
    quadPoly12 x₁ x₂ x = (x - x₁) * (x - x₂) := by rfl

@[simp]
theorem quadPoly21_apply {A : Type*} [Ring A] (x₁ x₂ x : A) :
    quadPoly21 x₁ x₂ x = (x - x₂) * (x - x₁) := by rfl

theorem quadPoly12_eq {A : Type*} [Ring A] (x₁ x₂ x : A) :
    quadPoly12 x₁ x₂ x = x ^ 2 - x₁ * x - x * x₂ + x₁ * x₂ := by
  rw [quadPoly12_apply, sub_mul, mul_sub, mul_sub, sq]; abel

theorem quadPoly21_eq {A : Type*} [Ring A] (x₁ x₂ x : A) :
    quadPoly21 x₁ x₂ x = x ^ 2 - x₂ * x - x * x₁ + x₂ * x₁ := by
  rw [quadPoly21_apply, sub_mul, mul_sub, mul_sub, sq]; abel

theorem quadPoly12_eval_left {A : Type*} [Ring A] (x₁ x₂ : A) : quadPoly12 x₁ x₂ x₁ = 0 := by simp
theorem quadPoly12_eval_right {A : Type*} [Ring A] (x₁ x₂ : A) : quadPoly12 x₁ x₂ x₂ = 0 := by simp
theorem quadPoly21_eval_left {A : Type*} [Ring A] (x₁ x₂ : A) : quadPoly21 x₁ x₂ x₁ = 0 := by simp
theorem quadPoly21_eval_right {A : Type*} [Ring A] (x₁ x₂ : A) : quadPoly21 x₁ x₂ x₂ = 0 := by simp

theorem quadPoly12_add {A : Type*} [Ring A] (x₁ x₂ : A) :
    quadPoly12 x₁ x₂ (x₁ + x₂) = x₂ * x₁ := by simp [quadPoly12_apply]

theorem quadPoly21_add {A : Type*} [Ring A] (x₁ x₂ : A) :
    quadPoly21 x₁ x₂ (x₁ + x₂) = x₁ * x₂ := by simp [quadPoly21_apply]

/-- If `x₁` and `x₂` do not commute, then `p₁₂` and `p₂₁` define distinct polynomial maps. -/
theorem quadPoly12_ne_quadPoly21 {A : Type*} [Ring A] {x₁ x₂ : A} (h : x₁ * x₂ ≠ x₂ * x₁) :
    quadPoly12 x₁ x₂ ≠ quadPoly21 x₁ x₂ := by
  intro heq; apply h
  have hval := congrFun heq (x₁ + x₂)
  rw [quadPoly12_add, quadPoly21_add] at hval; exact hval.symm

/-- Any tensor-linear combination `a₁ ∘ p₁₂(x) + a₂ ∘ p₂₁(x)` vanishes at both `x₁` and `x₂`. -/
theorem tensorCombo_quad_roots {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x₁ x₂ : A) (a₁ a₂ : A ⊗[R] Aᵐᵒᵖ) :
    (AlgHom.mulLeftRight R A a₁ (quadPoly12 x₁ x₂ x₁) +
        AlgHom.mulLeftRight R A a₂ (quadPoly21 x₁ x₂ x₁) = 0) ∧
      (AlgHom.mulLeftRight R A a₁ (quadPoly12 x₁ x₂ x₂) +
        AlgHom.mulLeftRight R A a₂ (quadPoly21 x₁ x₂ x₂) = 0) := by simp

theorem quadPoly12_qi_qj (x : ℍ[ℝ]) :
    quadPoly12 qi qj x = x ^ 2 - qi * x - x * qj + qk := by rw [quadPoly12_eq, qi_mul_qj]

theorem quadPoly21_qi_qj (x : ℍ[ℝ]) :
    quadPoly21 qi qj x = x ^ 2 - qj * x - x * qi - qk := by
  rw [quadPoly21_eq, qj_mul_qi, ← sub_eq_add_neg]

/-- Both `a₁ ∘ ((x - i)(x - j)) + a₂ ∘ ((x - j)(x - i))` and `x ^ 2 + 1` vanish at `i` and `j`. -/
theorem example_quad_roots_ij (a₁ a₂ : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ) :
    (AlgHom.mulLeftRight ℝ ℍ[ℝ] a₁ (quadPoly12 qi qj qi) +
        AlgHom.mulLeftRight ℝ ℍ[ℝ] a₂ (quadPoly21 qi qj qi) = 0) ∧
      (AlgHom.mulLeftRight ℝ ℍ[ℝ] a₁ (quadPoly12 qi qj qj) +
        AlgHom.mulLeftRight ℝ ℍ[ℝ] a₂ (quadPoly21 qi qj qj) = 0) ∧
      (qi ^ 2 + 1 = 0) ∧ (qj ^ 2 + 1 = 0) :=
  ⟨(tensorCombo_quad_roots qi qj a₁ a₂).1, (tensorCombo_quad_roots qi qj a₁ a₂).2,
    by rw [qi_sq, neg_add_cancel], by rw [qj_sq, neg_add_cancel]⟩

/-- There do not exist `ℝ`-linear maps `f₁, f₂ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]` such that
`f₁ (x ^ 2 - i * x - x * j + k) + f₂ (x ^ 2 - j * x - x * i - k) = x ^ 2 + 1` for all `x ∈ ℍ[ℝ]`.
-/
theorem not_exists_linearMap_combo_eq_sq_add_one :
    ¬ ∃ f₁ f₂ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], ∀ x : ℍ[ℝ],
      f₁ (x ^ 2 - qi * x - x * qj + qk) + f₂ (x ^ 2 - qj * x - x * qi - qk) = x ^ 2 + 1 := by
  rintro ⟨f₁, f₂, h⟩
  let Q : ℍ[ℝ] → ℍ[ℝ] := fun x ↦ f₁ (x ^ 2) + f₂ (x ^ 2)
  let L : ℍ[ℝ] → ℍ[ℝ] := fun x ↦ f₁ (qi * x + x * qj) + f₂ (qj * x + x * qi)
  let C : ℍ[ℝ] := f₁ qk - f₂ qk
  have hdecomp : ∀ x : ℍ[ℝ], Q x - L x + C = x ^ 2 + 1 := fun x ↦ by
    have hx := h x
    have ha1 : x ^ 2 - qi * x - x * qj + qk = x ^ 2 - (qi * x + x * qj) + qk := by abel
    have ha2 : x ^ 2 - qj * x - x * qi - qk = x ^ 2 - (qj * x + x * qi) - qk := by abel
    rw [ha1, ha2, map_add, map_sub, map_sub, map_sub] at hx
    dsimp only [Q, L, C]; rw [← hx]; abel
  have hC : C = 1 := by
    have h0 := hdecomp 0
    have hQ0 : Q 0 = 0 := by simp [Q]
    have hL0 : L 0 = 0 := by simp [L]
    rw [hQ0, hL0] at h0; simpa using h0
  have hQL : ∀ x : ℍ[ℝ], Q x - L x = x ^ 2 := fun x ↦
    add_right_cancel (by have hx := hdecomp x; rwa [hC] at hx)
  have hQ_neg : ∀ x : ℍ[ℝ], Q (-x) = Q x := fun x ↦ by dsimp only [Q]; rw [sq, neg_mul_neg, ← sq]
  have hL_neg : ∀ x : ℍ[ℝ], L (-x) = -L x := fun x ↦ by
    have h1 : qi * (-x) + (-x) * qj = -(qi * x + x * qj) := by rw [mul_neg, neg_mul, neg_add]
    have h2 : qj * (-x) + (-x) * qi = -(qj * x + x * qi) := by rw [mul_neg, neg_mul, neg_add]
    dsimp only [L]; rw [h1, h2, map_neg, map_neg, neg_add]
  have hdeg2 : ∀ x : ℍ[ℝ], Q x = x ^ 2 := fun x ↦ by
    have hpos := hQL x; have hneg := hQL (-x)
    have hnsq : (-x) ^ 2 = x ^ 2 := by rw [sq, neg_mul_neg, ← sq]
    rw [hQ_neg, hL_neg, sub_neg_eq_add, hnsq] at hneg
    have hsum : (2 : ℝ) • Q x = (2 : ℝ) • x ^ 2 := by
      rw [two_smul, two_smul]
      calc Q x + Q x = (Q x - L x) + (Q x + L x) := by abel
        _ = x ^ 2 + x ^ 2 := by rw [hpos, hneg]
    simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) hsum
  have hdeg1 : ∀ x : ℍ[ℝ], L x = 0 := fun x ↦ by
    have hpos := hQL x; rw [hdeg2 x] at hpos
    have hsub : x ^ 2 - (x ^ 2 - L x) = x ^ 2 - x ^ 2 := congrArg (x ^ 2 - ·) hpos
    simpa using hsub
  have hL1 : (f₁ qi + f₂ qi) + (f₁ qj + f₂ qj) = 0 := by
    have h1 := hdeg1 1; dsimp only [L] at h1
    rw [mul_one, one_mul, mul_one, one_mul, map_add, map_add] at h1; rw [← h1]; abel
  have hu : ((1 / Real.sqrt 2) • (1 + qi)) ^ 2 = qi := by
    change (1 / Real.sqrt 2) • (1 + qi) ∈ {x : ℍ[ℝ] | x ^ 2 = qi}
    rw [quaternion_sqrt_of_sq_add_one_eq_zero (by rw [qi_sq, neg_add_cancel])]
    exact Set.mem_insert _ _
  have hv : ((1 / Real.sqrt 2) • (1 + qj)) ^ 2 = qj := by
    change (1 / Real.sqrt 2) • (1 + qj) ∈ {x : ℍ[ℝ] | x ^ 2 = qj}
    rw [quaternion_sqrt_of_sq_add_one_eq_zero (by rw [qj_sq, neg_add_cancel])]
    exact Set.mem_insert _ _
  have hi_eq : f₁ qi + f₂ qi = qi := by
    have h1 := hdeg2 ((1 / Real.sqrt 2) • (1 + qi)); dsimp only [Q] at h1; rwa [hu] at h1
  have hj_eq : f₁ qj + f₂ qj = qj := by
    have h1 := hdeg2 ((1 / Real.sqrt 2) • (1 + qj)); dsimp only [Q] at h1; rwa [hv] at h1
  rw [hi_eq, hj_eq] at hL1
  have himI := congrArg QuaternionAlgebra.imI hL1; simp at himI

/-- There do not exist tensors `a₁, a₂ ∈ ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ` such that
`a₁ ∘ (x ^ 2 - i * x - x * j + k) + a₂ ∘ (x ^ 2 - j * x - x * i - k) = x ^ 2 + 1` for all
`x ∈ ℍ[ℝ]`. -/
theorem not_exists_tensor_combo_eq_sq_add_one :
    ¬ ∃ a₁ a₂ : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ, ∀ x : ℍ[ℝ],
      AlgHom.mulLeftRight ℝ ℍ[ℝ] a₁ (x ^ 2 - qi * x - x * qj + qk) +
        AlgHom.mulLeftRight ℝ ℍ[ℝ] a₂ (x ^ 2 - qj * x - x * qi - qk) = x ^ 2 + 1 := by
  rintro ⟨a₁, a₂, h⟩
  exact not_exists_linearMap_combo_eq_sq_add_one
    ⟨AlgHom.mulLeftRight ℝ ℍ[ℝ] a₁, AlgHom.mulLeftRight ℝ ℍ[ℝ] a₂, h⟩

end PolynomialsWithGivenRoots

end Papers.arxiv_2112_00613
