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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Complex.Module
public import Papers.arxiv_2112_00613.Basic
public import Papers.arxiv_2112_00613.Representation
public import Papers.arxiv_2112_00613.Roots

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples for Source Statement Discrepancies

Compiling counterexamples on genuine canonical carriers accompanying the formalization notes in
`README.md#formalization-notes` for Aleks Kleyn, *Polynomial in Non-Commutative Algebra*
(`arXiv:2112.00613v1`).

## Main declarations

- `erratum_homogPoly_complex_conj_isHomogeneous`, `erratum_homogPoly_complex_conj_not_tensor`:
  complex conjugation on the `ℝ`-algebra `ℂ` is a degree-`1` homogeneous polynomial not
  representable by any tensor in `⨂[ℝ]^2 ℂ` (Section 2, Theorem 2.3).
- `erratumComplexIdemp`, `erratum_nonsingular_complex_isNonsingular`,
  `erratum_nonsingular_complex_not_tensor_unit`: `(1 / 2) • (1 ⊗ 1 - I ⊗ I)` in `ℂ ⊗[ℝ] ℂᵐᵒᵖ`
  induces `LinearMap.id` (hence is nonsingular), yet has no multiplicative inverse in
  `ℂ ⊗[ℝ] ℂᵐᵒᵖ` (Section 4, Theorem `nonsingular tensor`).
- `erratum_singular_ker_no_solution`, `erratum_singular_not_ker_has_solution`,
  `erratum_singular_finite_field_finite_sols`: for singular tensors, solvability of `a ∘ x = b` is
  characterized by `b ∈ range(a)` rather than `b ∈ ker(a)` (witnessed on `ℍ[ℝ]` by
  `i ⊗ 1 - 1 ⊗ i`), and infinitude of solutions requires an infinite base field (witnessed on
  `ZMod 2`) (Section 4, second theorem on linear equations).
- `erratum_ex102_tensor_step_false`: counterexample at `x = 0` showing that the step in Equation
  `q1+q2 5 x,2` (and Equation `r= 8`) misplaces the rightmost tensor factor `j` (Section 10).

## Source correspondence

- `Preface.Monomial.English.tex` (Section 2, Theorem 2.3; Section 4, Theorems `nonsingular tensor`
  and linear equation solvability) and `Stmt.2021.11.26.Eq.tex` (`q1+q2 5 x,2`, `r= 8`),
  `arXiv:2112.00613v1`. Every theorem in this file witnesses an item documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_00613

open scoped TensorProduct Quaternion

/-! ### Erratum 1: Homogeneous Polynomials over General `D`-Algebras (Section 2, Theorem 2.3) -/

/-- Complex conjugation `Complex.conjAe` is a homogeneous polynomial of degree `1` over the
`ℝ`-algebra `ℂ`. -/
theorem erratum_homogPoly_complex_conj_isHomogeneous :
    IsHomogeneousPoly ℝ ℂ 1 Complex.conjAe := by
  rw [isHomogeneousPoly_iff]
  refine ⟨{ toFun := fun v ↦ Complex.conjAe (v 0)
            map_update_add' := by
              intro inst v i x y
              have h : inst = instDecidableEqFin 1 := Subsingleton.elim _ _
              subst h
              have hi : i = 0 := Fin.eq_zero i
              subst hi
              simp
            map_update_smul' := by
              intro inst v i r x
              have h : inst = instDecidableEqFin 1 := Subsingleton.elim _ _
              subst h
              have hi : i = 0 := Fin.eq_zero i
              subst hi
              simp }, fun x ↦ rfl⟩

private theorem mulLeftRight_complex_mul_I (s : ℂ ⊗[ℝ] ℂᵐᵒᵖ) (x : ℂ) :
    AlgHom.mulLeftRight ℝ ℂ s (Complex.I * x) = Complex.I * AlgHom.mulLeftRight ℝ ℂ s x := by
  refine TensorProduct.inductionOn s ?_ ?_
  · intro a b
    simp only [AlgHom.mulLeftRight_apply]
    ring
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv, mul_add]

/-- Counterexample to Section 2, Theorem 2.3 without a central-simple/Azumaya hypothesis: no
tensor `t ∈ ⨂[ℝ]^2 ℂ` evaluates to complex conjugation on `ℂ`. -/
theorem erratum_homogPoly_complex_conj_not_tensor (t : ⨂[ℝ]^2 ℂ) :
    tensorEvalHomog ℝ ℂ 1 t ≠ Complex.conjAe := by
  intro h
  have h1 : tensorEvalHomog ℝ ℂ 1 t 1 = 1 := by
    rw [h]
    simp
  have hI : tensorEvalHomog ℝ ℂ 1 t Complex.I = -Complex.I := by
    rw [h]
    simp
  have hcomm : tensorEvalHomog ℝ ℂ 1 t Complex.I = Complex.I * tensorEvalHomog ℝ ℂ 1 t 1 := by
    rw [tensorEvalHomog_one_eq_mulLeftRight, tensorEvalHomog_one_eq_mulLeftRight]
    simpa [mul_one] using mulLeftRight_complex_mul_I (tensorTwoEquiv ℝ ℂ t) 1
  rw [h1, hI, mul_one] at hcomm
  have him := congrArg Complex.im hcomm
  simp at him
  linarith

/-! ### Erratum 2: Tensor-Algebra Invertibility vs Nonsingularity (Section 4, Theorem 4.2) -/

/-- The nontrivial idempotent `(1 / 2) • (1 ⊗ 1 - I ⊗ op I) ∈ ℂ ⊗[ℝ] ℂᵐᵒᵖ`. -/
noncomputable def erratumComplexIdemp : ℂ ⊗[ℝ] ℂᵐᵒᵖ :=
  (1 / 2 : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂᵐᵒᵖ) - Complex.I ⊗ₜ[ℝ] MulOpposite.op Complex.I)

/-- `erratumComplexIdemp` induces the identity transformation on `ℂ`. -/
theorem erratum_nonsingular_complex_mulLeftRight :
    AlgHom.mulLeftRight ℝ ℂ erratumComplexIdemp = LinearMap.id := by
  ext x
  simp only [erratumComplexIdemp, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one,
    LinearMap.id_apply]
  have hI : Complex.I * x * Complex.I = -x := by
    calc
      Complex.I * x * Complex.I = (Complex.I * Complex.I) * x := by ring
      _ = -x := by simp
  rw [hI, sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
  norm_num

/-- `erratumComplexIdemp` is a nonsingular tensor with respect to `Complex.basisOneI`. -/
theorem erratum_nonsingular_complex_isNonsingular :
    IsNonsingularTensor Complex.basisOneI erratumComplexIdemp := by
  rw [isNonsingularTensor_iff, erratum_nonsingular_complex_mulLeftRight,
    LinearMap.toMatrix_id, Matrix.det_one]
  exact one_ne_zero

private noncomputable def complexTwistMap : (ℂ ⊗[ℝ] ℂᵐᵒᵖ) →ₗ[ℝ] ℂ :=
  TensorProduct.lift
    { toFun := fun z ↦
        { toFun := fun w ↦ z * Complex.conjAe w.unop
          map_add' := fun w₁ w₂ ↦ by simp [mul_add]
          map_smul' := fun r w ↦ by
            simp only [RingHom.id_apply, MulOpposite.unop_smul, Complex.conjAe_coe,
              Complex.real_smul, map_mul, Complex.conj_ofReal]
            ring }
      map_add' := fun z₁ z₂ ↦ by
        apply LinearMap.ext
        intro w
        simp [add_mul]
      map_smul' := fun r z ↦ by
        apply LinearMap.ext
        intro w
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk]
        exact smul_mul_assoc r z _ }

/-- Counterexample to the tensor-algebra inverse equation `a * c = 1` in Section 4, Theorem
`nonsingular tensor` without injectivity of `AlgHom.mulLeftRight`: `erratumComplexIdemp` is
nonsingular yet is a zero divisor in `ℂ ⊗[ℝ] ℂᵐᵒᵖ`, so no `c` satisfies `a * c = 1`. -/
theorem erratum_nonsingular_complex_not_tensor_unit (c : ℂ ⊗[ℝ] ℂᵐᵒᵖ) :
    erratumComplexIdemp * c ≠ 1 := by
  intro hac
  let ePlus : ℂ ⊗[ℝ] ℂᵐᵒᵖ :=
    (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂᵐᵒᵖ) + Complex.I ⊗ₜ[ℝ] MulOpposite.op Complex.I
  have hzero : ePlus * erratumComplexIdemp = 0 := by
    simp only [ePlus, erratumComplexIdemp, mul_smul_comm, add_mul, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← MulOpposite.op_mul,
      Complex.I_mul_I, MulOpposite.op_neg, MulOpposite.op_one,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    rw [add_comm ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂᵐᵒᵖ)), sub_self, smul_zero]
  have hePlus_eq : ePlus = 0 := by
    calc
      ePlus = ePlus * 1 := (mul_one ePlus).symm
      _ = ePlus * (erratumComplexIdemp * c) := by rw [hac]
      _ = (ePlus * erratumComplexIdemp) * c := (mul_assoc ePlus erratumComplexIdemp c).symm
      _ = 0 := by rw [hzero, zero_mul]
  have htw : complexTwistMap ePlus = 2 := by
    simp only [complexTwistMap, ePlus, map_add, TensorProduct.lift.tmul, LinearMap.coe_mk,
      AddHom.coe_mk, MulOpposite.unop_one, MulOpposite.unop_op, map_one, Complex.conjAe_coe,
      Complex.conj_I, mul_one, mul_neg, Complex.I_mul_I, neg_neg]
    norm_num
  rw [hePlus_eq, map_zero] at htw
  norm_num at htw

/-! ### Erratum 3: Singular Linear Equations (`ker` vs `range` and Finite Fields, Section 4) -/

/-- Counterexample showing `b ∈ ker(a)` does NOT imply solvability of `a ∘ x = b`: for the
singular quaternion tensor `commITensor = i ⊗ 1 - 1 ⊗ i`, `1 ∈ ker` yet `commITensor ∘ x = 1` has
no solution. -/
theorem erratum_singular_ker_no_solution :
    (1 : ℍ[ℝ]) ∈ LinearMap.ker (AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor) ∧
      ∀ x : ℍ[ℝ], AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor x ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, mulLeftRight_commITensor]
    simp
  · intro x hx
    rw [mulLeftRight_commITensor] at hx
    exact no_root_ix_sub_xi_sub_one x (sub_eq_zero.mpr hx)

/-- Counterexample showing `b ∉ ker(a)` does NOT obstruct solvability of `a ∘ x = b`: for
`commITensor = i ⊗ 1 - 1 ⊗ i`, `k ∉ ker` yet `commITensor ∘ x = k` has a solution (`x = (1/2)j`). -/
theorem erratum_singular_not_ker_has_solution :
    qk ∉ LinearMap.ker (AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor) ∧
      ∃ x : ℍ[ℝ], AlgHom.mulLeftRight ℝ ℍ[ℝ] commITensor x = qk := by
  refine ⟨?_, ⟨⟨0, 0, 1 / 2, 0⟩, ?_⟩⟩
  · rw [LinearMap.mem_ker, mulLeftRight_commITensor, qi_mul_qk, qk_mul_qi]
    intro h
    have hj := congrArg QuaternionAlgebra.imJ h
    simp at hj
    linarith
  · rw [mulLeftRight_commITensor]
    have hmem : (⟨0, 0, 1 / 2, 0⟩ : ℍ[ℝ]) ∈ {x : ℍ[ℝ] | qi * x - x * qi - qk = 0} := by
      rw [roots_ix_sub_xi_sub_k]
      exact ⟨0, 0, rfl⟩
    exact sub_eq_zero.mp hmem

section FiniteFieldCounterexample

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Counterexample showing infinitude of solutions in the singular case requires an infinite base
field: over `ZMod 2`, the zero tensor is singular and `0 ∈ range`, yet the solution set is
finite. -/
theorem erratum_singular_finite_field_finite_sols :
    ¬ IsNonsingularTensor (Module.Basis.singleton Unit (ZMod 2))
        (0 : ZMod 2 ⊗[ZMod 2] (ZMod 2)ᵐᵒᵖ) ∧
      (0 : ZMod 2) ∈ LinearMap.range (AlgHom.mulLeftRight (ZMod 2) (ZMod 2) 0) ∧
      {x : ZMod 2 | AlgHom.mulLeftRight (ZMod 2) (ZMod 2) 0 x = 0}.Finite := by
  refine ⟨?_, ⟨0, by simp⟩, Set.toFinite _⟩
  rw [isNonsingularTensor_iff, map_zero, map_zero, Matrix.det_zero]
  simp

end FiniteFieldCounterexample

/-! ### Erratum 4: Tensor-Factor Misplacement in Section 10 (`q1+q2 5 x,2` and `r= 8`) -/

/-- Counterexample at `x = 0` showing that the intermediate tensor identity printed in Equation
`q1+q2 5 x,2` (`-(x - j) ⊗ j + (((-j ⊗ 1 - 1 ⊗ k + 1 ⊗ j + x ⊗ 1) ∘ (x - j)) ⊗ 1)` compared with
`((-j ⊗ 1 - 1 ⊗ k + x ⊗ 1) ∘ (x - j)) ⊗ 1`) fails because `j` does not commute with `x - k`. -/
theorem erratum_ex102_tensor_step_false :
    AlgHom.mulLeftRight ℝ ℍ[ℝ]
        (-((0 : ℍ[ℝ]) - qj) ⊗ₜ[ℝ] MulOpposite.op qj +
          ((-qj * ((0 : ℍ[ℝ]) - qj) - ((0 : ℍ[ℝ]) - qj) * qk +
            ((0 : ℍ[ℝ]) - qj) * qj + (0 : ℍ[ℝ]) * ((0 : ℍ[ℝ]) - qj)) ⊗ₜ[ℝ] 1))
        ((0 : ℍ[ℝ]) - qk) ≠
      AlgHom.mulLeftRight ℝ ℍ[ℝ]
        ((-qj * ((0 : ℍ[ℝ]) - qj) - ((0 : ℍ[ℝ]) - qj) * qk +
          (0 : ℍ[ℝ]) * ((0 : ℍ[ℝ]) - qj)) ⊗ₜ[ℝ] 1)
        ((0 : ℍ[ℝ]) - qk) := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp at hk
  linarith

end Papers.arxiv_2112_00613
