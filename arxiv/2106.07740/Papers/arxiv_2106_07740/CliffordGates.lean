module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07740.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Actions, Pauli Algebra, and Standard Clifford Gates

This module develops matrix and Pauli actions on `QubitHilbert ι` (`toEuclideanLin_apply_ofLp`,
`inner_toEuclideanLin_left`), proves group closure of `IsCliffordUnitary`, and constructs the
standard Clifford unitaries used across our formalization:

* `linearBasisGate` (invertible `ZMod 2`-linear basis changes $U_T |v\rangle = |Tv\rangle$).
* `singleS` (single-qubit phase gate $S_q = \mathrm{diag}(1, i)$), `gateCZ` ($CZ_{p,q}$),
  `singleH` (Hadamard gate $H_q$), `diagPhaseGate` (general diagonal quadratic-phase Clifford
  fixing $|0^n\rangle$), `cliffordA` ($A = e^{-i\pi/4} S X$), and `tensorLeftGate` ($U \otimes I$).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod2_add_self {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod2_add_self (x q)

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_add_self, ZMod.val_one]

private lemma prod_neg_one_pow_val {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

private lemma I_pow_mod_four (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, I_pow_mod_four (a + b).val, I_pow_mod_four (a.val + b.val)]
  congr 1; revert a b; decide

/-! ### 1. Matrix, unitary, and Pauli operator actions on `QubitHilbert` -/

section MatrixAndPauli

/-- Coordinate formula for `Matrix.toEuclideanLin A ψ`. -/
theorem toEuclideanLin_apply_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (ψ : EuclideanSpace ℂ n) (u : m) :
    (Matrix.toEuclideanLin A ψ).ofLp u = ∑ v : n, A u v * ψ.ofLp v := by
  rfl

/-- Compatibility of `Matrix.toEuclideanLin` with matrix multiplication. -/
theorem toEuclideanLin_mul_apply {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℂ) (B : Matrix n k ℂ) (ψ : EuclideanSpace ℂ k) :
    Matrix.toEuclideanLin (A * B) ψ = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext u
  simp only [toEuclideanLin_apply_ofLp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring

/-- Action of the identity matrix via `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (ψ : EuclideanSpace ℂ m) :
    Matrix.toEuclideanLin (1 : Matrix m m ℂ) ψ = ψ := by
  ext u
  rw [toEuclideanLin_apply_ofLp]
  simp [Matrix.one_apply]

/-- Adjoint identity for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (ψ : EuclideanSpace ℂ n) (φ : EuclideanSpace ℂ m) :
    ⟪Matrix.toEuclideanLin A ψ, φ⟫_ℂ = ⟪ψ, Matrix.toEuclideanLin Aᴴ φ⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Unitary matrices preserve inner products on `QubitHilbert ι`. -/
theorem inner_toEuclideanLin_of_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ) (ψ φ : QubitHilbert ι) :
    ⟪Matrix.toEuclideanLin U ψ, Matrix.toEuclideanLin U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply]
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [h1, toEuclideanLin_one_apply]

/-- Unitary matrices preserve norms on `QubitHilbert ι`. -/
theorem norm_toEuclideanLin_of_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanLin U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h := inner_toEuclideanLin_of_mem_unitary hU ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U ψ), norm_nonneg ψ]

/-- Explicit computational-basis action of a multi-qubit Pauli operator `P`. -/
theorem pauliOp_toLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PauliOp ι) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (P.toLin ψ).ofLp u =
      (Complex.I ^ P.phase.val) *
        (∏ q : ι, (-1 : ℂ) ^ (P.zVec q * (u q + P.xVec q)).val) *
        ψ.ofLp (u + P.xVec) := by
  rw [PauliOp.toLin_def, toEuclideanLin_apply_ofLp]
  rw [Finset.sum_eq_single (u + P.xVec)]
  · have hadd : u + P.xVec + P.xVec = u := by
      rw [add_assoc, fun_zmod2_add_self, add_zero]
    simp [PauliOp.toMatrix_apply, hadd]
  · intro v _ hv
    have hne : u ≠ v + P.xVec := by
      intro h; apply hv; rw [h, add_assoc, fun_zmod2_add_self, add_zero]
    simp [PauliOp.toMatrix_apply, hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Every Pauli operator matrix lies in the unitary group. -/
theorem pauliOp_toMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PauliOp ι) :
    P.toMatrix ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact P.toMatrix_conjTranspose_mul_self

/-- Every unsigned Hermitian Pauli squares to `1`. -/
theorem hermitianPauli_mul_self {ι : Type*} [Fintype ι] (f : ι → ZMod 2 × ZMod 2) :
    hermitianPauli f * hermitianPauli f = 1 := by
  rw [hermitianPauli_eq]
  exact PauliOp.ofLocalFactors_zero_mul_self f

/-- Every unsigned Hermitian Pauli matrix is self-adjoint. -/
theorem hermitianPauli_conjTranspose {ι : Type*} [Fintype ι] (f : ι → ZMod 2 × ZMod 2) :
    (hermitianPauli f).toMatrixᴴ = (hermitianPauli f).toMatrix := by
  classical
  have hmul := (hermitianPauli f).toMatrix_conjTranspose_mul_self
  have hsq : (hermitianPauli f).toMatrix * (hermitianPauli f).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hermitianPauli_mul_self, PauliOp.toMatrix_one]
  calc
    (hermitianPauli f).toMatrixᴴ
      = (hermitianPauli f).toMatrixᴴ *
          ((hermitianPauli f).toMatrix * (hermitianPauli f).toMatrix) := by rw [hsq, Matrix.mul_one]
    _ = ((hermitianPauli f).toMatrixᴴ * (hermitianPauli f).toMatrix) *
          (hermitianPauli f).toMatrix := by rw [Matrix.mul_assoc]
    _ = (hermitianPauli f).toMatrix := by rw [hmul, Matrix.one_mul]

/-- Unsigned Hermitian Pauli linear maps are symmetric with respect to the inner product. -/
theorem hermitianPauli_toLin_isSymmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 2 × ZMod 2) (ψ φ : QubitHilbert ι) :
    ⟪(hermitianPauli f).toLin ψ, φ⟫_ℂ = ⟪ψ, (hermitianPauli f).toLin φ⟫_ℂ := by
  rw [PauliOp.toLin_def, inner_toEuclideanLin_left, hermitianPauli_conjTranspose]

/-- Every Pauli expectation value `⟨ψ | P_f | ψ⟩` is real. -/
theorem pauliExpectation_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : QubitHilbert ι) (f : ι → ZMod 2 × ZMod 2) :
    (pauliExpectation ψ f).im = 0 := by
  have hconj : star (pauliExpectation ψ f) = pauliExpectation ψ f := by
    rw [pauliExpectation_eq, Complex.star_def, inner_conj_symm, hermitianPauli_toLin_isSymmetric]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

end MatrixAndPauli

/-! ### 2. Clifford group closure and standard Clifford gates -/

section CliffordGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity matrix is a Clifford unitary. -/
theorem isCliffordUnitary_one :
    IsCliffordUnitary (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :=
  isCliffordUnitary_iff.mpr ⟨Submonoid.one_mem _, fun P ↦ ⟨P, by simp⟩⟩

/-- The product of two Clifford unitaries is a Clifford unitary. -/
theorem isCliffordUnitary_mul {U V : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine isCliffordUnitary_iff.mpr
    ⟨Submonoid.mul_mem _ hU.mem_unitaryGroup hV.mem_unitaryGroup, fun P ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := hV.conj_pauli P
  obtain ⟨R, hR⟩ := hU.conj_pauli Q
  refine ⟨R, ?_⟩
  calc
    (U * V) * P.toMatrix * (U * V)ᴴ
      = U * (V * P.toMatrix * Vᴴ) * Uᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = U * Q.toMatrix * Uᴴ := by rw [hQ]
    _ = R.toMatrix := hR

/-- The conjugate transpose (inverse) of a Clifford unitary is a Clifford unitary. -/
theorem isCliffordUnitary_conjTranspose {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) :
    IsCliffordUnitary Uᴴ := by
  have hU_mem : Uᴴ ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Uᴴ * Uᴴᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup
  refine isCliffordUnitary_iff.mpr ⟨hU_mem, ?_⟩
  choose f hf using hU.conj_pauli
  have hleft : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.mem_unitaryGroup
  have hinj : Function.Injective f := by
    intro P₁ P₂ hEq
    apply PauliOp.toMatrix_injective
    have h1 : U * P₁.toMatrix * Uᴴ = U * P₂.toMatrix * Uᴴ := by rw [hf P₁, hf P₂, hEq]
    calc
      P₁.toMatrix = (Uᴴ * U) * P₁.toMatrix * (Uᴴ * U) := by
        rw [hleft, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * P₁.toMatrix * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * P₂.toMatrix * Uᴴ) * U := by rw [h1]
      _ = (Uᴴ * U) * P₂.toMatrix * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = P₂.toMatrix := by rw [hleft, Matrix.one_mul, Matrix.mul_one]
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  intro P
  obtain ⟨Q, rfl⟩ := hsurj P
  refine ⟨Q, ?_⟩
  calc
    Uᴴ * (f Q).toMatrix * Uᴴᴴ
      = Uᴴ * (U * Q.toMatrix * Uᴴ) * U := by rw [← hf Q, Matrix.conjTranspose_conjTranspose]
    _ = (Uᴴ * U) * Q.toMatrix * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = Q.toMatrix := by rw [hleft, Matrix.one_mul, Matrix.mul_one]

/-- Multiplying a Clifford unitary by a unit complex phase yields a Clifford unitary. -/
theorem isCliffordUnitary_smul {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) {ω : ℂ} (hω : ‖ω‖ = 1) :
    IsCliffordUnitary (ω • U) := by
  have hωmul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]
    simp
  refine isCliffordUnitary_iff.mpr ⟨?_, fun P ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change (ω • U) * (ω • U)ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hωmul, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp hU.mem_unitaryGroup
  · obtain ⟨Q, hQ⟩ := hU.conj_pauli P
    refine ⟨Q, ?_⟩
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm (star ω) ω, hωmul, one_smul, hQ]

/-- Every Pauli operator matrix is a Clifford unitary. -/
theorem isCliffordUnitary_pauli (P : PauliOp ι) : IsCliffordUnitary P.toMatrix := by
  refine isCliffordUnitary_iff.mpr ⟨pauliOp_toMatrix_mem_unitaryGroup P, fun Q ↦ ⟨P * Q * P⁻¹, ?_⟩⟩
  have hct : P.toMatrixᴴ = (P⁻¹).toMatrix := by
    calc
      P.toMatrixᴴ = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
      _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
        rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
      _ = (P⁻¹).toMatrix := by rw [P.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  rw [hct, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]

/-- Any natural power of a Clifford unitary is a Clifford unitary. -/
theorem isCliffordUnitary_pow {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) : ∀ k : ℕ, IsCliffordUnitary (U ^ k)
  | 0 => isCliffordUnitary_one
  | k + 1 => by rw [pow_succ]; exact isCliffordUnitary_mul (isCliffordUnitary_pow hU k) hU

/-- The product of a list of Clifford unitaries is a Clifford unitary. -/
theorem isCliffordUnitary_list_prod :
    ∀ L : List (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ),
      (∀ M ∈ L, IsCliffordUnitary M) → IsCliffordUnitary L.prod
  | [], _ => isCliffordUnitary_one
  | M :: L, h => by
    rw [List.prod_cons]
    exact isCliffordUnitary_mul (h M (by simp))
      (isCliffordUnitary_list_prod L fun N hN ↦ h N (by simp [hN]))

/-- Invertible `ZMod 2`-linear basis-change gate `U_T |v⟩ = |T v⟩`. -/
def linearBasisGate (T : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u = T v then 1 else 0

/-- Coordinate action of `linearBasisGate T`. -/
theorem linearBasisGate_mulVec (T : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2))
    (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (Matrix.toEuclideanLin (linearBasisGate T) ψ).ofLp u = ψ.ofLp (T.symm u) := by
  rw [toEuclideanLin_apply_ofLp, Finset.sum_eq_single (T.symm u)]
  · simp [linearBasisGate]
  · intro v _ hv
    have hne : u ≠ T v := fun h ↦ hv (by rw [h, LinearEquiv.symm_apply_apply])
    simp [linearBasisGate, hne]
  · intro h; exact (h (mem_univ _)).elim

/-- `linearBasisGate T` fixes `|0^n⟩`. -/
theorem linearBasisGate_ketZero (T : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    Matrix.toEuclideanLin (linearBasisGate T) (ket 0) = ket 0 := by
  ext u
  rw [linearBasisGate_mulVec, ket_apply, ket_apply]
  have hiff : T.symm u = 0 ↔ u = 0 :=
    ⟨fun h ↦ by have := congrArg T h; simpa using this, fun h ↦ by simp [h]⟩
  simp [hiff]

/-- Explicit Pauli conjugation formula for `linearBasisGate T`. -/
theorem linearBasisGate_conj_pauli (T : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (P : PauliOp ι) :
    linearBasisGate T * P.toMatrix * (linearBasisGate T)ᴴ =
      (PauliOp.mk P.phase (T P.xVec)
        (fun q ↦ ∑ r : ι, P.zVec r * (T.symm (Pi.single q 1)) r)).toMatrix := by
  let z' : ι → ZMod 2 := fun q ↦ ∑ r : ι, P.zVec r * (T.symm (Pi.single q 1)) r
  ext u w
  rw [Matrix.mul_apply]
  have h1 : ∀ y : ι → ZMod 2,
      (linearBasisGate T * P.toMatrix) u y = P.toMatrix (T.symm u) y := fun y ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (T.symm u)]
    · simp [linearBasisGate]
    · intro v _ hv
      have hne : u ≠ T v := fun h ↦ hv (by rw [h, LinearEquiv.symm_apply_apply])
      simp [linearBasisGate, hne]
    · intro h; exact (h (mem_univ _)).elim
  simp_rw [h1]
  rw [Finset.sum_eq_single (T.symm w)]
  · have hct : (linearBasisGate T)ᴴ (T.symm w) w = 1 := by simp [linearBasisGate]
    rw [hct, mul_one, PauliOp.toMatrix_apply, PauliOp.toMatrix_apply]
    have hiff : T.symm u = T.symm w + P.xVec ↔ u = w + T P.xVec := by
      constructor
      · intro h; have := congrArg T h; simpa [map_add] using this
      · intro h; have := congrArg T.symm h; simpa [map_add] using this
    by_cases hu : u = w + T P.xVec
    · have hu' : T.symm u = T.symm w + P.xVec := hiff.mpr hu
      simp only [hu', ↓reduceIte]
      simp only [hu, ↓reduceIte]
      congr 1
      rw [prod_neg_one_pow_val, prod_neg_one_pow_val]
      congr 2
      have hw_expand : T.symm w = ∑ q : ι, w q • T.symm (Pi.single q 1) := by
        have hw0 : w = ∑ q : ι, w q • (Pi.single q (1 : ZMod 2) : ι → ZMod 2) := by
          ext q₀; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw0]
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
      calc
        ∑ r : ι, P.zVec r * (T.symm w) r
          = ∑ r : ι, P.zVec r * ∑ q : ι, w q * (T.symm (Pi.single q 1)) r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hw_expand]; simp [Finset.sum_apply]
        _ = ∑ r : ι, ∑ q : ι, P.zVec r * (w q * (T.symm (Pi.single q 1)) r) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
        _ = ∑ q : ι, ∑ r : ι, P.zVec r * (w q * (T.symm (Pi.single q 1)) r) := Finset.sum_comm
        _ = ∑ q : ι, z' q * w q := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [z', Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
    · have hu' : T.symm u ≠ T.symm w + P.xVec := mt hiff.mp hu
      simp [hu, hu']
  · intro y _ hy
    have hne : w ≠ T y := fun h ↦ hy (by rw [h, LinearEquiv.symm_apply_apply])
    simp [linearBasisGate, hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Every `linearBasisGate T` is a Clifford unitary. -/
theorem isCliffordUnitary_linearBasisGate (T : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    IsCliffordUnitary (linearBasisGate T) := by
  refine isCliffordUnitary_iff.mpr ⟨?_, fun P ↦ ⟨_, linearBasisGate_conj_pauli T P⟩⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext u w
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ v : ι → ZMod 2, linearBasisGate T u v * star (linearBasisGate T w v)) =
    if u = w then 1 else 0
  rw [Finset.sum_eq_single (T.symm u)]
  · by_cases huw : u = w
    · subst huw; simp [linearBasisGate]
    · have hne : w ≠ u := Ne.symm huw
      simp [linearBasisGate, huw, hne]
  · intro v _ hv
    have hne : u ≠ T v := fun h ↦ hv (by rw [h, LinearEquiv.symm_apply_apply])
    simp [linearBasisGate, hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Single-qubit phase gate `S_q = diag(1, i)` acting on qubit `q`. -/
def singleS (q : ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.diagonal fun u ↦ Complex.I ^ (u q).val

/-- Coordinate action of `singleS q`. -/
theorem singleS_apply_ofLp (q : ι) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (Matrix.toEuclideanLin (singleS q) ψ).ofLp u = Complex.I ^ (u q).val * ψ.ofLp u := by
  rw [toEuclideanLin_apply_ofLp, singleS]
  simp [Matrix.diagonal_apply]

/-- `singleS q` fixes `|0^n⟩`. -/
theorem singleS_ketZero (q : ι) : Matrix.toEuclideanLin (singleS q) (ket 0) = ket 0 := by
  ext u
  rw [singleS_apply_ofLp, ket_apply]
  by_cases hu : u = 0
  · subst hu; simp
  · simp [hu]

/-- `singleS q` is a Clifford unitary. -/
theorem isCliffordUnitary_singleS (q : ι) : IsCliffordUnitary (singleS q) := by
  refine isCliffordUnitary_iff.mpr ⟨?_, ?_⟩
  · rw [singleS, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext u <;> simp [star_pow, ← mul_pow]
  · intro P
    let z' : ι → ZMod 2 := Function.update P.zVec q (P.zVec q + P.xVec q)
    let ph' : ZMod 4 := P.phase + ((P.xVec q).val : ZMod 4)
    refine ⟨⟨ph', P.xVec, z'⟩, ?_⟩
    ext u w
    simp only [singleS, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose,
      PauliOp.toMatrix_apply, Pi.star_apply]
    by_cases hu : u = w + P.xVec
    · subst hu
      simp only [↓reduceIte, Pi.add_apply]
      rw [star_pow, Complex.star_def, Complex.conj_I]
      have hphase : Complex.I ^ (w q + P.xVec q).val * (-Complex.I) ^ (w q).val =
          Complex.I ^ ((P.xVec q).val : ZMod 4).val * (-1 : ℂ) ^ (P.xVec q * w q).val := by
        have h1 : (1 : ZMod 4).val = 1 := by decide
        rcases zmod2_cases (w q) with hw | hw <;> rcases zmod2_cases (P.xVec q) with hx | hx
        · simp [hw, hx]
        · simp [hw, hx, ZMod.val_one, h1]
        · simp [hw, hx, ZMod.val_one]
        · simp [hw, hx, zmod2_add_self, ZMod.val_one, h1]
      have hprod : (∏ r : ι, (-1 : ℂ) ^ (z' r * w r).val) =
          (-1 : ℂ) ^ (P.xVec q * w q).val * ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val := by
        rw [prod_neg_one_pow_val, prod_neg_one_pow_val, ← neg_one_pow_zmod2_add]
        congr 2
        rw [← Finset.add_sum_erase _ _ (mem_univ q), ← Finset.add_sum_erase _ _ (mem_univ q)]
        have herase : ∑ r ∈ Finset.univ.erase q, z' r * w r =
            ∑ r ∈ Finset.univ.erase q, P.zVec r * w r :=
          Finset.sum_congr rfl fun r hr ↦ by
            simp [z', Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [herase]; simp only [z', Function.update_self]; ring
      rw [hprod, I_pow_zmod4_add]
      calc
        Complex.I ^ (w q + P.xVec q).val *
            (Complex.I ^ P.phase.val * ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val) *
            (-Complex.I) ^ (w q).val
          = (Complex.I ^ (w q + P.xVec q).val * (-Complex.I) ^ (w q).val) *
              Complex.I ^ P.phase.val * ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val := by ring
        _ = Complex.I ^ P.phase.val * Complex.I ^ ((P.xVec q).val : ZMod 4).val *
              ((-1 : ℂ) ^ (P.xVec q * w q).val *
                ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val) := by rw [hphase]; ring
    · simp [hu]

/-- Power of `singleS q` is a diagonal matrix. -/
theorem singleS_pow_apply_ofLp (q : ι) (k : ℕ) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (Matrix.toEuclideanLin (singleS q ^ k) ψ).ofLp u =
      (Complex.I ^ (u q).val) ^ k * ψ.ofLp u := by
  have hdiag : ∀ m : ℕ, singleS q ^ m = Matrix.diagonal fun v ↦ (Complex.I ^ (v q).val) ^ m := by
    intro m; induction m with
    | zero => simp [Matrix.diagonal_one]
    | succ m ih =>
      rw [pow_succ, ih, singleS, Matrix.diagonal_mul_diagonal]
      congr 1
  rw [hdiag k, toEuclideanLin_apply_ofLp]
  simp [Matrix.diagonal_apply]

/-- Two-qubit controlled-`Z` gate `CZ_{p, q}` acting on distinct qubits `p ≠ q`. -/
def gateCZ (p q : ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.diagonal fun u ↦ (-1 : ℂ) ^ (u p * u q).val

/-- Coordinate action of `gateCZ p q`. -/
theorem gateCZ_apply_ofLp (p q : ι) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (Matrix.toEuclideanLin (gateCZ p q) ψ).ofLp u =
      (-1 : ℂ) ^ (u p * u q).val * ψ.ofLp u := by
  rw [toEuclideanLin_apply_ofLp, gateCZ]
  simp [Matrix.diagonal_apply]

/-- `gateCZ p q` fixes `|0^n⟩`. -/
theorem gateCZ_ketZero (p q : ι) : Matrix.toEuclideanLin (gateCZ p q) (ket 0) = ket 0 := by
  ext u
  rw [gateCZ_apply_ofLp, ket_apply]
  by_cases hu : u = 0
  · subst hu; simp
  · simp [hu]

/-- `gateCZ p q` is a Clifford unitary (equal to `Z_p` when `p = q`). -/
theorem isCliffordUnitary_gateCZ (p q : ι) : IsCliffordUnitary (gateCZ p q) := by
  refine isCliffordUnitary_iff.mpr ⟨?_, ?_⟩
  · rw [gateCZ, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext u <;> simp [star_pow, ← mul_pow]
  · intro P
    let z' : ι → ZMod 2 := fun r ↦
      P.zVec r + (if r = p then P.xVec q else 0) + (if r = q then P.xVec p else 0)
    let ph' : ZMod 4 := P.phase + 2 * ((P.xVec p * P.xVec q).val : ZMod 4)
    refine ⟨⟨ph', P.xVec, z'⟩, ?_⟩
    ext u w
    simp only [gateCZ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose,
      PauliOp.toMatrix_apply, Pi.star_apply]
    by_cases hu : u = w + P.xVec
    · subst hu
      simp only [↓reduceIte, Pi.add_apply]
      have hstar : star ((-1 : ℂ) ^ (w p * w q).val) = (-1 : ℂ) ^ (w p * w q).val := by
        simp [star_pow]
      rw [hstar]
      have hI2 : Complex.I ^ (2 * ((P.xVec p * P.xVec q).val : ZMod 4)).val =
          (-1 : ℂ) ^ (P.xVec p * P.xVec q).val := by
        rcases zmod2_cases (P.xVec p) with hp | hp <;> rcases zmod2_cases (P.xVec q) with hq | hq
        · simp [hp, hq]
        · simp [hp, hq]
        · simp [hp, hq]
        · simp only [hp, hq, mul_one, ZMod.val_one, Nat.cast_one, mul_one]
          have h2 : (2 : ZMod 4).val = 2 := by decide
          rw [h2, Complex.I_sq, pow_one]
      have hcz : (-1 : ℂ) ^ ((w p + P.xVec p) * (w q + P.xVec q)).val *
          (-1 : ℂ) ^ (w p * w q).val =
          (-1 : ℂ) ^ (P.xVec p * P.xVec q).val *
            (-1 : ℂ) ^ (P.xVec q * w p + P.xVec p * w q).val := by
        rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add]
        congr 2
        have hadd0 : w p * w q + w p * w q = 0 := zmod2_add_self _
        calc
          (w p + P.xVec p) * (w q + P.xVec q) + w p * w q
            = (w p * w q + w p * w q) + P.xVec p * P.xVec q +
                (P.xVec q * w p + P.xVec p * w q) := by ring
          _ = P.xVec p * P.xVec q + (P.xVec q * w p + P.xVec p * w q) := by rw [hadd0, zero_add]
      have hprod : (∏ r : ι, (-1 : ℂ) ^ (z' r * w r).val) =
          (-1 : ℂ) ^ (P.xVec q * w p + P.xVec p * w q).val *
            ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val := by
        rw [prod_neg_one_pow_val, prod_neg_one_pow_val, ← neg_one_pow_zmod2_add]
        congr 2
        have hsum : ∑ r : ι, z' r * w r =
            (∑ r : ι, P.zVec r * w r) + (∑ r : ι, (if r = p then P.xVec q else 0) * w r) +
              (∑ r : ι, (if r = q then P.xVec p else 0) * w r) := by
          simp_rw [z', add_mul, Finset.sum_add_distrib]
        rw [hsum]
        have hp_sum : ∑ r : ι, (if r = p then P.xVec q else 0) * w r = P.xVec q * w p := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact (h (mem_univ _)).elim
        have hq_sum : ∑ r : ι, (if r = q then P.xVec p else 0) * w r = P.xVec p * w q := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact (h (mem_univ _)).elim
        rw [hp_sum, hq_sum]; ring
      rw [hprod, I_pow_zmod4_add, hI2]
      calc
        (-1 : ℂ) ^ ((w p + P.xVec p) * (w q + P.xVec q)).val *
            (Complex.I ^ P.phase.val * ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val) *
            (-1 : ℂ) ^ (w p * w q).val
          = ((-1 : ℂ) ^ ((w p + P.xVec p) * (w q + P.xVec q)).val * (-1 : ℂ) ^ (w p * w q).val) *
              Complex.I ^ P.phase.val * ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val := by ring
        _ = Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.xVec p * P.xVec q).val *
              ((-1 : ℂ) ^ (P.xVec q * w p + P.xVec p * w q).val *
                ∏ r : ι, (-1 : ℂ) ^ (P.zVec r * w r).val) := by rw [hcz]; ring
    · simp [hu]

/-- Single-qubit Hadamard gate `H_q` acting on qubit `q`. -/
def singleH (q : ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if ∀ r, r ≠ q → u r = v r then
      ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q * v q).val
    else 0

/-- Coordinate action of `singleH q`. -/
theorem singleH_apply_ofLp (q : ι) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (Matrix.toEuclideanLin (singleH q) ψ).ofLp u =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (ψ.ofLp (Function.update u q 0) +
          (-1 : ℂ) ^ (u q).val * ψ.ofLp (Function.update u q 1)) := by
  rw [toEuclideanLin_apply_ofLp]
  let v0 : ι → ZMod 2 := Function.update u q 0
  let v1 : ι → ZMod 2 := Function.update u q 1
  have hv01 : v0 ≠ v1 := fun h ↦ by
    have := congrFun h q; simp [v0, v1] at this
  have hsupp : ∀ v : ι → ZMod 2, v ∉ ({v0, v1} : Finset (ι → ZMod 2)) →
      singleH q u v * ψ.ofLp v = 0 := by
    intro v hv
    have hnot : ¬ ∀ r, r ≠ q → u r = v r := by
      intro hall; apply hv
      rcases zmod2_cases (v q) with h0 | h1
      · have heq : v = v0 := funext fun r ↦ by
          by_cases hr : r = q
          · subst hr; simp [v0, h0]
          · simp [v0, hr, (hall r hr).symm]
        rw [heq]; exact Finset.mem_insert_self v0 {v1}
      · have heq : v = v1 := funext fun r ↦ by
          by_cases hr : r = q
          · subst hr; simp [v1, h1]
          · simp [v1, hr, (hall r hr).symm]
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v1)
    simp [singleH, hnot]
  rw [← Finset.sum_subset (Finset.subset_univ ({v0, v1} : Finset _)) (fun v _ hv ↦ hsupp v hv),
    Finset.sum_pair hv01]
  have h0 : ∀ r, r ≠ q → u r = v0 r := fun r hr ↦ by simp [v0, hr]
  have h1 : ∀ r, r ≠ q → u r = v1 r := fun r hr ↦ by simp [v1, hr]
  have hH0 : singleH q u v0 = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [singleH, Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true h0)]; simp [v0]
  have hH1 : singleH q u v1 = ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q).val := by
    rw [singleH, Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true h1)]; simp [v1]
  rw [hH0, hH1]; ring

/-- `singleH q` is Hermitian. -/
theorem singleH_conjTranspose (q : ι) : (singleH q)ᴴ = singleH q := by
  ext u v
  simp only [Matrix.conjTranspose_apply, singleH, Matrix.of_apply]
  by_cases h : ∀ r, r ≠ q → u r = v r
  · have h' : ∀ r, r ≠ q → v r = u r := fun r hr ↦ (h r hr).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h),
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_pow, map_neg, map_one,
      mul_comm (v q) (u q)]
  · have h' : ¬ ∀ r, r ≠ q → v r = u r := fun hv ↦ h fun r hr ↦ (hv r hr).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

/-- `singleH q` is a Clifford unitary. -/
theorem isCliffordUnitary_singleH (q : ι) : IsCliffordUnitary (singleH q) := by
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hmul_self : singleH q * singleH q = 1 := by
    ext u w
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hrest : ∀ r, r ≠ q → u r = w r
    · let v0 : ι → ZMod 2 := Function.update u q 0
      let v1 : ι → ZMod 2 := Function.update u q 1
      have hv01 : v0 ≠ v1 := fun h ↦ by have := congrFun h q; simp [v0, v1] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({v0, v1} : Finset _))]
      · rw [Finset.sum_pair hv01]
        have hu0 : ∀ r, r ≠ q → u r = v0 r := fun r hr ↦ by simp [v0, hr]
        have hu1 : ∀ r, r ≠ q → u r = v1 r := fun r hr ↦ by simp [v1, hr]
        have hw0 : ∀ r, r ≠ q → v0 r = w r := fun r hr ↦ by simp [v0, hr, hrest r hr]
        have hw1 : ∀ r, r ≠ q → v1 r = w r := fun r hr ↦ by simp [v1, hr, hrest r hr]
        have hA : singleH q u v0 = ((Real.sqrt 2 : ℂ)⁻¹) := by
          rw [singleH, Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true hu0)]; simp [v0]
        have hB : singleH q v0 w = ((Real.sqrt 2 : ℂ)⁻¹) := by
          rw [singleH, Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true hw0)]; simp [v0]
        have hC : singleH q u v1 = ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q).val := by
          rw [singleH, Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true hu1)]; simp [v1]
        have hD : singleH q v1 w = ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (w q).val := by
          rw [singleH, Matrix.of_apply, ite_eq_left_of_eq_true _ _ (eq_true hw1)]; simp [v1]
        rw [hA, hB, hC, hD]
        have hcalc : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
            ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (u q).val *
              (((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (w q).val) =
            (2 : ℂ)⁻¹ * (1 + (-1 : ℂ) ^ (u q + w q).val) := by
          rw [neg_one_pow_zmod2_add, ← hinv2]; ring
        rw [hcalc]
        rcases zmod2_cases (u q) with hu | hu <;> rcases zmod2_cases (w q) with hw | hw
        · have heq : u = w := funext fun r ↦ by
            by_cases hr : r = q
            · subst hr; rw [hu, hw]
            · exact hrest r hr
          simp [heq, hw]; norm_num
        · have hne : u ≠ w := fun h ↦ by
            rw [h, hw] at hu; exact (by decide : (1 : ZMod 2) ≠ 0) hu
          simp [hne, hu, hw, ZMod.val_one]
        · have hne : u ≠ w := fun h ↦ by
            rw [h, hw] at hu; exact (by decide : (0 : ZMod 2) ≠ 1) hu
          simp [hne, hu, hw, ZMod.val_one]
        · have heq : u = w := funext fun r ↦ by
            by_cases hr : r = q
            · subst hr; rw [hu, hw]
            · exact hrest r hr
          simp [heq, hw, zmod2_add_self]; norm_num
      · intro v _ hv
        have hnot : ¬ ∀ r, r ≠ q → u r = v r := by
          intro hall; apply hv
          rcases zmod2_cases (v q) with h0 | h1
          · have heq : v = v0 := funext fun r ↦ by
              by_cases hr : r = q
              · subst hr; simp [v0, h0]
              · simp [v0, hr, (hall r hr).symm]
            rw [heq]; exact Finset.mem_insert_self _ _
          · have heq : v = v1 := funext fun r ↦ by
              by_cases hr : r = q
              · subst hr; simp [v1, h1]
              · simp [v1, hr, (hall r hr).symm]
            rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [singleH, hnot]
    · have hne : u ≠ w := fun h ↦ hrest fun r _ ↦ congrFun h r
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases huv : ∀ r, r ≠ q → u r = v r
      · have hvw : ¬ ∀ r, r ≠ q → v r = w r := fun h ↦
          hrest fun r hr ↦ (huv r hr).trans (h r hr)
        simp [singleH, hvw]
      · simp [singleH, huv]
  refine isCliffordUnitary_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]; change singleH q * (singleH q)ᴴ = 1
    rw [singleH_conjTranspose, hmul_self]
  · intro P
    let x' : ι → ZMod 2 := Function.update P.xVec q (P.zVec q)
    let z' : ι → ZMod 2 := Function.update P.zVec q (P.xVec q)
    let ph' : ZMod 4 := P.phase + 2 * ((P.xVec q * P.zVec q).val : ZMod 4)
    refine ⟨⟨ph', x', z'⟩, ?_⟩
    rw [singleH_conjTranspose]
    suffices hcomm : singleH q * P.toMatrix = (PauliOp.mk ph' x' z').toMatrix * singleH q by
      rw [hcomm, Matrix.mul_assoc, hmul_self, Matrix.mul_one]
    ext u w
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (w + P.xVec)]
    · rw [Finset.sum_eq_single (u + x')]
      · have hadd2 : u + x' + x' = u := by rw [add_assoc, fun_zmod2_add_self, add_zero]
        simp only [PauliOp.toMatrix_apply, hadd2, ↓reduceIte, singleH, Matrix.of_apply]
        have hcond : (∀ r, r ≠ q → u r = (w + P.xVec) r) ↔
            (∀ r, r ≠ q → (u + x') r = w r) := by
          constructor <;> intro h r hr
          · have hxr : x' r = P.xVec r := Function.update_of_ne hr _ _
            have := h r hr
            simp only [Pi.add_apply, hxr] at this ⊢
            rw [this, add_assoc, zmod2_add_self, add_zero]
          · have hxr : x' r = P.xVec r := Function.update_of_ne hr _ _
            have := h r hr
            simp only [Pi.add_apply, hxr] at this ⊢
            rw [← this, add_assoc, zmod2_add_self, add_zero]
        by_cases hc : ∀ r, r ≠ q → u r = (w + P.xVec) r
        · have hc' : ∀ r, r ≠ q → (u + x') r = w r := hcond.mp hc
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
          have hI2 : Complex.I ^ (2 * ((P.xVec q * P.zVec q).val : ZMod 4)).val =
              (-1 : ℂ) ^ (P.xVec q * P.zVec q).val := by
            rcases zmod2_cases (P.xVec q) with hx | hx <;>
              rcases zmod2_cases (P.zVec q) with hz | hz
            · simp [hx, hz]
            · simp [hx, hz]
            · simp [hx, hz]
            · simp only [hx, hz, mul_one, ZMod.val_one, Nat.cast_one, mul_one]
              have h2 : (2 : ZMod 4).val = 2 := by decide
              rw [h2, Complex.I_sq, pow_one]
          rw [I_pow_zmod4_add, hI2, prod_neg_one_pow_val, prod_neg_one_pow_val]
          have hrest_eq : ∑ r ∈ Finset.univ.erase q, P.zVec r * w r =
              ∑ r ∈ Finset.univ.erase q, z' r * (u + x') r := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hne : r ≠ q := Finset.ne_of_mem_erase hr
            simp [z', Function.update_of_ne hne, hc' r hne]
          have hsumL : (∑ r : ι, P.zVec r * w r) =
              P.zVec q * w q + ∑ r ∈ Finset.univ.erase q, P.zVec r * w r :=
            (Finset.add_sum_erase _ _ (mem_univ q)).symm
          have hsumR : (∑ r : ι, z' r * (u + x') r) =
              P.xVec q * (u q + P.zVec q) + ∑ r ∈ Finset.univ.erase q, P.zVec r * w r := by
            rw [← Finset.add_sum_erase _ _ (mem_univ q), hrest_eq]
            simp [x', z']
          have hpowL : (-1 : ℂ) ^ (u q * (w + P.xVec) q).val *
              (-1 : ℂ) ^ (∑ r : ι, P.zVec r * w r).val =
              (-1 : ℂ) ^ (P.xVec q * P.zVec q).val *
                (-1 : ℂ) ^ (∑ r : ι, z' r * (u + x') r).val *
                (-1 : ℂ) ^ ((u + x') q * w q).val := by
            rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add,
              hsumL, hsumR]
            simp only [Pi.add_apply, x', Function.update_self]
            congr 2
            have h2 : (2 : ZMod 2) = 0 := by decide
            ring_nf; simp [h2]
          linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I ^ P.phase.val * hpowL
        · have hc' : ¬ ∀ r, r ≠ q → (u + x') r = w r := mt hcond.mpr hc
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
            ite_eq_right_of_eq_false _ _ (eq_false hc')]
          simp
      · intro v _ hv
        have hne : u ≠ v + x' := fun h ↦ hv (by rw [h, add_assoc, fun_zmod2_add_self, add_zero])
        simp [PauliOp.toMatrix_apply, hne]
      · intro h; exact (h (mem_univ _)).elim
    · intro v _ hv; simp [PauliOp.toMatrix_apply, hv]
    · intro h; exact (h (mem_univ _)).elim

/-- Diagonal quadratic-phase Clifford unitary
`|u⟩ ↦ (∏_j i^{l_j u_j}) (∏_{j < m} (-1)^{q_{jm} u_j u_m}) |u⟩`, fixing `|0^n⟩`. -/
def diagPhaseGate {n : ℕ} (l : Fin n → ZMod 4) (q : Fin n → Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun u ↦
    (∏ j : Fin n, Complex.I ^ (l j * ((u j).val : ZMod 4)).val) *
      ∏ j : Fin n, ∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u j * u m).val

/-- Coordinate action of `diagPhaseGate l q`. -/
theorem diagPhaseGate_apply_ofLp {n : ℕ} (l : Fin n → ZMod 4) (q : Fin n → Fin n → ZMod 2)
    (ψ : QubitHilbert (Fin n)) (u : Fin n → ZMod 2) :
    (Matrix.toEuclideanLin (diagPhaseGate l q) ψ).ofLp u =
      ((∏ j : Fin n, Complex.I ^ (l j * ((u j).val : ZMod 4)).val) *
        ∏ j : Fin n, ∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u j * u m).val) * ψ.ofLp u := by
  rw [toEuclideanLin_apply_ofLp, diagPhaseGate]
  simp [Matrix.diagonal_apply]

/-- `diagPhaseGate l q` fixes `|0^n⟩`. -/
theorem diagPhaseGate_ketZero {n : ℕ} (l : Fin n → ZMod 4) (q : Fin n → Fin n → ZMod 2) :
    Matrix.toEuclideanLin (diagPhaseGate l q) (ket 0) = ket 0 := by
  ext u
  rw [diagPhaseGate_apply_ofLp, ket_apply]
  by_cases hu : u = 0
  · subst hu; simp
  · simp [hu]

private lemma diagonal_pow {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℂ) :
    ∀ k : ℕ, Matrix.diagonal d ^ k = Matrix.diagonal (fun u ↦ d u ^ k)
  | 0 => by simp [Matrix.diagonal_one]
  | k + 1 => by
    rw [pow_succ, diagonal_pow d k, Matrix.diagonal_mul_diagonal]
    ext u v; simp [pow_succ]

private lemma diagonal_list_prod {α β : Type*} [Fintype α] [DecidableEq α]
    (L : List β) (f : β → α → ℂ) :
    (L.map fun b ↦ Matrix.diagonal (f b)).prod =
      Matrix.diagonal (fun u ↦ (L.map fun b ↦ f b u).prod) := by
  induction L with
  | nil => simp [Matrix.diagonal_one]
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    simp [List.map_cons, List.prod_cons]

/-- Every `diagPhaseGate l q` is a Clifford unitary. -/
theorem isCliffordUnitary_diagPhaseGate {n : ℕ} (l : Fin n → ZMod 4)
    (q : Fin n → Fin n → ZMod 2) :
    IsCliffordUnitary (diagPhaseGate l q) := by
  let L₁ : List (Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :=
    (Finset.univ : Finset (Fin n)).toList.map fun j ↦ singleS j ^ (l j).val
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L₂ : List (Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :=
    pairs.toList.map fun p ↦ if q p.1 p.2 = 1 then gateCZ p.1 p.2 else 1
  have hL₁ : IsCliffordUnitary L₁.prod :=
    isCliffordUnitary_list_prod L₁ fun M hM ↦ by
      rw [List.mem_map] at hM; rcases hM with ⟨j, _, rfl⟩
      exact isCliffordUnitary_pow (isCliffordUnitary_singleS j) _
  have hL₂ : IsCliffordUnitary L₂.prod :=
    isCliffordUnitary_list_prod L₂ fun M hM ↦ by
      rw [List.mem_map] at hM; rcases hM with ⟨p, hp, rfl⟩
      rw [Finset.mem_toList] at hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      split_ifs
      · exact isCliffordUnitary_gateCZ p.1 p.2
      · exact isCliffordUnitary_one
  suffices hEq : diagPhaseGate l q = L₁.prod * L₂.prod by
    rw [hEq]; exact isCliffordUnitary_mul hL₁ hL₂
  have h1 : L₁.prod = Matrix.diagonal (fun u ↦
      ∏ j : Fin n, Complex.I ^ (l j * ((u j).val : ZMod 4)).val) := by
    have hmap : L₁ = (Finset.univ : Finset (Fin n)).toList.map
        (fun j ↦ Matrix.diagonal fun u ↦ (Complex.I ^ (u j).val) ^ (l j).val) := by
      simp only [L₁, singleS, diagonal_pow]
    rw [hmap, diagonal_list_prod]
    congr 1; ext u
    have hprod_toList : ((Finset.univ : Finset (Fin n)).toList.map
        (fun j ↦ (Complex.I ^ (u j).val) ^ (l j).val)).prod =
        ∏ j : Fin n, (Complex.I ^ (u j).val) ^ (l j).val := by
      change ((((Finset.univ : Finset (Fin n)).toList : Multiset (Fin n)).map
        fun j ↦ (Complex.I ^ (u j).val) ^ (l j).val)).prod = _
      rw [Finset.coe_toList]; rfl
    rw [hprod_toList]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, I_pow_mod_four, I_pow_mod_four]
    congr 1
    rcases zmod2_cases (u j) with hu | hu <;> rcases zmod4_cases (l j) with hl | hl | hl | hl <;>
      · rw [hu, hl]; decide
  have h2 : L₂.prod = Matrix.diagonal (fun u ↦
      ∏ j : Fin n, ∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u j * u m).val) := by
    have hmap : L₂ = pairs.toList.map (fun p ↦ Matrix.diagonal fun u ↦
        (-1 : ℂ) ^ (q p.1 p.2 * u p.1 * u p.2).val) := by
      refine List.map_congr_left fun p _ ↦ ?_
      rcases zmod2_cases (q p.1 p.2) with hq | hq
      · simp [hq, Matrix.diagonal_one]
      · simp [hq, gateCZ]
    rw [hmap, diagonal_list_prod]
    congr 1; ext u
    have hprod_toList : (pairs.toList.map
        (fun p ↦ (-1 : ℂ) ^ (q p.1 p.2 * u p.1 * u p.2).val)).prod =
        ∏ p ∈ pairs, (-1 : ℂ) ^ (q p.1 p.2 * u p.1 * u p.2).val := by
      change ((pairs.toList : Multiset (Fin n × Fin n)).map
        fun p ↦ (-1 : ℂ) ^ (q p.1 p.2 * u p.1 * u p.2).val).prod = _
      rw [Finset.coe_toList]; rfl
    rw [hprod_toList]
    have hpairs : pairs = (Finset.univ.sigma fun j : Fin n ↦ Finset.Ioi j).map
        ⟨fun s ↦ (s.1, s.2), fun a b h ↦ by cases a; cases b; simp at h; simp [h]⟩ := by
      ext ⟨j, m⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, Finset.mem_Ioi]
      exact ⟨fun h ↦ ⟨⟨j, m⟩, h, rfl⟩, fun ⟨⟨a, b⟩, h, he⟩ ↦ by cases he; exact h⟩
    rw [hpairs, Finset.prod_map, Finset.prod_sigma]; rfl
  rw [h1, h2, Matrix.diagonal_mul_diagonal]; rfl

/-- Single-qubit Clifford operator `A = e^{-iπ/4} S X` (footnote 1 and Eq. (17)). -/
def cliffordA : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Complex.exp (-(Complex.I * Real.pi / 4)) •
    (singleS (0 : Fin 1) * (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix)

/-- Equation lemma for `cliffordA`. -/
theorem cliffordA_eq :
    cliffordA = Complex.exp (-(Complex.I * Real.pi / 4)) •
      (singleS (0 : Fin 1) * (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix) := by rfl

/-- `cliffordA` is a single-qubit Clifford unitary. -/
theorem isCliffordUnitary_cliffordA : IsCliffordUnitary cliffordA := by
  refine isCliffordUnitary_smul
    (isCliffordUnitary_mul (isCliffordUnitary_singleS 0) (isCliffordUnitary_pauli _)) ?_
  have h : -(Complex.I * Real.pi / 4) = (-(Real.pi / 4) : ℝ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

end CliffordGroup

/-! ### 3. Tensor-left gates `M ⊗ I_κ` -/

section TensorLeft

variable {ι κ : Type*}

/-- Lift a matrix `M` on register `ι` to `M ⊗ I_κ` on `ι ⊕ κ`. -/
def tensorLeftGate [Fintype κ] (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    Matrix (ι ⊕ κ → ZMod 2) (ι ⊕ κ → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u ∘ Sum.inr = v ∘ Sum.inr then M (u ∘ Sum.inl) (v ∘ Sum.inl) else 0

/-- Coordinate action of `tensorLeftGate M`. -/
theorem tensorLeftGate_apply_ofLp [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert (ι ⊕ κ)) (u : ι ⊕ κ → ZMod 2) :
    (Matrix.toEuclideanLin (tensorLeftGate M) ψ).ofLp u =
      ∑ x : ι → ZMod 2, M (u ∘ Sum.inl) x * ψ.ofLp (Sum.elim x (u ∘ Sum.inr)) := by
  rw [toEuclideanLin_apply_ofLp]
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _
    (fun p : (ι → ZMod 2) × (κ → ZMod 2) ↦
      (if u ∘ Sum.inr = p.2 then M (u ∘ Sum.inl) p.1 else 0) * ψ.ofLp (Sum.elim p.1 p.2))
    (fun v ↦ by
      have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := funext fun s ↦ by cases s <;> rfl
      change (if u ∘ Sum.inr = v ∘ Sum.inr then M (u ∘ Sum.inl) (v ∘ Sum.inl) else 0) *
          ψ.ofLp v =
        (if u ∘ Sum.inr = v ∘ Sum.inr then M (u ∘ Sum.inl) (v ∘ Sum.inl) else 0) *
          ψ.ofLp (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr))
      rw [hv])).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (u ∘ Sum.inr)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact (h (mem_univ _)).elim

/-- Conjugate transpose of `tensorLeftGate M`. -/
theorem tensorLeftGate_conjTranspose [Fintype κ] (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (tensorLeftGate (κ := κ) M)ᴴ = tensorLeftGate Mᴴ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, tensorLeftGate, Matrix.of_apply]
  by_cases h : u ∘ Sum.inr = v ∘ Sum.inr
  · simp [h]
  · simp [h, Ne.symm h]

/-- Multiplicativity of `tensorLeftGate`. -/
theorem tensorLeftGate_mul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    tensorLeftGate (κ := κ) (A * B) = tensorLeftGate A * tensorLeftGate B := by
  ext u w
  rw [Matrix.mul_apply, tensorLeftGate, Matrix.of_apply]
  symm
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _
    (fun p : (ι → ZMod 2) × (κ → ZMod 2) ↦
      (if u ∘ Sum.inr = p.2 then A (u ∘ Sum.inl) p.1 else 0) *
        (if p.2 = w ∘ Sum.inr then B p.1 (w ∘ Sum.inl) else 0))
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  by_cases h : u ∘ Sum.inr = w ∘ Sum.inr
  · simp only [h, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (w ∘ Sum.inr)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h'; exact (h' (mem_univ _)).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : u ∘ Sum.inr = y
    · have h2 : y ≠ w ∘ Sum.inr := fun he ↦ h (h1.trans he)
      simp [h2]
    · simp [h1]

/-- `tensorLeftGate 1 = 1`. -/
theorem tensorLeftGate_one [Fintype ι] [Fintype κ] :
    tensorLeftGate (κ := κ) (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
  ext u v
  simp only [tensorLeftGate, Matrix.of_apply, Matrix.one_apply]
  have hiff : u = v ↔ u ∘ Sum.inr = v ∘ Sum.inr ∧ u ∘ Sum.inl = v ∘ Sum.inl := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨hr, hl⟩; ext s; cases s with
      | inl i => exact congrFun hl i
      | inr k => exact congrFun hr k
  by_cases h : u ∘ Sum.inr = v ∘ Sum.inr
  · by_cases hl : u ∘ Sum.inl = v ∘ Sum.inl
    · have heq : u = v := hiff.mpr ⟨h, hl⟩
      simp [heq]
    · have hne : u ≠ v := fun he ↦ hl (hiff.mp he).2
      simp [h, hl, hne]
  · have hne : u ≠ v := fun he ↦ h (hiff.mp he).1
    simp [h, hne]

/-- Additivity of `tensorLeftGate`. -/
theorem tensorLeftGate_add [Fintype κ] (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    tensorLeftGate (κ := κ) (A + B) = tensorLeftGate A + tensorLeftGate B := by
  ext u v; simp only [tensorLeftGate, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Scalar linearity of `tensorLeftGate`. -/
theorem tensorLeftGate_smul [Fintype κ] (c : ℂ) (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    tensorLeftGate (κ := κ) (c • A) = c • tensorLeftGate A := by
  ext u v; simp only [tensorLeftGate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Action of `tensorLeftGate M` on a tensor product state. -/
theorem tensorLeftGate_tensorProd [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) (φ : QubitHilbert κ) :
    Matrix.toEuclideanLin (tensorLeftGate M) (tensorProd ψ φ) =
      tensorProd (Matrix.toEuclideanLin M ψ) φ := by
  ext u
  rw [tensorLeftGate_apply_ofLp, tensorProd_apply, toEuclideanLin_apply_ofLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : Sum.elim x (u ∘ Sum.inr) ∘ Sum.inl = x := rfl
  have h2 : Sum.elim x (u ∘ Sum.inr) ∘ Sum.inr = u ∘ Sum.inr := rfl
  rw [tensorProd_apply, h1, h2]; ring

/-- Lifting a Clifford unitary `U` to `U ⊗ I_κ` preserves `IsCliffordUnitary`. -/
theorem isCliffordUnitary_tensorLeftGate [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary (tensorLeftGate (κ := κ) U) := by
  refine isCliffordUnitary_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change tensorLeftGate (κ := κ) U * (tensorLeftGate (κ := κ) U)ᴴ = 1
    rw [tensorLeftGate_conjTranspose, ← tensorLeftGate_mul (κ := κ),
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU.mem_unitaryGroup,
      tensorLeftGate_one]
  · intro P
    let P_L : PauliOp ι := ⟨P.phase, P.xVec ∘ Sum.inl, P.zVec ∘ Sum.inl⟩
    obtain ⟨Q_L, hQL⟩ := hU.conj_pauli P_L
    let Q : PauliOp (ι ⊕ κ) := ⟨Q_L.phase, Sum.elim Q_L.xVec (P.xVec ∘ Sum.inr),
      Sum.elim Q_L.zVec (P.zVec ∘ Sum.inr)⟩
    refine ⟨Q, ?_⟩
    ext u w
    rw [tensorLeftGate_conjTranspose, Matrix.mul_apply]
    have hUP : ∀ y : ι ⊕ κ → ZMod 2,
        (tensorLeftGate (κ := κ) U * P.toMatrix) u y =
          if u ∘ Sum.inr = (y ∘ Sum.inr) + (P.xVec ∘ Sum.inr) then
            (U * P_L.toMatrix) (u ∘ Sum.inl) (y ∘ Sum.inl) *
              ∏ k : κ, (-1 : ℂ) ^ (P.zVec (Sum.inr k) * y (Sum.inr k)).val
          else 0 := fun y ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (y + P.xVec)]
      · simp only [tensorLeftGate, Matrix.of_apply, PauliOp.toMatrix_apply, ↓reduceIte]
        have hr : (y + P.xVec) ∘ Sum.inr = (y ∘ Sum.inr) + (P.xVec ∘ Sum.inr) := rfl
        have hl : (y + P.xVec) ∘ Sum.inl = (y ∘ Sum.inl) + P_L.xVec := rfl
        rw [hr]
        by_cases h : u ∘ Sum.inr = y ∘ Sum.inr + P.xVec ∘ Sum.inr
        · simp only [h, ↓reduceIte]
          rw [Matrix.mul_apply, Finset.sum_eq_single ((y ∘ Sum.inl) + P_L.xVec)]
          · simp only [PauliOp.toMatrix_apply, ↓reduceIte, hl, P_L, Fintype.prod_sum_type,
              Function.comp_apply]
            ring
          · intro x _ hx; simp [PauliOp.toMatrix_apply, hx]
          · intro h'; exact (h' (mem_univ _)).elim
        · simp [h]
      · intro v _ hv; simp [PauliOp.toMatrix_apply, hv]
      · intro h'; exact (h' (mem_univ _)).elim
    simp_rw [hUP]
    refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _
      (fun p : (ι → ZMod 2) × (κ → ZMod 2) ↦
        (if u ∘ Sum.inr = p.2 + P.xVec ∘ Sum.inr then
          (U * P_L.toMatrix) (u ∘ Sum.inl) p.1 *
            ∏ k : κ, (-1 : ℂ) ^ (P.zVec (Sum.inr k) * p.2 k).val
        else 0) *
        (if p.2 = w ∘ Sum.inr then Uᴴ p.1 (w ∘ Sum.inl) else 0))
      (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    have hsplit_u : (u = w + Q.xVec) ↔
        (u ∘ Sum.inl = w ∘ Sum.inl + Q_L.xVec) ∧
          (u ∘ Sum.inr = w ∘ Sum.inr + P.xVec ∘ Sum.inr) := by
      constructor
      · intro hu; subst hu; exact ⟨rfl, rfl⟩
      · rintro ⟨hl, hr⟩; ext s; cases s with
        | inl i => exact congrFun hl i
        | inr k => exact congrFun hr k
    by_cases hr : u ∘ Sum.inr = w ∘ Sum.inr + P.xVec ∘ Sum.inr
    · have hsum : (∑ x : ι → ZMod 2, ∑ y : κ → ZMod 2,
          (if u ∘ Sum.inr = y + P.xVec ∘ Sum.inr then
            (U * P_L.toMatrix) (u ∘ Sum.inl) x *
              ∏ k : κ, (-1 : ℂ) ^ (P.zVec (Sum.inr k) * y k).val
          else 0) *
          (if y = w ∘ Sum.inr then Uᴴ x (w ∘ Sum.inl) else 0)) =
        (U * P_L.toMatrix * Uᴴ) (u ∘ Sum.inl) (w ∘ Sum.inl) *
          ∏ k : κ, (-1 : ℂ) ^ (P.zVec (Sum.inr k) * w (Sum.inr k)).val := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (w ∘ Sum.inr)]
        · simp only [hr, ↓reduceIte, Function.comp_apply]; ring
        · intro y _ hy; simp [hy]
        · intro h'; exact (h' (mem_univ _)).elim
      rw [hsum, hQL, PauliOp.toMatrix_apply, PauliOp.toMatrix_apply]
      by_cases hl : u ∘ Sum.inl = w ∘ Sum.inl + Q_L.xVec
      · have huw : u = w + Q.xVec := hsplit_u.mpr ⟨hl, hr⟩
        simp only [hl, ↓reduceIte]
        simp only [huw, ↓reduceIte, Q, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
          Function.comp_apply]
        ring
      · have huw : u ≠ w + Q.xVec := fun h ↦ hl (hsplit_u.mp h).1
        simp [hl, huw]
    · have huw : u ≠ w + Q.xVec := fun h ↦ hr (hsplit_u.mp h).2
      rw [PauliOp.toMatrix_apply]; simp only [huw, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = w ∘ Sum.inr
      · subst hy; simp [hr]
      · simp [hy]

/-- Unitary invariance of `contractLeft` under simultaneous action on the contracted register. -/
theorem contractLeft_toEuclideanLin_unitary [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (φ : QubitHilbert ι) (ψ : QubitHilbert (ι ⊕ κ)) :
    contractLeft (Matrix.toEuclideanLin U φ) (Matrix.toEuclideanLin (tensorLeftGate U) ψ) =
      contractLeft φ ψ := by
  ext y
  let ψy : QubitHilbert ι := WithLp.toLp 2 fun x ↦ ψ.ofLp (Sum.elim x y)
  have hL : (contractLeft (Matrix.toEuclideanLin U φ)
      (Matrix.toEuclideanLin (tensorLeftGate U) ψ)).ofLp y =
      ⟪Matrix.toEuclideanLin U φ, Matrix.toEuclideanLin U ψy⟫_ℂ := by
    rw [contractLeft_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tensorLeftGate_apply_ofLp, toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp,
      RCLike.inner_apply]
    have h1 : Sum.elim x y ∘ Sum.inl = x := rfl
    have h2 : Sum.elim x y ∘ Sum.inr = y := rfl
    rw [h1, h2, Complex.star_def]; simp only [ψy]; ring
  have hR : (contractLeft φ ψ).ofLp y = ⟪φ, ψy⟫_ℂ := by
    rw [contractLeft_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, Complex.star_def]; simp only [ψy]; ring
  rw [hL, hR, inner_toEuclideanLin_of_mem_unitary hU]

end TensorLeft

end Papers.arxiv_2106_07740
