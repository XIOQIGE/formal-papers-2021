module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. P. T. de Keijzer, V. E. Colussi, B.
   Škorić, S. J. J. M. F. Kokkelmans, "Optimization of the Variational Quantum Eigensolver for
   Quantum Chemistry Applications", arXiv:2102.01781, https://arxiv.org/abs/2102.01781, DOI:
   https://doi.org/10.1116/5.0076435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pauli Matrices, `m`-Fold Pauli Group `P_m`, and Binary Symplectic Encoding

This module formalizes Definitions 1–3 (`main.tex`, lines 166–201)
and the binary symplectic encoding of Section 4 (`main.tex`, lines 326–340) of de Keijzer, Colussi,
Škorić, and Kokkelmans (`arXiv:2102.01781`), reusing `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`,
`Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`, and
`Cslib.Quantum.pauliString`.

## Main definitions

* `Papers.«arxiv-2102.01781».pauliI`, `pauliX`, `pauliY`, `pauliZ`, `PauliLabel`: Definition 1
  (`main.tex:166-185`).
* `Papers.«arxiv-2102.01781».tensorProd`, `singleQubitOp`, `sigmaX`, `sigmaY`, `sigmaZ`, `sigmaOp`:
  Definition 2 (`main.tex:187-191`).
* `Papers.«arxiv-2102.01781».pauliWord`, `phaseScalar`, `pauliGroupSubgroup`, `pauliMat`:
  Definition 3 (`main.tex:195-201`), the full `m`-qubit Pauli group `P_m ≤ U(2^m)`.
* `Papers.«arxiv-2102.01781».SymplecticVec`, `sigmaBin`, `pauliWordOfVec`, `symplecticProd`,
  `pauliToVec`: binary symplectic encoding and bilinear product (`main.tex:326-340`).

## Main results

* `Papers.«arxiv-2102.01781».pauliGroup_repr_unique` and `card_pauliGroupSubgroup`: unique
  factorization and order `4 * 4 ^ m` of `P_m`.
* `Papers.«arxiv-2102.01781».trace_conjTranspose_pauliWord_mul`: Frobenius orthogonality
  `tr(P_w₁ᴴ P_w₂) = 2^m δ_{w₁, w₂}`.
* `Papers.«arxiv-2102.01781».sigmaBin_mul_comm`, `pauliWordOfVec_mul_comm`,
  `commute_pauliElem_iff`, and `anticommute_pauliElem_iff`: symplectic commutation relation
  Eq. (11) (`main.tex:333`).
-/

public section

namespace Papers.arxiv_2102_01781

open Matrix Finset

/-! ### Small-modulus case-split helpers -/

/-- Exhaustive case split on `ZMod 2`. -/
theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Exhaustive case split on `ZMod 4`. -/
theorem zmod4_cases : ∀ p : ZMod 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))

/-! ### Definition 1: Single-qubit Pauli matrices (`main.tex:166-185`) -/

/-- The `2 × 2` identity Pauli matrix `I` (`main.tex:168-171`). -/
public abbrev pauliI : Matrix Bool Bool ℂ := 1

/-- The Pauli matrix `X` (`main.tex:172-175`), directly referencing `Cslib.Quantum.pauliX`. -/
public noncomputable abbrev pauliX : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- The Pauli matrix `Y` (`main.tex:176-179`), directly referencing `Cslib.Quantum.pauliY`. -/
public noncomputable abbrev pauliY : Matrix Bool Bool ℂ := Cslib.Quantum.pauliY

/-- The Pauli matrix `Z` (`main.tex:180-183`), directly referencing `Cslib.Quantum.pauliZ`. -/
public noncomputable abbrev pauliZ : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

/-- The four single-qubit Pauli matrix labels `I`, `X`, `Y`, `Z`. -/
inductive PauliLabel
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr, Inhabited

/-- The `2 × 2` complex matrix corresponding to a `PauliLabel`. -/
noncomputable def PauliLabel.toMatrix : PauliLabel → Matrix Bool Bool ℂ
  | .I => pauliI
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

/-- Equivalence between `PauliLabel` and `ZMod 2 × ZMod 2`, mapping `(a_x, a_z)` to `I, X, Z, Y`. -/
def PauliLabel.equivBits : PauliLabel ≃ ZMod 2 × ZMod 2 where
  toFun
    | .I => (0, 0)
    | .X => (1, 0)
    | .Z => (0, 1)
    | .Y => (1, 1)
  invFun
    | (⟨0, _⟩, ⟨0, _⟩) => .I
    | (⟨1, _⟩, ⟨0, _⟩) => .X
    | (⟨0, _⟩, ⟨1, _⟩) => .Z
    | (⟨1, _⟩, ⟨1, _⟩) => .Y
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with ⟨a, b⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rfl

/-- `PauliLabel.equivBits` sends `I` to `(0, 0)`. -/
@[simp]
theorem PauliLabel.equivBits_I : PauliLabel.I.equivBits = (0, 0) := by rfl

/-- `PauliLabel.equivBits` sends `X` to `(1, 0)`. -/
@[simp]
theorem PauliLabel.equivBits_X : PauliLabel.X.equivBits = (1, 0) := by rfl

/-- `PauliLabel.equivBits` sends `Z` to `(0, 1)`. -/
@[simp]
theorem PauliLabel.equivBits_Z : PauliLabel.Z.equivBits = (0, 1) := by rfl

/-- `PauliLabel.equivBits` sends `Y` to `(1, 1)`. -/
@[simp]
theorem PauliLabel.equivBits_Y : PauliLabel.Y.equivBits = (1, 1) := by rfl

/-- `Fintype` instance on `PauliLabel` induced by `PauliLabel.equivBits`. -/
instance instFintypePauliLabel : Fintype PauliLabel :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) PauliLabel.equivBits.symm

/-- There are four single-qubit Pauli labels. -/
theorem card_pauliLabel : Fintype.card PauliLabel = 4 := by
  rw [Fintype.card_congr PauliLabel.equivBits]
  decide

/-- The fourth-root-of-unity phase scalar `i ^ p ∈ {1, i, -1, -i}` indexed by `p : ZMod 4`. -/
noncomputable def phaseScalar (p : ZMod 4) : ℂ :=
  Complex.I ^ p.val

@[simp]
theorem phaseScalar_zero : phaseScalar 0 = 1 := by
  have hv : (0 : ZMod 4).val = 0 := rfl
  rw [phaseScalar, hv, pow_zero]

@[simp]
theorem phaseScalar_one : phaseScalar 1 = Complex.I := by
  have hv : (1 : ZMod 4).val = 1 := rfl
  rw [phaseScalar, hv, pow_one]

@[simp]
theorem phaseScalar_two : phaseScalar 2 = -1 := by
  have hv : (2 : ZMod 4).val = 2 := rfl
  rw [phaseScalar, hv, Complex.I_sq]

@[simp]
theorem phaseScalar_three : phaseScalar 3 = -Complex.I := by
  have hv : (3 : ZMod 4).val = 3 := rfl
  rw [phaseScalar, hv, pow_succ, Complex.I_sq]
  ring

private theorem complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- `phaseScalar` turns addition in `ZMod 4` into multiplication in `ℂ`. -/
theorem phaseScalar_add (p q : ZMod 4) :
    phaseScalar (p + q) = phaseScalar p * phaseScalar q := by
  rw [phaseScalar, phaseScalar, phaseScalar, ZMod.val_add, complex_I_pow_mod_four, pow_add]

/-- Complex conjugation inverts `phaseScalar`. -/
theorem star_phaseScalar (p : ZMod 4) : star (phaseScalar p) = phaseScalar (-p) := by
  rcases zmod4_cases p with rfl | rfl | rfl | rfl
  · have h : -(0 : ZMod 4) = 0 := by decide
    rw [h, phaseScalar_zero, star_one]
  · have h : -(1 : ZMod 4) = 3 := by decide
    rw [h, phaseScalar_one, phaseScalar_three]
    simp
  · have h : -(2 : ZMod 4) = 2 := by decide
    rw [h, phaseScalar_two]
    simp
  · have h : -(3 : ZMod 4) = 1 := by decide
    rw [h, phaseScalar_three, phaseScalar_one]
    simp

/-- Every phase scalar is nonzero. -/
theorem phaseScalar_ne_zero (p : ZMod 4) : phaseScalar p ≠ 0 := by
  rw [phaseScalar]
  exact pow_ne_zero _ Complex.I_ne_zero

/-- `phaseScalar` is injective on `ZMod 4`. -/
theorem phaseScalar_injective : Function.Injective phaseScalar := by
  intro p q h
  rcases zmod4_cases p with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases q with rfl | rfl | rfl | rfl <;>
    try rfl
  all_goals
    simp only [phaseScalar_zero, phaseScalar_one, phaseScalar_two, phaseScalar_three,
      Complex.ext_iff, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im] at h
    norm_num at h

/-- The product of `phaseScalar p` with its conjugate is `1`. -/
theorem star_phaseScalar_mul_self (p : ZMod 4) :
    star (phaseScalar p) * phaseScalar p = 1 := by
  rw [star_phaseScalar, ← phaseScalar_add, neg_add_cancel, phaseScalar_zero]

@[simp]
theorem PauliLabel.toMatrix_I : PauliLabel.I.toMatrix = pauliI := by rfl

@[simp]
theorem PauliLabel.toMatrix_X : PauliLabel.X.toMatrix = pauliX := by rfl

@[simp]
theorem PauliLabel.toMatrix_Y : PauliLabel.Y.toMatrix = pauliY := by rfl

@[simp]
theorem PauliLabel.toMatrix_Z : PauliLabel.Z.toMatrix = pauliZ := by rfl

/-- `X * Y = i • Z`. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Y * X = (-i) • Z`. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Y * Z = i • X`. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Z * Y = (-i) • X`. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Z * X = i • Y`. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `X * Z = (-i) • Y`. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem PauliLabel.isHermitian (p : PauliLabel) : p.toMatrix.IsHermitian := by
  cases p
  · exact isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to `1`. -/
theorem PauliLabel.mul_self (p : PauliLabel) : p.toMatrix * p.toMatrix = 1 := by
  cases p
  · exact Matrix.one_mul 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem PauliLabel.mem_unitaryGroup (p : PauliLabel) :
    p.toMatrix ∈ Matrix.unitaryGroup Bool ℂ :=
  p.isHermitian.mem_unitaryGroup_of_mul_self p.mul_self

/-- The underlying Pauli label of the product of two single-qubit Pauli matrices. -/
@[expose]
def PauliLabel.mulLabel : PauliLabel → PauliLabel → PauliLabel
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .X, .Y => .Z
  | .X, .Z => .Y
  | .Y, .X => .Z
  | .Y, .Y => .I
  | .Y, .Z => .X
  | .Z, .X => .Y
  | .Z, .Y => .X
  | .Z, .Z => .I

/-- The `ZMod 4` phase exponent of the product of two single-qubit Pauli matrices. -/
@[expose]
def PauliLabel.mulPhase : PauliLabel → PauliLabel → ZMod 4
  | .X, .Y => 1
  | .Y, .Z => 1
  | .Z, .X => 1
  | .Y, .X => 3
  | .Z, .Y => 3
  | .X, .Z => 3
  | _, _ => 0

/-- Single-qubit Pauli multiplication law `p * q = i^{mulPhase p q} • mulLabel p q`. -/
theorem PauliLabel.toMatrix_mul (p q : PauliLabel) :
    p.toMatrix * q.toMatrix = phaseScalar (p.mulPhase q) • (p.mulLabel q).toMatrix := by
  cases p <;> cases q
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel, Cslib.Quantum.pauliX_mul_self]
  · simp [toMatrix, mulPhase, mulLabel, pauliX_mul_pauliY]
  · simp [toMatrix, mulPhase, mulLabel, pauliX_mul_pauliZ]
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel, pauliY_mul_pauliX]
  · simp [toMatrix, mulPhase, mulLabel, Cslib.Quantum.pauliY_mul_self]
  · simp [toMatrix, mulPhase, mulLabel, pauliY_mul_pauliZ]
  · simp [toMatrix, mulPhase, mulLabel]
  · simp [toMatrix, mulPhase, mulLabel, pauliZ_mul_pauliX]
  · simp [toMatrix, mulPhase, mulLabel, pauliZ_mul_pauliY]
  · simp [toMatrix, mulPhase, mulLabel, Cslib.Quantum.pauliZ_mul_self]

/-- `PauliLabel.mulLabel` corresponds to addition in `ZMod 2 × ZMod 2`. -/
theorem PauliLabel.equivBits_mulLabel (p q : PauliLabel) :
    (p.mulLabel q).equivBits = p.equivBits + q.equivBits := by
  cases p <;> cases q <;> decide

/-- Trace of a single-qubit Pauli matrix (`2` for `I`, `0` otherwise). -/
theorem PauliLabel.trace_toMatrix (p : PauliLabel) :
    p.toMatrix.trace = if p = .I then 2 else 0 := by
  cases p <;> simp [toMatrix, Matrix.trace]

/-- Frobenius orthogonality of single-qubit Pauli matrices: `tr(pᴴ q) = 2 δ_{p, q}`. -/
theorem PauliLabel.trace_conjTranspose_mul (p q : PauliLabel) :
    (p.toMatrixᴴ * q.toMatrix).trace = if p = q then 2 else 0 := by
  rw [p.isHermitian.eq, p.toMatrix_mul, Matrix.trace_smul, smul_eq_mul,
    (p.mulLabel q).trace_toMatrix]
  cases p <;> cases q <;> simp [mulLabel, mulPhase]

/-! ### `m`-fold tensor product and Definition 2 (`main.tex:187-191`) -/

/-- The `m`-fold tensor (Kronecker) product of `2 × 2` complex matrices on `m` qubits
(`Fin m → Bool`). -/
def tensorProd {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun u v ↦ ∏ k : Fin m, A k (u k) (v k)

/-- Entrywise evaluation of `tensorProd`. -/
theorem tensorProd_apply {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) (u v : Fin m → Bool) :
    tensorProd A u v = ∏ k : Fin m, A k (u k) (v k) := by rfl

/-- Tensor product of identity matrices is the `2^m × 2^m` identity matrix. -/
theorem tensorProd_one {m : ℕ} :
    tensorProd (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext u v
  rw [tensorProd_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin m, u k ≠ v k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Tensor products multiply componentwise. -/
theorem tensorProd_mul {m : ℕ} (A B : Fin m → Matrix Bool Bool ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun k ↦ A k * B k) := by
  ext u v
  rw [Matrix.mul_apply, tensorProd_apply]
  simp only [tensorProd_apply, Matrix.mul_apply]
  have hprod :
      (∏ k : Fin m, ∑ b : Bool, A k (u k) b * B k b (v k)) =
        ∑ w : Fin m → Bool, ∏ k : Fin m, A k (u k) (w k) * B k (w k) (v k) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (k : Fin m) (b : Bool) ↦ A k (u k) b * B k b (v k)))
  rw [hprod]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- Conjugate transpose distributes across `tensorProd`. -/
theorem conjTranspose_tensorProd {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun k ↦ (A k)ᴴ) := by
  ext u v
  simp only [Matrix.conjTranspose_apply, tensorProd_apply, star_prod]

/-- Trace is multiplicative over `tensorProd`. -/
theorem trace_tensorProd {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    (tensorProd A).trace = ∏ k : Fin m, (A k).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorProd_apply]
  symm
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum (fun (k : Fin m) (b : Bool) ↦ A k b b))

/-- Tensor product of Hermitian matrices is Hermitian. -/
theorem isHermitian_tensorProd {m : ℕ} {A : Fin m → Matrix Bool Bool ℂ}
    (hA : ∀ k, (A k).IsHermitian) : (tensorProd A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_tensorProd]
  congr 1
  funext k
  exact (hA k).eq

/-- Tensor product of unitary matrices is unitary. -/
theorem tensorProd_mem_unitaryGroup {m : ℕ} {A : Fin m → Matrix Bool Bool ℂ}
    (hA : ∀ k, A k ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorProd A ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    conjTranspose_tensorProd, tensorProd_mul]
  have h1 : (fun k ↦ (A k)ᴴ * A k) = fun _ ↦ (1 : Matrix Bool Bool ℂ) := by
    funext k
    have hk := (Matrix.mem_unitaryGroup_iff').mp (hA k)
    rwa [Matrix.star_eq_conjTranspose] at hk
  rw [h1, tensorProd_one]

/-- Scaling one factor of a tensor product scales the tensor product. -/
theorem tensorProd_update_smul {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) (j : Fin m) (c : ℂ)
    (P : Matrix Bool Bool ℂ) :
    tensorProd (Function.update A j (c • P)) = c • tensorProd (Function.update A j P) := by
  ext u v
  simp only [tensorProd_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : k ≠ j := Finset.ne_of_mem_erase hk
  simp [Function.update_of_ne hne]

/-- Definition 2 (`main.tex:187-191`): the `m`-fold single-qubit operator
`I^{⊗(j-1)} ⊗ P ⊗ I^{⊗(m-j)}` acting by `P` on qubit `j` and `I` elsewhere. -/
def singleQubitOp {m : ℕ} (j : Fin m) (P : Matrix Bool Bool ℂ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  tensorProd (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) j P)

/-- Single-qubit Pauli `X` operator `σ^X_j` on `m` qubits (`main.tex:189`). -/
noncomputable def sigmaX {m : ℕ} (j : Fin m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  singleQubitOp j pauliX

/-- Single-qubit Pauli `Y` operator `σ^Y_j` on `m` qubits (`main.tex:189`). -/
noncomputable def sigmaY {m : ℕ} (j : Fin m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  singleQubitOp j pauliY

/-- Single-qubit Pauli `Z` operator `σ^Z_j` on `m` qubits (`main.tex:189`). -/
noncomputable def sigmaZ {m : ℕ} (j : Fin m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  singleQubitOp j pauliZ

/-- Single-qubit Pauli operator `σ^ρ_j` for `ρ : PauliLabel` (`main.tex:189`). -/
noncomputable def sigmaOp {m : ℕ} (j : Fin m) (ρ : PauliLabel) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  singleQubitOp j ρ.toMatrix

/-- `singleQubitOp j 1 = 1`. -/
theorem singleQubitOp_one {m : ℕ} (j : Fin m) : singleQubitOp j 1 = 1 := by
  have : Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j 1 = fun _ ↦ 1 := by
    funext k; by_cases h : k = j <;> simp [h]
  rw [singleQubitOp, this, tensorProd_one]

/-- `sigmaOp j .I = 1`. -/
@[simp]
theorem sigmaOp_I {m : ℕ} (j : Fin m) : sigmaOp j .I = 1 := by
  rw [sigmaOp, PauliLabel.toMatrix_I]
  exact singleQubitOp_one j

/-- `sigmaOp j .X = sigmaX j`. -/
@[simp]
theorem sigmaOp_X {m : ℕ} (j : Fin m) : sigmaOp j .X = sigmaX j := by rfl

/-- `sigmaOp j .Y = sigmaY j`. -/
@[simp]
theorem sigmaOp_Y {m : ℕ} (j : Fin m) : sigmaOp j .Y = sigmaY j := by rfl

/-- `sigmaOp j .Z = sigmaZ j`. -/
@[simp]
theorem sigmaOp_Z {m : ℕ} (j : Fin m) : sigmaOp j .Z = sigmaZ j := by rfl

/-- Entrywise evaluation of `singleQubitOp`. -/
theorem singleQubitOp_apply {m : ℕ} (j : Fin m) (P : Matrix Bool Bool ℂ) (u v : Fin m → Bool) :
    singleQubitOp j P u v =
      ∏ k : Fin m, Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j P k (u k) (v k) :=
  by rfl

/-- `singleQubitOp j pauliX = sigmaX j`. -/
theorem singleQubitOp_pauliX {m : ℕ} (j : Fin m) : singleQubitOp j pauliX = sigmaX j := by rfl

/-- `singleQubitOp j pauliZ = sigmaZ j`. -/
theorem singleQubitOp_pauliZ {m : ℕ} (j : Fin m) : singleQubitOp j pauliZ = sigmaZ j := by rfl

/-- Same-site single-qubit operators multiply inside the single-qubit factor. -/
theorem singleQubitOp_mul_same {m : ℕ} (j : Fin m) (P Q : Matrix Bool Bool ℂ) :
    singleQubitOp j P * singleQubitOp j Q = singleQubitOp j (P * Q) := by
  rw [singleQubitOp, singleQubitOp, singleQubitOp, tensorProd_mul]
  congr 1
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- Single-qubit operators on distinct qubits commute. -/
theorem commute_singleQubitOp_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (P Q : Matrix Bool Bool ℂ) :
    Commute (singleQubitOp i P) (singleQubitOp j Q) := by
  rw [Commute, SemiconjBy, singleQubitOp, singleQubitOp, tensorProd_mul, tensorProd_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- Conjugate transpose of a single-qubit operator. -/
theorem conjTranspose_singleQubitOp {m : ℕ} (j : Fin m) (P : Matrix Bool Bool ℂ) :
    (singleQubitOp j P)ᴴ = singleQubitOp j Pᴴ := by
  rw [singleQubitOp, singleQubitOp, conjTranspose_tensorProd]
  congr 1
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- `singleQubitOp` is linear in its matrix argument: scaling pulls out. -/
theorem singleQubitOp_smul {m : ℕ} (j : Fin m) (c : ℂ) (P : Matrix Bool Bool ℂ) :
    singleQubitOp j (c • P) = c • singleQubitOp j P :=
  tensorProd_update_smul _ j c P

private theorem bool_add_true (b : Bool) : b + true = !b := by
  cases b <;> rfl

/-- `sigmaX j` coincides with `Cslib.Quantum.pauliXPow (Pi.single j true)`. -/
theorem sigmaX_eq_pauliXPow {m : ℕ} (j : Fin m) :
    sigmaX j = Cslib.Quantum.pauliXPow (Pi.single j true) := by
  ext u v
  rw [sigmaX, singleQubitOp, tensorProd_apply, Cslib.Quantum.pauliXPow_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, pauliX, Cslib.Quantum.pauliX_apply]
  have herase :
      (∏ k ∈ Finset.univ.erase j,
        Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j Cslib.Quantum.pauliX k
          (u k) (v k)) =
        if ∀ k : Fin m, k ≠ j → u k = v k then 1 else 0 := by
    by_cases hall : ∀ k : Fin m, k ≠ j → u k = v k
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      rw [Function.update_of_ne hne, hall k hne, Matrix.one_apply_eq]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨k, hkj, huv⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
        (by rw [Function.update_of_ne hkj, Matrix.one_apply_ne huv])
  rw [herase]
  have hiff : (v = u + Pi.single j true) ↔ (u j = !v j ∧ ∀ k : Fin m, k ≠ j → u k = v k) := by
    constructor
    · intro hv
      refine ⟨?_, fun k hkj ↦ ?_⟩
      · have hj := congrFun hv j
        rw [Pi.add_apply, Pi.single_eq_same, bool_add_true] at hj
        rw [hj, Bool.not_not]
      · have hk := congrFun hv k
        rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero] at hk
        exact hk.symm
    · rintro ⟨hj, hrest⟩
      funext k
      by_cases hkj : k = j
      · subst hkj
        rw [Pi.add_apply, Pi.single_eq_same, bool_add_true, hj, Bool.not_not]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero]
        exact (hrest k hkj).symm
  by_cases hv : v = u + Pi.single j true
  · have ⟨h1, h2⟩ := hiff.mp hv
    rw [ite_eq_left hv, ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right hv]
    by_cases h1 : u j = !v j
    · have h2 : ¬ ∀ k : Fin m, k ≠ j → u k = v k := fun h ↦ hv (hiff.mpr ⟨h1, h⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `sigmaZ j` coincides with `Cslib.Quantum.pauliZPow (Pi.single j true)`. -/
theorem sigmaZ_eq_pauliZPow {m : ℕ} (j : Fin m) :
    sigmaZ j = Cslib.Quantum.pauliZPow (Pi.single j true) := by
  ext u v
  rw [sigmaZ, singleQubitOp, tensorProd_apply, Cslib.Quantum.pauliZPow_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, pauliZ, Cslib.Quantum.pauliZ_apply]
  have hdot : (Pi.single j true : Fin m → Bool) ⬝ᵥ v = v j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
      cases v j <;> rfl
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdot]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have herase :
        (∏ k ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j Cslib.Quantum.pauliZ k
            (u k) (u k)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp [Function.update_of_ne hne]
    rw [herase, mul_one]
    cases u j <;> simp [Cslib.BitString.signVal]
  · simp only [huv, ↓reduceIte]
    by_cases hj : u j = v j
    · have hex : ∃ k : Fin m, k ≠ j ∧ u k ≠ v k := by
        by_contra hall
        push Not at hall
        apply huv
        funext k
        by_cases hkj : k = j
        · subst hkj; exact hj
        · exact hall k hkj
      rcases hex with ⟨k, hkj, hne⟩
      have h0 :
          (∏ k' ∈ Finset.univ.erase j,
            Function.update (fun _ : Fin m ↦ (1 : Matrix Bool Bool ℂ)) j Cslib.Quantum.pauliZ k'
              (u k') (v k')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
          (by simp [Function.update_of_ne hkj, hne])
      rw [h0, mul_zero]
    · simp [hj]

/-- `sigmaY j` equals `i • Cslib.Quantum.pauliString (Pi.single j true) (Pi.single j true)`. -/
theorem sigmaY_eq_smul_pauliString {m : ℕ} (j : Fin m) :
    sigmaY j = Complex.I • Cslib.Quantum.pauliString (Pi.single j true) (Pi.single j true) := by
  rw [Cslib.Quantum.pauliString, ← sigmaX_eq_pauliXPow, ← sigmaZ_eq_pauliZPow,
    sigmaX, sigmaZ, singleQubitOp_mul_same, pauliX_mul_pauliZ, singleQubitOp_smul, smul_smul]
  simp [sigmaY]

/-- `sigmaOp j ρ` is Hermitian. -/
theorem sigmaOp_isHermitian {m : ℕ} (j : Fin m) (ρ : PauliLabel) :
    (sigmaOp j ρ).IsHermitian := by
  rw [Matrix.IsHermitian, sigmaOp, conjTranspose_singleQubitOp, ρ.isHermitian.eq]

/-- `sigmaOp j ρ` squares to `1`. -/
theorem sigmaOp_mul_self {m : ℕ} (j : Fin m) (ρ : PauliLabel) :
    sigmaOp j ρ * sigmaOp j ρ = 1 := by
  rw [sigmaOp, singleQubitOp_mul_same, ρ.mul_self, singleQubitOp_one]

/-- `sigmaOp j ρ` is unitary. -/
theorem sigmaOp_mem_unitaryGroup {m : ℕ} (j : Fin m) (ρ : PauliLabel) :
    sigmaOp j ρ ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (sigmaOp_isHermitian j ρ).mem_unitaryGroup_of_mul_self (sigmaOp_mul_self j ρ)

/-- `sigmaX j` and `sigmaZ j` anticommute. -/
theorem sigmaZ_mul_sigmaX {m : ℕ} (j : Fin m) :
    sigmaZ j * sigmaX j = -(sigmaX j * sigmaZ j) := by
  rw [sigmaZ, sigmaX, singleQubitOp_mul_same, singleQubitOp_mul_same,
    Cslib.Quantum.pauliZ_mul_pauliX]
  simpa using singleQubitOp_smul j (-1 : ℂ) (pauliX * pauliZ)

/-- `sigmaX j` and `sigmaZ j` anticommute (symmetric form). -/
theorem sigmaX_mul_sigmaZ {m : ℕ} (j : Fin m) :
    sigmaX j * sigmaZ j = -(sigmaZ j * sigmaX j) := by
  rw [sigmaZ_mul_sigmaX, neg_neg]

/-! ### Definition 3: `m`-fold Pauli operator group `P_m` (`main.tex:195-201`) -/

/-- A phase-free `m`-qubit Pauli operator `P₁ ⊗ ⋯ ⊗ P_m ∈ {I, X, Y, Z}^{⊗ m}`. -/
noncomputable def pauliWord {m : ℕ} (w : Fin m → PauliLabel) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  tensorProd (fun k ↦ (w k).toMatrix)

/-- Entrywise evaluation of `pauliWord`. -/
theorem pauliWord_apply {m : ℕ} (w : Fin m → PauliLabel) (u v : Fin m → Bool) :
    pauliWord w u v = ∏ k : Fin m, (w k).toMatrix (u k) (v k) := by rfl

/-- `sigmaOp j ρ` equals `pauliWord` with `ρ` at qubit `j` and `I` elsewhere. -/
theorem sigmaOp_eq_pauliWord {m : ℕ} (j : Fin m) (ρ : PauliLabel) :
    sigmaOp j ρ = pauliWord (Function.update (fun _ ↦ PauliLabel.I) j ρ) := by
  rw [sigmaOp, singleQubitOp, pauliWord]
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, PauliLabel.toMatrix_I]

/-- The all-identity Pauli word is `1`. -/
theorem pauliWord_const_I {m : ℕ} : pauliWord (fun _ : Fin m ↦ PauliLabel.I) = 1 :=
  tensorProd_one

/-- Every phase-free Pauli word is Hermitian. -/
theorem pauliWord_isHermitian {m : ℕ} (w : Fin m → PauliLabel) :
    (pauliWord w).IsHermitian :=
  isHermitian_tensorProd fun k ↦ (w k).isHermitian

/-- Every phase-free Pauli word squares to `1`. -/
theorem pauliWord_mul_self {m : ℕ} (w : Fin m → PauliLabel) :
    pauliWord w * pauliWord w = 1 := by
  rw [pauliWord, tensorProd_mul]
  have : (fun k ↦ (w k).toMatrix * (w k).toMatrix) = fun _ ↦ (1 : Matrix Bool Bool ℂ) := by
    funext k; exact (w k).mul_self
  rw [this, tensorProd_one]

/-- Every phase-free Pauli word is unitary. -/
theorem pauliWord_mem_unitaryGroup {m : ℕ} (w : Fin m → PauliLabel) :
    pauliWord w ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (pauliWord_isHermitian w).mem_unitaryGroup_of_mul_self (pauliWord_mul_self w)

/-- Multiplication law for two phase-free `m`-qubit Pauli words. -/
theorem pauliWord_mul {m : ℕ} (w₁ w₂ : Fin m → PauliLabel) :
    pauliWord w₁ * pauliWord w₂ =
      phaseScalar (∑ k : Fin m, (w₁ k).mulPhase (w₂ k)) •
        pauliWord (fun k ↦ (w₁ k).mulLabel (w₂ k)) := by
  rw [pauliWord, pauliWord, pauliWord, tensorProd_mul]
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul, tensorProd_apply, tensorProd_apply]
  have hfac : ∀ k : Fin m,
      ((w₁ k).toMatrix * (w₂ k).toMatrix) (u k) (v k) =
        phaseScalar ((w₁ k).mulPhase (w₂ k)) * ((w₁ k).mulLabel (w₂ k)).toMatrix (u k) (v k) := by
    intro k
    rw [(w₁ k).toMatrix_mul (w₂ k), Matrix.smul_apply, smul_eq_mul]
  simp only [hfac, Finset.prod_mul_distrib]
  congr 1
  have hphase : ∀ s : Finset (Fin m),
      ∏ k ∈ s, phaseScalar ((w₁ k).mulPhase (w₂ k)) =
        phaseScalar (∑ k ∈ s, (w₁ k).mulPhase (w₂ k)) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, phaseScalar_add]
  exact hphase Finset.univ

/-- Frobenius orthogonality of `m`-qubit Pauli words: `tr(P_w₁ᴴ P_w₂) = 2^m δ_{w₁, w₂}`. -/
theorem trace_conjTranspose_pauliWord_mul {m : ℕ} (w₁ w₂ : Fin m → PauliLabel) :
    ((pauliWord w₁)ᴴ * pauliWord w₂).trace = if w₁ = w₂ then (2 ^ m : ℂ) else 0 := by
  rw [pauliWord, pauliWord, conjTranspose_tensorProd, tensorProd_mul, trace_tensorProd]
  have htr : ∀ k : Fin m, ((w₁ k).toMatrixᴴ * (w₂ k).toMatrix).trace =
      if w₁ k = w₂ k then (2 : ℂ) else 0 :=
    fun k ↦ (w₁ k).trace_conjTranspose_mul (w₂ k)
  simp only [htr]
  by_cases h : w₁ = w₂
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin m, w₁ k ≠ w₂ k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Trace of a single Pauli word (`2^m` for `I^{⊗ m}`, `0` otherwise). -/
theorem trace_pauliWord {m : ℕ} (w : Fin m → PauliLabel) :
    (pauliWord w).trace = if w = fun _ ↦ PauliLabel.I then (2 ^ m : ℂ) else 0 := by
  have h := trace_conjTranspose_pauliWord_mul (fun _ : Fin m ↦ PauliLabel.I) w
  rw [pauliWord_const_I, Matrix.conjTranspose_one, Matrix.one_mul] at h
  simpa [eq_comm] using h

/-- Uniqueness of `(phase, word)` representation for `m`-qubit Pauli operators. -/
theorem pauliGroup_repr_unique {m : ℕ} {p₁ p₂ : ZMod 4} {w₁ w₂ : Fin m → PauliLabel}
    (h : phaseScalar p₁ • pauliWord w₁ = phaseScalar p₂ • pauliWord w₂) :
    p₁ = p₂ ∧ w₁ = w₂ := by
  have htr := congrArg (fun M ↦ ((pauliWord w₁)ᴴ * M).trace) h
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_conjTranspose_pauliWord_mul, ↓reduceIte] at htr
  have h2m : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
  have hw : w₁ = w₂ := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at htr
    exact mul_ne_zero (phaseScalar_ne_zero p₁) h2m htr
  subst hw
  simp only [↓reduceIte] at htr
  exact ⟨phaseScalar_injective (mul_right_cancel₀ h2m htr), rfl⟩

/-- A phase-scaled Pauli word `phaseScalar p • pauliWord w` is unitary. -/
theorem phase_smul_pauliWord_mem_unitaryGroup {m : ℕ} (p : ZMod 4) (w : Fin m → PauliLabel) :
    phaseScalar p • pauliWord w ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    star_phaseScalar_mul_self, one_smul, (pauliWord_isHermitian w).eq, pauliWord_mul_self]

/-- The element `phaseScalar p • pauliWord w` as a member of `Matrix.unitaryGroup`. -/
noncomputable def pauliUnitary {m : ℕ} (p : ZMod 4) (w : Fin m → PauliLabel) :
    Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  ⟨phaseScalar p • pauliWord w, phase_smul_pauliWord_mem_unitaryGroup p w⟩

/-- Definition 3 (`main.tex:195-201`): the `m`-fold Pauli group
`P_m = {±1, ±i} × {I, X, Y, Z}^{⊗ m}` realized as a concrete subgroup of the unitary group
`U(2^m)`. -/
noncomputable def pauliGroupSubgroup (m : ℕ) :
    Subgroup (Matrix.unitaryGroup (Fin m → Bool) ℂ) where
  carrier := { U | ∃ (p : ZMod 4) (w : Fin m → PauliLabel),
    U.1 = phaseScalar p • pauliWord w }
  one_mem' := ⟨0, fun _ ↦ .I, by simp [pauliWord_const_I]⟩
  mul_mem' := by
    rintro U V ⟨p₁, w₁, h₁⟩ ⟨p₂, w₂, h₂⟩
    refine ⟨p₁ + p₂ + ∑ k, (w₁ k).mulPhase (w₂ k), fun k ↦ (w₁ k).mulLabel (w₂ k), ?_⟩
    change U.1 * V.1 = _
    rw [h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliWord_mul, smul_smul,
      phaseScalar_add, phaseScalar_add]
  inv_mem' := by
    rintro U ⟨p, w, h⟩
    refine ⟨-p, w, ?_⟩
    change star U.1 = _
    rw [Matrix.star_eq_conjTranspose, h, Matrix.conjTranspose_smul, star_phaseScalar,
      (pauliWord_isHermitian w).eq]

/-- Underlying `2^m × 2^m` complex matrix of an element `g ∈ P_m`. -/
public abbrev pauliMat {m : ℕ} (g : pauliGroupSubgroup m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  g.1.1

/-- `pauliMat` preserves multiplication. -/
theorem pauliMat_mul {m : ℕ} (g h : pauliGroupSubgroup m) :
    pauliMat (g * h) = pauliMat g * pauliMat h := by rfl

/-- `pauliMat` sends `1` to `1`. -/
@[simp]
theorem pauliMat_one {m : ℕ} : pauliMat (1 : pauliGroupSubgroup m) = 1 := by rfl

/-- `pauliMat` sends `g⁻¹` to `(pauliMat g)ᴴ`. -/
theorem pauliMat_inv {m : ℕ} (g : pauliGroupSubgroup m) :
    pauliMat g⁻¹ = (pauliMat g)ᴴ := by
  change star g.1.1 = g.1.1ᴴ
  exact Matrix.star_eq_conjTranspose g.1.1

/-- `pauliMat` is injective on `pauliGroupSubgroup m`. -/
theorem pauliMat_injective {m : ℕ} : Function.Injective (pauliMat (m := m)) := by
  intro g h hgh
  exact Subtype.ext (Subtype.ext hgh)

/-- Membership characterization for `pauliGroupSubgroup m`. -/
theorem mem_pauliGroupSubgroup_iff {m : ℕ} (U : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    U ∈ pauliGroupSubgroup m ↔
      ∃ (p : ZMod 4) (w : Fin m → PauliLabel),
        U.1 = phaseScalar p • pauliWord w := Iff.rfl

/-- Constructor for elements of `pauliGroupSubgroup m` from phase `p` and word `w`. -/
noncomputable def mkPauliElem {m : ℕ} (p : ZMod 4) (w : Fin m → PauliLabel) :
    pauliGroupSubgroup m :=
  ⟨pauliUnitary p w, ⟨p, w, rfl⟩⟩

/-- Matrix coercion of `mkPauliElem p w`. -/
theorem mkPauliElem_coe {m : ℕ} (p : ZMod 4) (w : Fin m → PauliLabel) :
    pauliMat (mkPauliElem p w) = phaseScalar p • pauliWord w := by rfl

/-- The central element `-I ∈ P_m`. -/
noncomputable def negOnePauli (m : ℕ) : pauliGroupSubgroup m :=
  mkPauliElem 2 (fun _ ↦ .I)

/-- Unfolding equality for `negOnePauli m`. -/
theorem negOnePauli_eq (m : ℕ) : negOnePauli m = mkPauliElem 2 (fun _ ↦ .I) := by rfl

/-- Matrix coercion of `negOnePauli m` is `-1`. -/
theorem negOnePauli_coe (m : ℕ) :
    pauliMat (negOnePauli m) = -1 := by
  simp [negOnePauli, mkPauliElem_coe, pauliWord_const_I]

/-- Bijection `ZMod 4 × (Fin m → PauliLabel) ≃ pauliGroupSubgroup m`. -/
noncomputable def pauliGroupEquiv (m : ℕ) :
    ZMod 4 × (Fin m → PauliLabel) ≃ pauliGroupSubgroup m :=
  Equiv.ofBijective (fun x ↦ mkPauliElem x.1 x.2)
    ⟨by
      rintro ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ h
      have hm : phaseScalar p₁ • pauliWord w₁ = phaseScalar p₂ • pauliWord w₂ := by
        simpa [mkPauliElem_coe] using congrArg pauliMat h
      have ⟨hp, hw⟩ := pauliGroup_repr_unique hm
      exact Prod.ext hp hw,
     by
      rintro ⟨U, p, w, hU⟩
      exact ⟨(p, w), Subtype.ext (Subtype.ext hU.symm)⟩⟩

/-- `Fintype` instance on `pauliGroupSubgroup m`. -/
noncomputable instance instFintypePauliGroupSubgroup (m : ℕ) : Fintype (pauliGroupSubgroup m) :=
  Fintype.ofEquiv (ZMod 4 × (Fin m → PauliLabel)) (pauliGroupEquiv m)

/-- The `m`-fold Pauli group `P_m` has cardinality `4 * 4 ^ m`. -/
theorem card_pauliGroupSubgroup (m : ℕ) :
    Fintype.card (pauliGroupSubgroup m) = 4 * 4 ^ m := by
  rw [Fintype.card_congr (pauliGroupEquiv m).symm, Fintype.card_prod, ZMod.card,
    Fintype.card_fun, Fintype.card_fin, card_pauliLabel]

/-- The unique phase exponent `p ∈ ZMod 4` of an element `g ∈ P_m`. -/
noncomputable def pauliPhase {m : ℕ} (g : pauliGroupSubgroup m) : ZMod 4 :=
  ((pauliGroupEquiv m).symm g).1

/-- The unique Pauli word `w : Fin m → PauliLabel` of an element `g ∈ P_m`. -/
noncomputable def pauliWordOf {m : ℕ} (g : pauliGroupSubgroup m) : Fin m → PauliLabel :=
  ((pauliGroupEquiv m).symm g).2

/-- Reconstruction of `g ∈ P_m` from `pauliPhase g` and `pauliWordOf g`. -/
theorem mkPauliElem_pauliPhase_pauliWordOf {m : ℕ} (g : pauliGroupSubgroup m) :
    mkPauliElem (pauliPhase g) (pauliWordOf g) = g :=
  (pauliGroupEquiv m).apply_symm_apply g

/-- Matrix coercion of `g ∈ P_m` in terms of `pauliPhase g` and `pauliWordOf g`. -/
theorem pauliElem_coe_eq {m : ℕ} (g : pauliGroupSubgroup m) :
    pauliMat g = phaseScalar (pauliPhase g) • pauliWord (pauliWordOf g) := by
  conv_lhs => rw [← mkPauliElem_pauliPhase_pauliWordOf g]
  exact mkPauliElem_coe _ _

/-- `pauliPhase` of `mkPauliElem p w` is `p`. -/
theorem pauliPhase_mkPauliElem {m : ℕ} (p : ZMod 4) (w : Fin m → PauliLabel) :
    pauliPhase (mkPauliElem p w) = p := by
  have h := (pauliGroupEquiv m).symm_apply_apply (p, w)
  exact congrArg Prod.fst h

/-- `pauliWordOf` of `mkPauliElem p w` is `w`. -/
theorem pauliWordOf_mkPauliElem {m : ℕ} (p : ZMod 4) (w : Fin m → PauliLabel) :
    pauliWordOf (mkPauliElem p w) = w := by
  have h := (pauliGroupEquiv m).symm_apply_apply (p, w)
  exact congrArg Prod.snd h

/-- `pauliWordOf` of a product multiplies labels componentwise. -/
theorem pauliWordOf_mul {m : ℕ} (g h : pauliGroupSubgroup m) :
    pauliWordOf (g * h) = fun k ↦ (pauliWordOf g k).mulLabel (pauliWordOf h k) := by
  have hmul :
      pauliMat (g * h) =
        phaseScalar (pauliPhase g + pauliPhase h +
          ∑ k, (pauliWordOf g k).mulPhase (pauliWordOf h k)) •
          pauliWord (fun k ↦ (pauliWordOf g k).mulLabel (pauliWordOf h k)) := by
    rw [pauliMat_mul, pauliElem_coe_eq g, pauliElem_coe_eq h, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pauliWord_mul, smul_smul, phaseScalar_add, phaseScalar_add]
  rw [pauliElem_coe_eq (g * h)] at hmul
  exact (pauliGroup_repr_unique hmul).2

/-- `pauliWordOf` of `1` is the all-`I` word. -/
theorem pauliWordOf_one {m : ℕ} : pauliWordOf (1 : pauliGroupSubgroup m) = fun _ ↦ .I := by
  have h : (1 : pauliGroupSubgroup m) = mkPauliElem 0 (fun _ ↦ .I) := by
    apply pauliMat_injective
    simp [mkPauliElem_coe, pauliWord_const_I]
  rw [h, pauliWordOf_mkPauliElem]

/-- `pauliPhase` of `1` is `0`. -/
theorem pauliPhase_one {m : ℕ} : pauliPhase (1 : pauliGroupSubgroup m) = 0 := by
  have h : (1 : pauliGroupSubgroup m) = mkPauliElem 0 (fun _ ↦ .I) := by
    apply pauliMat_injective
    simp [mkPauliElem_coe, pauliWord_const_I]
  rw [h, pauliPhase_mkPauliElem]

/-- The square of `g ∈ P_m` has phase `2 * pauliPhase g` and word `I^{⊗ m}`. -/
theorem pauliElem_sq {m : ℕ} (g : pauliGroupSubgroup m) :
    g * g = mkPauliElem (pauliPhase g + pauliPhase g) (fun _ ↦ .I) := by
  apply pauliMat_injective
  rw [pauliMat_mul, pauliElem_coe_eq g, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauliWord_mul_self, ← phaseScalar_add, mkPauliElem_coe, pauliWord_const_I]

/-! ### Binary symplectic encoding (`main.tex:326-340`, Eqs. (10)–(12)) -/

/-- Binary symplectic vector `(a_x | a_z) ∈ 𝔽₂^m × 𝔽₂^m` encoding an `m`-qubit Pauli operator
(`main.tex:328`). -/
public abbrev SymplecticVec (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

/-- Convert a `ZMod 2` bit to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmodTwoToBool (x : ZMod 2) : Bool := decide (x = 1)

/-- Convert a `ZMod 2` bit vector to a `Bool` bit string. -/
def vecToBool {m : ℕ} (a : Fin m → ZMod 2) : Fin m → Bool :=
  fun k ↦ zmodTwoToBool (a k)

/-- `zmodTwoToBool` preserves addition (`+` in `ZMod 2` maps to XOR in `Bool`). -/
theorem zmodTwoToBool_add (x y : ZMod 2) :
    zmodTwoToBool (x + y) = zmodTwoToBool x + zmodTwoToBool y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

/-- `zmodTwoToBool` preserves multiplication (`*` in `ZMod 2` maps to AND in `Bool`). -/
theorem zmodTwoToBool_mul (x y : ZMod 2) :
    zmodTwoToBool (x * y) = zmodTwoToBool x * zmodTwoToBool y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

/-- `zmodTwoToBool` preserves dot products. -/
theorem zmodTwoToBool_dotProduct {m : ℕ} (a b : Fin m → ZMod 2) :
    zmodTwoToBool (a ⬝ᵥ b) = vecToBool a ⬝ᵥ vecToBool b := by
  simp only [dotProduct, vecToBool]
  have hsum : ∀ s : Finset (Fin m),
      zmodTwoToBool (∑ k ∈ s, a k * b k) = ∑ k ∈ s, zmodTwoToBool (a k) * zmodTwoToBool (b k) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, zmodTwoToBool_add, zmodTwoToBool_mul, ih]
  exact hsum Finset.univ

/-- `signVal (zmodTwoToBool x)` equals `(-1) ^ x.val` in `ℂ`. -/
theorem signVal_zmodTwoToBool (x : ZMod 2) :
    (Cslib.BitString.signVal (zmodTwoToBool x) : ℂ) = (-1 : ℂ) ^ x.val := by
  rcases zmod2_cases x with rfl | rfl
  · have hv : (0 : ZMod 2).val = 0 := rfl
    have hb : zmodTwoToBool 0 = false := rfl
    rw [hv, hb, pow_zero, Cslib.BitString.signVal_false, Complex.ofReal_one]
  · have hv : (1 : ZMod 2).val = 1 := rfl
    have hb : zmodTwoToBool 1 = true := rfl
    rw [hv, hb, pow_one, Cslib.BitString.signVal_true, Complex.ofReal_neg, Complex.ofReal_one]

private theorem signVal_bool_add (b c : Bool) :
    (Cslib.BitString.signVal (b + c) : ℂ) =
      Cslib.BitString.signVal b * Cslib.BitString.signVal c := by
  exact_mod_cast Cslib.BitString.signVal_xor b c

/-- Eq. (10) (`main.tex:328`): the encoded Pauli operator
`σ(a_x | a_z) = ∏_i (σ^x_i)^{a_{xi}} (σ^z_i)^{a_{zi}}`, directly referencing
`Cslib.Quantum.pauliString`. -/
noncomputable def sigmaBin {m : ℕ} (v : SymplecticVec m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Cslib.Quantum.pauliString (vecToBool v.1) (vecToBool v.2)

/-- `sigmaBin v` equals the componentwise tensor product of `X^{v.1 i} Z^{v.2 i}`. -/
theorem sigmaBin_eq_tensorProd {m : ℕ} (v : SymplecticVec m) :
    sigmaBin v = tensorProd fun i ↦
      (if v.1 i = 1 then pauliX else pauliI) * (if v.2 i = 1 then pauliZ else pauliI) := by
  ext u w
  rw [sigmaBin, Cslib.Quantum.pauliString_apply, tensorProd_apply]
  have hfactor : ∀ i : Fin m,
      ((if v.1 i = 1 then pauliX else pauliI) *
          (if v.2 i = 1 then pauliZ else pauliI)) (u i) (w i) =
        if w i = u i + zmodTwoToBool (v.1 i) then
          (Cslib.BitString.signVal (zmodTwoToBool (v.2 i) * w i) : ℂ)
        else 0 := by
    intro i
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hb0 : zmodTwoToBool 0 = false := rfl
    have hb1 : zmodTwoToBool 1 = true := rfl
    have hbf : ∀ b : Bool, b + false = b := fun b ↦ by cases b <;> rfl
    have hmf : ∀ b : Bool, false * b = false := fun b ↦ by cases b <;> rfl
    have hmt : ∀ b : Bool, true * b = b := fun b ↦ by cases b <;> rfl
    rcases zmod2_cases (v.1 i) with hx | hx <;>
      rcases zmod2_cases (v.2 i) with hz | hz
    · rw [hx, hz, ite_eq_right h01, ite_eq_right h01, hb0, hbf, hmf]
      cases u i <;> cases w i <;> simp [Cslib.BitString.signVal, Matrix.mul_apply]
    · rw [hx, hz, ite_eq_right h01, ite_eq_left rfl, hb0, hb1, hbf, hmt]
      cases u i <;> cases w i <;> simp [Cslib.BitString.signVal, Matrix.mul_apply]
    · rw [hx, hz, ite_eq_left rfl, ite_eq_right h01, hb0, hb1, bool_add_true, hmf]
      cases u i <;> cases w i <;> simp [Cslib.BitString.signVal, Matrix.mul_apply]
    · rw [hx, hz, ite_eq_left rfl, ite_eq_left rfl, hb1, bool_add_true, hmt]
      cases u i <;> cases w i <;> simp [Cslib.BitString.signVal, Matrix.mul_apply]
  simp only [hfactor]
  by_cases h : w = u + vecToBool v.1
  · subst h
    simp only [↓reduceIte, Pi.add_apply, vecToBool]
    have hprod : ∀ s : Finset (Fin m),
        (∏ i ∈ s, (Cslib.BitString.signVal (zmodTwoToBool (v.2 i) *
            (u i + zmodTwoToBool (v.1 i))) : ℂ)) =
          (Cslib.BitString.signVal (∑ i ∈ s, zmodTwoToBool (v.2 i) *
            (u i + zmodTwoToBool (v.1 i))) : ℂ) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty =>
        change (1 : ℂ) = (Cslib.BitString.signVal false : ℂ)
        simp [Cslib.BitString.signVal]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, signVal_bool_add]
    change (Cslib.BitString.signVal (∑ i : Fin m, zmodTwoToBool (v.2 i) *
      (u i + zmodTwoToBool (v.1 i))) : ℂ) = _
    exact (hprod Finset.univ).symm
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin m, w i ≠ u i + zmodTwoToBool (v.1 i) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Eq. (12) (`main.tex:338`): the binary symplectic inner product
`a × b := a_x · b_z + a_z · b_x ∈ 𝔽₂`. -/
def symplecticProd {m : ℕ} (a b : SymplecticVec m) : ZMod 2 :=
  a.1 ⬝ᵥ b.2 + a.2 ⬝ᵥ b.1

/-- Evaluation formula for `symplecticProd`. -/
theorem symplecticProd_apply {m : ℕ} (a b : SymplecticVec m) :
    symplecticProd a b = a.1 ⬝ᵥ b.2 + a.2 ⬝ᵥ b.1 := by rfl

/-- `symplecticProd` is symmetric over `𝔽₂`. -/
theorem symplecticProd_comm {m : ℕ} (a b : SymplecticVec m) :
    symplecticProd a b = symplecticProd b a := by
  simp only [symplecticProd, dotProduct_comm a.1 b.2, dotProduct_comm a.2 b.1, add_comm]

/-- `symplecticProd` is alternating: `a × a = 0`. -/
theorem symplecticProd_self {m : ℕ} (a : SymplecticVec m) :
    symplecticProd a a = 0 := by
  simp only [symplecticProd, dotProduct_comm a.2 a.1]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-- `symplecticProd` is linear in the first argument. -/
theorem symplecticProd_add_left {m : ℕ} (a₁ a₂ b : SymplecticVec m) :
    symplecticProd (a₁ + a₂) b = symplecticProd a₁ b + symplecticProd a₂ b := by
  simp only [symplecticProd, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

/-- `symplecticProd` is linear in the second argument. -/
theorem symplecticProd_add_right {m : ℕ} (a b₁ b₂ : SymplecticVec m) :
    symplecticProd a (b₁ + b₂) = symplecticProd a b₁ + symplecticProd a b₂ := by
  simp only [symplecticProd, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ring

/-- `symplecticProd` respects scalar multiplication in the first argument. -/
theorem symplecticProd_smul_left {m : ℕ} (c : ZMod 2) (a b : SymplecticVec m) :
    symplecticProd (c • a) b = c * symplecticProd a b := by
  simp only [symplecticProd, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, mul_add]

/-- `symplecticProd` respects scalar multiplication in the second argument. -/
theorem symplecticProd_smul_right {m : ℕ} (c : ZMod 2) (a b : SymplecticVec m) :
    symplecticProd a (c • b) = c * symplecticProd a b := by
  simp only [symplecticProd, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_add]

/-- `symplecticProd` is zero when the left argument is zero. -/
@[simp]
theorem symplecticProd_zero_left {m : ℕ} (b : SymplecticVec m) :
    symplecticProd 0 b = 0 := by
  simp [symplecticProd]

/-- `symplecticProd` is zero when the right argument is zero. -/
@[simp]
theorem symplecticProd_zero_right {m : ℕ} (a : SymplecticVec m) :
    symplecticProd a 0 = 0 := by
  simp [symplecticProd]

/-- Eq. (11) (`main.tex:333`): binary-encoded Pauli operators satisfy
`σ(a_x|a_z) σ(b_x|b_z) = (-1)^{a × b} σ(b_x|b_z) σ(a_x|a_z)`. -/
theorem sigmaBin_mul_comm {m : ℕ} (a b : SymplecticVec m) :
    sigmaBin a * sigmaBin b =
      ((-1 : ℂ) ^ (symplecticProd a b).val) • (sigmaBin b * sigmaBin a) := by
  simp only [sigmaBin, Cslib.Quantum.pauliString]
  have h1 :
      Cslib.Quantum.pauliXPow (vecToBool a.1) * Cslib.Quantum.pauliZPow (vecToBool a.2) *
        (Cslib.Quantum.pauliXPow (vecToBool b.1) * Cslib.Quantum.pauliZPow (vecToBool b.2)) =
      (Cslib.BitString.signVal (vecToBool b.1 ⬝ᵥ vecToBool a.2) : ℂ) •
        (Cslib.Quantum.pauliXPow (vecToBool a.1 + vecToBool b.1) *
          Cslib.Quantum.pauliZPow (vecToBool a.2 + vecToBool b.2)) := by
    calc
      Cslib.Quantum.pauliXPow (vecToBool a.1) * Cslib.Quantum.pauliZPow (vecToBool a.2) *
          (Cslib.Quantum.pauliXPow (vecToBool b.1) * Cslib.Quantum.pauliZPow (vecToBool b.2))
        = Cslib.Quantum.pauliXPow (vecToBool a.1) *
            ((Cslib.Quantum.pauliZPow (vecToBool a.2) * Cslib.Quantum.pauliXPow (vecToBool b.1)) *
              Cslib.Quantum.pauliZPow (vecToBool b.2)) := by
          simp only [Matrix.mul_assoc]
      _ = (Cslib.BitString.signVal (vecToBool b.1 ⬝ᵥ vecToBool a.2) : ℂ) •
            ((Cslib.Quantum.pauliXPow (vecToBool a.1) *
                Cslib.Quantum.pauliXPow (vecToBool b.1)) *
              (Cslib.Quantum.pauliZPow (vecToBool a.2) *
                Cslib.Quantum.pauliZPow (vecToBool b.2))) := by
          rw [Cslib.Quantum.pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Cslib.Quantum.pauliXPow_mul, Cslib.Quantum.pauliZPow_mul]
  have h2 :
      Cslib.Quantum.pauliXPow (vecToBool b.1) * Cslib.Quantum.pauliZPow (vecToBool b.2) *
        (Cslib.Quantum.pauliXPow (vecToBool a.1) * Cslib.Quantum.pauliZPow (vecToBool a.2)) =
      (Cslib.BitString.signVal (vecToBool a.1 ⬝ᵥ vecToBool b.2) : ℂ) •
        (Cslib.Quantum.pauliXPow (vecToBool a.1 + vecToBool b.1) *
          Cslib.Quantum.pauliZPow (vecToBool a.2 + vecToBool b.2)) := by
    calc
      Cslib.Quantum.pauliXPow (vecToBool b.1) * Cslib.Quantum.pauliZPow (vecToBool b.2) *
          (Cslib.Quantum.pauliXPow (vecToBool a.1) * Cslib.Quantum.pauliZPow (vecToBool a.2))
        = Cslib.Quantum.pauliXPow (vecToBool b.1) *
            ((Cslib.Quantum.pauliZPow (vecToBool b.2) * Cslib.Quantum.pauliXPow (vecToBool a.1)) *
              Cslib.Quantum.pauliZPow (vecToBool a.2)) := by
          simp only [Matrix.mul_assoc]
      _ = (Cslib.BitString.signVal (vecToBool a.1 ⬝ᵥ vecToBool b.2) : ℂ) •
            ((Cslib.Quantum.pauliXPow (vecToBool b.1) *
                Cslib.Quantum.pauliXPow (vecToBool a.1)) *
              (Cslib.Quantum.pauliZPow (vecToBool b.2) *
                Cslib.Quantum.pauliZPow (vecToBool a.2))) := by
          rw [Cslib.Quantum.pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Cslib.Quantum.pauliXPow_mul, Cslib.Quantum.pauliZPow_mul, add_comm (vecToBool b.1),
            add_comm (vecToBool b.2)]
  rw [h1, h2, smul_smul]
  congr 1
  rw [← signVal_zmodTwoToBool, symplecticProd, zmodTwoToBool_add, zmodTwoToBool_dotProduct,
    zmodTwoToBool_dotProduct, dotProduct_comm (vecToBool a.2) (vecToBool b.1), signVal_bool_add]
  have hsq :
      (Cslib.BitString.signVal (vecToBool a.1 ⬝ᵥ vecToBool b.2) : ℂ) *
        Cslib.BitString.signVal (vecToBool a.1 ⬝ᵥ vecToBool b.2) = 1 := by
    exact_mod_cast Cslib.BitString.signVal_mul_self _
  linear_combination -(Cslib.BitString.signVal (vecToBool b.1 ⬝ᵥ vecToBool a.2) : ℂ) * hsq

/-- Convert a Pauli word `w : Fin m → PauliLabel` to its binary symplectic vector `(a_x | a_z)`. -/
def wordToVec {m : ℕ} (w : Fin m → PauliLabel) : SymplecticVec m :=
  (fun k ↦ (w k).equivBits.1, fun k ↦ (w k).equivBits.2)

/-- Convert a binary symplectic vector `(a_x | a_z)` to a phase-free Pauli word. -/
def vecToWord {m : ℕ} (v : SymplecticVec m) : Fin m → PauliLabel :=
  fun k ↦ PauliLabel.equivBits.symm (v.1 k, v.2 k)

/-- `wordToVec` and `vecToWord` are inverses. -/
@[simp]
theorem wordToVec_vecToWord {m : ℕ} (v : SymplecticVec m) : wordToVec (vecToWord v) = v := by
  ext k <;> simp [wordToVec, vecToWord]

/-- `vecToWord` and `wordToVec` are inverses. -/
@[simp]
theorem vecToWord_wordToVec {m : ℕ} (w : Fin m → PauliLabel) : vecToWord (wordToVec w) = w := by
  funext k; simp [wordToVec, vecToWord]

/-- The Hermitian phase-free Pauli operator `pauliWord (vecToWord v)` associated to
`v : SymplecticVec m`. -/
noncomputable def pauliWordOfVec {m : ℕ} (v : SymplecticVec m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  pauliWord (vecToWord v)

/-- Unfolding equality for `pauliWordOfVec`. -/
theorem pauliWordOfVec_eq {m : ℕ} (v : SymplecticVec m) :
    pauliWordOfVec v = pauliWord (vecToWord v) := by rfl

/-- `pauliWordOfVec v` differs from `sigmaBin v` by a power of `i` counting the `Y` sites. -/
theorem pauliWordOfVec_eq_phase_smul_sigmaBin {m : ℕ} (v : SymplecticVec m) :
    ∃ p : ZMod 4, pauliWordOfVec v = phaseScalar p • sigmaBin v := by
  let q : Fin m → ZMod 4 := fun i ↦ if v.1 i = 1 ∧ v.2 i = 1 then 1 else 0
  refine ⟨∑ i : Fin m, q i, ?_⟩
  rw [pauliWordOfVec, pauliWord, sigmaBin_eq_tensorProd]
  ext u w
  rw [Matrix.smul_apply, smul_eq_mul, tensorProd_apply, tensorProd_apply]
  have hsite : ∀ i : Fin m,
      (vecToWord v i).toMatrix (u i) (w i) =
        phaseScalar (q i) *
          ((if v.1 i = 1 then pauliX else pauliI) *
            (if v.2 i = 1 then pauliZ else pauliI)) (u i) (w i) := by
    intro i
    simp only [vecToWord, q]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases (v.1 i) with hx | hx <;>
      rcases zmod2_cases (v.2 i) with hz | hz
    · have hI : PauliLabel.equivBits.symm (0, 0) = PauliLabel.I := rfl
      rw [hx, hz, hI, ite_eq_right (fun h ↦ h01 h.1), ite_eq_right h01, ite_eq_right h01,
        phaseScalar_zero, one_mul, PauliLabel.toMatrix_I, Matrix.one_mul]
    · have hZ : PauliLabel.equivBits.symm (0, 1) = PauliLabel.Z := rfl
      rw [hx, hz, hZ, ite_eq_right (fun h ↦ h01 h.1), ite_eq_right h01, ite_eq_left rfl,
        phaseScalar_zero, one_mul, PauliLabel.toMatrix_Z, Matrix.one_mul]
    · have hX : PauliLabel.equivBits.symm (1, 0) = PauliLabel.X := rfl
      rw [hx, hz, hX, ite_eq_right (fun h ↦ h01 h.2), ite_eq_left rfl, ite_eq_right h01,
        phaseScalar_zero, one_mul, PauliLabel.toMatrix_X, Matrix.mul_one]
    · have hY : PauliLabel.equivBits.symm (1, 1) = PauliLabel.Y := rfl
      rw [hx, hz, hY, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ite_eq_left rfl,
        phaseScalar_one, PauliLabel.toMatrix_Y, pauliX_mul_pauliZ, Matrix.smul_apply, smul_eq_mul]
      linear_combination (pauliY (u i) (w i)) * Complex.I_sq
  simp only [hsite, Finset.prod_mul_distrib]
  congr 1
  have hphase : ∀ s : Finset (Fin m),
      ∏ i ∈ s, phaseScalar (q i) = phaseScalar (∑ i ∈ s, q i) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, phaseScalar_add]
  exact hphase Finset.univ

/-- Eq. (11) for Hermitian Pauli words:
`pauliWordOfVec a * pauliWordOfVec b = (-1)^{a × b} pauliWordOfVec b * pauliWordOfVec a`. -/
theorem pauliWordOfVec_mul_comm {m : ℕ} (a b : SymplecticVec m) :
    pauliWordOfVec a * pauliWordOfVec b =
      ((-1 : ℂ) ^ (symplecticProd a b).val) • (pauliWordOfVec b * pauliWordOfVec a) := by
  rcases pauliWordOfVec_eq_phase_smul_sigmaBin a with ⟨pa, ha⟩
  rcases pauliWordOfVec_eq_phase_smul_sigmaBin b with ⟨pb, hb⟩
  rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, sigmaBin_mul_comm a b, smul_smul]
  congr 1
  ring

/-- The symplectic binary vector `pauliToVec g` of an element `g ∈ P_m`. -/
noncomputable def pauliToVec {m : ℕ} (g : pauliGroupSubgroup m) : SymplecticVec m :=
  wordToVec (pauliWordOf g)

/-- First (`X`) coordinate of `pauliToVec g`. -/
theorem pauliToVec_fst {m : ℕ} (g : pauliGroupSubgroup m) (k : Fin m) :
    (pauliToVec g).1 k = (pauliWordOf g k).equivBits.1 := by rfl

/-- Second (`Z`) coordinate of `pauliToVec g`. -/
theorem pauliToVec_snd {m : ℕ} (g : pauliGroupSubgroup m) (k : Fin m) :
    (pauliToVec g).2 k = (pauliWordOf g k).equivBits.2 := by rfl

/-- `pauliToVec` sends products in `P_m` to sums in `SymplecticVec m`. -/
theorem pauliToVec_mul {m : ℕ} (g h : pauliGroupSubgroup m) :
    pauliToVec (g * h) = pauliToVec g + pauliToVec h := by
  ext k
  · simp [pauliToVec, wordToVec, pauliWordOf_mul, PauliLabel.equivBits_mulLabel]
  · simp [pauliToVec, wordToVec, pauliWordOf_mul, PauliLabel.equivBits_mulLabel]

/-- `pauliToVec 1 = 0`. -/
@[simp]
theorem pauliToVec_one {m : ℕ} : pauliToVec (1 : pauliGroupSubgroup m) = 0 := by
  ext k <;> simp [pauliToVec, wordToVec, pauliWordOf_one, PauliLabel.equivBits]

/-- `pauliToVec (negOnePauli m) = 0`. -/
@[simp]
theorem pauliToVec_negOnePauli {m : ℕ} : pauliToVec (negOnePauli m) = 0 := by
  ext k <;> simp [pauliToVec, negOnePauli, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]

/-- `pauliToVec` of `mkPauliElem p (vecToWord v)` is `v`. -/
@[simp]
theorem pauliToVec_mkPauliElem {m : ℕ} (p : ZMod 4) (v : SymplecticVec m) :
    pauliToVec (mkPauliElem p (vecToWord v)) = v := by
  simp [pauliToVec, pauliWordOf_mkPauliElem]

/-- `pauliToVec` is invariant under inversion (`g⁻¹` has the same binary vector as `g`). -/
theorem pauliToVec_inv {m : ℕ} (g : pauliGroupSubgroup m) :
    pauliToVec g⁻¹ = pauliToVec g := by
  have h1 : pauliToVec g⁻¹ + pauliToVec g = 0 := by
    rw [← pauliToVec_mul, inv_mul_cancel, pauliToVec_one]
  have h2 : pauliToVec g + pauliToVec g = 0 := by
    ext k <;> simp [CharTwo.add_self_eq_zero]
  exact add_right_cancel (h1.trans h2.symm)

/-- Commutation law for arbitrary elements `g, h ∈ P_m` as matrices. -/
theorem pauliElem_mul_comm_matrix {m : ℕ} (g h : pauliGroupSubgroup m) :
    pauliMat g * pauliMat h =
      ((-1 : ℂ) ^ (symplecticProd (pauliToVec g) (pauliToVec h)).val) •
        (pauliMat h * pauliMat g) := by
  rw [pauliElem_coe_eq g, pauliElem_coe_eq h]
  have hg : pauliWord (pauliWordOf g) = pauliWordOfVec (pauliToVec g) := by
    simp [pauliWordOfVec, pauliToVec]
  have hh : pauliWord (pauliWordOf h) = pauliWordOfVec (pauliToVec h) := by
    simp [pauliWordOfVec, pauliToVec]
  rw [hg, hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, pauliWordOfVec_mul_comm, smul_smul]
  congr 1
  ring

private theorem pauliMat_mul_ne_zero {m : ℕ} (g h : pauliGroupSubgroup m) :
    pauliMat h * pauliMat g ≠ 0 := by
  intro h0
  have hinv := congrArg (fun M ↦ ((pauliMat h)ᴴ * M) * (pauliMat g)ᴴ) h0
  have hhU : (pauliMat h)ᴴ * pauliMat h = 1 := by
    have hk := (Matrix.mem_unitaryGroup_iff').mp h.1.2
    rwa [Matrix.star_eq_conjTranspose] at hk
  have hgU : pauliMat g * (pauliMat g)ᴴ = 1 := by
    have hk := (Matrix.mem_unitaryGroup_iff).mp g.1.2
    rwa [Matrix.star_eq_conjTranspose] at hk
  simp only [Matrix.mul_zero, Matrix.zero_mul] at hinv
  rw [← Matrix.mul_assoc, hhU, Matrix.one_mul, hgU] at hinv
  have h1 := congrFun (congrFun hinv (fun _ ↦ false)) (fun _ ↦ false)
  simp at h1

/-- Two elements `g, h ∈ P_m` commute iff their symplectic inner product is `0`. -/
theorem commute_pauliElem_iff {m : ℕ} (g h : pauliGroupSubgroup m) :
    Commute g h ↔ symplecticProd (pauliToVec g) (pauliToVec h) = 0 := by
  have hmat : Commute g h ↔ pauliMat g * pauliMat h = pauliMat h * pauliMat g := by
    constructor
    · intro hc; exact congrArg pauliMat hc
    · intro hc; exact pauliMat_injective hc
  rw [hmat, pauliElem_mul_comm_matrix g h]
  have hne := pauliMat_mul_ne_zero g h
  rcases zmod2_cases (symplecticProd (pauliToVec g) (pauliToVec h)) with hs | hs
  · rw [hs]
    have hval : (0 : ZMod 2).val = 0 := rfl
    rw [hval, pow_zero, one_smul]
    simp
  · rw [hs]
    have hval : (1 : ZMod 2).val = 1 := rfl
    rw [hval, pow_one, neg_smul, one_smul]
    constructor
    · intro hneg
      have h2 : (2 : ℂ) • (pauliMat h * pauliMat g) = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp hneg
      exact absurd ((smul_eq_zero.mp h2).resolve_left (by norm_num)) hne
    · intro h10; exact absurd h10 (by decide)

/-- Two elements `g, h ∈ P_m` anticommute iff their symplectic inner product is `1`. -/
theorem anticommute_pauliElem_iff {m : ℕ} (g h : pauliGroupSubgroup m) :
    pauliMat g * pauliMat h = -(pauliMat h * pauliMat g) ↔
      symplecticProd (pauliToVec g) (pauliToVec h) = 1 := by
  rw [pauliElem_mul_comm_matrix g h]
  have hne := pauliMat_mul_ne_zero g h
  rcases zmod2_cases (symplecticProd (pauliToVec g) (pauliToVec h)) with hs | hs
  · rw [hs]
    have hval : (0 : ZMod 2).val = 0 := rfl
    rw [hval, pow_zero, one_smul]
    constructor
    · intro h0
      have h2 : (2 : ℂ) • (pauliMat h * pauliMat g) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h0
      exact absurd ((smul_eq_zero.mp h2).resolve_left (by norm_num)) hne
    · intro h01; exact absurd h01 (by decide)
  · rw [hs]
    have hval : (1 : ZMod 2).val = 1 := rfl
    rw [hval, pow_one, neg_smul, one_smul]
    simp

/-- Single-qubit Pauli operator `σ^ρ_j` as an element of `pauliGroupSubgroup m`. -/
noncomputable def sigmaElem {m : ℕ} (j : Fin m) (ρ : PauliLabel) : pauliGroupSubgroup m :=
  mkPauliElem 0 (Function.update (fun _ ↦ .I) j ρ)

/-- Matrix coercion of `sigmaElem j ρ` is `sigmaOp j ρ`. -/
theorem sigmaElem_coe {m : ℕ} (j : Fin m) (ρ : PauliLabel) :
    pauliMat (sigmaElem j ρ) = sigmaOp j ρ := by
  rw [sigmaElem, mkPauliElem_coe, phaseScalar_zero, one_smul, pauliWord, sigmaOp, singleQubitOp]
  congr 1
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h, PauliLabel.toMatrix_I, pauliI]

/-- The symplectic vector of `sigmaElem j .X` is `(Pi.single j 1, 0)`. -/
theorem pauliToVec_sigmaElem_X {m : ℕ} (j : Fin m) :
    pauliToVec (sigmaElem j .X) = (Pi.single j 1, 0) := by
  ext k
  · by_cases h : k = j
    · subst h
      simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]
    · simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits,
        Function.update_of_ne h, Pi.single_eq_of_ne h]
  · by_cases h : k = j
    · subst h
      simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]
    · simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits,
        Function.update_of_ne h]

/-- The symplectic vector of `sigmaElem j .Z` is `(0, Pi.single j 1)`. -/
theorem pauliToVec_sigmaElem_Z {m : ℕ} (j : Fin m) :
    pauliToVec (sigmaElem j .Z) = (0, Pi.single j 1) := by
  ext k
  · by_cases h : k = j
    · subst h
      simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]
    · simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits,
        Function.update_of_ne h]
  · by_cases h : k = j
    · subst h
      simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]
    · simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits,
        Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- The symplectic vector of `sigmaElem j .Y` is `(Pi.single j 1, Pi.single j 1)`. -/
theorem pauliToVec_sigmaElem_Y {m : ℕ} (j : Fin m) :
    pauliToVec (sigmaElem j .Y) = (Pi.single j 1, Pi.single j 1) := by
  ext k
  · by_cases h : k = j
    · subst h
      simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]
    · simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits,
        Function.update_of_ne h, Pi.single_eq_of_ne h]
  · by_cases h : k = j
    · subst h
      simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits]
    · simp [pauliToVec, sigmaElem, wordToVec, pauliWordOf_mkPauliElem, PauliLabel.equivBits,
        Function.update_of_ne h, Pi.single_eq_of_ne h]

end Papers.arxiv_2102_01781
