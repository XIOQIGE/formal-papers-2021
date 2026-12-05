module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Trace

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Pauli Operators and Pauli Basis Expansion

This module formalizes the $n$-qubit Pauli operator set $\mathcal{P}_n$ and its matrix basis
expansion from Gheorghiu, Mosca, and Mukhopadhyay, *"T-count and T-depth of any multi-qubit
unitary"* (`arXiv:2110.10292`), Section 2.1 and Appendix A.1.

## Main definitions

* `Papers.arxiv_2110_10292.SinglePauli`: single-qubit Pauli label $I, X, Y, Z$.
* `Papers.arxiv_2110_10292.PauliLabel`: $n$-qubit Pauli labels `Fin n → SinglePauli`.
* `Papers.arxiv_2110_10292.pauliMat`, `Papers.arxiv_2110_10292.pauliGate`: the $n$-qubit
  Hermitian unitary Pauli matrix $\bigotimes_{k} Q_k$ on `Fin n → Bool`.
* `Papers.arxiv_2110_10292.pauliCoeff`: the Pauli-basis expansion coefficient
  $q_P = \mathrm{Tr}(Q P) / 2^n$.
* `Papers.arxiv_2110_10292.pauliSympInner`: binary symplectic inner product determining whether
  two $n$-qubit Paulis commute or anticommute.

## Main results

* `Papers.arxiv_2110_10292.pauliMat_isHermitian`, `Papers.arxiv_2110_10292.pauliMat_mul_self`,
  `Papers.arxiv_2110_10292.pauliMat_mul`, `Papers.arxiv_2110_10292.pauliMat_comm`:
  algebraic multiplication and commutation laws of $\mathcal{P}_n$.
* `Papers.arxiv_2110_10292.trace_pauliMat_mul`: Hilbert-Schmidt orthogonality of $\mathcal{P}_n$.
* `Papers.arxiv_2110_10292.matrix_eq_sum_pauliCoeff`,
  `Papers.arxiv_2110_10292.pauliCoeff_eq_of_eq_sum`,
  `Papers.arxiv_2110_10292.sum_norm_sq_pauliCoeff_eq_one`: Fact 2.2 / Fact A.2.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-- Single-qubit Pauli labels $\{I, X, Y, Z\}$ (`main.tex`, Appendix A.1). -/
inductive SinglePauli : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

namespace SinglePauli

/-- Canonical equivalence between `SinglePauli` and `ZMod 2 × ZMod 2`, mapping
`I ↦ (0, 0)`, `X ↦ (1, 0)`, `Z ↦ (0, 1)`, `Y ↦ (1, 1)`. -/
def equivSymp : SinglePauli ≃ ZMod 2 × ZMod 2 where
  toFun
    | I => (0, 0)
    | X => (1, 0)
    | Z => (0, 1)
    | Y => (1, 1)
  invFun
    | (0, 0) => I
    | (1, 0) => X
    | (0, 1) => Z
    | (1, 1) => Y
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

instance instFintype : Fintype SinglePauli :=
  Fintype.ofEquiv _ equivSymp.symm

/-- Cardinality of `SinglePauli` is `4`. -/
@[simp] theorem card_eq : Fintype.card SinglePauli = 4 := by
  decide

/-- Single-qubit Pauli matrix in `Matrix Bool Bool ℂ`, reusing `Cslib.Quantum.pauliX/Y/Z`. -/
noncomputable def toMatrix : SinglePauli → Matrix Bool Bool ℂ
  | I => 1
  | X => Cslib.Quantum.pauliX
  | Y => Cslib.Quantum.pauliY
  | Z => Cslib.Quantum.pauliZ

/-- Pauli label multiplication (ignoring phase), corresponding to addition in `ZMod 2 × ZMod 2`. -/
def mulLabel : SinglePauli → SinglePauli → SinglePauli
  | I, b => b
  | a, I => a
  | X, X => I
  | Y, Y => I
  | Z, Z => I
  | X, Y => Z
  | Y, X => Z
  | Y, Z => X
  | Z, Y => X
  | Z, X => Y
  | X, Z => Y

/-- Unit-modulus scalar phase in `toMatrix a * toMatrix b = mulPhase a b • toMatrix (mulLabel a b)`.
-/
noncomputable def mulPhase : SinglePauli → SinglePauli → ℂ
  | X, Y => Complex.I
  | Y, Z => Complex.I
  | Z, X => Complex.I
  | Y, X => -Complex.I
  | Z, Y => -Complex.I
  | X, Z => -Complex.I
  | _, _ => 1

/-- Binary symplectic pairing of two single-qubit Pauli labels (`1` iff they anticommute). -/
def sympInner (a b : SinglePauli) : ZMod 2 :=
  (equivSymp a).1 * (equivSymp b).2 + (equivSymp a).2 * (equivSymp b).1

@[simp] theorem toMatrix_I : toMatrix I = 1 := by rfl
@[simp] theorem toMatrix_X : toMatrix X = Cslib.Quantum.pauliX := by rfl
@[simp] theorem toMatrix_Y : toMatrix Y = Cslib.Quantum.pauliY := by rfl
@[simp] theorem toMatrix_Z : toMatrix Z = Cslib.Quantum.pauliZ := by rfl

@[simp] theorem equivSymp_I : equivSymp I = (0, 0) := by rfl
@[simp] theorem equivSymp_X : equivSymp X = (1, 0) := by rfl
@[simp] theorem equivSymp_Z : equivSymp Z = (0, 1) := by rfl
@[simp] theorem equivSymp_Y : equivSymp Y = (1, 1) := by rfl

@[simp] theorem equivSymp_symm_zero_zero : equivSymp.symm (0, 0) = I := by rfl
@[simp] theorem equivSymp_symm_one_zero : equivSymp.symm (1, 0) = X := by rfl
@[simp] theorem equivSymp_symm_zero_one : equivSymp.symm (0, 1) = Z := by rfl
@[simp] theorem equivSymp_symm_one_one : equivSymp.symm (1, 1) = Y := by rfl

@[simp] theorem mulPhase_I_left (a : SinglePauli) : mulPhase I a = 1 := by cases a <;> rfl
@[simp] theorem mulPhase_I_right (a : SinglePauli) : mulPhase a I = 1 := by cases a <;> rfl

@[simp] theorem sympInner_I_left (a : SinglePauli) : sympInner I a = 0 := by cases a <;> decide
@[simp] theorem sympInner_I_right (a : SinglePauli) : sympInner a I = 0 := by cases a <;> decide
@[simp] theorem sympInner_X_Z : sympInner X Z = 1 := by decide
@[simp] theorem sympInner_Z_X : sympInner Z X = 1 := by decide
@[simp] theorem sympInner_Z_Y : sympInner Z Y = 1 := by decide
@[simp] theorem sympInner_Z_Z : sympInner Z Z = 0 := by decide

theorem sympInner_eq_pairing (a b : SinglePauli) :
    sympInner a b = (equivSymp a).1 * (equivSymp b).2 + (equivSymp a).2 * (equivSymp b).1 := by
  rfl

theorem equivSymp_mulLabel (a b : SinglePauli) :
    equivSymp (mulLabel a b) = equivSymp a + equivSymp b := by
  cases a <;> cases b <;> decide

theorem toMatrix_isHermitian (a : SinglePauli) : (toMatrix a).IsHermitian := by
  cases a
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

theorem toMatrix_mul_self (a : SinglePauli) : toMatrix a * toMatrix a = 1 := by
  cases a
  · simp [toMatrix]
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

theorem mulLabel_self (a : SinglePauli) : mulLabel a a = I := by
  cases a <;> rfl

theorem mulLabel_I_left (a : SinglePauli) : mulLabel I a = a := by
  cases a <;> rfl

theorem mulLabel_I_right (a : SinglePauli) : mulLabel a I = a := by
  cases a <;> rfl

theorem mulLabel_comm (a b : SinglePauli) : mulLabel a b = mulLabel b a := by
  cases a <;> cases b <;> rfl

theorem mulLabel_assoc (a b c : SinglePauli) :
    mulLabel (mulLabel a b) c = mulLabel a (mulLabel b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mulLabel_eq_I_iff (a b : SinglePauli) : mulLabel a b = I ↔ a = b := by
  cases a <;> cases b <;> decide

theorem norm_mulPhase (a b : SinglePauli) : ‖mulPhase a b‖ = 1 := by
  cases a <;> cases b <;> simp [mulPhase]

theorem mulPhase_self (a : SinglePauli) : mulPhase a a = 1 := by
  cases a <;> rfl

theorem toMatrix_mul (a b : SinglePauli) :
    toMatrix a * toMatrix b = mulPhase a b • toMatrix (mulLabel a b) := by
  cases a <;> cases b <;>
    · ext x y
      cases x <;> cases y <;>
        simp [toMatrix, mulPhase, mulLabel, Matrix.mul_apply,
          Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply]

theorem trace_toMatrix (a : SinglePauli) :
    (toMatrix a).trace = if a = I then 2 else 0 := by
  cases a <;>
    simp [toMatrix, Matrix.trace, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply]

theorem mulPhase_comm (a b : SinglePauli) :
    mulPhase a b = ((-1 : ℂ) ^ (sympInner a b).val) * mulPhase b a := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  cases a <;> cases b <;>
    simp [mulPhase, sympInner, equivSymp, h2, h0, h1]

theorem toMatrix_comm (a b : SinglePauli) :
    toMatrix a * toMatrix b = ((-1 : ℂ) ^ (sympInner a b).val) • (toMatrix b * toMatrix a) := by
  rw [toMatrix_mul, toMatrix_mul, mulLabel_comm a b, smul_smul, ← mulPhase_comm]

end SinglePauli

/-- $n$-qubit Pauli operator labels $\mathcal{P}_n$, representing
$Q_1 \otimes \dots \otimes Q_n$ with $Q_k \in \{I, X, Y, Z\}$ (`main.tex`, L831–834). -/
abbrev PauliLabel (n : ℕ) := Fin n → SinglePauli

/-- The identity $n$-qubit Pauli label $\mathbb{I} = I^{\otimes n}$. -/
def pauliId (n : ℕ) : PauliLabel n := fun _ ↦ SinglePauli.I

/-- Single-qubit Pauli placement: `a` on qubit `q` and `I` elsewhere. -/
def singlePauliOn {n : ℕ} (q : Fin n) (a : SinglePauli) : PauliLabel n :=
  Function.update (pauliId n) q a

/-- Pauli $X_{(q)}$ acting on qubit `q`. -/
def singleX {n : ℕ} (q : Fin n) : PauliLabel n := singlePauliOn q SinglePauli.X

/-- Pauli $Y_{(q)}$ acting on qubit `q`. -/
def singleY {n : ℕ} (q : Fin n) : PauliLabel n := singlePauliOn q SinglePauli.Y

/-- Pauli $Z_{(q)}$ acting on qubit `q`. -/
def singleZ {n : ℕ} (q : Fin n) : PauliLabel n := singlePauliOn q SinglePauli.Z

@[simp] theorem pauliId_apply {n : ℕ} (k : Fin n) : pauliId n k = SinglePauli.I := by rfl

@[simp] theorem singlePauliOn_self {n : ℕ} (q : Fin n) (a : SinglePauli) :
    singlePauliOn q a q = a := by
  exact Function.update_self q a (pauliId n)

@[simp] theorem singlePauliOn_ne {n : ℕ} {q k : Fin n} (h : k ≠ q) (a : SinglePauli) :
    singlePauliOn q a k = SinglePauli.I := by
  exact Function.update_of_ne h a (pauliId n)

@[simp] theorem singleX_self {n : ℕ} (q : Fin n) : singleX q q = SinglePauli.X :=
  singlePauliOn_self q SinglePauli.X

@[simp] theorem singleX_ne {n : ℕ} {q k : Fin n} (h : k ≠ q) : singleX q k = SinglePauli.I :=
  singlePauliOn_ne h SinglePauli.X

@[simp] theorem singleY_self {n : ℕ} (q : Fin n) : singleY q q = SinglePauli.Y :=
  singlePauliOn_self q SinglePauli.Y

@[simp] theorem singleY_ne {n : ℕ} {q k : Fin n} (h : k ≠ q) : singleY q k = SinglePauli.I :=
  singlePauliOn_ne h SinglePauli.Y

@[simp] theorem singleZ_self {n : ℕ} (q : Fin n) : singleZ q q = SinglePauli.Z :=
  singlePauliOn_self q SinglePauli.Z

@[simp] theorem singleZ_ne {n : ℕ} {q k : Fin n} (h : k ≠ q) : singleZ q k = SinglePauli.I :=
  singlePauliOn_ne h SinglePauli.Z

theorem singleZ_ne_pauliId {n : ℕ} (q : Fin n) : singleZ q ≠ pauliId n := by
  intro h
  have hq := congrFun h q
  simp [singleZ] at hq

theorem singleX_ne_pauliId {n : ℕ} (q : Fin n) : singleX q ≠ pauliId n := by
  intro h
  have hq := congrFun h q
  simp [singleX] at hq

theorem card_pauliLabel (n : ℕ) : Fintype.card (PauliLabel n) = 4 ^ n := by
  simp [PauliLabel]

/-- Coordinatewise Pauli label multiplication (ignoring phases). -/
def pauliMul {n : ℕ} (p q : PauliLabel n) : PauliLabel n :=
  fun k ↦ SinglePauli.mulLabel (p k) (q k)

/-- Unit-modulus phase factor in
`pauliMat p * pauliMat q = pauliMulPhase p q • pauliMat (pauliMul p q)`. -/
noncomputable def pauliMulPhase {n : ℕ} (p q : PauliLabel n) : ℂ :=
  ∏ k : Fin n, SinglePauli.mulPhase (p k) (q k)

/-- Binary symplectic vector `(x, z) ∈ (Fin n → ZMod 2 × ZMod 2)` of an $n$-qubit Pauli label. -/
def pauliSympVec {n : ℕ} (p : PauliLabel n) : Fin n → ZMod 2 × ZMod 2 :=
  fun k ↦ SinglePauli.equivSymp (p k)

/-- Binary symplectic inner product on $n$-qubit Pauli labels. -/
def pauliSympInner {n : ℕ} (p q : PauliLabel n) : ZMod 2 :=
  ∑ k : Fin n, SinglePauli.sympInner (p k) (q k)

theorem pauliMul_apply {n : ℕ} (p q : PauliLabel n) (k : Fin n) :
    pauliMul p q k = SinglePauli.mulLabel (p k) (q k) := by rfl

theorem pauliSympInner_eq_sum {n : ℕ} (p q : PauliLabel n) :
    pauliSympInner p q = ∑ k : Fin n, SinglePauli.sympInner (p k) (q k) := by rfl

theorem pauliMulPhase_eq_prod {n : ℕ} (p q : PauliLabel n) :
    pauliMulPhase p q = ∏ k : Fin n, SinglePauli.mulPhase (p k) (q k) := by rfl

theorem pauliSympVec_apply {n : ℕ} (p : PauliLabel n) (k : Fin n) :
    pauliSympVec p k = SinglePauli.equivSymp (p k) := by rfl

theorem pauliSympInner_singleZ_eq {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    pauliSympInner (singleZ q) p = SinglePauli.sympInner SinglePauli.Z (p q) := by
  rw [pauliSympInner, Finset.sum_eq_single q]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact (h (mem_univ q)).elim

theorem pauliSympInner_singleX_singleZ {n : ℕ} (q : Fin n) :
    pauliSympInner (singleX q) (singleZ q) = 1 := by
  rw [pauliSympInner, Finset.sum_eq_single q]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact (h (mem_univ q)).elim

theorem pauliSympInner_singleZ_singleX {n : ℕ} (q : Fin n) :
    pauliSympInner (singleZ q) (singleX q) = 1 := by
  rw [pauliSympInner_singleZ_eq, singleX_self, SinglePauli.sympInner_Z_X]

/-- Equivalence `PauliLabel n ≃ (Fin n → ZMod 2 × ZMod 2)`. -/
def pauliSympEquiv (n : ℕ) : PauliLabel n ≃ (Fin n → ZMod 2 × ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ SinglePauli.equivSymp

@[simp] theorem pauliSympEquiv_apply {n : ℕ} (p : PauliLabel n) :
    pauliSympEquiv n p = pauliSympVec p := by rfl

@[simp] theorem pauliMul_self {n : ℕ} (p : PauliLabel n) : pauliMul p p = pauliId n := by
  funext k; exact SinglePauli.mulLabel_self (p k)

@[simp] theorem pauliMul_id_left {n : ℕ} (p : PauliLabel n) : pauliMul (pauliId n) p = p := by
  funext k; exact SinglePauli.mulLabel_I_left (p k)

@[simp] theorem pauliMul_id_right {n : ℕ} (p : PauliLabel n) : pauliMul p (pauliId n) = p := by
  funext k; exact SinglePauli.mulLabel_I_right (p k)

theorem pauliMul_comm {n : ℕ} (p q : PauliLabel n) : pauliMul p q = pauliMul q p := by
  funext k; exact SinglePauli.mulLabel_comm (p k) (q k)

theorem pauliMul_assoc {n : ℕ} (p q r : PauliLabel n) :
    pauliMul (pauliMul p q) r = pauliMul p (pauliMul q r) := by
  funext k; exact SinglePauli.mulLabel_assoc (p k) (q k) (r k)

theorem pauliMul_eq_id_iff {n : ℕ} (p q : PauliLabel n) :
    pauliMul p q = pauliId n ↔ p = q := by
  simp only [funext_iff, pauliMul, pauliId_apply, SinglePauli.mulLabel_eq_I_iff]

theorem pauliSympVec_pauliMul {n : ℕ} (p q : PauliLabel n) :
    pauliSympVec (pauliMul p q) = pauliSympVec p + pauliSympVec q := by
  funext k
  exact SinglePauli.equivSymp_mulLabel (p k) (q k)

theorem norm_pauliMulPhase {n : ℕ} (p q : PauliLabel n) : ‖pauliMulPhase p q‖ = 1 := by
  simp [pauliMulPhase, SinglePauli.norm_mulPhase]

theorem pauliMulPhase_self {n : ℕ} (p : PauliLabel n) : pauliMulPhase p p = 1 := by
  simp [pauliMulPhase, SinglePauli.mulPhase_self]

/-- The $n$-qubit Pauli matrix $\bigotimes_{k=1}^n Q_k \in M_{2^n \times 2^n}(\mathbb{C})$
indexed by computational basis bit strings `Fin n → Bool`. -/
noncomputable def pauliMat {n : ℕ} (p : PauliLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ k : Fin n, SinglePauli.toMatrix (p k) (y k) (x k)

theorem pauliMat_apply {n : ℕ} (p : PauliLabel n) (y x : Fin n → Bool) :
    pauliMat p y x = ∏ k : Fin n, SinglePauli.toMatrix (p k) (y k) (x k) := by rfl

@[simp] theorem pauliMat_id (n : ℕ) : pauliMat (pauliId n) = 1 := by
  ext y x
  rw [pauliMat_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp [pauliId]
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ k) (by simp [pauliId, hk])

theorem pauliMat_isHermitian {n : ℕ} (p : PauliLabel n) : (pauliMat p).IsHermitian := by
  ext y x
  simp only [conjTranspose_apply, pauliMat_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h := congrFun₂ (SinglePauli.toMatrix_isHermitian (p k)).eq (y k) (x k)
  simpa [conjTranspose_apply] using h

@[simp] theorem conjTranspose_pauliMat {n : ℕ} (p : PauliLabel n) :
    (pauliMat p)ᴴ = pauliMat p :=
  (pauliMat_isHermitian p).eq

theorem pauliMat_mul {n : ℕ} (p q : PauliLabel n) :
    pauliMat p * pauliMat q = pauliMulPhase p q • pauliMat (pauliMul p q) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_apply, pauliMulPhase,
    ← Finset.prod_mul_distrib]
  have hcoord : ∀ z : Fin n → Bool,
      pauliMat p y z * pauliMat q z x =
        ∏ k : Fin n, SinglePauli.toMatrix (p k) (y k) (z k) *
          SinglePauli.toMatrix (q k) (z k) (x k) := fun z ↦ by
    rw [pauliMat_apply, pauliMat_apply, ← Finset.prod_mul_distrib]
  simp_rw [hcoord]
  rw [← Fintype.prod_sum (fun k b ↦
    SinglePauli.toMatrix (p k) (y k) b * SinglePauli.toMatrix (q k) b (x k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmul := congrFun₂ (SinglePauli.toMatrix_mul (p k) (q k)) (y k) (x k)
  simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMul] using hmul

@[simp] theorem pauliMat_mul_self {n : ℕ} (p : PauliLabel n) :
    pauliMat p * pauliMat p = 1 := by
  rw [pauliMat_mul, pauliMulPhase_self, pauliMul_self, one_smul, pauliMat_id]

theorem pauliMat_mem_unitaryGroup {n : ℕ} (p : PauliLabel n) :
    pauliMat p ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (pauliMat_isHermitian p).mem_unitaryGroup_of_mul_self (pauliMat_mul_self p)

/-- Bundled $n$-qubit Pauli operator in `Cslib.Quantum.Gate n = unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliGate {n : ℕ} (p : PauliLabel n) : Gate n :=
  ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩

@[simp] theorem coe_pauliGate {n : ℕ} (p : PauliLabel n) :
    (pauliGate p : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliMat p := by rfl

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h1, h2]

private lemma prod_neg_one_pow_zmod_two {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod_two_add, ih]

theorem pauliMat_comm {n : ℕ} (p q : PauliLabel n) :
    pauliMat p * pauliMat q =
      ((-1 : ℂ) ^ (pauliSympInner p q).val) • (pauliMat q * pauliMat p) := by
  rw [pauliMat_mul, pauliMat_mul, pauliMul_comm p q, smul_smul]
  congr 1
  rw [pauliMulPhase, pauliMulPhase, pauliSympInner, ← prod_neg_one_pow_zmod_two,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ SinglePauli.mulPhase_comm (p k) (q k)

theorem pauliMat_conj_pauliMat {n : ℕ} (p q : PauliLabel n) :
    pauliMat p * pauliMat q * pauliMat p =
      ((-1 : ℂ) ^ (pauliSympInner p q).val) • pauliMat q := by
  rw [pauliMat_comm p q, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]

theorem trace_pauliMat {n : ℕ} (p : PauliLabel n) :
    (pauliMat p).trace = if p = pauliId n then (2 ^ n : ℂ) else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pauliMat_apply]
  rw [← Fintype.prod_sum (fun k b ↦ SinglePauli.toMatrix (p k) b b)]
  have htr : ∀ k : Fin n,
      (∑ b : Bool, SinglePauli.toMatrix (p k) b b) = if p k = SinglePauli.I then 2 else 0 :=
    fun k ↦ by simpa [Matrix.trace] using SinglePauli.trace_toMatrix (p k)
  simp_rw [htr]
  by_cases hp : p = pauliId n
  · subst hp
    simp [pauliId]
  · simp only [hp, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
    exact Finset.prod_eq_zero (mem_univ k) (by simp [pauliId] at hk; simp [hk])

theorem trace_pauliMat_mul {n : ℕ} (p q : PauliLabel n) :
    (pauliMat p * pauliMat q).trace = if p = q then (2 ^ n : ℂ) else 0 := by
  rw [pauliMat_mul, trace_smul, trace_pauliMat, smul_eq_mul]
  by_cases h : p = q
  · subst h
    simp [pauliMulPhase_self]
  · have hne : pauliMul p q ≠ pauliId n := by
      rwa [ne_eq, pauliMul_eq_id_iff]
    simp [h, hne]

/-- Wire embedding of a single qubit `q : Fin n` into an `n`-qubit register. -/
def wire1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩

@[simp] theorem wire1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : wire1 q i = q := by rfl

/-- Placing `Cslib.Quantum.Gate.pauliZ` on qubit `q` gives `pauliMat (singleZ q)`. -/
theorem place_pauliZ_eq_pauliMat {n : ℕ} (q : Fin n) :
    (place (wire1 q) Gate.pauliZ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      pauliMat (singleZ q) := by
  ext y x
  rw [place_apply, pauliMat_apply]
  split_ifs with hoff
  · rw [Gate.pauliZ_apply, Finset.prod_eq_single q]
    · simp [singleZ, Cslib.Quantum.pauliZ_apply]
    · intro k _ hkq
      have hyx : y k = x k := hoff k (fun ⟨_, hi⟩ ↦ hkq hi.symm)
      simp [singleZ, singlePauliOn_ne hkq, hyx]
    · intro hq; exact (hq (mem_univ q)).elim
  · push Not at hoff
    obtain ⟨j, hj, hyx⟩ := hoff
    have hjq : j ≠ q := fun h ↦ hj 0 h.symm
    symm
    exact Finset.prod_eq_zero (mem_univ j) (by simp [singleZ, singlePauliOn_ne hjq, hyx])

/-- Placing `Cslib.Quantum.Gate.not` on qubit `q` gives `pauliMat (singleX q)`. -/
theorem place_not_eq_pauliMat {n : ℕ} (q : Fin n) :
    (place (wire1 q) Gate.not : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      pauliMat (singleX q) := by
  ext y x
  rw [place_apply, pauliMat_apply]
  split_ifs with hoff
  · rw [Gate.not_apply]
    have hiff : (y ∘ wire1 q = fun _ ↦ !(x ∘ wire1 q) 0) ↔ y q = !x q :=
      ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ funext fun _ ↦ by simpa using h⟩
    rw [if_congr hiff rfl rfl, Finset.prod_eq_single q]
    · simp [singleX, Cslib.Quantum.pauliX_apply]
    · intro k _ hkq
      have hyx : y k = x k := hoff k (fun ⟨_, hi⟩ ↦ hkq hi.symm)
      simp [singleX, singlePauliOn_ne hkq, hyx]
    · intro hq; exact (hq (mem_univ q)).elim
  · push Not at hoff
    obtain ⟨j, hj, hyx⟩ := hoff
    have hjq : j ≠ q := fun h ↦ hj 0 h.symm
    symm
    exact Finset.prod_eq_zero (mem_univ j) (by simp [singleX, singlePauliOn_ne hjq, hyx])

/-! ### Pauli basis expansion (Fact 2.2 / Fact A.2) -/

/-- The Pauli-basis expansion coefficient $q_P = \mathrm{Tr}(Q P) / 2^n$ of a matrix $Q$
(`main.tex`, Fact 2.2 / Fact A.2). -/
noncomputable def pauliCoeff {n : ℕ} (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : PauliLabel n) : ℂ :=
  (Q * pauliMat p).trace / (2 ^ n : ℂ)

theorem pauliCoeff_eq_trace_div {n : ℕ} (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : PauliLabel n) :
    pauliCoeff Q p = (Q * pauliMat p).trace / (2 ^ n : ℂ) := by rfl

private lemma two_pow_ne_zero (n : ℕ) : ((2 : ℂ) ^ n) ≠ 0 :=
  pow_ne_zero n (by norm_num)

/-- Fact 2.2 / Fact A.2 (Part 1, `fact:trCoeff`, `app:fact:trCoeff`): if
$Q = \sum_{P \in \mathcal{P}_n} q_P P$, then $q_P = \mathrm{Tr}(Q P) / 2^n$. -/
theorem pauliCoeff_eq_of_eq_sum {n : ℕ} {Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {q : PauliLabel n → ℂ} (hQ : Q = ∑ p : PauliLabel n, q p • pauliMat p)
    (p : PauliLabel n) : q p = pauliCoeff Q p := by
  rw [pauliCoeff, hQ, Finset.sum_mul, trace_sum]
  have hterm : ∀ r : PauliLabel n,
      ((q r • pauliMat r) * pauliMat p).trace = if r = p then q r * (2 ^ n : ℂ) else 0 :=
    fun r ↦ by
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_pauliMat_mul]
      split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' univ p]
  simp only [mem_univ, ↓reduceIte]
  exact (mul_div_cancel_right₀ (q p) (two_pow_ne_zero n)).symm

/-- Completeness of the single-qubit Pauli basis on `Matrix Bool Bool ℂ`. -/
private lemma single_pauli_completeness (a b c d : Bool) :
    (∑ s : SinglePauli, SinglePauli.toMatrix s a b * SinglePauli.toMatrix s c d) =
      if a = d ∧ b = c then 2 else 0 := by
  have huniv : (univ : Finset SinglePauli) =
      {SinglePauli.I, SinglePauli.X, SinglePauli.Y, SinglePauli.Z} := by decide
  rw [huniv]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [SinglePauli.toMatrix, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
      Cslib.Quantum.pauliZ_apply] <;> ring

/-- Every $2^n \times 2^n$ complex matrix equals its Pauli-basis expansion
$Q = \sum_{P \in \mathcal{P}_n} \frac{\mathrm{Tr}(Q P)}{2^n} P$. -/
theorem matrix_eq_sum_pauliCoeff {n : ℕ} (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Q = ∑ p : PauliLabel n, pauliCoeff Q p • pauliMat p := by
  ext y x
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliCoeff, div_mul_eq_mul_div, ← Finset.sum_div]
  have hnum :
      (∑ p : PauliLabel n, (Q * pauliMat p).trace * pauliMat p y x) = (2 ^ n : ℂ) * Q y x := by
    have hstep1 :
        (∑ p : PauliLabel n, (Q * pauliMat p).trace * pauliMat p y x) =
          ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
            Q u v * (∑ p : PauliLabel n, pauliMat p v u * pauliMat p y x) := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _
    rw [hstep1]
    have hinner : ∀ u v : Fin n → Bool,
        (∑ p : PauliLabel n, pauliMat p v u * pauliMat p y x) =
          if v = x ∧ u = y then (2 ^ n : ℂ) else 0 := fun u v ↦ by
      simp_rw [pauliMat_apply, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun k s ↦
        SinglePauli.toMatrix s (v k) (u k) * SinglePauli.toMatrix s (y k) (x k))]
      simp_rw [single_pauli_completeness]
      by_cases h : v = x ∧ u = y
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ k : Fin n, ¬(v k = x k ∧ u k = y k) := by
          by_contra hall
          push Not at hall
          exact h ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
        obtain ⟨k, hk⟩ := hex
        exact Finset.prod_eq_zero (mem_univ k) (by simp [hk])
    simp_rw [hinner]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro v _ hvx; simp [hvx]
      · intro hx; exact (hx (mem_univ x)).elim
    · intro u _ huy
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [huy]
    · intro hy; exact (hy (mem_univ y)).elim
  rw [hnum, mul_div_cancel_left₀ _ (two_pow_ne_zero n)]

/-- `pauliMat` is injective on `PauliLabel n`. -/
theorem pauliMat_injective {n : ℕ} : Function.Injective (pauliMat (n := n)) := by
  intro p q h
  have htr : (pauliMat p * pauliMat q).trace = (pauliMat p * pauliMat p).trace := by rw [h]
  rw [trace_pauliMat_mul, trace_pauliMat_mul] at htr
  simp only [↓reduceIte] at htr
  by_contra hne
  simp only [hne, ↓reduceIte] at htr
  exact two_pow_ne_zero n htr.symm

/-- Normalized Hilbert-Schmidt inner product in the Pauli basis:
`Tr(Aᴴ B) / 2^n = ∑ P, conj(a_P) * b_P`. -/
theorem trace_conjTranspose_mul_div_eq_sum_pauliCoeff {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (Aᴴ * B).trace / (2 ^ n : ℂ) =
      ∑ p : PauliLabel n, star (pauliCoeff A p) * pauliCoeff B p := by
  have hA : Aᴴ = ∑ p : PauliLabel n, star (pauliCoeff A p) • pauliMat p := by
    conv_lhs => rw [matrix_eq_sum_pauliCoeff A]
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [conjTranspose_smul, conjTranspose_pauliMat]
  conv_lhs => rw [hA, matrix_eq_sum_pauliCoeff B]
  rw [Finset.sum_mul, trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, trace_sum, Finset.sum_div]
  have hterm : ∀ q : PauliLabel n,
      ((star (pauliCoeff A p) • pauliMat p) * (pauliCoeff B q • pauliMat q)).trace / (2 ^ n : ℂ) =
        if q = p then star (pauliCoeff A p) * pauliCoeff B q else 0 := fun q ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, trace_pauliMat_mul]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      exact mul_div_cancel_right₀ _ (two_pow_ne_zero n)
    · have hpq : p ≠ q := Ne.symm hqp
      simp [hqp, hpq]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' univ p]
  simp

/-- Normalized squared Frobenius norm in the Pauli basis:
`∑ P, ‖pauliCoeff A P‖ ^ 2 = (Tr(Aᴴ A) / 2^n).re`. -/
theorem sum_norm_sq_pauliCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((∑ p : PauliLabel n, ‖pauliCoeff A p‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace / (2 ^ n : ℂ) := by
  rw [trace_conjTranspose_mul_div_eq_sum_pauliCoeff, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Fact 2.2 / Fact A.2 (Part 2, `fact:trCoeff`, `app:fact:trCoeff`): if $Q \in \mathcal{U}_n$ is
unitary, then $\sum_{P \in \mathcal{P}_n} |q_P|^2 = 1$. -/
theorem sum_norm_sq_pauliCoeff_eq_one {n : ℕ} (Q : Gate n) :
    ∑ p : PauliLabel n, ‖pauliCoeff (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) p‖ ^ 2 = 1 := by
  have hC := sum_norm_sq_pauliCoeff (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  have hU : (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * Q = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Q.2
  rw [hU, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hC
  have hcast : ((2 ^ n : ℕ) : ℂ) = (2 ^ n : ℂ) := by norm_cast
  rw [hcast, div_self (two_pow_ne_zero n)] at hC
  exact_mod_cast hC

/-- Every Pauli coefficient of a unitary matrix satisfies `‖pauliCoeff Q p‖ ≤ 1`. -/
theorem norm_pauliCoeff_le_one {n : ℕ} (Q : Gate n) (p : PauliLabel n) :
    ‖pauliCoeff (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) p‖ ≤ 1 := by
  let f : PauliLabel n → ℝ :=
    fun q ↦ ‖pauliCoeff (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) q‖ ^ 2
  have hle : f p ≤ ∑ q : PauliLabel n, f q :=
    Finset.single_le_sum (f := f) (fun q _ ↦ sq_nonneg _) (mem_univ p)
  have hsq : ‖pauliCoeff (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) p‖ ^ 2 ≤ 1 :=
    hle.trans_eq (sum_norm_sq_pauliCoeff_eq_one Q)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsqrt

/-- Pauli coefficients of `Aᴴ` are complex conjugates of the Pauli coefficients of `A`. -/
theorem pauliCoeff_conjTranspose {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : PauliLabel n) :
    pauliCoeff Aᴴ p = star (pauliCoeff A p) := by
  rw [pauliCoeff, pauliCoeff]
  have htr : (Aᴴ * pauliMat p).trace = star ((A * pauliMat p).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_pauliMat,
      Matrix.trace_mul_comm]
  rw [htr, star_div₀]
  congr 1
  simp

/-- Pauli coefficients of `c • A` scale by `c`. -/
theorem pauliCoeff_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : PauliLabel n) :
    pauliCoeff (c • A) p = c * pauliCoeff A p := by
  rw [pauliCoeff, pauliCoeff, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]

/-- Pauli coefficients are additive. -/
theorem pauliCoeff_add {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : PauliLabel n) :
    pauliCoeff (A + B) p = pauliCoeff A p + pauliCoeff B p := by
  rw [pauliCoeff, pauliCoeff, pauliCoeff, Matrix.add_mul, trace_add, add_div]

/-- Pauli coefficients of `pauliMat q` are Kronecker deltas. -/
theorem pauliCoeff_pauliMat {n : ℕ} (q p : PauliLabel n) :
    pauliCoeff (pauliMat q) p = if q = p then 1 else 0 := by
  rw [pauliCoeff, trace_pauliMat_mul]
  split_ifs with h
  · exact div_self (two_pow_ne_zero n)
  · exact zero_div _

/-- Pauli coefficient at `pauliId n` equals `Tr(A) / 2^n`. -/
theorem pauliCoeff_id {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliCoeff A (pauliId n) = A.trace / (2 ^ n : ℂ) := by
  rw [pauliCoeff, pauliMat_id, Matrix.mul_one]

/-- Cauchy-Schwarz inequality in the normalized Hilbert-Schmidt inner product:
`‖Tr(Aᴴ B) / 2^n‖ ≤ √(∑ |a_P|²) · √(∑ |b_P|²)`. -/
theorem norm_trace_conjTranspose_mul_div_le {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖(Aᴴ * B).trace / (2 ^ n : ℂ)‖ ≤
      Real.sqrt (∑ p : PauliLabel n, ‖pauliCoeff A p‖ ^ 2) *
        Real.sqrt (∑ p : PauliLabel n, ‖pauliCoeff B p‖ ^ 2) := by
  rw [trace_conjTranspose_mul_div_eq_sum_pauliCoeff]
  calc ‖∑ p : PauliLabel n, star (pauliCoeff A p) * pauliCoeff B p‖
      ≤ ∑ p : PauliLabel n, ‖star (pauliCoeff A p) * pauliCoeff B p‖ := norm_sum_le _ _
    _ = ∑ p : PauliLabel n, ‖pauliCoeff A p‖ * ‖pauliCoeff B p‖ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : PauliLabel n, ‖pauliCoeff A p‖ ^ 2) *
          Real.sqrt (∑ p : PauliLabel n, ‖pauliCoeff B p‖ ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (PauliLabel n))
          (fun p ↦ ‖pauliCoeff A p‖) (fun p ↦ ‖pauliCoeff B p‖)
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hcs

end Papers.arxiv_2110_10292
