module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Pauli Strings, Commutation Theorem, and Matrix Exponentials

This module formalizes single-qubit Pauli operators (`SinglePauli`), `N`-qubit tensor-product
Pauli strings (`PauliString N`, `pauliStringMatrix`), the Pauli string commutation theorem from
Section II.D of `arXiv:2111.02589` (`main.tex:236-255`), and closed-form matrix exponential
identities for involutive and `SU(2)`-like generators.

## Main definitions

* `Papers.arxiv_2111_02589.SinglePauli`: the four single-qubit Pauli labels `I`, `X`, `Y`, `Z`.
* `Papers.arxiv_2111_02589.pauliY`: the single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]]`.
* `Papers.arxiv_2111_02589.singlePauliMatrix`: matrix realization on `Bool → Bool → ℂ`, reusing
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2111_02589.PauliString`, `Papers.arxiv_2111_02589.pauliStringMatrix`:
  `N`-qubit Pauli strings and their `2^N × 2^N` tensor-product matrices.

## Main results

* `Papers.arxiv_2111_02589.pauliString_commute_iff_even_anticomm`: two `N`-qubit Pauli strings
  commute if and only if they anticommute on an even number of qubit indices
  (`main.tex:236-242`).
* `Papers.arxiv_2111_02589.exp_smul_of_cube_eq_neg`: closed-form exponential for any matrix `G`
  satisfying `G ^ 3 = -G`.
* `Papers.arxiv_2111_02589.exp_i_smul_of_sq_eq_one`: Euler formula for any involutive matrix
  `P ^ 2 = 1`.
* `Papers.arxiv_2111_02589.exp_mem_unitaryGroup_of_skewHermitian`: the exponential of a
  skew-Hermitian matrix lies in `Matrix.unitaryGroup`.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex
open scoped BigOperators

/-! ### Single-qubit Pauli operators -/

/-- The four single-qubit Pauli operator labels `I`, `X`, `Y`, `Z`. -/
inductive SinglePauli : Type
  /-- The identity operator `I`. -/
  | I
  /-- The Pauli-`X` operator. -/
  | X
  /-- The Pauli-`Y` operator. -/
  | Y
  /-- The Pauli-`Z` operator. -/
  | Z
  deriving DecidableEq, Repr

instance instFintypeSinglePauli : Fintype SinglePauli where
  elems := {.I, .X, .Y, .Z}
  complete a := by cases a <;> simp

/-- The single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]] = -i Z X`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  (-Complex.I) • (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)

/-- Explicit entry formula for `pauliY`. -/
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  cases b <;> cases c <;>
    simp [pauliY, Matrix.mul_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : Matrix.IsHermitian pauliY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

/-- `pauliY` squares to the identity matrix. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq,
    pauliY_mul_self]

/-- `X * Y = i Z`. -/
theorem pauliX_mul_pauliY :
    Cslib.Quantum.pauliX * pauliY = Complex.I • Cslib.Quantum.pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- `Y * X = -i Z`. -/
theorem pauliY_mul_pauliX :
    pauliY * Cslib.Quantum.pauliX = (-Complex.I) • Cslib.Quantum.pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- `Y * Z = i X`. -/
theorem pauliY_mul_pauliZ :
    pauliY * Cslib.Quantum.pauliZ = Complex.I • Cslib.Quantum.pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- `Z * Y = -i X`. -/
theorem pauliZ_mul_pauliY :
    Cslib.Quantum.pauliZ * pauliY = (-Complex.I) • Cslib.Quantum.pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- `Z * X = i Y`. -/
theorem pauliZ_mul_pauliX_eq_I_smul_pauliY :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX = Complex.I • pauliY := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- `X * Z = -i Y`. -/
theorem pauliX_mul_pauliZ_eq_neg_I_smul_pauliY :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ = (-Complex.I) • pauliY := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]

/-- Matrix realization of a `SinglePauli` operator on `Bool`. -/
noncomputable def singlePauliMatrix : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp] theorem singlePauliMatrix_I : singlePauliMatrix .I = 1 := by rfl
@[simp] theorem singlePauliMatrix_X : singlePauliMatrix .X = Cslib.Quantum.pauliX := by rfl
@[simp] theorem singlePauliMatrix_Y : singlePauliMatrix .Y = pauliY := by rfl
@[simp] theorem singlePauliMatrix_Z : singlePauliMatrix .Z = Cslib.Quantum.pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem singlePauliMatrix_isHermitian (a : SinglePauli) :
    Matrix.IsHermitian (singlePauliMatrix a) := by
  cases a
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to `1`. -/
@[simp] theorem singlePauliMatrix_mul_self (a : SinglePauli) :
    singlePauliMatrix a * singlePauliMatrix a = 1 := by
  cases a
  · exact mul_one 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem singlePauliMatrix_mem_unitaryGroup (a : SinglePauli) :
    singlePauliMatrix a ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (singlePauliMatrix_isHermitian a).eq, singlePauliMatrix_mul_self]

/-- Boolean indicator for whether two single-qubit Pauli operators anticommute. -/
@[expose] def singlePauliAnticomm (a b : SinglePauli) : Bool :=
  match a, b with
  | .I, _ => false
  | _, .I => false
  | .X, .X => false
  | .Y, .Y => false
  | .Z, .Z => false
  | _, _ => true

@[simp] theorem singlePauliAnticomm_self (a : SinglePauli) :
    singlePauliAnticomm a a = false := by
  cases a <;> rfl

@[simp] theorem singlePauliAnticomm_I_left (a : SinglePauli) :
    singlePauliAnticomm .I a = false := by
  cases a <;> rfl

@[simp] theorem singlePauliAnticomm_I_right (a : SinglePauli) :
    singlePauliAnticomm a .I = false := by
  cases a <;> rfl

@[simp] theorem singlePauliAnticomm_X_Y : singlePauliAnticomm .X .Y = true := by rfl
@[simp] theorem singlePauliAnticomm_Y_X : singlePauliAnticomm .Y .X = true := by rfl
@[simp] theorem singlePauliAnticomm_X_Z : singlePauliAnticomm .X .Z = true := by rfl
@[simp] theorem singlePauliAnticomm_Z_X : singlePauliAnticomm .Z .X = true := by rfl
@[simp] theorem singlePauliAnticomm_Y_Z : singlePauliAnticomm .Y .Z = true := by rfl
@[simp] theorem singlePauliAnticomm_Z_Y : singlePauliAnticomm .Z .Y = true := by rfl

/-- Single-qubit Pauli matrices either commute or anticommute according to `singlePauliAnticomm`. -/
theorem singlePauliMatrix_mul_swap (a b : SinglePauli) :
    singlePauliMatrix a * singlePauliMatrix b =
      (if singlePauliAnticomm a b then (-1 : ℂ) else 1) •
        (singlePauliMatrix b * singlePauliMatrix a) := by
  cases a <;> cases b <;>
    simp [singlePauliAnticomm, singlePauliMatrix, pauliX_mul_pauliY, pauliY_mul_pauliX,
      pauliY_mul_pauliZ, pauliZ_mul_pauliY, pauliZ_mul_pauliX_eq_I_smul_pauliY,
      pauliX_mul_pauliZ_eq_neg_I_smul_pauliY]

/-- Two single-qubit Pauli matrices anticommute iff `singlePauliAnticomm a b = true`. -/
theorem singlePauliMatrix_anticomm_iff (a b : SinglePauli) :
    singlePauliMatrix a * singlePauliMatrix b = -(singlePauliMatrix b * singlePauliMatrix a) ↔
      singlePauliAnticomm a b = true := by
  have hswap := singlePauliMatrix_mul_swap a b
  have hne : singlePauliMatrix b * singlePauliMatrix a ≠ 0 := by
    intro h0
    have hmul := congrArg (fun M ↦ singlePauliMatrix b * M * singlePauliMatrix a) h0
    simp only [mul_zero, zero_mul, Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc (singlePauliMatrix b), singlePauliMatrix_mul_self, one_mul,
      singlePauliMatrix_mul_self] at hmul
    have h10 : (1 : Matrix Bool Bool ℂ) false false = 0 := congrFun (congrFun hmul false) false
    simp at h10
  cases h : singlePauliAnticomm a b
  · simp only [h, Bool.false_eq_true, ↓reduceIte, one_smul] at hswap
    simp only [Bool.false_eq_true, iff_false]
    intro hneg
    have hsum : (2 : ℂ) • (singlePauliMatrix b * singlePauliMatrix a) = 0 := by
      have h1 : singlePauliMatrix b * singlePauliMatrix a =
          -(singlePauliMatrix b * singlePauliMatrix a) := hswap.symm.trans hneg
      calc (2 : ℂ) • (singlePauliMatrix b * singlePauliMatrix a)
          = singlePauliMatrix b * singlePauliMatrix a +
              singlePauliMatrix b * singlePauliMatrix a := two_smul ℂ _
        _ = singlePauliMatrix b * singlePauliMatrix a +
              -(singlePauliMatrix b * singlePauliMatrix a) := by nth_rw 2 [h1]
        _ = 0 := add_neg_cancel _
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact hne ((smul_eq_zero.mp hsum).resolve_left h2)
  · simp only [h, ↓reduceIte, neg_smul, one_smul] at hswap
    simp [hswap]

/-- Two single-qubit Pauli matrices commute iff `singlePauliAnticomm a b = false`. -/
theorem singlePauliMatrix_commute_iff (a b : SinglePauli) :
    Commute (singlePauliMatrix a) (singlePauliMatrix b) ↔ singlePauliAnticomm a b = false := by
  rw [commute_iff_eq]
  have hswap := singlePauliMatrix_mul_swap a b
  have hne : singlePauliMatrix b * singlePauliMatrix a ≠ 0 := by
    intro h0
    have hmul := congrArg (fun M ↦ singlePauliMatrix b * M * singlePauliMatrix a) h0
    simp only [mul_zero, zero_mul, Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc (singlePauliMatrix b), singlePauliMatrix_mul_self, one_mul,
      singlePauliMatrix_mul_self] at hmul
    have h10 : (1 : Matrix Bool Bool ℂ) false false = 0 := congrFun (congrFun hmul false) false
    simp at h10
  cases h : singlePauliAnticomm a b
  · simp only [h, Bool.false_eq_true, ↓reduceIte, one_smul] at hswap
    simp [hswap]
  · simp only [h, ↓reduceIte, neg_smul, one_smul] at hswap
    simp only [Bool.true_eq_false, iff_false]
    intro heq
    have h1 : singlePauliMatrix b * singlePauliMatrix a =
        -(singlePauliMatrix b * singlePauliMatrix a) := heq.symm.trans hswap
    have hsum : (2 : ℂ) • (singlePauliMatrix b * singlePauliMatrix a) = 0 := by
      calc (2 : ℂ) • (singlePauliMatrix b * singlePauliMatrix a)
          = singlePauliMatrix b * singlePauliMatrix a +
              singlePauliMatrix b * singlePauliMatrix a := two_smul ℂ _
        _ = singlePauliMatrix b * singlePauliMatrix a +
              -(singlePauliMatrix b * singlePauliMatrix a) := by nth_rw 2 [h1]
        _ = 0 := add_neg_cancel _
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact hne ((smul_eq_zero.mp hsum).resolve_left h2)

/-! ### Multi-qubit Pauli strings and commutation theorem -/

/-- An `N`-qubit Pauli string `P = ⨂_{i : Fin N} P_i` with `P_i ∈ {I, X, Y, Z}`. -/
abbrev PauliString (N : ℕ) := Fin N → SinglePauli

/-- The `2^N × 2^N` tensor-product matrix of an `N`-qubit Pauli string. -/
noncomputable def pauliStringMatrix {N : ℕ} (P : PauliString N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ i : Fin N, singlePauliMatrix (P i) (y i) (x i)

/-- Matrix entry of `pauliStringMatrix P`. -/
theorem pauliStringMatrix_apply {N : ℕ} (P : PauliString N) (y x : Fin N → Bool) :
    pauliStringMatrix P y x = ∏ i : Fin N, singlePauliMatrix (P i) (y i) (x i) := by
  rfl

/-- The all-identity Pauli string acts as the identity matrix. -/
@[simp] theorem pauliStringMatrix_const_I (N : ℕ) :
    pauliStringMatrix (fun _ : Fin N ↦ SinglePauli.I) = 1 := by
  ext y x
  rw [pauliStringMatrix_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin N, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hyx (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Product of two Pauli string matrices factors entrywise across qubits. -/
theorem pauliStringMatrix_mul_apply {N : ℕ} (A B : PauliString N) (y x : Fin N → Bool) :
    (pauliStringMatrix A * pauliStringMatrix B) y x =
      ∏ i : Fin N, (singlePauliMatrix (A i) * singlePauliMatrix (B i)) (y i) (x i) := by
  rw [Matrix.mul_apply]
  simp_rw [pauliStringMatrix_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun i b ↦ singlePauliMatrix (A i) (y i) b * singlePauliMatrix (B i) b (x i))]
  rfl

/-- Every Pauli string matrix is Hermitian. -/
theorem pauliStringMatrix_isHermitian {N : ℕ} (P : PauliString N) :
    Matrix.IsHermitian (pauliStringMatrix P) := by
  ext y x
  rw [Matrix.conjTranspose_apply, pauliStringMatrix_apply, pauliStringMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congrFun (congrFun (singlePauliMatrix_isHermitian (P i)).eq (y i)) (x i)
  simpa only [Matrix.conjTranspose_apply] using h

/-- Every Pauli string matrix squares to the identity matrix. -/
@[simp] theorem pauliStringMatrix_mul_self {N : ℕ} (P : PauliString N) :
    pauliStringMatrix P * pauliStringMatrix P = 1 := by
  ext y x
  rw [pauliStringMatrix_mul_apply]
  simp_rw [singlePauliMatrix_mul_self]
  exact congrFun (congrFun (pauliStringMatrix_const_I N) y) x

/-- Every Pauli string matrix is unitary. -/
theorem pauliStringMatrix_mem_unitaryGroup {N : ℕ} (P : PauliString N) :
    pauliStringMatrix P ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (pauliStringMatrix_isHermitian P).eq, pauliStringMatrix_mul_self]

/-- The finite set of qubit indices where two Pauli strings anticommute. -/
@[expose] def anticommIndices {N : ℕ} (A B : PauliString N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ singlePauliAnticomm (A i) (B i) = true

/-- Membership characterization for `anticommIndices`. -/
@[simp] theorem mem_anticommIndices {N : ℕ} (A B : PauliString N) (i : Fin N) :
    i ∈ anticommIndices A B ↔ singlePauliAnticomm (A i) (B i) = true := by
  simp [anticommIndices]

/-- Swapping two Pauli string matrices multiplies by `(-1) ^ (anticommIndices A B).card`. -/
theorem pauliStringMatrix_mul_swap {N : ℕ} (A B : PauliString N) :
    pauliStringMatrix A * pauliStringMatrix B =
      ((-1 : ℂ) ^ (anticommIndices A B).card) • (pauliStringMatrix B * pauliStringMatrix A) := by
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, pauliStringMatrix_mul_apply, pauliStringMatrix_mul_apply]
  have hterm : ∀ i : Fin N,
      (singlePauliMatrix (A i) * singlePauliMatrix (B i)) (y i) (x i) =
        (if singlePauliAnticomm (A i) (B i) then (-1 : ℂ) else 1) *
          (singlePauliMatrix (B i) * singlePauliMatrix (A i)) (y i) (x i) := fun i ↦ by
    rw [singlePauliMatrix_mul_swap (A i) (B i), Matrix.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- **Theorem (Section II.D, `main.tex:236-242`)**: Two `N`-qubit Pauli strings commute if and only
if their single-qubit factors anticommute on an even number of qubit indices. -/
theorem pauliString_commute_iff_even_anticomm {N : ℕ} (A B : PauliString N) :
    Commute (pauliStringMatrix A) (pauliStringMatrix B) ↔ Even (anticommIndices A B).card := by
  rw [commute_iff_eq, pauliStringMatrix_mul_swap A B]
  have hne : pauliStringMatrix B * pauliStringMatrix A ≠ 0 := by
    intro h0
    have hmul := congrArg (fun M ↦ pauliStringMatrix B * M * pauliStringMatrix A) h0
    simp only [mul_zero, zero_mul, Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc (pauliStringMatrix B), pauliStringMatrix_mul_self, one_mul,
      pauliStringMatrix_mul_self] at hmul
    have h10 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) = 0 :=
      congrFun (congrFun hmul _) _
    simp at h10
  constructor
  · intro heq
    have hsub : ((-1 : ℂ) ^ (anticommIndices A B).card - 1) •
        (pauliStringMatrix B * pauliStringMatrix A) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact heq
    have hc : (-1 : ℂ) ^ (anticommIndices A B).card = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hc
    norm_num at hc
  · intro heven
    rw [heven.neg_one_pow, one_smul]

/-- Reformulation of the Section II.D commutation theorem directly in terms of single-qubit matrix
anticommutation `A_i B_i = - B_i A_i`. -/
theorem pauliString_commute_iff_even_matrix_anticomm {N : ℕ} (A B : PauliString N) :
    Commute (pauliStringMatrix A) (pauliStringMatrix B) ↔
      Even (Finset.univ.filter fun i : Fin N ↦
        singlePauliMatrix (A i) * singlePauliMatrix (B i) =
          -(singlePauliMatrix (B i) * singlePauliMatrix (A i))).card := by
  rw [pauliString_commute_iff_even_anticomm]
  have hset : (Finset.univ.filter fun i : Fin N ↦
      singlePauliMatrix (A i) * singlePauliMatrix (B i) =
        -(singlePauliMatrix (B i) * singlePauliMatrix (A i))) = anticommIndices A B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, anticommIndices]
    exact singlePauliMatrix_anticomm_iff (A i) (B i)
  rw [hset]

/-! ### Closed-form matrix exponentials for `SU(2)`-like and involutive generators -/

private lemma pow_odd_of_cube_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : G ^ 3 = -G) (k : ℕ) :
    G ^ (2 * k + 1) = (-1 : ℂ) ^ k • G := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [hpow, pow_add, ih, smul_mul_assoc, ← pow_succ', hG, smul_neg, pow_succ, mul_neg_one,
      neg_smul]

private lemma pow_even_succ_of_cube_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : G ^ 3 = -G) (k : ℕ) :
    G ^ (2 * (k + 1)) = (-1 : ℂ) ^ (k + 1) • (-G ^ 2) := by
  have hpow : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [hpow, pow_succ, pow_odd_of_cube_eq_neg G hG k, smul_mul_assoc, ← pow_two,
    pow_succ (-1 : ℂ), mul_neg_one, neg_smul, smul_neg, neg_neg]

/-- Closed-form matrix exponential for any matrix `G` satisfying `G ^ 3 = -G`:
`exp (θ • G) = 1 + sin θ • G + (cos θ - 1) • (-G ^ 2)`. -/
theorem exp_smul_of_cube_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : G ^ 3 = -G) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • G) =
      1 + (Real.sin θ : ℂ) • G + ((Real.cos θ - 1 : ℝ) : ℂ) • (-G ^ 2) := by
  have hCos : HasSum (fun k : ℕ ↦
      ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ))) (Complex.cos (θ : ℂ)) :=
    Complex.hasSum_cos (θ : ℂ)
  have hCosTail : HasSum (fun k : ℕ ↦
      ((-1 : ℂ) ^ (k + 1) * (θ : ℂ) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℂ)))
      (Complex.cos (θ : ℂ) - 1) := by
    rw [← hasSum_nat_add_iff' 1] at hCos
    simpa only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one] using hCos
  have hEven : HasSum (fun k : ℕ ↦
      ((2 * k).factorial : ℂ)⁻¹ • ((θ : ℂ) • G) ^ (2 * k))
      ((1 : Matrix ι ι ℂ) + (Complex.cos (θ : ℂ) - 1) • (-G ^ 2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, mul_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, one_smul]
    have hmul := hCosTail.smul_const (-G ^ 2)
    have hfun : (fun k : ℕ ↦
        ((2 * (k + 1)).factorial : ℂ)⁻¹ • ((θ : ℂ) • G) ^ (2 * (k + 1))) =
        (fun k : ℕ ↦
          ((-1 : ℂ) ^ (k + 1) * (θ : ℂ) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℂ)) •
            (-G ^ 2)) := by
      funext k
      rw [smul_pow, pow_even_succ_of_cube_eq_neg G hG k, smul_smul, smul_smul]
      congr 1
      ring
    rw [hfun]
    simpa only [add_sub_cancel_left] using hmul
  have hOdd : HasSum (fun k : ℕ ↦
      ((2 * k + 1).factorial : ℂ)⁻¹ • ((θ : ℂ) • G) ^ (2 * k + 1))
      (Complex.sin (θ : ℂ) • G) := by
    have hmul := (Complex.hasSum_sin (θ : ℂ)).smul_const G
    have hfun : (fun k : ℕ ↦
        ((2 * k + 1).factorial : ℂ)⁻¹ • ((θ : ℂ) • G) ^ (2 * k + 1)) =
        (fun k : ℕ ↦
          ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) • G) := by
      funext k
      rw [smul_pow, pow_odd_of_cube_eq_neg G hG k, smul_smul, smul_smul]
      congr 1
      ring
    rw [hfun]
    exact hmul
  have hCombined : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((θ : ℂ) • G) ^ n)
      ((1 + (Complex.cos (θ : ℂ) - 1) • (-G ^ 2)) + Complex.sin (θ : ℂ) • G) :=
    hEven.even_add_odd hOdd
  have hExp : NormedSpace.exp ((θ : ℂ) • G) =
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ • ((θ : ℂ) • G) ^ n := by
    rw [NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix ι ι ℂ)]
    refine tsum_congr fun n ↦ ?_
    ext y x
    simp [Matrix.smul_apply, Rat.smul_def]
  rw [hExp, hCombined.tsum_eq]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sin, Complex.ofReal_cos]
  abel

/-- Euler formula for any involutive complex matrix `P` (`P ^ 2 = 1`):
`exp ((I * θ) • P) = cos θ • 1 + (I * sin θ) • P`. -/
theorem exp_i_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P ^ 2 = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • P := by
  have hG : (Complex.I • P) ^ 3 = -(Complex.I • P) := by
    rw [smul_pow, pow_succ P 2, hP, one_mul, pow_succ Complex.I 2, Complex.I_sq]
    simp [neg_smul]
  have hsq : (Complex.I • P) ^ 2 = -1 := by
    rw [smul_pow, Complex.I_sq, hP, neg_one_smul]
  have h := exp_smul_of_cube_eq_neg (Complex.I • P) hG θ
  rw [smul_smul, mul_comm (θ : ℂ) Complex.I] at h
  rw [h, hsq, neg_neg, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
    smul_smul, mul_comm (Real.sin θ : ℂ) Complex.I]
  abel

/-- Half-angle Euler formula `exp ((-I * (θ / 2)) • P) = cos (θ / 2) • 1 - (I * sin (θ / 2)) • P`
for any involutive complex matrix `P ^ 2 = 1`. -/
theorem exp_neg_i_half_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P ^ 2 = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • P) =
      (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • P := by
  have h := exp_i_smul_of_sq_eq_one P hP (-(θ / 2))
  have harg : Complex.I * ((-(θ / 2) : ℝ) : ℂ) = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Real.cos_neg, Real.sin_neg] at h
  rw [h]
  push_cast
  simp only [mul_neg, neg_smul, sub_eq_add_neg]

/-- The exponential of a skew-Hermitian complex matrix (`Gᴴ = -G`) is unitary. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : Gᴴ = -G) :
    NormedSpace.exp G ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hG]
  have hcomm : Commute G (-G) := Commute.neg_right rfl
  rw [← Matrix.exp_add_of_commute G (-G) hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- Conjugating a matrix exponential by a unitary matrix conjugates the exponent. -/
theorem exp_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    NormedSpace.exp ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * NormedSpace.exp A * (U : Matrix ι ι ℂ)ᴴ := by
  let u : (Matrix ι ι ℂ)ˣ :=
    ⟨(U : Matrix ι ι ℂ), (U : Matrix ι ι ℂ)ᴴ,
      Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mem_unitaryGroup_iff'.mp U.2⟩
  have h := Matrix.exp_units_conj u A
  simpa only [u, Units.val_mk, Units.inv_mk] using h

end Papers.arxiv_2111_02589
