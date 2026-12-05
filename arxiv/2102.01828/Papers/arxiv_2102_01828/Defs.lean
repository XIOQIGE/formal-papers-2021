module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Quantum Circuits, Cost Functions, and Unitary `t`-Designs

Core definitions and preliminary results for Chen Zhao and Xiao-Shan Gao,
*Analyzing the barren plateau phenomenon in training quantum neural networks with the ZX-calculus*
(`arXiv:2102.01828`, Sections 2.1–2.2 and Section 3 Assumption 1).

We build directly on `CslibFrontier`'s quantum registers (`Cslib.Quantum.Qubits`), Pauli matrices
(`pauliX`, `pauliY`, `pauliZ`), quantum gates (`Gate`, `PlacedGate`, `Circuit`, `place`,
`Gate.hadamard`, `Gate.cnot`, `Gate.controlled`), and density matrices (`IsDensityMatrix`,
`pureState`, `ket`).

## Main definitions

* `rotZ`, `rotX`, `rotY`: single-qubit rotation matrices `e^{-i θ P / 2}` for `P ∈ {Z, X, Y}` and
  their unitary gate lifts `gateRotZ`, `gateRotX`, `gateRotY`, `gateCZ`.
* `pauliOp`, `pauliString`: 1-qubit and `n`-qubit Pauli operators indexed by `Fin 4` and
  `Fin n → Fin 4`.
* `ParameterizedGate`, `PQC`, `PQC.IsAssumptionOne`, `PQC.DistinctParams`: parameterized quantum
  circuits under Assumption 1 (`main.tex:189-196`).
* `costExpectation`, `realCostExpectation`, `pureStateZero`: cost function
  `⟨H⟩ = Tr(ρ U† H U)` (`eq-brH`, `main.tex:95`, `main.tex:203`).
* `uniformExpect`, `uniformVariance`, `partialDeriv`: expectation, variance, and partial
  derivatives over independent uniform parameters in `[-π, π]^m` (`eq:gradient-expectation-id`,
  `eq:gradient-variance-id`).

## Main results

* `rotX_eq_hadamard_rotZ_hadamard`, `rotY_eq_rotZ_rotX_rotZ`, `gateCZ_eq_hadamard_cnot_hadamard`:
  exact gate decomposition identities (`main.tex:532`).
* `hermitian_one_qubit_pauli_decomp`: every `2 × 2` Hermitian matrix decomposes uniquely as
  `k₀ I + k₁ X + k₂ Y + k₃ Z` (`main.tex:578`).
* `czGadget_unitary`, `rotYGadget_unitary`, `costExpectation_pureStateZero`,
  `costExpectation_im_eq_zero`: PQC circuit and cost-function properties.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum
open scoped Matrix ComplexOrder

/-! ### Single-qubit rotation gates and Pauli basis -/

/-- Single-qubit Z-rotation `R_Z(θ) = exp(-i θ Z / 2) = diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
noncomputable def rotZ (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b =>
    if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))

/-- Single-qubit X-rotation `R_X(θ) = cos(θ/2) I - i sin(θ/2) X`. -/
noncomputable def rotX (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliX

/-- Single-qubit Y-rotation `R_Y(θ) = cos(θ/2) I - i sin(θ/2) Y`. -/
noncomputable def rotY (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliY

/-- Entry formula for `rotZ θ`. -/
@[simp] theorem rotZ_apply (θ : ℝ) (b c : Bool) :
    rotZ θ b c =
      if b = c then
        if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
      else 0 := by
  simp [rotZ, Matrix.diagonal_apply]

/-- Euler decomposition `R_Z(θ) = cos(θ/2) I - i sin(θ/2) Z`. -/
theorem rotZ_eq_cos_sin (θ : ℝ) :
    rotZ θ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliZ := by
  ext b c
  cases b <;> cases c <;> simp only [rotZ_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, pauliZ_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add]
  · have h : -Complex.I * ((θ / 2 : ℝ) : ℂ) = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  · have h : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

/-- Entry formula for `rotX θ`. -/
theorem rotX_apply (θ : ℝ) (b c : Bool) :
    rotX θ b c =
      if b = c then ((Real.cos (θ / 2) : ℝ) : ℂ)
      else -(Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) := by
  cases b <;> cases c <;> simp [rotX, pauliX_apply]

/-- Entry formula for `rotY θ`. -/
theorem rotY_apply (θ : ℝ) (b c : Bool) :
    rotY θ b c =
      if b = c then ((Real.cos (θ / 2) : ℝ) : ℂ)
      else if b then ((Real.sin (θ / 2) : ℝ) : ℂ)
      else -((Real.sin (θ / 2) : ℝ) : ℂ) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases b <;> cases c <;>
    simp only [rotY, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliY_apply,
      smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one,
      sub_zero, zero_sub]
  · linear_combination ((Real.sin (θ / 2) : ℝ) : ℂ) * hI
  · linear_combination -((Real.sin (θ / 2) : ℝ) : ℂ) * hI

/-- `R_Z(θ)` is unitary. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [rotZ_eq_cos_sin]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, pauliZ_apply, smul_eq_mul, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add,
      star_sub, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      map_one, map_zero, map_neg, zero_mul, add_zero, zero_add]
  · linear_combination hcs - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * hI
  · linear_combination hcs - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * hI

/-- Conjugate transpose of `R_Z(θ)` is `R_Z(-θ)`. -/
@[simp] theorem conjTranspose_rotZ (θ : ℝ) : (rotZ θ)ᴴ = rotZ (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.conjTranspose_apply, rotZ_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, star_zero, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- `R_X(θ) = H R_Z(θ) H`. -/
theorem rotX_eq_hadamard_rotZ_hadamard (θ : ℝ) :
    rotX θ = Gate.hadamardMatrix * rotZ θ * Gate.hadamardMatrix := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [rotZ_eq_cos_sin]
  ext b c
  cases b <;> cases c <;>
    simp only [rotX_apply, Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliZ_apply, smul_eq_mul,
      Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false, Bool.false_and,
      ↓reduceIte, mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add, add_zero,
      neg_mul, one_mul]
  · linear_combination -2 * ((Real.cos (θ / 2) : ℝ) : ℂ) * h2
  · linear_combination 2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) * h2
  · linear_combination 2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) * h2
  · linear_combination -2 * ((Real.cos (θ / 2) : ℝ) : ℂ) * h2

/-- `R_X(θ)` is unitary. -/
theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [rotX_eq_hadamard_rotZ_hadamard]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ Gate.hadamardMatrix_mem_unitaryGroup
    (rotZ_mem_unitaryGroup θ)) Gate.hadamardMatrix_mem_unitaryGroup

/-- Conjugate transpose of `R_X(θ)` is `R_X(-θ)`. -/
@[simp] theorem conjTranspose_rotX (θ : ℝ) : (rotX θ)ᴴ = rotX (-θ) := by
  rw [rotX_eq_hadamard_rotZ_hadamard, rotX_eq_hadamard_rotZ_hadamard,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hH : Gate.hadamardMatrixᴴ = Gate.hadamardMatrix := Gate.star_hadamardMatrix
  rw [hH, conjTranspose_rotZ]

/-- Gate decomposition `R_Y(θ) = R_Z(π/2) R_X(θ) R_Z(-π/2)` (`main.tex:532`). -/
theorem rotY_eq_rotZ_rotX_rotZ (θ : ℝ) :
    rotY θ = rotZ (Real.pi / 2) * rotX θ * rotZ (-(Real.pi / 2)) := by
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hexp_sq_pos : Complex.exp (Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have h : Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) +
        Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_sq_neg : Complex.exp (-Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [← Complex.exp_add]
    have h : -Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) +
        -Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) =
          (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hneg1 : -Complex.I * (((-(Real.pi / 2)) / 2 : ℝ) : ℂ) =
      Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hneg2 : Complex.I * (((-(Real.pi / 2)) / 2 : ℝ) : ℂ) =
      -Complex.I * ((Real.pi / 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext b c
  cases b <;> cases c <;>
    simp only [rotY_apply, Matrix.mul_apply, Fintype.sum_bool, rotZ_apply, rotX_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      hneg1, hneg2]
  · linear_combination -((Real.cos (θ / 2) : ℝ) : ℂ) * hexp_pos
  · linear_combination
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) * hexp_sq_neg -
      ((Real.sin (θ / 2) : ℝ) : ℂ) * hI
  · linear_combination
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) * hexp_sq_pos +
      ((Real.sin (θ / 2) : ℝ) : ℂ) * hI
  · linear_combination -((Real.cos (θ / 2) : ℝ) : ℂ) * hexp_pos

/-- `R_Y(θ)` is unitary. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [rotY_eq_rotZ_rotX_rotZ]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (rotZ_mem_unitaryGroup _)
    (rotX_mem_unitaryGroup _)) (rotZ_mem_unitaryGroup _)

/-- Conjugate transpose of `R_Y(θ)` is `R_Y(-θ)`. -/
@[simp] theorem conjTranspose_rotY (θ : ℝ) : (rotY θ)ᴴ = rotY (-θ) := by
  rw [rotY_eq_rotZ_rotX_rotZ, rotY_eq_rotZ_rotX_rotZ, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, conjTranspose_rotZ, conjTranspose_rotX,
    conjTranspose_rotZ, neg_neg]

/-- `Cslib.Quantum.Gate 1` lift of `R_Z(θ)`. -/
noncomputable def gateRotZ (θ : ℝ) : Gate 1 :=
  ⟨(rotZ θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotZ_mem_unitaryGroup θ)⟩

/-- Entry formula for `gateRotZ θ`. -/
theorem gateRotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotZ θ (y 0) (x 0) := by
  unfold gateRotZ; rfl

/-- `Cslib.Quantum.Gate 1` lift of `R_X(θ)`. -/
noncomputable def gateRotX (θ : ℝ) : Gate 1 :=
  ⟨(rotX θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotX_mem_unitaryGroup θ)⟩

/-- Entry formula for `gateRotX θ`. -/
theorem gateRotX_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRotX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotX θ (y 0) (x 0) := by
  unfold gateRotX; rfl

/-- `Cslib.Quantum.Gate 1` lift of `R_Y(θ)`. -/
noncomputable def gateRotY (θ : ℝ) : Gate 1 :=
  ⟨(rotY θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotY_mem_unitaryGroup θ)⟩

/-- Entry formula for `gateRotY θ`. -/
theorem gateRotY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRotY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotY θ (y 0) (x 0) := by
  unfold gateRotY; rfl

/-- The two-qubit controlled-`Z` gate `CZ = controlled Z`, built directly from
`Cslib.Quantum.Gate.controlled` and `Cslib.Quantum.Gate.pauliZ`. -/
noncomputable def gateCZ : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- Entry formula for `gateCZ`. -/
@[simp] theorem gateCZ_apply (y x : Fin 2 → Bool) :
    (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  change (Gate.controlled Gate.pauliZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x = _
  rw [Gate.controlled_apply, Gate.pauliZ_apply]
  by_cases h : y = x
  · subst h; cases y 0 <;> cases y 1 <;> simp
  · simp only [h, ↓reduceIte]
    by_cases h0 : y 0 = x 0
    · have h1 : y 1 ≠ x 1 := fun h1 => h (funext fun i => by fin_cases i <;> assumption)
      cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp_all
    · simp [h0]

/-- Exact decomposition `CZ = (I ⊗ H) CNOT (I ⊗ H)` on `Fin 2 → Bool`. -/
theorem gateCZ_eq_hadamard_cnot_hadamard :
    gateCZ =
      place (⟨fun _ => (1 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2)
          Gate.hadamard *
        Gate.cnot *
        place (⟨fun _ => (1 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2)
          Gate.hadamard := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let emb1 : Fin 1 ↪ Fin 2 := ⟨fun _ => (1 : Fin 2), fun a b _ => Subsingleton.elim a b⟩
  have hplaceH : ∀ a b : Fin 2 → Bool,
      (place emb1 Gate.hadamard : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
      if a 0 = b 0 then Gate.hadamardMatrix (a 1) (b 1) else 0 := by
    intro a b
    rw [place_apply, Gate.hadamard_apply]
    have hc : (∀ j : Fin 2, (¬∃ i : Fin 1, emb1 i = j) → a j = b j) ↔ a 0 = b 0 := by
      constructor
      · intro h
        exact h 0 (by
          rintro ⟨i, hi⟩
          have h10 : (1 : Fin 2) = 0 := hi
          exact absurd h10 (by decide))
      · intro h0 j hj
        fin_cases j
        · exact h0
        · exact absurd ⟨0, rfl⟩ hj
    rw [if_congr hc rfl rfl]
    rfl
  apply Subtype.ext
  ext y x
  change (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
    ((place emb1 Gate.hadamard : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      (place emb1 Gate.hadamard : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x
  simp only [gateCZ_apply, Matrix.mul_apply, hplaceH, Gate.cnot_apply]
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℂ,
      (∑ z : Fin 2 → Bool, f z) =
        ∑ b0 : Bool, ∑ b1 : Bool, f ![b0, b1] := by
    intro f
    rw [← (Fintype.sum_equiv (finTwoArrowEquiv Bool).symm _ _ fun _ => rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rfl
  rw [hsum2]
  simp_rw [hsum2]
  have hy : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hy, hx]
  have hne2 : ∀ a0 a1 b0 b1 : Bool,
      (![a0, a1] : Fin 2 → Bool) = ![b0, b1] ↔ a0 = b0 ∧ a1 = b1 := by
    intro a0 a1 b0 b1
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hupd : ∀ a0 a1 b0 b1 : Bool,
      (![a0, a1] : Fin 2 → Bool) = Function.update ![b0, b1] 1 (b1 ^^ b0) ↔
        a0 = b0 ∧ a1 = (b1 ^^ b0) := by
    intro a0 a1 b0 b1
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simpa [Function.update] using And.intro h0 h1
    · rintro ⟨rfl, rfl⟩; funext i; fin_cases i <;> simp [Function.update]
  generalize y 0 = y0, y 1 = y1, x 0 = x0, x 1 = x1
  cases y0 <;> cases y1 <;> cases x0 <;> cases x1 <;>
    simp only [Fintype.sum_bool, Gate.hadamardMatrix, hne2, hupd,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, Bool.true_eq_false, Bool.bne_false, Bool.bne_true,
      Bool.not_true, Bool.not_false, Bool.and_self, Bool.and_false, Bool.false_and,
      and_self, and_false, and_true, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg]
  all_goals
    first
    | exact (by linear_combination -2 * h2)
    | exact (by linear_combination 2 * h2)
    | ring

/-! ### Pauli basis on `1` and `n` qubits -/

/-- The four single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
noncomputable def pauliOp : Fin 4 → Matrix Bool Bool ℂ
  | 0 => 1
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

@[simp] theorem pauliOp_zero : pauliOp 0 = 1 := by unfold pauliOp; rfl
@[simp] theorem pauliOp_one : pauliOp 1 = pauliX := by unfold pauliOp; rfl
@[simp] theorem pauliOp_two : pauliOp 2 = pauliY := by unfold pauliOp; rfl
@[simp] theorem pauliOp_three : pauliOp 3 = pauliZ := by unfold pauliOp; rfl

/-- Every single-qubit Pauli operator is Hermitian. -/
theorem pauliOp_isHermitian (p : Fin 4) : (pauliOp p).IsHermitian := by
  fin_cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

/-- Every single-qubit Pauli operator squares to the identity. -/
theorem pauliOp_mul_self (p : Fin 4) : pauliOp p * pauliOp p = 1 := by
  fin_cases p
  · exact one_mul 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Trace orthogonality of single-qubit Pauli matrices: `Tr(σ_p σ_q) = 2 δ_{p, q}`. -/
theorem trace_pauliOp_mul (p q : Fin 4) :
    (pauliOp p * pauliOp q).trace = if p = q then 2 else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [pauliOp, Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, Complex.I_mul_I] <;>
    ring

/-- Pauli expansion of an arbitrary `1`-qubit Hermitian operator:
`H = k₀ I + k₁ X + k₂ Y + k₃ Z` with `k_j ∈ ℝ` (`main.tex:578`, `main.tex:624`, `main.tex:674`). -/
theorem hermitian_one_qubit_pauli_decomp {H : Matrix Bool Bool ℂ} (hH : H.IsHermitian) :
    ∃ k : Fin 4 → ℝ,
      H = ((k 0 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
          ((k 1 : ℝ) : ℂ) • pauliX +
          ((k 2 : ℝ) : ℂ) • pauliY +
          ((k 3 : ℝ) : ℂ) • pauliZ := by
  refine ⟨![((H false false).re + (H true true).re) / 2,
            (H false true).re,
            -(H false true).im,
            ((H false false).re - (H true true).re) / 2], ?_⟩
  have h00 : (H false false).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hH.eq false) false)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have h11 : (H true true).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hH.eq true) true)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have h10 : H true false = star (H false true) := by
    have := congr_fun (congr_fun hH.eq true) false
    simpa [Matrix.conjTranspose_apply] using this.symm
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, mul_one, mul_neg, add_zero, zero_add]
  · apply Complex.ext
    · simp; ring
    · simp [h00]
  · apply Complex.ext <;> simp
  · rw [h10]
    apply Complex.ext <;> simp
  · apply Complex.ext
    · simp; ring
    · simp [h11]

/-- An `n`-qubit Pauli string `P_1 ⊗ ⋯ ⊗ P_n` indexed by `p : Fin n → Fin 4`. -/
noncomputable def pauliString {n : ℕ} (p : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => ∏ i : Fin n, pauliOp (p i) (y i) (x i)

/-- Entry formula for `pauliString`. -/
@[simp] theorem pauliString_apply {n : ℕ} (p : Fin n → Fin 4) (y x : Fin n → Bool) :
    pauliString p y x = ∏ i : Fin n, pauliOp (p i) (y i) (x i) := by
  unfold pauliString; rfl

/-- Every `n`-qubit Pauli string is Hermitian. -/
theorem pauliString_isHermitian {n : ℕ} (p : Fin n → Fin 4) :
    (pauliString p).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliString_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := congr_fun (congr_fun (pauliOp_isHermitian (p i)).eq (y i)) (x i)
  simpa [Matrix.conjTranspose_apply] using hi

/-- Matrix multiplication of two `n`-qubit Pauli strings factors coordinatewise. -/
theorem pauliString_mul_apply {n : ℕ} (p q : Fin n → Fin 4) (y x : Fin n → Bool) :
    (pauliString p * pauliString q) y x =
      ∏ i : Fin n, (pauliOp (p i) * pauliOp (q i)) (y i) (x i) := by
  symm
  calc ∏ i : Fin n, (pauliOp (p i) * pauliOp (q i)) (y i) (x i)
      = ∏ i : Fin n, ∑ b : Bool, pauliOp (p i) (y i) b * pauliOp (q i) b (x i) := rfl
    _ = ∑ z : Fin n → Bool, ∏ i : Fin n, pauliOp (p i) (y i) (z i) * pauliOp (q i) (z i) (x i) :=
        Fintype.prod_sum _
    _ = ∑ z : Fin n → Bool,
          (∏ i : Fin n, pauliOp (p i) (y i) (z i)) * (∏ i : Fin n, pauliOp (q i) (z i) (x i)) :=
        Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
    _ = (pauliString p * pauliString q) y x := by
        simp only [Matrix.mul_apply, pauliString_apply]

/-- Every `n`-qubit Pauli string squares to the identity. -/
theorem pauliString_mul_self {n : ℕ} (p : Fin n → Fin 4) :
    pauliString p * pauliString p = 1 := by
  ext y x
  rw [pauliString_mul_apply, Matrix.one_apply]
  simp_rw [pauliOp_mul_self, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, y i ≠ x i := Function.ne_iff.mp h
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every `n`-qubit Pauli string is unitary. -/
theorem pauliString_mem_unitaryGroup {n : ℕ} (p : Fin n → Fin 4) :
    pauliString p ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliString_isHermitian p).eq,
    pauliString_mul_self]

/-- Trace orthogonality of `n`-qubit Pauli strings:
`Tr(P_p P_q) = 2^n` if `p = q` and `0` otherwise. -/
theorem trace_pauliString_mul {n : ℕ} (p q : Fin n → Fin 4) :
    (pauliString p * pauliString q).trace = if p = q then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliString_mul_apply]
  have hps : (∑ x : Fin n → Bool, ∏ i : Fin n, (pauliOp (p i) * pauliOp (q i)) (x i) (x i)) =
      ∏ i : Fin n, ∑ b : Bool, (pauliOp (p i) * pauliOp (q i)) b b := by
    rw [Fintype.prod_sum]
  rw [hps]
  have hfac : ∀ i : Fin n,
      (∑ b : Bool, (pauliOp (p i) * pauliOp (q i)) b b) = if p i = q i then (2 : ℂ) else 0 := by
    intro i
    exact trace_pauliOp_mul (p i) (q i)
  simp_rw [hfac]
  by_cases h : p = q
  · subst h; simp
  · simp only [h, ↓reduceIte]
    rcases Function.ne_iff.mp h with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ### Parameterized quantum circuits under Assumption 1 -/

/-- A single gate in a parameterized quantum circuit (`main.tex:189-197`):
either one of the four Assumption-1 gates `{R_X(θ_p), R_Z(θ_p), H, CNOT}`, or a fixed
non-parameterized Z-rotation `R_Z(φ)` (used e.g. for `R_Y(θ) = R_Z(π/2) R_X(θ) R_Z(-π/2)`
in Section 4.2, `main.tex:197, 532`). -/
inductive ParameterizedGate (n m : ℕ) : Type
  | rotX (q : Fin n) (p : Fin m)
  | rotZ (q : Fin n) (p : Fin m)
  | hadamard (q : Fin n)
  | cnot (ctrl targ : Fin n) (hne : ctrl ≠ targ)
  | fixedRotZ (q : Fin n) (φ : ℝ)

/-- Whether a `ParameterizedGate` belongs strictly to `{R_X, R_Z, H, CNOT}`
(Assumption 1(1), `main.tex:192`). -/
def ParameterizedGate.IsAssumptionOne {n m : ℕ} : ParameterizedGate n m → Prop
  | .rotX _ _ => True
  | .rotZ _ _ => True
  | .hadamard _ => True
  | .cnot _ _ _ => True
  | .fixedRotZ _ _ => False

/-- `R_X` satisfies Assumption 1(1). -/
theorem ParameterizedGate.isAssumptionOne_rotX {n m : ℕ} (q : Fin n) (p : Fin m) :
    (ParameterizedGate.rotX q p).IsAssumptionOne := by
  unfold IsAssumptionOne; trivial

/-- `R_Z` satisfies Assumption 1(1). -/
theorem ParameterizedGate.isAssumptionOne_rotZ {n m : ℕ} (q : Fin n) (p : Fin m) :
    (ParameterizedGate.rotZ q p).IsAssumptionOne := by
  unfold IsAssumptionOne; trivial

/-- Hadamard satisfies Assumption 1(1). -/
theorem ParameterizedGate.isAssumptionOne_hadamard {n m : ℕ} (q : Fin n) :
    (ParameterizedGate.hadamard (m := m) q).IsAssumptionOne := by
  unfold IsAssumptionOne; trivial

/-- `CNOT` satisfies Assumption 1(1). -/
theorem ParameterizedGate.isAssumptionOne_cnot {n m : ℕ} (a b : Fin n) (h : a ≠ b) :
    (ParameterizedGate.cnot (m := m) a b h).IsAssumptionOne := by
  unfold IsAssumptionOne; trivial

/-- Optional parameter index used by a `ParameterizedGate`. -/
def ParameterizedGate.param? {n m : ℕ} : ParameterizedGate n m → Option (Fin m)
  | .rotX _ p => some p
  | .rotZ _ p => some p
  | .hadamard _ => none
  | .cnot _ _ _ => none
  | .fixedRotZ _ _ => none

@[simp] theorem ParameterizedGate.param?_rotX {n m : ℕ} (q : Fin n) (p : Fin m) :
    (ParameterizedGate.rotX q p).param? = some p := by unfold param?; rfl

@[simp] theorem ParameterizedGate.param?_rotZ {n m : ℕ} (q : Fin n) (p : Fin m) :
    (ParameterizedGate.rotZ q p).param? = some p := by unfold param?; rfl

@[simp] theorem ParameterizedGate.param?_hadamard {n m : ℕ} (q : Fin n) :
    (ParameterizedGate.hadamard (m := m) q).param? = none := by unfold param?; rfl

@[simp] theorem ParameterizedGate.param?_cnot {n m : ℕ} (a b : Fin n) (h : a ≠ b) :
    (ParameterizedGate.cnot (m := m) a b h).param? = none := by unfold param?; rfl

@[simp] theorem ParameterizedGate.param?_fixedRotZ {n m : ℕ} (q : Fin n) (φ : ℝ) :
    (ParameterizedGate.fixedRotZ (m := m) q φ).param? = none := by unfold param?; rfl

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n` selecting qubit `q`. -/
def singleWire {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Application formula for `singleWire`. -/
@[simp] theorem singleWire_apply {n : ℕ} (q : Fin n) (i : Fin 1) : singleWire q i = q := by
  unfold singleWire; rfl

/-- Two-qubit wire embedding `Fin 2 ↪ Fin n` selecting distinct qubits `(ctrl, targ)`. -/
def twoWire {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then ctrl else targ, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, Fin.reduceEq] at hab
      exact absurd hab hne
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta] at hab
      exact absurd hab.symm hne
    · rfl⟩

/-- First wire of `twoWire a b hne` is `a`. -/
@[simp] theorem twoWire_zero {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    twoWire a b hne 0 = a := by
  unfold twoWire; rfl

/-- Second wire of `twoWire a b hne` is `b`. -/
@[simp] theorem twoWire_one {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    twoWire a b hne 1 = b := by
  unfold twoWire; rfl

/-- Realize a `ParameterizedGate` at parameter vector `θ : Fin m → ℝ` as a
`Cslib.Quantum.PlacedGate n`. -/
noncomputable def ParameterizedGate.toPlacedGate {n m : ℕ}
    (g : ParameterizedGate n m) (θ : Fin m → ℝ) : PlacedGate n :=
  match g with
  | .rotX q p => ⟨1, gateRotX (θ p), singleWire q⟩
  | .rotZ q p => ⟨1, gateRotZ (θ p), singleWire q⟩
  | .hadamard q => ⟨1, Gate.hadamard, singleWire q⟩
  | .cnot ctrl targ hne => ⟨2, Gate.cnot, twoWire ctrl targ hne⟩
  | .fixedRotZ q φ => ⟨1, gateRotZ φ, singleWire q⟩

@[simp] theorem ParameterizedGate.toPlacedGate_rotX {n m : ℕ} (q : Fin n) (p : Fin m)
    (θ : Fin m → ℝ) :
    (ParameterizedGate.rotX q p).toPlacedGate θ = ⟨1, gateRotX (θ p), singleWire q⟩ := by
  unfold toPlacedGate; rfl

@[simp] theorem ParameterizedGate.toPlacedGate_rotZ {n m : ℕ} (q : Fin n) (p : Fin m)
    (θ : Fin m → ℝ) :
    (ParameterizedGate.rotZ q p).toPlacedGate θ = ⟨1, gateRotZ (θ p), singleWire q⟩ := by
  unfold toPlacedGate; rfl

@[simp] theorem ParameterizedGate.toPlacedGate_hadamard {n m : ℕ} (q : Fin n) (θ : Fin m → ℝ) :
    (ParameterizedGate.hadamard (m := m) q).toPlacedGate θ = ⟨1, Gate.hadamard, singleWire q⟩ := by
  unfold toPlacedGate; rfl

@[simp] theorem ParameterizedGate.toPlacedGate_cnot {n m : ℕ} (a b : Fin n) (h : a ≠ b)
    (θ : Fin m → ℝ) :
    (ParameterizedGate.cnot (m := m) a b h).toPlacedGate θ = ⟨2, Gate.cnot, twoWire a b h⟩ := by
  unfold toPlacedGate; rfl

@[simp] theorem ParameterizedGate.toPlacedGate_fixedRotZ {n m : ℕ} (q : Fin n) (φ : ℝ)
    (θ : Fin m → ℝ) :
    (ParameterizedGate.fixedRotZ (m := m) q φ).toPlacedGate θ = ⟨1, gateRotZ φ, singleWire q⟩ := by
  unfold toPlacedGate; rfl

/-- A parameterized quantum circuit (PQC) on `n` qubits with `m` parameters, represented as a
list of `ParameterizedGate n m` applied left-to-right (matching `Cslib.Quantum.Circuit.matrix`). -/
abbrev PQC (n m : ℕ) : Type := List (ParameterizedGate n m)

/-- A PQC satisfies Assumption 1(1) (`main.tex:192`) if every gate lies in `{R_X, R_Z, H, CNOT}`. -/
def PQC.IsAssumptionOne {n m : ℕ} (C : PQC n m) : Prop :=
  ∀ g ∈ C, g.IsAssumptionOne

/-- Characterization of `PQC.IsAssumptionOne`. -/
theorem PQC.isAssumptionOne_iff {n m : ℕ} {C : PQC n m} :
    C.IsAssumptionOne ↔ ∀ g ∈ C, g.IsAssumptionOne := Iff.rfl

/-- `PQC.IsAssumptionOne` distributes over concatenation. -/
theorem PQC.isAssumptionOne_append {n m : ℕ} {C₁ C₂ : PQC n m} :
    (C₁ ++ C₂).IsAssumptionOne ↔ C₁.IsAssumptionOne ∧ C₂.IsAssumptionOne := by
  simp only [isAssumptionOne_iff, List.mem_append]
  exact ⟨fun h => ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩,
    fun ⟨h1, h2⟩ g hg => hg.elim (h1 g) (h2 g)⟩

/-- Number of gates in `C` referencing parameter `j`. -/
def PQC.paramCount {n m : ℕ} (C : PQC n m) (j : Fin m) : ℕ :=
  (C.filter fun g => g.param? == some j).length

/-- Filter-length formula for `PQC.paramCount`. -/
theorem PQC.paramCount_eq {n m : ℕ} (C : PQC n m) (j : Fin m) :
    C.paramCount j = (C.filter fun g => g.param? == some j).length := by
  unfold paramCount; rfl

/-- Empty PQC has parameter count `0`. -/
@[simp] theorem PQC.paramCount_nil {n m : ℕ} (j : Fin m) :
    PQC.paramCount ([] : PQC n m) j = 0 := by
  unfold paramCount; rfl

/-- Parameter count of a cons PQC. -/
theorem PQC.paramCount_cons {n m : ℕ} (g : ParameterizedGate n m) (gs : PQC n m) (j : Fin m) :
    PQC.paramCount (g :: gs) j =
      (if g.param? = some j then 1 else 0) + PQC.paramCount gs j := by
  unfold paramCount
  by_cases h : g.param? = some j
  · simp [h, Nat.add_comm]
  · have hbf : (g.param? == some j) = false := beq_false_of_ne h
    simp [h, hbf]

/-- Parameter `j` appears at most once in `C` (independence of parameters in Assumption 1(2)). -/
def PQC.DistinctParams {n m : ℕ} (C : PQC n m) : Prop :=
  ∀ j : Fin m, C.paramCount j ≤ 1

/-- Unfolding lemma for `PQC.DistinctParams`. -/
theorem PQC.distinctParams_apply {n m : ℕ} {C : PQC n m} (h : C.DistinctParams) (j : Fin m) :
    C.paramCount j ≤ 1 := h j

/-- Characterization of `PQC.DistinctParams`. -/
theorem PQC.distinctParams_iff {n m : ℕ} {C : PQC n m} :
    C.DistinctParams ↔ ∀ j : Fin m, C.paramCount j ≤ 1 := Iff.rfl

/-- Realize a PQC at parameter vector `θ` as a `Cslib.Quantum.Circuit n`. -/
noncomputable def PQC.toCircuit {n m : ℕ} (C : PQC n m) (θ : Fin m → ℝ) : Circuit n :=
  C.map fun g => g.toPlacedGate θ

/-- Unitary matrix `U(θ) ∈ U(2^n)` implemented by `C` at parameter vector `θ`. -/
noncomputable def PQC.unitary {n m : ℕ} (C : PQC n m) (θ : Fin m → ℝ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (C.toCircuit θ).matrix

/-- Unitary of the empty PQC is `1`. -/
@[simp] theorem PQC.unitary_nil {n m : ℕ} (θ : Fin m → ℝ) :
    PQC.unitary ([] : PQC n m) θ = 1 := by
  unfold unitary toCircuit; simp [Circuit.matrix_nil]

/-- Unitary of a cons PQC composes the gate on the right (`gs.unitary θ * g.matrix`). -/
theorem PQC.unitary_cons {n m : ℕ} (g : ParameterizedGate n m) (gs : PQC n m) (θ : Fin m → ℝ) :
    PQC.unitary (g :: gs) θ = PQC.unitary gs θ * (g.toPlacedGate θ).matrix := by
  unfold unitary toCircuit; rfl

/-- Unitary of an appended PQC composes right-to-left (`C₂.unitary θ * C₁.unitary θ`). -/
theorem PQC.unitary_append {n m : ℕ} (C₁ C₂ : PQC n m) (θ : Fin m → ℝ) :
    PQC.unitary (C₁ ++ C₂) θ = PQC.unitary C₂ θ * PQC.unitary C₁ θ := by
  induction C₁ with
  | nil => simp [PQC.unitary_nil]
  | cons g gs ih =>
    rw [List.cons_append, PQC.unitary_cons, PQC.unitary_cons, ih, mul_assoc]

/-- Parameter count distributes additively over circuit concatenation. -/
@[simp] theorem PQC.paramCount_append {n m : ℕ} (C₁ C₂ : PQC n m) (j : Fin m) :
    (C₁ ++ C₂).paramCount j = C₁.paramCount j + C₂.paramCount j := by
  rw [PQC.paramCount_eq, PQC.paramCount_eq, PQC.paramCount_eq, List.filter_append,
    List.length_append]

/-- Macro helper compiling a `CZ` gate on distinct qubits `(a, b)` into Assumption-1 gates
`[H(b), CNOT(a, b), H(b)]`. -/
def czGadget {n m : ℕ} (a b : Fin n) (hne : a ≠ b) : PQC n m :=
  [.hadamard b, .cnot a b hne, .hadamard b]

/-- `czGadget` has zero parameter occurrences. -/
@[simp] theorem czGadget_paramCount {n m : ℕ} (a b : Fin n) (hne : a ≠ b) (j : Fin m) :
    (czGadget (m := m) a b hne).paramCount j = 0 := by
  unfold czGadget
  simp [PQC.paramCount_cons, PQC.paramCount_nil]

/-- `czGadget` consists solely of Assumption-1 gates. -/
theorem czGadget_isAssumptionOne {n m : ℕ} (a b : Fin n) (hne : a ≠ b) :
    (czGadget (m := m) a b hne).IsAssumptionOne := by
  intro g hg
  unfold czGadget at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

/-- Macro helper compiling `R_Y(θ_p)` on qubit `q` via `R_Z(-π/2)`, `R_X(θ_p)`, `R_Z(π/2)`
(`main.tex:532`, applied left-to-right so `R_Z(π/2) * R_X(θ_p) * R_Z(-π/2)`). -/
noncomputable def rotYGadget {n m : ℕ} (q : Fin n) (p : Fin m) : PQC n m :=
  [.fixedRotZ q (-(Real.pi / 2)), .rotX q p, .fixedRotZ q (Real.pi / 2)]

/-- `rotYGadget q p` uses parameter `p` once and no other parameter. -/
@[simp] theorem rotYGadget_paramCount {n m : ℕ} (q : Fin n) (p j : Fin m) :
    (rotYGadget q p).paramCount j = if p = j then 1 else 0 := by
  unfold rotYGadget
  simp [PQC.paramCount_cons, PQC.paramCount_nil]

/-- `czGadget` realizes `gateCZ` placed on `(a, b)`. -/
theorem czGadget_unitary {n m : ℕ} (a b : Fin n) (hne : a ≠ b) (θ : Fin m → ℝ) :
    (czGadget a b hne).unitary θ = place (twoWire a b hne) gateCZ := by
  simp only [czGadget, PQC.unitary, PQC.toCircuit, List.map_cons, List.map_nil,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ParameterizedGate.toPlacedGate,
    PlacedGate.matrix]
  let emb1 : Fin 1 ↪ Fin 2 := ⟨fun _ => (1 : Fin 2), fun i j _ => Subsingleton.elim i j⟩
  rw [gateCZ_eq_hadamard_cnot_hadamard, map_mul, map_mul]
  have hplace : ∀ U : Gate 1,
      place (twoWire a b hne) (place emb1 U) = place (singleWire b) U := by
    intro U
    apply Subtype.ext
    ext y x
    rw [place_apply, place_apply, place_apply]
    split_ifs with hrest hinner hsing hsing2 hsing3
    · rfl
    · exfalso
      apply hsing
      intro j hj
      by_cases hja : j = a
      · subst hja
        have hv := hinner 0 (by
          rintro ⟨_, hi⟩; have h10 : (1 : Fin 2) = 0 := hi; exact absurd h10 (by decide))
        exact hv
      · apply hrest j
        rintro ⟨i, rfl⟩
        fin_cases i
        · exact hja rfl
        · exact hj ⟨0, rfl⟩
    · exfalso
      apply hinner
      intro j hj
      fin_cases j
      · exact hsing2 a (by rintro ⟨_, hi⟩; exact hne hi.symm)
      · exact absurd ⟨0, rfl⟩ hj
    · rfl
    · exfalso
      apply hrest
      intro j hj
      apply hsing3 j
      rintro ⟨i, rfl⟩
      exact hj ⟨1, rfl⟩
    · rfl
  rw [hplace Gate.hadamard]

/-- `rotYGadget` realizes `gateRotY (θ p)` placed on qubit `q`. -/
theorem rotYGadget_unitary {n m : ℕ} (q : Fin n) (p : Fin m) (θ : Fin m → ℝ) :
    (rotYGadget q p).unitary θ = place (singleWire q) (gateRotY (θ p)) := by
  simp only [rotYGadget, PQC.unitary, PQC.toCircuit, List.map_cons, List.map_nil,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ParameterizedGate.toPlacedGate,
    PlacedGate.matrix]
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  let e := Equiv.funUnique (Fin 1) Bool
  change (rotZ (Real.pi / 2)).submatrix e e * (rotX (θ p)).submatrix e e *
      (rotZ (-(Real.pi / 2))).submatrix e e = (rotY (θ p)).submatrix e e
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← rotY_eq_rotZ_rotX_rotZ]

/-! ### Cost function, partial derivatives, and uniform expectation/variance -/

/-- Complex cost function `⟨H⟩ = Tr(ρ U† H U)` (`eq-brH`, `main.tex:95`). -/
noncomputable def costExpectation {n : ℕ}
    (ρ H U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℂ :=
  (ρ * Uᴴ * H * U).trace

/-- Trace formula for `costExpectation`. -/
theorem costExpectation_eq {n : ℕ}
    (ρ H U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    costExpectation ρ H U = (ρ * Uᴴ * H * U).trace := by
  unfold costExpectation; rfl

/-- Real-valued cost function `Re Tr(ρ U† H U)` (equals `costExpectation` when `ρ, H` are
Hermitian). -/
noncomputable def realCostExpectation {n : ℕ}
    (ρ H U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  (costExpectation ρ H U).re

/-- Unfolding lemma for `realCostExpectation`. -/
theorem realCostExpectation_eq {n : ℕ}
    (ρ H U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    realCostExpectation ρ H U = (costExpectation ρ H U).re := by
  unfold realCostExpectation; rfl

/-- The pure all-zero initial state `|0⋯0⟩⟨0⋯0|` (`main.tex:203`). -/
noncomputable def pureStateZero (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pureState (ket (fun _ : Fin n => false))

/-- `pureStateZero n` is a valid density matrix. -/
theorem isDensityMatrix_pureStateZero (n : ℕ) : IsDensityMatrix (pureStateZero n) :=
  isDensityMatrix_pureState (norm_ket _)

/-- On `pureStateZero n`, `costExpectation` reduces to `⟨0| U† H U |0⟩` (`main.tex:203`). -/
theorem costExpectation_pureStateZero {n : ℕ}
    (H U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    costExpectation (pureStateZero n) H U =
      (Uᴴ * H * U) (fun _ => false) (fun _ => false) := by
  unfold costExpectation pureStateZero
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  set M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Uᴴ * (H * U)
  have hM : (pureState (ket (fun _ : Fin n => false)) * M).trace =
      M (fun _ => false) (fun _ => false) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, ket_apply]
    have hrow : ∀ x : Fin n → Bool,
        (∑ z : Fin n → Bool,
          (if x = fun _ => false then (1 : ℂ) else 0) *
            star (if z = fun _ => false then (1 : ℂ) else 0) * M z x) =
          if x = fun _ => false then M (fun _ => false) (fun _ => false) else 0 := by
      intro x
      by_cases hx : x = fun _ => false
      · subst hx
        simp [Finset.sum_ite_eq']
      · simp [hx]
    simp_rw [hrow]
    rw [Finset.sum_ite_eq']
    simp
  rw [hM]
  simp only [M, Matrix.mul_assoc]

/-- When `ρ` and `H` are Hermitian, `costExpectation ρ H U` is real (`Im = 0`). -/
theorem costExpectation_im_eq_zero {n : ℕ}
    {ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (costExpectation ρ H U).im = 0 := by
  have hstar : star (costExpectation ρ H U) = costExpectation ρ H U := by
    unfold costExpectation
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, hρ.eq]
    calc (Uᴴ * (H * (U * ρ))).trace
        = ((Uᴴ * H) * (U * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U * ρ) * (Uᴴ * H)).trace := Matrix.trace_mul_comm _ _
      _ = (U * (ρ * Uᴴ * H)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρ * Uᴴ * H) * U).trace := Matrix.trace_mul_comm _ _
  have him := congr_arg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Partial derivative `∂f / ∂θ_j` at parameter vector `θ`. -/
noncomputable def partialDeriv {m : ℕ} (f : (Fin m → ℝ) → ℝ) (j : Fin m) (θ : Fin m → ℝ) : ℝ :=
  deriv (fun t => f (Function.update θ j t)) (θ j)

/-- Unfolding lemma for `partialDeriv`. -/
theorem partialDeriv_eq {m : ℕ} (f : (Fin m → ℝ) → ℝ) (j : Fin m) (θ : Fin m → ℝ) :
    partialDeriv f j θ = deriv (fun t => f (Function.update θ j t)) (θ j) := by
  unfold partialDeriv; rfl

/-- Iterated uniform expectation `(2π)^{-m} ∫_{-π}^π ⋯ ∫_{-π}^π f(θ) dθ_1 ⋯ dθ_m`
(`eq:gradient-expectation-id`, `main.tex:259`). -/
noncomputable def uniformExpect : (m : ℕ) → ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m + 1, f =>
    (2 * Real.pi)⁻¹ *
      ∫ t in (-Real.pi)..Real.pi,
        uniformExpect m (fun θ => f (Fin.cons t θ))

/-- Base-case unfolding lemma for `uniformExpect 0`. -/
@[simp] theorem uniformExpect_zero_dim (f : (Fin 0 → ℝ) → ℝ) :
    uniformExpect 0 f = f Fin.elim0 := by
  unfold uniformExpect; rfl

/-- Inductive unfolding lemma for `uniformExpect (m + 1)`. -/
theorem uniformExpect_succ (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ) :
    uniformExpect (m + 1) f =
      (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          uniformExpect m (fun θ => f (Fin.cons t θ)) := by
  conv_lhs => unfold uniformExpect

/-- Uniform expectation of a constant function is that constant. -/
theorem uniformExpect_const (m : ℕ) (c : ℝ) : uniformExpect m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [uniformExpect, ih, intervalIntegral.integral_const, smul_eq_mul]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hsub, inv_mul_cancel_left₀ hpi]

/-- Uniform expectation of `0` is `0`. -/
@[simp] theorem uniformExpect_zero (m : ℕ) : uniformExpect m (fun _ => 0) = 0 :=
  uniformExpect_const m 0

/-- Scaling linearity of `uniformExpect`. -/
theorem uniformExpect_const_mul (m : ℕ) (c : ℝ) (f : (Fin m → ℝ) → ℝ) :
    uniformExpect m (fun θ => c * f θ) = c * uniformExpect m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [uniformExpect, ih, intervalIntegral.integral_const_mul]
    ring

private theorem continuous_fin_cons {m : ℕ} :
    Continuous (fun p : ℝ × (Fin m → ℝ) =>
      (Fin.cons (α := fun _ => ℝ) p.1 p.2 : Fin (m + 1) → ℝ)) :=
  continuous_pi fun i => by
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro j; exact (continuous_apply j).comp continuous_snd

/-- Parametric continuity of `uniformExpect` for continuous families `X → (Fin m → ℝ) → ℝ`. -/
theorem continuous_uniformExpect {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} {f : X → (Fin m → ℝ) → ℝ}, Continuous (Function.uncurry f) →
    Continuous (fun x => uniformExpect m (f x))
  | 0, _, hf => hf.comp (continuous_id.prodMk continuous_const)
  | m + 1, f, hf => by
    simp only [uniformExpect]
    apply continuous_const.mul
    have hcons : Continuous (fun q : (X × ℝ) × (Fin m → ℝ) =>
        (q.1.1, (Fin.cons (α := fun _ => ℝ) q.1.2 q.2 : Fin (m + 1) → ℝ))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hinner : Continuous (fun p : X × ℝ =>
        uniformExpect m (fun θ => f p.1 (Fin.cons p.2 θ))) :=
      continuous_uniformExpect (hf.comp hcons)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hinner (-Real.pi) Real.pi

/-- Continuity of the inner `m`-variable uniform expectation as a function of the first angle. -/
theorem continuous_uniformExpect_cons {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ => uniformExpect m (fun θ => f (Fin.cons t θ))) :=
  continuous_uniformExpect (hf.comp continuous_fin_cons)

/-- Additivity of `uniformExpect` on continuous functions. -/
theorem uniformExpect_add : ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    Continuous f → Continuous g →
    uniformExpect m (fun θ => f θ + g θ) = uniformExpect m f + uniformExpect m g
  | 0, _, _, _, _ => rfl
  | m + 1, f, g, hf, hg => by
    have hcons : ∀ t : ℝ, Continuous (fun θ : Fin m → ℝ =>
        (Fin.cons (α := fun _ => ℝ) t θ : Fin (m + 1) → ℝ)) := fun t =>
      continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
    simp only [uniformExpect]
    have hslice : ∀ t : ℝ,
        uniformExpect m (fun θ => f (Fin.cons t θ) + g (Fin.cons t θ)) =
          uniformExpect m (fun θ => f (Fin.cons t θ)) +
            uniformExpect m (fun θ => g (Fin.cons t θ)) := fun t =>
      uniformExpect_add (hf.comp (hcons t)) (hg.comp (hcons t))
    simp_rw [hslice]
    rw [intervalIntegral.integral_add
      ((continuous_uniformExpect_cons hf).intervalIntegrable _ _)
      ((continuous_uniformExpect_cons hg).intervalIntegrable _ _), mul_add]

/-- Nonnegativity of `uniformExpect` on pointwise nonnegative functions. -/
theorem uniformExpect_nonneg : ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ},
    (∀ θ, 0 ≤ f θ) → 0 ≤ uniformExpect m f
  | 0, _, hf => hf Fin.elim0
  | m + 1, f, hf => by
    simp only [uniformExpect]
    have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    exact mul_nonneg hpi (intervalIntegral.integral_nonneg hle fun t _ =>
      uniformExpect_nonneg fun θ => hf (Fin.cons t θ))

/-- Monotonicity of `uniformExpect` on continuous functions. -/
theorem uniformExpect_mono : ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    Continuous f → Continuous g → (∀ θ, f θ ≤ g θ) →
    uniformExpect m f ≤ uniformExpect m g
  | 0, _, _, _, _, hfg => hfg Fin.elim0
  | m + 1, f, g, hf, hg, hfg => by
    have hcons : ∀ t : ℝ, Continuous (fun θ : Fin m → ℝ =>
        (Fin.cons (α := fun _ => ℝ) t θ : Fin (m + 1) → ℝ)) := fun t =>
      continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
    simp only [uniformExpect]
    have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ hpi
    exact intervalIntegral.integral_mono_on hle
      ((continuous_uniformExpect_cons hf).intervalIntegrable _ _)
      ((continuous_uniformExpect_cons hg).intervalIntegrable _ _)
      fun t _ => uniformExpect_mono (hf.comp (hcons t)) (hg.comp (hcons t))
        fun θ => hfg (Fin.cons t θ)

/-- Congruence of `uniformExpect` under pointwise equality. -/
theorem uniformExpect_congr : ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    (∀ θ, f θ = g θ) → uniformExpect m f = uniformExpect m g
  | 0, _, _, h => h Fin.elim0
  | m + 1, _, _, h => by
    simp only [uniformExpect]
    congr 1
    exact intervalIntegral.integral_congr fun t _ =>
      uniformExpect_congr fun θ => h (Fin.cons t θ)

/-- Variance of `f` under independent uniform parameters in `[-π, π]^m`
(`eq:gradient-variance-id`, `main.tex:263`). -/
noncomputable def uniformVariance (m : ℕ) (f : (Fin m → ℝ) → ℝ) : ℝ :=
  uniformExpect m (fun θ => (f θ) ^ 2) - (uniformExpect m f) ^ 2

/-- When `uniformExpect m f = 0`, `uniformVariance m f = uniformExpect m (fun θ => (f θ) ^ 2)`. -/
theorem uniformVariance_of_expect_zero {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (h0 : uniformExpect m f = 0) :
    uniformVariance m f = uniformExpect m (fun θ => (f θ) ^ 2) := by
  simp [uniformVariance, h0]

private theorem intervalIntegral_swap_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, f x y) =
      ∫ y in (-Real.pi)..Real.pi, ∫ x in (-Real.pi)..Real.pi, f x y := by
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [intervalIntegral.integral_of_le hle]
  have hint : MeasureTheory.Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- Swap an outer `[-π, π]` integral past `uniformExpect m` for a continuous integrand. -/
theorem integral_uniformExpect_swap :
    ∀ {m : ℕ} {f : ℝ → (Fin m → ℝ) → ℝ}, Continuous (Function.uncurry f) →
      (∫ t in (-Real.pi)..Real.pi, uniformExpect m (f t)) =
        uniformExpect m (fun θ => ∫ t in (-Real.pi)..Real.pi, f t θ)
  | 0, _, _ => by simp only [uniformExpect_zero_dim]
  | m + 1, f, hf => by
    simp only [uniformExpect_succ]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hcons : Continuous (fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        (q.1.1, (Fin.cons (α := fun _ => ℝ) q.1.2 q.2 : Fin (m + 1) → ℝ))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hinner_cont : Continuous (Function.uncurry fun t s : ℝ =>
        uniformExpect m (fun θ => f t (Fin.cons s θ))) :=
      continuous_uniformExpect (hf.comp hcons)
    rw [intervalIntegral_swap_continuous hinner_cont]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hf_s : Continuous (Function.uncurry fun t : ℝ => fun θ : Fin m → ℝ =>
        f t (Fin.cons s θ)) :=
      hf.comp (continuous_fst.prodMk
        (continuous_fin_cons.comp (continuous_const.prodMk continuous_snd)))
    exact integral_uniformExpect_swap hf_s

/-- Peel any coordinate `j : Fin m` out of `uniformExpect m` as an inner 1D integral over
`[-π, π]`. -/
theorem uniformExpect_peel_coord :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ}, Continuous f → (j : Fin m) →
      uniformExpect m f =
        uniformExpect m (fun θ => (2 * Real.pi)⁻¹ *
          ∫ t in (-Real.pi)..Real.pi, f (Function.update θ j t))
  | 0, _, _, j => Fin.elim0 j
  | m + 1, f, hf, j => by
    refine Fin.cases ?_ ?_ j
    · have hupd : ∀ (s : ℝ) (θ : Fin m → ℝ),
          (fun t => f (Function.update (Fin.cons s θ) 0 t)) = fun t => f (Fin.cons t θ) := by
        intro s θ; funext t; congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp
      have hconst : ∀ s : ℝ,
          uniformExpect m (fun θ => (2 * Real.pi)⁻¹ *
            ∫ t in (-Real.pi)..Real.pi, f (Function.update (Fin.cons s θ) 0 t)) =
          (2 * Real.pi)⁻¹ *
            uniformExpect m (fun θ => ∫ t in (-Real.pi)..Real.pi, f (Fin.cons t θ)) := by
        intro s
        simp_rw [hupd s]
        exact uniformExpect_const_mul m _ _
      simp only [uniformExpect_succ]
      simp_rw [hconst]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
      congr 1
      exact integral_uniformExpect_swap (f := fun t θ => f (Fin.cons t θ))
        (hf.comp continuous_fin_cons)
    · intro j'
      simp only [uniformExpect_succ]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hfs : Continuous (fun θ : Fin m → ℝ => f (Fin.cons s θ)) :=
        hf.comp (continuous_fin_cons.comp (continuous_const.prodMk continuous_id))
      rw [uniformExpect_peel_coord hfs j']
      refine uniformExpect_congr fun θ => ?_
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      congr 1
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [Function.update, (Fin.succ_ne_zero j').symm]
      · intro k; simp [Function.update]

/-- If every 1D slice along coordinate `j` integrates to `0`, then `uniformExpect m f = 0`. -/
theorem uniformExpect_eq_zero_of_slice_zero {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (j : Fin m)
    (hslice : ∀ θ : Fin m → ℝ, ∫ t in (-Real.pi)..Real.pi, f (Function.update θ j t) = 0) :
    uniformExpect m f = 0 := by
  rw [uniformExpect_peel_coord hf j]
  have hzero : (fun θ : Fin m → ℝ =>
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f (Function.update θ j t)) =
      fun _ => 0 := by
    funext θ; rw [hslice θ, mul_zero]
  rw [hzero, uniformExpect_zero]

end Papers.arxiv_2102_01828
