module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Kosugi, Yusuke Nishiya, Hirofumi
   Nishi, Yu-ichiro Matsushita, "Probabilistic imaginary-time evolution by using forward and
   backward real-time evolution with a single ancilla: first-quantized eigensolver of quantum
   chemistry for ground states", arXiv:2111.12471, https://arxiv.org/abs/2111.12471. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.ZeroTemperature
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact Probabilistic Imaginary-Time Evolution (PITE) Circuit

This module formalizes Section 2.1.1 (`sec:methods:PITE_for_generic`, "Exact circuit") and
Appendix A (`sec:state_change_during_exact_circuit`) of Kosugi, Nishiya, Nishi, and Matsushita,
`arXiv:2111.12471`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2111_12471.gateW`: Single-qubit unitary gate `W` (Eq. (2), `def_W`).
* `Papers.arxiv_2111_12471.gateRz`: Single-qubit `z`-rotation gate `R_z(θ)`.
* `Papers.arxiv_2111_12471.ctrlUnitary`: Anti-controlled `U₀` and controlled `U₁` operator on
  `ι × Bool`.
* `Papers.arxiv_2111_12471.piteCircuitUnitary`: Generic single-ancilla PITE circuit
  `(I ⊗ W†) (U₀ ⊗ |0⟩⟨0| + U₁ ⊗ |1⟩⟨1|) (I ⊗ W H)`.
* `Papers.arxiv_2111_12471.iteOp`: Nonunitary imaginary-time operator `M = m₀ exp(-H Δτ)`.
* `Papers.arxiv_2111_12471.kappa`: Sign factor `sgn(m₀ - 1/√2)`.
* `Papers.arxiv_2111_12471.thetaOp`: Hermitian angle operator `Θ` (Eq. (1), `def_Theta`).
* `Papers.arxiv_2111_12471.signedThetaOp`: Globally valid signed angle operator
  `arcsin(M) - (π/4) I`.
* `Papers.arxiv_2111_12471.exactPiteCircuit`, `exactPiteCircuitSigned`: Exact single-ancilla
  PITE unitary circuits.

## Main results

* `piteCircuitUnitary_exp_apply`: Master Appendix A circuit identity showing that any Hermitian
  generator `Φ` produces `((cos Φ + sin Φ)/√2)|ψ⟩⊗|0⟩ + ((cos Φ - sin Φ)/√2)|ψ⟩⊗|1⟩`.
* `exactPiteCircuit_apply`: Eq. (3) (`whole_state_before_measurement`) under the sharp spectral
  same-side condition on eigenvalues of `M`.
* `exactPiteCircuitSigned_apply`: Global Eq. (3) for all `0 ≤ M ≤ I` via `signedThetaOp`.
* `thetaOp_sin_counterexample`: Explicit counterexample for `m₀ = 4/5 > 1/√2` when an
  excited-state eigenvalue of `M` crosses `1/√2`.
* `exactPite_successProb`, `exactPite_multiStep_survivalProb`: Born-rule success probability and
  `n_steps`-step survival probability `⟨ψ | M^(2 n_steps) | ψ⟩`.
* `iteOp_commute_of_commute`, `iteOp_preserves_eigenspace`: Symmetry/parity preservation.
* `exactPite_tendsto_groundProjection`: Ground-state convergence via zero-temperature limit.
-/

public section

noncomputable section

open Complex Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2111_12471

/-! ### Single-qubit gates and projectors on `Bool` (`false = |0⟩`, `true = |1⟩`) -/

/-- Single-qubit unitary gate `W = (1 / √2) [[1, -i], [1, i]]` from Eq. (2) (`def_W`). -/
def gateW : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    ((Real.sqrt 2)⁻¹ : ℝ) *
      match b, c with
      | false, false => 1
      | false, true => -Complex.I
      | true, false => 1
      | true, true => Complex.I

/-- Single-qubit `z`-rotation gate `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
def gateRz (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦
    if b then Complex.exp (Complex.I * (θ / 2 : ℝ))
    else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))

/-- Ancilla projector `|0⟩⟨0|` on `Bool`. -/
def projZero : Matrix Bool Bool ℂ :=
  Matrix.single false false 1

/-- Ancilla projector `|1⟩⟨1|` on `Bool`. -/
def projOne : Matrix Bool Bool ℂ :=
  Matrix.single true true 1

/-- Helper arithmetic identity `((√2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹`. -/
private lemma inv_sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Helper: real scalar multiplication on `Matrix ι ι ℂ` matches complex coercion `•`. -/
private lemma ofReal_smul_matrix {ι κ : Type*} (r : ℝ) (A : Matrix ι κ ℂ) :
    ((r : ℂ) • A) = r • A := by
  ext i j
  simp [Complex.real_smul]

/-- The single-qubit gate `W` is unitary (`W ∈ U(2)`). -/
theorem gateW_mem_unitaryGroup : gateW ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [gateW, Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, star_mul', Complex.star_def,
      Complex.conj_I, map_one, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal,
      map_neg] <;>
    ring_nf <;>
    simp only [inv_sqrt_two_sq_complex, Complex.I_sq] <;>
    ring

/-- The single-qubit `z`-rotation gate `R_z(θ)` is unitary. -/
theorem gateRz_mem_unitaryGroup (θ : ℝ) : gateRz θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [gateRz, Matrix.mul_apply, star_eq_conjTranspose, ← Complex.exp_conj,
      ← Complex.exp_add, map_ofNat]

/-- Entry formula for `gateRz θ`. -/
theorem gateRz_apply (θ : ℝ) (b c : Bool) :
    gateRz θ b c = if b = c then
      (if b then Complex.exp (Complex.I * (θ / 2 : ℝ))
       else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))) else 0 := by
  cases b <;> cases c <;> simp [gateRz]

/-- Action of `R_z(θ)` on `|0⟩⟨0|`: `R_z(θ) |0⟩⟨0| = e^{-iθ/2} |0⟩⟨0|`. -/
theorem gateRz_mul_projZero (θ : ℝ) :
    gateRz θ * projZero = Complex.exp (-(Complex.I * (θ / 2 : ℝ))) • projZero := by
  ext b c
  cases b <;> cases c <;> simp [gateRz, projZero]

/-- Action of `R_z(θ)` on `|1⟩⟨1|`: `R_z(θ) |1⟩⟨1| = e^{iθ/2} |1⟩⟨1|`. -/
theorem gateRz_mul_projOne (θ : ℝ) :
    gateRz θ * projOne = Complex.exp (Complex.I * (θ / 2 : ℝ)) • projOne := by
  ext b c
  cases b <;> cases c <;> simp [gateRz, projOne]

/-- Entry formula for `projZero`. -/
theorem projZero_apply (b c : Bool) :
    projZero b c = if b = false ∧ c = false then 1 else 0 := by
  cases b <;> cases c <;> simp [projZero]

/-- Entry formula for `projOne`. -/
theorem projOne_apply (b c : Bool) :
    projOne b c = if b = true ∧ c = true then 1 else 0 := by
  cases b <;> cases c <;> simp [projOne]

/-- `R_z(0) = I`. -/
@[simp]
theorem gateRz_zero : gateRz 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [gateRz]

/-- Composition law `R_z(θ₁) * R_z(θ₂) = R_z(θ₁ + θ₂)`. -/
theorem gateRz_mul (θ₁ θ₂ : ℝ) : gateRz θ₁ * gateRz θ₂ = gateRz (θ₁ + θ₂) := by
  ext b c
  cases b <;> cases c <;> simp [gateRz, ← Complex.exp_add] <;> congr 1 <;> ring

/-- Adjoint of `R_z(θ)` is `R_z(-θ)`. -/
theorem gateRz_conjTranspose (θ : ℝ) : (gateRz θ)ᴴ = gateRz (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp [gateRz, ← Complex.exp_conj, map_ofNat] <;> congr 1 <;> ring

/-- `projZero` is idempotent. -/
@[simp]
theorem projZero_mul_projZero : projZero * projZero = projZero := by
  ext b c
  cases b <;> cases c <;> simp [projZero, Matrix.mul_apply]

/-- `projOne` is idempotent. -/
@[simp]
theorem projOne_mul_projOne : projOne * projOne = projOne := by
  ext b c
  cases b <;> cases c <;> simp [projOne, Matrix.mul_apply]

/-- `projZero * projOne = 0`. -/
@[simp]
theorem projZero_mul_projOne : projZero * projOne = 0 := by
  ext b c
  cases b <;> cases c <;> simp [projZero, projOne, Matrix.mul_apply]

/-- `projOne * projZero = 0`. -/
@[simp]
theorem projOne_mul_projZero : projOne * projZero = 0 := by
  ext b c
  cases b <;> cases c <;> simp [projZero, projOne, Matrix.mul_apply]

/-- Completeness `|0⟩⟨0| + |1⟩⟨1| = I`. -/
@[simp]
theorem projZero_add_projOne : projZero + projOne = 1 := by
  ext b c
  cases b <;> cases c <;> simp [projZero, projOne]

/-- `projZero` is Hermitian. -/
@[simp]
theorem projZero_conjTranspose : projZeroᴴ = projZero := by
  ext b c
  cases b <;> cases c <;> simp [projZero]

/-- `projOne` is Hermitian. -/
@[simp]
theorem projOne_conjTranspose : projOneᴴ = projOne := by
  ext b c
  cases b <;> cases c <;> simp [projOne]

/-- Action of `W H` on `|0⟩`: `W H |0⟩ = ((1 - i)/2)|0⟩ + ((1 + i)/2)|1⟩`
(Appendix A, Eq. (A1) first arrow). -/
theorem gateW_mul_hadamard_ket_false :
    (gateW * Gate.hadamardMatrix) *ᵥ (ket false).ofLp =
      fun b ↦ if b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  ext b
  cases b <;>
    simp only [gateW, Gate.hadamardMatrix, ket_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.of_apply, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, Complex.ofReal_inv] <;>
    ring_nf <;>
    simp only [inv_sqrt_two_sq_complex] <;>
    ring

/-- Conjugate transpose of a Kronecker product `(A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ`. -/
theorem kronecker_conjTranspose {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

/-- Kronecker product of unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ unitaryGroup α ℂ) (hB : B ∈ unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ unitaryGroup (α × β) ℂ := by
  rw [mem_unitaryGroup_iff] at hA hB ⊢
  rw [star_eq_conjTranspose, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hA, hB, one_kronecker_one]

/-! ### Generic single-ancilla PITE circuit structure -/

section CtrlBasic

variable {ι : Type*}

/-- Anti-controlled `U₀` (on ancilla `|0⟩`) and controlled `U₁` (on ancilla `|1⟩`):
`U₀ ⊗ |0⟩⟨0| + U₁ ⊗ |1⟩⟨1|`. -/
def ctrlUnitary (U₀ U₁ : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  U₀ ⊗ₖ projZero + U₁ ⊗ₖ projOne

/-- Explicit expansion of `ctrlUnitary U₀ U₁`. -/
theorem ctrlUnitary_eq (U₀ U₁ : Matrix ι ι ℂ) :
    ctrlUnitary U₀ U₁ = U₀ ⊗ₖ projZero + U₁ ⊗ₖ projOne := by rfl

/-- Difference of two `ctrlUnitary` blocks. -/
theorem ctrlUnitary_sub (U₀ U₁ V₀ V₁ : Matrix ι ι ℂ) :
    ctrlUnitary U₀ U₁ - ctrlUnitary V₀ V₁ = (U₀ - V₀) ⊗ₖ projZero + (U₁ - V₁) ⊗ₖ projOne := by
  ext ⟨i, b⟩ ⟨j, c⟩
  cases b <;> cases c <;> simp [ctrlUnitary, projZero, projOne]

/-- Entries of `ctrlUnitary U₀ U₁`. -/
theorem ctrlUnitary_apply (U₀ U₁ : Matrix ι ι ℂ) (p q : ι × Bool) :
    ctrlUnitary U₀ U₁ p q =
      if p.2 = q.2 then (if p.2 then U₁ p.1 q.1 else U₀ p.1 q.1) else 0 := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  cases b <;> cases c <;> simp [ctrlUnitary, projZero, projOne]

/-- Conjugate transpose of `ctrlUnitary`. -/
theorem ctrlUnitary_conjTranspose (U₀ U₁ : Matrix ι ι ℂ) :
    (ctrlUnitary U₀ U₁)ᴴ = ctrlUnitary U₀ᴴ U₁ᴴ := by
  simp only [ctrlUnitary, conjTranspose_add, kronecker_conjTranspose,
    projZero_conjTranspose, projOne_conjTranspose]

/-- `ctrlUnitary 1 1 = 1`. -/
@[simp]
theorem ctrlUnitary_one [DecidableEq ι] : ctrlUnitary (1 : Matrix ι ι ℂ) 1 = 1 := by
  rw [ctrlUnitary, ← kronecker_add, projZero_add_projOne, one_kronecker_one]

/-- Product rule for `ctrlUnitary`. -/
theorem ctrlUnitary_mul [Fintype ι] (U₀ U₁ V₀ V₁ : Matrix ι ι ℂ) :
    ctrlUnitary U₀ U₁ * ctrlUnitary V₀ V₁ = ctrlUnitary (U₀ * V₀) (U₁ * V₁) := by
  simp only [ctrlUnitary, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    projZero_mul_projZero, projOne_mul_projOne, projZero_mul_projOne, projOne_mul_projZero,
    kronecker_zero, add_zero, zero_add]

end CtrlBasic

section GenericCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ctrlUnitary U₀ U₁` is unitary whenever `U₀` and `U₁` are unitary. -/
theorem ctrlUnitary_mem_unitaryGroup {U₀ U₁ : Matrix ι ι ℂ}
    (h₀ : U₀ ∈ unitaryGroup ι ℂ) (h₁ : U₁ ∈ unitaryGroup ι ℂ) :
    ctrlUnitary U₀ U₁ ∈ unitaryGroup (ι × Bool) ℂ := by
  rw [mem_unitaryGroup_iff] at h₀ h₁ ⊢
  rw [star_eq_conjTranspose, ctrlUnitary_conjTranspose, ctrlUnitary_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, h₀, h₁, ctrlUnitary_one]

/-- The single-ancilla PITE circuit unitary `(I ⊗ W†) (U₀ ⊗ |0⟩⟨0| + U₁ ⊗ |1⟩⟨1|) (I ⊗ W H)`
(Fig. 1(a), Appendix A). -/
def piteCircuitUnitary (U₀ U₁ : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ gateWᴴ) * ctrlUnitary U₀ U₁ *
    ((1 : Matrix ι ι ℂ) ⊗ₖ (gateW * Gate.hadamardMatrix))

/-- Explicit expansion of `piteCircuitUnitary U₀ U₁`. -/
theorem piteCircuitUnitary_eq (U₀ U₁ : Matrix ι ι ℂ) :
    piteCircuitUnitary U₀ U₁ =
      ((1 : Matrix ι ι ℂ) ⊗ₖ gateWᴴ) * ctrlUnitary U₀ U₁ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (gateW * Gate.hadamardMatrix)) := by rfl

/-- `piteCircuitUnitary U₀ U₁` is unitary whenever `U₀` and `U₁` are unitary. -/
theorem piteCircuitUnitary_mem_unitaryGroup {U₀ U₁ : Matrix ι ι ℂ}
    (h₀ : U₀ ∈ unitaryGroup ι ℂ) (h₁ : U₁ ∈ unitaryGroup ι ℂ) :
    piteCircuitUnitary U₀ U₁ ∈ unitaryGroup (ι × Bool) ℂ := by
  have h1 : (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := one_mem _
  have hW : gateW ∈ unitaryGroup Bool ℂ := gateW_mem_unitaryGroup
  have hW' : gateWᴴ ∈ unitaryGroup Bool ℂ := by
    rw [mem_unitaryGroup_iff'] at hW
    rw [mem_unitaryGroup_iff]
    simpa [star_eq_conjTranspose] using hW
  have hWH : gateW * Gate.hadamardMatrix ∈ unitaryGroup Bool ℂ :=
    mul_mem hW Gate.hadamardMatrix_mem_unitaryGroup
  exact mul_mem (mul_mem (kronecker_mem_unitaryGroup h1 hW')
    (ctrlUnitary_mem_unitaryGroup h₀ h₁)) (kronecker_mem_unitaryGroup h1 hWH)

/-- Linear action of `piteCircuitUnitary U₀ U₁` on `|ψ⟩ ⊗ |0⟩` (Appendix A, Eq. (A1) third arrow):
maps `|ψ⟩ ⊗ |0⟩` to
`(((1 - i) U₀ + (1 + i) U₁) / (2√2)) |ψ⟩ ⊗ |0⟩ + (((1 + i) U₀ + (1 - i) U₁) / (2√2)) |ψ⟩ ⊗ |1⟩`.
-/
theorem piteCircuitUnitary_mulVec_prodState_false (U₀ U₁ : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    piteCircuitUnitary U₀ U₁ *ᵥ (prodState ψ (ket false)).ofLp =
      (prodState
        (WithLp.toLp 2
          ((((1 - Complex.I) / (2 * Real.sqrt 2) : ℂ) • U₀ +
            ((1 + Complex.I) / (2 * Real.sqrt 2) : ℂ) • U₁) *ᵥ ψ.ofLp))
        (ket false) +
      prodState
        (WithLp.toLp 2
          ((((1 + Complex.I) / (2 * Real.sqrt 2) : ℂ) • U₀ +
            ((1 - Complex.I) / (2 * Real.sqrt 2) : ℂ) • U₁) *ᵥ ψ.ofLp))
        (ket true)).ofLp := by
  ext ⟨i, b⟩
  rw [piteCircuitUnitary, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_prodState, one_mulVec, gateW_mul_hadamard_ket_false]
  have hstep2 : ∀ j c,
      (ctrlUnitary U₀ U₁ *ᵥ fun p : ι × Bool ↦
        ψ.ofLp p.1 * if p.2 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2) (j, c) =
      if c then ((1 + Complex.I) / 2) * (U₁ *ᵥ ψ.ofLp) j
      else ((1 - Complex.I) / 2) * (U₀ *ᵥ ψ.ofLp) j := by
    intro j c
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    cases c
    · simp only [ctrlUnitary_apply, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false,
        zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · simp only [ctrlUnitary_apply, Fintype.sum_bool, Bool.true_eq_false, ite_true, ite_false,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have hlhs :
      (((1 : Matrix ι ι ℂ) ⊗ₖ gateWᴴ) *ᵥ
        (ctrlUnitary U₀ U₁ *ᵥ fun p : ι × Bool ↦
          ψ.ofLp p.1 * if p.2 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2)) (i, b) =
      gateWᴴ b false * ((1 - Complex.I) / 2 * (U₀ *ᵥ ψ.ofLp) i) +
      gateWᴴ b true * ((1 + Complex.I) / 2 * (U₁ *ᵥ ψ.ofLp) i) := by
    set v : ι × Bool → ℂ := ctrlUnitary U₀ U₁ *ᵥ fun p : ι × Bool ↦
      ψ.ofLp p.1 * if p.2 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hsum_eq :
        ∑ k : ι, ∑ c : Bool, ((1 : Matrix ι ι ℂ) ⊗ₖ gateWᴴ) (i, b) (k, c) * v (k, c) =
        ∑ k : ι, ∑ c : Bool,
          (if i = k then (1 : ℂ) else 0) * gateWᴴ b c *
            (if c then ((1 + Complex.I) / 2) * (U₁ *ᵥ ψ.ofLp) k
             else ((1 - Complex.I) / 2) * (U₀ *ᵥ ψ.ofLp) k) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply, hstep2 k c]
    rw [hsum_eq, Finset.sum_eq_single i]
    · simp only [ite_true, one_mul, Fintype.sum_bool, Bool.false_eq_true, ite_false]
      simp only [Matrix.mulVec, dotProduct]
      ring
    · intro k _ hki
      have hik : i ≠ k := Ne.symm hki
      simp [hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hlhs]
  simp only [PiLp.add_apply, prodState_apply, ket_apply,
    add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases b
  · simp only [Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero, add_zero,
      gateW, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal, div_eq_mul_inv]
    ring
  · simp only [Bool.true_eq_false, ite_true, ite_false, mul_one, mul_zero, zero_add,
      gateW, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', Complex.star_def,
      Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal, Complex.conj_I, map_neg, div_eq_mul_inv]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ### Hermitian spectral exponential and trigonometric identities -/

/-- Spectral decomposition of `exp (z • Φ)` for Hermitian `Φ` and any complex scalar `z`. -/
theorem exp_smul_eq_conjStarAlgAut {Φ : Matrix ι ι ℂ} (hΦ : Φ.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • Φ) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hΦ.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ Complex.exp (z * (hΦ.eigenvalues j : ℂ))) := by
  have hspec : Φ = (hΦ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hΦ.eigenvalues) *
      star (hΦ.eigenvectorUnitary : Matrix ι ι ℂ) := by
    have h := hΦ.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, mul_assoc] using h
  have hU : IsUnit (hΦ.eigenvectorUnitary : Matrix ι ι ℂ) :=
    (Unitary.toUnits hΦ.eigenvectorUnitary).isUnit
  have hUinv : (hΦ.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ =
      star (hΦ.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [Matrix.inv_eq_right_inv]
    exact Unitary.coe_mul_star_self hΦ.eigenvectorUnitary
  have hz : z • Φ = (hΦ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j ↦ z * (hΦ.eigenvalues j : ℂ)) *
      (hΦ.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ := by
    rw [hUinv]
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hz, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hUinv, Unitary.conjStarAlgAut_apply]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Complex.exp_eq_exp_ℂ]
  · simp [hij]

/-- Euler's formula for Hermitian matrices: `exp (i Φ) = cfc cos Φ + i • cfc sin Φ`. -/
theorem exp_I_smul_eq_cfc {Φ : Matrix ι ι ℂ} (hΦ : Φ.IsHermitian) :
    NormedSpace.exp (Complex.I • Φ) = cfc Real.cos Φ + Complex.I • cfc Real.sin Φ := by
  rw [exp_smul_eq_conjStarAlgAut hΦ Complex.I, hΦ.cfc_eq Real.cos, hΦ.cfc_eq Real.sin,
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_smul, ← map_add]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · simp [hij]

/-- Negative Euler's formula for Hermitian matrices: `exp (-i Φ) = cfc cos Φ - i • cfc sin Φ`. -/
theorem exp_neg_I_smul_eq_cfc {Φ : Matrix ι ι ℂ} (hΦ : Φ.IsHermitian) :
    NormedSpace.exp (-(Complex.I • Φ)) = cfc Real.cos Φ - Complex.I • cfc Real.sin Φ := by
  have h1 : -(Complex.I • Φ) = (-Complex.I) • Φ := by rw [neg_smul]
  rw [h1, exp_smul_eq_conjStarAlgAut hΦ (-Complex.I), hΦ.cfc_eq Real.cos, hΦ.cfc_eq Real.sin,
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_smul, ← map_sub]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have harg : -Complex.I * (hΦ.eigenvalues i : ℂ) = (-(hΦ.eigenvalues i) : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · simp [hij]

/-- `exp (i Φ)` is unitary for any Hermitian matrix `Φ`. -/
theorem exp_I_smul_mem_unitaryGroup {Φ : Matrix ι ι ℂ} (hΦ : Φ.IsHermitian) :
    NormedSpace.exp (Complex.I • Φ) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    conjTranspose_smul, hΦ.eq]
  have hneg : star Complex.I • Φ = -(Complex.I • Φ) := by simp [neg_smul]
  rw [hneg, Matrix.exp_mul_exp_neg]

/-- `exp (-i Φ)` is unitary for any Hermitian matrix `Φ`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {Φ : Matrix ι ι ℂ} (hΦ : Φ.IsHermitian) :
    NormedSpace.exp (-(Complex.I • Φ)) ∈ unitaryGroup ι ℂ := by
  have h : -(Complex.I • Φ) = Complex.I • (-Φ) := by rw [smul_neg]
  rw [h]
  exact exp_I_smul_mem_unitaryGroup hΦ.neg

/-- **Master Appendix A circuit identity** (Eq. (A1), lines 1543–1592):
Applying `piteCircuitUnitary (exp (i Φ)) (exp (-i Φ))` to `|ψ⟩ ⊗ |0⟩` for any Hermitian `Φ` gives
`((cos Φ + sin Φ) / √2) |ψ⟩ ⊗ |0⟩ + ((cos Φ - sin Φ) / √2) |ψ⟩ ⊗ |1⟩`. -/
theorem piteCircuitUnitary_exp_apply {Φ : Matrix ι ι ℂ} (hΦ : Φ.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    piteCircuitUnitary (NormedSpace.exp (Complex.I • Φ)) (NormedSpace.exp (-(Complex.I • Φ))) *ᵥ
      (prodState ψ (ket false)).ofLp =
    (prodState
      (WithLp.toLp 2
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (cfc Real.cos Φ + cfc Real.sin Φ)) *ᵥ ψ.ofLp))
      (ket false) +
    prodState
      (WithLp.toLp 2
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (cfc Real.cos Φ - cfc Real.sin Φ)) *ᵥ ψ.ofLp))
      (ket true)).ofLp := by
  rw [piteCircuitUnitary_mulVec_prodState_false,
    exp_I_smul_eq_cfc hΦ, exp_neg_I_smul_eq_cfc hΦ]
  have h0 :
      ((1 - Complex.I) / (2 * Real.sqrt 2) : ℂ) • (cfc Real.cos Φ + Complex.I • cfc Real.sin Φ) +
      ((1 + Complex.I) / (2 * Real.sqrt 2) : ℂ) • (cfc Real.cos Φ - Complex.I • cfc Real.sin Φ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (cfc Real.cos Φ + cfc Real.sin Φ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, div_eq_mul_inv]
    ring_nf
    simp [Complex.I_sq]
    ring
  have h1 :
      ((1 + Complex.I) / (2 * Real.sqrt 2) : ℂ) • (cfc Real.cos Φ + Complex.I • cfc Real.sin Φ) +
      ((1 - Complex.I) / (2 * Real.sqrt 2) : ℂ) • (cfc Real.cos Φ - Complex.I • cfc Real.sin Φ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (cfc Real.cos Φ - cfc Real.sin Φ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, div_eq_mul_inv]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [h0, h1]

/-! ### Exact PITE operators `M`, `κ`, `Θ`, and `Θ_signed` (Section 2.1.1) -/

/-- Nonunitary Hermitian imaginary-time evolution operator `M = m₀ exp(-H Δτ)`
(Section 2.1.1, lines 228–234). -/
def iteOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix ι ι ℂ :=
  (m₀ : ℂ) • NormedSpace.exp (-(Δτ • H))

/-- Sign constant `κ = sgn(m₀ - 1 / √2)` taking `+1` for `m₀ > 1 / √2` and `-1` for `m₀ < 1 / √2`
(Section 2.1.1, line 250). -/
def kappa (m₀ : ℝ) : ℝ :=
  if 1 / Real.sqrt 2 < m₀ then 1 else -1

/-- Scalar angle function `μ ↦ arccos ((μ + √(1 - μ²)) / √2)` from Eq. (1) (`def_Theta`). -/
def thetaScalar (μ : ℝ) : ℝ :=
  Real.arccos ((μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2)

/-- Globally signed scalar angle `μ ↦ arcsin μ - π / 4`. -/
def signedThetaScalar (μ : ℝ) : ℝ :=
  Real.arcsin μ - Real.pi / 4

/-- Hermitian angle operator `Θ = arccos ((M + √(1 - M²)) / √2)` from Eq. (1) (`def_Theta`). -/
def thetaOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix ι ι ℂ :=
  cfc thetaScalar (iteOp H m₀ Δτ)

/-- Globally valid signed angle operator `Θ_signed = arcsin(M) - (π / 4) I`. -/
def signedThetaOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix ι ι ℂ :=
  cfc signedThetaScalar (iteOp H m₀ Δτ)

/-- Exact single-ancilla PITE circuit `C_PITE` using the literal operator `κ Θ`
(Fig. 1(a), Section 2.1.1). -/
def exactPiteCircuit (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  piteCircuitUnitary
    (NormedSpace.exp (Complex.I • (kappa m₀ • thetaOp H m₀ Δτ)))
    (NormedSpace.exp (-(Complex.I • (kappa m₀ • thetaOp H m₀ Δτ))))

/-- Globally valid exact single-ancilla PITE circuit using `signedThetaOp`. -/
def exactPiteCircuitSigned (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  piteCircuitUnitary
    (NormedSpace.exp (Complex.I • signedThetaOp H m₀ Δτ))
    (NormedSpace.exp (-(Complex.I • signedThetaOp H m₀ Δτ)))

omit [Fintype ι] [DecidableEq ι] in
/-- `kappa m₀ = 1` when `1 / √2 < m₀`. -/
theorem kappa_eq_one_of_gt {m₀ : ℝ} (h : 1 / Real.sqrt 2 < m₀) : kappa m₀ = 1 := by
  unfold kappa; rw [ite_eq_left_iff]; intro hn; exact absurd h hn

omit [Fintype ι] [DecidableEq ι] in
/-- `kappa m₀ = -1` when `m₀ ≤ 1 / √2`. -/
theorem kappa_eq_neg_one_of_le {m₀ : ℝ} (h : m₀ ≤ 1 / Real.sqrt 2) : kappa m₀ = -1 := by
  unfold kappa; rw [ite_eq_right_iff]; intro hn; exact absurd hn (not_lt.mpr h)

omit [Fintype ι] [DecidableEq ι] in
/-- `kappa m₀` is either `1` or `-1`. -/
theorem kappa_eq_one_or_neg_one (m₀ : ℝ) : kappa m₀ = 1 ∨ kappa m₀ = -1 := by
  unfold kappa; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- Formula for `thetaScalar μ`. -/
theorem thetaScalar_eq (μ : ℝ) :
    thetaScalar μ = Real.arccos ((μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2) := by rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Formula for `signedThetaScalar μ`. -/
theorem signedThetaScalar_eq (μ : ℝ) :
    signedThetaScalar μ = Real.arcsin μ - Real.pi / 4 := by rfl

/-- Formula for `iteOp H m₀ Δτ`. -/
theorem iteOp_eq (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    iteOp H m₀ Δτ = (m₀ : ℂ) • NormedSpace.exp (-(Δτ • H)) := by rfl

/-- Formula for `signedThetaOp H m₀ Δτ`. -/
theorem signedThetaOp_eq (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    signedThetaOp H m₀ Δτ = cfc signedThetaScalar (iteOp H m₀ Δτ) := by rfl

/-- Formula for `thetaOp H m₀ Δτ`. -/
theorem thetaOp_eq (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    thetaOp H m₀ Δτ = cfc thetaScalar (iteOp H m₀ Δτ) := by rfl

/-- Formula for `exactPiteCircuit H m₀ Δτ`. -/
theorem exactPiteCircuit_eq (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    exactPiteCircuit H m₀ Δτ =
      piteCircuitUnitary
        (NormedSpace.exp (Complex.I • (kappa m₀ • thetaOp H m₀ Δτ)))
        (NormedSpace.exp (-(Complex.I • (kappa m₀ • thetaOp H m₀ Δτ)))) := by rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `kappa m₀ ^ 2 = 1`. -/
theorem kappa_sq (m₀ : ℝ) : kappa m₀ ^ 2 = 1 := by
  unfold kappa
  split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
/-- `|kappa m₀| = 1`. -/
theorem abs_kappa (m₀ : ℝ) : |kappa m₀| = 1 := by
  unfold kappa
  split_ifs <;> norm_num

/-- `iteOp H m₀ Δτ` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_iteOp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ) :
    (iteOp H m₀ Δτ).IsHermitian := by
  unfold iteOp
  have h1 : (-(Δτ • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all Δτ)).neg
  have h2 : (NormedSpace.exp (-(Δτ • H))).IsHermitian := h1.exp
  rw [ofReal_smul_matrix]
  exact h2.smul (IsSelfAdjoint.all m₀)

/-- `iteOp H m₀ Δτ` as a real functional calculus of `H`:
`iteOp H m₀ Δτ = cfc (fun ε ↦ m₀ * exp (-Δτ * ε)) H`. -/
theorem iteOp_eq_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ) :
    iteOp H m₀ Δτ = cfc (fun ε : ℝ ↦ m₀ * Real.exp (-(Δτ * ε))) H := by
  have hsmul : -(Δτ • H) = ((-Δτ : ℝ) : ℂ) • H := by
    rw [ofReal_smul_matrix, neg_smul]
  have h2 : NormedSpace.exp (-(Δτ • H)) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ Complex.exp (((-Δτ : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) := by
    rw [hsmul]
    exact exp_smul_eq_conjStarAlgAut hH ((-Δτ : ℝ) : ℂ)
  rw [iteOp, h2, hH.cfc_eq, Matrix.IsHermitian.cfc, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    simp only [neg_mul]
  · simp [hij]

/-- `iteOp H m₀ Δτ` is positive definite when `H` is Hermitian and `m₀ > 0`. -/
theorem iteOp_posDef {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (Δτ : ℝ) : (iteOp H m₀ Δτ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iteOp hH m₀ Δτ, fun x hx ↦ ?_⟩
  rw [iteOp_eq_cfc hH m₀ Δτ, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set y : ι → ℂ := star U *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy
    apply hx
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    calc x = (1 : Matrix ι ι ℂ) *ᵥ x := (one_mulVec x).symm
      _ = (U * star U) *ᵥ x := by rw [hUU]
      _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy, Matrix.mulVec_zero]
  have hex : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy_ne
  obtain ⟨j₀, hj₀⟩ := hex
  have hquad :
      star x ⬝ᵥ
        ((U * Matrix.diagonal (RCLike.ofReal ∘ (fun ε : ℝ ↦ m₀ * Real.exp (-(Δτ * ε))) ∘
          hH.eigenvalues) * star U) *ᵥ x) =
      ∑ j : ι, ((m₀ * Real.exp (-(Δτ * hH.eigenvalues j)) * Complex.normSq (y j) : ℝ) : ℂ) := by
    have hsy : star x ᵥ* U = star y := by
      have hy_def : y = Uᴴ *ᵥ x := rfl
      rw [hy_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hsy, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [y, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.star_def]
    have hcm : (starRingEnd ℂ) ((star U *ᵥ x) j) * (star U *ᵥ x) j =
        (Complex.normSq ((star U *ᵥ x) j) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    calc (starRingEnd ℂ) ((star U *ᵥ x) j) *
          ((m₀ : ℂ) * (Real.exp (-(Δτ * hH.eigenvalues j)) : ℂ) * (star U *ᵥ x) j)
        = (m₀ : ℂ) * (Real.exp (-(Δτ * hH.eigenvalues j)) : ℂ) *
            ((starRingEnd ℂ) ((star U *ᵥ x) j) * (star U *ᵥ x) j) := by ring
      _ = (m₀ : ℂ) * (Real.exp (-(Δτ * hH.eigenvalues j)) : ℂ) *
            (Complex.normSq ((star U *ᵥ x) j) : ℂ) := by rw [hcm]
  rw [hquad, ← Complex.ofReal_sum]
  have hsum_pos :
      0 < ∑ j : ι, m₀ * Real.exp (-(Δτ * hH.eigenvalues j)) * Complex.normSq (y j) := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact mul_nonneg (mul_nonneg hm₀.le (Real.exp_pos _).le) (Complex.normSq_nonneg _)
    · exact mul_pos (mul_pos hm₀ (Real.exp_pos _)) (Complex.normSq_pos.mpr hj₀)
  exact RCLike.ofReal_pos.mpr hsum_pos

/-- `thetaOp H m₀ Δτ` is Hermitian. -/
theorem isHermitian_thetaOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    (thetaOp H m₀ Δτ).IsHermitian := by
  unfold thetaOp
  exact (cfc_predicate thetaScalar (iteOp H m₀ Δτ)).isHermitian

/-- `signedThetaOp H m₀ Δτ` is Hermitian. -/
theorem isHermitian_signedThetaOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    (signedThetaOp H m₀ Δτ).IsHermitian := by
  unfold signedThetaOp
  exact (cfc_predicate signedThetaScalar (iteOp H m₀ Δτ)).isHermitian

/-- `exactPiteCircuit H m₀ Δτ` is unitary. -/
theorem exactPiteCircuit_mem_unitaryGroup (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    exactPiteCircuit H m₀ Δτ ∈ unitaryGroup (ι × Bool) ℂ := by
  have hΦ : (kappa m₀ • thetaOp H m₀ Δτ).IsHermitian :=
    (isHermitian_thetaOp H m₀ Δτ).smul (IsSelfAdjoint.all (kappa m₀))
  exact piteCircuitUnitary_mem_unitaryGroup
    (exp_I_smul_mem_unitaryGroup hΦ) (exp_neg_I_smul_mem_unitaryGroup hΦ)

/-- `exactPiteCircuitSigned H m₀ Δτ` is unitary. -/
theorem exactPiteCircuitSigned_mem_unitaryGroup (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) :
    exactPiteCircuitSigned H m₀ Δτ ∈ unitaryGroup (ι × Bool) ℂ := by
  have hΦ : (signedThetaOp H m₀ Δτ).IsHermitian := isHermitian_signedThetaOp H m₀ Δτ
  exact piteCircuitUnitary_mem_unitaryGroup
    (exp_I_smul_mem_unitaryGroup hΦ) (exp_neg_I_smul_mem_unitaryGroup hΦ)

end GenericCircuit

/-! ### Scalar trigonometric lemmas for `thetaScalar` and `signedThetaScalar` -/

/-- For `μ ∈ [0, 1]`, `(μ + √(1 - μ²)) / √2 ∈ [-1, 1]`. -/
theorem abs_add_sqrt_div_sqrt_two_le_one {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    |(μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2| ≤ 1 := by
  have hsq : 1 - μ ^ 2 ≥ 0 := by nlinarith
  have hnonneg : 0 ≤ (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2 := by positivity
  rw [abs_of_nonneg hnonneg, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
  have hle : (μ + Real.sqrt (1 - μ ^ 2)) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have h2 : (μ - Real.sqrt (1 - μ ^ 2)) ^ 2 ≥ 0 := sq_nonneg _
    have h3 : (Real.sqrt (1 - μ ^ 2)) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hsq
    nlinarith
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 - μ ^ 2)]

/-- `cos (thetaScalar μ) = (μ + √(1 - μ²)) / √2` for `μ ∈ [0, 1]`. -/
theorem cos_thetaScalar {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    Real.cos (thetaScalar μ) = (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2 := by
  unfold thetaScalar
  have habs := abs_add_sqrt_div_sqrt_two_le_one h0 h1
  rw [abs_le] at habs
  exact Real.cos_arccos habs.1 habs.2

/-- `sin (thetaScalar μ) = |μ - √(1 - μ²)| / √2` for `μ ∈ [0, 1]` (Appendix A, line 1520). -/
theorem sin_thetaScalar {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    Real.sin (thetaScalar μ) = |μ - Real.sqrt (1 - μ ^ 2)| / Real.sqrt 2 := by
  unfold thetaScalar
  rw [Real.sin_arccos]
  have hsq : 1 - μ ^ 2 ≥ 0 := by nlinarith
  have h1s : (Real.sqrt (1 - μ ^ 2)) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hsq
  have h2s : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : 1 - ((μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2) ^ 2 =
      ((μ - Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2) ^ 2 := by
    rw [div_pow, div_pow, h2s]
    have : (μ + Real.sqrt (1 - μ ^ 2)) ^ 2 + (μ - Real.sqrt (1 - μ ^ 2)) ^ 2 = 2 := by
      nlinarith
    linarith
  rw [hid, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]

/-- `cos (signedThetaScalar μ) = (μ + √(1 - μ²)) / √2` for `μ ∈ [-1, 1]`. -/
theorem cos_signedThetaScalar {μ : ℝ} (h0 : -1 ≤ μ) (h1 : μ ≤ 1) :
    Real.cos (signedThetaScalar μ) = (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2 := by
  unfold signedThetaScalar
  rw [Real.cos_sub, Real.cos_arcsin, Real.sin_arcsin h0 h1,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    exact Real.sq_sqrt (by norm_num)
  rw [hsqrt]
  ring

/-- `sin (signedThetaScalar μ) = (μ - √(1 - μ²)) / √2` for `μ ∈ [-1, 1]`. -/
theorem sin_signedThetaScalar {μ : ℝ} (h0 : -1 ≤ μ) (h1 : μ ≤ 1) :
    Real.sin (signedThetaScalar μ) = (μ - Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2 := by
  unfold signedThetaScalar
  rw [Real.sin_sub, Real.cos_arcsin, Real.sin_arcsin h0 h1,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    exact Real.sq_sqrt (by norm_num)
  rw [hsqrt]
  ring

/-- `signedThetaScalar μ = κ * thetaScalar μ` iff `κ * (μ - √(1 - μ²)) ≥ 0` (for `μ ∈ [0, 1]`,
`κ = ±1`). -/
theorem signedThetaScalar_eq_kappa_mul_thetaScalar {μ κ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1)
    (hκ : κ = 1 ∨ κ = -1) (hside : 0 ≤ κ * (μ - Real.sqrt (1 - μ ^ 2))) :
    signedThetaScalar μ = κ * thetaScalar μ := by
  have hrange : signedThetaScalar μ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
    unfold signedThetaScalar
    have hlo : 0 ≤ Real.arcsin μ := Real.arcsin_nonneg.mpr h0
    have hhi : Real.arcsin μ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two μ
    constructor <;> linarith
  rcases hκ with rfl | rfl
  · simp only [one_mul] at hside ⊢
    have hnonneg : 0 ≤ signedThetaScalar μ := by
      have hs : 0 ≤ Real.sin (signedThetaScalar μ) := by
        rw [sin_signedThetaScalar (by linarith) h1]
        exact div_nonneg hside (Real.sqrt_nonneg 2)
      by_contra hlt
      push Not at hlt
      have hneg : Real.sin (signedThetaScalar μ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hrange.1, Real.pi_pos])
      linarith
    have hlepi : signedThetaScalar μ ≤ Real.pi := by linarith [hrange.2, Real.pi_pos]
    unfold thetaScalar
    rw [← cos_signedThetaScalar (by linarith) h1, Real.arccos_cos hnonneg hlepi]
  · simp only [neg_one_mul] at hside ⊢
    have hnonpos : signedThetaScalar μ ≤ 0 := by
      have hs : Real.sin (signedThetaScalar μ) ≤ 0 := by
        rw [sin_signedThetaScalar (by linarith) h1]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg 2)
      by_contra hgt
      push Not at hgt
      have hpos : 0 < Real.sin (signedThetaScalar μ) :=
        Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hrange.2, Real.pi_pos])
      linarith
    have hlepi : -signedThetaScalar μ ≤ Real.pi := by linarith [hrange.1, Real.pi_pos]
    unfold thetaScalar
    rw [← cos_signedThetaScalar (by linarith) h1, ← Real.cos_neg (signedThetaScalar μ),
      Real.arccos_cos (by linarith) hlepi, neg_neg]

/-! ### Operator trigonometric identities and Exact PITE circuit theorems -/

section ExactPiteTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper: `CFC.sqrt (1 - M ^ 2) = cfc (fun μ ↦ √(1 - μ ^ 2)) M` for Hermitian `M` with
`0 ≤ M` and `M ≤ 1`. -/
theorem cfc_sqrt_one_sub_sq {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hspec : ∀ μ ∈ spectrum ℝ M, 0 ≤ μ ∧ μ ≤ 1) :
    CFC.sqrt (1 - M ^ 2) = cfc (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M := by
  have hMsa : IsSelfAdjoint M := hM
  have h1M : 1 - M ^ 2 = cfc (fun μ : ℝ ↦ 1 - μ ^ 2) M := by
    rw [cfc_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun μ : ℝ ↦ μ ^ 2)
      (hf := continuousOn_const) (hg := (continuous_pow 2).continuousOn),
      cfc_const (1 : ℝ) M, cfc_pow_id (R := ℝ) M 2]
    simp
  have hnonneg : 0 ≤ (1 - M ^ 2) := by
    rw [h1M]
    exact cfc_nonneg fun μ hμ ↦ by
      have ⟨h0, h1⟩ := hspec μ hμ
      nlinarith
  rw [CFC.sqrt_eq_real_sqrt (ha := hnonneg), cfcₙ_eq_cfc, h1M,
    ← cfc_comp (g := Real.sqrt) (f := fun μ : ℝ ↦ 1 - μ ^ 2) M
      (hg := Real.continuous_sqrt.continuousOn)
      (hf := (continuous_const.sub (continuous_pow 2)).continuousOn)]
  rfl

/-- `cos Θ = (M + √(1 - M²)) / √2` (Section 2.1.1, line 253) whenever all eigenvalues of `M`
lie in `[0, 1]`. -/
theorem cfc_cos_thetaOp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ), 0 ≤ μ ∧ μ ≤ 1) :
    cfc Real.cos (thetaOp H m₀ Δτ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (iteOp H m₀ Δτ + CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2)) := by
  have hM : (iteOp H m₀ Δτ).IsHermitian := isHermitian_iteOp hH m₀ Δτ
  have hMsa : IsSelfAdjoint (iteOp H m₀ Δτ) := hM
  set M := iteOp H m₀ Δτ
  rw [thetaOp, ← cfc_comp (g := Real.cos) (f := thetaScalar) M
    (hg := Real.continuous_cos.continuousOn)
    (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
  rw [cfc_sqrt_one_sub_sq hM hspec]
  have hrhs :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (M + cfc (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M) =
      cfc (fun μ : ℝ ↦ (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2) M := by
    rw [ofReal_smul_matrix]
    have hadd : M + cfc (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M =
        cfc (fun μ : ℝ ↦ μ + Real.sqrt (1 - μ ^ 2)) M := by
      rw [cfc_add (f := fun μ : ℝ ↦ μ) (g := fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) (a := M)
        (hf := continuousOn_id)
        (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
        cfc_id' ℝ M]
    rw [hadd, ← cfc_const_mul ((Real.sqrt 2)⁻¹ : ℝ) (fun μ : ℝ ↦ μ + Real.sqrt (1 - μ ^ 2)) M
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
    refine cfc_congr fun μ _ ↦ ?_
    simp [div_eq_inv_mul]
  rw [hrhs]
  refine cfc_congr fun μ hμ ↦ ?_
  have ⟨h0, h1⟩ := hspec μ hμ
  exact cos_thetaScalar h0 h1

/-- `sin Θ = κ (M - √(1 - M²)) / √2` (Section 2.1.1, line 259) under the sharp spectral
same-side condition `0 ≤ κ (μ - √(1 - μ²))` for every eigenvalue `μ` of `M`. -/
theorem cfc_sin_thetaOp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ),
      0 ≤ μ ∧ μ ≤ 1 ∧ 0 ≤ kappa m₀ * (μ - Real.sqrt (1 - μ ^ 2))) :
    cfc Real.sin (thetaOp H m₀ Δτ) =
      (((kappa m₀ / Real.sqrt 2) : ℝ) : ℂ) •
        (iteOp H m₀ Δτ - CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2)) := by
  have hM : (iteOp H m₀ Δτ).IsHermitian := isHermitian_iteOp hH m₀ Δτ
  have hMsa : IsSelfAdjoint (iteOp H m₀ Δτ) := hM
  set M := iteOp H m₀ Δτ
  have hspec01 : ∀ μ ∈ spectrum ℝ M, 0 ≤ μ ∧ μ ≤ 1 :=
    fun μ hμ ↦ ⟨(hspec μ hμ).1, (hspec μ hμ).2.1⟩
  rw [thetaOp, ← cfc_comp (g := Real.sin) (f := thetaScalar) M
    (hg := Real.continuous_sin.continuousOn)
    (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
  rw [cfc_sqrt_one_sub_sq hM hspec01]
  have hrhs :
      (((kappa m₀ / Real.sqrt 2) : ℝ) : ℂ) • (M - cfc (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M) =
      cfc (fun μ : ℝ ↦ (kappa m₀ / Real.sqrt 2) * (μ - Real.sqrt (1 - μ ^ 2))) M := by
    rw [ofReal_smul_matrix]
    have hsub : M - cfc (fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) M =
        cfc (fun μ : ℝ ↦ μ - Real.sqrt (1 - μ ^ 2)) M := by
      rw [cfc_sub (f := fun μ : ℝ ↦ μ) (g := fun μ : ℝ ↦ Real.sqrt (1 - μ ^ 2)) (a := M)
        (hf := continuousOn_id)
        (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
        cfc_id' ℝ M]
    rw [hsub, ← cfc_const_mul (kappa m₀ / Real.sqrt 2) (fun μ : ℝ ↦ μ - Real.sqrt (1 - μ ^ 2)) M
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
  rw [hrhs]
  refine cfc_congr fun μ hμ ↦ ?_
  have ⟨h0, h1, hside⟩ := hspec μ hμ
  rw [Function.comp_apply, sin_thetaScalar h0 h1]
  have hκ : kappa m₀ = 1 ∨ kappa m₀ = -1 := by
    unfold kappa; split_ifs <;> simp
  rcases hκ with hκ1 | hκm
  · rw [hκ1] at hside ⊢
    rw [abs_of_nonneg (by linarith)]
    ring
  · rw [hκm] at hside ⊢
    rw [abs_of_nonpos (by linarith)]
    ring

/-- Under the spectral same-side condition, `signedThetaOp H m₀ Δτ = κ • thetaOp H m₀ Δτ`. -/
theorem signedThetaOp_eq_kappa_smul_thetaOp {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (m₀ Δτ : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ),
      0 ≤ μ ∧ μ ≤ 1 ∧ 0 ≤ kappa m₀ * (μ - Real.sqrt (1 - μ ^ 2))) :
    signedThetaOp H m₀ Δτ = kappa m₀ • thetaOp H m₀ Δτ := by
  have hM : (iteOp H m₀ Δτ).IsHermitian := isHermitian_iteOp hH m₀ Δτ
  have hMsa : IsSelfAdjoint (iteOp H m₀ Δτ) := hM
  rw [signedThetaOp, thetaOp, ← cfc_const_mul (kappa m₀) thetaScalar (iteOp H m₀ Δτ)
    (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
  refine cfc_congr fun μ hμ ↦ ?_
  have ⟨h0, h1, hside⟩ := hspec μ hμ
  have hκ : kappa m₀ = 1 ∨ kappa m₀ = -1 := by unfold kappa; split_ifs <;> simp
  exact signedThetaScalar_eq_kappa_mul_thetaScalar h0 h1 hκ hside

/-- **Global Exact PITE Theorem (Eq. (3) via `signedThetaOp`)**:
For any Hermitian Hamiltonian `H` and any `m₀, Δτ` such that `spectrum ℝ (iteOp H m₀ Δτ) ⊆ [0, 1]`,
`exactPiteCircuitSigned H m₀ Δτ` maps `|ψ⟩ ⊗ |0⟩` to
`M |ψ⟩ ⊗ |0⟩ + √(1 - M²) |ψ⟩ ⊗ |1⟩` without any same-side restriction on `1/√2`. -/
theorem exactPiteCircuitSigned_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ), 0 ≤ μ ∧ μ ≤ 1)
    (ψ : EuclideanSpace ℂ ι) :
    exactPiteCircuitSigned H m₀ Δτ *ᵥ (prodState ψ (ket false)).ofLp =
      (prodState (WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ ψ.ofLp)) (ket false) +
       prodState (WithLp.toLp 2 (CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2) *ᵥ ψ.ofLp))
         (ket true)).ofLp := by
  have hM : (iteOp H m₀ Δτ).IsHermitian := isHermitian_iteOp hH m₀ Δτ
  have hMsa : IsSelfAdjoint (iteOp H m₀ Δτ) := hM
  have hΦ : (signedThetaOp H m₀ Δτ).IsHermitian := isHermitian_signedThetaOp H m₀ Δτ
  rw [exactPiteCircuitSigned, piteCircuitUnitary_exp_apply hΦ]
  have hcos : cfc Real.cos (signedThetaOp H m₀ Δτ) =
      cfc (fun μ : ℝ ↦ (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2) (iteOp H m₀ Δτ) := by
    rw [signedThetaOp, ← cfc_comp (g := Real.cos) (f := signedThetaScalar) (iteOp H m₀ Δτ)
      (hg := Real.continuous_cos.continuousOn)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
    refine cfc_congr fun μ hμ ↦ ?_
    exact cos_signedThetaScalar (by linarith [(hspec μ hμ).1]) (hspec μ hμ).2
  have hsin : cfc Real.sin (signedThetaOp H m₀ Δτ) =
      cfc (fun μ : ℝ ↦ (μ - Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2) (iteOp H m₀ Δτ) := by
    rw [signedThetaOp, ← cfc_comp (g := Real.sin) (f := signedThetaScalar) (iteOp H m₀ Δτ)
      (hg := Real.continuous_sin.continuousOn)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
    refine cfc_congr fun μ hμ ↦ ?_
    exact sin_signedThetaScalar (by linarith [(hspec μ hμ).1]) (hspec μ hμ).2
  have hplus :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (cfc Real.cos (signedThetaOp H m₀ Δτ) + cfc Real.sin (signedThetaOp H m₀ Δτ)) =
      iteOp H m₀ Δτ := by
    rw [hcos, hsin, ← cfc_add (hf := continuousOn_iff_continuous_domRestrict.mpr
        continuous_of_discreteTopology)
      (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
      ofReal_smul_matrix, ← cfc_const_mul ((Real.sqrt 2)⁻¹ : ℝ)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
    have hid : cfc (fun x : ℝ ↦ (Real.sqrt 2)⁻¹ *
        ((x + Real.sqrt (1 - x ^ 2)) / Real.sqrt 2 + (x - Real.sqrt (1 - x ^ 2)) / Real.sqrt 2))
        (iteOp H m₀ Δτ) = cfc (id : ℝ → ℝ) (iteOp H m₀ Δτ) := by
      refine cfc_congr fun μ _ ↦ ?_
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      simp only [id]
      field_simp [hne]
      rw [h2]
      ring
    rw [hid, cfc_id ℝ (iteOp H m₀ Δτ)]
  have hminus :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (cfc Real.cos (signedThetaOp H m₀ Δτ) - cfc Real.sin (signedThetaOp H m₀ Δτ)) =
      CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2) := by
    rw [hcos, hsin, ← cfc_sub (hf := continuousOn_iff_continuous_domRestrict.mpr
        continuous_of_discreteTopology)
      (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
      ofReal_smul_matrix, ← cfc_const_mul ((Real.sqrt 2)⁻¹ : ℝ)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
      cfc_sqrt_one_sub_sq hM hspec]
    refine cfc_congr fun μ _ ↦ ?_
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]
    rw [h2]
    ring
  rw [hplus, hminus]

/-- **Exact PITE Circuit Theorem (Eq. (3), `whole_state_before_measurement`)**:
Under the sharp spectral same-side hypothesis (`0 ≤ μ ≤ 1` and `0 ≤ κ (μ - √(1 - μ²))` for all
eigenvalues `μ` of `M`), the literal `exactPiteCircuit H m₀ Δτ` using `κ Θ` maps `|ψ⟩ ⊗ |0⟩` to
`M |ψ⟩ ⊗ |0⟩ + √(1 - M²) |ψ⟩ ⊗ |1⟩`. -/
theorem exactPiteCircuit_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ),
      0 ≤ μ ∧ μ ≤ 1 ∧ 0 ≤ kappa m₀ * (μ - Real.sqrt (1 - μ ^ 2)))
    (ψ : EuclideanSpace ℂ ι) :
    exactPiteCircuit H m₀ Δτ *ᵥ (prodState ψ (ket false)).ofLp =
      (prodState (WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ ψ.ofLp)) (ket false) +
       prodState (WithLp.toLp 2 (CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2) *ᵥ ψ.ofLp))
         (ket true)).ofLp := by
  have hEq : kappa m₀ • thetaOp H m₀ Δτ = signedThetaOp H m₀ Δτ :=
    (signedThetaOp_eq_kappa_smul_thetaOp hH m₀ Δτ hspec).symm
  unfold exactPiteCircuit
  rw [hEq]
  exact exactPiteCircuitSigned_apply hH m₀ Δτ
    (fun μ hμ ↦ ⟨(hspec μ hμ).1, (hspec μ hμ).2.1⟩) ψ

/-- Automatic spectral same-side condition for `0 < m₀ < 1/√2`, `H ≥ 0`, and `Δτ ≥ 0`:
for this parameter regime, the literal Eq. (1) `Θ` works for arbitrarily large `Δτ ≥ 0`. -/
theorem spectrum_iteOp_same_side_of_lt_inv_sqrt_two {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {m₀ Δτ : ℝ} (hm₀_pos : 0 < m₀) (hm₀_lt : m₀ < 1 / Real.sqrt 2) (hΔτ : 0 ≤ Δτ) :
    ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ),
      0 ≤ μ ∧ μ ≤ 1 ∧ 0 ≤ kappa m₀ * (μ - Real.sqrt (1 - μ ^ 2)) := by
  intro μ hμ
  rw [iteOp_eq_cfc hH.isHermitian m₀ Δτ,
    cfc_map_spectrum (R := ℝ) (f := fun ε : ℝ ↦ m₀ * Real.exp (-(Δτ * ε))) (a := H)
      (ha := hH.isHermitian.isSelfAdjoint)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)] at hμ
  rcases hμ with ⟨ε, hε, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hε
    rcases hε with ⟨j, rfl⟩
    exact hH.eigenvalues_nonneg j
  have hexp_le : Real.exp (-(Δτ * ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hμ_pos : 0 ≤ m₀ * Real.exp (-(Δτ * ε)) := mul_nonneg hm₀_pos.le (Real.exp_pos _).le
  have hμ_lt : m₀ * Real.exp (-(Δτ * ε)) < 1 / Real.sqrt 2 := by
    calc m₀ * Real.exp (-(Δτ * ε)) ≤ m₀ * 1 := by gcongr
    _ = m₀ := mul_one m₀
    _ < 1 / Real.sqrt 2 := hm₀_lt
  have hinv_lt_one : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hμ_le1 : m₀ * Real.exp (-(Δτ * ε)) ≤ 1 := le_of_lt (hμ_lt.trans hinv_lt_one)
  have hκ : kappa m₀ = -1 := by
    unfold kappa
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (not_lt.mpr hm₀_lt.le)
  have hsq : (m₀ * Real.exp (-(Δτ * ε))) ^ 2 < 1 / 2 := by
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hμ_pos, hμ_lt, h2]
  have hle_sqrt : m₀ * Real.exp (-(Δτ * ε)) ≤ Real.sqrt (1 - (m₀ * Real.exp (-(Δτ * ε))) ^ 2) := by
    rw [Real.le_sqrt hμ_pos (by nlinarith)]
    linarith
  refine ⟨hμ_pos, hμ_le1, ?_⟩
  rw [hκ]
  linarith

/-! ### Born-rule success probability, post-measurement state, and multi-step survival -/

/-- Exact PITE success probability for measuring ancilla `|0⟩` (Section 2.1.1, line 317):
`P₀ = ‖M |ψ⟩‖² = ⟨ψ | M² | ψ⟩`. -/
theorem exactPite_successProb {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ)
    (hspec : ∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ), 0 ≤ μ ∧ μ ≤ 1)
    (ψ : EuclideanSpace ℂ ι) :
    let Ψ : EuclideanSpace ℂ (ι × Bool) :=
      WithLp.toLp 2 (exactPiteCircuitSigned H m₀ Δτ *ᵥ (prodState ψ (ket false)).ofLp)
    measureProb Ψ (Finset.univ.filter fun p : ι × Bool ↦ p.2 = false) =
      ‖WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ ψ.ofLp)‖ ^ 2 ∧
    ((measureProb Ψ (Finset.univ.filter fun p : ι × Bool ↦ p.2 = false) : ℝ) : ℂ) =
      star ψ.ofLp ⬝ᵥ ((iteOp H m₀ Δτ ^ 2) *ᵥ ψ.ofLp) := by
  intro Ψ
  have hΨ : Ψ.ofLp =
      (prodState (WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ ψ.ofLp)) (ket false) +
       prodState (WithLp.toLp 2 (CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2) *ᵥ ψ.ofLp))
         (ket true)).ofLp := exactPiteCircuitSigned_apply hH m₀ Δτ hspec ψ
  have hprob : measureProb Ψ (Finset.univ.filter fun p : ι × Bool ↦ p.2 = false) =
      ‖WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ ψ.ofLp)‖ ^ 2 := by
    rw [measureProb, EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ x ∈ Finset.univ.filter (fun p : ι × Bool ↦ p.2 = false), ‖Ψ.ofLp x‖ ^ 2 =
        ∑ i : ι, ‖Ψ.ofLp (i, false)‖ ^ 2 := by
      refine Finset.sum_nbij (fun p : ι × Bool ↦ p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ p.1
      · intro p₁ hp₁ p₂ hp₂ h12
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h12 (hp₁.trans hp₂.symm)
      · intro i _
        exact ⟨(i, false), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [show p = (p.1, false) from Prod.ext rfl hp]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hΨ]
    simp [PiLp.add_apply, prodState_apply, ket_apply]
  refine ⟨hprob, ?_⟩
  rw [hprob, EuclideanSpace.norm_sq_eq]
  have hM : (iteOp H m₀ Δτ).IsHermitian := isHermitian_iteOp hH m₀ Δτ
  have hnorm_inner :
      ((∑ i : ι, ‖(iteOp H m₀ Δτ *ᵥ ψ.ofLp) i‖ ^ 2 : ℝ) : ℂ) =
        star (iteOp H m₀ Δτ *ᵥ ψ.ofLp) ⬝ᵥ (iteOp H m₀ Δτ *ᵥ ψ.ofLp) := by
    rw [Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [hnorm_inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hM.eq, ← sq, Matrix.dotProduct_mulVec]

/-- Iterated normalized exact PITE state after `k` consecutive successful ancilla-`0` steps:
`|ψ_k⟩ = M^k |ψ⟩ / ‖M^k |ψ⟩‖`. -/
def exactPiteIterState (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) (ψ : EuclideanSpace ℂ ι) (k : ℕ) :
    EuclideanSpace ℂ ι :=
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 ((iteOp H m₀ Δτ ^ k) *ᵥ ψ.ofLp)
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- Multi-step survival probability after `n_steps` consecutive successful PITE measurements
(Section 2.1.2, lines 483–487):
`∏_{k = 0}^{n_steps - 1} ‖M |ψ_k⟩‖² = ⟨ψ | M^(2 n_steps) | ψ⟩` for unit input `‖ψ‖ = 1`. -/
theorem exactPite_multiStep_survivalProb {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m₀ : ℝ}
    (hm₀ : 0 < m₀) (Δτ : ℝ) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (nSteps : ℕ) :
    ((∏ k ∈ Finset.range nSteps,
        ‖WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ (exactPiteIterState H m₀ Δτ ψ k).ofLp)‖ ^ 2 : ℝ) : ℂ) =
      star ψ.ofLp ⬝ᵥ ((iteOp H m₀ Δτ ^ (2 * nSteps)) *ᵥ ψ.ofLp) := by
  have hM : (iteOp H m₀ Δτ).IsHermitian := isHermitian_iteOp hH m₀ Δτ
  have hMpos : (iteOp H m₀ Δτ).PosDef := iteOp_posDef hH hm₀ Δτ
  have hMdet : (iteOp H m₀ Δτ).det ≠ 0 := ne_of_gt hMpos.det_pos
  have hMk_ne : ∀ k : ℕ,
      (WithLp.toLp 2 ((iteOp H m₀ Δτ ^ k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ι) ≠ 0 := by
    intro k hk
    have hvec : (iteOp H m₀ Δτ ^ k) *ᵥ ψ.ofLp = 0 := by
      simpa using congrArg WithLp.ofLp hk
    have hdetk : (iteOp H m₀ Δτ ^ k).det ≠ 0 := by
      rw [Matrix.det_pow]; exact pow_ne_zero k hMdet
    have hinv : IsUnit (iteOp H m₀ Δτ ^ k) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetk)
    obtain ⟨U, hU⟩ := hinv
    have hψ0 : ψ.ofLp = 0 := by
      calc ψ.ofLp = (U⁻¹ : Matrix ι ι ℂ) *ᵥ ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp) := by
            rw [Matrix.mulVec_mulVec]; simp
      _ = (U⁻¹ : Matrix ι ι ℂ) *ᵥ 0 := by rw [hU, hvec]
      _ = 0 := Matrix.mulVec_zero _
    have hψ_zero : ψ = 0 := by ext i; exact congrFun hψ0 i
    rw [hψ_zero, norm_zero] at hψ
    norm_num at hψ
  have hprod :
      ∏ k ∈ Finset.range nSteps,
        ‖WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ (exactPiteIterState H m₀ Δτ ψ k).ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2 ((iteOp H m₀ Δτ ^ nSteps) *ᵥ ψ.ofLp)‖ ^ 2 := by
    induction nSteps with
    | zero =>
      simp [hψ]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      set vk : EuclideanSpace ℂ ι := WithLp.toLp 2 ((iteOp H m₀ Δτ ^ k) *ᵥ ψ.ofLp)
      have hvk_ne : ‖vk‖ ≠ 0 := norm_ne_zero_iff.mpr (hMk_ne k)
      have hstep :
          (WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ (exactPiteIterState H m₀ Δτ ψ k).ofLp) :
            EuclideanSpace ℂ ι) =
          ((‖vk‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 ((iteOp H m₀ Δτ ^ (k + 1)) *ᵥ ψ.ofLp) := by
        ext i
        change (iteOp H m₀ Δτ *ᵥ (exactPiteIterState H m₀ Δτ ψ k).ofLp) i =
          ((‖vk‖⁻¹ : ℝ) : ℂ) * ((iteOp H m₀ Δτ ^ (k + 1)) *ᵥ ψ.ofLp) i
        have hof : (exactPiteIterState H m₀ Δτ ψ k).ofLp =
            ((‖vk‖⁻¹ : ℝ) : ℂ) • ((iteOp H m₀ Δτ ^ k) *ᵥ ψ.ofLp) := rfl
        rw [hof, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, pow_succ']
      rw [hstep, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow,
        inv_pow]
      field_simp [hvk_ne]
  rw [hprod, EuclideanSpace.norm_sq_eq]
  have hnorm_inner :
      ((∑ i : ι, ‖((iteOp H m₀ Δτ ^ nSteps) *ᵥ ψ.ofLp) i‖ ^ 2 : ℝ) : ℂ) =
        star ((iteOp H m₀ Δτ ^ nSteps) *ᵥ ψ.ofLp) ⬝ᵥ ((iteOp H m₀ Δτ ^ nSteps) *ᵥ ψ.ofLp) := by
    rw [Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hMk_herm : (iteOp H m₀ Δτ ^ nSteps).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hM.eq]
  rw [hnorm_inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hMk_herm.eq, ← pow_add, two_mul, Matrix.dotProduct_mulVec]

/-! ### Symmetry / parity invariance and ground-state convergence -/

/-- Any matrix `P` commuting with `H` commutes with `iteOp H m₀ Δτ`. -/
theorem iteOp_commute_of_commute {H P : Matrix ι ι ℂ} (hcomm : Commute P H) (m₀ Δτ : ℝ) :
    Commute P (iteOp H m₀ Δτ) := by
  unfold iteOp
  have h1 : Commute P (-(Δτ • H)) := (hcomm.smul_right Δτ).neg_right
  have h2 : Commute P (NormedSpace.exp (-(Δτ • H))) := h1.exp_right
  exact h2.smul_right (m₀ : ℂ)

/-- Any symmetry `P` commuting with `H` preserves every `c`-eigenspace of `P` under `iteOp H m₀ Δτ`
(e.g. odd-parity preservation in Appendix E, line 1900). -/
theorem iteOp_preserves_eigenspace {H P : Matrix ι ι ℂ} (hcomm : Commute P H) (m₀ Δτ : ℝ)
    {c : ℂ} {ψ : ι → ℂ} (hψ : P *ᵥ ψ = c • ψ) :
    P *ᵥ (iteOp H m₀ Δτ *ᵥ ψ) = c • (iteOp H m₀ Δτ *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, (iteOp_commute_of_commute hcomm m₀ Δτ).eq, ← Matrix.mulVec_mulVec,
    hψ, Matrix.mulVec_smul]

/-- Ground-state projection convergence of imaginary-time evolution (Section 1, line 145):
rescaling `exp(-β H)` by `exp(β E₀)` where `E₀ = sInf (spectrum ℝ H)` converges as `β → ∞` to the
spectral projection `cfc (Set.indicator {E₀} 1) H` onto the ground-state eigenspace. -/
theorem exactPite_tendsto_groundProjection {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (β * sInf (spectrum ℝ H)) • NormedSpace.exp (-(β • H)))
      Filter.atTop
      (nhds (cfc (Set.indicator {sInf (spectrum ℝ H)} (1 : ℝ → ℝ)) H)) :=
  TauCeti.tendsto_exp_mul_sInf_smul_exp_neg_smul hH.isSelfAdjoint Matrix.finite_real_spectrum

end ExactPiteTheorems

/-! ### Case-1 Counterexample for literal Eq. (1) `Θ` when `m₀ > 1/√2` crosses `1/√2` -/

/-- Counterexample Hamiltonian `H = diag(0, 1)` on `Bool`. -/
def counterexampleH : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then (1 : ℂ) else 0

/-- `counterexampleH` is Hermitian. -/
theorem counterexampleH_isHermitian : counterexampleH.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [counterexampleH]

/-- Real functional calculus of a real diagonal matrix acts entrywise on the diagonal. -/
theorem cfc_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Matrix.diagonal (fun i : ι ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i : ι ↦ (f (d i) : ℂ)) := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i : ι ↦ (d i : ℂ))
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDsa : IsSelfAdjoint D := hD
  have hmem : ∀ i : ι, d i ∈ spectrum ℝ D := by
    intro i
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have hsub : d i • (1 : Matrix ι ι ℂ) - D =
        Matrix.diagonal (fun j : ι ↦ ((d i - d j : ℝ) : ℂ)) := by
      ext j k
      by_cases hjk : j = k
      · subst hjk; simp [D, Complex.real_smul]
      · simp [D, hjk]
    rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not,
      Finset.prod_eq_zero_iff]
    exact ⟨i, Finset.mem_univ i, by simp⟩
  have hcont : ContinuousOn f (spectrum ℝ D) :=
    continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology
  let φ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun g ↦ Matrix.diagonal fun i ↦ (g ⟨d i, hmem i⟩ : ℂ)
      map_one' := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      map_mul' := fun g₁ g₂ ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      map_zero' := by ext i j; simp
      map_add' := fun g₁ g₂ ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      commutes' := fun r ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]
        · simp [Algebra.algebraMap_eq_smul_one, h]
      map_star' := fun g ↦ by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h] }
  have hφ_cont : Continuous φ := by
    change Continuous fun g : C(spectrum ℝ D, ℝ) ↦
      Matrix.diagonal fun i ↦ (g ⟨d i, hmem i⟩ : ℂ)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (by fun_prop)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  have hφ_id : φ (.restrict (spectrum ℝ D) (.id ℝ)) = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [φ, D]
    · simp [φ, D, h]
  have heq := cfcHom_eq_of_continuous_of_map_id hDsa φ hφ_cont hφ_id
  rw [cfc_apply f D hDsa hcont, heq]
  rfl

/-- **Case-1 Counterexample (`def_Theta`, Section 2.1.1 / Appendix A)**:
For `m₀ = 4/5 ∈ (1/√2, 1)` (the paper's own parameter from Section 3.1 / Fig. 4, giving `κ = +1`),
`H = diag(0, 1)`, and `Δτ = 1`, all eigenvalues of `M = m₀ exp(-H Δτ)` lie in `(0, 1)`, yet the
excited-state eigenvalue `μ₁ = (4/5) e⁻¹ < 1/√2`, so the literal identity
`sin Θ = κ (M - √(1 - M²)) / √2` fails. -/
theorem thetaOp_sin_counterexample :
    let m₀ : ℝ := 4 / 5
    let Δτ : ℝ := 1
    0 < m₀ ∧ m₀ < 1 ∧ m₀ ≠ 1 / Real.sqrt 2 ∧
    (∀ μ ∈ spectrum ℝ (iteOp counterexampleH m₀ Δτ), 0 < μ ∧ μ < 1) ∧
    cfc Real.sin (thetaOp counterexampleH m₀ Δτ) ≠
      (((kappa m₀ / Real.sqrt 2) : ℝ) : ℂ) •
        (iteOp counterexampleH m₀ Δτ - CFC.sqrt (1 - (iteOp counterexampleH m₀ Δτ) ^ 2)) := by
  intro m₀ Δτ
  have hsqrt2_gt : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hinv_lt : 1 / Real.sqrt 2 < m₀ := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ hpos]
    dsimp only [m₀]
    nlinarith
  have hm0_ne : m₀ ≠ 1 / Real.sqrt 2 := ne_of_gt hinv_lt
  have hMdiag : iteOp counterexampleH m₀ Δτ =
      Matrix.diagonal (fun b : Bool ↦ ((if b then m₀ * Real.exp (-1) else m₀ : ℝ) : ℂ)) := by
    rw [iteOp]
    have harg : -(Δτ • counterexampleH) =
        Matrix.diagonal (fun b : Bool ↦ if b then (-1 : ℂ) else 0) := by
      ext b c
      cases b <;> cases c <;> simp [Δτ, counterexampleH]
    rw [harg, Matrix.exp_diagonal]
    ext b c
    cases b <;> cases c <;>
      simp [Matrix.smul_apply, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hspec : ∀ μ ∈ spectrum ℝ (iteOp counterexampleH m₀ Δτ), 0 < μ ∧ μ < 1 := by
    intro μ hμ
    rw [iteOp_eq_cfc counterexampleH_isHermitian m₀ Δτ,
      cfc_map_spectrum (R := ℝ) (a := counterexampleH)
        (ha := counterexampleH_isHermitian.isSelfAdjoint)
        (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)] at hμ
    rcases hμ with ⟨ε, hε, rfl⟩
    have hε01 : ε = 0 ∨ ε = 1 := by
      have hsp : spectrum ℝ counterexampleH = {0, 1} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, spectrum.mem_iff,
          Algebra.algebraMap_eq_smul_one]
        have hsub : x • (1 : Matrix Bool Bool ℂ) - counterexampleH =
            Matrix.diagonal (fun b : Bool ↦ ((x - if b then 1 else 0 : ℝ) : ℂ)) := by
          ext b c; cases b <;> cases c <;> simp [counterexampleH, Complex.real_smul]
        rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not,
          Fintype.prod_bool, mul_eq_zero]
        simp only [Bool.false_eq_true, ite_true, ite_false, sub_zero, Complex.ofReal_eq_zero,
          sub_eq_zero]
        tauto
      rw [hsp] at hε
      exact hε
    rcases hε01 with rfl | rfl
    · dsimp only [m₀, Δτ]; norm_num
    · have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      dsimp only [m₀, Δτ]
      constructor <;> nlinarith
  refine ⟨by norm_num, by norm_num, hm0_ne, hspec, ?_⟩
  intro heq
  have hM : (iteOp counterexampleH m₀ Δτ).IsHermitian :=
    isHermitian_iteOp counterexampleH_isHermitian m₀ Δτ
  have hMsa : IsSelfAdjoint (iteOp counterexampleH m₀ Δτ) := hM
  have hκ : kappa m₀ = 1 := by
    unfold kappa
    rw [ite_eq_left_iff]
    intro h
    exact absurd hinv_lt h
  have hspec01 : ∀ μ ∈ spectrum ℝ (iteOp counterexampleH m₀ Δτ), 0 ≤ μ ∧ μ ≤ 1 :=
    fun μ hμ ↦ ⟨(hspec μ hμ).1.le, (hspec μ hμ).2.le⟩
  have hdiag_cfc : ∀ f : ℝ → ℝ,
      cfc f (iteOp counterexampleH m₀ Δτ) =
        Matrix.diagonal (fun b : Bool ↦ ((f (if b then m₀ * Real.exp (-1) else m₀) : ℝ) : ℂ)) := by
    intro f
    rw [hMdiag]
    exact cfc_diagonal_ofReal f (fun b : Bool ↦ if b then m₀ * Real.exp (-1) else m₀)
  have hlhs_tt : (cfc Real.sin (thetaOp counterexampleH m₀ Δτ)) true true =
      ((Real.sin (thetaScalar (m₀ * Real.exp (-1))) : ℝ) : ℂ) := by
    rw [thetaOp, ← cfc_comp (g := Real.sin) (f := thetaScalar) (iteOp counterexampleH m₀ Δτ)
      (hg := Real.continuous_sin.continuousOn)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
      hdiag_cfc]
    simp
  have hrhs_tt :
      ((((kappa m₀ / Real.sqrt 2) : ℝ) : ℂ) •
        (iteOp counterexampleH m₀ Δτ - CFC.sqrt (1 - (iteOp counterexampleH m₀ Δτ) ^ 2)))
        true true =
      (((1 / Real.sqrt 2) * (m₀ * Real.exp (-1) - Real.sqrt (1 - (m₀ * Real.exp (-1)) ^ 2)) : ℝ) :
        ℂ) := by
    rw [cfc_sqrt_one_sub_sq hM hspec01, hdiag_cfc, hMdiag, hκ]
    simp [Matrix.smul_apply]
  have htt := congrFun (congrFun heq true) true
  rw [hlhs_tt, hrhs_tt] at htt
  have httR : Real.sin (thetaScalar (m₀ * Real.exp (-1))) =
      (1 / Real.sqrt 2) * (m₀ * Real.exp (-1) - Real.sqrt (1 - (m₀ * Real.exp (-1)) ^ 2)) :=
    Complex.ofReal_injective htt
  set μ₁ : ℝ := m₀ * Real.exp (-1)
  have hμ1_pos : 0 ≤ μ₁ := by positivity
  have hexp_lt_half : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  have hμ1_lt_half : μ₁ < 1 / 2 := by
    have hm₀_eq : m₀ = 4 / 5 := rfl
    have : μ₁ = (4 / 5 : ℝ) * Real.exp (-1) := by simp [μ₁, hm₀_eq]
    linarith
  have hμ1_le1 : μ₁ ≤ 1 := by linarith
  have hlt : μ₁ < Real.sqrt (1 - μ₁ ^ 2) := by
    rw [Real.lt_sqrt hμ1_pos]
    nlinarith
  have hsin_pos : 0 < Real.sin (thetaScalar μ₁) := by
    rw [sin_thetaScalar hμ1_pos hμ1_le1]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hlt))) (Real.sqrt_pos.mpr (by norm_num))
  have hrhs_neg : (1 / Real.sqrt 2) * (μ₁ - Real.sqrt (1 - μ₁ ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
  linarith

/-- Concrete non-vacuity witness for `exactPiteCircuit_apply` on a non-diagonal `2 × 2`
Hermitian Hamiltonian `H = I + σ_x` (eigenvalues `0` and `2`, hence `H.PosSemidef`) with
`m₀ = 1/2 ∈ (0, 1/√2)` and `Δτ = 1/4`. -/
theorem exactPiteCircuit_nonvacuous_witness :
    ∃ (H : Matrix Bool Bool ℂ) (m₀ Δτ : ℝ) (ψ : EuclideanSpace ℂ Bool),
      H.IsHermitian ∧ H ≠ Matrix.diagonal (fun b ↦ H b b) ∧
      0 < m₀ ∧ m₀ < 1 ∧ m₀ ≠ 1 / Real.sqrt 2 ∧ 0 < Δτ ∧ ‖ψ‖ = 1 ∧
      (∀ μ ∈ spectrum ℝ (iteOp H m₀ Δτ),
        0 ≤ μ ∧ μ ≤ 1 ∧ 0 ≤ kappa m₀ * (μ - Real.sqrt (1 - μ ^ 2))) ∧
      exactPiteCircuit H m₀ Δτ *ᵥ (prodState ψ (ket false)).ofLp =
        (prodState (WithLp.toLp 2 (iteOp H m₀ Δτ *ᵥ ψ.ofLp)) (ket false) +
         prodState (WithLp.toLp 2 (CFC.sqrt (1 - (iteOp H m₀ Δτ) ^ 2) *ᵥ ψ.ofLp))
           (ket true)).ofLp := by
  let H : Matrix Bool Bool ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hH_psd : H.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext b c; cases b <;> cases c <;> simp [H], fun x ↦ ?_⟩
    have hval : star x ⬝ᵥ (H *ᵥ x) = star (x false + x true) * (x false + x true) := by
      simp [H, dotProduct, Matrix.mulVec]
      ring
    rw [hval]
    exact star_mul_self_nonneg _
  have hH_nondiag : H ≠ Matrix.diagonal (fun b ↦ H b b) := by
    intro h
    have hft := congrFun (congrFun h false) true
    simp [H] at hft
  have hlt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hspec := spectrum_iteOp_same_side_of_lt_inv_sqrt_two hH_psd
    (m₀ := 1 / 2) (Δτ := 1 / 4) (by norm_num) hlt (by norm_num)
  refine ⟨H, 1 / 2, 1 / 4, ket false, hH_psd.isHermitian, hH_nondiag,
    by norm_num, by norm_num, ne_of_lt hlt, by norm_num, norm_ket false, hspec,
    exactPiteCircuit_apply hH_psd.isHermitian (1 / 2) (1 / 4) hspec (ket false)⟩

end Papers.arxiv_2111_12471

end
