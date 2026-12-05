module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2104_11396.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Gates and CP-Rank Gate Laws

This module formalizes the elementary quantum gates and their exact CP-rank preservation and
rank-doubling laws from `arXiv:2104.11396v1` (Sections 2.2 and 3) on `QubitSpace`:

1. Standard single-qubit unitary gates ($H$, $X$, $Z$, $R_k$, $R_y(\theta)$) and computational-basis
   projectors $E_0 = |0\rangle\langle 0|$ and $E_1 = |1\rangle\langle 1|$.
2. Multi-qubit gate operators: local single-qubit gate application `singleQubitGate` (and bundled
   isometry `singleQubitUnitary`), wire swaps `swapQubits`, generalized multi-controlled gates
   `multiControlledGate` (and `multiControlledUnitary`), two-qubit `controlledGate`, and
   `controlOnZeroGate`.
3. Exact CP-rank gate laws (Section 3): local single-qubit gates and `swapQubits` preserve rank-$1$
   states and `cpRank` bounds; `controlledGate` splits any rank-$1$ state into at most two pure
   product states (`eq:CUpsi`), preserves rank $1$ when the control factor is $|0\rangle$ or
   $|1\rangle$, satisfies `cpRank (controlledGate c t U ψ) ≤ 2 * cpRank ψ`, and achieves exact CP
   rank $2$ when both control amplitudes are nonzero and $U a^{(t)}$ is linearly independent of
   $a^{(t)}$ (exemplified by the 2-qubit Bell state `cpRank_bell_state_eq_two`).

All declarations live in `namespace Papers.arxiv_2104_11396` and rely only on standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2104_11396.hadamardMat`, `Papers.arxiv_2104_11396.pauliXComplexMat`,
  `Papers.arxiv_2104_11396.pauliZComplexMat`, `Papers.arxiv_2104_11396.phaseGateMat`,
  `Papers.arxiv_2104_11396.rotYMat`, `Papers.arxiv_2104_11396.projZeroMat`,
  `Papers.arxiv_2104_11396.projOneMat`: standard $2 \times 2$ gates and projectors.
- `Papers.arxiv_2104_11396.singleQubitGate`, `Papers.arxiv_2104_11396.swapQubits`,
  `Papers.arxiv_2104_11396.controlledGate`, `Papers.arxiv_2104_11396.controlOnZeroGate`,
  `Papers.arxiv_2104_11396.multiControlledGate`,
  `Papers.arxiv_2104_11396.ccuControlOnZero_eq_tensor_forms`,
  `Papers.arxiv_2104_11396.ccuControlOnOne_eq_tensor_forms`,
  `Papers.arxiv_2104_11396.ccu_solid_dot_ne_eq26`: multi-qubit gate operators on `QubitSpace n`
  and 3-qubit CCU tensor decompositions.
- `Papers.arxiv_2104_11396.cpRank_singleQubitGate_le`,
  `Papers.arxiv_2104_11396.cpRank_swapQubits`,
  `Papers.arxiv_2104_11396.controlledGate_pureQubitState`,
  `Papers.arxiv_2104_11396.cpRank_controlledGate_le`,
  `Papers.arxiv_2104_11396.cpRank_controlledGate_pure_eq_two`,
  `Papers.arxiv_2104_11396.cpRank_bell_state_eq_two`,
  `Papers.arxiv_2104_11396.cpRank_controlledGate_pure_one_witness`: CP-rank preservation,
  doubling bound, exact rank-$2$ characterization, and rank-$1$ separation witness for controlled
  gates.

## Source correspondence

- `circuit.tex` (`\label{sec:notation}`, eqs. `\label{eq:gates}`, `circuit.tex:110-121`):
  `hadamardMat`,
  `pauliXComplexMat`, `pauliZComplexMat`, `phaseGateMat`, `rotYMat`, `projZeroMat`, `projOneMat`,
  `singleQubitGate`, `controlledGate`, `controlOnZeroGate`, `multiControlledGate`,
  `ccuControlOnZero_eq_tensor_forms`, `ccuControlOnOne_eq_tensor_forms`, `ccu_solid_dot_ne_eq26`,
  `swapQubits`.
- `qsimulate.tex` (`\label{sec:simulation}`, eq.
  `\label{eq:CUpsi}`, `qsimulate.tex:60`): `singleQubitGate_pureQubitState`,
  `swapQubits_pureQubitState`, `controlledGate_pureQubitState`, `cpRank_controlledGate_le`,
  `cpRank_controlledGate_pure_eq_two`, `cpRank_bell_state_eq_two`,
  `cpRank_controlledGate_pure_one_witness`.

## Formalization Notes

- **`circuit.tex:110-121` (3-qubit CCU equation vs. solid-dot diagram)**: For a 3-qubit CCU gate
  with $U$ on wire `2`, `circuit.tex:110-113` (eq. 2.6) prints
  $E_1 \otimes E_1 \otimes U + (I \otimes I - E_1 \otimes E_1) \otimes I =
  I^{\otimes 3} + E_1 \otimes E_1 \otimes (U - I)$ with $E_1 = |0\rangle\langle 0|$
  (`projZeroMat`, control-on-0), which equals `multiControlledGate [(0, false), (1, false)] 2 U`
  (`ccuControlOnZero_eq_tensor_forms`). In contrast, the accompanying circuit diagram at
  `circuit.tex:117-121` draws solid circles (`\ctrl{1}`, control-on-1 using
  $E_2 = |1\rangle\langle 1|$ = `projOneMat`), which implements
  `multiControlledGate [(0, true), (1, true)] 2 U` (`ccuControlOnOne_eq_tensor_forms`).
  Theorem `ccu_solid_dot_ne_eq26` separates the two operators at $U = X$ (`pauliXComplexMat`) on
  $|000\rangle$.
- **`qsimulate.tex:60` (missing non-collinearity and nonvanishing hypotheses)**: After eq.
  `\label{eq:CUpsi}`, `qsimulate.tex:60` states that the output has CP rank $2$ whenever
  $\alpha, \beta \ne 0$, omitting that the inactive factors $a^{(i)}$ ($i \notin \{c, t\}$) must
  be nonzero and $U a^{(t)}$ must not be a scalar multiple of $a^{(t)}$ (with $a^{(t)} \ne 0$).
  Theorem `cpRank_controlledGate_pure_eq_two` supplies the exact rank-$2$ characterization, while
  `cpRank_controlledGate_pure_one_witness` witnesses $|+\rangle \otimes |+\rangle$ under
  $\mathrm{CNOT}$ with $\alpha = \beta = 1/\sqrt{2} \ne 0$ remaining rank $1$ ($\ne 2$).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix TensorProduct

/-! ### 1. Single-qubit matrices, controlled gates, and multi-qubit circuit operators -/

/-- Single-qubit Hadamard gate $H = \frac{1}{\sqrt{2}}\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$
indexed by `Bool` (`false` $= 0$, `true` $= 1$; `eq:gates`). -/
noncomputable def hadamardMat : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b₁ && b₂ then -1 else 1

/-- Unapplied definitional expansion of `hadamardMat`. -/
theorem hadamardMat_def :
    hadamardMat =
      Matrix.of fun b₁ b₂ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b₁ && b₂ then -1 else 1 := by
  rw [hadamardMat]

/-- Entry evaluation of `hadamardMat`. -/
@[simp, grind =]
theorem hadamardMat_apply (b₁ b₂ : Bool) :
    hadamardMat b₁ b₂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b₁ && b₂ then -1 else 1 := by
  rw [hadamardMat, Matrix.of_apply]

/-- Single-qubit Pauli-$X$ gate $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ over $\mathbb{C}$
(`eq:gates`). -/
def pauliXComplexMat : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ = !b₂ then 1 else 0

/-- Entry evaluation of `pauliXComplexMat`. -/
@[simp, grind =]
theorem pauliXComplexMat_apply (b₁ b₂ : Bool) :
    pauliXComplexMat b₁ b₂ = if b₁ = !b₂ then 1 else 0 := by
  rw [pauliXComplexMat, Matrix.of_apply]

/-- Single-qubit Pauli-$Z$ gate $\begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ over $\mathbb{C}$
(`eq:gates`). -/
def pauliZComplexMat : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ = b₂ then (if b₁ then -1 else 1) else 0

/-- Entry evaluation of `pauliZComplexMat`. -/
@[simp, grind =]
theorem pauliZComplexMat_apply (b₁ b₂ : Bool) :
    pauliZComplexMat b₁ b₂ = if b₁ = b₂ then (if b₁ then -1 else 1) else 0 := by
  rw [pauliZComplexMat, Matrix.of_apply]

/-- Single-qubit phase gate $R_k = \mathrm{diag}(1, e^{-2\pi i / 2^k})$ (`eq:gates_rotation`). -/
noncomputable def phaseGateMat (k : ℕ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    if b₁ = b₂ then
      (if b₁ then Complex.exp (-((2 * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * Complex.I) else 1)
    else 0

/-- Entry evaluation of `phaseGateMat`. -/
@[simp, grind =]
theorem phaseGateMat_apply (k : ℕ) (b₁ b₂ : Bool) :
    phaseGateMat k b₁ b₂ =
      if b₁ = b₂ then
        (if b₁ then Complex.exp (-((2 * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * Complex.I) else 1)
      else 0 := by
  rw [phaseGateMat, Matrix.of_apply]

/-- Single-qubit $Y$-rotation gate $R_y(\theta) = \begin{bmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{bmatrix}$ (`eq:gates_rotation`). -/
noncomputable def rotYMat (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    match b₁, b₂ with
    | false, false => (Real.cos θ : ℂ)
    | false, true => -(Real.sin θ : ℂ)
    | true, false => (Real.sin θ : ℂ)
    | true, true => (Real.cos θ : ℂ)

/-- Entry evaluation of `rotYMat`. -/
@[simp]
theorem rotYMat_false_false (θ : ℝ) : rotYMat θ false false = (Real.cos θ : ℂ) := by
  rw [rotYMat, Matrix.of_apply]
@[simp]
theorem rotYMat_false_true (θ : ℝ) : rotYMat θ false true = -(Real.sin θ : ℂ) := by
  rw [rotYMat, Matrix.of_apply]
@[simp]
theorem rotYMat_true_false (θ : ℝ) : rotYMat θ true false = (Real.sin θ : ℂ) := by
  rw [rotYMat, Matrix.of_apply]
@[simp]
theorem rotYMat_true_true (θ : ℝ) : rotYMat θ true true = (Real.cos θ : ℂ) := by
  rw [rotYMat, Matrix.of_apply]

/-- Computational-basis projector $E_b = |b\rangle\langle b| \in \mathbb{C}^{2 \times 2}$
($E_1 = |0\rangle\langle 0|$ for `b = false` and $E_2 = |1\rangle\langle 1|$ for `b = true` in
`eq:CU`). -/
def projBitMat (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ = b ∧ b₂ = b then 1 else 0

/-- Entry evaluation of `projBitMat`. -/
@[simp, grind =]
theorem projBitMat_apply (b b₁ b₂ : Bool) :
    projBitMat b b₁ b₂ = if b₁ = b ∧ b₂ = b then 1 else 0 := by
  rw [projBitMat, Matrix.of_apply]

/-- Projector $E_1 = |0\rangle\langle 0|$ (`eq:CU`). -/
abbrev projZeroMat : Matrix Bool Bool ℂ := projBitMat false

/-- Projector $E_2 = |1\rangle\langle 1|$ (`eq:CU`). -/
abbrev projOneMat : Matrix Bool Bool ℂ := projBitMat true

/-- Completeness relation $E_0 + E_1 = I_2$ for single-qubit basis projectors. -/
theorem projZeroMat_add_projOneMat :
    projZeroMat + projOneMat = (1 : Matrix Bool Bool ℂ) := by
  ext b₁ b₂
  cases b₁ <;> cases b₂ <;> simp

/-- Orthogonality relation $E_b E_{b'} = 0$ for distinct computational basis bits $b \ne b'$. -/
theorem projBitMat_mul_of_ne {b b' : Bool} (h : b ≠ b') :
    projBitMat b * projBitMat b' = 0 := by
  ext b₁ b₂
  cases b <;> cases b' <;> cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply] at h ⊢

/-- Idempotence $E_b^2 = E_b$ of each computational-basis projector. -/
@[simp]
theorem projBitMat_mul_self (b : Bool) :
    projBitMat b * projBitMat b = projBitMat b := by
  ext b₁ b₂
  cases b <;> cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]

/-- Unitarity $H^{\mathrm{H}} H = I_2$ of `hadamardMat`. -/
theorem conjTranspose_hadamardMat_mul_self :
    hadamardMatᴴ * hadamardMat = 1 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹
        = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := congr_arg Complex.ofReal hr
      _ = (2 : ℂ)⁻¹ := by push_cast; rfl
  ext b₁ b₂
  cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply] <;> linear_combination 2 * hsq

/-- Self-adjointness $H^{\mathrm{H}} = H$ of `hadamardMat`. -/
@[simp]
theorem conjTranspose_hadamardMat :
    hadamardMatᴴ = hadamardMat := by
  ext b₁ b₂
  cases b₁ <;> cases b₂ <;> simp

/-- Involution property $H^2 = I_2$ of `hadamardMat`. -/
@[simp]
theorem hadamardMat_mul_self :
    hadamardMat * hadamardMat = 1 := by
  simpa using conjTranspose_hadamardMat_mul_self

/-- Unitarity $(R_k)^{\mathrm{H}} R_k = I_2$ of `phaseGateMat k`. -/
theorem conjTranspose_phaseGateMat_mul_self (k : ℕ) :
    (phaseGateMat k)ᴴ * phaseGateMat k = 1 := by
  have hunit :
      starRingEnd ℂ (Complex.exp (-(2 * (Real.pi : ℂ) / (2 : ℂ) ^ k * Complex.I))) *
        Complex.exp (-(2 * (Real.pi : ℂ) / (2 : ℂ) ^ k * Complex.I)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hsum :
        starRingEnd ℂ (-(2 * (Real.pi : ℂ) / (2 : ℂ) ^ k * Complex.I)) +
          -(2 * (Real.pi : ℂ) / (2 : ℂ) ^ k * Complex.I) = 0 := by
      simp [map_ofNat]
    rw [hsum, Complex.exp_zero]
  ext b₁ b₂
  cases b₁ <;> cases b₂
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, hunit]

/-- Unitarity $R_y(\theta)^{\mathrm{H}} R_y(\theta) = I_2$ of `rotYMat θ`. -/
theorem conjTranspose_rotYMat_mul_self (θ : ℝ) :
    (rotYMat θ)ᴴ * rotYMat θ = 1 := by
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext b₁ b₂
  cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Local single-qubit operator applying a $2 \times 2$ matrix $U$ to wire $q \in \mathrm{Fin}\,n$
and $I_2$ to all other wires (`Matrix.modeEndo` lifted to `QubitSpace n`). -/
noncomputable def singleQubitGate {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (Matrix.modeEndo q U ψ.ofLp)
  map_add' ψ φ := by
    ext x
    exact congr_fun (Matrix.modeEndo_add q U ψ.ofLp φ.ofLp) x
  map_smul' c ψ := by
    ext x
    exact congr_fun (Matrix.modeEndo_smul q U c ψ.ofLp) x

/-- Coordinate evaluation of `singleQubitGate q U ψ`. -/
@[simp, grind =]
theorem singleQubitGate_apply {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (singleQubitGate q U ψ).ofLp x =
      ∑ b : Bool, U (x q) b * ψ.ofLp (Function.update x q b) := by
  rw [singleQubitGate, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.modeEndo_apply]

/-- Applying `singleQubitGate q 1` is the identity linear map on `QubitSpace n`. -/
@[simp]
theorem singleQubitGate_one {n : ℕ} (q : Fin n) :
    singleQubitGate q (1 : Matrix Bool Bool ℂ) = LinearMap.id := by
  ext ψ x
  rw [singleQubitGate_apply, LinearMap.id_apply]
  have hup : Function.update x q (x q) = x := Function.update_eq_self q x
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_bool]
  cases h : x q
  · have hup0 : Function.update x q false = x := by rwa [h] at hup
    simp [hup0]
  · have hup1 : Function.update x q true = x := by rwa [h] at hup
    simp [hup1]

/-- Two single-qubit gates on the same wire compose via matrix multiplication:
`singleQubitGate q U (singleQubitGate q V ψ) = singleQubitGate q (U * V) ψ`. -/
theorem singleQubitGate_comp_same {n : ℕ} (q : Fin n) (U V : Matrix Bool Bool ℂ)
    (ψ : QubitSpace n) :
    singleQubitGate q U (singleQubitGate q V ψ) = singleQubitGate q (U * V) ψ := by
  ext x
  simp only [singleQubitGate_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Function.update_self]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Function.update_idem, mul_assoc]

/-- Action of `singleQubitGate q U` on a pure product state multiplies only the $q$-th factor by $U$
(`qsimulate.tex` eq. 3.3). -/
@[simp]
theorem singleQubitGate_pureQubitState {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ)
    (a : Fin n → Bool → ℂ) :
    singleQubitGate q U (pureQubitState a) =
      pureQubitState (Function.update a q (U *ᵥ a q)) := by
  ext x
  rw [singleQubitGate_apply, pureQubitState_apply, ← Matrix.outerProd_apply]
  have h := congr_fun (Matrix.modeEndo_outerProd q U a) x
  simpa [Matrix.modeEndo_apply, pureQubitState_apply, Matrix.outerProd_apply] using h

/-- `singleQubitGate q U` preserves inner products whenever $U^{\mathrm{H}} U = I_2$. -/
theorem inner_singleQubitGate_of_unitary {n : ℕ} (q : Fin n) {U : Matrix Bool Bool ℂ}
    (hU : Uᴴ * U = 1) (ψ φ : QubitSpace n) :
    ⟪singleQubitGate q U ψ, singleQubitGate q U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  classical
  let e : ({j : Fin n // j ≠ q} → Bool) × Bool ≃ (Fin n → Bool) :=
    { toFun := fun p j ↦ if h : j = q then p.2 else p.1 ⟨j, h⟩
      invFun := fun x ↦ (fun j ↦ x j.1, x q)
      left_inv := fun ⟨r, b⟩ ↦ Prod.ext (funext fun j ↦ dite_eq_right j.2) (dite_eq_left rfl)
      right_inv := fun x ↦ funext fun j ↦ by by_cases hj : j = q <;> simp [hj] }
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hupd : ∀ (b b' : Bool), Function.update (e (r, b)) q b' = e (r, b') := fun b b' ↦ by
    ext j; by_cases hj : j = q <;> simp [e, hj]
  have hq : ∀ b : Bool, e (r, b) q = b := fun b ↦ by simp [e]
  simp only [singleQubitGate_apply, hq, hupd, map_sum, map_mul]
  calc ∑ c : Bool, (∑ b₁ : Bool, U c b₁ * φ.ofLp (e (r, b₁))) *
        ∑ b₂ : Bool, starRingEnd ℂ (U c b₂) * starRingEnd ℂ (ψ.ofLp (e (r, b₂)))
      = ∑ c : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
          φ.ofLp (e (r, b₁)) * starRingEnd ℂ (ψ.ofLp (e (r, b₂))) *
            (starRingEnd ℂ (U c b₂) * U c b₁) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b₂ _ ↦ by ring
    _ = ∑ b₁ : Bool, ∑ b₂ : Bool,
          φ.ofLp (e (r, b₁)) * starRingEnd ℂ (ψ.ofLp (e (r, b₂))) *
            (Uᴴ * U) b₂ b₁ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
    _ = ∑ b : Bool, φ.ofLp (e (r, b)) * starRingEnd ℂ (ψ.ofLp (e (r, b))) := by
        rw [hU]
        simp [Matrix.one_apply]

/-- Bundled unitary `LinearIsometryEquiv` on `QubitSpace n` induced by a $2 \times 2$ unitary matrix
$U$ on wire $q$. -/
noncomputable def singleQubitUnitary {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (singleQubitGate q U) (singleQubitGate q Uᴴ)
      (LinearMap.ext fun ψ ↦ by
        have hUH : U * Uᴴ = 1 := mul_eq_one_comm.mpr hU
        change singleQubitGate q U (singleQubitGate q Uᴴ ψ) = ψ
        rw [singleQubitGate_comp_same, hUH, singleQubitGate_one]; rfl)
      (LinearMap.ext fun ψ ↦ by
        change singleQubitGate q Uᴴ (singleQubitGate q U ψ) = ψ
        rw [singleQubitGate_comp_same, hU, singleQubitGate_one]; rfl))
    (inner_singleQubitGate_of_unitary q hU)

/-- Underlying linear action of `singleQubitUnitary`. -/
@[simp]
theorem singleQubitUnitary_apply {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    singleQubitUnitary q U hU ψ = singleQubitGate q U ψ := by
  rw [singleQubitUnitary]
  rfl

/-- Inverse of `singleQubitUnitary q U hU` applies `Uᴴ` on wire $q$. -/
@[simp]
theorem singleQubitUnitary_symm_apply {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    (singleQubitUnitary q U hU).symm ψ = singleQubitGate q Uᴴ ψ := by
  rw [singleQubitUnitary]
  rfl

/-- Qubit SWAP operator exchanging wires $p$ and $q$ on `QubitSpace n` (`circuit.tex` L124). -/
noncomputable def swapQubits {n : ℕ} (p q : Fin n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrLeft' (fun _ ↦ Bool) (Equiv.swap p q))

/-- Coordinate evaluation of `swapQubits p q`. -/
@[simp, grind =]
theorem swapQubits_apply {n : ℕ} (p q : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (swapQubits p q ψ).ofLp x = ψ.ofLp (x ∘ Equiv.swap p q) := by
  rw [swapQubits]
  change ψ.ofLp ((Equiv.piCongrLeft' (fun _ ↦ Bool) (Equiv.swap p q)).symm x) = _
  exact congr_arg ψ.ofLp (funext fun i ↦ by simp)

/-- `swapQubits p q` is an involution. -/
@[simp]
theorem swapQubits_symm {n : ℕ} (p q : Fin n) :
    (swapQubits p q).symm = swapQubits p q := by
  ext ψ x
  simp [swapQubits, LinearIsometryEquiv.piLpCongrLeft_symm]

/-- Action of `swapQubits p q` on a pure product state permutes the factor tuple along
`Equiv.swap p q` (`qsimulate.tex` eq. 3.3). -/
@[simp]
theorem swapQubits_pureQubitState {n : ℕ} (p q : Fin n) (a : Fin n → Bool → ℂ) :
    swapQubits p q (pureQubitState a) = pureQubitState (a ∘ Equiv.swap p q) := by
  ext x
  simp only [swapQubits_apply, pureQubitState_apply, Function.comp_apply]
  exact (Equiv.prod_comp (Equiv.swap p q) (fun i ↦ a i (x (Equiv.swap p q i)))).symm.trans
    (Finset.prod_congr rfl fun i _ ↦ by simp)

/-- Generalized multi-controlled single-qubit gate applying $U$ on wire $t$ conditioned on all
$(q, b) \in \mathrm{ctrls}$ having bit value $x_q = b$ (`circuit.tex` eqs. 2.4–2.6). -/
@[expose] noncomputable def multiControlledGate {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (U : Matrix Bool Bool ℂ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if ctrls.all (fun cb ↦ x cb.1 == cb.2) then
      ∑ b : Bool, U (x t) b * ψ.ofLp (Function.update x t b)
    else ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp only [PiLp.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rfl

/-- Coordinate evaluation of `multiControlledGate`. -/
@[simp, grind =]
theorem multiControlledGate_apply {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (U : Matrix Bool Bool ℂ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (multiControlledGate ctrls t U ψ).ofLp x =
      if ctrls.all (fun cb ↦ x cb.1 == cb.2) then
        ∑ b : Bool, U (x t) b * ψ.ofLp (Function.update x t b)
      else ψ.ofLp x :=
  rfl

/-- Composition of two `multiControlledGate` operators with the same control list and target wire
$t \notin \mathrm{ctrls}.1$ multiplies their target matrices. -/
theorem multiControlledGate_comp_same {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U V : Matrix Bool Bool ℂ) (ψ : QubitSpace n) :
    multiControlledGate ctrls t U (multiControlledGate ctrls t V ψ) =
      multiControlledGate ctrls t (U * V) ψ := by
  ext x
  have hcond : ∀ b : Bool,
      ctrls.all (fun cb ↦ Function.update x t b cb.1 == cb.2) =
        ctrls.all (fun cb ↦ x cb.1 == cb.2) := fun b ↦ by
    induction ctrls with
    | nil => rfl
    | cons cb rest ih =>
      simp only [List.all_cons]
      rw [Function.update_of_ne (ht cb List.mem_cons_self),
        ih (fun cb' hcb' ↦ ht cb' (List.mem_cons_of_mem cb hcb'))]
  simp only [multiControlledGate_apply]
  by_cases hc : ctrls.all (fun cb ↦ x cb.1 == cb.2) = true
  · simp only [hc, ↓reduceIte, hcond, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      Function.update_self]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Function.update_idem, mul_assoc]
  · simp [hc]

/-- `multiControlledGate ctrls t 1` is the identity operator. -/
@[simp]
theorem multiControlledGate_one {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n) :
    multiControlledGate ctrls t (1 : Matrix Bool Bool ℂ) = LinearMap.id := by
  ext ψ x
  simp only [multiControlledGate_apply, LinearMap.id_apply]
  split_ifs
  · have hup : Function.update x t (x t) = x := Function.update_eq_self t x
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_bool]
    cases h : x t
    · have hup0 : Function.update x t false = x := by rwa [h] at hup
      simp [hup0]
    · have hup1 : Function.update x t true = x := by rwa [h] at hup
      simp [hup1]
  · rfl

/-- `multiControlledGate` preserves inner products whenever $t$ is distinct from all control wires
and $U^{\mathrm{H}} U = I_2$. -/
theorem inner_multiControlledGate_of_unitary {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) {U : Matrix Bool Bool ℂ} (hU : Uᴴ * U = 1)
    (ψ φ : QubitSpace n) :
    ⟪multiControlledGate ctrls t U ψ, multiControlledGate ctrls t U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  classical
  let e : ({j : Fin n // j ≠ t} → Bool) × Bool ≃ (Fin n → Bool) :=
    { toFun := fun p j ↦ if h : j = t then p.2 else p.1 ⟨j, h⟩
      invFun := fun x ↦ (fun j ↦ x j.1, x t)
      left_inv := fun ⟨r, b⟩ ↦ Prod.ext (funext fun j ↦ dite_eq_right j.2) (dite_eq_left rfl)
      right_inv := fun x ↦ funext fun j ↦ by by_cases hj : j = t <;> simp [hj] }
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hupd : ∀ (b b' : Bool), Function.update (e (r, b)) t b' = e (r, b') := fun b b' ↦ by
    ext j; by_cases hj : j = t <;> simp [e, hj]
  have ht_eval : ∀ b : Bool, e (r, b) t = b := fun b ↦ by simp [e]
  have he_ne : ∀ (b : Bool) {j : Fin n} (hj : j ≠ t), e (r, b) j = r ⟨j, hj⟩ :=
    fun b _ hj ↦ dite_eq_right hj
  have hcond_indep : ∀ b : Bool,
      ctrls.all (fun cb ↦ e (r, b) cb.1 == cb.2) =
        ctrls.all (fun cb ↦ e (r, false) cb.1 == cb.2) := fun b ↦ by
    induction ctrls with
    | nil => rfl
    | cons cb rest ih =>
      simp only [List.all_cons]
      have hne : cb.1 ≠ t := ht cb List.mem_cons_self
      rw [he_ne b hne, he_ne false hne,
        ih (fun cb' hcb' ↦ ht cb' (List.mem_cons_of_mem cb hcb'))]
  simp only [multiControlledGate_apply, hcond_indep, ht_eval, hupd]
  by_cases hc : ctrls.all (fun cb ↦ e (r, false) cb.1 == cb.2) = true
  · simp only [hc, ↓reduceIte, map_sum, map_mul]
    calc ∑ c : Bool, (∑ b₁ : Bool, U c b₁ * φ.ofLp (e (r, b₁))) *
          ∑ b₂ : Bool, starRingEnd ℂ (U c b₂) * starRingEnd ℂ (ψ.ofLp (e (r, b₂)))
        = ∑ c : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            φ.ofLp (e (r, b₁)) * starRingEnd ℂ (ψ.ofLp (e (r, b₂))) *
              (starRingEnd ℂ (U c b₂) * U c b₁) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b₂ _ ↦ by ring
      _ = ∑ b₁ : Bool, ∑ b₂ : Bool,
            φ.ofLp (e (r, b₁)) * starRingEnd ℂ (ψ.ofLp (e (r, b₂))) *
              (Uᴴ * U) b₂ b₁ := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
      _ = ∑ b : Bool, φ.ofLp (e (r, b)) * starRingEnd ℂ (ψ.ofLp (e (r, b))) := by
          rw [hU]
          simp [Matrix.one_apply]
  · simp [hc]

/-- Bundled unitary `LinearIsometryEquiv` for `multiControlledGate` when $U^{\mathrm{H}} U = I$. -/
noncomputable def multiControlledUnitary {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (multiControlledGate ctrls t U) (multiControlledGate ctrls t Uᴴ)
      (LinearMap.ext fun ψ ↦ by
        have hUH : U * Uᴴ = 1 := mul_eq_one_comm.mpr hU
        change multiControlledGate ctrls t U (multiControlledGate ctrls t Uᴴ ψ) = ψ
        rw [multiControlledGate_comp_same ctrls t ht, hUH, multiControlledGate_one]; rfl)
      (LinearMap.ext fun ψ ↦ by
        change multiControlledGate ctrls t Uᴴ (multiControlledGate ctrls t U ψ) = ψ
        rw [multiControlledGate_comp_same ctrls t ht, hU, multiControlledGate_one]; rfl))
    (inner_multiControlledGate_of_unitary ctrls t ht hU)

/-- Standard two-qubit control-on-$1$ gate $E_1 \otimes I + E_2 \otimes U$ with control wire $c$ and
target wire $t$ (`eq:CU`). -/
noncomputable def controlledGate {n : ℕ} (c t : Fin n) (U : Matrix Bool Bool ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  multiControlledGate [(c, true)] t U

/-- Two-qubit control-on-$0$ gate $E_1 \otimes U + E_2 \otimes I$ with control wire $c$ and target
wire $t$ (`circuit.tex` eq. 2.5). -/
noncomputable def controlOnZeroGate {n : ℕ} (c t : Fin n) (U : Matrix Bool Bool ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  multiControlledGate [(c, false)] t U

/-- Algebraic decomposition of `controlledGate c t U` as
$E_1^{(c)} + E_2^{(c)} U^{(t)}$ (`circuit.tex` eq. 2.4, `qsimulate.tex` eq. 3.4). -/
theorem controlledGate_eq_proj_sum {n : ℕ} (c t : Fin n) (U : Matrix Bool Bool ℂ) :
    controlledGate c t U =
      singleQubitGate c projZeroMat +
        (singleQubitGate c projOneMat).comp (singleQubitGate t U) := by
  ext ψ x
  simp only [controlledGate, multiControlledGate_apply, List.all_cons, List.all_nil, Bool.and_true,
    LinearMap.add_apply, LinearMap.comp_apply, PiLp.add_apply, singleQubitGate_apply,
    projBitMat_apply, Fintype.sum_bool]
  cases hc : x c
  · have hup0 : Function.update x c false = x := funext fun j ↦ by
      by_cases hj : j = c <;> simp [hj, hc]
    simp [hup0]
  · have hup1 : Function.update x c true = x := funext fun j ↦ by
      by_cases hj : j = c <;> simp [hj, hc]
    simp [hup1]

/-- Algebraic decomposition of `controlOnZeroGate c t U` as
$E_1^{(c)} U^{(t)} + E_2^{(c)}$ (`circuit.tex` eq. 2.5). -/
theorem controlOnZeroGate_eq_proj_sum {n : ℕ} (c t : Fin n) (U : Matrix Bool Bool ℂ) :
    controlOnZeroGate c t U =
      (singleQubitGate c projZeroMat).comp (singleQubitGate t U) +
        singleQubitGate c projOneMat := by
  ext ψ x
  simp only [controlOnZeroGate, multiControlledGate_apply, List.all_cons, List.all_nil,
    Bool.and_true, LinearMap.add_apply, LinearMap.comp_apply, PiLp.add_apply,
    singleQubitGate_apply, projBitMat_apply, Fintype.sum_bool]
  cases hc : x c
  · have hup0 : Function.update x c false = x := funext fun j ↦ by
      by_cases hj : j = c <;> simp [hj, hc]
    simp [hup0]
  · have hup1 : Function.update x c true = x := funext fun j ↦ by
      by_cases hj : j = c <;> simp [hj, hc]
    simp [hup1]

private lemma multiControlledGate_three_eq_tensor_forms (b : Bool) (U : Matrix Bool Bool ℂ) :
    multiControlledGate (n := 3) [(0, b), (1, b)] 2 U =
        (singleQubitGate 0 (projBitMat b)).comp
            ((singleQubitGate 1 (projBitMat b)).comp (singleQubitGate 2 U)) +
          (LinearMap.id -
            (singleQubitGate 0 (projBitMat b)).comp (singleQubitGate 1 (projBitMat b))) ∧
      multiControlledGate (n := 3) [(0, b), (1, b)] 2 U =
        LinearMap.id +
          (singleQubitGate 0 (projBitMat b)).comp
            ((singleQubitGate 1 (projBitMat b)).comp (singleQubitGate 2 (U - 1))) := by
  have hproj : ∀ (q : Fin 3) (φ : QubitSpace 3) (x : Fin 3 → Bool),
      (singleQubitGate q (projBitMat b) φ).ofLp x = if x q = b then φ.ofLp x else 0 := by
    intro q φ x
    rw [singleQubitGate_apply, Fintype.sum_bool]
    by_cases hq : x q = b
    · have hup : Function.update x q b = x := by rw [← hq, Function.update_eq_self]
      cases b <;> simp [hq, hup]
    · cases b <;> simp [hq]
  have hsub1 : ∀ (ψ : QubitSpace 3) (x : Fin 3 → Bool),
      (singleQubitGate 2 (U - 1) ψ).ofLp x =
        (singleQubitGate 2 U ψ).ofLp x - ψ.ofLp x := by
    intro ψ x
    have h1 : (singleQubitGate 2 (1 : Matrix Bool Bool ℂ) ψ).ofLp x = ψ.ofLp x := by
      rw [singleQubitGate_one, LinearMap.id_apply]
    rw [← h1]
    simp only [singleQubitGate_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  constructor <;> ext ψ x
  · simp only [multiControlledGate_apply, List.all_cons, List.all_nil, Bool.and_true,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      PiLp.add_apply, PiLp.sub_apply, hproj 0, hproj 1]
    by_cases h0 : x 0 = b <;> by_cases h1 : x 1 = b <;> simp [h0, h1, singleQubitGate_apply]
  · simp only [multiControlledGate_apply, List.all_cons, List.all_nil, Bool.and_true,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.add_apply,
      hproj 0, hproj 1, hsub1]
    by_cases h0 : x 0 = b <;> by_cases h1 : x 1 = b <;> simp [h0, h1, singleQubitGate_apply]

/-- Tensor-product decompositions of the 3-qubit control-on-$0$ CCU gate
$E_1 \otimes E_1 \otimes U + (I \otimes I - E_1 \otimes E_1) \otimes I =
I^{\otimes 3} + E_1 \otimes E_1 \otimes (U - I)$ (`circuit.tex:110-113`, eq. 2.6). -/
theorem ccuControlOnZero_eq_tensor_forms (U : Matrix Bool Bool ℂ) :
    multiControlledGate (n := 3) [(0, false), (1, false)] 2 U =
        (singleQubitGate 0 projZeroMat).comp
            ((singleQubitGate 1 projZeroMat).comp (singleQubitGate 2 U)) +
          (LinearMap.id -
            (singleQubitGate 0 projZeroMat).comp (singleQubitGate 1 projZeroMat)) ∧
      multiControlledGate (n := 3) [(0, false), (1, false)] 2 U =
        LinearMap.id +
          (singleQubitGate 0 projZeroMat).comp
            ((singleQubitGate 1 projZeroMat).comp (singleQubitGate 2 (U - 1))) :=
  multiControlledGate_three_eq_tensor_forms false U

/-- Tensor-product decompositions of the 3-qubit control-on-$1$ CCU gate
$E_2 \otimes E_2 \otimes U + (I \otimes I - E_2 \otimes E_2) \otimes I =
I^{\otimes 3} + E_2 \otimes E_2 \otimes (U - I)$ drawn with solid circles (`\ctrl{1}`) in
`circuit.tex:117-121`. -/
theorem ccuControlOnOne_eq_tensor_forms (U : Matrix Bool Bool ℂ) :
    multiControlledGate (n := 3) [(0, true), (1, true)] 2 U =
        (singleQubitGate 0 projOneMat).comp
            ((singleQubitGate 1 projOneMat).comp (singleQubitGate 2 U)) +
          (LinearMap.id -
            (singleQubitGate 0 projOneMat).comp (singleQubitGate 1 projOneMat)) ∧
      multiControlledGate (n := 3) [(0, true), (1, true)] 2 U =
        LinearMap.id +
          (singleQubitGate 0 projOneMat).comp
            ((singleQubitGate 1 projOneMat).comp (singleQubitGate 2 (U - 1))) :=
  multiControlledGate_three_eq_tensor_forms true U

/-- Separation witness between the solid-dot diagram (`circuit.tex:117-121`, control-on-$1$) and
the printed 3-qubit CCU equation (`circuit.tex:110-113`, control-on-$0$): for $U = X$, the two
operators differ on $|000\rangle$. -/
theorem ccu_solid_dot_ne_eq26 :
    multiControlledGate (n := 3) [(0, true), (1, true)] 2 pauliXComplexMat ≠
      multiControlledGate (n := 3) [(0, false), (1, false)] 2 pauliXComplexMat := by
  intro h
  have hket := congr_arg (fun T : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 ↦
    (T (ket (fun _ : Fin 3 ↦ false))).ofLp (fun _ : Fin 3 ↦ false)) h
  simp [multiControlledGate_apply, pauliXComplexMat_apply, ket_apply] at hket


/-! ### 2. CP-rank preservation and controlled-gate rank-doubling laws (Section 3) -/

/-- Applying a local 1-qubit gate `singleQubitGate q U` does not increase `cpRank`. -/
theorem cpRank_singleQubitGate_le {n : ℕ} [NeZero n] (q : Fin n) (U : Matrix Bool Bool ℂ)
    (ψ : QubitSpace n) :
    cpRank (singleQubitGate q U ψ) ≤ cpRank ψ := by
  obtain ⟨A, hA⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl (cpRank ψ)))
  rw [cpRank_le_iff, hasCPRankAtMost_iff]
  refine ⟨fun i ↦ if i = q then U * A i else A i, ?_⟩
  have hcalc : singleQubitGate q U (cpEval A) =
      cpEval (fun i ↦ if i = q then U * A i else A i) := by
    simp only [cpEval_def, map_sum, singleQubitGate_pureQubitState]
    refine Finset.sum_congr rfl fun r _ ↦
      congr_arg pureQubitState (funext fun i ↦ funext fun b ↦ ?_)
    by_cases hi : i = q
    · subst hi
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [hi]
  rw [← hcalc, hA]

/-- Applying an invertible (in particular, unitary) 1-qubit gate preserves `cpRank` exactly. -/
theorem cpRank_singleQubitGate_of_unitary {n : ℕ} [NeZero n] (q : Fin n)
    {U : Matrix Bool Bool ℂ} (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    cpRank (singleQubitGate q U ψ) = cpRank ψ := by
  apply le_antisymm (cpRank_singleQubitGate_le q U ψ)
  calc cpRank ψ = cpRank (singleQubitGate q Uᴴ (singleQubitGate q U ψ)) := by
        rw [singleQubitGate_comp_same, hU, singleQubitGate_one]; rfl
    _ ≤ cpRank (singleQubitGate q U ψ) := cpRank_singleQubitGate_le q Uᴴ _

/-- Swapping any two qubits preserves `cpRank` exactly (`qsimulate.tex` eq. 3.3). -/
@[simp]
theorem cpRank_swapQubits {n : ℕ} [NeZero n] (p q : Fin n) (ψ : QubitSpace n) :
    cpRank (swapQubits p q ψ) = cpRank ψ := by
  have hle : ∀ u v : Fin n, ∀ φ : QubitSpace n, cpRank (swapQubits u v φ) ≤ cpRank φ := by
    intro u v φ
    obtain ⟨A, hA⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl (cpRank φ)))
    rw [cpRank_le_iff, hasCPRankAtMost_iff]
    refine ⟨fun i ↦ A (Equiv.swap u v i), ?_⟩
    have hcalc : swapQubits u v (cpEval A) = cpEval (fun i ↦ A (Equiv.swap u v i)) := by
      simp only [cpEval_def, map_sum, swapQubits_pureQubitState]
      exact Finset.sum_congr rfl fun r _ ↦ congr_arg pureQubitState rfl
    rw [← hcalc, hA]
  apply le_antisymm (hle p q ψ)
  have hinv : swapQubits p q (swapQubits p q ψ) = ψ := by
    ext x
    simp only [swapQubits_apply]
    exact congr_arg ψ.ofLp (funext fun i ↦ by simp)
  calc cpRank ψ = cpRank (swapQubits p q (swapQubits p q ψ)) := by rw [hinv]
    _ ≤ cpRank (swapQubits p q ψ) := hle p q _

/-- Explicit rank-$2$ splitting formula for `controlledGate c t U` ($c \ne t$) on a pure product
state (`qsimulate.tex` eq. `\label{eq:CUpsi}`):
$\mathrm{CU}|\psi\rangle = \alpha\, |0\rangle_c \otimes \bigotimes_{i \ne c} a^{(i)} +
\beta\, |1\rangle_c \otimes (Ua^{(t)})_t \otimes \bigotimes_{i \notin \{c,t\}} a^{(i)}$. -/
theorem controlledGate_pureQubitState {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) (a : Fin n → Bool → ℂ) :
    controlledGate c t U (pureQubitState a) =
      a c false • pureQubitState (Function.update a c (qubitBasisVec false)) +
        a c true •
          pureQubitState (Function.update (Function.update a t (U *ᵥ a t)) c
            (qubitBasisVec true)) := by
  have hp0 : projZeroMat *ᵥ a c = a c false • qubitBasisVec false := by
    ext b; cases b <;> simp [Matrix.mulVec, dotProduct]
  have hp1 : projOneMat *ᵥ a c = a c true • qubitBasisVec true := by
    ext b; cases b <;> simp [Matrix.mulVec, dotProduct]
  have hsmul : ∀ (f : Fin n → Bool → ℂ) (z : ℂ),
      pureQubitState (Function.update f c (z • qubitBasisVec false)) =
        z • pureQubitState (Function.update f c (qubitBasisVec false)) := fun f z ↦ by
    ext x
    simp [pureQubitState_apply, ← Matrix.outerProd_apply, Matrix.outerProd_update_smul]
  have hsmul1 : ∀ (f : Fin n → Bool → ℂ) (z : ℂ),
      pureQubitState (Function.update f c (z • qubitBasisVec true)) =
        z • pureQubitState (Function.update f c (qubitBasisVec true)) := fun f z ↦ by
    ext x
    simp [pureQubitState_apply, ← Matrix.outerProd_apply, Matrix.outerProd_update_smul]
  rw [controlledGate_eq_proj_sum c t U, LinearMap.add_apply, LinearMap.comp_apply,
    singleQubitGate_pureQubitState, singleQubitGate_pureQubitState,
    singleQubitGate_pureQubitState, Function.update_of_ne hct, hp0, hp1, hsmul, hsmul1]

/-- When the control factor $a^{(c)}$ has $a^{(c)}(1) = 0$ (e.g. $a^{(c)} = |0\rangle$), applying
`controlledGate c t U` keeps a pure product state pure (`qft.tex` L56–58). -/
theorem controlledGate_pureQubitState_of_true_eq_zero {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) {a : Fin n → Bool → ℂ} (ha1 : a c true = 0) :
    controlledGate c t U (pureQubitState a) = pureQubitState a := by
  have h0 : a c = a c false • qubitBasisVec false := by
    ext b; cases b <;> simp [ha1]
  rw [controlledGate_pureQubitState hct, ha1, zero_smul, add_zero]
  ext x
  have hsmul := congr_fun (Matrix.outerProd_update_smul a c (a c false) (qubitBasisVec false)) x
  rw [PiLp.smul_apply, smul_eq_mul, pureQubitState_apply, pureQubitState_apply,
    ← Matrix.outerProd_apply, ← Matrix.outerProd_apply]
  change (a c false • Matrix.outerProd (Function.update a c (qubitBasisVec false))) x = _
  rw [← hsmul, ← h0, Function.update_eq_self]

/-- When the control factor $a^{(c)}$ has $a^{(c)}(0) = 0$ (e.g. $a^{(c)} = |1\rangle$), applying
`controlledGate c t U` transforms a pure product state into a single pure product state with $U$
applied on wire $t$ (`qft.tex` L56–58). -/
theorem controlledGate_pureQubitState_of_false_eq_zero {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) {a : Fin n → Bool → ℂ} (ha0 : a c false = 0) :
    controlledGate c t U (pureQubitState a) =
      pureQubitState (Function.update a t (U *ᵥ a t)) := by
  have h1 : a c = a c true • qubitBasisVec true := by
    ext b; cases b <;> simp [ha0]
  have hupd : Function.update (Function.update a t (U *ᵥ a t)) c (a c) =
      Function.update a t (U *ᵥ a t) := by
    ext j b
    by_cases hj : j = c
    · subst hj; simp [Function.update_of_ne hct]
    · simp [hj]
  rw [controlledGate_pureQubitState hct, ha0, zero_smul, zero_add]
  ext x
  have hsmul := congr_fun
    (Matrix.outerProd_update_smul (Function.update a t (U *ᵥ a t)) c (a c true)
      (qubitBasisVec true)) x
  rw [PiLp.smul_apply, smul_eq_mul, pureQubitState_apply, pureQubitState_apply,
    ← Matrix.outerProd_apply, ← Matrix.outerProd_apply]
  let f1 := Function.update (Function.update a t (U *ᵥ a t)) c (qubitBasisVec true)
  change (a c true • Matrix.outerProd f1) x = _
  rw [← hsmul, ← h1, hupd]

/-- Applying `controlledGate c t U` at most doubles `cpRank`:
`cpRank (controlledGate c t U ψ) ≤ 2 * cpRank ψ` (`qsimulate.tex` eq. 3.4). -/
theorem cpRank_controlledGate_le {n : ℕ} [NeZero n] (c t : Fin n)
    (U : Matrix Bool Bool ℂ) (ψ : QubitSpace n) :
    cpRank (controlledGate c t U ψ) ≤ 2 * cpRank ψ := by
  rw [controlledGate_eq_proj_sum c t U, LinearMap.add_apply, LinearMap.comp_apply, two_mul]
  exact (cpRank_add_le _ _).trans (Nat.add_le_add (cpRank_singleQubitGate_le c projZeroMat ψ)
    ((cpRank_singleQubitGate_le c projOneMat _).trans (cpRank_singleQubitGate_le t U ψ)))

/-- Exact rank-$2$ characterization for `controlledGate c t U` ($c \ne t$) on a pure product state
(`qsimulate.tex` L59–61): when every inactive factor $a^{(i)}$ ($i \notin \{c, t\}$) is nonzero,
both control amplitudes $\alpha = a^{(c)}(0)$ and $\beta = a^{(c)}(1)$ are nonzero, and $U a^{(t)}$
is not a scalar multiple of $a^{(t)}$ (with $a^{(t)} \ne 0$), the output state has exact CP rank
$2$. (Notice that when $U = I_2$ or $a^{(t)}$ is an eigenvector of $U$, the output remains rank $1$;
requiring $\forall \lambda,\; U a^{(t)} \ne \lambda \cdot a^{(t)}$ makes the rank-$2$ conclusion
exact.) -/
theorem cpRank_controlledGate_pure_eq_two {n : ℕ} [NeZero n] {c t : Fin n} (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) {a : Fin n → Bool → ℂ}
    (ha_other : ∀ i, i ≠ c → i ≠ t → a i ≠ 0)
    (hα : a c false ≠ 0) (hβ : a c true ≠ 0) (hat : a t ≠ 0)
    (hindep : ∀ μ : ℂ, U *ᵥ a t ≠ μ • a t) :
    cpRank (controlledGate c t U (pureQubitState a)) = 2 := by
  let ψ := controlledGate c t U (pureQubitState a)
  have hle2 : cpRank ψ ≤ 2 := by
    simpa using (cpRank_controlledGate_le c t U (pureQubitState a)).trans
      (Nat.mul_le_mul_left 2 (cpRank_pureQubitState_le_one a))
  obtain ⟨b_at, hb_at⟩ : ∃ b : Bool, a t b ≠ 0 := by
    by_contra! h
    exact hat (funext h)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → Bool, ∀ i, i ≠ c → i ≠ t → a i (x₀ i) ≠ 0 := by
    have hex : ∀ i : Fin n, ∃ b : Bool, i ≠ c → i ≠ t → a i b ≠ 0 := fun i ↦ by
      by_cases hic : i = c
      · exact ⟨false, fun h ↦ (h hic).elim⟩
      · by_cases hit : i = t
        · exact ⟨false, fun _ h ↦ (h hit).elim⟩
        · obtain ⟨b, hb⟩ : ∃ b, a i b ≠ 0 := by
            by_contra! hall; exact ha_other i hic hit (funext hall)
          exact ⟨b, fun _ _ ↦ hb⟩
    choose f hf using hex
    exact ⟨f, hf⟩
  let prodRest : ℂ := ∏ i ∈ (Finset.univ.erase c).erase t, a i (x₀ i)
  have hprod_ne : prodRest ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact hx₀ i hi.2 hi.1
  have slice_eval : ∀ (bc bt : Bool),
      ψ.ofLp (Function.update (Function.update x₀ t bt) c bc) =
        (if bc then a c true * (U *ᵥ a t) bt else a c false * a t bt) * prodRest := by
    intro bc bt
    dsimp [ψ]
    rw [controlledGate_pureQubitState hct]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pureQubitState_apply]
    have hsplit : ∀ f : Fin n → Bool → ℂ,
        (∏ i : Fin n, f i (Function.update (Function.update x₀ t bt) c bc i)) =
          f c bc * (f t bt * ∏ i ∈ (Finset.univ.erase c).erase t, f i (x₀ i)) := fun f ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      have ht_mem : t ∈ Finset.univ.erase c :=
        Finset.mem_erase.mpr ⟨hct.symm, Finset.mem_univ t⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase c) _ ht_mem]
      simp only [Function.update_self, Function.update_of_ne hct.symm]
      congr 2
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_erase] at hi
      rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
    rw [hsplit, hsplit]
    have herase1 : (∏ i ∈ (Finset.univ.erase c).erase t,
        Function.update a c (qubitBasisVec false) i (x₀ i)) = prodRest :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_erase] at hi; rw [Function.update_of_ne hi.2.1]
    have herase2 : (∏ i ∈ (Finset.univ.erase c).erase t,
        Function.update (Function.update a t (U *ᵥ a t)) c (qubitBasisVec true) i (x₀ i)) =
        prodRest := Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_erase] at hi
      rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
    rw [herase1, herase2]
    cases bc <;> simp [Function.update_of_ne hct.symm, mul_assoc]
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hval := slice_eval false b_at
    rw [h0] at hval
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Bool.false_eq_true, ↓reduceIte] at hval
    exact mul_ne_zero (mul_ne_zero hα hb_at) hprod_ne hval.symm
  have hnot1 : ¬ cpRank ψ ≤ 1 := by
    rw [cpRank_le_iff, hasCPRankAtMost_iff]
    rintro ⟨B, hB⟩
    let d : Fin n → Bool → ℂ := fun i b ↦ B i b 0
    have hpure : pureQubitState d = ψ := by
      simpa [cpEval_def, d] using hB
    have hd_slice : ∀ bc bt : Bool,
        ψ.ofLp (Function.update (Function.update x₀ t bt) c bc) =
          d c bc * (d t bt * ∏ i ∈ (Finset.univ.erase c).erase t, d i (x₀ i)) := fun bc bt ↦ by
      rw [← hpure, pureQubitState_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      have ht_mem : t ∈ Finset.univ.erase c :=
        Finset.mem_erase.mpr ⟨hct.symm, Finset.mem_univ t⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase c) _ ht_mem]
      simp only [Function.update_self, Function.update_of_ne hct.symm]
      congr 2
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_erase] at hi
      rw [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1]
    let Q : ℂ := ∏ i ∈ (Finset.univ.erase c).erase t, d i (x₀ i)
    have h00 := (slice_eval false b_at).symm.trans (hd_slice false b_at)
    simp only [Bool.false_eq_true, ↓reduceIte] at h00
    have hdc0_ne : d c false ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at h00
      exact mul_ne_zero (mul_ne_zero hα hb_at) hprod_ne h00
    have hrel0 : ∀ bt : Bool, a c false * a t bt * prodRest = d c false * (d t bt * Q) :=
      fun bt ↦ by simpa [Q] using (slice_eval false bt).symm.trans (hd_slice false bt)
    have hrel1 : ∀ bt : Bool, a c true * (U *ᵥ a t) bt * prodRest = d c true * (d t bt * Q) :=
      fun bt ↦ by simpa [Q] using (slice_eval true bt).symm.trans (hd_slice true bt)
    let μ : ℂ := (d c true * a c false) / (d c false * a c true)
    refine hindep μ (funext fun bt ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, μ]
    have h_lhs : (d c false * a c true * prodRest) * (U *ᵥ a t) bt =
        (d c true * a c false * prodRest) * a t bt := by
      calc (d c false * a c true * prodRest) * (U *ᵥ a t) bt
          = d c false * (a c true * (U *ᵥ a t) bt * prodRest) := by ring
        _ = d c false * (d c true * (d t bt * Q)) := by rw [hrel1 bt]
        _ = d c true * (d c false * (d t bt * Q)) := by ring
        _ = d c true * (a c false * a t bt * prodRest) := by rw [← hrel0 bt]
        _ = (d c true * a c false * prodRest) * a t bt := by ring
    have hdenom : d c false * a c true ≠ 0 := mul_ne_zero hdc0_ne hβ
    have h_cancel := mul_right_cancel₀ hprod_ne
      (show (d c false * a c true * (U *ᵥ a t) bt) * prodRest =
          (d c true * a c false * a t bt) * prodRest by linear_combination h_lhs)
    rw [div_mul_eq_mul_div, eq_div_iff hdenom]
    linear_combination h_cancel
  have hpos : cpRank ψ ≠ 0 := mt cpRank_eq_zero_iff.mp hψ_ne
  change cpRank ψ = 2
  omega


/-- Concrete intended-domain witness on $2$ qubits: controlled-$X$ (CNOT) applied to
$H|0\rangle \otimes |0\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ produces the maximally
entangled Bell state of exact CP rank $2$. -/
theorem cpRank_bell_state_eq_two :
    let a : Fin 2 → Bool → ℂ := fun i ↦
      if i = 0 then hadamardMat *ᵥ qubitBasisVec false else qubitBasisVec false
    cpRank (controlledGate 0 1 pauliXComplexMat (pureQubitState a)) = 2 := by
  intro a
  refine cpRank_controlledGate_pure_eq_two (by decide) pauliXComplexMat
    (fun i hi0 hi1 ↦ by fin_cases i <;> contradiction) ?_ ?_ ?_ ?_
  · have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp [a, Matrix.mulVec, dotProduct, h2]
  · have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp [a, Matrix.mulVec, dotProduct, h2]
  · intro h0
    have := congr_fun h0 false
    simp [a] at this
  · intro μ hμ
    have hval := congr_fun hμ true
    simp [a, Matrix.mulVec, dotProduct] at hval

/-- Concrete separation witness for `qsimulate.tex:60`: on $|+\rangle \otimes |+\rangle$, both
control amplitudes $\alpha = a^{(0)}(0)$ and $\beta = a^{(0)}(1)$ equal $1/\sqrt{2} \ne 0$, yet
because $X|+\rangle = |+\rangle$, applying `CNOT` leaves $|+\rangle \otimes |+\rangle$ fixed
with exact CP rank $1$ (rather than $2$). -/
theorem cpRank_controlledGate_pure_one_witness :
    let a : Fin 2 → Bool → ℂ := fun _ ↦ hadamardMat *ᵥ qubitBasisVec false
    a 0 false ≠ 0 ∧ a 0 true ≠ 0 ∧
      controlledGate 0 1 pauliXComplexMat (pureQubitState a) = pureQubitState a ∧
      cpRank (controlledGate 0 1 pauliXComplexMat (pureQubitState a)) = 1 := by
  intro a
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have ha0 : a 0 false ≠ 0 := by
    simp [a, Matrix.mulVec, dotProduct, h2]
  have ha1 : a 0 true ≠ 0 := by
    simp [a, Matrix.mulVec, dotProduct, h2]
  have hXa : pauliXComplexMat *ᵥ a 1 = a 1 := by
    ext b
    cases b <;> simp [a, Matrix.mulVec, dotProduct]
  have hfix : controlledGate 0 1 pauliXComplexMat (pureQubitState a) = pureQubitState a := by
    have h1 : singleQubitGate 1 pauliXComplexMat (pureQubitState a) = pureQubitState a := by
      rw [singleQubitGate_pureQubitState, hXa, Function.update_eq_self]
    rw [controlledGate_eq_proj_sum 0 1 pauliXComplexMat, LinearMap.add_apply,
      LinearMap.comp_apply, h1]
    ext x
    simp only [PiLp.add_apply, singleQubitGate_apply, ← Finset.sum_add_distrib, ← add_mul]
    have hsum : ∀ b : Bool,
        projZeroMat (x 0) b + projOneMat (x 0) b = (1 : Matrix Bool Bool ℂ) (x 0) b := fun b ↦ by
      have := congr_fun (congr_fun projZeroMat_add_projOneMat (x 0)) b
      simpa using this
    simp_rw [hsum]
    rw [← singleQubitGate_apply, singleQubitGate_one, LinearMap.id_apply]
  have hrank : cpRank (controlledGate 0 1 pauliXComplexMat (pureQubitState a)) = 1 := by
    rw [hfix]
    refine cpRank_pureQubitState_eq_one fun i hi0 ↦ ?_
    exact ha0 (by simpa [a] using congr_fun hi0 false)
  exact ⟨ha0, ha1, hfix, hrank⟩


end Papers.arxiv_2104_11396
