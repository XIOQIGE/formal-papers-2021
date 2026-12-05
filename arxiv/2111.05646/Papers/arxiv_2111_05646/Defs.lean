module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Amplitude Damping HLDE Solver

Core mathematical definitions for the formalization of Romeiro and Brito,
*Quantum amplitude damping for solving homogeneous linear differential equations:
A noninterferometric algorithm* (`arXiv:2111.05646`, Sections 2–5 and Appendices A–C).

## Main definitions

* `spectralOpNorm`: the Euclidean operator 2-norm `‖A‖₂` of a complex square matrix.
* `exactSolution`, `normalizedState`, `normFactor`, `targetState`: exact analytical solution
  `x(t) = exp(t A) x₀` and normalized target quantum state `|x(t)⟩` (Section 3.1, Eq. 2).
* `posDefUnitary`, `posDefPhase`, `genUnitary`, `genPhase`: QPE unitaries `ℳ` for positive-definite
  (Section 3.2.2) and general Hermitian (Appendix B) matrices.
* `pauliY`, `rotY`, `ctrlRotY`, `simADGate`, `krausE0`, `krausE1`: single-qubit `sim`-AD circuit
  and amplitude damping Kraus operators (Section 3.2.3, Fig. 2, Eq. 5).
* `adAngle`, `genADAngle`, `dampingOp`, `genDampingOp`, `tensorKrausE0`, `simADChainUnitary`:
  `sim`-AD rotation angles and `l`-qubit damping operators `G₀` (Eqs. 6, 11, 14, Appendices A–B).
* `augmentedMatrix`, `augmentedVec`: `2N × 2N` block-diagonal augmentation for setting a
  `t`-independent lower bound on the success probability `p_S` (Section 4, Eq. 8).
-/

public section

namespace Papers.arxiv_2111_05646

open scoped ComplexOrder Matrix
open Matrix NormedSpace

section AugmentedVecSection

variable {ι : Type*}

/-- Augmented `2N`-dimensional initial condition vector `(y₀, x₀)` (Section 4, Eq. 8).
The `false` block carries `y₀` and the `true` block carries `x₀`. -/
def augmentedVec (y₀ x₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Bool × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 then x₀.ofLp p.2 else y₀.ofLp p.2

/-- Coordinates of `augmentedVec` on the auxiliary (`false`) block. -/
@[simp]
theorem augmentedVec_ofLp_false (y₀ x₀ : EuclideanSpace ℂ ι) (i : ι) :
    (augmentedVec y₀ x₀).ofLp (false, i) = y₀.ofLp i := by
  rfl

/-- Coordinates of `augmentedVec` on the solution (`true`) block. -/
@[simp]
theorem augmentedVec_ofLp_true (y₀ x₀ : EuclideanSpace ℂ ι) (i : ι) :
    (augmentedVec y₀ x₀).ofLp (true, i) = x₀.ofLp i := by
  rfl

end AugmentedVecSection

section BasicFintypeDefs

variable {ι : Type*} [Fintype ι]

/-- Normalized initial quantum state `|x₀⟩ = x₀ / ‖x₀‖` (Section 3.1, Eq. 2). -/
noncomputable def normalizedState (x₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((‖x₀‖ : ℂ)⁻¹) • x₀

/-- Formula for `normalizedState`. -/
theorem normalizedState_eq (x₀ : EuclideanSpace ℂ ι) :
    normalizedState x₀ = ((‖x₀‖ : ℂ)⁻¹) • x₀ := by
  rfl

/-- Row sparsity `s` of a matrix `A`: the maximum number of nonzero entries in any row
(Section 5.1, Appendix B). -/
noncomputable def rowSparsity (A : Matrix ι ι ℂ) : ℕ :=
  Finset.univ.sup fun i ↦ (Finset.univ.filter fun j ↦ A i j ≠ 0).card

/-- Characterization of `rowSparsity`: every row has at most `rowSparsity A` nonzero entries. -/
theorem card_row_nonzero_le_rowSparsity (A : Matrix ι ι ℂ) (i : ι) :
    (Finset.univ.filter fun j ↦ A i j ≠ 0).card ≤ rowSparsity A :=
  Finset.le_sup (f := fun r ↦ (Finset.univ.filter fun j ↦ A r j ≠ 0).card) (Finset.mem_univ i)

/-- Upper bound criterion for `rowSparsity`. -/
theorem rowSparsity_le_iff {A : Matrix ι ι ℂ} {s : ℕ} :
    rowSparsity A ≤ s ↔ ∀ i : ι, (Finset.univ.filter fun j ↦ A i j ≠ 0).card ≤ s := by
  simp [rowSparsity]

end BasicFintypeDefs

section SpectralAndState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean operator 2-norm `‖A‖₂` of a complex square matrix `A`, defined via
`Matrix.toEuclideanCLM`. -/
noncomputable def spectralOpNorm (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- Nonnegativity of `spectralOpNorm`. -/
theorem spectralOpNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ spectralOpNorm A :=
  norm_nonneg _

/-- The operator 2-norm of the zero matrix is `0`. -/
@[simp]
theorem spectralOpNorm_zero : spectralOpNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [spectralOpNorm]

/-- The operator 2-norm vanishes if and only if the matrix is zero. -/
theorem spectralOpNorm_eq_zero_iff {A : Matrix ι ι ℂ} :
    spectralOpNorm A = 0 ↔ A = 0 := by
  simp [spectralOpNorm]

/-- A nonzero matrix has strictly positive operator 2-norm. -/
theorem spectralOpNorm_pos_of_ne_zero {A : Matrix ι ι ℂ} (hA : A ≠ 0) :
    0 < spectralOpNorm A :=
  lt_of_le_of_ne (spectralOpNorm_nonneg A) (Ne.symm (spectralOpNorm_eq_zero_iff.not.mpr hA))

/-- Identification of `spectralOpNorm` with `‖toEuclideanCLM A‖`. -/
theorem spectralOpNorm_eq_norm_toEuclideanCLM (A : Matrix ι ι ℂ) :
    spectralOpNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  rfl

/-- Compatibility of `spectralOpNorm` with `Matrix.Norms.L2Operator`. -/
theorem spectralOpNorm_eq_l2OpNorm (A : Matrix ι ι ℂ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℂ)
    spectralOpNorm A = ‖A‖ := by
  rfl

/-- Compatibility of `spectralOpNorm` with scalar multiplication. -/
theorem spectralOpNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    spectralOpNorm (c • A) = ‖c‖ * spectralOpNorm A := by
  simp [spectralOpNorm, map_smul, norm_smul]

/-- Operator norm bound on matrix-vector action. -/
theorem norm_toEuclideanCLM_le (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ≤ spectralOpNorm A * ‖x‖ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm x

/-- Normalized matrix `Ā = A / ‖A‖₂` (Section 3.2.2). -/
noncomputable def normalizedMatrix (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((spectralOpNorm A : ℂ)⁻¹) • A

/-- Scalar-multiple characterization of `normalizedMatrix`. -/
theorem normalizedMatrix_eq (A : Matrix ι ι ℂ) :
    normalizedMatrix A = ((spectralOpNorm A : ℂ)⁻¹) • A := by
  rfl

/-- Exact analytical solution `x(t) = exp(t A) x₀` of the HLDE `dx/dt = A x`, `x(0) = x₀`
(Section 3.1). -/
noncomputable def exactSolution (A : Matrix ι ι ℂ) (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (exp ((t : ℂ) • A)) x₀

/-- Action formula for `exactSolution`. -/
theorem exactSolution_eq (A : Matrix ι ι ℂ) (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    exactSolution A x₀ t = Matrix.toEuclideanCLM (𝕜 := ℂ) (exp ((t : ℂ) • A)) x₀ := by
  rfl

/-- Initial value `exactSolution A x₀ 0 = x₀`. -/
@[simp]
theorem exactSolution_zero (A : Matrix ι ι ℂ) (x₀ : EuclideanSpace ℂ ι) :
    exactSolution A x₀ 0 = x₀ := by
  simp [exactSolution]

/-- Expansion coefficient `c̃_i = ⟨v_i, x₀⟩` of `x₀` in the orthonormal eigenbasis of a Hermitian
matrix `A` (Section 3.1). -/
noncomputable def eigenCoeff {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (i : ι) : ℂ :=
  hA.eigenvectorBasis.repr x₀ i

/-- Characterization of `eigenCoeff` as an inner product with the `i`-th eigenvector. -/
theorem eigenCoeff_eq_inner {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (i : ι) :
    eigenCoeff hA x₀ i = inner ℂ (hA.eigenvectorBasis i) x₀ :=
  hA.eigenvectorBasis.repr_apply_apply x₀ i

/-- Characterization of `eigenCoeff` via `eigenvectorBasis.repr`. -/
theorem eigenCoeff_eq_repr {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (i : ι) :
    eigenCoeff hA x₀ i = hA.eigenvectorBasis.repr x₀ i := by
  rfl

/-- Normalized eigenbasis expansion coefficient `c_i = c̃_i / ‖x₀‖` (Section 3.1). -/
noncomputable def normalizedCoeff {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (i : ι) : ℂ :=
  eigenCoeff hA (normalizedState x₀) i

/-- Relation `c_i = c̃_i / ‖x₀‖`. -/
theorem normalizedCoeff_eq_div {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (i : ι) :
    normalizedCoeff hA x₀ i = eigenCoeff hA x₀ i / (‖x₀‖ : ℂ) := by
  simp [normalizedCoeff, eigenCoeff, normalizedState, map_smul, div_eq_inv_mul]

/-- Normalization factor `γ(t) = ∑_i |c_i|² exp(-2 (‖A‖₂ - a_i) t)` (Section 3.1, Section 3.2.3,
Appendix B). -/
noncomputable def normFactor {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) : ℝ :=
  ∑ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2 *
    Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t)

/-- Expansion of `normFactor`. -/
theorem normFactor_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    normFactor hA x₀ t =
      ∑ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2 *
        Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t) := by
  rfl

/-- Normalized target quantum state `|x(t)⟩ = γ(t)^{-1/2} ∑_i exp(-(‖A‖₂ - a_i) t) c_i |v_i⟩`
(Section 3.1 Eq. 2 and Appendix B). -/
noncomputable def targetState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) : EuclideanSpace ℂ ι :=
  ((Real.sqrt (normFactor hA x₀ t) : ℂ)⁻¹) •
    ∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
      (normalizedCoeff hA x₀ i • hA.eigenvectorBasis i)

/-- Expansion of `targetState`. -/
theorem targetState_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    targetState hA x₀ t =
      ((Real.sqrt (normFactor hA x₀ t) : ℂ)⁻¹) •
        ∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
          (normalizedCoeff hA x₀ i • hA.eigenvectorBasis i) := by
  rfl

/-- Eigenphase `φ_i = 1 - a_i / ‖A‖₂` encoded by `ℳ = exp(-2πi Ā)` in the positive-definite
formulation (Section 3.2.2). -/
noncomputable def posDefPhase {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) : ℝ :=
  1 - hA.eigenvalues i / spectralOpNorm A

/-- Formula for `posDefPhase`. -/
theorem posDefPhase_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    posDefPhase hA i = 1 - hA.eigenvalues i / spectralOpNorm A := by
  rfl

/-- Unitary operator `ℳ = exp(-2πi Ā)` for QPE in the positive-definite case (Section 3.2.2). -/
noncomputable def posDefUnitary (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  exp ((-2 * Real.pi * Complex.I) • normalizedMatrix A)

/-- Formula for `posDefUnitary`. -/
theorem posDefUnitary_eq (A : Matrix ι ι ℂ) :
    posDefUnitary A = exp ((-2 * Real.pi * Complex.I) • normalizedMatrix A) := by
  rfl

/-- Eigenphase `φ_i^{gen} = ((L - 1) / (2 L)) (1 - a_i / ‖A‖₂)` in the generalized Hermitian
formulation (Appendix B). -/
noncomputable def genPhase {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (L : ℕ) (i : ι) : ℝ :=
  ((L : ℝ) - 1) / (2 * (L : ℝ)) * (1 - hA.eigenvalues i / spectralOpNorm A)

/-- Formula for `genPhase`. -/
theorem genPhase_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (L : ℕ) (i : ι) :
    genPhase hA L i =
      ((L : ℝ) - 1) / (2 * (L : ℝ)) * (1 - hA.eigenvalues i / spectralOpNorm A) := by
  rfl

/-- Rescaled and shifted Hamiltonian `((L - 1) / (2 L)) Ā + ((L + 1) / (2 L)) I` for the
generalized Hermitian QPE unitary (Appendix B, Eq. 12). -/
noncomputable def genHamiltonian (A : Matrix ι ι ℂ) (L : ℕ) : Matrix ι ι ℂ :=
  ((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) • normalizedMatrix A +
    ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- Formula for `genHamiltonian`. -/
theorem genHamiltonian_eq (A : Matrix ι ι ℂ) (L : ℕ) :
    genHamiltonian A L =
      ((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) • normalizedMatrix A +
        ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rfl

/-- Generalized QPE unitary `ℳ_{gen} = exp(-2πi (((L-1)/(2L)) Ā + ((L+1)/(2L)) I))`
(Appendix B, Eq. 12). -/
noncomputable def genUnitary (A : Matrix ι ι ℂ) (L : ℕ) : Matrix ι ι ℂ :=
  exp ((-2 * Real.pi * Complex.I) • genHamiltonian A L)

/-- Formula for `genUnitary`. -/
theorem genUnitary_eq (A : Matrix ι ι ℂ) (L : ℕ) :
    genUnitary A L = exp ((-2 * Real.pi * Complex.I) • genHamiltonian A L) := by
  rfl

/-- Nearest phase-register index `d = ⌊L φ⌉ mod L` in `ZMod L` (Section 3.2.2, Eq. 4). -/
noncomputable def nearestPhaseIndex (L : ℕ) (φ : ℝ) : ZMod L :=
  (round ((L : ℝ) * φ) : ℤ)

/-- Formula for `nearestPhaseIndex`. -/
theorem nearestPhaseIndex_eq (L : ℕ) (φ : ℝ) :
    nearestPhaseIndex L φ = (round ((L : ℝ) * φ) : ℤ) := by
  rfl

/-- `2N × 2N` block-diagonal augmented matrix `diag(‖A‖₂ I_N, A)` used to enforce a `t`-independent
lower bound on `p_S` (Section 4, Eq. 8). The `false` block corresponds to `y(t)` and the `true`
block corresponds to `x(t)`. -/
noncomputable def augmentedMatrix (A : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | false, false => if p.2 = q.2 then (spectralOpNorm A : ℂ) else 0
    | true, true => A p.2 q.2
    | _, _ => 0

/-- Evaluation of entries of `augmentedMatrix`. -/
theorem augmentedMatrix_apply (A : Matrix ι ι ℂ) (p q : Bool × ι) :
    augmentedMatrix A p q =
      match p.1, q.1 with
      | false, false => if p.2 = q.2 then (spectralOpNorm A : ℂ) else 0
      | true, true => A p.2 q.2
      | _, _ => 0 := by
  rfl

/-- Top-left block entries of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_false_false (A : Matrix ι ι ℂ) (i j : ι) :
    augmentedMatrix A (false, i) (false, j) = if i = j then (spectralOpNorm A : ℂ) else 0 := by
  rfl

/-- Bottom-right block entries of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_true_true (A : Matrix ι ι ℂ) (i j : ι) :
    augmentedMatrix A (true, i) (true, j) = A i j := by
  rfl

/-- Off-diagonal block entries (`false`, `true`) of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_false_true (A : Matrix ι ι ℂ) (i j : ι) :
    augmentedMatrix A (false, i) (true, j) = 0 := by
  rfl

/-- Off-diagonal block entries (`true`, `false`) of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_true_false (A : Matrix ι ι ℂ) (i j : ι) :
    augmentedMatrix A (true, i) (false, j) = 0 := by
  rfl

end SpectralAndState

section AmplitudeDampingDefs

/-- The complex Pauli `σ_y` matrix `[[0, -i], [i, 0]]` (Fig. 2 caption). -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | false, false => 0
    | false, true => -Complex.I
    | true, false => Complex.I
    | true, true => 0

/-- Entries of `pauliY`. -/
theorem pauliY_apply (a b : Bool) :
    pauliY a b =
      match a, b with
      | false, false => 0
      | false, true => -Complex.I
      | true, false => Complex.I
      | true, true => 0 := by
  rfl

/-- Single-qubit Y-rotation gate `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
(Section 3.2.3, Fig. 2). -/
noncomputable def rotY (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- Entries of `rotY`. -/
theorem rotY_apply (θ : ℝ) (a b : Bool) :
    rotY θ a b =
      match a, b with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- Controlled `R_y(θ)` gate on `env × sys` controlled on the system qubit (`.2`) and acting on
the environment qubit (`.1`) (Fig. 2). -/
noncomputable def ctrlRotY (θ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      if q.2 then rotY θ p.1 q.1
      else if p.1 = q.1 then 1 else 0
    else 0

/-- Entries of `ctrlRotY`. -/
theorem ctrlRotY_apply (θ : ℝ) (p q : Bool × Bool) :
    ctrlRotY θ p q =
      if p.2 = q.2 then
        if q.2 then rotY θ p.1 q.1
        else if p.1 = q.1 then 1 else 0
      else 0 := by
  rfl

/-- Two-qubit unitary circuit of a `sim`-AD module (`CNOT_{env → sys} · CR_y(θ)_{sys → env}`),
acting on `env × sys` (Section 3.2.3, Fig. 2). -/
noncomputable def simADGate (θ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Cslib.Quantum.Gate.cnotMatrix * ctrlRotY θ

/-- Factorization of `simADGate` into CNOT and controlled-`R_y(θ)`. -/
theorem simADGate_eq (θ : ℝ) :
    simADGate θ = Cslib.Quantum.Gate.cnotMatrix * ctrlRotY θ := by
  rfl

/-- Amplitude damping Kraus operator `E₀(θ) = diag(1, cos(θ/2))` (Section 3.2.3, Eq. 5). -/
noncomputable def krausE0 (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | false, false => 1
    | true, true => (Real.cos (θ / 2) : ℂ)
    | _, _ => 0

/-- Entries of `krausE0`. -/
theorem krausE0_apply (θ : ℝ) (a b : Bool) :
    krausE0 θ a b =
      match a, b with
      | false, false => 1
      | true, true => (Real.cos (θ / 2) : ℂ)
      | _, _ => 0 := by
  rfl

/-- Amplitude damping Kraus operator `E₁(θ) = [[0, sin(θ/2)], [0, 0]]` (Section 3.2.3, Eq. 5). -/
noncomputable def krausE1 (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | false, true => (Real.sin (θ / 2) : ℂ)
    | _, _ => 0

/-- Entries of `krausE1`. -/
theorem krausE1_apply (θ : ℝ) (a b : Bool) :
    krausE1 θ a b =
      match a, b with
      | false, true => (Real.sin (θ / 2) : ℂ)
      | _, _ => 0 := by
  rfl

/-- Design rotation angle `θ_k = arccos(2 exp(-‖A‖₂ 2^{k+1} t / 2^l) - 1)` for the `k`-th
`sim`-AD module in the positive-definite formulation (Section 3.2.3, Eq. 6). -/
noncomputable def adAngle (aNorm t : ℝ) (l k : ℕ) : ℝ :=
  Real.arccos (2 * Real.exp (-aNorm * (2 : ℝ) ^ (k + 1) * t / ((2 ^ l : ℕ) : ℝ)) - 1)

/-- Formula for `adAngle`. -/
theorem adAngle_eq (aNorm t : ℝ) (l k : ℕ) :
    adAngle aNorm t l k =
      Real.arccos (2 * Real.exp (-aNorm * (2 : ℝ) ^ (k + 1) * t / ((2 ^ l : ℕ) : ℝ)) - 1) := by
  rfl

/-- Design rotation angle `θ_k^{gen} = arccos(2 exp(-‖A‖₂ 2^{k+2} t / (2^l - 1)) - 1)` for the
`k`-th `sim`-AD module in the generalized Hermitian formulation (Appendix B, Eq. 14). -/
noncomputable def genADAngle (aNorm t : ℝ) (l k : ℕ) : ℝ :=
  Real.arccos (2 * Real.exp (-aNorm * (2 : ℝ) ^ (k + 2) * t / (((2 ^ l : ℕ) : ℝ) - 1)) - 1)

/-- Formula for `genADAngle`. -/
theorem genADAngle_eq (aNorm t : ℝ) (l k : ℕ) :
    genADAngle aNorm t l k =
      Real.arccos
        (2 * Real.exp (-aNorm * (2 : ℝ) ^ (k + 2) * t / (((2 ^ l : ℕ) : ℝ) - 1)) - 1) := by
  rfl

/-- Unsigned binary value `∑_{k < l} b_k 2^k` of an `l`-qubit bitstring (Appendix A). -/
def bitsToNat {l : ℕ} (b : Fin l → Bool) : ℕ :=
  ∑ k : Fin l, if b k then 2 ^ k.val else 0

/-- Expansion of `bitsToNat`. -/
theorem bitsToNat_eq {l : ℕ} (b : Fin l → Bool) :
    bitsToNat b = ∑ k : Fin l, if b k then 2 ^ k.val else 0 := by
  rfl

/-- `l`-bit binary expansion of a natural number `n`. -/
def natToBits (l n : ℕ) : Fin l → Bool :=
  fun k ↦ n.testBit k.val

/-- `bitsToNat b` is strictly bounded by `2 ^ l`. -/
theorem bitsToNat_lt {l : ℕ} (b : Fin l → Bool) : bitsToNat b < 2 ^ l := by
  induction l with
  | zero => simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : bitsToNat (fun k : Fin m ↦ b k.castSucc) < 2 ^ m := ih _
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : (if b (Fin.last m) then 2 ^ m else 0) ≤ 2 ^ m := by
      split_ifs <;> omega
    calc (∑ k : Fin m, if b k.castSucc then 2 ^ k.val else 0) +
          (if b (Fin.last m) then 2 ^ m else 0)
        < 2 ^ m + 2 ^ m := Nat.add_lt_add_of_lt_of_le hprev hlast
      _ = 2 ^ (m + 1) := by ring

/-- Test-bit inversion of `bitsToNat`. -/
theorem testBit_bitsToNat {l : ℕ} (b : Fin l → Bool) (k : Fin l) :
    (bitsToNat b).testBit k.val = b k := by
  induction l with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := bitsToNat (fun j : Fin m ↦ b j.castSucc)
    have hlo : lo < 2 ^ m := bitsToNat_lt _
    have hsum : (∑ j : Fin m, if b j.castSucc then 2 ^ j.val else 0) = lo := rfl
    rw [hsum]
    cases hlast : b (Fin.last m) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.val_last, hlast]
        exact Nat.testBit_lt_two_pow hlo
      · intro j
        simpa [lo] using ih (fun r ↦ b r.castSucc) j
    | true =>
      simp only [↓reduceIte]
      have hxor : lo + 2 ^ m = 2 ^ m * 1 + lo := by ring
      rw [hxor]
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.val_last, hlast]
        rw [Nat.testBit_two_pow_mul_add _ hlo]
        simp
      · intro j
        have hj : j.val < m := j.isLt
        simp only [Fin.val_castSucc]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ m = 2 ^ j.val * (2 * 2 ^ (m - j.val - 1)) := by
          rw [← pow_succ', ← pow_add, show j.val + (m - j.val - 1 + 1) = m by omega]
        rw [mul_one, hpow, Nat.mul_add_div (by positivity), Nat.mul_add_mod,
          ← Nat.testBit_eq_decide_div_mod_eq]
        simpa [lo] using ih (fun r ↦ b r.castSucc) j

/-- Left inverse: `natToBits l (bitsToNat b) = b`. -/
@[simp]
theorem natToBits_bitsToNat {l : ℕ} (b : Fin l → Bool) :
    natToBits l (bitsToNat b) = b := by
  ext k
  exact testBit_bitsToNat b k

/-- Right inverse modulo `2 ^ l`: `bitsToNat (natToBits l n) = n % 2 ^ l`. -/
@[simp]
theorem bitsToNat_natToBits (l n : ℕ) :
    bitsToNat (natToBits l n) = n % 2 ^ l := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < l
  · rw [testBit_bitsToNat (natToBits l n) ⟨k, hk⟩, natToBits, Nat.testBit_mod_two_pow]
    simp [hk]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega)
      (Nat.not_lt.mp hk))), Nat.testBit_mod_two_pow]
    simp [hk]

/-- Canonical equivalence `(Fin l → Bool) ≃ ZMod (2 ^ l)` via little-endian binary encoding. -/
def bitsEquivZMod (l : ℕ) : (Fin l → Bool) ≃ ZMod (2 ^ l) where
  toFun b := (bitsToNat b : ZMod (2 ^ l))
  invFun j := natToBits l j.val
  left_inv b := by
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    have hval : ((bitsToNat b : ZMod (2 ^ l)).val) = bitsToNat b := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt b)]
    simp [hval]
  right_inv j := by
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    have hlt : j.val < 2 ^ l := j.val_lt
    simp [Nat.mod_eq_of_lt hlt]

/-- Value of `(bitsEquivZMod l b).val` equals `bitsToNat b`. -/
@[simp]
theorem val_bitsEquivZMod {l : ℕ} (b : Fin l → Bool) :
    (bitsEquivZMod l b).val = bitsToNat b := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  change ((bitsToNat b : ZMod (2 ^ l)).val) = bitsToNat b
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt b)]

/-- `l`-qubit tensor product `⨂_{k=0}^{l-1} E₀(θ_k)` acting on `Fin l → Bool` (Section 3.2.3,
Appendix A). -/
noncomputable def tensorKrausE0 {l : ℕ} (θ : Fin l → ℝ) :
    Matrix (Fin l → Bool) (Fin l → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ k : Fin l, krausE0 (θ k) (x k) (y k)

/-- Entries of `tensorKrausE0`. -/
theorem tensorKrausE0_apply {l : ℕ} (θ : Fin l → ℝ) (x y : Fin l → Bool) :
    tensorKrausE0 θ x y = ∏ k : Fin l, krausE0 (θ k) (x k) (y k) := by
  rfl

/-- Parallel chain of `l` two-qubit `sim`-AD gates acting on `(env, phase)` registers
`(Fin l → Bool) × (Fin l → Bool)` (Section 3.2.3, Fig. 1). -/
noncomputable def simADChainUnitary {l : ℕ} (θ : Fin l → ℝ) :
    Matrix ((Fin l → Bool) × (Fin l → Bool)) ((Fin l → Bool) × (Fin l → Bool)) ℂ :=
  Matrix.of fun p q ↦ ∏ k : Fin l, simADGate (θ k) (p.1 k, p.2 k) (q.1 k, q.2 k)

/-- Entries of `simADChainUnitary`. -/
theorem simADChainUnitary_apply {l : ℕ} (θ : Fin l → ℝ)
    (p q : (Fin l → Bool) × (Fin l → Bool)) :
    simADChainUnitary θ p q = ∏ k : Fin l, simADGate (θ k) (p.1 k, p.2 k) (q.1 k, q.2 k) := by
  rfl

/-- Diagonal non-unitary damping operator `G₀ = ∑_j exp(-‖A‖₂ j t / 2^l) |j⟩⟨j|` on the phase
register `ZMod (2^l)` in the positive-definite formulation (Section 3.2.3, Appendix A Eq. 11). -/
noncomputable def dampingOp (aNorm t : ℝ) (l : ℕ) :
    Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ :=
  Matrix.diagonal fun j ↦
    (Real.exp (-aNorm * (j.val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) : ℂ)

/-- Diagonal characterization of `dampingOp`. -/
theorem dampingOp_eq_diagonal (aNorm t : ℝ) (l : ℕ) :
    dampingOp aNorm t l =
      Matrix.diagonal fun j : ZMod (2 ^ l) ↦
        (Real.exp (-aNorm * (j.val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) : ℂ) := by
  rfl

/-- Diagonal non-unitary damping operator `G₀^{gen} = ∑_j exp(-2 ‖A‖₂ j t / (2^l - 1)) |j⟩⟨j|`
on `ZMod (2^l)` in the generalized Hermitian formulation (Appendix B). -/
noncomputable def genDampingOp (aNorm t : ℝ) (l : ℕ) :
    Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ :=
  Matrix.diagonal fun j ↦
    (Real.exp (-2 * aNorm * (j.val : ℝ) * t / (((2 ^ l : ℕ) : ℝ) - 1)) : ℂ)

/-- Diagonal characterization of `genDampingOp`. -/
theorem genDampingOp_eq_diagonal (aNorm t : ℝ) (l : ℕ) :
    genDampingOp aNorm t l =
      Matrix.diagonal fun j : ZMod (2 ^ l) ↦
        (Real.exp (-2 * aNorm * (j.val : ℝ) * t / (((2 ^ l : ℕ) : ℝ) - 1)) : ℂ) := by
  rfl

end AmplitudeDampingDefs

end Papers.arxiv_2111_05646

end
