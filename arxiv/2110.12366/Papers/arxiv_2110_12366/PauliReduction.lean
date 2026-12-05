module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.ContinuousFlowProperties
public import Papers.arxiv_2110_12366.DiscreteSphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pauli Matrix Reduction of the Continuous Lohe Matrix Model (`d = 2`)

Formalizes the `d = 2` Pauli parametrization `(B-5-1)` and `(B-5-2)` of the continuous Lohe
matrix model from Section 2.2 of `arXiv:2110.12366v3`, together with a concrete counterexample
exposing the sign-flip discrepancy in the literal `4 × 4` skew-symmetric matrix printed in
Section 2.2 (`main.tex:319-325`), proved under standard Lean axioms.

## Main declarations

- Pauli matrices and unitary parametrization: `pauliSigma1`, `pauliSigma2`, `pauliSigma3`,
  `pauliFourVecMatrix`, `pauliUnitary`, `pauliHamiltonian`, `pauliUnitary_mem_unitaryGroup_iff`.
- Skew-symmetric matrices and reduced ODE `(B-5-1)` / `(B-5-2)`: `pauliSkewOmega`,
  `pauliSkewOmegaLiteral`, `IsContinuousPauliLoheSol`, `IsContinuousPauliLoheSol.norm_eq_one`,
  `isContinuousLoheMatrixSol_pauliUnitary`, `isContinuousPauliLoheSol_of_pauliUnitary`,
  `isContinuousLoheMatrixSol_pauliUnitary_iff`, `isContinuousLoheRightInvSol_pauliUnitary`,
  `isContinuousPauliLoheSol_zero_iff`, `pauliSkewOmegaLiteral_not_reduction`.

## Source correspondence

Corresponds to Section 2.2 (`\label{sec:2.2}`, lines 287–329) of
`main.tex` (`arXiv:2110.12366v3`).

## Formalization notes

Using the Pauli matrices `\sigma_1, \sigma_2, \sigma_3` defined at `main.tex:296-308`, the
reduced ODE `(B-5-1)` requires `pauliSkewOmega` (matching `(B-5-1)` under `pauliSigma1/2/3`),
whereas the literal matrix `pauliSkewOmegaLiteral` printed at `main.tex:319-325` flips the sign
of the upper-left `3 × 3` block; `pauliSkewOmegaLiteral_not_reduction` witnesses this mismatch.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix

/-! ### `d = 2` Pauli Reduction `(B-5-1)` and `(B-5-2)` -/

section PauliReduction

/-- First Pauli matrix `\sigma_1` in the `d = 2` parametrization of Section 2.2. -/
def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

theorem pauliSigma1_def : pauliSigma1 = Matrix.of ![![1, 0], ![0, -1]] := by rfl

@[simp]
theorem pauliSigma1_apply (a b : Fin 2) :
    pauliSigma1 a b = ![![(1 : ℂ), 0], ![0, -1]] a b := by rfl

/-- Second Pauli matrix `\sigma_2` in the `d = 2` parametrization of Section 2.2. -/
def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

theorem pauliSigma2_def :
    pauliSigma2 = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by rfl

@[simp]
theorem pauliSigma2_apply (a b : Fin 2) :
    pauliSigma2 a b = ![![0, -Complex.I], ![Complex.I, 0]] a b := by rfl

/-- Third Pauli matrix `\sigma_3` in the `d = 2` parametrization of Section 2.2. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

theorem pauliSigma3_def : pauliSigma3 = Matrix.of ![![0, 1], ![1, 0]] := by rfl

@[simp]
theorem pauliSigma3_apply (a b : Fin 2) :
    pauliSigma3 a b = ![![(0 : ℂ), 1], ![1, 0]] a b := by rfl

/-- Quaternion-type `2 × 2` matrix `\mathrm{i} \sum_{k=1}^3 x^k \sigma_k + x^4 I_2` associated
with a four-vector `\mathbf{x} \in \mathbb{R}^4`. -/
noncomputable def pauliFourVecMatrix (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • ((x 0 : ℂ) • pauliSigma1 + (x 1 : ℂ) • pauliSigma2 + (x 2 : ℂ) • pauliSigma3) +
    (x 3 : ℂ) • 1

theorem pauliFourVecMatrix_def (x : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix x =
      Complex.I •
          ((x 0 : ℂ) • pauliSigma1 + (x 1 : ℂ) • pauliSigma2 + (x 2 : ℂ) • pauliSigma3) +
        (x 3 : ℂ) • 1 := by rfl

@[simp]
theorem pauliFourVecMatrix_apply (x : EuclideanSpace ℝ (Fin 4)) (a b : Fin 2) :
    pauliFourVecMatrix x a b =
      ![![(x 3 : ℂ) + Complex.I * (x 0 : ℂ), (x 1 : ℂ) + Complex.I * (x 2 : ℂ)],
        ![-(x 1 : ℂ) + Complex.I * (x 2 : ℂ), (x 3 : ℂ) - Complex.I * (x 0 : ℂ)]] a b := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliFourVecMatrix_def, pauliSigma1_def, pauliSigma2_def, pauliSigma3_def]
  · ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring

private lemma norm_sq_fin4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `pauliFourVecMatrix x` satisfies `Mᴴ * M = ‖x‖^2 I_2`. -/
theorem pauliFourVecMatrix_conjTranspose_mul (x : EuclideanSpace ℝ (Fin 4)) :
    (pauliFourVecMatrix x)ᴴ * pauliFourVecMatrix x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) =
      (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 := by
    rw [norm_sq_fin4]; push_cast; ring
  rw [hnorm]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring_nf)
  · rw [Complex.I_sq]; ring
  · rw [Complex.I_sq]; ring

/-- `pauliFourVecMatrix x` satisfies `M * Mᴴ = ‖x‖^2 I_2`. -/
theorem pauliFourVecMatrix_mul_conjTranspose (x : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix x * (pauliFourVecMatrix x)ᴴ =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) =
      (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 := by
    rw [norm_sq_fin4]; push_cast; ring
  rw [hnorm]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring_nf)
  · rw [Complex.I_sq]; ring
  · rw [Complex.I_sq]; ring

/-- Unitary matrix parametrization
`U(\theta, \mathbf{x}) := e^{-\mathrm{i}\theta}(\mathrm{i}\sum_{k=1}^3 x^k\sigma_k + x^4 I_2)`. -/
noncomputable def pauliUnitary (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (-(Complex.I * (θ : ℂ))) • pauliFourVecMatrix x

theorem pauliUnitary_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    pauliUnitary θ x = Complex.exp (-(Complex.I * (θ : ℂ))) • pauliFourVecMatrix x := by rfl

@[simp]
theorem pauliUnitary_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (a b : Fin 2) :
    pauliUnitary θ x a b =
      Complex.exp (-(Complex.I * (θ : ℂ))) * pauliFourVecMatrix x a b := by rfl

private lemma star_exp_neg_I_real (θ : ℝ) :
    star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma exp_neg_I_mul_conj_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) * star (Complex.exp (-(Complex.I * (θ : ℂ)))) = 1 := by
  rw [star_exp_neg_I_real, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- `pauliUnitary θ x` is unitary if and only if `‖x‖ = 1`. -/
theorem pauliUnitary_mem_unitaryGroup_iff (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    pauliUnitary θ x ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔ ‖x‖ = 1 := by
  have hmul : (pauliUnitary θ x)ᴴ * pauliUnitary θ x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliUnitary_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (star _), exp_neg_I_mul_conj_real, one_smul,
      pauliFourVecMatrix_conjTranspose_mul]
  have hmul2 : pauliUnitary θ x * (pauliUnitary θ x)ᴴ =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliUnitary_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, exp_neg_I_mul_conj_real, one_smul, pauliFourVecMatrix_mul_conjTranspose]
  constructor
  · intro hU
    have h00 := congr_fun (congr_fun hU.1 0) 0
    change ((pauliUnitary θ x)ᴴ * pauliUnitary θ x) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h00
    rw [hmul] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hsq : ‖x‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h00)
    nlinarith [norm_nonneg x]
  · intro hx
    rw [Matrix.mem_unitaryGroup_iff]
    change pauliUnitary θ x * (pauliUnitary θ x)ᴴ = 1
    rw [hmul2, hx]; simp

/-- Hermitian Hamiltonian `H(\omega, \nu) := \sum_{k=1}^3 \omega^k \sigma_k + \nu I_2`. -/
def pauliHamiltonian (ω : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ω 0 : ℂ) • pauliSigma1 + (ω 1 : ℂ) • pauliSigma2 + (ω 2 : ℂ) • pauliSigma3 + (ν : ℂ) • 1

theorem pauliHamiltonian_def (ω : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    pauliHamiltonian ω ν =
      (ω 0 : ℂ) • pauliSigma1 + (ω 1 : ℂ) • pauliSigma2 + (ω 2 : ℂ) • pauliSigma3 +
        (ν : ℂ) • 1 := by rfl

@[simp]
theorem pauliHamiltonian_apply (ω : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (a b : Fin 2) :
    pauliHamiltonian ω ν a b =
      ![![(ω 0 : ℂ) + (ν : ℂ), (ω 2 : ℂ) - Complex.I * (ω 1 : ℂ)],
        ![(ω 2 : ℂ) + Complex.I * (ω 1 : ℂ), -(ω 0 : ℂ) + (ν : ℂ)]] a b := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliHamiltonian_def, pauliSigma1_def, pauliSigma2_def, pauliSigma3_def] <;> ring

/-- `pauliHamiltonian ω ν` is Hermitian for every `\omega \in \mathbb{R}^3` and
`\nu \in \mathbb{R}`. -/
@[simp]
theorem isHermitian_pauliHamiltonian (ω : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    (pauliHamiltonian ω ν).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- Corrected `4 × 4` skew-symmetric matrix `\Omega(\omega)` consistent with `(B-5-1)` and the
Pauli matrix convention `pauliSigma1`, `pauliSigma2`, `pauliSigma3`. -/
def pauliSkewOmega (ω : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, ω 2, -ω 1, -ω 0],
      ![-ω 2, 0, ω 0, -ω 1],
      ![ω 1, -ω 0, 0, -ω 2],
      ![ω 0, ω 1, ω 2, 0]]

theorem pauliSkewOmega_def (ω : EuclideanSpace ℝ (Fin 3)) :
    pauliSkewOmega ω =
      Matrix.of
        ![![0, ω 2, -ω 1, -ω 0],
          ![-ω 2, 0, ω 0, -ω 1],
          ![ω 1, -ω 0, 0, -ω 2],
          ![ω 0, ω 1, ω 2, 0]] := by rfl

@[simp]
theorem pauliSkewOmega_apply (ω : EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    pauliSkewOmega ω a b =
      ![![0, ω 2, -ω 1, -ω 0],
        ![-ω 2, 0, ω 0, -ω 1],
        ![ω 1, -ω 0, 0, -ω 2],
        ![ω 0, ω 1, ω 2, 0]] a b := by rfl

/-- `pauliSkewOmega ω` is skew-symmetric. -/
@[simp]
theorem transpose_pauliSkewOmega (ω : EuclideanSpace ℝ (Fin 3)) :
    (pauliSkewOmega ω)ᵀ = -pauliSkewOmega ω := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Literal `4 × 4` skew-symmetric matrix printed in Section 2.2 (with upper-left `3 × 3` block
opposite in sign to `pauliSkewOmega`). -/
def pauliSkewOmegaLiteral (ω : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, -ω 2, ω 1, -ω 0],
      ![ω 2, 0, -ω 0, -ω 1],
      ![-ω 1, ω 0, 0, -ω 2],
      ![ω 0, ω 1, ω 2, 0]]

theorem pauliSkewOmegaLiteral_def (ω : EuclideanSpace ℝ (Fin 3)) :
    pauliSkewOmegaLiteral ω =
      Matrix.of
        ![![0, -ω 2, ω 1, -ω 0],
          ![ω 2, 0, -ω 0, -ω 1],
          ![-ω 1, ω 0, 0, -ω 2],
          ![ω 0, ω 1, ω 2, 0]] := by rfl

@[simp]
theorem pauliSkewOmegaLiteral_apply (ω : EuclideanSpace ℝ (Fin 3)) (a b : Fin 4) :
    pauliSkewOmegaLiteral ω a b =
      ![![0, -ω 2, ω 1, -ω 0],
        ![ω 2, 0, -ω 0, -ω 1],
        ![-ω 1, ω 0, 0, -ω 2],
        ![ω 0, ω 1, ω 2, 0]] a b := by rfl

/-- `pauliSkewOmegaLiteral ω` is skew-symmetric. -/
@[simp]
theorem transpose_pauliSkewOmegaLiteral (ω : EuclideanSpace ℝ (Fin 3)) :
    (pauliSkewOmegaLiteral ω)ᵀ = -pauliSkewOmegaLiteral ω := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Reduced `5N`-dimensional Pauli–Lohe system `(B-5-1)` for phases `\theta_i` and four-vectors
`\mathbf{x}_i \in \mathbb{R}^4` on `[0, \infty)`. -/
def IsContinuousPauliLoheSol {N : ℕ} (ω : Fin N → EuclideanSpace ℝ (Fin 3)) (ν : Fin N → ℝ)
    (κ : ℝ) (θ : Fin N → ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  (∀ i : Fin N, ContinuousOn (θ i) (Ici 0) ∧ ContinuousOn (x i) (Ici 0)) ∧
    ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      ∃ (θ' : ℝ) (x' : EuclideanSpace ℝ (Fin 4)),
        HasDerivAt (θ i) θ' t ∧ HasDerivAt (x i) x' t ∧
          ‖x i t‖ ^ 2 * θ' =
            ν i + (κ / (N : ℝ)) * ∑ k : Fin N,
              Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) ∧
          ‖x i t‖ ^ 2 • x' =
            Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i t) +
              (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k t - θ i t) •
                (‖x i t‖ ^ 2 • x k t - inner ℝ (x i t) (x k t) • x i t)

theorem isContinuousPauliLoheSol_def {N : ℕ} (ω : Fin N → EuclideanSpace ℝ (Fin 3))
    (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)) :
    IsContinuousPauliLoheSol ω ν κ θ x =
      ((∀ i : Fin N, ContinuousOn (θ i) (Ici 0) ∧ ContinuousOn (x i) (Ici 0)) ∧
        ∀ i : Fin N, ∀ t : ℝ, 0 < t →
          ∃ (θ' : ℝ) (x' : EuclideanSpace ℝ (Fin 4)),
            HasDerivAt (θ i) θ' t ∧ HasDerivAt (x i) x' t ∧
              ‖x i t‖ ^ 2 * θ' =
                ν i + (κ / (N : ℝ)) * ∑ k : Fin N,
                  Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) ∧
              ‖x i t‖ ^ 2 • x' =
                Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i t) +
                  (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k t - θ i t) •
                    (‖x i t‖ ^ 2 • x k t - inner ℝ (x i t) (x k t) • x i t)) := by rfl

@[simp]
theorem isContinuousPauliLoheSol_iff {N : ℕ} {ω : Fin N → EuclideanSpace ℝ (Fin 3)}
    {ν : Fin N → ℝ} {κ : ℝ} {θ : Fin N → ℝ → ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsContinuousPauliLoheSol ω ν κ θ x ↔
      ((∀ i : Fin N, ContinuousOn (θ i) (Ici 0) ∧ ContinuousOn (x i) (Ici 0)) ∧
        ∀ i : Fin N, ∀ t : ℝ, 0 < t →
          ∃ (θ' : ℝ) (x' : EuclideanSpace ℝ (Fin 4)),
            HasDerivAt (θ i) θ' t ∧ HasDerivAt (x i) x' t ∧
              ‖x i t‖ ^ 2 * θ' =
                ν i + (κ / (N : ℝ)) * ∑ k : Fin N,
                  Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) ∧
              ‖x i t‖ ^ 2 • x' =
                Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i t) +
                  (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k t - θ i t) •
                    (‖x i t‖ ^ 2 • x k t - inner ℝ (x i t) (x k t) • x i t)) := by rfl

/-- Unit-norm preservation for solutions of `(B-5-1)`: if `‖\mathbf{x}_i(0)‖ = 1`, then
`‖\mathbf{x}_i(t)‖ = 1` for all `t \ge 0`. -/
theorem IsContinuousPauliLoheSol.norm_eq_one {N : ℕ} {ω : Fin N → EuclideanSpace ℝ (Fin 3)}
    {ν : Fin N → ℝ} {κ : ℝ} {θ : Fin N → ℝ → ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hsol : IsContinuousPauliLoheSol ω ν κ θ x) (hx₀ : ∀ i, ‖x i 0‖ = 1) (i : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : ‖x i t‖ = 1 := by
  obtain ⟨hcont, hderiv⟩ := isContinuousPauliLoheSol_iff.1 hsol
  have hsq : ‖x i t‖ ^ 2 = ‖x i 0‖ ^ 2 := by
    refine eq_on_Ici_of_hasDerivAt_zero (((hcont i).2.norm).pow 2) (fun s hs ↦ ?_) ht
    obtain ⟨_, x', _, hx', _, hx_eq⟩ := hderiv i s hs
    have hdot : ‖x i s‖ ^ 2 * inner ℝ (x i s) x' = 0 := by
      have h1 : inner ℝ (x i s) (‖x i s‖ ^ 2 • x') = ‖x i s‖ ^ 2 * inner ℝ (x i s) x' := by
        rw [inner_smul_right]
      have h2 : inner ℝ (x i s)
          (Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i s) +
            (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k s - θ i s) •
              (‖x i s‖ ^ 2 • x k s - inner ℝ (x i s) (x k s) • x i s)) = 0 := by
        have hskew : inner ℝ (Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i s)) (x i s) = 0 :=
          inner_toEuclideanLin_self_of_skewSymm (transpose_pauliSkewOmega (ω i)) (x i s)
        rw [real_inner_comm] at hskew
        simp only [inner_add_right, hskew, zero_add, inner_smul_right, inner_sum,
          inner_sub_right, real_inner_self_eq_norm_sq]
        have hterm : ∀ k : Fin N, Real.cos (θ k s - θ i s) *
            (‖x i s‖ ^ 2 * inner ℝ (x i s) (x k s) -
              inner ℝ (x i s) (x k s) * ‖x i s‖ ^ 2) = 0 := fun k ↦ by ring
        simp [hterm]
      rw [← h1, hx_eq, h2]
    have hinner0 : inner ℝ (x i s) x' = 0 := by
      by_cases hn : ‖x i s‖ = 0
      · have hx0 : x i s = 0 := norm_eq_zero.1 hn
        simp [hx0]
      · exact (mul_eq_zero.1 hdot).resolve_left (pow_ne_zero 2 hn)
    exact hx'.norm_sq.congr_deriv (by simp [hinner0])
  rw [hx₀ i, one_pow] at hsq
  nlinarith [norm_nonneg (x i t)]

private lemma pauliFourVecMatrix_skew_identity (ω : EuclideanSpace ℝ (Fin 3)) (ν : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix (Matrix.toEuclideanLin (pauliSkewOmega ω) v) -
        (Complex.I * (ν : ℂ)) • pauliFourVecMatrix v =
      -(Complex.I) • pauliHamiltonian ω ν * pauliFourVecMatrix v := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, pauliFourVecMatrix_apply, pauliHamiltonian_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, pauliSkewOmega_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
      push_cast; ring_nf; simp only [hI2, hI3]; ring)

private lemma pauliFourVecMatrix_coupling_identity (v w : EuclideanSpace ℝ (Fin 4)) (dθ : ℝ) :
    ((2 : ℂ)⁻¹ •
      (Complex.exp (-(Complex.I * (dθ : ℂ))) • (pauliFourVecMatrix w * (pauliFourVecMatrix v)ᴴ) -
        Complex.exp (Complex.I * (dθ : ℂ)) • (pauliFourVecMatrix v * (pauliFourVecMatrix w)ᴴ))) *
        pauliFourVecMatrix v =
      (Real.cos dθ : ℂ) •
          (((‖v‖ ^ 2 : ℝ) : ℂ) • pauliFourVecMatrix w -
            ((inner ℝ v w : ℝ) : ℂ) • pauliFourVecMatrix v) -
        (Complex.I * ((Real.sin dθ * inner ℝ v w : ℝ) : ℂ)) • pauliFourVecMatrix v := by
  have hcos_pos : Complex.exp (Complex.I * (dθ : ℂ)) =
      (Real.cos dθ : ℂ) + Complex.I * (Real.sin dθ : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm Complex.I]
  have hcos : Complex.exp (-(Complex.I * (dθ : ℂ))) =
      (Real.cos dθ : ℂ) - Complex.I * (Real.sin dθ : ℂ) := by
    have hneg : Complex.exp (-(Complex.I * (dθ : ℂ))) =
        Complex.exp (Complex.I * ((-dθ : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hneg, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hnorm : ((‖v‖ ^ 2 : ℝ) : ℂ) =
      (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2 := by
    rw [norm_sq_fin4]; push_cast; ring
  have hinner : ((inner ℝ v w : ℝ) : ℂ) =
      (v 0 : ℂ) * (w 0 : ℂ) + (v 1 : ℂ) * (w 1 : ℂ) +
        (v 2 : ℂ) * (w 2 : ℂ) + (v 3 : ℂ) * (w 3 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hc_eq : Complex.cos (dθ : ℂ) = (Real.cos dθ : ℂ) := (Complex.ofReal_cos dθ).symm
  have hs_eq : Complex.sin (dθ : ℂ) = (Real.sin dθ : ℂ) := (Complex.ofReal_sin dθ).symm
  rw [hcos, hcos_pos, hnorm]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, smul_eq_mul, pauliFourVecMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Complex.star_def, map_add, map_sub, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal];
      push_cast; simp only [hc_eq, hs_eq, hinner]; ring_nf; simp only [hI2, hI3, hI4]; ring)

private lemma pauliFourVecMatrix_add (x y : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix (x + y) = pauliFourVecMatrix x + pauliFourVecMatrix y := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma pauliFourVecMatrix_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix (c • x) = (c : ℂ) • pauliFourVecMatrix x := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma pauliFourVecMatrix_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix (∑ k ∈ s, f k) = ∑ k ∈ s, pauliFourVecMatrix (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a b; fin_cases a <;> fin_cases b <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pauliFourVecMatrix_add, ih, Finset.sum_insert ha]

private noncomputable def pauliFourVecCLM :
    open scoped Matrix.Norms.Frobenius in
    EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  open scoped Matrix.Norms.Frobenius in
  LinearMap.toContinuousLinearMap
    { toFun := pauliFourVecMatrix
      map_add' := pauliFourVecMatrix_add
      map_smul' := pauliFourVecMatrix_smul }

private lemma pauli_coupling_term_eq (θi θk : ℝ) (xi xk : EuclideanSpace ℝ (Fin 4))
    (hxi : ‖xi‖ = 1) :
    ((2 : ℂ)⁻¹ •
      (pauliUnitary θk xk * (pauliUnitary θi xi)ᴴ -
        pauliUnitary θi xi * (pauliUnitary θk xk)ᴴ)) * pauliFourVecMatrix xi =
      (Real.cos (θk - θi) : ℂ) •
          (pauliFourVecMatrix xk -
            ((inner ℝ xi xk : ℝ) : ℂ) • pauliFourVecMatrix xi) -
        (Complex.I * ((Real.sin (θk - θi) * inner ℝ xi xk : ℝ) : ℂ)) •
          pauliFourVecMatrix xi := by
  have hpair : pauliUnitary θk xk * (pauliUnitary θi xi)ᴴ -
      pauliUnitary θi xi * (pauliUnitary θk xk)ᴴ =
      Complex.exp (-(Complex.I * ((θk - θi : ℝ) : ℂ))) •
          (pauliFourVecMatrix xk * (pauliFourVecMatrix xi)ᴴ) -
        Complex.exp (Complex.I * ((θk - θi : ℝ) : ℂ)) •
          (pauliFourVecMatrix xi * (pauliFourVecMatrix xk)ᴴ) := by
    simp only [pauliUnitary_def, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, star_exp_neg_I_real, ← Complex.exp_add]
    congr 2 <;> (congr 1; push_cast; ring)
  rw [hpair]
  simpa [hxi] using pauliFourVecMatrix_coupling_identity xi xk (θk - θi)

private lemma pauliFourVecMatrix_cos_inner_sub (θi θk : ℝ)
    (xi xk : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix (Real.cos (θk - θi) • (xk - inner ℝ xi xk • xi)) =
      (Real.cos (θk - θi) : ℂ) •
        (pauliFourVecMatrix xk - ((inner ℝ xi xk : ℝ) : ℂ) • pauliFourVecMatrix xi) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma pauli_skew_term_eq {N : ℕ} (ωi : EuclideanSpace ℝ (Fin 3)) (νi κ : ℝ)
    (θ : Fin N → ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4))
    {i : Fin N} {t θ' : ℝ} {x' : EuclideanSpace ℝ (Fin 4)}
    (hnorm : ‖x i t‖ = 1)
    (hθ_eq' : θ' = νi + (κ / (N : ℝ)) * ∑ k : Fin N,
      Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t))
    (hx_eq' : x' = Matrix.toEuclideanLin (pauliSkewOmega ωi) (x i t) +
      (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k t - θ i t) •
        (x k t - inner ℝ (x i t) (x k t) • x i t)) :
    pauliFourVecMatrix x' - (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t) =
      (-(Complex.I) • pauliHamiltonian ωi νi +
        (κ : ℂ) • skewCoupling (fun k ↦ pauliUnitary (θ k t) (x k t)) i) *
          pauliFourVecMatrix (x i t) := by
  have hsc_sum : skewCoupling (fun k ↦ pauliUnitary (θ k t) (x k t)) i *
      pauliFourVecMatrix (x i t) =
      ((N : ℂ)⁻¹) • ∑ k : Fin N,
        ((Real.cos (θ k t - θ i t) : ℂ) •
            (pauliFourVecMatrix (x k t) -
              ((inner ℝ (x i t) (x k t) : ℝ) : ℂ) • pauliFourVecMatrix (x i t)) -
          (Complex.I * ((Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) : ℝ) : ℂ)) •
            pauliFourVecMatrix (x i t)) := by
    rw [skewCoupling_eq_sum, Matrix.smul_mul, Finset.sum_mul,
      show ((2 * (N : ℂ))⁻¹) = (N : ℂ)⁻¹ * (2 : ℂ)⁻¹ by ring, ← smul_smul,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [Matrix.smul_mul] using
      pauli_coupling_term_eq (θ i t) (θ k t) (x i t) (x k t) hnorm
  have hcos_sum :
      (∑ k : Fin N, pauliFourVecMatrix (Real.cos (θ k t - θ i t) •
          (x k t - inner ℝ (x i t) (x k t) • x i t))) =
        ∑ k : Fin N, (Real.cos (θ k t - θ i t) : ℂ) •
          (pauliFourVecMatrix (x k t) -
            ((inner ℝ (x i t) (x k t) : ℝ) : ℂ) • pauliFourVecMatrix (x i t)) :=
    Finset.sum_congr rfl fun k _ ↦ pauliFourVecMatrix_cos_inner_sub (θ i t) (θ k t) (x i t) (x k t)
  have hsmul_sin : (Complex.I * ((νi + (κ / (N : ℝ)) *
      ∑ k : Fin N, Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) : ℝ) : ℂ)) •
      pauliFourVecMatrix (x i t) =
      (Complex.I * (νi : ℂ)) • pauliFourVecMatrix (x i t) +
        ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (Complex.I * ((Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) : ℝ) : ℂ)) •
            pauliFourVecMatrix (x i t) := by
    have hsin_cast : ((νi + (κ / (N : ℝ)) *
        ∑ k : Fin N, Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) : ℝ) : ℂ) =
        (νi : ℂ) + (κ : ℂ) * (N : ℂ)⁻¹ *
          ∑ k : Fin N, ((Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsin_cast, mul_add, add_smul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1; ring
  have hκ_div : ((κ / (N : ℝ) : ℝ) : ℂ) = (κ : ℂ) * (N : ℂ)⁻¹ := by push_cast; ring
  rw [Matrix.add_mul, ← pauliFourVecMatrix_skew_identity ωi νi (x i t), Matrix.smul_mul, hsc_sum,
    hx_eq', pauliFourVecMatrix_add, pauliFourVecMatrix_smul,
    pauliFourVecMatrix_sum, hcos_sum, hθ_eq', hsmul_sin, hκ_div, ← smul_smul,
    Finset.sum_sub_distrib, smul_sub, smul_sub, ← smul_smul (κ : ℂ) ((N : ℂ)⁻¹)]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equivalence between the `(B-5-1)` Pauli–Lohe equations and the first-order continuous Lohe
matrix model `IsContinuousLoheMatrixSol` for `U_i(t) = pauliUnitary (θ_i(t)) (x_i(t))`. -/
theorem isContinuousLoheMatrixSol_pauliUnitary {N : ℕ}
    {ω : Fin N → EuclideanSpace ℝ (Fin 3)} {ν : Fin N → ℝ} {κ : ℝ}
    {θ : Fin N → ℝ → ℝ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hsol : IsContinuousPauliLoheSol ω ν κ θ x) (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    IsContinuousLoheMatrixSol (fun i ↦ pauliHamiltonian (ω i) (ν i)) κ
      (fun i t ↦ pauliUnitary (θ i t) (x i t)) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hcont, hderiv⟩ := isContinuousPauliLoheSol_iff.1 hsol
  refine isContinuousLoheMatrixSol_iff.2 ⟨fun i ↦ ?_, fun i t ht ↦ ?_⟩
  · have hexp_cont : ContinuousOn (fun s ↦ Complex.exp (-(Complex.I * (θ i s : ℂ)))) (Ici 0) :=
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).comp_continuousOn (hcont i).1)
    exact hexp_cont.smul (pauliFourVecCLM.continuous.comp_continuousOn (hcont i).2)
  · obtain ⟨θ', x', hθ', hx', hθ_eq, hx_eq⟩ := hderiv i t ht
    have hnorm : ‖x i t‖ = 1 := hsol.norm_eq_one hx₀ i ht.le
    have hθ_eq' : θ' = ν i + (κ / (N : ℝ)) * ∑ k : Fin N,
        Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t) := by
      simpa [hnorm] using hθ_eq
    have hx_eq' : x' = Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i t) +
        (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k t - θ i t) •
          (x k t - inner ℝ (x i t) (x k t) • x i t) := by
      simpa [hnorm] using hx_eq
    have hexp_d : HasDerivAt (fun s ↦ Complex.exp (-(Complex.I * (θ i s : ℂ))))
        (-(Complex.I * (θ' : ℂ)) * Complex.exp (-(Complex.I * (θ i t : ℂ)))) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (θ i s : ℂ)))
          (-(Complex.I * (θ' : ℂ))) t :=
        ((hθ'.ofReal_comp).const_mul Complex.I).neg
      simpa [mul_comm] using hinner.cexp
    have hM_d : HasDerivAt (fun s ↦ pauliFourVecMatrix (x i s)) (pauliFourVecMatrix x') t :=
      pauliFourVecCLM.hasFDerivAt.comp_hasDerivAt t hx'
    refine (hexp_d.smul hM_d).congr_deriv ?_
    have hskew_term := pauli_skew_term_eq (ω i) (ν i) κ θ x hnorm hθ_eq' hx_eq'
    have hid : (-(Complex.I * (θ' : ℂ)) * Complex.exp (-(Complex.I * (θ i t : ℂ)))) •
          pauliFourVecMatrix (x i t) +
        Complex.exp (-(Complex.I * (θ i t : ℂ))) • pauliFourVecMatrix x' =
        Complex.exp (-(Complex.I * (θ i t : ℂ))) •
          (pauliFourVecMatrix x' - (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t)) := by
      rw [smul_sub, smul_smul, mul_comm (Complex.exp _), neg_mul, neg_smul, sub_eq_add_neg,
        add_comm]
    rw [add_comm, hid, hskew_term, pauliUnitary_def, Matrix.mul_smul]

private lemma pauliFourVecMatrix_sub (x y : EuclideanSpace ℝ (Fin 4)) :
    pauliFourVecMatrix (x - y) = pauliFourVecMatrix x - pauliFourVecMatrix y := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma pauliFourVecMatrix_mul_conjTranspose_trace_im
    (v w : EuclideanSpace ℝ (Fin 4)) :
    (pauliFourVecMatrix v * (pauliFourVecMatrix w)ᴴ).trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, pauliFourVecMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma eq_zero_of_pauliFourVecMatrix_eq_zero {y : EuclideanSpace ℝ (Fin 4)}
    (hy : pauliFourVecMatrix y = 0) : y = 0 := by
  have h := pauliFourVecMatrix_conjTranspose_mul y
  rw [hy, Matrix.mul_zero] at h
  have h00 := congr_fun (congr_fun h.symm 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.zero_apply] at h00
  have hsq : ‖y‖ ^ 2 = 0 := Complex.ofReal_injective (by simpa using h00)
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

private lemma hasDerivAt_pauliUnitary {θ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {θ' t : ℝ} {x' : EuclideanSpace ℝ (Fin 4)} (hθ : HasDerivAt θ θ' t)
    (hx : HasDerivAt x x' t) :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt (fun s ↦ pauliUnitary (θ s) (x s))
      (Complex.exp (-(Complex.I * (θ t : ℂ))) •
        (pauliFourVecMatrix x' - (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x t))) t := by
  open scoped Matrix.Norms.Frobenius in
  have hexp_d : HasDerivAt (fun s ↦ Complex.exp (-(Complex.I * (θ s : ℂ))))
      (-(Complex.I * (θ' : ℂ)) * Complex.exp (-(Complex.I * (θ t : ℂ)))) t := by
    have hinner : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (θ s : ℂ)))
        (-(Complex.I * (θ' : ℂ))) t :=
      ((hθ.ofReal_comp).const_mul Complex.I).neg
    simpa [mul_comm] using hinner.cexp
  have hM_d : HasDerivAt (fun s ↦ pauliFourVecMatrix (x s)) (pauliFourVecMatrix x') t :=
    pauliFourVecCLM.hasFDerivAt.comp_hasDerivAt t hx
  refine (hexp_d.smul hM_d).congr_deriv ?_
  rw [smul_sub, smul_smul, mul_comm (Complex.exp _), neg_mul, neg_smul, sub_eq_add_neg,
    add_comm]

/-- Forward direction of the `(B-5-1)` Pauli reduction: if
`U_i(t) = pauliUnitary (θ_i(t)) (x_i(t))` solves the continuous Lohe matrix ODE `(B-1)` with
Hamiltonians `pauliHamiltonian (ω_i) (ν_i)`, `\theta_i, \mathbf{x}_i` are continuous on
`[0, \infty)` and differentiable on `(0, \infty)`, and `‖\mathbf{x}_i(0)‖ = 1`, then
`(\theta, \mathbf{x})` solves `(B-5-1)`. -/
theorem isContinuousPauliLoheSol_of_pauliUnitary {N : ℕ}
    {ω : Fin N → EuclideanSpace ℝ (Fin 3)} {ν : Fin N → ℝ} {κ : ℝ}
    {θ : Fin N → ℝ → ℝ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hcont : ∀ i : Fin N, ContinuousOn (θ i) (Ici 0) ∧ ContinuousOn (x i) (Ici 0))
    (hdiff : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (θ i) t ∧ DifferentiableAt ℝ (x i) t)
    (hx₀ : ∀ i, ‖x i 0‖ = 1)
    (hmat : IsContinuousLoheMatrixSol (fun i ↦ pauliHamiltonian (ω i) (ν i)) κ
      (fun i t ↦ pauliUnitary (θ i t) (x i t))) :
    IsContinuousPauliLoheSol ω ν κ θ x := by
  open scoped Matrix.Norms.Frobenius in
  refine isContinuousPauliLoheSol_iff.2 ⟨hcont, fun i t ht ↦ ?_⟩
  let θ' : ℝ := deriv (θ i) t
  let x' : EuclideanSpace ℝ (Fin 4) := fderiv ℝ (x i) t 1
  have hθ' : HasDerivAt (θ i) θ' t := (hdiff i t ht).1.hasDerivAt
  have hx' : HasDerivAt (x i) x' t := (hdiff i t ht).2.hasDerivAt
  have hH : ∀ k, (pauliHamiltonian (ω k) (ν k)).IsHermitian :=
    fun k ↦ isHermitian_pauliHamiltonian (ω k) (ν k)
  have hU₀ : ∀ k, pauliUnitary (θ k 0) (x k 0) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun k ↦ (pauliUnitary_mem_unitaryGroup_iff (θ k 0) (x k 0)).2 (hx₀ k)
  have hnorm : ‖x i t‖ = 1 :=
    (pauliUnitary_mem_unitaryGroup_iff (θ i t) (x i t)).1
      (hmat.mem_unitaryGroup hH hU₀ i ht.le)
  let θ_rhs : ℝ := ν i + (κ / (N : ℝ)) * ∑ k : Fin N,
    Real.sin (θ k t - θ i t) * inner ℝ (x i t) (x k t)
  let x_rhs : EuclideanSpace ℝ (Fin 4) :=
    Matrix.toEuclideanLin (pauliSkewOmega (ω i)) (x i t) +
      (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ k t - θ i t) •
        (x k t - inner ℝ (x i t) (x k t) • x i t)
  have hskew_rhs := pauli_skew_term_eq (ω i) (ν i) κ θ x hnorm
    (θ' := θ_rhs) (x' := x_rhs) rfl rfl
  have hU_deriv := (hasDerivAt_pauliUnitary hθ' hx').unique
    ((isContinuousLoheMatrixSol_iff.1 hmat).2 i t ht)
  rw [pauliUnitary_def, Matrix.mul_smul] at hU_deriv
  have hmat_eq : pauliFourVecMatrix x' - (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t) =
      pauliFourVecMatrix x_rhs - (Complex.I * (θ_rhs : ℂ)) • pauliFourVecMatrix (x i t) := by
    have hcancel := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ)
      (Complex.exp_ne_zero (-(Complex.I * (θ i t : ℂ)))) hU_deriv
    exact hcancel.trans hskew_rhs.symm
  have hdiff_eq : pauliFourVecMatrix (x' - x_rhs) =
      (Complex.I * ((θ' - θ_rhs : ℝ) : ℂ)) • pauliFourVecMatrix (x i t) := by
    rw [pauliFourVecMatrix_sub]
    have hsub : pauliFourVecMatrix x' - pauliFourVecMatrix x_rhs =
        (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t) -
          (Complex.I * (θ_rhs : ℂ)) • pauliFourVecMatrix (x i t) := by
      calc pauliFourVecMatrix x' - pauliFourVecMatrix x_rhs
          = (pauliFourVecMatrix x' - (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t)) +
              ((Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t) -
                pauliFourVecMatrix x_rhs) := by abel
        _ = (pauliFourVecMatrix x_rhs - (Complex.I * (θ_rhs : ℂ)) • pauliFourVecMatrix (x i t)) +
              ((Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t) -
                pauliFourVecMatrix x_rhs) := by rw [hmat_eq]
        _ = (Complex.I * (θ' : ℂ)) • pauliFourVecMatrix (x i t) -
              (Complex.I * (θ_rhs : ℂ)) • pauliFourVecMatrix (x i t) := by abel
    rw [hsub, ← sub_smul, ← mul_sub, ← Complex.ofReal_sub]
  have hmul_im := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      (M * (pauliFourVecMatrix (x i t))ᴴ).trace.im) hdiff_eq
  rw [pauliFourVecMatrix_mul_conjTranspose_trace_im] at hmul_im
  rw [Matrix.smul_mul, pauliFourVecMatrix_mul_conjTranspose, hnorm, one_pow,
    Complex.ofReal_one, one_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    at hmul_im
  have hθ_eq : θ' = θ_rhs := by
    have him : 0 = 2 * (θ' - θ_rhs) := by
      simpa [smul_eq_mul] using hmul_im
    linarith
  have hx_mat : pauliFourVecMatrix (x' - x_rhs) = 0 := by
    rw [hdiff_eq, hθ_eq, sub_self, Complex.ofReal_zero, mul_zero, zero_smul]
  have hx_eq : x' = x_rhs := sub_eq_zero.1 (eq_zero_of_pauliFourVecMatrix_eq_zero hx_mat)
  refine ⟨θ', x', hθ', hx', ?_, ?_⟩
  · simpa [hnorm] using hθ_eq
  · simpa [hnorm] using hx_eq

/-- Full equivalence between the continuous Lohe matrix model `(B-1)` for
`U_i(t) = pauliUnitary (θ_i(t)) (x_i(t))` and the reduced `(B-5-1)` Pauli–Lohe system, under
continuity on `[0, \infty)`, differentiability on `(0, \infty)`, and initial unit norm
`‖\mathbf{x}_i(0)‖ = 1`. -/
theorem isContinuousLoheMatrixSol_pauliUnitary_iff {N : ℕ}
    {ω : Fin N → EuclideanSpace ℝ (Fin 3)} {ν : Fin N → ℝ} {κ : ℝ}
    {θ : Fin N → ℝ → ℝ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hcont : ∀ i : Fin N, ContinuousOn (θ i) (Ici 0) ∧ ContinuousOn (x i) (Ici 0))
    (hdiff : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (θ i) t ∧ DifferentiableAt ℝ (x i) t)
    (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    IsContinuousLoheMatrixSol (fun i ↦ pauliHamiltonian (ω i) (ν i)) κ
        (fun i t ↦ pauliUnitary (θ i t) (x i t)) ↔
      IsContinuousPauliLoheSol ω ν κ θ x :=
  ⟨isContinuousPauliLoheSol_of_pauliUnitary hcont hdiff hx₀,
    fun hsol ↦ isContinuousLoheMatrixSol_pauliUnitary hsol hx₀⟩

/-- Right-invariant form `(B-1)` for `U_i(t) = pauliUnitary (θ_i(t)) (x_i(t))` solving `(B-5-1)`
with `‖\mathbf{x}_i(0)‖ = 1`. -/
theorem isContinuousLoheRightInvSol_pauliUnitary {N : ℕ}
    {ω : Fin N → EuclideanSpace ℝ (Fin 3)} {ν : Fin N → ℝ} {κ : ℝ}
    {θ : Fin N → ℝ → ℝ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hsol : IsContinuousPauliLoheSol ω ν κ θ x) (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    IsContinuousLoheRightInvSol (fun i ↦ pauliHamiltonian (ω i) (ν i)) κ
      (fun i t ↦ pauliUnitary (θ i t) (x i t)) := by
  let H : Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ pauliHamiltonian (ω i) (ν i)
  let U : Fin N → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun i t ↦ pauliUnitary (θ i t) (x i t)
  have hmat : IsContinuousLoheMatrixSol H κ U := isContinuousLoheMatrixSol_pauliUnitary hsol hx₀
  have hH : ∀ i, (H i).IsHermitian := fun i ↦ isHermitian_pauliHamiltonian (ω i) (ν i)
  have hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun i ↦ (pauliUnitary_mem_unitaryGroup_iff (θ i 0) (x i 0)).2 (hx₀ i)
  obtain ⟨hcont, hderiv⟩ := isContinuousLoheMatrixSol_iff.1 hmat
  refine isContinuousLoheRightInvSol_iff.2 ⟨hcont, fun i t ht ↦ ⟨_, hderiv i t ht, ?_⟩⟩
  have hunit : U i t * (U i t)ᴴ = 1 := (hmat.mem_unitaryGroup hH hU₀ i ht.le).2
  rw [Matrix.mul_assoc, hunit, Matrix.mul_one]

private lemma pauli_zero_coupling_eq {N : ℕ} (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 4))
    (i : Fin N) :
    (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos ((0 : Fin N → ℝ → ℝ) k 0 - 0) •
        ((1 : ℝ) • x k - inner ℝ (x i) (x k) • x i) =
      κ • sphereTangentProj (x i) (sphereMean x) := by
  simp only [Pi.zero_apply, sub_zero, Real.cos_zero, one_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  rw [sphereTangentProj_def, sphereMean_def, smul_sub, smul_sub, smul_smul, inner_smul_right,
    inner_sum, smul_smul, smul_smul, div_eq_mul_inv, mul_assoc]

/-- Special case `(B-5-2)`: when `\theta_i = 0`, `\nu_i = 0`, and `‖\mathbf{x}_i(0)‖ = 1`,
`(B-5-1)` is equivalent to the continuous Lohe sphere model `IsContinuousLoheSphereSol` with
skew-symmetric matrices `pauliSkewOmega (\omega_i)`. -/
theorem isContinuousPauliLoheSol_zero_iff {N : ℕ}
    {ω : Fin N → EuclideanSpace ℝ (Fin 3)} {κ : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4)} (hx₀ : ∀ i, ‖x i 0‖ = 1) :
    IsContinuousPauliLoheSol ω 0 κ 0 x ↔
      IsContinuousLoheSphereSol (fun i ↦ pauliSkewOmega (ω i)) κ x := by
  constructor
  · intro hsol
    obtain ⟨hcont, hderiv⟩ := isContinuousPauliLoheSol_iff.1 hsol
    refine isContinuousLoheSphereSol_iff.2 ⟨fun i ↦ (hcont i).2, fun i t ht ↦ ?_⟩
    obtain ⟨_, x', _, hx', _, hx_eq⟩ := hderiv i t ht
    have hnorm := hsol.norm_eq_one hx₀ i ht.le
    rw [hnorm, one_pow, one_smul] at hx_eq
    have hmean : (κ / (N : ℝ)) • ∑ k : Fin N,
          Real.cos ((0 : Fin N → ℝ → ℝ) k t - (0 : Fin N → ℝ → ℝ) i t) •
            ((1 : ℝ) • x k t - inner ℝ (x i t) (x k t) • x i t) =
        κ • sphereTangentProj (x i t) (sphereMean (fun k ↦ x k t)) := by
      simpa using pauli_zero_coupling_eq κ (fun k ↦ x k t) i
    rw [hx_eq, hmean] at hx'
    exact hx'
  · intro hsol
    obtain ⟨hcont, hderiv⟩ := isContinuousLoheSphereSol_iff.1 hsol
    refine isContinuousPauliLoheSol_iff.2 ⟨fun i ↦ ⟨continuousOn_const, hcont i⟩,
      fun i t ht ↦ ?_⟩
    have hnorm := hsol.norm_eq_one (fun k ↦ transpose_pauliSkewOmega (ω k)) hx₀ i ht.le
    refine ⟨0, _, hasDerivAt_const t (0 : ℝ), hderiv i t ht, ?_, ?_⟩
    · simp
    · rw [hnorm, one_pow, one_smul]
      congr 1
      simpa using (pauli_zero_coupling_eq κ (fun k ↦ x k t) i).symm

/-- Concrete counterexample exposing the sign flip between the Pauli matrices at
`main.tex:296-308` and the literal `4 × 4` matrix `pauliSkewOmegaLiteral` printed at
`main.tex:319-325`: for `N = 1`, `\kappa = 0`, `\nu = 0`, `\omega = (0, 0, 1)`, the unit curve
`\mathbf{x}_0(t) = (\cos t, -\sin t, 0, 0)` lifts to a solution of the Lohe matrix ODE `(B-1)`
with Hamiltonian `pauliHamiltonian \omega 0`, yet `\dot{\mathbf{x}}_0(0) = (0, -1, 0, 0)` is the
negative of `pauliSkewOmegaLiteral \omega \cdot \mathbf{x}_0(0) = (0, 1, 0, 0)`, so
`pauliSkewOmegaLiteral` fails to satisfy the reduced sphere ODE. -/
theorem pauliSkewOmegaLiteral_not_reduction :
    let ω : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let x : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun _ t ↦ WithLp.toLp 2 ![Real.cos t, -Real.sin t, 0, 0]
    (∀ t, ‖x 0 t‖ = 1) ∧
      IsContinuousLoheMatrixSol (fun _ ↦ pauliHamiltonian ω 0) 0
        (fun i t ↦ pauliUnitary 0 (x i t)) ∧
      deriv (x 0) 0 = WithLp.toLp 2 ![0, -1, 0, 0] ∧
      Matrix.toEuclideanLin (pauliSkewOmegaLiteral ω) (x 0 0) =
        WithLp.toLp 2 ![0, 1, 0, 0] ∧
      deriv (x 0) 0 ≠ Matrix.toEuclideanLin (pauliSkewOmegaLiteral ω) (x 0 0) ∧
      ¬ IsContinuousLoheSphereSol (fun _ ↦ pauliSkewOmegaLiteral ω) 0 x := by
  intro ω x
  have hnorm : ∀ t, ‖x 0 t‖ = 1 := fun t ↦ by
    have hsq : ‖x 0 t‖ ^ 2 = 1 := by
      rw [norm_sq_fin4]
      change Real.cos t ^ 2 + (-Real.sin t) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
      linarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (x 0 t)]
  have hx_d : ∀ t : ℝ,
      HasDerivAt (x 0) (WithLp.toLp 2 ![-Real.sin t, -Real.cos t, 0, 0]) t := fun t ↦ by
    have hf : HasFDerivAt (x 0) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (WithLp.toLp 2 ![-Real.sin t, -Real.cos t, 0, 0])) t := by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
      intro a
      rw [hasFDerivWithinAt_univ]
      have hcomp : HasDerivAt (fun s ↦ (x 0 s).ofLp a)
          ((WithLp.toLp 2 ![-Real.sin t, -Real.cos t, 0, 0]).ofLp a) t := by
        fin_cases a
        · exact (Real.hasDerivAt_cos t).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        · exact ((Real.hasDerivAt_sin t).neg).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        · exact hasDerivAt_const t 0
        · exact hasDerivAt_const t 0
      exact hcomp.hasFDerivAt.congr_fderiv (by ext; simp)
    simpa using hf.hasDerivAt
  have hx_sol : IsContinuousLoheSphereSol (fun _ ↦ pauliSkewOmega ω) 0 x := by
    refine isContinuousLoheSphereSol_iff.2 ⟨fun i ↦ ?_, fun i t _ ↦ ?_⟩
    · fin_cases i
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).continuousOn.comp
        (continuousOn_pi.2 fun a ↦ ?_) (fun _ _ ↦ Set.mem_univ _)
      fin_cases a <;>
        first
        | exact Real.continuous_cos.continuousOn
        | exact Real.continuous_sin.neg.continuousOn
        | exact continuousOn_const
    · fin_cases i
      refine (hx_d t).congr_deriv ?_
      ext a
      fin_cases a <;>
        simp [ω, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
  have hmat : IsContinuousLoheMatrixSol (fun _ ↦ pauliHamiltonian ω 0) 0
      (fun i t ↦ pauliUnitary 0 (x i t)) := by
    refine isContinuousLoheMatrixSol_pauliUnitary
      ((isContinuousPauliLoheSol_zero_iff (fun i ↦ by fin_cases i; exact hnorm 0)).2 hx_sol) ?_
    intro i; fin_cases i; exact hnorm 0
  have hderiv0 : deriv (x 0) 0 = WithLp.toLp 2 ![0, -1, 0, 0] := by
    rw [(hx_d 0).deriv]
    ext a; fin_cases a <;> simp
  have hlit0 : Matrix.toEuclideanLin (pauliSkewOmegaLiteral ω) (x 0 0) =
      WithLp.toLp 2 ![0, 1, 0, 0] := by
    ext a
    fin_cases a <;>
      simp [ω, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
  have hne : deriv (x 0) 0 ≠ Matrix.toEuclideanLin (pauliSkewOmegaLiteral ω) (x 0 0) := by
    rw [hderiv0, hlit0]
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h
    norm_num at h1
  have hnot : ¬ IsContinuousLoheSphereSol (fun _ ↦ pauliSkewOmegaLiteral ω) 0 x := by
    intro hbad
    have hbad1 := (isContinuousLoheSphereSol_iff.1 hbad).2 0 1 zero_lt_one
    have heq := (hx_d 1).unique hbad1
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) heq
    have hcalc : (Matrix.toEuclideanLin (pauliSkewOmegaLiteral ω) (x 0 1) +
        (0 : ℝ) • sphereTangentProj (x 0 1) (sphereMean (fun k ↦ x k 1))) 1 = Real.cos 1 := by
      simp [ω, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
    rw [hcalc] at h1
    change -Real.cos 1 = Real.cos 1 at h1
    linarith [Real.cos_one_pos]
  exact ⟨hnorm, hmat, hderiv0, hlit0, hne, hnot⟩

end PauliReduction

end Papers.arxiv_2110_12366
