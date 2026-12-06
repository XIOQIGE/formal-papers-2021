module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2108_11454.GPT
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Quantum Theory, Rebit Counterexample to Tomographic Locality, and `2`-Local Tomography

This module formalizes the real Hilbert space quantum theory example from Section 2
(`main.tex:109-140`) of Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"*
(`arXiv:2108.11454`), proving:

1. The Pauli-`Y` conjugation identity (`main.tex:112-125`):
   `Y * ρ * Y` preserves real symmetric `2 × 2` matrices.
2. Local indistinguishability of `T₁(ρ) = (1/2) ρ + (1/2) Y ρ Y` and
   `T₂(ρ) = (1/2) Tr(ρ) I` on all single-rebit states (`main.tex:110, 126`).
3. Global distinguishability on one half of the Bell state `|φ⁺⟩⟨φ⁺|` (`main.tex:127-128`)
   via the two-outcome measurement `{|φ⁺⟩⟨φ⁺| + |ψ⁻⟩⟨ψ⁻|, |φ⁻⟩⟨φ⁻| + |ψ⁺⟩⟨ψ⁺|}`.
4. Equation (`\ref{global}`, `main.tex:129-140`):
   `(T₁ ⊗ I - T₂ ⊗ I)(|φ⁺⟩⟨φ⁺|) = (1/4) J ⊗ J` with `J = [[0, -1], [1, 0]]`, and its vanishing
   trace against every local product `E ⊗ F` of real symmetric matrices.
5. Full `N`-rebit real quantum theory as a genuine `GPT` (`realQuantumGPT`), proving that it
   is causal (`Definition 1`), violates tomographic locality for states (`Definition 2`) and
   transformations (`Definition 3`), and satisfies `2`-local tomography (`Definition 4`,
   Hardy–Wootters) for all `N`.
-/

public section

namespace Papers.arxiv_2108_11454

open scoped Matrix Kronecker BigOperators

/-! ### Part 1: Single-rebit and two-rebit matrices (`main.tex:109-140`) -/

/-- The `2 × 2` complex Pauli `Y` matrix `[[0, -i], [i, 0]]` (`main.tex:111`). -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | _, _ => 0

/-- The `2 × 2` real skew-symmetric matrix `J = [[0, -1], [1, 0]]` (`main.tex:130-138`),
satisfying `pauliY = i • J`. -/
@[expose] def skewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0

/-- Entry formula for `skewJ`. -/
theorem skewJ_apply (i j : Fin 2) :
    skewJ i j = match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0 := rfl

/-- `skewJ` is skew-symmetric: `Jᵀ = -J`. -/
theorem skewJ_transpose : skewJᵀ = -skewJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ]

/-- A parameterized trace-`1` real symmetric `2 × 2` matrix `[[a, b], [b, 1 - a]]`
(`main.tex:115-117`). -/
def rebitMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | _, _ => 1 - a

/-- The Pauli-`Y` conjugation identity on trace-`1` real symmetric matrices (`main.tex:112-125`):
`Y * [[a, b], [b, 1 - a]] * Y = [[1 - a, -b], [-b, a]]`. -/
theorem pauliY_conj_rebitMatrix (a b : ℝ) :
    pauliY * (rebitMatrix a b).map (Complex.ofReal) * pauliY =
      (rebitMatrix (1 - a) (-b)).map (Complex.ofReal) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [pauliY, rebitMatrix, Matrix.mul_apply, Fin.sum_univ_two];
     ring_nf; simp [Complex.I_sq, sub_eq_add_neg])

/-- Real-arithmetic form of Pauli-`Y` conjugation: for any real `2 × 2` matrix `ρ`,
`Y ρ Y = J ρ Jᵀ` (embedded into `ℂ`), because `Y = i J` and `Jᵀ = -J`. -/
theorem pauliY_conj_eq_skewJ_conj (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    pauliY * ρ.map Complex.ofReal * pauliY = (skewJ * ρ * skewJᵀ).map Complex.ofReal := by
  rw [skewJ_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [pauliY, skewJ, Matrix.mul_apply, Fin.sum_univ_two];
     ring_nf; simp [Complex.I_sq])

/-- The transformation `T₁(ρ) = (1/2) ρ + (1/2) Y ρ Y = (1/2) ρ + (1/2) J ρ Jᵀ` on real
`2 × 2` matrices (`main.tex:110`). -/
noncomputable def rebitT1 (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • (skewJ * ρ * skewJᵀ)

/-- The measure-and-prepare transformation `T₂(ρ) = (1/2) Tr(ρ) I` on real `2 × 2` matrices
(`main.tex:110`). -/
noncomputable def rebitT2 (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 / 2 : ℝ) * ρ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- `T₁` and `T₂` agree on every real symmetric `2 × 2` matrix (`main.tex:126`), hence cannot
be distinguished on a single rebit. -/
theorem rebitT1_eq_rebitT2_of_symm {ρ : Matrix (Fin 2) (Fin 2) ℝ} (hρ : ρᵀ = ρ) :
    rebitT1 ρ = rebitT2 ρ := by
  have h01 : ρ 1 0 = ρ 0 1 := by
    have := congrArg (fun M => M 0 1) hρ
    simpa using this
  rw [rebitT1, skewJ_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rebitT2, skewJ, Matrix.mul_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, h01] <;> ring

/-- Specialized to trace-`1` real symmetric matrices `rebitMatrix a b` (`main.tex:126`). -/
theorem rebitT1_rebitMatrix_eq_rebitT2 (a b : ℝ) :
    rebitT1 (rebitMatrix a b) = rebitT2 (rebitMatrix a b) := by
  refine rebitT1_eq_rebitT2_of_symm ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rebitMatrix]

/-! ### Two-rebit Bell states, `(T₁ ⊗ I)`, `(T₂ ⊗ I)`, and Eq. (`\ref{global}`) -/

/-- Pure state density matrix `|v⟩⟨v|` for a real vector `v : ι → ℝ`. -/
def pureDensity {ι : Type*} (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => v i * v j

/-- Unnormalized Bell ket `|φ⁺⟩ = (|00⟩ + |11⟩) / √2` represented via its density matrix
`|φ⁺⟩⟨φ⁺|` (`main.tex:127-128`). -/
@[expose] noncomputable def bellPhiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if (p = (0, 0) ∨ p = (1, 1)) ∧ (q = (0, 0) ∨ q = (1, 1)) then 1 / 2 else 0

/-- Entry formula for `bellPhiPlus`. -/
theorem bellPhiPlus_apply (p q : Fin 2 × Fin 2) :
    bellPhiPlus p q =
      if (p = (0, 0) ∨ p = (1, 1)) ∧ (q = (0, 0) ∨ q = (1, 1)) then 1 / 2 else 0 := rfl

/-- Bell density matrix `|φ⁻⟩⟨φ⁻|` (`main.tex:128`). -/
noncomputable def bellPhiMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then 1 / 2
    else if p = (1, 1) ∧ q = (1, 1) then 1 / 2
    else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then -(1 / 2)
    else 0

/-- Bell density matrix `|ψ⁺⟩⟨ψ⁺|` (`main.tex:128`). -/
noncomputable def bellPsiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if (p = (0, 1) ∨ p = (1, 0)) ∧ (q = (0, 1) ∨ q = (1, 0)) then 1 / 2 else 0

/-- Bell density matrix `|ψ⁻⟩⟨ψ⁻|` (`main.tex:127-128`). -/
@[expose] noncomputable def bellPsiMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p = (0, 1) ∧ q = (0, 1) then 1 / 2
    else if p = (1, 0) ∧ q = (1, 0) then 1 / 2
    else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then -(1 / 2)
    else 0

/-- Entry formula for `bellPsiMinus`. -/
theorem bellPsiMinus_apply (p q : Fin 2 × Fin 2) :
    bellPsiMinus p q =
      if p = (0, 1) ∧ q = (0, 1) then 1 / 2
      else if p = (1, 0) ∧ q = (1, 0) then 1 / 2
      else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then -(1 / 2)
      else 0 := rfl

/-- Action of `T₁ ⊗ I` on two-rebit real matrices (`main.tex:127`). -/
@[expose] noncomputable def rebitT1TensorId (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 2 : ℝ) • ρ +
    (1 / 2 : ℝ) • ((skewJ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ρ *
      (skewJᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)))

/-- Entrywise conjugation formula for `rebitT1TensorId`. -/
theorem rebitT1TensorId_eq_conj (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    rebitT1TensorId ρ = (1 / 2 : ℝ) • ρ +
      (1 / 2 : ℝ) • ((skewJ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ρ *
        (skewJᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) := rfl

/-- Additivity of `rebitT1TensorId`. -/
theorem rebitT1TensorId_add (ρ₁ ρ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    rebitT1TensorId (ρ₁ + ρ₂) = rebitT1TensorId ρ₁ + rebitT1TensorId ρ₂ := by
  simp only [rebitT1TensorId, Matrix.mul_add, Matrix.add_mul, smul_add]; abel

/-- Scalar homogeneity of `rebitT1TensorId`. -/
theorem rebitT1TensorId_smul (c : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    rebitT1TensorId (c • ρ) = c • rebitT1TensorId ρ := by
  simp only [rebitT1TensorId, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm c]

/-- Action of `T₂ ⊗ I` on two-rebit real matrices: partial trace of the first rebit followed
by preparation of `(1/2) I` (`main.tex:127`). -/
@[expose] noncomputable def rebitT2TensorId (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (1 / 2 : ℝ) * ∑ k : Fin 2, ρ (k, p.2) (k, q.2) else 0

/-- Entry formula for `rebitT2TensorId`. -/
theorem rebitT2TensorId_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (p q : Fin 2 × Fin 2) :
    rebitT2TensorId ρ p q =
      if p.1 = q.1 then (1 / 2 : ℝ) * ∑ k : Fin 2, ρ (k, p.2) (k, q.2) else 0 := rfl

/-- Additivity of `rebitT2TensorId`. -/
theorem rebitT2TensorId_add (ρ₁ ρ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    rebitT2TensorId (ρ₁ + ρ₂) = rebitT2TensorId ρ₁ + rebitT2TensorId ρ₂ := by
  ext p q
  simp only [rebitT2TensorId, Matrix.of_apply, Matrix.add_apply]
  split_ifs
  · rw [Finset.sum_add_distrib, mul_add]
  · ring

/-- Scalar homogeneity of `rebitT2TensorId`. -/
theorem rebitT2TensorId_smul (c : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    rebitT2TensorId (c • ρ) = c • rebitT2TensorId ρ := by
  ext p q
  simp only [rebitT2TensorId, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · ring

/-- On any product state `σ₁ ⊗ σ₂` of two real symmetric matrices, `T₁ ⊗ I` and `T₂ ⊗ I`
agree identically. -/
theorem rebitT1TensorId_eq_rebitT2TensorId_on_prod
    {σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : σ₁ᵀ = σ₁) :
    rebitT1TensorId (σ₁ ⊗ₖ σ₂) = rebitT2TensorId (σ₁ ⊗ₖ σ₂) := by
  have h01 : σ₁ 1 0 = σ₁ 0 1 := by
    have := congrArg (fun M => M 0 1) h₁
    simpa using this
  rw [rebitT1TensorId, skewJ_transpose]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [rebitT2TensorId, skewJ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, h01] <;> ring

/-- Evaluation of `(T₁ ⊗ I)(|φ⁺⟩⟨φ⁺|) = (1/2) |φ⁺⟩⟨φ⁺| + (1/2) |ψ⁻⟩⟨ψ⁻|` (`main.tex:127`). -/
theorem rebitT1TensorId_bellPhiPlus :
    rebitT1TensorId bellPhiPlus = (1 / 2 : ℝ) • bellPhiPlus + (1 / 2 : ℝ) • bellPsiMinus := by
  rw [rebitT1TensorId, skewJ_transpose]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellPhiPlus, bellPsiMinus, skewJ, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Evaluation of `(T₂ ⊗ I)(|φ⁺⟩⟨φ⁺|) = (1/4) I ⊗ I` (`main.tex:127`). -/
theorem rebitT2TensorId_bellPhiPlus :
    rebitT2TensorId bellPhiPlus =
      (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [rebitT2TensorId, bellPhiPlus, Fin.sum_univ_two] <;> norm_num

/-- The first effect `E₀ = |φ⁺⟩⟨φ⁺| + |ψ⁻⟩⟨ψ⁻|` of the distinguishing two-outcome joint
measurement (`main.tex:128`). -/
noncomputable def bellDistinguishEff0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  bellPhiPlus + bellPsiMinus

/-- The second effect `E₁ = |φ⁻⟩⟨φ⁻| + |ψ⁺⟩⟨ψ⁺|` of the distinguishing two-outcome joint
measurement (`main.tex:128`). -/
noncomputable def bellDistinguishEff1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  bellPhiMinus + bellPsiPlus

/-- The two distinguishing effects sum to the identity `I ⊗ I`. -/
theorem bellDistinguishEff_sum :
    bellDistinguishEff0 + bellDistinguishEff1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellDistinguishEff0, bellDistinguishEff1, bellPhiPlus, bellPhiMinus, bellPsiPlus,
      bellPsiMinus, Matrix.kroneckerMap_apply] <;> norm_num

/-- Outcome `0` of the joint Bell measurement occurs with probability `1` on
`(T₁ ⊗ I)(|φ⁺⟩⟨φ⁺|)` (`main.tex:128`). -/
theorem trace_bellDistinguishEff0_rebitT1 :
    (bellDistinguishEff0 * rebitT1TensorId bellPhiPlus).trace = 1 := by
  rw [rebitT1TensorId_bellPhiPlus]
  simp [bellDistinguishEff0, bellPhiPlus, bellPsiMinus, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- Outcome `0` of the joint Bell measurement occurs with probability `1/2` on
`(T₂ ⊗ I)(|φ⁺⟩⟨φ⁺|)` (`main.tex:128`). -/
theorem trace_bellDistinguishEff0_rebitT2 :
    (bellDistinguishEff0 * rebitT2TensorId bellPhiPlus).trace = 1 / 2 := by
  rw [rebitT2TensorId_bellPhiPlus]
  simp [bellDistinguishEff0, bellPhiPlus, bellPsiMinus, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **Equation (`\ref{global}`, `main.tex:129-139`)**:
`(T₁ ⊗ I - T₂ ⊗ I)(|φ⁺⟩⟨φ⁺|) = (1/4) J ⊗ J`. -/
theorem rebit_global_diff_eq :
    rebitT1TensorId bellPhiPlus - rebitT2TensorId bellPhiPlus =
      (1 / 4 : ℝ) • (skewJ ⊗ₖ skewJ) := by
  rw [rebitT1TensorId_bellPhiPlus, rebitT2TensorId_bellPhiPlus]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellPhiPlus, bellPsiMinus, skewJ, Matrix.kroneckerMap_apply] <;> norm_num

/-- **Local indistinguishability (`main.tex:140`)**:
For all real symmetric `2 × 2` matrices `E` and `F`,
`Tr(((T₁ ⊗ I - T₂ ⊗ I)(|φ⁺⟩⟨φ⁺|)) * (E ⊗ F)) = 0`. -/
theorem rebit_global_diff_trace_local_eq_zero {E F : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : Eᵀ = E) (hF : Fᵀ = F) :
    ((rebitT1TensorId bellPhiPlus - rebitT2TensorId bellPhiPlus) * (E ⊗ₖ F)).trace = 0 := by
  rw [rebit_global_diff_eq]
  have hE01 : E 1 0 = E 0 1 := by
    have := congrArg (fun M => M 0 1) hE
    simpa using this
  have hF01 : F 1 0 = F 0 1 := by
    have := congrArg (fun M => M 0 1) hF
    simpa using this
  simp [skewJ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, hE01, hF01]

/-! ### Part 2: Full `N`-rebit Real Quantum Theory (`main.tex:109, 140`) -/

/-- The four real orthogonal `2 × 2` basis matrices: `0 ↦ I`, `1 ↦ X`, `2 ↦ Z`, `3 ↦ J`. -/
@[expose] def rebitBasisMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Matrix.of fun i j => if i ≠ j then 1 else 0
  | ⟨2, _⟩ => Matrix.of fun i j => if i = j then (if i.val = 0 then 1 else -1) else 0
  | ⟨3, _⟩ => skewJ

/-- Basis matrix `0` is the `2 × 2` identity. -/
theorem rebitBasisMat_zero : rebitBasisMat 0 = 1 := rfl
/-- Basis matrix `1` is Pauli `X`. -/
theorem rebitBasisMat_one_apply (i j : Fin 2) :
    rebitBasisMat 1 i j = if i ≠ j then 1 else 0 := rfl
/-- Basis matrix `2` is Pauli `Z`. -/
theorem rebitBasisMat_two_apply (i j : Fin 2) :
    rebitBasisMat 2 i j = if i = j then (if i.val = 0 then 1 else -1) else 0 := rfl
/-- Basis matrix `3` is `skewJ`. -/
theorem rebitBasisMat_three : rebitBasisMat 3 = skewJ := rfl

/-- Squares of the four single-rebit basis matrices: `I² = X² = Z² = I` and `J² = -I`. -/
theorem rebitBasisMat_mul_self (a : Fin 4) :
    rebitBasisMat a * rebitBasisMat a = if a = 3 then -(1 : Matrix (Fin 2) (Fin 2) ℝ) else 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rebitBasisMat, skewJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Transpose of each single-rebit basis matrix: `I, X, Z` are symmetric and `J` is
skew-symmetric. -/
theorem rebitBasisMat_transpose (a : Fin 4) :
    (rebitBasisMat a)ᵀ = if a = 3 then -(rebitBasisMat a) else rebitBasisMat a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rebitBasisMat, skewJ]

/-- Hilbert–Schmidt orthogonality of the four single-rebit basis matrices:
`Tr((B_a)ᵀ * B_b) = 2 * δ_{a,b}`. -/
theorem trace_rebitBasisMat_transpose_mul (a b : Fin 4) :
    ((rebitBasisMat a)ᵀ * rebitBasisMat b).trace = if a = b then 2 else 0 := by
  rw [rebitBasisMat_transpose]
  fin_cases a <;> fin_cases b <;>
    simp [rebitBasisMat, skewJ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- The `N`-rebit tensor product of basis matrices indexed by `w : Fin N → Fin 4`, acting on
`Fin N → Fin 2`. -/
@[expose] def rebitTensorMat {N : ℕ} (w : Fin N → Fin 4) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  Matrix.of fun x y => ∏ i : Fin N, rebitBasisMat (w i) (x i) (y i)

/-- Entry formula for `rebitTensorMat w`. -/
theorem rebitTensorMat_apply {N : ℕ} (w : Fin N → Fin 4) (x y : Fin N → Fin 2) :
    rebitTensorMat w x y = ∏ i : Fin N, rebitBasisMat (w i) (x i) (y i) := rfl

/-- Count of `J` (`3`) entries in a Pauli word `w : Fin N → Fin 4`. -/
@[expose] def countJ {N : ℕ} (w : Fin N → Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin N => w i = 3).card

/-- Cardinality characterization of `countJ w`. -/
theorem countJ_eq_card {N : ℕ} (w : Fin N → Fin 4) :
    countJ w = (Finset.univ.filter fun i : Fin N => w i = 3).card := rfl

/-- The subset of `N`-rebit basis words with an even number of `J` factors, which forms an
orthogonal basis of the real symmetric `2^N × 2^N` matrices `Sym_{2^N}(ℝ)`. -/
abbrev EvenJWord (N : ℕ) : Type :=
  { w : Fin N → Fin 4 // Even (countJ w) }

/-- Transpose of an `N`-rebit tensor basis matrix picks up sign `(-1) ^ countJ w`. -/
theorem rebitTensorMat_transpose {N : ℕ} (w : Fin N → Fin 4) :
    (rebitTensorMat w)ᵀ = ((-1 : ℝ) ^ countJ w) • rebitTensorMat w := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, rebitTensorMat,
    Matrix.of_apply]
  have hfac : ∀ i : Fin N, rebitBasisMat (w i) (y i) (x i) =
      (if w i = 3 then (-1 : ℝ) else 1) * rebitBasisMat (w i) (x i) (y i) := fun i => by
    have h := congrArg (fun M => M (x i) (y i)) (rebitBasisMat_transpose (w i))
    simp only [Matrix.transpose_apply] at h
    rw [h]
    split_ifs <;> simp
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  simp [countJ, Finset.prod_ite, Finset.prod_const]

/-- Every even-`J` tensor basis matrix is real symmetric. -/
theorem rebitTensorMat_symm_of_even {N : ℕ} {w : Fin N → Fin 4} (hw : Even (countJ w)) :
    (rebitTensorMat w)ᵀ = rebitTensorMat w := by
  rw [rebitTensorMat_transpose, hw.neg_one_pow, one_smul]

/-- Every odd-`J` tensor basis matrix is real skew-symmetric. -/
theorem rebitTensorMat_skew_of_odd {N : ℕ} {w : Fin N → Fin 4} (hw : Odd (countJ w)) :
    (rebitTensorMat w)ᵀ = -(rebitTensorMat w) := by
  rw [rebitTensorMat_transpose, hw.neg_one_pow, neg_one_smul]

/-- An `N`-rebit real symmetric matrix has zero trace against every odd-`J` basis matrix. -/
theorem trace_rebitTensorMat_mul_eq_zero_of_odd {N : ℕ} {w : Fin N → Fin 4}
    (hw : Odd (countJ w)) {M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hM : Mᵀ = M) :
    ((rebitTensorMat w)ᵀ * M).trace = 0 := by
  have h1 : ((rebitTensorMat w)ᵀ * M).trace = (rebitTensorMat w * M).trace := by
    calc
      ((rebitTensorMat w)ᵀ * M).trace = (((rebitTensorMat w)ᵀ * M)ᵀ).trace :=
        (Matrix.trace_transpose _).symm
      _ = (Mᵀ * rebitTensorMat w).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (M * rebitTensorMat w).trace := by rw [hM]
      _ = (rebitTensorMat w * M).trace := Matrix.trace_mul_comm _ _
  have h2 : ((rebitTensorMat w)ᵀ * M).trace = -(rebitTensorMat w * M).trace := by
    rw [rebitTensorMat_skew_of_odd hw, Matrix.neg_mul, Matrix.trace_neg]
  linarith

/-- Hilbert–Schmidt orthogonality of `N`-rebit tensor basis matrices:
`Tr((B_v)ᵀ * B_w) = 2^N * δ_{v, w}`. -/
theorem trace_rebitTensorMat_transpose_mul {N : ℕ} (v w : Fin N → Fin 4) :
    ((rebitTensorMat v)ᵀ * rebitTensorMat w).trace = if v = w then (2 : ℝ) ^ N else 0 := by
  have htrace : ((rebitTensorMat v)ᵀ * rebitTensorMat w).trace =
      ∏ i : Fin N, ((rebitBasisMat (v i))ᵀ * rebitBasisMat (w i)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      rebitTensorMat, Matrix.of_apply]
    have hstep : ∀ x : Fin N → Fin 2,
        (∑ y : Fin N → Fin 2, (∏ i : Fin N, rebitBasisMat (v i) (y i) (x i)) *
          (∏ i : Fin N, rebitBasisMat (w i) (y i) (x i))) =
        ∏ i : Fin N, ∑ b : Fin 2, rebitBasisMat (v i) b (x i) * rebitBasisMat (w i) b (x i) := by
      intro x
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun i b =>
        rebitBasisMat (v i) b (x i) * rebitBasisMat (w i) b (x i)).symm
    simp_rw [hstep]
    exact (Fintype.prod_sum fun i a =>
      ∑ b : Fin 2, rebitBasisMat (v i) b a * rebitBasisMat (w i) b a).symm
  rw [htrace]
  simp_rw [trace_rebitBasisMat_transpose_mul]
  by_cases hvw : v = w
  · subst hvw
    simp
  · rw [ite_eq_right_iff.mpr (fun h => (hvw h).elim)]
    have hex : ∃ i : Fin N, v i ≠ w i := Function.ne_iff.mp hvw
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => (hi h).elim)

/-- Completeness (Fourier–Pauli expansion) of the `rebitTensorMat` basis on all real
`2^N × 2^N` matrices: `M = (1 / 2^N) ∑_w Tr((B_w)ᵀ * M) • B_w`. -/
theorem matrix_eq_sum_rebitTensorMat {N : ℕ}
    (M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    M = ((2 : ℝ) ^ N)⁻¹ •
      ∑ w : Fin N → Fin 4, ((rebitTensorMat w)ᵀ * M).trace • rebitTensorMat w := by
  have hsingle : ∀ a b c d : Fin 2,
      ∑ k : Fin 4, rebitBasisMat k c d * rebitBasisMat k a b =
        if a = c ∧ b = d then (2 : ℝ) else 0 := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [rebitBasisMat, skewJ, Fin.sum_univ_four] <;> norm_num
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, rebitTensorMat, Matrix.of_apply]
  have hswap :
      (∑ w : Fin N → Fin 4,
        (∑ p : Fin N → Fin 2, ∑ q : Fin N → Fin 2,
          (∏ i : Fin N, rebitBasisMat (w i) (q i) (p i)) * M q p) *
        (∏ i : Fin N, rebitBasisMat (w i) (x i) (y i))) =
      ∑ p : Fin N → Fin 2, ∑ q : Fin N → Fin 2, M q p *
        ∑ w : Fin N → Fin 4,
          ∏ i : Fin N, rebitBasisMat (w i) (q i) (p i) * rebitBasisMat (w i) (x i) (y i) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hswap]
  have hinner : ∀ p q : Fin N → Fin 2,
      (∑ w : Fin N → Fin 4,
        ∏ i : Fin N, rebitBasisMat (w i) (q i) (p i) * rebitBasisMat (w i) (x i) (y i)) =
      if x = q ∧ y = p then (2 : ℝ) ^ N else 0 := by
    intro p q
    rw [← Fintype.prod_sum fun i k =>
      rebitBasisMat k (q i) (p i) * rebitBasisMat k (x i) (y i)]
    simp_rw [hsingle]
    by_cases h : x = q ∧ y = p
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
      have hex : ∃ i : Fin N, ¬(x i = q i ∧ y i = p i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr fun hc => (hi hc).elim)
  simp_rw [hinner]
  have hsum :
      (∑ p : Fin N → Fin 2, ∑ q : Fin N → Fin 2,
        M q p * if x = q ∧ y = p then (2 : ℝ) ^ N else 0) = M x y * (2 : ℝ) ^ N := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro q _ hqx
        have hxq : x ≠ q := hqx.symm
        simp [hxq]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim
    · intro p _ hpy
      refine Finset.sum_eq_zero fun q _ => ?_
      have hyp : y ≠ p := hpy.symm
      simp [hyp]
    · intro hy
      exact (hy (Finset.mem_univ y)).elim
  rw [hsum]
  have hpow : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  field_simp [hpow]

/-- Real symmetric matrices expand purely in the even-`J` Pauli basis `EvenJWord N`. -/
theorem symm_matrix_eq_sum_evenJ {N : ℕ}
    {M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hM : Mᵀ = M) :
    M = ((2 : ℝ) ^ N)⁻¹ •
      ∑ w : EvenJWord N, (rebitTensorMat w.1 * M).trace • rebitTensorMat w.1 := by
  conv_lhs => rw [matrix_eq_sum_rebitTensorMat M]
  congr 1
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → Fin 4))
    (fun w => Even (countJ w))
    (fun w => ((rebitTensorMat w)ᵀ * M).trace • rebitTensorMat w)).symm
  rw [hsplit]
  have hodd : (∑ w ∈ Finset.univ.filter fun w : Fin N → Fin 4 => ¬Even (countJ w),
      ((rebitTensorMat w)ᵀ * M).trace • rebitTensorMat w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot : ¬Even (countJ w) := (Finset.mem_filter.mp hw).2
    rw [trace_rebitTensorMat_mul_eq_zero_of_odd (Nat.not_even_iff_odd.mp hnot) hM, zero_smul]
  rw [hodd, add_zero]
  have hsub :
      (∑ w ∈ Finset.univ.filter fun w : Fin N → Fin 4 => Even (countJ w),
        ((rebitTensorMat w)ᵀ * M).trace • rebitTensorMat w) =
      ∑ w : EvenJWord N, ((rebitTensorMat w.1)ᵀ * M).trace • rebitTensorMat w.1 :=
    Finset.sum_subtype (Finset.univ.filter fun w : Fin N → Fin 4 => Even (countJ w))
      (fun _ => by simp)
      (fun w => ((rebitTensorMat w)ᵀ * M).trace • rebitTensorMat w)
  rw [hsub]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [rebitTensorMat_symm_of_even w.2]

/-- Two real symmetric `2^N × 2^N` matrices are equal if and only if they have the same
Hilbert–Schmidt inner product with every even-`J` basis matrix `rebitTensorMat w`. -/
theorem symm_matrix_ext_evenJ {N : ℕ}
    {M₁ M₂ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (h₁ : M₁ᵀ = M₁) (h₂ : M₂ᵀ = M₂)
    (h : ∀ w : EvenJWord N, (rebitTensorMat w.1 * M₁).trace = (rebitTensorMat w.1 * M₂).trace) :
    M₁ = M₂ := by
  rw [symm_matrix_eq_sum_evenJ h₁, symm_matrix_eq_sum_evenJ h₂]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by rw [h w]

/-- Hilbert–Schmidt trace pairing of two real symmetric matrices in `EvenJWord N` coordinates:
`Tr(E * S) = (1 / 2^N) ∑_{w : EvenJWord N} Tr(B_w * E) * Tr(B_w * S)`. -/
theorem trace_mul_eq_sum_evenJ {N : ℕ}
    {E S : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hE : Eᵀ = E) (hS : Sᵀ = S) :
    (E * S).trace =
      ∑ w : EvenJWord N,
        (rebitTensorMat w.1 * E).trace * (((2 : ℝ) ^ N)⁻¹ * (rebitTensorMat w.1 * S).trace) := by
  conv_lhs => rw [symm_matrix_eq_sum_evenJ hE, symm_matrix_eq_sum_evenJ hS]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  have horth : ∀ v w : EvenJWord N,
      (rebitTensorMat v.1 * rebitTensorMat w.1).trace = if v = w then (2 : ℝ) ^ N else 0 := by
    intro v w
    have h := trace_rebitTensorMat_transpose_mul v.1 w.1
    rw [rebitTensorMat_symm_of_even v.2] at h
    rw [h]
    by_cases hvw : v = w
    · subst hvw; simp
    · have hne : v.1 ≠ w.1 := fun h1 => hvw (Subtype.ext h1)
      simp [hvw, hne]
  have hsum : ∀ x : EvenJWord N,
      (∑ x_1 : EvenJWord N, (rebitTensorMat x_1.1 * E).trace *
        (rebitTensorMat x_1.1 * rebitTensorMat x.1).trace) =
      (rebitTensorMat x.1 * E).trace * (2 : ℝ) ^ N := fun x => by
    rw [Finset.sum_eq_single x]
    · rw [horth x x, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    · intro x_1 _ hx
      rw [horth x_1 x, ite_eq_right_iff.mpr (fun h => (hx h).elim), mul_zero]
    · intro hx
      exact (hx (Finset.mem_univ x)).elim
  simp_rw [hsum]
  have hpow : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  field_simp [hpow]

/-! ### Part 3: Packaging Real Quantum Theory as a genuine `GPT` (`main.tex:109-140`) -/

/-- Canonical finite indexing of `EvenJWord N` via `Fintype.equivFin`. -/
@[expose] noncomputable def evenJEquiv (N : ℕ) : EvenJWord N ≃ Fin (Fintype.card (EvenJWord N)) :=
  Fintype.equivFin (EvenJWord N)

/-- State coordinate vector `v(S)` of an `N`-rebit real symmetric matrix `S`:
component `w` is `(1 / 2^N) Tr(B_w * S)`. -/
@[expose] noncomputable def realQuantumStateVec {N : ℕ}
    (S : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    Fin (Fintype.card (EvenJWord N)) → ℝ :=
  fun k => ((2 : ℝ) ^ N)⁻¹ * (rebitTensorMat ((evenJEquiv N).symm k).1 * S).trace

/-- Coordinate evaluation of `realQuantumStateVec`. -/
theorem realQuantumStateVec_apply {N : ℕ}
    (S : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) (k : Fin (Fintype.card (EvenJWord N))) :
    realQuantumStateVec S k =
      ((2 : ℝ) ^ N)⁻¹ * (rebitTensorMat ((evenJEquiv N).symm k).1 * S).trace := rfl

/-- Effect coordinate vector `e(E)` of an `N`-rebit real symmetric matrix `E`:
component `w` is `Tr(B_w * E)`. -/
@[expose] noncomputable def realQuantumEffVec {N : ℕ}
    (E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    Fin (Fintype.card (EvenJWord N)) → ℝ :=
  fun k => (rebitTensorMat ((evenJEquiv N).symm k).1 * E).trace

/-- Coordinate evaluation of `realQuantumEffVec`. -/
theorem realQuantumEffVec_apply {N : ℕ}
    (E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) (k : Fin (Fintype.card (EvenJWord N))) :
    realQuantumEffVec E k = (rebitTensorMat ((evenJEquiv N).symm k).1 * E).trace := rfl

/-- Reconstruct a real symmetric `2^N × 2^N` matrix from its state coordinates. -/
@[expose] noncomputable def realQuantumMatOfStateVec {N : ℕ}
    (v : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  ∑ k : Fin (Fintype.card (EvenJWord N)),
    v k • rebitTensorMat ((evenJEquiv N).symm k).1

/-- Sum expansion of `realQuantumMatOfStateVec`. -/
theorem realQuantumMatOfStateVec_eq_sum {N : ℕ}
    (v : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    realQuantumMatOfStateVec v =
      ∑ k : Fin (Fintype.card (EvenJWord N)),
        v k • rebitTensorMat ((evenJEquiv N).symm k).1 := rfl

/-- Reconstruct a real symmetric `2^N × 2^N` matrix from its effect coordinates. -/
@[expose] noncomputable def realQuantumMatOfEffVec {N : ℕ}
    (e : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  ((2 : ℝ) ^ N)⁻¹ • ∑ k : Fin (Fintype.card (EvenJWord N)),
    e k • rebitTensorMat ((evenJEquiv N).symm k).1

/-- Sum expansion of `realQuantumMatOfEffVec`. -/
theorem realQuantumMatOfEffVec_eq_sum {N : ℕ}
    (e : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    realQuantumMatOfEffVec e =
      ((2 : ℝ) ^ N)⁻¹ • ∑ k : Fin (Fintype.card (EvenJWord N)),
        e k • rebitTensorMat ((evenJEquiv N).symm k).1 := rfl

/-- State coordinates and matrix reconstruction are inverses on real symmetric matrices. -/
theorem realQuantumMatOfStateVec_stateVec {N : ℕ}
    {S : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hS : Sᵀ = S) :
    realQuantumMatOfStateVec (realQuantumStateVec S) = S := by
  unfold realQuantumMatOfStateVec realQuantumStateVec
  have h1 : (∑ k : Fin (Fintype.card (EvenJWord N)),
      (((2 : ℝ) ^ N)⁻¹ * (rebitTensorMat ((evenJEquiv N).symm k).1 * S).trace) •
        rebitTensorMat ((evenJEquiv N).symm k).1) =
      ((2 : ℝ) ^ N)⁻¹ • ∑ w : EvenJWord N,
        (rebitTensorMat w.1 * S).trace • rebitTensorMat w.1 := by
    rw [Finset.smul_sum]
    refine (Fintype.sum_equiv (evenJEquiv N).symm _ _ fun k => ?_)
    rw [mul_smul]
  rw [h1]
  exact (symm_matrix_eq_sum_evenJ hS).symm

/-- Effect coordinates and matrix reconstruction are inverses on real symmetric matrices. -/
theorem realQuantumMatOfEffVec_effVec {N : ℕ}
    {E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hE : Eᵀ = E) :
    realQuantumMatOfEffVec (realQuantumEffVec E) = E := by
  unfold realQuantumMatOfEffVec realQuantumEffVec
  have h1 : (∑ k : Fin (Fintype.card (EvenJWord N)),
      (rebitTensorMat ((evenJEquiv N).symm k).1 * E).trace •
        rebitTensorMat ((evenJEquiv N).symm k).1) =
      ∑ w : EvenJWord N, (rebitTensorMat w.1 * E).trace • rebitTensorMat w.1 :=
    Fintype.sum_equiv (evenJEquiv N).symm _ _ fun _ => rfl
  rw [h1]
  exact (symm_matrix_eq_sum_evenJ hE).symm

/-- Dot product of effect and state coordinates equals the Born-rule trace `Tr(E * S)`. -/
theorem dotProduct_realQuantumEffVec_stateVec {N : ℕ}
    {E S : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hE : Eᵀ = E) (hS : Sᵀ = S) :
    dotProduct (realQuantumEffVec E) (realQuantumStateVec S) = (E * S).trace := by
  rw [trace_mul_eq_sum_evenJ hE hS]
  unfold dotProduct realQuantumEffVec realQuantumStateVec
  exact Fintype.sum_equiv (evenJEquiv N).symm _ _ fun _ => rfl

/-- Tensor product of an `M`-rebit matrix and an `N`-rebit matrix as an `(M + N)`-rebit matrix. -/
@[expose] def rebitMatTensor {M N : ℕ}
    (A : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℝ)
    (B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    Matrix (Fin (M + N) → Fin 2) (Fin (M + N) → Fin 2) ℝ :=
  Matrix.of fun x y =>
    A (fun i => x (Fin.castAdd N i)) (fun i => y (Fin.castAdd N i)) *
    B (fun j => x (Fin.natAdd M j)) (fun j => y (Fin.natAdd M j))

/-- Entry formula for `rebitMatTensor`. -/
theorem rebitMatTensor_apply {M N : ℕ}
    (A : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℝ)
    (B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ)
    (x y : Fin (M + N) → Fin 2) :
    rebitMatTensor A B x y =
      A (fun i => x (Fin.castAdd N i)) (fun i => y (Fin.castAdd N i)) *
      B (fun j => x (Fin.natAdd M j)) (fun j => y (Fin.natAdd M j)) := rfl

/-- Tensor product of symmetric matrices is symmetric. -/
theorem rebitMatTensor_symm {M N : ℕ}
    {A : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℝ}
    {B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (rebitMatTensor A B)ᵀ = rebitMatTensor A B := by
  ext x y
  simp only [Matrix.transpose_apply, rebitMatTensor, Matrix.of_apply]
  have h1 := congrArg (fun T => T (fun i => x (Fin.castAdd N i)) (fun i => y (Fin.castAdd N i))) hA
  have h2 := congrArg (fun T => T (fun j => x (Fin.natAdd M j)) (fun j => y (Fin.natAdd M j))) hB
  simp only [Matrix.transpose_apply] at h1 h2
  rw [h1, h2]

/-- Trace of a product of tensor products factorizes:
`Tr((A₁ ⊗ B₁) * (A₂ ⊗ B₂)) = Tr(A₁ * A₂) * Tr(B₁ * B₂)`. -/
theorem trace_rebitMatTensor_mul {M N : ℕ}
    (A₁ A₂ : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℝ)
    (B₁ B₂ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    (rebitMatTensor A₁ B₁ * rebitMatTensor A₂ B₂).trace =
      (A₁ * A₂).trace * (B₁ * B₂).trace := by
  let e : (Fin M → Fin 2) × (Fin N → Fin 2) ≃ (Fin (M + N) → Fin 2) :=
    (Equiv.sumArrowEquivProdArrow (Fin M) (Fin N) (Fin 2)).symm.trans
      (Equiv.piCongrLeft' (fun _ => Fin 2) finSumFinEquiv)
  have he_left : ∀ p : (Fin M → Fin 2) × (Fin N → Fin 2),
      (fun i => e p (Fin.castAdd N i)) = p.1 := fun p => by
    funext i
    simp only [e, Equiv.trans_apply, Equiv.piCongrLeft'_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have he_right : ∀ p : (Fin M → Fin 2) × (Fin N → Fin 2),
      (fun j => e p (Fin.natAdd M j)) = p.2 := fun p => by
    funext j
    simp only [e, Equiv.trans_apply, Equiv.piCongrLeft'_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rebitMatTensor, Matrix.of_apply]
  have h1 :
      (∑ x : Fin (M + N) → Fin 2, ∑ y : Fin (M + N) → Fin 2,
        (A₁ (fun i => x (Fin.castAdd N i)) (fun i => y (Fin.castAdd N i)) *
          B₁ (fun j => x (Fin.natAdd M j)) (fun j => y (Fin.natAdd M j))) *
        (A₂ (fun i => y (Fin.castAdd N i)) (fun i => x (Fin.castAdd N i)) *
          B₂ (fun j => y (Fin.natAdd M j)) (fun j => x (Fin.natAdd M j)))) =
      ∑ p : (Fin M → Fin 2) × (Fin N → Fin 2), ∑ q : (Fin M → Fin 2) × (Fin N → Fin 2),
        (A₁ p.1 q.1 * B₁ p.2 q.2) * (A₂ q.1 p.1 * B₂ q.2 p.2) := by
    refine (Fintype.sum_equiv e (fun p =>
      ∑ q : (Fin M → Fin 2) × (Fin N → Fin 2),
        (A₁ p.1 q.1 * B₁ p.2 q.2) * (A₂ q.1 p.1 * B₂ q.2 p.2)) _ (fun p => ?_)).symm
    exact Fintype.sum_equiv e _ _ fun q => by simp only [he_left, he_right]
  rw [h1]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₂ _ => by ring

/-- Permutation of `N` rebit wires acting on `2^N × 2^N` real matrices:
`(rebitMatPerm σ E)_{x, y} = E_{x ∘ σ, y ∘ σ}`. -/
@[expose] def rebitMatPerm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  E.submatrix (fun x => x ∘ σ) (fun y => y ∘ σ)

/-- Entry formula for `rebitMatPerm`. -/
theorem rebitMatPerm_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ)
    (x y : Fin N → Fin 2) :
    rebitMatPerm σ E x y = E (x ∘ σ) (y ∘ σ) := rfl

/-- Permuting wires preserves symmetry. -/
theorem rebitMatPerm_symm {N : ℕ} (σ : Equiv.Perm (Fin N))
    {E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hE : Eᵀ = E) :
    (rebitMatPerm σ E)ᵀ = rebitMatPerm σ E := by
  ext x y
  have h := congrArg (fun M => M (x ∘ σ) (y ∘ σ)) hE
  simpa [rebitMatPerm] using h

/-- Permuting wires preserves positive semidefiniteness. -/
theorem rebitMatPerm_posSemidef {N : ℕ} (σ : Equiv.Perm (Fin N))
    {E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ} (hE : E.PosSemidef) :
    (rebitMatPerm σ E).PosSemidef :=
  hE.submatrix (fun x => x ∘ σ)

/-- Tensor product of positive semidefinite real matrices is positive semidefinite. -/
theorem rebitMatTensor_posSemidef {M N : ℕ}
    {A : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℝ}
    {B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (rebitMatTensor A B).PosSemidef := by
  have hsub : rebitMatTensor A B =
      (A ⊗ₖ B).submatrix (fun x => (fun i => x (Fin.castAdd N i), fun j => x (Fin.natAdd M j)))
        (fun x => (fun i => x (Fin.castAdd N i), fun j => x (Fin.natAdd M j))) := by
    ext x y
    simp [rebitMatTensor, Matrix.kroneckerMap_apply]
  rw [hsub]
  exact (hA.kronecker hB).submatrix _

/-- The trace of a product of two positive semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace :=
  hA.trace_mul_nonneg hB

/-- Rebit state predicate: a real `2^N × 2^N` matrix is positive semidefinite with trace `1`. -/
@[expose] def IsRealQuantumState {N : ℕ} (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Rebit effect predicate: a real `2^N × 2^N` matrix satisfies `0 ≤ E ≤ I` in the Loewner
order (`E` and `I - E` are positive semidefinite). -/
@[expose] def IsRealQuantumEffect {N : ℕ} (E : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- Rebit measurement predicate: a finite family of effects summing to the identity `I`. -/
@[expose] def IsRealQuantumMeas {N m : ℕ}
    (Es : Fin m → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) : Prop :=
  (∀ r, IsRealQuantumEffect (Es r)) ∧ ∑ r, Es r = 1

/-- Helper: `Fintype.card (EvenJWord 0) = 1`. -/
theorem card_evenJWord_zero : Fintype.card (EvenJWord 0) = 1 := by
  have : Unique (EvenJWord 0) :=
    ⟨⟨⟨Fin.elim0, by simp [countJ]⟩⟩, fun ⟨w, _⟩ => Subtype.ext (funext fun i => i.elim0)⟩
  exact Fintype.card_unique

/-- Helper: `rebitTensorMat` on `EvenJWord N` preserves matrix transposition under
`realQuantumMatOfStateVec`. -/
theorem realQuantumMatOfStateVec_symm {N : ℕ}
    (v : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    (realQuantumMatOfStateVec v)ᵀ = realQuantumMatOfStateVec v := by
  unfold realQuantumMatOfStateVec
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, rebitTensorMat_symm_of_even ((evenJEquiv N).symm k).2]

/-- Helper: `realQuantumMatOfEffVec` always produces a real symmetric matrix. -/
theorem realQuantumMatOfEffVec_symm {N : ℕ}
    (e : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    (realQuantumMatOfEffVec e)ᵀ = realQuantumMatOfEffVec e := by
  unfold realQuantumMatOfEffVec
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, rebitTensorMat_symm_of_even ((evenJEquiv N).symm k).2]

/-- Left inverse: recovering effect coordinates from `realQuantumMatOfEffVec`. -/
theorem realQuantumEffVec_matOfEffVec {N : ℕ}
    (e : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    realQuantumEffVec (realQuantumMatOfEffVec e) = e := by
  funext k
  unfold realQuantumEffVec realQuantumMatOfEffVec
  simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have horth : ∀ j : Fin (Fintype.card (EvenJWord N)),
      (rebitTensorMat ((evenJEquiv N).symm k).1 *
        rebitTensorMat ((evenJEquiv N).symm j).1).trace =
        if k = j then (2 : ℝ) ^ N else 0 := fun j => by
    have h := trace_rebitTensorMat_transpose_mul ((evenJEquiv N).symm k).1
      ((evenJEquiv N).symm j).1
    rw [rebitTensorMat_symm_of_even ((evenJEquiv N).symm k).2] at h
    rw [h]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : ((evenJEquiv N).symm k).1 ≠ ((evenJEquiv N).symm j).1 :=
        fun h1 => hkj ((evenJEquiv N).symm.injective (Subtype.ext h1))
      simp [hkj, hne]
  simp_rw [horth]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    have hpow : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [hpow]
  · intro j _ hjk
    have hkj : k ≠ j := hjk.symm
    simp [hkj]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Left inverse: recovering state coordinates from `realQuantumMatOfStateVec`. -/
theorem realQuantumStateVec_matOfStateVec {N : ℕ}
    (v : Fin (Fintype.card (EvenJWord N)) → ℝ) :
    realQuantumStateVec (realQuantumMatOfStateVec v) = v := by
  funext k
  unfold realQuantumStateVec realQuantumMatOfStateVec
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have horth : ∀ j : Fin (Fintype.card (EvenJWord N)),
      (rebitTensorMat ((evenJEquiv N).symm k).1 *
        rebitTensorMat ((evenJEquiv N).symm j).1).trace =
        if k = j then (2 : ℝ) ^ N else 0 := fun j => by
    have h := trace_rebitTensorMat_transpose_mul ((evenJEquiv N).symm k).1
      ((evenJEquiv N).symm j).1
    rw [rebitTensorMat_symm_of_even ((evenJEquiv N).symm k).2] at h
    rw [h]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : ((evenJEquiv N).symm k).1 ≠ ((evenJEquiv N).symm j).1 :=
        fun h1 => hkj ((evenJEquiv N).symm.injective (Subtype.ext h1))
      simp [hkj, hne]
  simp_rw [horth]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    have hpow : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [hpow]
  · intro j _ hjk
    have hkj : k ≠ j := hjk.symm
    simp [hkj]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Parallel product of real quantum transformations in the `EvenJWord` basis: on basis elements
factoring as `(w_A, w_B)` with both factors even-`J`, it acts as the Kronecker product
`T₁ ⊗ T₂`. -/
noncomputable def realQuantumParTransf {M N P Q : ℕ}
    (T₁ : Matrix (Fin (Fintype.card (EvenJWord P))) (Fin (Fintype.card (EvenJWord M))) ℝ)
    (T₂ : Matrix (Fin (Fintype.card (EvenJWord Q))) (Fin (Fintype.card (EvenJWord N))) ℝ) :
    Matrix (Fin (Fintype.card (EvenJWord (P + Q)))) (Fin (Fintype.card (EvenJWord (M + N)))) ℝ :=
  Matrix.of fun i j =>
    let wi := ((evenJEquiv (P + Q)).symm i).1
    let wj := ((evenJEquiv (M + N)).symm j).1
    let wiL : Fin P → Fin 4 := fun a => wi (Fin.castAdd Q a)
    let wiR : Fin Q → Fin 4 := fun b => wi (Fin.natAdd P b)
    let wjL : Fin M → Fin 4 := fun a => wj (Fin.castAdd N a)
    let wjR : Fin N → Fin 4 := fun b => wj (Fin.natAdd M b)
    if h : Even (countJ wiL) ∧ Even (countJ wiR) ∧ Even (countJ wjL) ∧ Even (countJ wjR) then
      T₁ (evenJEquiv P ⟨wiL, h.1⟩) (evenJEquiv M ⟨wjL, h.2.2.1⟩) *
      T₂ (evenJEquiv Q ⟨wiR, h.2.1⟩) (evenJEquiv N ⟨wjR, h.2.2.2⟩)
    else 0

/-- Real quantum theory over `N`-rebit real symmetric density matrices, packaged as a
genuine `GPT` (`main.tex:109-140`). Primitive system type is `Unit` (one rebit); an `N`-rebit
composite `[(), ..., ()]` has state-space dimension `Fintype.card (EvenJWord N)`. -/
@[expose] noncomputable def realQuantumGPT : GPT where
  Sys := Unit
  dim As := Fintype.card (EvenJWord As.length)
  dim_nil := card_evenJWord_zero
  States As := { v | ∃ ρ, IsRealQuantumState ρ ∧ v = realQuantumStateVec ρ }
  Effects As := { e | ∃ E, IsRealQuantumEffect E ∧ e = realQuantumEffVec E }
  Measurements As m :=
    { meas | ∃ Es : Fin m → Matrix (Fin As.length → Fin 2) (Fin As.length → Fin 2) ℝ,
      IsRealQuantumMeas Es ∧ ∀ r, meas r = realQuantumEffVec (Es r) }
  meas_mem_effects := by
    rintro As m meas ⟨Es, hEs, hmeas⟩ r
    exact ⟨Es r, hEs.1 r, hmeas r⟩
  Transfs As Bs :=
    { T | ∀ v, v ∈ { v | ∃ ρ, IsRealQuantumState ρ ∧ v = realQuantumStateVec ρ } →
      T.mulVec v ∈ { v | ∃ ρ, IsRealQuantumState ρ ∧ v = realQuantumStateVec ρ } }
  Instruments As Bs m :=
    { inst | ∀ v,
      v ∈ { v | ∃ ρ, IsRealQuantumState ρ ∧ v = realQuantumStateVec ρ } →
      (∑ r : Fin m, inst r).mulVec v ∈
        { v | ∃ ρ, IsRealQuantumState ρ ∧ v = realQuantumStateVec ρ } }
  inst_sum_mem_transfs := fun h => h
  parState := fun {As Bs} v₁ v₂ =>
    (show (As ++ Bs).length = As.length + Bs.length from List.length_append) ▸
      realQuantumStateVec (rebitMatTensor (realQuantumMatOfStateVec v₁)
        (realQuantumMatOfStateVec v₂))
  parEff := fun {As Bs} e₁ e₂ =>
    (show (As ++ Bs).length = As.length + Bs.length from List.length_append) ▸
      realQuantumEffVec (rebitMatTensor (realQuantumMatOfEffVec e₁)
        (realQuantumMatOfEffVec e₂))
  parTransf := fun {As Bs Cs Ds} T₁ T₂ =>
    (show (Cs ++ Ds).length = Cs.length + Ds.length from List.length_append) ▸
      (show (As ++ Bs).length = As.length + Bs.length from List.length_append) ▸
        realQuantumParTransf T₁ T₂
  par_factorize := by
    intro As Bs e₁ e₂ s₁ s₂
    have hlen : (As ++ Bs).length = As.length + Bs.length := List.length_append
    have hdot : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u v : Fin (Fintype.card (EvenJWord n₁)) → ℝ),
        dotProduct (h ▸ u) (h ▸ v) = dotProduct u v := by
      intro n₁ n₂ h u v
      subst h
      rfl
    rw [hdot hlen.symm]
    rw [dotProduct_realQuantumEffVec_stateVec
      (rebitMatTensor_symm (realQuantumMatOfEffVec_symm e₁) (realQuantumMatOfEffVec_symm e₂))
      (rebitMatTensor_symm (realQuantumMatOfStateVec_symm s₁) (realQuantumMatOfStateVec_symm s₂))]
    rw [trace_rebitMatTensor_mul]
    rw [← dotProduct_realQuantumEffVec_stateVec (realQuantumMatOfEffVec_symm e₁)
      (realQuantumMatOfStateVec_symm s₁)]
    rw [← dotProduct_realQuantumEffVec_stateVec (realQuantumMatOfEffVec_symm e₂)
      (realQuantumMatOfStateVec_symm s₂)]
    rw [realQuantumEffVec_matOfEffVec, realQuantumEffVec_matOfEffVec,
      realQuantumStateVec_matOfStateVec, realQuantumStateVec_matOfStateVec]
  permEff := fun {As} σ e =>
    realQuantumEffVec (rebitMatPerm σ
      (realQuantumMatOfEffVec ((show (List.ofFn fun i => As.get (σ i)).length = As.length by
        simp) ▸ e)))
  AllowedCircuits :=
    {C | (∀ z, 0 ≤ C.prob card_evenJWord_zero z) ∧
      ∑ z : C.Outcome, C.prob card_evenJWord_zero z = 1}
  allowed_prob_nonneg hC := hC.1
  allowed_prob_sum_one hC := hC.2

/-- Parallel state composition in `realQuantumGPT` corresponds to `rebitMatTensor`. -/
theorem realQuantumGPT_parState {As Bs : List realQuantumGPT.Sys}
    (v₁ : Fin (Fintype.card (EvenJWord As.length)) → ℝ)
    (v₂ : Fin (Fintype.card (EvenJWord Bs.length)) → ℝ) :
    realQuantumGPT.parState (As := As) (Bs := Bs) v₁ v₂ =
      Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
        (realQuantumStateVec (rebitMatTensor (realQuantumMatOfStateVec v₁)
          (realQuantumMatOfStateVec v₂)))
        (show As.length + Bs.length = (As ++ Bs).length from List.length_append.symm) := rfl

/-- Parallel effect composition in `realQuantumGPT` corresponds to `rebitMatTensor`. -/
theorem realQuantumGPT_parEff {As Bs : List realQuantumGPT.Sys}
    (e₁ : Fin (Fintype.card (EvenJWord As.length)) → ℝ)
    (e₂ : Fin (Fintype.card (EvenJWord Bs.length)) → ℝ) :
    realQuantumGPT.parEff (As := As) (Bs := Bs) e₁ e₂ =
      Eq.rec (motive := fun n _ => Fin (Fintype.card (EvenJWord n)) → ℝ)
        (realQuantumEffVec (rebitMatTensor (realQuantumMatOfEffVec e₁)
          (realQuantumMatOfEffVec e₂)))
        (show As.length + Bs.length = (As ++ Bs).length from List.length_append.symm) := rfl

/-- Wire permutation of effects in `realQuantumGPT` corresponds to `rebitMatPerm`. -/
theorem realQuantumGPT_permEff {As : List realQuantumGPT.Sys}
    (σ : Equiv.Perm (Fin As.length))
    (e : Fin (Fintype.card (EvenJWord (List.ofFn fun i => As[σ i]).length)) → ℝ) :
    realQuantumGPT.permEff σ e =
      realQuantumEffVec (rebitMatPerm σ
        (realQuantumMatOfEffVec ((show (List.ofFn fun i => As.get (σ i)).length = As.length by
          simp) ▸ e))) := rfl

/-- Allowed closed circuits in `realQuantumGPT` are precisely those with valid probabilities. -/
theorem realQuantumGPT_allowed_iff {C : ClosedCircuit realQuantumGPT.dim} :
    realQuantumGPT.AllowedCircuit C ↔
      (∀ z, 0 ≤ C.prob realQuantumGPT.dim_nil z) ∧
        ∑ z : C.Outcome, C.prob realQuantumGPT.dim_nil z = 1 := Iff.rfl

end Papers.arxiv_2108_11454
