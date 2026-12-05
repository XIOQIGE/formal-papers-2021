module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaining Zhang, Min-Hsiu Hsieh, Liu Liu,
   Dacheng Tao, "Toward Trainability of Deep Quantum Neural Networks", arXiv:2112.15002,
   https://arxiv.org/abs/2112.15002. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15002.Trainability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Degenerate Witnesses (`arXiv:2112.15002`, Section 4.1)

Concrete non-degenerate intended-domain witnesses verifying that the joint hypotheses of
**Lemmas 1–3**, **Theorem 1** (`tqnn_appendix_lemma_cost`), and **Theorem 2**
(`tqnn_appendix_theorem`) in `arXiv:2112.15002` are simultaneously inhabited on nontrivial
multi-qubit quantum circuits modeled on the Section 4.1 toy model (`main.tex`, Eq. `tqnn_toy_eq`),
with strictly positive lower bounds.

## Main definitions

* `Papers.arxiv_2112_15002.toyModelCZPairs`: 3-qubit ring CZ pairs `(0, 1), (1, 2), (2, 0)`.
* `Papers.arxiv_2112_15002.toyModelTailUnitary`: smooth 2-qubit parameterized tail unitary
  `R_X(t_0) ⊗ R_X(t_1)` on qubits `{1, 2}`.
* `Papers.arxiv_2112_15002.toyModelCircuit`: 3-qubit, 2-block, `1`-local ring-CZ CL-QNN.

## Main results

* `Papers.arxiv_2112_15002.witness_toyModel_trainability`: joint witness for **Theorem 1**
  (`≥ 1 / 64`) and **Theorem 2** (`≥ 3 / 16`) on observable `σ_3 ⊗ I ⊗ I`.
* `Papers.arxiv_2112_15002.witness_toyModel_pauliX_observable`: joint witness for **Theorem 1**
  and **Theorem 2** on the non-diagonal `1`-local observable `σ_1 ⊗ I ⊗ I`.
* `Papers.arxiv_2112_15002.witness_lemmas_nondegenerate`: concrete non-degenerate 1-qubit
  instantiations of **Lemmas 1, 2, and 3** (`G = X`, `O = Z`, `ρ = |0⟩⟨0|`).
-/

public section

namespace Papers.arxiv_2112_15002

open Matrix Cslib.Quantum
open scoped ComplexOrder

/-- Ring-topology CZ pairs `(0, 1), (1, 2), (2, 0)` on `N = 3` qubits (`Section 4.1`,
`main.tex:315`). -/
def toyModelCZPairs : List (Fin 2 ↪ Fin 3) :=
  [ ⟨![(0 : Fin 3), 1], by decide⟩,
    ⟨![(1 : Fin 3), 2], by decide⟩,
    ⟨![(2 : Fin 3), 0], by decide⟩ ]

/-- Smooth 2-qubit parameterized tail unitary `R_X(t_0) ⊗ R_X(t_1)` on `N - S = 2` qubits. -/
noncomputable def toyModelTailUnitary (t : Fin 2 → ℝ) : Cslib.Quantum.Gate 2 :=
  ⟨tensorProd fun q : Fin 2 ↦ rotGate Cslib.Quantum.pauliX (t q),
   tensorProd_mem_unitaryGroup fun q ↦
     rotGate_mem_unitaryGroup pauliX_isHermitian pauliX_mul_self (t q)⟩

/-- Entrywise `C^1` smoothness of `toyModelTailUnitary`. -/
theorem contDiff_toyModelTailUnitary_entry (y x : Fin 2 → Bool) :
    ContDiff ℝ (1 : ℕ∞) (fun t : Fin 2 → ℝ ↦
      (toyModelTailUnitary t : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x) := by
  have heq : (fun t : Fin 2 → ℝ ↦
      (toyModelTailUnitary t : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x) =
      fun t ↦ rotGate Cslib.Quantum.pauliX (t 0) (y 0) (x 0) *
        rotGate Cslib.Quantum.pauliX (t 1) (y 1) (x 1) := by
    ext t
    simp [toyModelTailUnitary, tensorProd_apply, Fin.prod_univ_two]
  rw [heq]
  have h0 : ContDiff ℝ (1 : ℕ∞)
      (fun t : Fin 2 → ℝ ↦ rotGate Cslib.Quantum.pauliX (t 0) (y 0) (x 0)) :=
    ((contDiff_rotGate_entry pauliX_mul_self (y 0) (x 0)).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
  have h1 : ContDiff ℝ (1 : ℕ∞)
      (fun t : Fin 2 → ℝ ↦ rotGate Cslib.Quantum.pauliX (t 1) (y 1) (x 1)) :=
    ((contDiff_rotGate_entry pauliX_mul_self (y 1) (x 1)).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
  exact h0.mul h1

/-- Concrete 3-qubit, 2-block, `1`-local ring-CZ CL-QNN modeled on Section 4.1 (`tqnn_toy_eq`),
with nontrivial 2-parameter tail unitaries on qubits `{1, 2}`. -/
noncomputable def toyModelCircuit : ControlledLayerCircuit 3 1 2 (fun _ ↦ 2) where
  czPairs := fun _ ↦ toyModelCZPairs
  tailUnitary := fun _ ↦ toyModelTailUnitary

/-- Non-degenerate joint-hypothesis witness for **Theorem 1** (`tqnn_appendix_lemma_cost`) and
**Theorem 2** (`tqnn_appendix_theorem`) on the 3-qubit, 2-block CL-QNN `toyModelCircuit` with
observable `σ_3 ⊗ I ⊗ I` and input state `(|0⟩⟨0|)^{⊗ 3}`: all hypotheses hold simultaneously
and yield the strictly positive lower bounds `1 / 64` and `3 / 16`. -/
theorem witness_toyModel_trainability :
    (1 / 64 : ℝ) ≤
      ∫ θ, (cost toyModelCircuit (by omega) (zLocalIdx 3 1) (zeroState 3) θ) ^ 2
        ∂uniformAnglePi (ParamIdx 2 1 (fun _ ↦ 2)) ∧
    (3 / 16 : ℝ) ≤
      ∫ θ, ‖gradient (costOnEuclidean toyModelCircuit (by omega) (zLocalIdx 3 1) (zeroState 3))
          (WithLp.toLp 2 θ)‖ ^ 2
        ∂uniformAnglePi (ParamIdx 2 1 (fun _ ↦ 2)) := by
  have hW_cd : ∀ (ℓ : Fin 2) y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin 2 → ℝ ↦
      (toyModelCircuit.tailUnitary ℓ t : Matrix (Fin (3 - 1) → Bool) (Fin (3 - 1) → Bool) ℂ) y x) :=
    fun _ y x ↦ contDiff_toyModelTailUnitary_entry y x
  have hW_meas : ∀ (ℓ : Fin 2) y x, Measurable (fun t : Fin 2 → ℝ ↦
      (toyModelCircuit.tailUnitary ℓ t : Matrix (Fin (3 - 1) → Bool) (Fin (3 - 1) → Bool) ℂ) y x) :=
    fun ℓ y x ↦ (hW_cd ℓ y x).continuous.measurable
  have h1 := theorem_cost_sq_lower_bound toyModelCircuit (by omega) (by omega) hW_meas
    (isSLocalPauliIdx_zLocalIdx 3 1) (isDensityMatrix_zeroState 3)
  have h2 := theorem_grad_norm_sq_lower_bound toyModelCircuit (by omega) hW_cd
    (isSLocalPauliIdx_zLocalIdx 3 1) (isDensityMatrix_zeroState 3)
  rw [trace_zLocalPauli_zeroState_eq_one 3 1] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 1** and **Theorem 2** on a non-diagonal
`1`-local observable `σ_1 ⊗ I ⊗ I` (showing that the lower bounds apply beyond `Z`-observables). -/
theorem witness_toyModel_pauliX_observable :
    let idxX : Fin 3 → Fin 4 := ![1, 0, 0]
    (1 / 64 : ℝ) ≤
      ∫ θ, (cost toyModelCircuit (by omega) idxX (zeroState 3) θ) ^ 2
        ∂uniformAnglePi (ParamIdx 2 1 (fun _ ↦ 2)) ∧
    (3 / 16 : ℝ) ≤
      ∫ θ, ‖gradient (costOnEuclidean toyModelCircuit (by omega) idxX (zeroState 3))
          (WithLp.toLp 2 θ)‖ ^ 2
        ∂uniformAnglePi (ParamIdx 2 1 (fun _ ↦ 2)) := by
  intro idxX
  have hidxX : IsSLocalPauliIdx 1 idxX :=
    { ne_zero_of_lt := fun q hq ↦ by fin_cases q <;> simp_all [idxX]
      eq_zero_of_ge := fun q hq ↦ by fin_cases q <;> simp_all [idxX] }
  have hW_cd : ∀ (ℓ : Fin 2) y x, ContDiff ℝ (1 : ℕ∞) (fun t : Fin 2 → ℝ ↦
      (toyModelCircuit.tailUnitary ℓ t : Matrix (Fin (3 - 1) → Bool) (Fin (3 - 1) → Bool) ℂ) y x) :=
    fun _ y x ↦ contDiff_toyModelTailUnitary_entry y x
  have hW_meas : ∀ (ℓ : Fin 2) y x, Measurable (fun t : Fin 2 → ℝ ↦
      (toyModelCircuit.tailUnitary ℓ t : Matrix (Fin (3 - 1) → Bool) (Fin (3 - 1) → Bool) ℂ) y x) :=
    fun ℓ y x ↦ (hW_cd ℓ y x).continuous.measurable
  have h1 := theorem_cost_sq_lower_bound toyModelCircuit (by omega) (by omega) hW_meas
    hidxX (isDensityMatrix_zeroState 3)
  have h2 := theorem_grad_norm_sq_lower_bound toyModelCircuit (by omega) hW_cd
    hidxX (isDensityMatrix_zeroState 3)
  rw [trace_zLocalPauli_zeroState_eq_one 3 1] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Non-degenerate 1-qubit joint-hypothesis witness for **Lemmas 1, 2, and 3** with
`G = X`, `O = Z`, and `ρ = |0⟩⟨0|`. -/
theorem witness_lemmas_nondegenerate :
    let ρ₀ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := zeroState 1
    let G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      singleQubitOp (0 : Fin 1) Cslib.Quantum.pauliX
    let O : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := pauliTensor (zLocalIdx 1 1)
    (1 / 2 : ℝ) ≤
      ∫ θ, (Matrix.trace (O * rotGate G θ * ρ₀ * (rotGate G θ)ᴴ)).re ^ 2
        ∂uniformAngleMeasure ∧
    (2 : ℝ) ≤
      ∫ θ, ((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ₀ *
              (rotGate G (θ + Real.pi / 4))ᴴ)).re -
            (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ₀ *
              (rotGate G (θ - Real.pi / 4))ᴴ)).re) ^ 2
        ∂uniformAngleMeasure := by
  intro ρ₀ G O
  have hG_herm : G.IsHermitian := isHermitian_singleQubitOp 0 pauliX_isHermitian
  have hG_sq : G * G = 1 := by simp [G, singleQubitOp_mul_same, pauliX_mul_self]
  have hO_herm : O.IsHermitian := pauliTensor_isHermitian _
  have hρ_herm : ρ₀.IsHermitian := (isDensityMatrix_zeroState 1).posSemidef.isHermitian
  have hanti : O * G = -(G * O) := by
    refine pauliTensor_mul_singleQubitOp_of_anticomm (zLocalIdx 1 1) 0 ?_
    have hz : zLocalIdx 1 1 0 = 3 := by simp [zLocalIdx_apply]
    rw [hz, pauliMatrix_three]
    exact Cslib.Quantum.pauliZ_mul_pauliX
  have h2 := expectation_trace_sq_of_anticommute hG_herm hG_sq hO_herm hρ_herm hanti
  have h3 := expectation_trace_shift_sub_sq_ge_of_anticommute hG_herm hG_sq hO_herm hρ_herm hanti
  have htr : (Matrix.trace (O * ρ₀)).re = 1 := trace_zLocalPauli_zeroState_eq_one 1 1
  rw [htr] at h2 h3
  have h2_le : (1 / 2 : ℝ) ≤
      ∫ θ, (Matrix.trace (O * rotGate G θ * ρ₀ * (rotGate G θ)ᴴ)).re ^ 2
        ∂uniformAngleMeasure := by
    have hnn : 0 ≤ (Matrix.trace ((Complex.I • (O * G)) * ρ₀)).re ^ 2 := sq_nonneg _
    linarith
  norm_num at h3
  exact ⟨h2_le, h3⟩

end Papers.arxiv_2112_15002
