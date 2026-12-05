module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan H. Vogt and Sarah Strikwerda, "Solving
   Bang-Bang Problems Using The Immersed Interface Method and Integer Programming",
   arXiv:2104.08649 (v1), https://arxiv.org/abs/2104.08649. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2104_08649.ImmersedInterfaceSchemes

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Augmented IIM Discrete State and Adjoint Block Matrix Systems

Formalization of Section 6 (`\label{S:disstateobj}`, lines 240–295) of Vogt and Strikwerda
(`arXiv:2104.08649v1`): the block-matrix formulations of the augmented Immersed Interface Method
(IIM) for the forward state ODE and backward adjoint ODE, exact equivalence with the time-stepping
recurrences and interface jump constraints, existence and uniqueness when interface jumps vanish,
unitriangularity and invertibility of the time-stepping diagonal blocks, and a concrete
non-vacuity witness on `N = 2, Nt = 2`.

## Main declarations

- **Augmented state block system**: `stateSysA`, `stateSysB`, `stateSysRhsT`,
  `stateAugmentedMeshCorrection`, `stateAugmentedMatrix`, `stateContinuousJumpAugmentedMatrix`,
  `stateAugmentedMatrix_mulVec_iff`, `stateAugmentedMatrix_mulVec_zero_jump_iff`,
  `stateAugmentedSystem_unique_of_zero_jump`, `det_stateSysA`, `isUnit_det_stateSysA`,
  `isUnit_stateSysA`.
- **Augmented adjoint block system**: `adjointSysA`, `adjointSysB`, `adjointSysRhsLam`,
  `adjointAugmentedMeshCorrection`, `adjointAugmentedMatrix`,
  `adjointContinuousJumpAugmentedMatrix`, `adjointAugmentedMatrix_mulVec_iff`,
  `adjointAugmentedMatrix_mulVec_zero_jump_iff`, `adjointAugmentedSystem_unique_of_zero_jump`,
  `adjointAugmentedSystem_unique_atNode_of_zero_jump`, `det_adjointSysA`,
  `isUnit_det_adjointSysA`, `isUnit_adjointSysA`.
- **Concrete witness**: `twoPieceBlockSystemWitness`.

## Source correspondence

`paper.tex`, Section 6 (`\label{S:disstateobj}`, lines 240–295).

## Formalization Notes

- Section 6 inherits the repaired forward state correction `(t_{n+1} - \alpha_i)` and repaired
  backward adjoint signs from Sections 3–4 (see `ImmersedInterfaceSchemes.lean`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2104_08649

private lemma fromBlocks_mulVec_sum_elim_iff {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (B : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin (m + 1)) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → ℝ) (y : Fin n → ℝ) (rhs₁ : Fin (m + 1) → ℝ) (rhs₂ : Fin n → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim rhs₁ rhs₂ ↔
      (A *ᵥ x + B *ᵥ y) 0 = rhs₁ 0 ∧
      (∀ (k : ℕ) (hk : k < m), (A *ᵥ x + B *ᵥ y) ⟨k + 1, by omega⟩ = rhs₁ ⟨k + 1, by omega⟩) ∧
      C *ᵥ x + D *ᵥ y = rhs₂ := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have helim : ∀ {u₁ u₂ : Fin (m + 1) → ℝ} {w₁ w₂ : Fin n → ℝ},
      Sum.elim u₁ w₁ = Sum.elim u₂ w₂ ↔ u₁ = u₂ ∧ w₁ = w₂ := by
    intro u₁ u₂ w₁ w₂
    refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i),
      funext fun j ↦ congr_fun h (Sum.inr j)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    subst h1 h2; rfl
  rw [helim, funext_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, fun k hk ↦ h1 ⟨k + 1, by omega⟩, h2⟩,
    fun ⟨h0, hsucc, h2⟩ ↦ ⟨fun r ↦ ?_, h2⟩⟩
  rcases r with ⟨_ | k, hr⟩
  · exact h0
  · exact hsucc k (by omega)

/-! ### 1. Augmented State Block Matrix System -/

section StateBlockSystem

/-- Lower-bidiagonal `(Nt + 1) × (Nt + 1)` state time-stepping matrix `A_s`: row `0` has `1` on
the diagonal (`T^0 = T_0`), and row `n + 1` (`n < Nt`) has `1` on the diagonal and `-(1 - Δt K)` on
subdiagonal `(n + 1, n)`. -/
@[expose] noncomputable def stateSysA (K tFinal : ℝ) (Nt : ℕ) :
    Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ :=
  fun r c ↦ if r = c then 1 else if r.1 = c.1 + 1 then -(1 - meshStep tFinal Nt * K) else 0

/-- Definitional unfolding of `stateSysA`. -/
theorem stateSysA_def (K tFinal : ℝ) (Nt : ℕ) : stateSysA K tFinal Nt = fun r c ↦
    if r = c then 1 else if r.1 = c.1 + 1 then -(1 - meshStep tFinal Nt * K) else 0 := rfl

/-- Diagonal entries of `stateSysA` equal `1`. -/
@[simp, grind =] theorem stateSysA_diag (K tFinal : ℝ) (Nt : ℕ) (r : Fin (Nt + 1)) :
    stateSysA K tFinal Nt r r = 1 := by simp [stateSysA_def]

/-- Subdiagonal entry `(n + 1, n)` of `stateSysA` equals `-(1 - Δt K)`. -/
theorem stateSysA_succ_subdiag (K tFinal : ℝ) (Nt n : ℕ) (hn : n < Nt) :
    stateSysA K tFinal Nt ⟨n + 1, by omega⟩ ⟨n, by omega⟩ = -(1 - meshStep tFinal Nt * K) := by
  rw [stateSysA_def]; simp

/-- `stateSysA` vanishes strictly above the main diagonal. -/
theorem stateSysA_eq_zero_of_lt {K tFinal : ℝ} {Nt : ℕ} {r c : Fin (Nt + 1)} (hrc : r < c) :
    stateSysA K tFinal Nt r c = 0 := by
  rw [stateSysA_def]; have hlt : r.1 < c.1 := hrc; simp [hrc.ne, (show r.1 ≠ c.1 + 1 by omega)]

/-- Row `0` of `stateSysA *ᵥ T_vec` evaluates to `T_vec 0`. -/
@[simp] theorem stateSysA_mulVec_zero (K tFinal : ℝ) (Nt : ℕ) (T_vec : Fin (Nt + 1) → ℝ) :
    (stateSysA K tFinal Nt *ᵥ T_vec) 0 = T_vec 0 := by
  simp [Matrix.mulVec, dotProduct, stateSysA_def, eq_comm]

/-- Row `n + 1` (`n < Nt`) of `stateSysA *ᵥ T_vec` evaluates to `T_{n+1} - (1 - Δt K) T_n`. -/
theorem stateSysA_mulVec_succ (K tFinal : ℝ) (Nt : ℕ) (T_vec : Fin (Nt + 1) → ℝ)
    (n : ℕ) (hn : n < Nt) :
    (stateSysA K tFinal Nt *ᵥ T_vec) ⟨n + 1, by omega⟩ =
      T_vec ⟨n + 1, by omega⟩ - (1 - meshStep tFinal Nt * K) * T_vec ⟨n, by omega⟩ := by
  let r : Fin (Nt + 1) := ⟨n + 1, by omega⟩
  let p : Fin (Nt + 1) := ⟨n, by omega⟩
  have hp_mem : p ∈ Finset.univ.erase r :=
    Finset.mem_erase.mpr ⟨by simp [r, p], Finset.mem_univ p⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ _ hp_mem]
  have hrest : ∑ c ∈ (Finset.univ.erase r).erase p, stateSysA K tFinal Nt r c * T_vec c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
    rw [stateSysA_def]
    have h2 : r.1 ≠ c.1 + 1 := by intro heq; apply hc.1; ext; simp [r, p] at heq ⊢; omega
    simp [Ne.symm hc.2, h2]
  rw [hrest, add_zero, stateSysA_diag]; dsimp only [r, p]
  rw [stateSysA_succ_subdiag K tFinal Nt n hn]; ring

/-- `(Nt + 1) × (N - 1)` state-jump coupling matrix `B_s`: row `0` vanishes, and row `n + 1`,
column `i` holds `-Δt * ((1 - K * (t_{n+1} - α_i)) / Δt)` when `α_i ∈ [t_n, t_{n+1})` and `0`
otherwise. -/
@[expose] noncomputable def stateSysB (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ) :
    Matrix (Fin (Nt + 1)) (Fin (N - 1)) ℝ :=
  fun r i ↦ if r.1 = 0 then 0 else
    let n := r.1 - 1
    if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
        switchingPoint τ i < meshNode tFinal Nt (n + 1) then
      -meshStep tFinal Nt *
        ((1 - K * (meshNode tFinal Nt (n + 1) - switchingPoint τ i)) / meshStep tFinal Nt)
    else 0

/-- Definitional unfolding of `stateSysB`. -/
theorem stateSysB_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ) : stateSysB K tFinal τ N Nt =
    fun r i ↦ if r.1 = 0 then 0 else
      let n := r.1 - 1
      if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
          switchingPoint τ i < meshNode tFinal Nt (n + 1) then
        -meshStep tFinal Nt *
          ((1 - K * (meshNode tFinal Nt (n + 1) - switchingPoint τ i)) / meshStep tFinal Nt)
      else 0 := rfl

/-- Row `0` of `stateSysB` vanishes identically. -/
@[simp, grind =] theorem stateSysB_zero_row (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ)
    (i : Fin (N - 1)) : stateSysB K tFinal τ N Nt 0 i = 0 := by simp [stateSysB_def]

/-- Entry `(n + 1, i)` (`n < Nt`) of `stateSysB`. -/
theorem stateSysB_succ_apply (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt n : ℕ) (hn : n < Nt)
    (i : Fin (N - 1)) :
    stateSysB K tFinal τ N Nt ⟨n + 1, by omega⟩ i =
      if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
          switchingPoint τ i < meshNode tFinal Nt (n + 1) then
        -meshStep tFinal Nt *
          ((1 - K * (meshNode tFinal Nt (n + 1) - switchingPoint τ i)) / meshStep tFinal Nt)
      else 0 := by simp [stateSysB_def]

/-- Row `0` of `stateSysB *ᵥ q_vec` evaluates to `0`. -/
@[simp] theorem stateSysB_mulVec_zero (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ)
    (q_vec : Fin (N - 1) → ℝ) : (stateSysB K tFinal τ N Nt *ᵥ q_vec) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Right-hand side vector `S_T : Fin (Nt + 1) → ℝ` of the augmented state block system. -/
@[expose] noncomputable def stateSysRhsT (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ) : Fin (Nt + 1) → ℝ :=
  fun r ↦ if r.1 = 0 then T0 else
    let n := r.1 - 1
    meshStep tFinal Nt * (stateMeshCorrection K C tFinal τ N f v Nt n + K * Ts +
      C * leftControlAt τ N v (meshNode tFinal Nt n) + stateForcingAt f tFinal Nt n)

/-- Definitional unfolding of `stateSysRhsT`. -/
theorem stateSysRhsT_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ) : stateSysRhsT K C Ts T0 tFinal τ N f v Nt =
    fun r ↦ if r.1 = 0 then T0 else
      let n := r.1 - 1
      meshStep tFinal Nt * (stateMeshCorrection K C tFinal τ N f v Nt n + K * Ts +
        C * leftControlAt τ N v (meshNode tFinal Nt n) + stateForcingAt f tFinal Nt n) := rfl

/-- Entry `0` of `stateSysRhsT` equals `T0`. -/
@[simp, grind =] theorem stateSysRhsT_zero (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ) :
    stateSysRhsT K C Ts T0 tFinal τ N f v Nt 0 = T0 := by simp [stateSysRhsT_def]

/-- Entry `n + 1` (`n < Nt`) of `stateSysRhsT`. -/
theorem stateSysRhsT_succ (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt n : ℕ) (hn : n < Nt) :
    stateSysRhsT K C Ts T0 tFinal τ N f v Nt ⟨n + 1, by omega⟩ =
      meshStep tFinal Nt * (stateMeshCorrection K C tFinal τ N f v Nt n + K * Ts +
        C * leftControlAt τ N v (meshNode tFinal Nt n) + stateForcingAt f tFinal Nt n) := by
  simp [stateSysRhsT_def]

/-- Forward IIM state correction on `[t_n, t_{n+1})` incorporating augmented state jump variables
`q_vec : Fin (N - 1) → ℝ`. -/
@[expose] noncomputable def stateAugmentedMeshCorrection (K C tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (q_vec : Fin (N - 1) → ℝ) (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt n : ℕ) : ℝ :=
  ∑ i : Fin (N - 1),
    if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
        switchingPoint τ i < meshNode tFinal Nt (n + 1) then
      stateIIMCorrection K C (q_vec i) (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩)
        (NumericalAnalysis.jumpAt f (switchingPoint τ i)) (switchingPoint τ i)
        (meshNode tFinal Nt (n + 1)) (meshStep tFinal Nt)
    else 0

/-- Definitional unfolding of `stateAugmentedMeshCorrection`. -/
theorem stateAugmentedMeshCorrection_def (K C tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (q_vec : Fin (N - 1) → ℝ) (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt n : ℕ) :
    stateAugmentedMeshCorrection K C tFinal τ N q_vec f v Nt n =
      ∑ i : Fin (N - 1),
        if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
            switchingPoint τ i < meshNode tFinal Nt (n + 1) then
          stateIIMCorrection K C (q_vec i) (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩)
            (NumericalAnalysis.jumpAt f (switchingPoint τ i)) (switchingPoint τ i)
            (meshNode tFinal Nt (n + 1)) (meshStep tFinal Nt)
        else 0 := rfl

/-- When `q_vec = 0`, `stateAugmentedMeshCorrection` reduces to `stateMeshCorrection`. -/
@[simp] theorem stateAugmentedMeshCorrection_zero (K C tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt n : ℕ) :
    stateAugmentedMeshCorrection K C tFinal τ N 0 f v Nt n =
      stateMeshCorrection K C tFinal τ N f v Nt n := rfl

private lemma meshStep_mul_stateAugmentedMeshCorrection (K C tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (q_vec : Fin (N - 1) → ℝ) (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt n : ℕ) (hn : n < Nt) :
    meshStep tFinal Nt * stateAugmentedMeshCorrection K C tFinal τ N q_vec f v Nt n =
      meshStep tFinal Nt * stateMeshCorrection K C tFinal τ N f v Nt n -
        (stateSysB K tFinal τ N Nt *ᵥ q_vec) ⟨n + 1, by omega⟩ := by
  rw [stateAugmentedMeshCorrection_def, stateMeshCorrection_def, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stateSysB_succ_apply K tFinal τ N Nt n hn i]
  split_ifs with h
  · simp only [stateIIMCorrection_def, stateDerivJump_def,
      NumericalAnalysis.iimForwardCorrection_def]; ring
  · ring

/-- General `2 × 2` block matrix `Matrix.fromBlocks A_s B_s C_s D_s` of the augmented discrete state
system on `Fin (Nt + 1) ⊕ Fin (N - 1)`. -/
@[expose] def stateAugmentedMatrix {N Nt : ℕ}
    (A_s : Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ) (B_s : Matrix (Fin (Nt + 1)) (Fin (N - 1)) ℝ)
    (C_s : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_s : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) :
    Matrix (Fin (Nt + 1) ⊕ Fin (N - 1)) (Fin (Nt + 1) ⊕ Fin (N - 1)) ℝ :=
  Matrix.fromBlocks A_s B_s C_s D_s

/-- Definitional unfolding of `stateAugmentedMatrix`. -/
theorem stateAugmentedMatrix_def {N Nt : ℕ}
    (A_s : Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ) (B_s : Matrix (Fin (Nt + 1)) (Fin (N - 1)) ℝ)
    (C_s : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_s : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) :
    stateAugmentedMatrix A_s B_s C_s D_s = Matrix.fromBlocks A_s B_s C_s D_s := rfl

/-- Canonical continuous-state specialization of `stateAugmentedMatrix` (`C_s = 0`, `D_s = 1`,
matching `jumpAt_exactState_eq_zero`). -/
@[expose] noncomputable def stateContinuousJumpAugmentedMatrix (K tFinal : ℝ) (τ : ℕ → ℝ)
    (N Nt : ℕ) : Matrix (Fin (Nt + 1) ⊕ Fin (N - 1)) (Fin (Nt + 1) ⊕ Fin (N - 1)) ℝ :=
  stateAugmentedMatrix (stateSysA K tFinal Nt) (stateSysB K tFinal τ N Nt) 0 1

/-- Exact equivalence between the augmented state block matrix system and the initial condition
`T_vec 0 = T0`, the augmented forward IIM time-stepping recurrence for `n < Nt`, and the
jump-relation block `C_s *ᵥ T_vec + D_s *ᵥ q_vec = S_q`. -/
theorem stateAugmentedMatrix_mulVec_iff (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ)
    (C_s : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_s : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (S_q : Fin (N - 1) → ℝ) (T_vec : Fin (Nt + 1) → ℝ) (q_vec : Fin (N - 1) → ℝ) :
    stateAugmentedMatrix (stateSysA K tFinal Nt) (stateSysB K tFinal τ N Nt) C_s D_s *ᵥ
        Sum.elim T_vec q_vec =
      Sum.elim (stateSysRhsT K C Ts T0 tFinal τ N f v Nt) S_q ↔
    T_vec 0 = T0 ∧
    (∀ (n : ℕ) (hn : n < Nt),
      T_vec ⟨n + 1, by omega⟩ =
        T_vec ⟨n, by omega⟩ + meshStep tFinal Nt *
          (stateAugmentedMeshCorrection K C tFinal τ N q_vec f v Nt n +
            (-K * (T_vec ⟨n, by omega⟩ - Ts) +
              C * leftControlAt τ N v (meshNode tFinal Nt n) +
              stateForcingAt f tFinal Nt n))) ∧
    C_s *ᵥ T_vec + D_s *ᵥ q_vec = S_q := by
  rw [stateAugmentedMatrix_def, fromBlocks_mulVec_sum_elim_iff]
  refine and_congr (by simp) (and_congr (forall₂_congr fun n hn ↦ ?_) Iff.rfl)
  rw [Pi.add_apply, stateSysA_mulVec_succ K tFinal Nt T_vec n hn,
    stateSysRhsT_succ K C Ts T0 tFinal τ N f v Nt n hn]
  have hcorr := meshStep_mul_stateAugmentedMeshCorrection K C tFinal τ N q_vec f v Nt n hn
  constructor <;> intro h <;> linarith

/-- When `q_vec = 0`, the upper block of the state system reduces directly to `stateIIMStep`. -/
theorem stateAugmentedMatrix_mulVec_zero_jump_iff (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ)
    (C_s : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_s : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (S_q : Fin (N - 1) → ℝ) (T_vec : Fin (Nt + 1) → ℝ) :
    stateAugmentedMatrix (stateSysA K tFinal Nt) (stateSysB K tFinal τ N Nt) C_s D_s *ᵥ
        Sum.elim T_vec 0 =
      Sum.elim (stateSysRhsT K C Ts T0 tFinal τ N f v Nt) S_q ↔
    T_vec 0 = T0 ∧
    (∀ (n : ℕ) (hn : n < Nt),
      T_vec ⟨n + 1, by omega⟩ =
        stateIIMStep K C Ts tFinal τ N f v Nt n (T_vec ⟨n, by omega⟩)) ∧
    C_s *ᵥ T_vec = S_q := by
  rw [stateAugmentedMatrix_mulVec_iff]; simp [stateIIMStep_def]

/-- **Existence and uniqueness for the continuous-state augmented system**: when `C_s = 0`,
`D_s = 1`, and `S_q = 0`, `(T_vec, q_vec)` solves the block system iff `q_vec = 0` and `T_vec`
coincides on `Fin (Nt + 1)` with `stateIIMRollout`. -/
theorem stateAugmentedSystem_unique_of_zero_jump (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ)
    (N : ℕ) (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ)
    (T_vec : Fin (Nt + 1) → ℝ) (q_vec : Fin (N - 1) → ℝ) :
    stateAugmentedMatrix (stateSysA K tFinal Nt) (stateSysB K tFinal τ N Nt) 0 1 *ᵥ
        Sum.elim T_vec q_vec =
      Sum.elim (stateSysRhsT K C Ts T0 tFinal τ N f v Nt) 0 ↔
    q_vec = 0 ∧
    ∀ k : Fin (Nt + 1), T_vec k = stateIIMRollout K C Ts T0 tFinal τ N f v Nt k.1 := by
  rw [stateAugmentedMatrix_mulVec_iff]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  constructor
  · rintro ⟨hT0, hstep, rfl⟩
    refine ⟨rfl, fun k ↦ ?_⟩
    rcases k with ⟨m, hm⟩
    induction m with
    | zero => simpa using hT0
    | succ n ih =>
      rw [hstep n (by omega), stateAugmentedMeshCorrection_zero, stateIIMRollout_succ,
        ih (by omega), stateIIMStep_def]
  · rintro ⟨rfl, hroll⟩
    refine ⟨by simpa using hroll 0, fun n hn ↦ ?_, rfl⟩
    rw [hroll ⟨n + 1, by omega⟩, hroll ⟨n, by omega⟩, stateAugmentedMeshCorrection_zero,
      stateIIMRollout_succ, stateIIMStep_def]

/-- `stateSysA K tFinal Nt` is lower unitriangular and therefore has determinant `1`. -/
theorem det_stateSysA (K tFinal : ℝ) (Nt : ℕ) : (stateSysA K tFinal Nt).det = 1 := by
  have htri : (stateSysA K tFinal Nt).BlockTriangular OrderDual.toDual :=
    fun _ _ hrc ↦ stateSysA_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hrc)
  rw [htri.det_eq_prod_diag OrderDual.toDual.injective]; simp

/-- `det (stateSysA K tFinal Nt)` is a unit in `ℝ`. -/
theorem isUnit_det_stateSysA (K tFinal : ℝ) (Nt : ℕ) : IsUnit (stateSysA K tFinal Nt).det := by
  rw [det_stateSysA]; exact isUnit_one

/-- `stateSysA K tFinal Nt` is invertible as a matrix over `ℝ` for every `Nt`. -/
theorem isUnit_stateSysA (K tFinal : ℝ) (Nt : ℕ) : IsUnit (stateSysA K tFinal Nt) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_stateSysA K tFinal Nt)

end StateBlockSystem

/-! ### 2. Augmented Adjoint Block Matrix System -/

section AdjointBlockSystem

/-- Lower-bidiagonal `(Nt + 1) × (Nt + 1)` backward adjoint time-stepping matrix `A_\lambda`
acting on `λ_k = λ(t_{Nt - k})`: row `0` enforces `λ^{Nt} = 0` via diagonal `1`, and row `k + 1`
(`k < Nt`) has `1` on the diagonal and `-(1 - Δt K)` on subdiagonal `(k + 1, k)`. -/
@[expose] noncomputable def adjointSysA (K tFinal : ℝ) (Nt : ℕ) :
    Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ :=
  fun r c ↦ if r = c then 1 else if r.1 = c.1 + 1 then -(1 - meshStep tFinal Nt * K) else 0

/-- Definitional unfolding of `adjointSysA`. -/
theorem adjointSysA_def (K tFinal : ℝ) (Nt : ℕ) : adjointSysA K tFinal Nt = fun r c ↦
    if r = c then 1 else if r.1 = c.1 + 1 then -(1 - meshStep tFinal Nt * K) else 0 := rfl

/-- `adjointSysA` coincides entrywise with `stateSysA`. -/
theorem adjointSysA_eq_stateSysA (K tFinal : ℝ) (Nt : ℕ) :
    adjointSysA K tFinal Nt = stateSysA K tFinal Nt := rfl

/-- Row `0` of `adjointSysA *ᵥ lam_vec` evaluates to `lam_vec 0`. -/
@[simp] theorem adjointSysA_mulVec_zero (K tFinal : ℝ) (Nt : ℕ) (lam_vec : Fin (Nt + 1) → ℝ) :
    (adjointSysA K tFinal Nt *ᵥ lam_vec) 0 = lam_vec 0 := stateSysA_mulVec_zero K tFinal Nt lam_vec

/-- Row `k + 1` (`k < Nt`) of `adjointSysA *ᵥ lam_vec` evaluates to
`lam_{k+1} - (1 - Δt K) lam_k`. -/
theorem adjointSysA_mulVec_succ (K tFinal : ℝ) (Nt : ℕ) (lam_vec : Fin (Nt + 1) → ℝ)
    (k : ℕ) (hk : k < Nt) :
    (adjointSysA K tFinal Nt *ᵥ lam_vec) ⟨k + 1, by omega⟩ =
      lam_vec ⟨k + 1, by omega⟩ - (1 - meshStep tFinal Nt * K) * lam_vec ⟨k, by omega⟩ :=
  stateSysA_mulVec_succ K tFinal Nt lam_vec k hk

/-- `(Nt + 1) × (N - 1)` adjoint-jump coupling matrix `B_\lambda`: row `0` vanishes, and row
`k + 1`, column `i` holds `-Δt * ((1 + K * (t_{Nt - k - 1} - α_i)) / Δt)` when
`α_i ∈ (t_{Nt - k - 1}, t_{Nt - k}]` and `0` otherwise. -/
@[expose] noncomputable def adjointSysB (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ) :
    Matrix (Fin (Nt + 1)) (Fin (N - 1)) ℝ :=
  fun r i ↦ if r.1 = 0 then 0 else
    let k := r.1 - 1
    if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
        switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
      -meshStep tFinal Nt *
        ((1 + K * (meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i)) / meshStep tFinal Nt)
    else 0

/-- Definitional unfolding of `adjointSysB`. -/
theorem adjointSysB_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ) : adjointSysB K tFinal τ N Nt =
    fun r i ↦ if r.1 = 0 then 0 else
      let k := r.1 - 1
      if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
          switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
        -meshStep tFinal Nt *
          ((1 + K * (meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i)) / meshStep tFinal Nt)
      else 0 := rfl

/-- Row `0` of `adjointSysB` vanishes identically. -/
@[simp, grind =] theorem adjointSysB_zero_row (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ)
    (i : Fin (N - 1)) : adjointSysB K tFinal τ N Nt 0 i = 0 := by simp [adjointSysB_def]

/-- Entry `(k + 1, i)` (`k < Nt`) of `adjointSysB`. -/
theorem adjointSysB_succ_apply (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt k : ℕ) (hk : k < Nt)
    (i : Fin (N - 1)) :
    adjointSysB K tFinal τ N Nt ⟨k + 1, by omega⟩ i =
      if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
          switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
        -meshStep tFinal Nt *
          ((1 + K * (meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i)) / meshStep tFinal Nt)
      else 0 := by simp [adjointSysB_def]

/-- Row `0` of `adjointSysB *ᵥ qLam_vec` evaluates to `0`. -/
@[simp] theorem adjointSysB_mulVec_zero (K tFinal : ℝ) (τ : ℕ → ℝ) (N Nt : ℕ)
    (qLam_vec : Fin (N - 1) → ℝ) : (adjointSysB K tFinal τ N Nt *ᵥ qLam_vec) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Right-hand side vector `S_\lambda : Fin (Nt + 1) → ℝ` of the augmented adjoint block system. -/
@[expose] noncomputable def adjointSysRhsLam (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (q_vec : Fin (N - 1) → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ) :
    Fin (Nt + 1) → ℝ :=
  fun r ↦ if r.1 = 0 then 0 else
    let k := r.1 - 1
    meshStep tFinal Nt * (adjointMeshCorrection K tFinal τ N g Nt (Nt - k) -
      (T_seq (Nt - k) - THat (meshNode tFinal Nt (Nt - k))) + adjointForcingAt g tFinal Nt k -
      ∑ i : Fin (N - 1),
        if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
            switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
          ((meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i) / meshStep tFinal Nt) * q_vec i
        else 0)

/-- Definitional unfolding of `adjointSysRhsLam`. -/
theorem adjointSysRhsLam_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (q_vec : Fin (N - 1) → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ) :
    adjointSysRhsLam K tFinal τ N T_seq q_vec THat g Nt = fun r ↦ if r.1 = 0 then 0 else
      let k := r.1 - 1
      meshStep tFinal Nt * (adjointMeshCorrection K tFinal τ N g Nt (Nt - k) -
        (T_seq (Nt - k) - THat (meshNode tFinal Nt (Nt - k))) + adjointForcingAt g tFinal Nt k -
        ∑ i : Fin (N - 1),
          if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
              switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
            ((meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i) / meshStep tFinal Nt) *
              q_vec i
          else 0) := rfl

/-- Entry `0` of `adjointSysRhsLam` equals `0`. -/
@[simp, grind =] theorem adjointSysRhsLam_zero (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (q_vec : Fin (N - 1) → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ) :
    adjointSysRhsLam K tFinal τ N T_seq q_vec THat g Nt 0 = 0 := by simp [adjointSysRhsLam_def]

/-- Entry `k + 1` (`k < Nt`) of `adjointSysRhsLam`. -/
theorem adjointSysRhsLam_succ (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (q_vec : Fin (N - 1) → ℝ) (THat g : ℝ → ℝ) (Nt k : ℕ) (hk : k < Nt) :
    adjointSysRhsLam K tFinal τ N T_seq q_vec THat g Nt ⟨k + 1, by omega⟩ =
      meshStep tFinal Nt * (adjointMeshCorrection K tFinal τ N g Nt (Nt - k) -
        (T_seq (Nt - k) - THat (meshNode tFinal Nt (Nt - k))) + adjointForcingAt g tFinal Nt k -
        ∑ i : Fin (N - 1),
          if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
              switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
            ((meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i) / meshStep tFinal Nt) *
              q_vec i
          else 0) := by simp [adjointSysRhsLam_def]

/-- Backward IIM adjoint correction on `(t_{n-1}, t_n]` incorporating augmented adjoint and
state jump variables `qLam_vec, q_vec : Fin (N - 1) → ℝ`. -/
@[expose] noncomputable def adjointAugmentedMeshCorrection (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (qLam_vec q_vec : Fin (N - 1) → ℝ) (g : ℝ → ℝ) (Nt n : ℕ) : ℝ :=
  ∑ i : Fin (N - 1),
    if meshNode tFinal Nt (n - 1) < switchingPoint τ i ∧
        switchingPoint τ i ≤ meshNode tFinal Nt n then
      adjointIIMCorrection K (qLam_vec i) (q_vec i)
        (NumericalAnalysis.backwardJumpAt g (switchingPoint τ i)) (switchingPoint τ i)
        (meshNode tFinal Nt (n - 1)) (meshStep tFinal Nt)
    else 0

/-- Definitional unfolding of `adjointAugmentedMeshCorrection`. -/
theorem adjointAugmentedMeshCorrection_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (qLam_vec q_vec : Fin (N - 1) → ℝ) (g : ℝ → ℝ) (Nt n : ℕ) :
    adjointAugmentedMeshCorrection K tFinal τ N qLam_vec q_vec g Nt n =
      ∑ i : Fin (N - 1),
        if meshNode tFinal Nt (n - 1) < switchingPoint τ i ∧
            switchingPoint τ i ≤ meshNode tFinal Nt n then
          adjointIIMCorrection K (qLam_vec i) (q_vec i)
            (NumericalAnalysis.backwardJumpAt g (switchingPoint τ i)) (switchingPoint τ i)
            (meshNode tFinal Nt (n - 1)) (meshStep tFinal Nt)
        else 0 := rfl

/-- When both `qLam_vec = 0` and `q_vec = 0`, `adjointAugmentedMeshCorrection` reduces to
`adjointMeshCorrection`. -/
@[simp] theorem adjointAugmentedMeshCorrection_zero (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (g : ℝ → ℝ) (Nt n : ℕ) :
    adjointAugmentedMeshCorrection K tFinal τ N 0 0 g Nt n =
      adjointMeshCorrection K tFinal τ N g Nt n := rfl

private lemma meshStep_mul_adjointAugmentedMeshCorrection (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (qLam_vec q_vec : Fin (N - 1) → ℝ) (g : ℝ → ℝ) (Nt k : ℕ) (hk : k < Nt) :
    meshStep tFinal Nt * adjointAugmentedMeshCorrection K tFinal τ N qLam_vec q_vec g Nt (Nt - k) =
      meshStep tFinal Nt * adjointMeshCorrection K tFinal τ N g Nt (Nt - k) -
        (adjointSysB K tFinal τ N Nt *ᵥ qLam_vec) ⟨k + 1, by omega⟩ -
        meshStep tFinal Nt * ∑ i : Fin (N - 1),
          if meshNode tFinal Nt (Nt - k - 1) < switchingPoint τ i ∧
              switchingPoint τ i ≤ meshNode tFinal Nt (Nt - k) then
            ((meshNode tFinal Nt (Nt - k - 1) - switchingPoint τ i) / meshStep tFinal Nt) *
              q_vec i
          else 0 := by
  rw [adjointAugmentedMeshCorrection_def, adjointMeshCorrection_def, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjointSysB_succ_apply K tFinal τ N Nt k hk i]
  split_ifs with h
  · simp only [adjointIIMCorrection_def, adjointDerivBackJump_def,
      NumericalAnalysis.iimBackwardCorrection_def]; ring
  · ring

/-- General `2 × 2` block matrix `Matrix.fromBlocks A_lam B_lam C_lam D_lam` of the augmented
discrete adjoint system on `Fin (Nt + 1) ⊕ Fin (N - 1)`. -/
@[expose] def adjointAugmentedMatrix {N Nt : ℕ}
    (A_lam : Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ) (B_lam : Matrix (Fin (Nt + 1)) (Fin (N - 1)) ℝ)
    (C_lam : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_lam : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) :
    Matrix (Fin (Nt + 1) ⊕ Fin (N - 1)) (Fin (Nt + 1) ⊕ Fin (N - 1)) ℝ :=
  Matrix.fromBlocks A_lam B_lam C_lam D_lam

/-- Definitional unfolding of `adjointAugmentedMatrix`. -/
theorem adjointAugmentedMatrix_def {N Nt : ℕ}
    (A_lam : Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ) (B_lam : Matrix (Fin (Nt + 1)) (Fin (N - 1)) ℝ)
    (C_lam : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_lam : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) :
    adjointAugmentedMatrix A_lam B_lam C_lam D_lam =
      Matrix.fromBlocks A_lam B_lam C_lam D_lam := rfl

/-- Canonical continuous-adjoint specialization of `adjointAugmentedMatrix` (`C_lam = 0`,
`D_lam = 1`, matching `backwardJumpAt_exactAdjoint_eq_zero`). -/
@[expose] noncomputable def adjointContinuousJumpAugmentedMatrix (K tFinal : ℝ) (τ : ℕ → ℝ)
    (N Nt : ℕ) : Matrix (Fin (Nt + 1) ⊕ Fin (N - 1)) (Fin (Nt + 1) ⊕ Fin (N - 1)) ℝ :=
  adjointAugmentedMatrix (adjointSysA K tFinal Nt) (adjointSysB K tFinal τ N Nt) 0 1

/-- Exact equivalence between the augmented adjoint block matrix system and the terminal condition
`lam_vec 0 = 0`, the backward IIM adjoint recurrence with augmented jump variables `qLam_vec` and
`q_vec`, and the jump-relation block `C_lam *ᵥ lam_vec + D_lam *ᵥ qLam_vec = S_qLam`. -/
theorem adjointAugmentedMatrix_mulVec_iff (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (q_vec : Fin (N - 1) → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ)
    (C_lam : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_lam : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (S_qLam : Fin (N - 1) → ℝ) (lam_vec : Fin (Nt + 1) → ℝ) (qLam_vec : Fin (N - 1) → ℝ) :
    adjointAugmentedMatrix (adjointSysA K tFinal Nt) (adjointSysB K tFinal τ N Nt)
        C_lam D_lam *ᵥ Sum.elim lam_vec qLam_vec =
      Sum.elim (adjointSysRhsLam K tFinal τ N T_seq q_vec THat g Nt) S_qLam ↔
    lam_vec 0 = 0 ∧
    (∀ (k : ℕ) (hk : k < Nt),
      lam_vec ⟨k + 1, by omega⟩ =
        lam_vec ⟨k, by omega⟩ + meshStep tFinal Nt *
          (adjointAugmentedMeshCorrection K tFinal τ N qLam_vec q_vec g Nt (Nt - k) +
            (-K * lam_vec ⟨k, by omega⟩ -
              (T_seq (Nt - k) - THat (meshNode tFinal Nt (Nt - k))) +
              adjointForcingAt g tFinal Nt k))) ∧
    C_lam *ᵥ lam_vec + D_lam *ᵥ qLam_vec = S_qLam := by
  rw [adjointAugmentedMatrix_def, fromBlocks_mulVec_sum_elim_iff]
  refine and_congr (by simp) (and_congr (forall₂_congr fun k hk ↦ ?_) Iff.rfl)
  rw [Pi.add_apply, adjointSysA_mulVec_succ K tFinal Nt lam_vec k hk,
    adjointSysRhsLam_succ K tFinal τ N T_seq q_vec THat g Nt k hk]
  have hcorr := meshStep_mul_adjointAugmentedMeshCorrection K tFinal τ N qLam_vec q_vec g Nt k hk
  constructor <;> intro h <;> linarith

/-- When `qLam_vec = 0` and `q_vec = 0`, the upper block of the adjoint system reduces directly to
`adjointIIMStep`. -/
theorem adjointAugmentedMatrix_mulVec_zero_jump_iff (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ)
    (C_lam : Matrix (Fin (N - 1)) (Fin (Nt + 1)) ℝ) (D_lam : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (S_qLam : Fin (N - 1) → ℝ) (lam_vec : Fin (Nt + 1) → ℝ) :
    adjointAugmentedMatrix (adjointSysA K tFinal Nt) (adjointSysB K tFinal τ N Nt)
        C_lam D_lam *ᵥ Sum.elim lam_vec 0 =
      Sum.elim (adjointSysRhsLam K tFinal τ N T_seq 0 THat g Nt) S_qLam ↔
    lam_vec 0 = 0 ∧
    (∀ (k : ℕ) (hk : k < Nt),
      lam_vec ⟨k + 1, by omega⟩ =
        adjointIIMStep K tFinal τ N T_seq THat g Nt k (lam_vec ⟨k, by omega⟩)) ∧
    C_lam *ᵥ lam_vec = S_qLam := by
  rw [adjointAugmentedMatrix_mulVec_iff]; simp [adjointIIMStep_def]

/-- **Existence and uniqueness for the continuous-adjoint augmented system**: when `C_lam = 0`,
`D_lam = 1`, `S_qLam = 0`, and `q_vec = 0`, `(lam_vec, qLam_vec)` solves the block system iff
`qLam_vec = 0` and `lam_vec` coincides on `Fin (Nt + 1)` with `adjointIIMRollout`. -/
theorem adjointAugmentedSystem_unique_of_zero_jump (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ)
    (lam_vec : Fin (Nt + 1) → ℝ) (qLam_vec : Fin (N - 1) → ℝ) :
    adjointAugmentedMatrix (adjointSysA K tFinal Nt) (adjointSysB K tFinal τ N Nt) 0 1 *ᵥ
        Sum.elim lam_vec qLam_vec =
      Sum.elim (adjointSysRhsLam K tFinal τ N T_seq 0 THat g Nt) 0 ↔
    qLam_vec = 0 ∧
    ∀ k : Fin (Nt + 1),
      lam_vec k = adjointIIMRollout K tFinal τ N T_seq THat g Nt k.1 := by
  rw [adjointAugmentedMatrix_mulVec_iff]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  constructor
  · rintro ⟨hlam0, hstep, rfl⟩
    refine ⟨rfl, fun k ↦ ?_⟩
    rcases k with ⟨m, hm⟩
    induction m with
    | zero => simpa using hlam0
    | succ k ih =>
      rw [hstep k (by omega), adjointAugmentedMeshCorrection_zero, adjointIIMRollout_succ,
        ih (by omega), adjointIIMStep_def]
  · rintro ⟨rfl, hroll⟩
    refine ⟨by simpa using hroll 0, fun k hk ↦ ?_, rfl⟩
    rw [hroll ⟨k + 1, by omega⟩, hroll ⟨k, by omega⟩, adjointAugmentedMeshCorrection_zero,
      adjointIIMRollout_succ, adjointIIMStep_def]

/-- Forward-node corollary of `adjointAugmentedSystem_unique_of_zero_jump`: for every `n ≤ Nt`,
component `Nt - n` of `lam_vec` equals `adjointIIMAtNode ... n`. -/
theorem adjointAugmentedSystem_unique_atNode_of_zero_jump (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ) (Nt : ℕ)
    (lam_vec : Fin (Nt + 1) → ℝ) (qLam_vec : Fin (N - 1) → ℝ)
    (hsol : adjointAugmentedMatrix (adjointSysA K tFinal Nt) (adjointSysB K tFinal τ N Nt) 0 1 *ᵥ
        Sum.elim lam_vec qLam_vec =
      Sum.elim (adjointSysRhsLam K tFinal τ N T_seq 0 THat g Nt) 0)
    (n : ℕ) (hn : n ≤ Nt) :
    lam_vec ⟨Nt - n, by omega⟩ = adjointIIMAtNode K tFinal τ N T_seq THat g Nt n := by
  have h := ((adjointAugmentedSystem_unique_of_zero_jump K tFinal τ N T_seq THat g Nt
    lam_vec qLam_vec).mp hsol).2 ⟨Nt - n, by omega⟩
  rw [h, adjointIIMAtNode_def]

/-- `adjointSysA K tFinal Nt` is lower unitriangular and therefore has determinant `1`. -/
theorem det_adjointSysA (K tFinal : ℝ) (Nt : ℕ) : (adjointSysA K tFinal Nt).det = 1 :=
  det_stateSysA K tFinal Nt

/-- `det (adjointSysA K tFinal Nt)` is a unit in `ℝ`. -/
theorem isUnit_det_adjointSysA (K tFinal : ℝ) (Nt : ℕ) : IsUnit (adjointSysA K tFinal Nt).det :=
  isUnit_det_stateSysA K tFinal Nt

/-- `adjointSysA K tFinal Nt` is invertible as a matrix over `ℝ` for every `Nt`. -/
theorem isUnit_adjointSysA (K tFinal : ℝ) (Nt : ℕ) : IsUnit (adjointSysA K tFinal Nt) :=
  isUnit_stateSysA K tFinal Nt

end AdjointBlockSystem

/-! ### 3. Concrete Non-Vacuity Witness on `N = 2, Nt = 2` -/

section ConcreteWitness

/-- **Concrete non-vacuity witness on `N = 2, Nt = 2`**: with `tFinal = 1`, `K = 1`, `C = 1`,
`T_s = 0`, `T_0 = 1`, partition `\tau_i = i / 2` (switching point `\alpha_0 = 1 / 2`), control
`v = ![0, 1]`, and `f = g = \hat{T} = 0`, the unique solution of the augmented state block system
is `((1, 1/2, 3/4), 0)`, the unique solution of the augmented adjoint block system is
`((0, -3/8, -7/16), 0)`, and both `stateSysA` and `adjointSysA` have determinant `1`. -/
theorem twoPieceBlockSystemWitness :
    let τ : ℕ → ℝ := fun i ↦ (i : ℝ) / 2
    let v : Fin 2 → ℝ := ![0, 1]
    let T_vec : Fin 3 → ℝ := ![1, 1 / 2, 3 / 4]
    let lam_vec : Fin 3 → ℝ := ![0, -3 / 8, -7 / 16]
    let T_seq : ℕ → ℝ := stateIIMRollout 1 1 0 1 1 τ 2 0 v 2
    (stateAugmentedMatrix (stateSysA 1 1 2) (stateSysB 1 1 τ 2 2) 0 1 *ᵥ Sum.elim T_vec 0 =
        Sum.elim (stateSysRhsT 1 1 0 1 1 τ 2 0 v 2) 0) ∧
    (adjointAugmentedMatrix (adjointSysA 1 1 2) (adjointSysB 1 1 τ 2 2) 0 1 *ᵥ
        Sum.elim lam_vec 0 =
        Sum.elim (adjointSysRhsLam 1 1 τ 2 T_seq 0 0 0 2) 0) ∧
    (stateSysA 1 1 2).det = 1 ∧
    (adjointSysA 1 1 2).det = 1 := by
  dsimp only
  set τ : ℕ → ℝ := fun i ↦ (i : ℝ) / 2
  set v : Fin 2 → ℝ := ![0, 1]
  have hτ_mono : MonotoneOn τ (Set.Iic 2) := fun a _ b _ hab ↦ by
    dsimp [τ]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num)
  have hα0 : switchingPoint τ (0 : Fin (2 - 1)) = 1 / 2 := by norm_num [τ, switchingPoint_def]
  have hdt : meshStep 1 2 = 1 / 2 := by norm_num [meshStep_apply]
  have ht0 : meshNode 1 2 0 = 0 := meshNode_zero 1 2
  have ht1 : meshNode 1 2 1 = 1 / 2 := by have h := meshNode_succ_sub 1 2 0; linarith
  have ht2 : meshNode 1 2 2 = 1 := meshNode_self (by decide)
  have hctrl0 : leftControlAt τ 2 v (meshNode 1 2 0) = 0 := by
    rw [ht0, leftControlAt_def]; simp [τ, v]
  have hctrl1 : leftControlAt τ 2 v (meshNode 1 2 1) = 0 := by
    rw [ht1, leftControlAt_apply_of_mem_Ioc hτ_mono v (by norm_num [τ]) (i := ⟨0, by decide⟩)
      (by dsimp [τ]; constructor <;> norm_num)]
    simp [v]
  have hjump0 : NumericalAnalysis.jumpAt (fun _ : ℝ ↦ (0 : ℝ)) (1 / 2) = 0 :=
    NumericalAnalysis.jumpAt_eq_zero_of_continuousAt continuousAt_const
  have hbjump0 : NumericalAnalysis.backwardJumpAt (fun _ : ℝ ↦ (0 : ℝ)) (1 / 2) = 0 :=
    NumericalAnalysis.backwardJumpAt_eq_zero_of_continuousAt continuousAt_const
  have hsf0 : stateForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 0 = 0 :=
    stateForcingAt_eq_of_continuousAt continuousAt_const
  have hsf1 : stateForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 1 = 0 :=
    stateForcingAt_eq_of_continuousAt continuousAt_const
  have haf0 : adjointForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 0 = 0 :=
    adjointForcingAt_eq_of_continuousAt continuousAt_const
  have haf1 : adjointForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 1 = 0 :=
    adjointForcingAt_eq_of_continuousAt continuousAt_const
  have hsmc0 : stateMeshCorrection 1 1 1 τ 2 0 v 2 0 = 0 := by
    rw [stateMeshCorrection_def, Fin.sum_univ_one, hα0, ht0, ht1]; simp
  have hsmc1 : stateMeshCorrection 1 1 1 τ 2 0 v 2 1 = 1 := by
    rw [stateMeshCorrection_def, Fin.sum_univ_one, hα0, ht1, ht2, hdt]
    change (if 1 / 2 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 then
      stateIIMCorrection 1 1 0 (v 1 - v 0)
        (NumericalAnalysis.jumpAt (fun _ : ℝ ↦ (0 : ℝ)) (1 / 2)) (1 / 2) 1 (1 / 2) else 0) = 1
    rw [hjump0]; simp [v, stateIIMCorrection_def, stateDerivJump_def,
      NumericalAnalysis.iimForwardCorrection_def]
    norm_num
  have hroll0 : stateIIMRollout 1 1 0 1 1 τ 2 0 v 2 0 = 1 := rfl
  have hroll1 : stateIIMRollout 1 1 0 1 1 τ 2 0 v 2 1 = 1 / 2 := by
    rw [stateIIMRollout_succ, stateIIMStep_def, hroll0, hsmc0, hctrl0, hdt]; change
      1 + 1 / 2 * (0 + (-1 * (1 - 0) + 1 * 0 + stateForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 0)) = 1 / 2
    rw [hsf0]; norm_num
  have hroll2 : stateIIMRollout 1 1 0 1 1 τ 2 0 v 2 2 = 3 / 4 := by
    rw [stateIIMRollout_succ, stateIIMStep_def, hroll1, hsmc1, hctrl1, hdt]; change
      1 / 2 + 1 / 2 * (1 + (-1 * (1 / 2 - 0) + 1 * 0 +
        stateForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 1)) = 3 / 4
    rw [hsf1]; norm_num
  have hstate :
      stateAugmentedMatrix (stateSysA 1 1 2) (stateSysB 1 1 τ 2 2) 0 1 *ᵥ
          Sum.elim (![1, 1 / 2, 3 / 4] : Fin 3 → ℝ) 0 =
        Sum.elim (stateSysRhsT 1 1 0 1 1 τ 2 0 v 2) 0 := by
    rw [stateAugmentedSystem_unique_of_zero_jump]; refine ⟨rfl, fun k ↦ ?_⟩
    fin_cases k
    · exact hroll0.symm
    · exact hroll1.symm
    · exact hroll2.symm
  have hamc2 : adjointMeshCorrection 1 1 τ 2 0 2 2 = 0 := by
    rw [adjointMeshCorrection_def, Fin.sum_univ_one, hα0, ht1, ht2]; simp
  have hamc1 : adjointMeshCorrection 1 1 τ 2 0 2 1 = 0 := by
    rw [adjointMeshCorrection_def, Fin.sum_univ_one, hα0, ht0, ht1, hdt]
    change (if 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 / 2 then
      adjointIIMCorrection 1 0 0
        (NumericalAnalysis.backwardJumpAt (fun _ : ℝ ↦ (0 : ℝ)) (1 / 2)) (1 / 2) 0 (1 / 2)
      else 0) = 0
    rw [hbjump0]; simp [adjointIIMCorrection_def, adjointDerivBackJump_def,
      NumericalAnalysis.iimBackwardCorrection_def]
  have haroll0 :
      adjointIIMRollout 1 1 τ 2 (stateIIMRollout 1 1 0 1 1 τ 2 0 v 2) 0 0 2 0 = 0 := rfl
  have haroll1 :
      adjointIIMRollout 1 1 τ 2 (stateIIMRollout 1 1 0 1 1 τ 2 0 v 2) 0 0 2 1 = -3 / 8 := by
    rw [adjointIIMRollout_succ, adjointIIMStep_def, haroll0, Nat.sub_zero, hamc2, hroll2, hdt]
    change 0 + 1 / 2 * (0 + (-1 * 0 - (3 / 4 - 0) +
      adjointForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 0)) = -3 / 8
    rw [haf0]; norm_num
  have haroll2 :
      adjointIIMRollout 1 1 τ 2 (stateIIMRollout 1 1 0 1 1 τ 2 0 v 2) 0 0 2 2 = -7 / 16 := by
    rw [adjointIIMRollout_succ, adjointIIMStep_def, haroll1, show 2 - 1 = 1 from rfl,
      hamc1, hroll1, hdt]
    change -3 / 8 + 1 / 2 * (0 + (-1 * (-3 / 8) - (1 / 2 - 0) +
      adjointForcingAt (fun _ : ℝ ↦ (0 : ℝ)) 1 2 1)) = -7 / 16
    rw [haf1]; norm_num
  have hadj :
      adjointAugmentedMatrix (adjointSysA 1 1 2) (adjointSysB 1 1 τ 2 2) 0 1 *ᵥ
          Sum.elim (![0, -3 / 8, -7 / 16] : Fin 3 → ℝ) 0 =
        Sum.elim (adjointSysRhsLam 1 1 τ 2
          (stateIIMRollout 1 1 0 1 1 τ 2 0 v 2) 0 0 0 2) 0 := by
    rw [adjointAugmentedSystem_unique_of_zero_jump]; refine ⟨rfl, fun k ↦ ?_⟩
    fin_cases k
    · exact haroll0.symm
    · exact haroll1.symm
    · exact haroll2.symm
  exact ⟨hstate, hadj, det_stateSysA 1 1 2, det_adjointSysA 1 1 2⟩

end ConcreteWitness

end Papers.arxiv_2104_08649
