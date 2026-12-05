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

public import PaperLib.NumericalAnalysis.TimeIntegration.NonautonomousOneStep
public import Papers.arxiv_2104_08649.ModelProblem

/-!
# Immersed Interface Finite-Difference Schemes for State and Adjoint ODEs

Formalization of the augmented Immersed Interface Method (IIM) finite-difference schemes for the
bang-bang optimal control state and adjoint ODEs, Proposition 1 ($\mathcal{O}(\Delta t)$ local
truncation error and
consistency), Gautschi stability, and first-order global convergence (Section 5), together with
counterexample witnesses for two printed-formula errata in `arXiv:2104.08649v1`.

## Main declarations

- **Mesh, switching points & irregular predicates**: `switchingPoint`,
  `meshStep`, `meshNode`, `IsStateIrregular`,
  `IsAdjointIrregular`, `switchingPoint_unique_in_step`.
- **Jump conditions, corrections & schemes**: `stateDerivJump`,
  `stateIIMCorrection`, `printedStateIIMCorrection`,
  `adjointDerivBackJump`, `adjointIIMCorrection`,
  `leftControlAt`, `stateForcingAt`,
  `adjointForcingAt`, `stateMeshCorrection`,
  `stateIIMStep`, `stateIIMRollout`,
  `adjointMeshCorrection`, `adjointIIMStep`,
  `adjointIIMRollout`, `adjointIIMAtNode`.
- **Local truncation error & consistency (Proposition 1)**: `stateLocalDefect`,
  `abs_stateLocalDefect_le_of_exactState`,
  `abs_stateIIM_irregular_defect_le_of_jump`,
  `adjointLocalDefect`, `abs_adjointLocalDefect_le_of_exactAdjoint`.
- **Gautschi stability & global $\mathcal{O}(\Delta t)$ convergence**:
  `stateIIMRollout_stable`, `abs_stateIIMRollout_sub_exactState_le`,
  `adjointIIMRollout_stable`,
  `abs_adjointIIMAtNode_sub_exactAdjoint_le`.
- **Errata witnesses**: `erratum1_printed_stateIIM_defect_ge`,
  `erratum2_printed_adjoint_regular_defect_witness`,
  `erratum2_printed_adjoint_weights_mismatch`.

## Source correspondence

`paper.tex`, Sections 3–5:
- Section 3: `switchingPoint`, `meshStep`, `meshNode`,
  `IsStateIrregular`, `stateDerivJump`, `stateIIMCorrection`, `printedStateIIMCorrection`,
  `stateMeshCorrection`, `stateIIMStep`, `stateIIMRollout`.
- Section 4: `IsAdjointIrregular`, `adjointDerivBackJump`,
  `adjointIIMCorrection`, `adjointMeshCorrection`, `adjointIIMStep`, `adjointIIMRollout`,
  `adjointIIMAtNode`.
- Section 5 (Proposition 1, stability, convergence): `stateLocalDefect`,
  `abs_stateLocalDefect_le_of_exactState`, `abs_stateIIM_irregular_defect_le_of_jump`,
  `adjointLocalDefect`, `abs_adjointLocalDefect_le_of_exactAdjoint`, `stateIIMRollout_stable`,
  `abs_stateIIMRollout_sub_exactState_le`, `adjointIIMRollout_stable`,
  `abs_adjointIIMAtNode_sub_exactAdjoint_le`.

## Formalization Notes

- **Erratum 1 (printed Eq. 161)**: Section 3 writes `(t_n - \alpha_i)` in the state correction
  `\bar{C}^n` (`printedStateIIMCorrection`), whereas Eq. 145 expands `t_{n+1}` from the right of
  `\alpha_i` and requires `(t_{n+1} - \alpha_i)` (`stateIIMCorrection`); proved non-convergent by
  `erratum1_printed_stateIIM_defect_ge`.
- **Erratum 2 (Section 4 adjoint signs)**: Section 4 prints `(λ^n - λ^{n-1})/Δt = -K λ^n -
  (T^n - \hat{T}^n) + g^n` (missing the overall minus sign from `-\mathrm{d}\lambda/\mathrm{d}t`)
  and `c₁^{n,λ}(t_n - α_i) + c₂^{n,λ}(t_{n-1} - α_i) = 1` (requiring `-1`); witnessed by
  `erratum2_printed_adjoint_regular_defect_witness` and `erratum2_printed_adjoint_weights_mismatch`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_08649

/-! ### 1. Mesh, Switching Points, and Irregular Grid Predicates -/

section MeshAndIrregularity

/-- The `i`-th interior bang-bang switching point `\alpha_i = \tau_{i+1}` (`i : Fin (N - 1)`). -/
noncomputable def switchingPoint (τ : ℕ → ℝ) {N : ℕ} (i : Fin (N - 1)) : ℝ := τ (i.1 + 1)
/-- Definitional unfolding of `switchingPoint`. -/
theorem switchingPoint_def (τ : ℕ → ℝ) {N : ℕ} (i : Fin (N - 1)) :
    switchingPoint τ i = τ (i.1 + 1) := rfl

/-- Uniform finite-difference time step `\Delta t = tFinal / Nt` on `[0, tFinal]`. -/
noncomputable def meshStep (tFinal : ℝ) (Nt : ℕ) : ℝ := Dynamics.timeGridStep 0 tFinal Nt
/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def (tFinal : ℝ) (Nt : ℕ) :
    meshStep tFinal Nt = Dynamics.timeGridStep 0 tFinal Nt := rfl
/-- Evaluation formula `meshStep tFinal Nt = tFinal / Nt`. -/
@[simp, grind =] theorem meshStep_apply (tFinal : ℝ) (Nt : ℕ) :
    meshStep tFinal Nt = tFinal / (Nt : ℝ) := by
  rw [meshStep_def, Dynamics.timeGridStep_apply, sub_zero]
/-- When `0 < tFinal` and `0 < Nt`, `0 < meshStep tFinal Nt`. -/
theorem meshStep_pos {tFinal : ℝ} {Nt : ℕ} (ht : 0 < tFinal) (hNt : 0 < Nt) :
    0 < meshStep tFinal Nt := Dynamics.timeGridStep_pos ht hNt
/-- When `0 ≤ tFinal`, `0 ≤ meshStep tFinal Nt`. -/
theorem meshStep_nonneg {tFinal : ℝ} (ht : 0 ≤ tFinal) (Nt : ℕ) :
    0 ≤ meshStep tFinal Nt := Dynamics.timeGridStep_nonneg ht Nt

/-- Uniform finite-difference mesh node `t_n = n * (tFinal / Nt)` on `[0, tFinal]`. -/
noncomputable def meshNode (tFinal : ℝ) (Nt n : ℕ) : ℝ := Dynamics.timeGridNode 0 tFinal Nt n
/-- Definitional unfolding of `meshNode`. -/
theorem meshNode_def (tFinal : ℝ) (Nt n : ℕ) :
    meshNode tFinal Nt n = Dynamics.timeGridNode 0 tFinal Nt n := rfl
/-- At `n = 0`, `meshNode tFinal Nt 0 = 0`. -/
@[simp, grind =] theorem meshNode_zero (tFinal : ℝ) (Nt : ℕ) : meshNode tFinal Nt 0 = 0 :=
  Dynamics.timeGridNode_zero 0 tFinal Nt
/-- For `Nt ≠ 0`, `meshNode tFinal Nt Nt = tFinal`. -/
theorem meshNode_self {tFinal : ℝ} {Nt : ℕ} (hNt : Nt ≠ 0) : meshNode tFinal Nt Nt = tFinal :=
  Dynamics.timeGridNode_eq_right 0 tFinal hNt
/-- Consecutive mesh nodes differ by `meshStep tFinal Nt`. -/
theorem meshNode_succ_sub (tFinal : ℝ) (Nt n : ℕ) :
    meshNode tFinal Nt (n + 1) - meshNode tFinal Nt n = meshStep tFinal Nt :=
  Dynamics.timeGridNode_succ_sub 0 tFinal Nt n
/-- When `0 ≤ tFinal` and `n ≤ Nt`, `meshNode tFinal Nt n ∈ Set.Icc 0 tFinal`. -/
theorem meshNode_mem_Icc {tFinal : ℝ} (ht : 0 ≤ tFinal) {Nt n : ℕ} (hn : n ≤ Nt) :
    meshNode tFinal Nt n ∈ Set.Icc 0 tFinal := Dynamics.timeGridNode_mem_Icc ht hn
/-- When `0 < tFinal` and `0 < Nt`, `meshNode tFinal Nt` is strictly increasing. -/
theorem strictMono_meshNode {tFinal : ℝ} {Nt : ℕ} (ht : 0 < tFinal) (hNt : 0 < Nt) :
    StrictMono (meshNode tFinal Nt) := Dynamics.strictMono_timeGridNode ht hNt
/-- When `0 ≤ tFinal`, `meshNode tFinal Nt` is monotone. -/
theorem monotone_meshNode {tFinal : ℝ} (ht : 0 ≤ tFinal) (Nt : ℕ) :
    Monotone (meshNode tFinal Nt) := Dynamics.monotone_timeGridNode ht Nt

/-- Grid point `t_n` is irregular for the forward state scheme if some switching point
`\tau_{i+1}` satisfies `t_n ≤ \tau_{i+1} ≤ t_{n+1}`. -/
def IsStateIrregular (τ : ℕ → ℝ) (N : ℕ) (tFinal : ℝ) (Nt n : ℕ) : Prop :=
  ∃ i : Fin (N - 1), meshNode tFinal Nt n ≤ τ (i.1 + 1) ∧ τ (i.1 + 1) ≤ meshNode tFinal Nt (n + 1)
/-- Definitional unfolding of `IsStateIrregular`. -/
theorem isStateIrregular_def (τ : ℕ → ℝ) (N : ℕ) (tFinal : ℝ) (Nt n : ℕ) :
    IsStateIrregular τ N tFinal Nt n = (∃ i : Fin (N - 1),
      meshNode tFinal Nt n ≤ τ (i.1 + 1) ∧ τ (i.1 + 1) ≤ meshNode tFinal Nt (n + 1)) := rfl
/-- Characterization of `IsStateIrregular`. -/
@[simp, grind =] theorem isStateIrregular_iff (τ : ℕ → ℝ) (N : ℕ) (tFinal : ℝ) (Nt n : ℕ) :
    IsStateIrregular τ N tFinal Nt n ↔ ∃ i : Fin (N - 1),
      meshNode tFinal Nt n ≤ τ (i.1 + 1) ∧ τ (i.1 + 1) ≤ meshNode tFinal Nt (n + 1) := Iff.rfl

/-- Grid point `t_n` is irregular for the backward adjoint scheme if some switching point
`\tau_{i+1}` satisfies `t_{n-1} ≤ \tau_{i+1} ≤ t_n`. -/
def IsAdjointIrregular (τ : ℕ → ℝ) (N : ℕ) (tFinal : ℝ) (Nt n : ℕ) : Prop :=
  ∃ i : Fin (N - 1),
    meshNode tFinal Nt (n - 1) ≤ τ (i.1 + 1) ∧ τ (i.1 + 1) ≤ meshNode tFinal Nt n
/-- Definitional unfolding of `IsAdjointIrregular`. -/
theorem isAdjointIrregular_def (τ : ℕ → ℝ) (N : ℕ) (tFinal : ℝ) (Nt n : ℕ) :
    IsAdjointIrregular τ N tFinal Nt n = (∃ i : Fin (N - 1),
      meshNode tFinal Nt (n - 1) ≤ τ (i.1 + 1) ∧ τ (i.1 + 1) ≤ meshNode tFinal Nt n) := rfl
/-- Characterization of `IsAdjointIrregular`. -/
@[simp, grind =] theorem isAdjointIrregular_iff (τ : ℕ → ℝ) (N : ℕ) (tFinal : ℝ) (Nt n : ℕ) :
    IsAdjointIrregular τ N tFinal Nt n ↔ ∃ i : Fin (N - 1),
      meshNode tFinal Nt (n - 1) ≤ τ (i.1 + 1) ∧ τ (i.1 + 1) ≤ meshNode tFinal Nt n := Iff.rfl

/-- **Uniqueness of switching points per resolved time step**: when `τ` is monotone on `Iic N` and
every subinterval `τ (i + 1) - τ i` is at least `meshStep tFinal Nt`, at most one switching point
lies in `[t_n, t_{n+1})` and at most one lies in `(t_{n-1}, t_n]`. -/
theorem switchingPoint_unique_in_step {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ} {Nt : ℕ}
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hres : ∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) (n : ℕ) :
    (∀ i j : Fin (N - 1),
      (meshNode tFinal Nt n ≤ switchingPoint τ i ∧
        switchingPoint τ i < meshNode tFinal Nt (n + 1)) →
      (meshNode tFinal Nt n ≤ switchingPoint τ j ∧
        switchingPoint τ j < meshNode tFinal Nt (n + 1)) → i = j) ∧
    (∀ i j : Fin (N - 1),
      (meshNode tFinal Nt (n - 1) < switchingPoint τ i ∧
        switchingPoint τ i ≤ meshNode tFinal Nt n) →
      (meshNode tFinal Nt (n - 1) < switchingPoint τ j ∧
        switchingPoint τ j ≤ meshNode tFinal Nt n) → i = j) := by
  have hdiff_ge : ∀ a b : Fin (N - 1), a < b →
      meshStep tFinal Nt ≤ switchingPoint τ b - switchingPoint τ a := fun a b hab ↦ by
    have hstep := hres ⟨b.1, by omega⟩
    have hmono := hτ_mono (show a.1 + 1 ∈ Set.Iic N by simp; omega)
      (show b.1 ∈ Set.Iic N by simp; omega) (Nat.succ_le_of_lt hab)
    simp only [switchingPoint_def]; linarith
  have hstep_n := meshNode_succ_sub tFinal Nt n
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · by_contra hne; rcases lt_or_gt_of_ne hne with hij | hji
    · linarith [hdiff_ge i j hij, hstep_n]
    · linarith [hdiff_ge j i hji, hstep_n]
  · rcases eq_or_ne n 0 with rfl | hn
    · linarith [hi.1, hi.2]
    · have hprev : meshNode tFinal Nt n - meshNode tFinal Nt (n - 1) = meshStep tFinal Nt := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] using meshNode_succ_sub tFinal Nt (n - 1)
      by_contra hne; rcases lt_or_gt_of_ne hne with hij | hji
      · linarith [hdiff_ge i j hij, hprev]
      · linarith [hdiff_ge j i hji, hprev]

end MeshAndIrregularity

/-! ### 2. Jump Conditions, IIM Corrections, and Finite-Difference Schemes -/

section CorrectionsAndSchemes

/-- State derivative jump `[dT / dt]_\alpha = -K q + C [w]_\alpha + [f]_\alpha`. -/
noncomputable def stateDerivJump (K C q wJump fJump : ℝ) : ℝ := -K * q + C * wJump + fJump
/-- Definitional unfolding of `stateDerivJump`. -/
theorem stateDerivJump_def (K C q wJump fJump : ℝ) :
    stateDerivJump K C q wJump fJump = -K * q + C * wJump + fJump := rfl

/-- Repaired forward IIM state correction `\bar{C}^n` using `(t_{n+1} - \alpha)`. -/
noncomputable def stateIIMCorrection (K C q wJump fJump α tNext dt : ℝ) : ℝ :=
  NumericalAnalysis.iimForwardCorrection α q (stateDerivJump K C q wJump fJump) tNext dt
/-- Definitional unfolding of `stateIIMCorrection`. -/
theorem stateIIMCorrection_def (K C q wJump fJump α tNext dt : ℝ) :
    stateIIMCorrection K C q wJump fJump α tNext dt =
      NumericalAnalysis.iimForwardCorrection α q (stateDerivJump K C q wJump fJump) tNext dt := rfl

/-- Printed Eq. 161 forward state correction `\bar{C}^n` using `(t_n - \alpha)`. -/
noncomputable def printedStateIIMCorrection (K C q wJump fJump α tn dt : ℝ) : ℝ :=
  NumericalAnalysis.iimForwardCorrection α q (stateDerivJump K C q wJump fJump) tn dt
/-- Definitional unfolding of `printedStateIIMCorrection`. -/
theorem printedStateIIMCorrection_def (K C q wJump fJump α tn dt : ℝ) :
    printedStateIIMCorrection K C q wJump fJump α tn dt =
      NumericalAnalysis.iimForwardCorrection α q (stateDerivJump K C q wJump fJump) tn dt := rfl

/-- Backward adjoint derivative jump `[d\lambda / dt]_\alpha^{\leftarrow} =
K q^\lambda - q - [g]_\alpha^{\leftarrow}`. -/
noncomputable def adjointDerivBackJump (K qLam qT gBackJump : ℝ) : ℝ := K * qLam - qT - gBackJump
/-- Definitional unfolding of `adjointDerivBackJump`. -/
theorem adjointDerivBackJump_def (K qLam qT gBackJump : ℝ) :
    adjointDerivBackJump K qLam qT gBackJump = K * qLam - qT - gBackJump := rfl

/-- Backward IIM adjoint correction `\bar{C}^{n,\lambda}` using `(t_{n-1} - \alpha)`. -/
noncomputable def adjointIIMCorrection (K qLam qT gBackJump α tPrev dt : ℝ) : ℝ :=
  NumericalAnalysis.iimBackwardCorrection α qLam (adjointDerivBackJump K qLam qT gBackJump) tPrev dt
/-- Definitional unfolding of `adjointIIMCorrection`. -/
theorem adjointIIMCorrection_def (K qLam qT gBackJump α tPrev dt : ℝ) :
    adjointIIMCorrection K qLam qT gBackJump α tPrev dt =
      NumericalAnalysis.iimBackwardCorrection α qLam
        (adjointDerivBackJump K qLam qT gBackJump) tPrev dt := rfl

/-- Left-continuous bang-bang control evaluation matching `bangControl` on open pieces
`(\tau_i, \tau_{i+1})`, evaluating to `v_i` on `(\tau_i, \tau_{i+1}]` and `v_0` at `t = \tau_0`. -/
noncomputable def leftControlAt (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (t : ℝ) : ℝ :=
  if t = τ 0 then (if hN : 0 < N then v ⟨0, hN⟩ else 0)
  else ∑ i : Fin N, if τ i.1 < t ∧ t ≤ τ (i.1 + 1) then v i else 0
/-- Definitional unfolding of `leftControlAt`. -/
theorem leftControlAt_def (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (t : ℝ) :
    leftControlAt τ N v t = if t = τ 0 then (if hN : 0 < N then v ⟨0, hN⟩ else 0)
      else ∑ i : Fin N, if τ i.1 < t ∧ t ≤ τ (i.1 + 1) then v i else 0 := rfl

/-- At `t = \tau_0` (`0 < N`), `leftControlAt` evaluates to `v 0`. -/
@[simp, grind =] theorem leftControlAt_zero (τ : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    leftControlAt τ N v (τ 0) = v ⟨0, hN⟩ := by simp [leftControlAt_def, hN]

/-- On `(\tau_i, \tau_{i+1}]` of a monotone partition with `\tau_0 < t`, `leftControlAt` evaluates
to `v i`. -/
theorem leftControlAt_apply_of_mem_Ioc {τ : ℕ → ℝ} {N : ℕ} (hτ : MonotoneOn τ (Set.Iic N))
    (v : Fin N → ℝ) {i : Fin N} {t : ℝ} (ht0 : τ 0 < t)
    (ht : t ∈ Set.Ioc (τ i.1) (τ (i.1 + 1))) : leftControlAt τ N v t = v i := by
  rw [leftControlAt_def]; simp only [ht0.ne', ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp [ht.1, ht.2]
  · intro j _ hji; refine ite_eq_right fun hm ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hij | hij
    · linarith [hτ (by simp [Nat.succ_le_of_lt j.isLt]) (by simp [i.isLt.le])
        (Nat.succ_le_of_lt hij), ht.1, hm.2]
    · linarith [hτ (by simp [Nat.succ_le_of_lt i.isLt]) (by simp [j.isLt.le])
        (Nat.succ_le_of_lt hij), ht.2, hm.1]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Off partition nodes `{\tau_j | j ≤ N}`, `leftControlAt` agrees with `bangControl`. -/
theorem leftControlAt_eq_bangControl (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) {t : ℝ}
    (ht : ∀ j ≤ N, τ j ≠ t) : leftControlAt τ N v t = bangControl τ N v t := by
  rw [leftControlAt_def, bangControl_def]; simp only [(ht 0 (Nat.zero_le N)).symm, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : t ≠ τ (i.1 + 1) := (ht (i.1 + 1) (Nat.succ_le_of_lt i.isLt)).symm
  simp only [le_iff_lt_or_eq, hne, or_false]

/-- One-sided state forcing evaluation at mesh node `t_n`: right limit at `n = 0`, left limit at
`n > 0`. -/
noncomputable def stateForcingAt (f : ℝ → ℝ) (tFinal : ℝ) (Nt n : ℕ) : ℝ :=
  if n = 0 then NumericalAnalysis.rightLimitAt f (meshNode tFinal Nt 0)
  else NumericalAnalysis.leftLimitAt f (meshNode tFinal Nt n)
/-- Definitional unfolding of `stateForcingAt`. -/
theorem stateForcingAt_def (f : ℝ → ℝ) (tFinal : ℝ) (Nt n : ℕ) :
    stateForcingAt f tFinal Nt n =
      if n = 0 then NumericalAnalysis.rightLimitAt f (meshNode tFinal Nt 0)
      else NumericalAnalysis.leftLimitAt f (meshNode tFinal Nt n) := rfl

/-- When `f` is continuous at `meshNode tFinal Nt n`, `stateForcingAt` equals
`f (meshNode tFinal Nt n)`. -/
theorem stateForcingAt_eq_of_continuousAt {f : ℝ → ℝ} {tFinal : ℝ} {Nt n : ℕ}
    (hf : ContinuousAt f (meshNode tFinal Nt n)) :
    stateForcingAt f tFinal Nt n = f (meshNode tFinal Nt n) := by
  by_cases hn : n = 0
  · subst hn; simp only [stateForcingAt_def, ↓reduceIte]
    exact NumericalAnalysis.rightLimitAt_of_continuousAt hf
  · simp only [stateForcingAt_def, hn, ↓reduceIte]
    exact NumericalAnalysis.leftLimitAt_of_continuousAt hf

/-- One-sided adjoint source evaluation at backward step `k`: left limit at `t_{Nt}` (`k = 0`),
right limit at `t_{Nt - k}` (`k > 0`). -/
noncomputable def adjointForcingAt (g : ℝ → ℝ) (tFinal : ℝ) (Nt k : ℕ) : ℝ :=
  if k = 0 then NumericalAnalysis.leftLimitAt g (meshNode tFinal Nt Nt)
  else NumericalAnalysis.rightLimitAt g (meshNode tFinal Nt (Nt - k))
/-- Definitional unfolding of `adjointForcingAt`. -/
theorem adjointForcingAt_def (g : ℝ → ℝ) (tFinal : ℝ) (Nt k : ℕ) :
    adjointForcingAt g tFinal Nt k =
      if k = 0 then NumericalAnalysis.leftLimitAt g (meshNode tFinal Nt Nt)
      else NumericalAnalysis.rightLimitAt g (meshNode tFinal Nt (Nt - k)) := rfl

/-- When `g` is continuous at `meshNode tFinal Nt (Nt - k)`, `adjointForcingAt` equals
`g (meshNode tFinal Nt (Nt - k))`. -/
theorem adjointForcingAt_eq_of_continuousAt {g : ℝ → ℝ} {tFinal : ℝ} {Nt k : ℕ}
    (hg : ContinuousAt g (meshNode tFinal Nt (Nt - k))) :
    adjointForcingAt g tFinal Nt k = g (meshNode tFinal Nt (Nt - k)) := by
  by_cases hk : k = 0
  · subst hk; simp only [adjointForcingAt_def, ↓reduceIte]; rw [Nat.sub_zero] at hg
    exact NumericalAnalysis.leftLimitAt_of_continuousAt hg
  · simp only [adjointForcingAt_def, hk, ↓reduceIte]
    exact NumericalAnalysis.rightLimitAt_of_continuousAt hg

/-- Total forward IIM state correction on `[t_n, t_{n+1})`, summing over switching points
`\alpha_i = \tau_{i+1} \in [t_n, t_{n+1})`. -/
noncomputable def stateMeshCorrection (K C tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (Nt n : ℕ) : ℝ :=
  ∑ i : Fin (N - 1),
    if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
        switchingPoint τ i < meshNode tFinal Nt (n + 1) then
      stateIIMCorrection K C 0 (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩)
        (NumericalAnalysis.jumpAt f (switchingPoint τ i)) (switchingPoint τ i)
        (meshNode tFinal Nt (n + 1)) (meshStep tFinal Nt)
    else 0
/-- Definitional unfolding of `stateMeshCorrection`. -/
theorem stateMeshCorrection_def (K C tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (Nt n : ℕ) : stateMeshCorrection K C tFinal τ N f v Nt n =
      ∑ i : Fin (N - 1), if meshNode tFinal Nt n ≤ switchingPoint τ i ∧
          switchingPoint τ i < meshNode tFinal Nt (n + 1) then
        stateIIMCorrection K C 0 (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩)
          (NumericalAnalysis.jumpAt f (switchingPoint τ i)) (switchingPoint τ i)
          (meshNode tFinal Nt (n + 1)) (meshStep tFinal Nt) else 0 := rfl

/-- Forward IIM Euler step map advancing `T^n` to `T^{n+1}`. -/
noncomputable def stateIIMStep (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (Nt n : ℕ) (T : ℝ) : ℝ :=
  NumericalAnalysis.nonautonomousEulerStep
    (fun m y ↦ stateMeshCorrection K C tFinal τ N f v Nt m +
      (-K * (y - Ts) + C * leftControlAt τ N v (meshNode tFinal Nt m) +
        stateForcingAt f tFinal Nt m)) n (meshStep tFinal Nt) T
/-- Definitional unfolding of `stateIIMStep`. -/
theorem stateIIMStep_def (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (Nt n : ℕ) (T : ℝ) : stateIIMStep K C Ts tFinal τ N f v Nt n T =
      T + meshStep tFinal Nt * (stateMeshCorrection K C tFinal τ N f v Nt n +
        (-K * (T - Ts) + C * leftControlAt τ N v (meshNode tFinal Nt n) +
          stateForcingAt f tFinal Nt n)) := rfl

/-- Forward IIM state rollout `T^0 = T_0`, `T^{n+1} = stateIIMStep ... n (T^n)`. -/
noncomputable def stateIIMRollout (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (Nt : ℕ) : ℕ → ℝ :=
  NumericalAnalysis.nonautonomousRollout
    (fun n _ T ↦ stateIIMStep K C Ts tFinal τ N f v Nt n T) (meshStep tFinal Nt) T0
/-- Definitional unfolding of `stateIIMRollout`. -/
theorem stateIIMRollout_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (Nt : ℕ) : stateIIMRollout K C Ts T0 tFinal τ N f v Nt =
      NumericalAnalysis.nonautonomousRollout
        (fun n _ T ↦ stateIIMStep K C Ts tFinal τ N f v Nt n T) (meshStep tFinal Nt) T0 := rfl
/-- Initial value `stateIIMRollout ... 0 = T0`. -/
@[simp, grind =] theorem stateIIMRollout_zero (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt : ℕ) :
    stateIIMRollout K C Ts T0 tFinal τ N f v Nt 0 = T0 := rfl
/-- Recursive step `stateIIMRollout ... (n + 1)`. -/
@[simp, grind =] theorem stateIIMRollout_succ (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (Nt n : ℕ) :
    stateIIMRollout K C Ts T0 tFinal τ N f v Nt (n + 1) =
      stateIIMStep K C Ts tFinal τ N f v Nt n (stateIIMRollout K C Ts T0 tFinal τ N f v Nt n) := rfl

/-- Total backward IIM adjoint correction on `(t_{n-1}, t_n]`, summing over switching points
`\alpha_i = \tau_{i+1} \in (t_{n-1}, t_n]`. -/
noncomputable def adjointMeshCorrection (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (g : ℝ → ℝ)
    (Nt n : ℕ) : ℝ :=
  ∑ i : Fin (N - 1),
    if meshNode tFinal Nt (n - 1) < switchingPoint τ i ∧
        switchingPoint τ i ≤ meshNode tFinal Nt n then
      adjointIIMCorrection K 0 0 (NumericalAnalysis.backwardJumpAt g (switchingPoint τ i))
        (switchingPoint τ i) (meshNode tFinal Nt (n - 1)) (meshStep tFinal Nt)
    else 0
/-- Definitional unfolding of `adjointMeshCorrection`. -/
theorem adjointMeshCorrection_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (g : ℝ → ℝ) (Nt n : ℕ) :
    adjointMeshCorrection K tFinal τ N g Nt n = ∑ i : Fin (N - 1),
      if meshNode tFinal Nt (n - 1) < switchingPoint τ i ∧
          switchingPoint τ i ≤ meshNode tFinal Nt n then
        adjointIIMCorrection K 0 0 (NumericalAnalysis.backwardJumpAt g (switchingPoint τ i))
          (switchingPoint τ i) (meshNode tFinal Nt (n - 1)) (meshStep tFinal Nt) else 0 := rfl

/-- Repaired backward IIM adjoint step map advancing `\lambda^{Nt - k}` to `\lambda^{Nt - k - 1}`.
-/
noncomputable def adjointIIMStep (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ)
    (THat g : ℝ → ℝ) (Nt k : ℕ) (lam : ℝ) : ℝ :=
  NumericalAnalysis.nonautonomousEulerStep
    (fun j y ↦ adjointMeshCorrection K tFinal τ N g Nt (Nt - j) +
      (-K * y - (T_seq (Nt - j) - THat (meshNode tFinal Nt (Nt - j))) +
        adjointForcingAt g tFinal Nt j)) k (meshStep tFinal Nt) lam
/-- Definitional unfolding of `adjointIIMStep`. -/
theorem adjointIIMStep_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ)
    (Nt k : ℕ) (lam : ℝ) : adjointIIMStep K tFinal τ N T_seq THat g Nt k lam =
      lam + meshStep tFinal Nt * (adjointMeshCorrection K tFinal τ N g Nt (Nt - k) +
        (-K * lam - (T_seq (Nt - k) - THat (meshNode tFinal Nt (Nt - k))) +
          adjointForcingAt g tFinal Nt k)) := rfl

/-- Backward IIM adjoint rollout starting at `\lambda^{Nt} = 0` (`k = 0`) and stepping backwards
via `k = 0 .. Nt - 1` so index `k` approximates `\lambda(t_{Nt - k})`. -/
noncomputable def adjointIIMRollout (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ)
    (THat g : ℝ → ℝ) (Nt : ℕ) : ℕ → ℝ :=
  NumericalAnalysis.nonautonomousRollout
    (fun k _ lam ↦ adjointIIMStep K tFinal τ N T_seq THat g Nt k lam) (meshStep tFinal Nt) 0
/-- Definitional unfolding of `adjointIIMRollout`. -/
theorem adjointIIMRollout_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ)
    (Nt : ℕ) : adjointIIMRollout K tFinal τ N T_seq THat g Nt =
      NumericalAnalysis.nonautonomousRollout
        (fun k _ lam ↦ adjointIIMStep K tFinal τ N T_seq THat g Nt k lam)
        (meshStep tFinal Nt) 0 := rfl
/-- Terminal value `adjointIIMRollout ... 0 = 0`. -/
@[simp, grind =] theorem adjointIIMRollout_zero (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ)
    (THat g : ℝ → ℝ) (Nt : ℕ) : adjointIIMRollout K tFinal τ N T_seq THat g Nt 0 = 0 := rfl
/-- Recursive backward step `adjointIIMRollout ... (k + 1)`. -/
@[simp, grind =] theorem adjointIIMRollout_succ (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ)
    (THat g : ℝ → ℝ) (Nt k : ℕ) :
    adjointIIMRollout K tFinal τ N T_seq THat g Nt (k + 1) =
      adjointIIMStep K tFinal τ N T_seq THat g Nt k
        (adjointIIMRollout K tFinal τ N T_seq THat g Nt k) := rfl

/-- Forward-indexed numerical adjoint value `\lambda^n := adjointIIMRollout ... (Nt - n)` at
mesh node `t_n`. -/
noncomputable def adjointIIMAtNode (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ)
    (THat g : ℝ → ℝ) (Nt n : ℕ) : ℝ := adjointIIMRollout K tFinal τ N T_seq THat g Nt (Nt - n)
/-- Definitional unfolding of `adjointIIMAtNode`. -/
theorem adjointIIMAtNode_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ)
    (Nt n : ℕ) : adjointIIMAtNode K tFinal τ N T_seq THat g Nt n =
      adjointIIMRollout K tFinal τ N T_seq THat g Nt (Nt - n) := rfl

end CorrectionsAndSchemes

/-! ### 3. Local Truncation Error and Consistency (Proposition 1) -/

section LocalTruncationError

/-- Local truncation defect of the repaired forward IIM state scheme at step `n < Nt`. -/
noncomputable def stateLocalDefect (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (T : ℝ → ℝ) (Nt n : ℕ) : ℝ :=
  (T (meshNode tFinal Nt (n + 1)) - T (meshNode tFinal Nt n)) / meshStep tFinal Nt -
    stateMeshCorrection K C tFinal τ N f v Nt n -
    (-K * (T (meshNode tFinal Nt n) - Ts) +
      C * leftControlAt τ N v (meshNode tFinal Nt n) + stateForcingAt f tFinal Nt n)
/-- Definitional unfolding of `stateLocalDefect`. -/
theorem stateLocalDefect_def (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (v : Fin N → ℝ) (T : ℝ → ℝ) (Nt n : ℕ) : stateLocalDefect K C Ts tFinal τ N f v T Nt n =
      (T (meshNode tFinal Nt (n + 1)) - T (meshNode tFinal Nt n)) / meshStep tFinal Nt -
        stateMeshCorrection K C tFinal τ N f v Nt n -
        (-K * (T (meshNode tFinal Nt n) - Ts) +
          C * leftControlAt τ N v (meshNode tFinal Nt n) + stateForcingAt f tFinal Nt n) := rfl

/-- Local truncation defect of the repaired backward IIM adjoint scheme at step `k < Nt`
(advancing from `t_{Nt - k}` to `t_{Nt - k - 1}`). -/
noncomputable def adjointLocalDefect (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T THat g : ℝ → ℝ)
    (Nt k : ℕ) : ℝ :=
  let lam := exactAdjoint K tFinal T THat g
  (-((lam (meshNode tFinal Nt (Nt - k)) - lam (meshNode tFinal Nt (Nt - k - 1))) /
      meshStep tFinal Nt) - adjointMeshCorrection K tFinal τ N g Nt (Nt - k) -
    (-K * lam (meshNode tFinal Nt (Nt - k)) -
      (T (meshNode tFinal Nt (Nt - k)) - THat (meshNode tFinal Nt (Nt - k))) +
      adjointForcingAt g tFinal Nt k))
/-- Definitional unfolding of `adjointLocalDefect`. -/
theorem adjointLocalDefect_def (K tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ) (T THat g : ℝ → ℝ)
    (Nt k : ℕ) : adjointLocalDefect K tFinal τ N T THat g Nt k =
      let lam := exactAdjoint K tFinal T THat g
      (-((lam (meshNode tFinal Nt (Nt - k)) - lam (meshNode tFinal Nt (Nt - k - 1))) /
          meshStep tFinal Nt) - adjointMeshCorrection K tFinal τ N g Nt (Nt - k) -
        (-K * lam (meshNode tFinal Nt (Nt - k)) -
          (T (meshNode tFinal Nt (Nt - k)) - THat (meshNode tFinal Nt (Nt - k))) +
          adjointForcingAt g tFinal Nt k)) := rfl

private lemma abs_sub_le_mul_sub_of_hasDerivAt {u u' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Set.Icc a b)) (hdu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hM : ∀ t ∈ Set.Ioo a b, |u' t| ≤ M) : |u b - u a| ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' hlt hu hdu
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [show u b - u a = u' c * (b - a) by field_simp [hba.ne'] at hslope; linarith, abs_mul,
      abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right (hM c hc) hba.le

private lemma compact_abs_bound_on_Icc {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Set.Icc a b)) : ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, |φ t| ≤ M := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hφ.abs
  exact ⟨|φ x|, abs_nonneg _, fun t ht ↦ hx ht⟩

private lemma sub_Icc_of_part {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ} (hτ0 : τ 0 = 0)
    (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) (i : Fin N) :
    Set.Icc (τ i.1) (τ (i.1 + 1)) ⊆ Set.Icc 0 tFinal := fun _ ht ↦
  ⟨(hτ0 ▸ hτ_mono (Nat.zero_le N) i.isLt.le (Nat.zero_le i.1)).trans ht.1,
    ht.2.trans ((hτ_mono (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt i.isLt)).trans hτN.le)⟩

private lemma mem_Ioo_of_part {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ} (hτ0 : τ 0 = 0)
    (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) {i : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) : t ∈ Set.Ioo 0 tFinal :=
  ⟨lt_of_le_of_lt (hτ0 ▸ hτ_mono (Nat.zero_le N) i.isLt.le (Nat.zero_le i.1)) ht.1,
    lt_of_lt_of_le ht.2 ((hτ_mono (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt i.isLt)).trans hτN.le)⟩

private lemma compact_sup_piece_bound {τ : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i : Fin N, ContinuousOn (φ i) (Set.Icc (τ i.1) (τ (i.1 + 1)))) :
    ∃ M ≥ 0, ∀ i : Fin N, ∀ t ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |φ i t| ≤ M := by
  classical
  have hbd : ∀ i : Fin N, ∃ M ≥ 0, ∀ t ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |φ i t| ≤ M := fun i ↦
    compact_abs_bound_on_Icc (hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1))
      (hφ i)
  let i₀ : Fin N := ⟨0, hN⟩
  refine ⟨Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ (hbd i).choose),
    (hbd i₀).choose_spec.1.trans
      (Finset.le_sup' (fun i ↦ (hbd i).choose) (Finset.mem_univ i₀)),
    fun i t ht ↦ ((hbd i).choose_spec.2 t ht).trans
      (Finset.le_sup' (fun i ↦ (hbd i).choose) (Finset.mem_univ i))⟩

private lemma intervalIntegrable_of_pwContinuousOn {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) {h : ℝ → ℝ}
    (hh : ∀ i : Fin N, ∃ hi : ℝ → ℝ, ContinuousOn hi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      Set.EqOn h hi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    IntervalIntegrable h volume 0 tFinal := by
  have hint : IntervalIntegrable h volume (τ 0) (τ N) :=
    IntervalIntegrable.trans_iterate fun i hi ↦ by
      obtain ⟨hi_fun, hi_cont, hi_eq⟩ := hh ⟨i, hi⟩
      have hle : τ i ≤ τ (i + 1) := hτ_mono hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ i)
      refine (hi_cont.intervalIntegrable_of_Icc hle).congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hle] at ht; exact (hi_eq ht).symm
  rwa [hτ0, hτN] at hint

private lemma leftLimitAt_of_eqOn_Ioo {f fi : ℝ → ℝ} {a b x : ℝ} (hax : a < x) (hxb : x ≤ b)
    (h_eq : Set.EqOn f fi (Set.Ioo a b)) (hfi : ContinuousOn fi (Set.Icc a b)) :
    NumericalAnalysis.leftLimitAt f x = fi x :=
  NumericalAnalysis.leftLimitAt_eq_of_tendsto
    (((hfi x ⟨hax.le, hxb⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hax) fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hxb⟩))).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hax) fun _ ht ↦ (h_eq ⟨ht.1, ht.2.trans_le hxb⟩).symm))

private lemma rightLimitAt_of_eqOn_Ioo {f fi : ℝ → ℝ} {a b x : ℝ} (hax : a ≤ x) (hxb : x < b)
    (h_eq : Set.EqOn f fi (Set.Ioo a b)) (hfi : ContinuousOn fi (Set.Icc a b)) :
    NumericalAnalysis.rightLimitAt f x = fi x :=
  NumericalAnalysis.rightLimitAt_eq_of_tendsto
    (((hfi x ⟨hax, hxb.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hxb) fun _ ht ↦ ⟨hax.trans ht.1.le, ht.2.le⟩))).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hxb) fun _ ht ↦ (h_eq ⟨hax.trans_lt ht.1, ht.2⟩).symm))

private lemma jumpAt_of_adjacent_eqOn {f fL fR : ℝ → ℝ} {a α b : ℝ} (haα : a < α) (hαb : α < b)
    (hL_eq : Set.EqOn f fL (Set.Ioo a α)) (hR_eq : Set.EqOn f fR (Set.Ioo α b))
    (hfL : ContinuousOn fL (Set.Icc a α)) (hfR : ContinuousOn fR (Set.Icc α b)) :
    NumericalAnalysis.jumpAt f α = fR α - fL α := by
  rw [NumericalAnalysis.jumpAt_def, rightLimitAt_of_eqOn_Ioo le_rfl hαb hR_eq hfR,
    leftLimitAt_of_eqOn_Ioo haα le_rfl hL_eq hfL]

private lemma exists_piece_of_no_state_switch {τ : ℕ → ℝ} {N : ℕ} {tFinal a b : ℝ}
    (hN : 0 < N) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (ha0 : 0 ≤ a) (hbt : b ≤ tFinal)
    (hnone : ∀ i : Fin (N - 1), ¬ (a ≤ switchingPoint τ i ∧ switchingPoint τ i < b)) :
    ∃ i : Fin N, τ i.1 ≤ a ∧ b ≤ τ (i.1 + 1) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ τ i.1 ≤ a
  have h0S : ⟨0, hN⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hτ0] using ha0⟩
  let i₀ := S.max' ⟨⟨0, hN⟩, h0S⟩
  refine ⟨i₀, (Finset.mem_filter.mp (S.max'_mem ⟨⟨0, hN⟩, h0S⟩)).2, ?_⟩
  by_cases hi1 : i₀.1 + 1 = N
  · rwa [hi1, hτN]
  · have hi_lt : i₀.1 < N - 1 := by omega
    have hi1_lt : i₀.1 + 1 < N := by omega
    have hgt : a < switchingPoint τ ⟨i₀.1, hi_lt⟩ := by
      by_contra hle; push Not at hle
      exact absurd (Finset.le_max' S ⟨i₀.1 + 1, hi1_lt⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)) (not_le.mpr (Nat.lt_succ_self i₀.1))
    by_contra hlt; push Not at hlt; exact hnone ⟨i₀.1, hi_lt⟩ ⟨hgt.le, hlt⟩

private lemma exists_piece_of_no_adj_switch {τ : ℕ → ℝ} {N : ℕ} {tFinal a b : ℝ}
    (hN : 0 < N) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (ha0 : 0 ≤ a) (hbt : b ≤ tFinal)
    (hnone : ∀ i : Fin (N - 1), ¬ (a < switchingPoint τ i ∧ switchingPoint τ i ≤ b)) :
    ∃ i : Fin N, τ i.1 ≤ a ∧ b ≤ τ (i.1 + 1) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ b ≤ τ (i.1 + 1)
  have hNS : ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [show N - 1 + 1 = N by omega, hτN]; exact hbt⟩
  let i₀ := S.min' ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, hNS⟩
  refine ⟨i₀, ?_, (Finset.mem_filter.mp (S.min'_mem ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, hNS⟩)).2⟩
  by_cases hi0 : i₀.1 = 0
  · rwa [hi0, hτ0]
  · have hi_lt : i₀.1 - 1 < N - 1 := by omega
    have hi_sub_lt : i₀.1 - 1 < N := by omega
    have hlt : switchingPoint τ ⟨i₀.1 - 1, hi_lt⟩ < b := by
      by_contra hge; push Not at hge
      have hle_min : i₀ ≤ ⟨i₀.1 - 1, hi_sub_lt⟩ := Finset.min'_le S ⟨i₀.1 - 1, hi_sub_lt⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [switchingPoint_def, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hge⟩)
      have : i₀.1 ≤ i₀.1 - 1 := hle_min
      omega
    by_contra hgt; push Not at hgt
    exact hnone ⟨i₀.1 - 1, hi_lt⟩ ⟨by
      simpa [switchingPoint_def, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hgt, hlt.le⟩

/-- **General nonzero-jump irregular state consistency**: across `a < α < b` where `T` agrees
with $C^2$ left/right state branches `(uL, uL', uL'')` and `(uR, uR', uR'')` satisfying the state
ODE at `a` and `α` with jump `q = uR α - uL α`, the repaired forward IIM difference quotient with
`stateIIMCorrection` approximates the left ODE right-hand side at `a` within
`(3 * M / 2) * (b - a)`. -/
theorem abs_stateIIM_irregular_defect_le_of_jump
    {K C Ts a α b M vL vR : ℝ} {T uL uL' uL'' uR uR' uR'' fL fR : ℝ → ℝ}
    (haα : a < α) (hαb : α < b)
    (huL_eq : Set.EqOn T uL (Set.Ico a α)) (huR_eq : Set.EqOn T uR (Set.Ioc α b))
    (huL : ContinuousOn uL (Set.Icc a α)) (huL' : ContinuousOn uL' (Set.Icc a α))
    (hduL : ∀ t ∈ Set.Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Set.Ioo a α, HasDerivAt uL' (uL'' t) t)
    (hML : ∀ t ∈ Set.Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Set.Icc α b)) (huR' : ContinuousOn uR' (Set.Icc α b))
    (hduR : ∀ t ∈ Set.Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Set.Ioo α b, HasDerivAt uR' (uR'' t) t)
    (hMR : ∀ t ∈ Set.Ioo α b, |uR'' t| ≤ M)
    (hodeLa : uL' a = -K * (uL a - Ts) + C * vL + fL a)
    (hodeLα : uL' α = -K * (uL α - Ts) + C * vL + fL α)
    (hodeRα : uR' α = -K * (uR α - Ts) + C * vR + fR α) :
    |(T b - T a) / (b - a) -
        stateIIMCorrection K C (uR α - uL α) (vR - vL) (fR α - fL α) α b (b - a) -
        (-K * (T a - Ts) + C * vL + fL a)| ≤ (3 * M / 2) * (b - a) := by
  have hr : uR' α - uL' α = stateDerivJump K C (uR α - uL α) (vR - vL) (fR α - fL α) := by
    rw [hodeRα, hodeLα, stateDerivJump_def]; ring
  have hiim := NumericalAnalysis.abs_iimForwardDiff_sub_derivLeft_le haα hαb huL_eq huR_eq
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR
  rw [hr, NumericalAnalysis.iimForwardDiff_def, ← stateIIMCorrection_def] at hiim
  have hM0 : 0 ≤ M := by
    obtain ⟨t, ht1, ht2⟩ := exists_between haα; exact (abs_nonneg _).trans (hML t ⟨ht1, ht2⟩)
  have hmvt : |uL' α - uL' a| ≤ M * (b - a) :=
    (abs_sub_le_mul_sub_of_hasDerivAt haα.le huL' hduL' hML).trans
      (mul_le_mul_of_nonneg_left (by linarith [hαb]) hM0)
  have hTa : T a = uL a := huL_eq (Set.left_mem_Ico.mpr haα)
  have htri : |((T b - T a) / (b - a) -
        stateIIMCorrection K C (uR α - uL α) (vR - vL) (fR α - fL α) α b (b - a)) - uL' a| ≤
      |((T b - T a) / (b - a) -
        stateIIMCorrection K C (uR α - uL α) (vR - vL) (fR α - fL α) α b (b - a)) - uL' α| +
        |uL' α - uL' a| := abs_sub_le _ _ _
  rw [hTa, ← hodeLa]; rw [hTa] at hiim htri; linarith

/-- **Proposition 1 (State Consistency)**: for any piecewise-$C^1$ forcing `f` on `[τ i, τ (i+1)]`,
there exists a mesh-independent constant `C_loc ≥ 0` such that on every resolved mesh
(`Δt ≤ min_i (τ (i+1) - τ i)`), the repaired state scheme has local truncation defect
`|stateLocalDefect ... n| ≤ C_loc * Δt` at all regular and irregular steps `n < Nt`. -/
theorem abs_stateLocalDefect_le_of_exactState {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f : ℝ → ℝ} (v : Fin N → ℝ) (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    ∃ C_loc ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      (∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) → ∀ n < Nt,
        |stateLocalDefect K C Ts tFinal τ N f v (exactState K C Ts T0 τ N f v) Nt n| ≤
          C_loc * meshStep tFinal Nt := by
  classical
  have hN : 0 < N := by by_contra h0; obtain rfl : N = 0 := Nat.eq_zero_of_not_pos h0; linarith
  choose fi fi' hfi_cont hfi'_cont hfi_deriv hfi_eq using hf_ext
  have hf_int := intervalIntegrable_of_pwContinuousOn hτ0 hτN hτ_mono fun i ↦
    ⟨fi i, hfi_cont i, hfi_eq i⟩
  let T := exactState K C Ts T0 τ N f v
  have hT_cont : ContinuousOn T (Set.Icc 0 tFinal) := continuousOn_exactState hf_int
  obtain ⟨Mdiff, _, hMdiff⟩ := compact_abs_bound_on_Icc htFinal.le (hT_cont.sub continuousOn_const)
  obtain ⟨Mf, _, hMf⟩ := compact_sup_piece_bound hN hτ_mono hfi_cont
  obtain ⟨Mf', _, hMf'⟩ := compact_sup_piece_bound hN hτ_mono hfi'_cont
  let i₀ : Fin N := ⟨0, hN⟩
  let Mv : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ fun i ↦ |v i|
  let M2 : ℝ := K ^ 2 * Mdiff + |K| * (|C| * Mv + Mf) + Mf'
  have hM2 : 0 ≤ M2 := by
    have : 0 ≤ Mv := (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ i₀))
    positivity
  refine ⟨3 * M2 / 2, by positivity, fun Nt hNt hres n hn ↦ ?_⟩
  have hdt_pos := meshStep_pos htFinal hNt
  set a := meshNode tFinal Nt n; set b := meshNode tFinal Nt (n + 1); set dt := meshStep tFinal Nt
  have hba : b - a = dt := meshNode_succ_sub tFinal Nt n
  have hab : a < b := by linarith
  have ha0 : 0 ≤ a := (meshNode_mem_Icc htFinal.le hn.le).1
  have hbt : b ≤ tFinal := (meshNode_mem_Icc htFinal.le (Nat.succ_le_of_lt hn)).2
  let dT : Fin N → ℝ → ℝ := fun i t ↦ -K * (T t - Ts) + C * v i + fi i t
  let ddT : Fin N → ℝ → ℝ := fun i t ↦ -K * dT i t + fi' i t
  have hsub := sub_Icc_of_part hτ0 hτN hτ_mono
  have hdT_cont : ∀ i, ContinuousOn (dT i) (Set.Icc (τ i.1) (τ (i.1 + 1))) := fun i ↦
    ((((hT_cont.mono (hsub i)).sub continuousOn_const).const_mul (-K)).add
      continuousOn_const).add (hfi_cont i)
  have hd1 : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (dT i t) t := fun i t ht ↦ by
    have hf_c := ((hfi_cont i).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hfi_eq i hs).symm)
    simpa only [dT, hfi_eq i ht] using hasDerivAt_exactState_of_mem_Ioo (K := K) (C := C)
      (Ts := Ts) (T0 := T0) hτ0.symm.le hτN.le hτ_mono v hf_int ht hf_c
  have hd2 : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt (dT i) (ddT i t) t :=
    fun i t ht ↦ (((((hd1 i t ht).sub_const Ts).const_mul (-K)).add_const (C * v i)).add
      (hfi_deriv i t ht)).congr_deriv (by simp [ddT])
  have hddT_bd : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |ddT i t| ≤ M2 := fun i t ht ↦ by
    have ht_Icc := Ioo_subset_Icc_self ht
    have hMv_b : |v i| ≤ Mv := Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
    have hTd_b : |T t - Ts| ≤ Mdiff := by simpa using hMdiff t (hsub i ht_Icc)
    rw [show ddT i t = K ^ 2 * (T t - Ts) - K * (C * v i + fi i t) + fi' i t by
      simp only [ddT, dT]; ring]
    have h1 : |K ^ 2 * (T t - Ts) - K * (C * v i + fi i t)| ≤
        K ^ 2 * Mdiff + |K| * (|C| * Mv + Mf) := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg K), abs_mul K]
      exact add_le_add (mul_le_mul_of_nonneg_left hTd_b (sq_nonneg K))
        (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hMv_b (abs_nonneg C))
          (hMf i t ht_Icc))) (abs_nonneg K))
    exact (abs_add_le _ _).trans (add_le_add h1 (hMf' i t ht_Icc))
  by_cases hsw : ∃ i : Fin (N - 1), a ≤ switchingPoint τ i ∧ switchingPoint τ i < b
  · obtain ⟨i, haα, hαb⟩ := hsw; set α := switchingPoint τ i
    let iL : Fin N := ⟨i.1, by omega⟩; let iR : Fin N := ⟨i.1 + 1, by omega⟩
    have hτLa : τ iL.1 < a := by linarith [hres iL, hba, show τ (iL.1 + 1) = α from rfl]
    have hτRb : b ≤ τ (iR.1 + 1) := by linarith [hres iR, hba, show τ iR.1 = α from rfl]
    have hsubL : Set.Icc a α ⊆ Set.Icc (τ iL.1) (τ (iL.1 + 1)) := fun _ hx ↦
      ⟨hτLa.le.trans hx.1, hx.2⟩
    have hsubR : Set.Icc α b ⊆ Set.Icc (τ iR.1) (τ (iR.1 + 1)) := fun _ hx ↦
      ⟨hx.1, hx.2.trans hτRb⟩
    have ha_pos : 0 < a := lt_of_le_of_lt
      (hτ0 ▸ hτ_mono (Nat.zero_le N) iL.isLt.le (Nat.zero_le iL.1)) hτLa
    have hn_ne : n ≠ 0 := fun hn0 ↦ by
      have : a = 0 := by simp only [a, hn0, meshNode_zero]
      linarith
    have hw := leftControlAt_apply_of_mem_Ioc hτ_mono v (by linarith [hτ0]) ⟨hτLa, haα⟩
    have hf_node : stateForcingAt f tFinal Nt n = fi iL a := by
      simp only [stateForcingAt_def, hn_ne, ↓reduceIte]
      exact leftLimitAt_of_eqOn_Ioo hτLa haα (hfi_eq iL) (hfi_cont iL)
    have hjump_f : NumericalAnalysis.jumpAt f α = fi iR α - fi iL α :=
      jumpAt_of_adjacent_eqOn (lt_of_lt_of_le hτLa haα) (lt_of_lt_of_le hαb hτRb)
        (fun _ ht ↦ hfi_eq iL ⟨ht.1, ht.2⟩) (fun _ ht ↦ hfi_eq iR ⟨ht.1, ht.2⟩)
        ((hfi_cont iL).mono fun _ hx ↦ hx) ((hfi_cont iR).mono fun _ hx ↦ hx)
    have huniq := (switchingPoint_unique_in_step hτ_mono hres n).1
    have hcorr : stateMeshCorrection K C tFinal τ N f v Nt n =
        stateIIMCorrection K C 0 (v iR - v iL) (fi iR α - fi iL α) α b dt := by
      rw [stateMeshCorrection_def, Finset.sum_eq_single i]
      · simp only [show meshNode tFinal Nt n ≤ switchingPoint τ i from haα,
          show switchingPoint τ i < meshNode tFinal Nt (n + 1) from hαb, and_self, ↓reduceIte]
        rw [show switchingPoint τ i = α from rfl, hjump_f]
      · intro j _ hji; exact ite_eq_right fun hm ↦ absurd (huniq j i hm ⟨haα, hαb⟩) hji
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hiim := NumericalAnalysis.abs_iimForwardDiff_sub_derivLeft_le_of_continuous hab haα hαb.le
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ((hT_cont.mono (hsub iL)).mono hsubL)
      ((hdT_cont iL).mono hsubL) (fun t ht ↦ hd1 iL t ⟨lt_trans hτLa ht.1, ht.2⟩)
      (fun t ht ↦ hd2 iL t ⟨lt_trans hτLa ht.1, ht.2⟩)
      (fun t ht ↦ hddT_bd iL t ⟨lt_trans hτLa ht.1, ht.2⟩)
      ((hT_cont.mono (hsub iR)).mono hsubR) ((hdT_cont iR).mono hsubR)
      (fun t ht ↦ hd1 iR t ⟨ht.1, lt_of_lt_of_le ht.2 hτRb⟩)
      (fun t ht ↦ hd2 iR t ⟨ht.1, lt_of_lt_of_le ht.2 hτRb⟩)
      (fun t ht ↦ hddT_bd iR t ⟨ht.1, lt_of_lt_of_le ht.2 hτRb⟩)
    rw [show dT iR α - dT iL α = stateDerivJump K C 0 (v iR - v iL) (fi iR α - fi iL α) by
      simp only [dT, stateDerivJump_def]; ring, NumericalAnalysis.iimForwardDiff_def, hba,
      ← stateIIMCorrection_def, ← hcorr] at hiim
    have hmvt : |dT iL α - dT iL a| ≤ M2 * dt :=
      (abs_sub_le_mul_sub_of_hasDerivAt haα ((hdT_cont iL).mono hsubL)
        (fun t ht ↦ hd2 iL t ⟨lt_trans hτLa ht.1, ht.2⟩)
        (fun t ht ↦ hddT_bd iL t ⟨lt_trans hτLa ht.1, ht.2⟩)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hαb, hba]) hM2)
    rw [stateLocalDefect_def, hw, hf_node]
    change |((T b - T a) / dt - stateMeshCorrection K C tFinal τ N f v Nt n) - dT iL a| ≤ _
    linarith [abs_sub_le ((T b - T a) / dt - stateMeshCorrection K C tFinal τ N f v Nt n)
      (dT iL α) (dT iL a)]
  · obtain ⟨i, hτa, hbτ⟩ := exists_piece_of_no_state_switch hN hτ0 hτN ha0 hbt (not_exists.mp hsw)
    have hsub_ab : Set.Icc a b ⊆ Set.Icc (τ i.1) (τ (i.1 + 1)) := fun _ hx ↦
      ⟨hτa.trans hx.1, hx.2.trans hbτ⟩
    have hcorr : stateMeshCorrection K C tFinal τ N f v Nt n = 0 := by
      rw [stateMeshCorrection_def]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hm ↦ hsw ⟨j, hm⟩
    have hleft_node : leftControlAt τ N v a = v i ∧ stateForcingAt f tFinal Nt n = fi i a := by
      by_cases hn0 : n = 0
      · have hi0 : i.1 = 0 := by
          by_contra hi_ne; have h1 := hres ⟨0, hN⟩
          have h2 := hτ_mono (show 1 ∈ Set.Iic N by simp; omega) i.isLt.le
            (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi_ne))
          have : a = 0 := by simp [a, hn0]
          linarith [hτ0]
        have hi_eq : i = i₀ := Fin.ext hi0; subst hn0; rw [hi_eq]
        refine ⟨by simpa [a, hτ0] using leftControlAt_zero τ hN v, ?_⟩
        simp only [stateForcingAt_def, ↓reduceIte, meshNode_zero]
        have h0_le : τ i₀.1 ≤ 0 := by simp [i₀, hτ0]
        have hlt_b : 0 < τ (i₀.1 + 1) := by have := hres i₀; dsimp only [i₀] at this ⊢; linarith
        have ha0_eq : a = 0 := by simp [a]
        exact (rightLimitAt_of_eqOn_Ioo h0_le hlt_b (hfi_eq i₀) (hfi_cont i₀)).trans
          (by rw [ha0_eq])
      · have ha_pos : 0 < a := by
          have : a = (n : ℝ) * dt := by simp [a, meshNode_def, dt]
          rw [this]; exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hdt_pos
        have hτa_lt : τ i.1 < a := by
          rcases hτa.eq_or_lt with h_eq | h_lt
          · by_cases hi0 : i.1 = 0
            · rw [hi0, hτ0] at h_eq; linarith
            · exfalso; refine hsw ⟨⟨i.1 - 1, by omega⟩, ?_, ?_⟩
              · simp [switchingPoint_def, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), h_eq]
              · simp [switchingPoint_def, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), h_eq, hab]
          · exact h_lt
        refine ⟨leftControlAt_apply_of_mem_Ioc hτ_mono v (by linarith [hτ0])
          ⟨hτa_lt, hab.le.trans hbτ⟩, ?_⟩
        simp only [stateForcingAt_def, hn0, ↓reduceIte]
        exact leftLimitAt_of_eqOn_Ioo hτa_lt (hab.le.trans hbτ) (hfi_eq i) (hfi_cont i)
    have hreg := NumericalAnalysis.abs_forwardDiff_sub_deriv_le hab
      ((hT_cont.mono (hsub i)).mono hsub_ab) ((hdT_cont i).mono hsub_ab)
      (fun t ht ↦ hd1 i t ⟨lt_of_le_of_lt hτa ht.1, lt_of_lt_of_le ht.2 hbτ⟩)
      (fun t ht ↦ hd2 i t ⟨lt_of_le_of_lt hτa ht.1, lt_of_lt_of_le ht.2 hbτ⟩)
      (fun t ht ↦ hddT_bd i t ⟨lt_of_le_of_lt hτa ht.1, lt_of_lt_of_le ht.2 hbτ⟩)
    rw [stateLocalDefect_def, hcorr, sub_zero, hleft_node.1, hleft_node.2]
    change |(T b - T a) / dt - dT i a| ≤ 3 * M2 / 2 * dt
    rw [hba] at hreg; nlinarith [hreg, hdt_pos, hM2]

/-- **Proposition 1 (Adjoint Consistency)**: for continuous piecewise-$C^1$ `T`, `THat`, and
piecewise-$C^1$ `g` on `[τ i, τ (i+1)]`, there exists a mesh-independent constant `C_adj ≥ 0` such
that on every resolved mesh (`Δt ≤ min_i (τ (i+1) - τ i)`), the repaired backward adjoint scheme has
local truncation defect `|adjointLocalDefect ... k| ≤ C_adj * Δt` for all `k < Nt`. -/
theorem abs_adjointLocalDefect_le_of_exactAdjoint {K tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {T THat g : ℝ → ℝ} (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hT_cont : ContinuousOn T (Set.Icc 0 tFinal))
    (hTHat_cont : ContinuousOn THat (Set.Icc 0 tFinal))
    (hT_ext : ∀ i : Fin N, ∃ T' : ℝ → ℝ, ContinuousOn T' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (T' t) t)
    (hTHat_ext : ∀ i : Fin N, ∃ THat' : ℝ → ℝ,
      ContinuousOn THat' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt THat (THat' t) t)
    (hg_ext : ∀ i : Fin N, ∃ gi gi' : ℝ → ℝ,
      ContinuousOn gi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn gi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt gi (gi' t) t) ∧
      Set.EqOn g gi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    ∃ C_adj ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      (∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) → ∀ k < Nt,
        |adjointLocalDefect K tFinal τ N T THat g Nt k| ≤ C_adj * meshStep tFinal Nt := by
  classical
  have hN : 0 < N := by by_contra h0; obtain rfl : N = 0 := Nat.eq_zero_of_not_pos h0; linarith
  choose Ti' hTi'_cont hTi'_deriv using hT_ext
  choose THati' hTHati'_cont hTHati'_deriv using hTHat_ext
  choose gi gi' hgi_cont hgi'_cont hgi_deriv hgi_eq using hg_ext
  have hT_int := hT_cont.intervalIntegrable_of_Icc (μ := volume) htFinal.le
  have hTHat_int := hTHat_cont.intervalIntegrable_of_Icc (μ := volume) htFinal.le
  have hg_int := intervalIntegrable_of_pwContinuousOn hτ0 hτN hτ_mono fun i ↦
    ⟨gi i, hgi_cont i, hgi_eq i⟩
  let lam := exactAdjoint K tFinal T THat g
  have hlam_cont : ContinuousOn lam (Set.Icc 0 tFinal) :=
    continuousOn_exactAdjoint hT_int hTHat_int hg_int
  have hsub := sub_Icc_of_part hτ0 hτN hτ_mono
  obtain ⟨Mlam, _, hMlam⟩ := compact_abs_bound_on_Icc htFinal.le hlam_cont
  obtain ⟨MT, _, hMT⟩ := compact_abs_bound_on_Icc htFinal.le hT_cont
  obtain ⟨MTHat, _, hMTHat⟩ := compact_abs_bound_on_Icc htFinal.le hTHat_cont
  obtain ⟨MT', _, hMT'⟩ := compact_sup_piece_bound hN hτ_mono hTi'_cont
  obtain ⟨MTHat', _, hMTHat'⟩ := compact_sup_piece_bound hN hτ_mono hTHati'_cont
  obtain ⟨Mg, _, hMg⟩ := compact_sup_piece_bound hN hτ_mono hgi_cont
  obtain ⟨Mg', _, hMg'⟩ := compact_sup_piece_bound hN hτ_mono hgi'_cont
  let M2 : ℝ := K ^ 2 * Mlam + |K| * (MT + MTHat + Mg) + MT' + MTHat' + Mg'
  have hM2 : 0 ≤ M2 := by positivity
  refine ⟨3 * M2 / 2, by positivity, fun Nt hNt hres k hk ↦ ?_⟩
  have hdt_pos := meshStep_pos htFinal hNt; let n := Nt - k
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hk
  set a := meshNode tFinal Nt (n - 1); set b := meshNode tFinal Nt n; set dt := meshStep tFinal Nt
  have hba : b - a = dt := by
    simpa [a, b, dt, Nat.sub_add_cancel hn_pos] using meshNode_succ_sub tFinal Nt (n - 1)
  have hab : a < b := by linarith
  have ha0 : 0 ≤ a := (meshNode_mem_Icc htFinal.le (by omega)).1
  have hbt : b ≤ tFinal := (meshNode_mem_Icc htFinal.le (Nat.sub_le Nt k)).2
  let dlam : Fin N → ℝ → ℝ := fun i t ↦ K * lam t + (T t - THat t) - gi i t
  let ddlam : Fin N → ℝ → ℝ := fun i t ↦ K * dlam i t + (Ti' i t - THati' i t) - gi' i t
  have hdlam_cont : ∀ i, ContinuousOn (dlam i) (Set.Icc (τ i.1) (τ (i.1 + 1))) := fun i ↦
    (((hlam_cont.mono (hsub i)).const_mul K).add
      ((hT_cont.mono (hsub i)).sub (hTHat_cont.mono (hsub i)))).sub (hgi_cont i)
  have hd1 : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt lam (dlam i t) t :=
    fun i t ht ↦ by
      have ht_Ioo := mem_Ioo_of_part hτ0 hτN hτ_mono ht
      have hg_c := ((hgi_cont i).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hgi_eq i hs).symm)
      simpa only [dlam, hgi_eq i ht] using
        hasDerivAt_exactAdjoint_of_mem_Ioo (K := K) (tFinal := tFinal)
          hτ0.symm.le hτN.le hτ_mono hT_int hTHat_int hg_int ht
          (hT_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2))
          (hTHat_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)) hg_c
  have hd2 : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt (dlam i) (ddlam i t) t :=
    fun i t ht ↦ (((((hd1 i t ht).const_mul K).add ((hTi'_deriv i t ht).sub
      (hTHati'_deriv i t ht))).sub (hgi_deriv i t ht)).congr_deriv (by simp [ddlam]))
  have hddlam_bd : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |ddlam i t| ≤ M2 := fun i t ht ↦ by
    have ht_Icc := Ioo_subset_Icc_self ht
    rw [show ddlam i t = K ^ 2 * lam t + K * (T t - THat t - gi i t) +
        Ti' i t - THati' i t - gi' i t by simp only [ddlam, dlam]; ring]
    set A := K ^ 2 * lam t + K * (T t - THat t - gi i t)
    have hA : |A| ≤ K ^ 2 * Mlam + |K| * (MT + MTHat + Mg) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg K), abs_mul K]
      exact add_le_add (mul_le_mul_of_nonneg_left (hMlam t (hsub i ht_Icc)) (sq_nonneg K))
        (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (hMT t (hsub i ht_Icc)) (hMTHat t (hsub i ht_Icc))))
          (hMg i t ht_Icc))) (abs_nonneg K))
    have h2 := (abs_sub (A + Ti' i t) (THati' i t)).trans (add_le_add
      ((abs_add_le A (Ti' i t)).trans (add_le_add hA (hMT' i t ht_Icc))) (hMTHat' i t ht_Icc))
    linarith [(abs_sub (A + Ti' i t - THati' i t) (gi' i t)).trans
      (add_le_add h2 (hMg' i t ht_Icc))]
  by_cases hsw : ∃ i : Fin (N - 1), a < switchingPoint τ i ∧ switchingPoint τ i ≤ b
  · obtain ⟨i, haα, hαb⟩ := hsw; set α := switchingPoint τ i
    let iL : Fin N := ⟨i.1, by omega⟩; let iR : Fin N := ⟨i.1 + 1, by omega⟩
    have hτLa : τ iL.1 ≤ a := by linarith [hres iL, hba, show τ (iL.1 + 1) = α from rfl]
    have hτRb : b < τ (iR.1 + 1) := by linarith [hres iR, hba, show τ iR.1 = α from rfl]
    have hsubL : Set.Icc a α ⊆ Set.Icc (τ iL.1) (τ (iL.1 + 1)) := fun _ hx ↦
      ⟨hτLa.trans hx.1, hx.2⟩
    have hsubR : Set.Icc α b ⊆ Set.Icc (τ iR.1) (τ (iR.1 + 1)) := fun _ hx ↦
      ⟨hx.1, hx.2.trans hτRb.le⟩
    have hb_lt_tFinal : b < tFinal := lt_of_lt_of_le hτRb (hτN ▸ hτ_mono
      (show iR.1 + 1 ∈ Set.Iic N by simp) (Set.mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt iR.isLt))
    have hk_pos : k ≠ 0 := fun hk0 ↦ by
      have : b = tFinal := by simp [b, n, hk0, meshNode_self hNt.ne']
      linarith
    have hg_node : adjointForcingAt g tFinal Nt k = gi iR b := by
      simp only [adjointForcingAt_def, hk_pos, ↓reduceIte]
      exact rightLimitAt_of_eqOn_Ioo hαb hτRb (hgi_eq iR) (hgi_cont iR)
    have hjump_g : NumericalAnalysis.backwardJumpAt g α = gi iL α - gi iR α := by
      rw [NumericalAnalysis.backwardJumpAt_eq_neg_jumpAt,
        jumpAt_of_adjacent_eqOn (lt_of_le_of_lt hτLa haα) (lt_of_le_of_lt hαb hτRb)
          (fun _ ht ↦ hgi_eq iL ⟨ht.1, ht.2⟩) (fun _ ht ↦ hgi_eq iR ⟨ht.1, ht.2⟩)
          ((hgi_cont iL).mono fun _ hx ↦ hx) ((hgi_cont iR).mono fun _ hx ↦ hx)]
      ring
    have huniq := (switchingPoint_unique_in_step hτ_mono hres n).2
    have hcorr : adjointMeshCorrection K tFinal τ N g Nt n =
        adjointIIMCorrection K 0 0 (gi iL α - gi iR α) α a dt := by
      rw [adjointMeshCorrection_def, Finset.sum_eq_single i]
      · simp only [show meshNode tFinal Nt (n - 1) < switchingPoint τ i from haα,
          show switchingPoint τ i ≤ meshNode tFinal Nt n from hαb, and_self, ↓reduceIte]
        rw [show switchingPoint τ i = α from rfl, hjump_g]
      · intro j _ hji; exact ite_eq_right fun hm ↦ absurd (huniq j i hm ⟨haα, hαb⟩) hji
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hiim := NumericalAnalysis.abs_iimBackwardDiff_sub_neg_derivRight_le_of_continuous
      hab haα.le hαb (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ((hlam_cont.mono (hsub iL)).mono hsubL)
      ((hdlam_cont iL).mono hsubL) (fun t ht ↦ hd1 iL t ⟨lt_of_le_of_lt hτLa ht.1, ht.2⟩)
      (fun t ht ↦ hd2 iL t ⟨lt_of_le_of_lt hτLa ht.1, ht.2⟩)
      (fun t ht ↦ hddlam_bd iL t ⟨lt_of_le_of_lt hτLa ht.1, ht.2⟩)
      ((hlam_cont.mono (hsub iR)).mono hsubR) ((hdlam_cont iR).mono hsubR)
      (fun t ht ↦ hd1 iR t ⟨ht.1, lt_trans ht.2 hτRb⟩)
      (fun t ht ↦ hd2 iR t ⟨ht.1, lt_trans ht.2 hτRb⟩)
      (fun t ht ↦ hddlam_bd iR t ⟨ht.1, lt_trans ht.2 hτRb⟩)
    rw [show dlam iL α - dlam iR α = adjointDerivBackJump K 0 0 (gi iL α - gi iR α) by
      simp only [dlam, adjointDerivBackJump_def]; ring, NumericalAnalysis.iimBackwardDiff_def, hba,
      ← adjointIIMCorrection_def, ← hcorr] at hiim
    have hmvt : |-dlam iR α - (-dlam iR b)| ≤ M2 * dt := by
      rw [show -dlam iR α - (-dlam iR b) = dlam iR b - dlam iR α by ring]
      exact (abs_sub_le_mul_sub_of_hasDerivAt hαb ((hdlam_cont iR).mono hsubR)
        (fun t ht ↦ hd2 iR t ⟨ht.1, lt_trans ht.2 hτRb⟩)
        (fun t ht ↦ hddlam_bd iR t ⟨ht.1, lt_trans ht.2 hτRb⟩)).trans
        (mul_le_mul_of_nonneg_left (by linarith [haα, hba]) hM2)
    have ha_eq : meshNode tFinal Nt (Nt - k - 1) = a := rfl
    have hb_eq : meshNode tFinal Nt (Nt - k) = b := rfl
    rw [adjointLocalDefect_def, ha_eq, hb_eq, hg_node]
    have hgoal : |(-((lam b - lam a) / dt) - adjointMeshCorrection K tFinal τ N g Nt n) -
        (-dlam iR b)| ≤ 3 * M2 / 2 * dt := by
      linarith [abs_sub_le (-((lam b - lam a) / dt) - adjointMeshCorrection K tFinal τ N g Nt n)
        (-dlam iR α) (-dlam iR b)]
    rw [show -dlam iR b = -K * lam b - (T b - THat b) + gi iR b by simp only [dlam]; ring] at hgoal
    simpa only [n, dt, lam] using hgoal
  · obtain ⟨i, hτa, hbτ⟩ := exists_piece_of_no_adj_switch hN hτ0 hτN ha0 hbt (not_exists.mp hsw)
    have hsub_ab : Set.Icc a b ⊆ Set.Icc (τ i.1) (τ (i.1 + 1)) := fun _ hx ↦
      ⟨hτa.trans hx.1, hx.2.trans hbτ⟩
    have hcorr : adjointMeshCorrection K tFinal τ N g Nt n = 0 := by
      rw [adjointMeshCorrection_def]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hm ↦ hsw ⟨j, hm⟩
    have hg_node : adjointForcingAt g tFinal Nt k = gi i b := by
      by_cases hk0 : k = 0
      · have hn_eq : n = Nt := by simp [n, hk0]
        have hb_eq : b = tFinal := by simp [b, hn_eq, meshNode_self hNt.ne']
        have hi_eq : i.1 + 1 = N := by
          by_contra hne_N; have h1 := hres ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          have h2 := hτ_mono (Nat.succ_le_of_lt i.isLt) (show N - 1 ∈ Set.Iic N by simp) (by omega)
          have h3 : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).1 + 1 = N := Nat.sub_add_cancel hN
          dsimp only at h1; rw [h3, hτN] at h1; linarith
        simp only [adjointForcingAt_def, hk0, ↓reduceIte, show meshNode tFinal Nt Nt = b from
          (meshNode_self hNt.ne').trans hb_eq.symm]
        exact leftLimitAt_of_eqOn_Ioo (hτa.trans_lt hab) (by rw [hi_eq, hτN, hb_eq])
          (hgi_eq i) (hgi_cont i)
      · have hb_lt_τ : b < τ (i.1 + 1) := by
          rcases hbτ.eq_or_lt with h_eq | h_lt
          · by_cases hiN : i.1 + 1 = N
            · exfalso; apply hk0; have hb_eq : b = tFinal := by rw [h_eq, hiN, hτN]
              have hmul : (n : ℝ) * dt = (Nt : ℝ) * dt := by
                simp only [b, meshNode_def, Dynamics.timeGridNode_apply, zero_add,
                  ← meshStep_def] at hb_eq
                calc (n : ℝ) * dt = (n : ℝ) * meshStep tFinal Nt := rfl
                  _ = tFinal := hb_eq
                  _ = (Nt : ℝ) * dt := by
                    dsimp only [dt]; rw [meshStep_def,
                      Dynamics.nat_mul_timeGridStep 0 tFinal hNt.ne', sub_zero]
              have : n = Nt := Nat.cast_injective (mul_right_cancel₀ hdt_pos.ne' hmul); omega
            · exfalso; refine hsw ⟨⟨i.1, by omega⟩, ?_, ?_⟩
              · simp only [switchingPoint_def, ← h_eq, hab]
              · simp only [switchingPoint_def, ← h_eq, le_rfl]
          · exact h_lt
        simp only [adjointForcingAt_def, hk0, ↓reduceIte]
        exact rightLimitAt_of_eqOn_Ioo (hτa.trans hab.le) hb_lt_τ (hgi_eq i) (hgi_cont i)
    have hreg := NumericalAnalysis.abs_backwardDiff_sub_neg_deriv_le hab
      ((hlam_cont.mono (hsub i)).mono hsub_ab) ((hdlam_cont i).mono hsub_ab)
      (fun t ht ↦ hd1 i t ⟨lt_of_le_of_lt hτa ht.1, lt_of_lt_of_le ht.2 hbτ⟩)
      (fun t ht ↦ hd2 i t ⟨lt_of_le_of_lt hτa ht.1, lt_of_lt_of_le ht.2 hbτ⟩)
      (fun t ht ↦ hddlam_bd i t ⟨lt_of_le_of_lt hτa ht.1, lt_of_lt_of_le ht.2 hbτ⟩)
    have ha_eq : meshNode tFinal Nt (Nt - k - 1) = a := rfl
    have hb_eq : meshNode tFinal Nt (Nt - k) = b := rfl
    rw [adjointLocalDefect_def, ha_eq, hb_eq,
      show adjointMeshCorrection K tFinal τ N g Nt (Nt - k) = 0 from hcorr]
    dsimp only; rw [sub_zero, hg_node]; rw [hba] at hreg
    have hgoal : |-((lam b - lam a) / dt) - (-dlam i b)| ≤ 3 * M2 / 2 * dt := by
      nlinarith [hreg, hdt_pos, hM2]
    rw [show -dlam i b = -K * lam b - (T b - THat b) + gi i b by simp only [dlam]; ring] at hgoal
    simpa only [dt, lam] using hgoal

end LocalTruncationError

/-! ### 4. Gautschi Stability and Global O(Δt) Convergence -/

section StabilityAndConvergence

private lemma gronwallEnvelope_mono {Λ s t : ℝ} (hΛ : 0 ≤ Λ) (hst : s ≤ t) :
    gronwallEnvelope Λ s ≤ gronwallEnvelope Λ t := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa using hst
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hΛ)) 1) hΛ

private lemma nat_mul_meshStep_le {tFinal : ℝ} {Nt n : ℕ} (ht : 0 ≤ tFinal)
    (hNt : 0 < Nt) (hn : n ≤ Nt) : (n : ℝ) * meshStep tFinal Nt ≤ tFinal :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (meshStep_nonneg ht Nt)).trans_eq
    (by rw [meshStep_def, Dynamics.nat_mul_timeGridStep 0 tFinal hNt.ne', sub_zero])

private lemma scalar_euler_rollout_stable {Ψ : ℕ → ℝ → ℝ} {tFinal K η y₀ : ℝ}
    (hK : 0 ≤ K) (htFinal : 0 ≤ tFinal) (hη : 0 ≤ η) {Nt n : ℕ} (hNt : 0 < Nt) (hn : n ≤ Nt)
    (hΨ : ∀ m < n, ∀ u v : ℝ, |Ψ m u - Ψ m v| ≤ K * |u - v|) {w δ : ℕ → ℝ}
    (hw : ∀ m < n, w (m + 1) = NumericalAnalysis.nonautonomousEulerStep Ψ m
      (meshStep tFinal Nt) (w m) + meshStep tFinal Nt * δ m)
    (hδ : ∀ m < n, |δ m| ≤ η) :
    |NumericalAnalysis.nonautonomousRollout (fun m _ y ↦
        NumericalAnalysis.nonautonomousEulerStep Ψ m (meshStep tFinal Nt) y)
        (meshStep tFinal Nt) y₀ n - w n| ≤
      Real.exp (K * tFinal) * |y₀ - w 0| + η * gronwallEnvelope K tFinal := by
  have hdt0 := meshStep_nonneg htFinal Nt
  have hgr := NumericalAnalysis.norm_nonautonomousRollout_sub_perturbed_le_gronwallEnvelope
    (Φ := fun m _ y ↦ NumericalAnalysis.nonautonomousEulerStep Ψ m (meshStep tFinal Nt) y)
    (u₀ := y₀) (v := w) (δ := fun m ↦ meshStep tFinal Nt * δ m) hdt0 hK hη hw
    (fun m hm x y ↦ NumericalAnalysis.norm_nonautonomousEulerStep_sub_le (hΨ m hm) hdt0 x y)
    fun m hm ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdt0]
      exact mul_le_mul_of_nonneg_left (hδ m hm) hdt0
  have hnt := nat_mul_meshStep_le htFinal hNt hn
  simp only [Real.norm_eq_abs] at hgr
  exact hgr.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnt hK))
      (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (gronwallEnvelope_mono hK hnt) hη))

private lemma scalar_euler_conv_bound {Ψ : ℕ → ℝ → ℝ} {y : ℕ → ℝ} {tFinal K C_loc η y₀ : ℝ}
    (htFinal : 0 ≤ tFinal) (hC : 0 ≤ C_loc) (hη : 0 ≤ η) {Nt n : ℕ} (hNt : 0 < Nt)
    (hn : n ≤ Nt) (hy₀ : y 0 = y₀)
    (hΨ : ∀ m < n, ∀ u v : ℝ, |Ψ m u - Ψ m v| ≤ |K| * |u - v|)
    (hloc : ∀ m < n, |y m + meshStep tFinal Nt * Ψ m (y m) - y (m + 1)| ≤
      C_loc * meshStep tFinal Nt ^ 2 + meshStep tFinal Nt * η) :
    |NumericalAnalysis.nonautonomousRollout (NumericalAnalysis.nonautonomousEulerStep Ψ)
        (meshStep tFinal Nt) y₀ n - y n| ≤
      (C_loc * meshStep tFinal Nt + η) * gronwallEnvelope |K| tFinal := by
  have hdt0 := meshStep_nonneg htFinal Nt
  have hconv := NumericalAnalysis.norm_nonautonomousEulerStep_rollout_sub_exact_le_gronwallEnvelope
    (Ψ := Ψ) (y := y) (y₀ := y₀) hdt0 (abs_nonneg K) hC hη hΨ hloc
  rw [hy₀, sub_self, norm_zero, mul_zero, zero_add, Real.norm_eq_abs] at hconv
  exact hconv.trans (mul_le_mul_of_nonneg_left
    (gronwallEnvelope_mono (abs_nonneg K) (nat_mul_meshStep_le htFinal hNt hn)) (by positivity))

/-- **Gautschi stability of the forward state IIM rollout**: for `0 ≤ K` and `0 ≤ tFinal`,
initial perturbations `|T0 - w 0|` and step perturbations `|δ m| ≤ η` propagate at most with
amplification `exp (K * tFinal)` and `gronwallEnvelope K tFinal`. -/
theorem stateIIMRollout_stable {K C Ts T0 tFinal : ℝ} (hK : 0 ≤ K) (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} (f : ℝ → ℝ) (v : Fin N → ℝ) {Nt n : ℕ} (hNt : 0 < Nt) (hn : n ≤ Nt)
    {w δ : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ m < n, w (m + 1) =
      stateIIMStep K C Ts tFinal τ N f v Nt m (w m) + meshStep tFinal Nt * δ m)
    (hδ : ∀ m < n, |δ m| ≤ η) :
    |stateIIMRollout K C Ts T0 tFinal τ N f v Nt n - w n| ≤
      Real.exp (K * tFinal) * |T0 - w 0| + η * gronwallEnvelope K tFinal :=
  scalar_euler_rollout_stable hK htFinal hη hNt hn
    (fun m _ u v' ↦ by
      rw [show stateMeshCorrection K C tFinal τ N f v Nt m + (-K * (u - Ts) +
          C * leftControlAt τ N v (meshNode tFinal Nt m) + stateForcingAt f tFinal Nt m) -
          (stateMeshCorrection K C tFinal τ N f v Nt m + (-K * (v' - Ts) +
          C * leftControlAt τ N v (meshNode tFinal Nt m) + stateForcingAt f tFinal Nt m)) =
          (-K) * (u - v') by ring, abs_mul, abs_neg, abs_of_nonneg hK])
    hw hδ

/-- **Global $\mathcal{O}(\Delta t)$ convergence of the forward state IIM scheme**: under the
hypotheses of `abs_stateLocalDefect_le_of_exactState`, there exists a mesh-independent constant
`C₁ ≥ 0` such that `|stateIIMRollout ... n - exactState ... (meshNode tFinal Nt n)| ≤ C₁ * Δt`
for all `n ≤ Nt` on every resolved mesh. -/
theorem abs_stateIIMRollout_sub_exactState_le {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f : ℝ → ℝ} (v : Fin N → ℝ) (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    ∃ C₁ ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      (∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) →
      ∀ n ≤ Nt,
        |stateIIMRollout K C Ts T0 tFinal τ N f v Nt n -
          exactState K C Ts T0 τ N f v (meshNode tFinal Nt n)| ≤ C₁ * meshStep tFinal Nt := by
  obtain ⟨C_loc, hC_loc, hdef⟩ :=
    abs_stateLocalDefect_le_of_exactState (K := K) (C := C) (Ts := Ts) (T0 := T0) v
      htFinal hτ0 hτN hτ_mono hf_ext
  let G := gronwallEnvelope |K| tFinal
  refine ⟨C_loc * G, mul_nonneg hC_loc (gronwallEnvelope_nonneg (abs_nonneg K) htFinal.le),
    fun Nt hNt hres n hn ↦ ?_⟩
  let Ψ : ℕ → ℝ → ℝ := fun m y ↦ stateMeshCorrection K C tFinal τ N f v Nt m +
    (-K * (y - Ts) + C * leftControlAt τ N v (meshNode tFinal Nt m) +
      stateForcingAt f tFinal Nt m)
  let y : ℕ → ℝ := fun m ↦ exactState K C Ts T0 τ N f v (meshNode tFinal Nt m)
  have hdt0 := meshStep_nonneg htFinal.le Nt
  have hconv := scalar_euler_conv_bound (Ψ := Ψ) (y := y) (K := K) (y₀ := T0) htFinal.le hC_loc
    le_rfl hNt hn (by simp [y])
    (fun m _ u v' ↦ by
      rw [show Ψ m u - Ψ m v' = (-K) * (u - v') by simp only [Ψ]; ring, abs_mul, abs_neg])
    (fun m hm ↦ by
      have hdt_ne : meshStep tFinal Nt ≠ 0 := (meshStep_pos htFinal hNt).ne'
      have hid : y m + meshStep tFinal Nt * Ψ m (y m) - y (m + 1) =
          -meshStep tFinal Nt * stateLocalDefect K C Ts tFinal τ N f v
            (exactState K C Ts T0 τ N f v) Nt m := by
        rw [stateLocalDefect_def]; simp only [y, Ψ]; field_simp; ring
      rw [hid, abs_mul, abs_neg, abs_of_nonneg hdt0, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (hdef Nt hNt hres m (lt_of_lt_of_le hm hn)) hdt0).trans_eq
        (by ring))
  exact hconv.trans_eq (by simp only [add_zero, G]; ring)

/-- **Gautschi stability of the backward adjoint IIM rollout**: for `0 ≤ K` and `0 ≤ tFinal`,
terminal/step perturbations propagate at most with amplification `exp (K * tFinal)` and
`gronwallEnvelope K tFinal`. -/
theorem adjointIIMRollout_stable {K tFinal : ℝ} (hK : 0 ≤ K) (htFinal : 0 ≤ tFinal)
    {τ : ℕ → ℝ} {N : ℕ} (T_seq : ℕ → ℝ) (THat g : ℝ → ℝ) {Nt k : ℕ} (hNt : 0 < Nt)
    (hk : k ≤ Nt) {w δ : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ m < k, w (m + 1) =
      adjointIIMStep K tFinal τ N T_seq THat g Nt m (w m) + meshStep tFinal Nt * δ m)
    (hδ : ∀ m < k, |δ m| ≤ η) :
    |adjointIIMRollout K tFinal τ N T_seq THat g Nt k - w k| ≤
      Real.exp (K * tFinal) * |w 0| + η * gronwallEnvelope K tFinal := by
  let Ψ : ℕ → ℝ → ℝ := fun j y ↦ adjointMeshCorrection K tFinal τ N g Nt (Nt - j) +
    (-K * y - (T_seq (Nt - j) - THat (meshNode tFinal Nt (Nt - j))) +
      adjointForcingAt g tFinal Nt j)
  have hst := scalar_euler_rollout_stable (Ψ := Ψ) (y₀ := (0 : ℝ)) hK htFinal hη hNt hk
    (fun m _ u v' ↦ by
      rw [show Ψ m u - Ψ m v' = (-K) * (u - v') by simp only [Ψ]; ring,
        abs_mul, abs_neg, abs_of_nonneg hK])
    hw hδ
  rw [zero_sub, abs_neg] at hst
  exact hst

/-- **Global $\mathcal{O}(\Delta t)$ convergence of the coupled adjoint IIM scheme**: even when the
numerical state rollout `stateIIMRollout` (with $\mathcal{O}(\Delta t)$ state error) is passed
into `adjointIIMAtNode`, there exists a mesh-independent constant `C₂ ≥ 0` such that
`|adjointIIMAtNode ... (stateIIMRollout ...) n - exactAdjoint ... (meshNode tFinal Nt n)| ≤ C₂ * Δt`
for all `n ≤ Nt` on every resolved mesh. -/
theorem abs_adjointIIMAtNode_sub_exactAdjoint_le {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {f THat g : ℝ → ℝ} (v : Fin N → ℝ) (htFinal : 0 < tFinal)
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Icc 0 tFinal))
    (hTHat_ext : ∀ i : Fin N, ∃ THat' : ℝ → ℝ,
      ContinuousOn THat' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt THat (THat' t) t)
    (hg_ext : ∀ i : Fin N, ∃ gi gi' : ℝ → ℝ,
      ContinuousOn gi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn gi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt gi (gi' t) t) ∧
      Set.EqOn g gi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    ∃ C₂ ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      (∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) →
      ∀ n ≤ Nt,
        |adjointIIMAtNode K tFinal τ N (stateIIMRollout K C Ts T0 tFinal τ N f v Nt)
          THat g Nt n -
          exactAdjoint K tFinal (exactState K C Ts T0 τ N f v) THat g
            (meshNode tFinal Nt n)| ≤ C₂ * meshStep tFinal Nt := by
  classical
  obtain ⟨C₁, hC₁, hstate⟩ := abs_stateIIMRollout_sub_exactState_le (K := K) (C := C) (Ts := Ts)
    (T0 := T0) v htFinal hτ0 hτN hτ_mono hf_ext
  choose fi _ hfi_cont _ _ hfi_eq using hf_ext
  have hf_int := intervalIntegrable_of_pwContinuousOn hτ0 hτN hτ_mono fun i ↦
    ⟨fi i, hfi_cont i, hfi_eq i⟩
  let T := exactState K C Ts T0 τ N f v
  have hT_cont : ContinuousOn T (Set.Icc 0 tFinal) := continuousOn_exactState hf_int
  have hsub := sub_Icc_of_part hτ0 hτN hτ_mono
  have hT_ext : ∀ i : Fin N, ∃ T' : ℝ → ℝ, ContinuousOn T' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (T' t) t := fun i ↦
    ⟨fun t ↦ -K * (T t - Ts) + C * v i + fi i t,
      (((((hT_cont.mono (hsub i)).sub continuousOn_const).const_mul (-K)).add
        continuousOn_const).add (hfi_cont i)), fun t ht ↦ by
      have hf_c := ((hfi_cont i).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hfi_eq i hs).symm)
      simpa only [hfi_eq i ht] using hasDerivAt_exactState_of_mem_Ioo (K := K) (C := C)
        (Ts := Ts) (T0 := T0) hτ0.symm.le hτN.le hτ_mono v hf_int ht hf_c⟩
  obtain ⟨C_adj, hC_adj, hadj⟩ := abs_adjointLocalDefect_le_of_exactAdjoint (K := K) htFinal hτ0
    hτN hτ_mono hT_cont hTHat_cont hT_ext hTHat_ext hg_ext
  let G := gronwallEnvelope |K| tFinal
  refine ⟨(C_adj + C₁) * G, mul_nonneg (add_nonneg hC_adj hC₁)
    (gronwallEnvelope_nonneg (abs_nonneg K) htFinal.le), fun Nt hNt hres n hn ↦ ?_⟩
  let T_num := stateIIMRollout K C Ts T0 tFinal τ N f v Nt
  let Ψ : ℕ → ℝ → ℝ := fun j y ↦ adjointMeshCorrection K tFinal τ N g Nt (Nt - j) +
    (-K * y - (T_num (Nt - j) - THat (meshNode tFinal Nt (Nt - j))) +
      adjointForcingAt g tFinal Nt j)
  let lam := exactAdjoint K tFinal T THat g
  let y : ℕ → ℝ := fun m ↦ lam (meshNode tFinal Nt (Nt - m))
  let k := Nt - n; have hk_le : k ≤ Nt := Nat.sub_le Nt n
  have hdt0 := meshStep_nonneg htFinal.le Nt
  have hconv := scalar_euler_conv_bound (Ψ := Ψ) (y := y) (K := K) (y₀ := (0 : ℝ)) htFinal.le
    hC_adj (mul_nonneg hC₁ hdt0) hNt hk_le (by simp [y, lam, meshNode_self hNt.ne'])
    (fun m _ u v' ↦ by
      rw [show Ψ m u - Ψ m v' = (-K) * (u - v') by simp only [Ψ]; ring, abs_mul, abs_neg])
    (fun m hm ↦ by
      have hdt_ne : meshStep tFinal Nt ≠ 0 := (meshStep_pos htFinal hNt).ne'
      have hid : y m + meshStep tFinal Nt * Ψ m (y m) - y (m + 1) =
          -meshStep tFinal Nt * adjointLocalDefect K tFinal τ N T THat g Nt m +
            meshStep tFinal Nt * (T (meshNode tFinal Nt (Nt - m)) - T_num (Nt - m)) := by
        rw [adjointLocalDefect_def]; simp only [y, Ψ, show Nt - (m + 1) = Nt - m - 1 by omega]
        field_simp; ring
      rw [hid]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_nonneg hdt0]
        exact (mul_le_mul_of_nonneg_left (hadj Nt hNt hres m (lt_of_lt_of_le hm hk_le))
          hdt0).trans_eq (by ring)
      · rw [abs_mul, abs_of_nonneg hdt0, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hstate Nt hNt hres (Nt - m) (Nat.sub_le Nt m)) hdt0)
  rw [adjointIIMAtNode_def]
  have hyk : y k = lam (meshNode tFinal Nt n) := by dsimp only [y, k]; rw [Nat.sub_sub_self hn]
  rw [hyk] at hconv; exact hconv.trans_eq (by ring)

end StabilityAndConvergence

/-! ### 5. Errata Witnesses for `arXiv:2104.08649v1` -/

section ErrataWitnesses

private lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hd : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t ↦
    ((((hasDerivAt_const t 1).fun_sub (hasDerivAt_id t)).fun_add
      (((hasDerivAt_id t).pow 2).div_const 2)).fun_sub (hasDerivAt_neg t).exp).congr_deriv
      (by simp)
  have hg_mono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
      (Real.continuous_exp.comp continuous_neg)).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [g] at h0; linarith [Real.exp_zero]

/-- **Erratum 1 witness (printed Eq. 161 uses `t_n - \alpha_i`)**: for `N = 2, K = 1, C = 3,
Ts = 0, T0 = 0, f = 0, tFinal = 1`, `τ = uniformNode 1 2`, `v = ![0, 1]`, and every odd
`Nt = 2 * m + 1` (`0 < m`), the printed scheme defect at irregular step `m` (`t_m < 1/2 < t_{m+1}`)
has magnitude `≥ 3 / 2` and therefore does not converge to `0` as `Nt → ∞`. -/
theorem erratum1_printed_stateIIM_defect_ge {m : ℕ} (hm : 0 < m) :
    let Nt := 2 * m + 1
    let dt := meshStep 1 Nt
    let tm := meshNode 1 Nt m
    let tNext := meshNode 1 Nt (m + 1)
    let τ := uniformNode 1 2
    let v : Fin 2 → ℝ := ![0, 1]
    let T := exactState 1 3 0 0 τ 2 (fun _ ↦ 0) v
    3 / 2 ≤ |(T tNext - T tm) / dt -
      printedStateIIMCorrection 1 3 0 (v 1 - v 0) 0 (1 / 2) tm dt -
      (-1 * (T tm - 0) + 3 * leftControlAt τ 2 v tm + 0)| := by
  intro Nt dt tm tNext τ v T
  have hNt_pos : 0 < Nt := by omega
  have hdt_pos : 0 < dt := meshStep_pos zero_lt_one hNt_pos
  have hτ0 : τ 0 = 0 := uniformNode_zero 1 2
  have hτ1 : τ 1 = 1 / 2 := by
    simp [τ, uniformNode_def, Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply]
  have hτ2 : τ 2 = 1 := uniformNode_self (by norm_num)
  have hdt_eq : dt = 1 / ((2 * m + 1 : ℕ) : ℝ) := by simp [dt, Nt]
  have htm_pos : 0 < tm := by
    dsimp only [tm, dt]; simp only [meshNode_def, Dynamics.timeGridNode_apply, zero_add,
      ← meshStep_def]; exact mul_pos (Nat.cast_pos.mpr hm) hdt_pos
  have htm_lt : tm < 1 / 2 := by
    simp only [tm, meshNode_def, Dynamics.timeGridNode_apply, zero_add,
      Dynamics.timeGridStep_apply, sub_zero, Nt]
    rw [mul_div_assoc', mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 * (m : ℝ)) < ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have htNext_gt : 1 / 2 < tNext := by
    simp only [tNext, meshNode_def, Dynamics.timeGridNode_apply, zero_add,
      Dynamics.timeGridStep_apply, sub_zero, Nt]
    rw [mul_div_assoc', mul_one, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have : ((2 * m + 1 : ℕ) : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have htNext_lt : tNext < 1 := by
    simp only [tNext, meshNode_def, Dynamics.timeGridNode_apply, zero_add,
      Dynamics.timeGridStep_apply, sub_zero, Nt]
    rw [mul_div_assoc', mul_one, div_lt_one (by positivity)]; push_cast; exact_mod_cast (by omega :
      m + 1 < 2 * m + 1)
  have hτ_mono : MonotoneOn τ (Set.Iic 2) := (monotone_uniformNode zero_le_one 2).monotoneOn _
  have hbang0 : ∀ s ∈ Set.uIcc 0 (1 / 2 : ℝ), bangControl τ 2 v s = 0 := fun s hs ↦ by
    rw [uIcc_of_le (by norm_num)] at hs; rcases hs.1.eq_or_lt with rfl | hs0
    · simpa [hτ0] using bangControl_apply_node hτ_mono v (j := 0) (by omega)
    · rcases hs.2.eq_or_lt with rfl | hs1
      · simpa [hτ1] using bangControl_apply_node hτ_mono v (j := 1) (by omega)
      · exact (bangControl_apply_of_mem_Ioo hτ_mono v (i := (0 : Fin 2))
          (by simp only [Fin.val_zero, zero_add, hτ0, hτ1]; exact ⟨hs0, hs1⟩)).trans rfl
  have hT_tm : T tm = 0 := by
    dsimp only [T]; rw [exactState_def]
    have hsub : Set.uIcc 0 tm ⊆ Set.uIcc 0 (1 / 2 : ℝ) := by
      rw [uIcc_of_le htm_pos.le, uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right htm_lt.le
    have hint0 : ∫ s in (0 : ℝ)..tm, Real.exp s * (3 * bangControl τ 2 v s) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by rw [hbang0 s (hsub hs)]).trans (by simp)
    simp [hint0]
  have hT_next_pos : 0 < T tNext := by
    dsimp only [T]; rw [exactState_def]
    have hint_f : ∀ a b, IntervalIntegrable
        (fun s ↦ Real.exp s * (3 * bangControl τ 2 v s)) volume a b := fun a b ↦
      ((intervalIntegrable_bangControl τ 2 v a b).const_mul 3).continuousOn_mul
        Real.continuous_exp.continuousOn |>.congr fun s _ ↦ by ring
    have h0_half : ∫ s in (0 : ℝ)..(1 / 2), Real.exp s * (3 * bangControl τ 2 v s) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by rw [hbang0 s hs]).trans (by simp)
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (a := (1 / 2 : ℝ)) (b := tNext) (γ := fun s : ℝ ↦ 3 * Real.exp s)
      ((continuous_const.mul Real.continuous_exp).continuousOn)
      (fun s (hs : s ∈ Set.Ioo (min (1 / 2 : ℝ) tNext) (max (1 / 2 : ℝ) tNext) \
          ({(1 / 2 : ℝ)} : Finset ℝ)) ↦
        ((hasDerivAt_id' s).exp.const_mul 3).congr_deriv (by
          rw [min_eq_left htNext_gt.le, max_eq_right htNext_gt.le] at hs
          have hb := bangControl_apply_of_mem_Ioo hτ_mono v (i := (1 : Fin 2)) (t := s)
            (by simp only [Fin.val_one, Nat.reduceAdd, hτ1, hτ2]
                exact ⟨hs.1.1, hs.1.2.trans htNext_lt⟩)
          simp only [v, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb; rw [hb]; ring))
      (hint_f (1 / 2) tNext)
    have hpos_int : 0 < ∫ s in (1 / 2 : ℝ)..tNext, Real.exp s * (3 * bangControl τ 2 v s) := by
      rw [h_ftc]; linarith [Real.exp_lt_exp.mpr htNext_gt]
    simp only [one_mul, mul_zero, zero_add, add_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_f 0 (1 / 2))
      (hint_f (1 / 2) tNext), h0_half, zero_add]
    exact mul_pos (Real.exp_pos _) hpos_int
  have hw_tm : leftControlAt τ 2 v tm = 0 :=
    (leftControlAt_apply_of_mem_Ioc hτ_mono v (i := (0 : Fin 2)) (hτ0 ▸ htm_pos)
      (by simp only [Fin.val_zero, zero_add, hτ0, hτ1]; exact ⟨htm_pos, htm_lt.le⟩)).trans rfl
  have htm_diff : tm - 1 / 2 = -dt / 2 := by
    dsimp only [tm, dt]; simp only [meshNode_def, Dynamics.timeGridNode_apply, zero_add,
      ← meshStep_def]
    rw [show meshStep 1 Nt = dt from rfl, hdt_eq]; push_cast; field_simp; ring
  have hcorr : printedStateIIMCorrection 1 3 0 (v 1 - v 0) 0 (1 / 2) tm dt = -(3 / 2) := by
    rw [printedStateIIMCorrection_def, NumericalAnalysis.iimForwardCorrection_def,
      stateDerivJump_def, htm_diff]
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hdt_pos.ne']; ring
  rw [hT_tm, hcorr, hw_tm,
    show (T tNext - 0) / dt - -(3 / 2) - (-1 * (0 - 0) + 3 * 0 + 0) =
      T tNext / dt + 3 / 2 by ring, abs_of_pos (by positivity)]
  linarith [div_pos hT_next_pos hdt_pos]

/-- **Erratum 2 witness (printed adjoint regular equation missing overall minus sign)**: for
`N = 1, K = 1, C = 1, Ts = 0, T0 = 0, f = 0, THat = -1, g = 0, tFinal = 1, v = ![0]`,
`exactState = 0`, `exactAdjoint t = Real.exp (t - 1) - 1`, and for every `Nt ≥ 2` the printed
Section 4 regular equation defect at `n = Nt` (`t = 1`) strictly exceeds `3 / 2`
(tending to `2`). -/
theorem erratum2_printed_adjoint_regular_defect_witness {Nt : ℕ} (hNt : 2 ≤ Nt) :
    let dt := meshStep 1 Nt
    let τ := uniformNode 1 1
    let v : Fin 1 → ℝ := ![0]
    let T := exactState 1 1 0 0 τ 1 (fun _ ↦ 0) v
    let lam := exactAdjoint 1 1 T (fun _ ↦ -1) (fun _ ↦ 0)
    3 / 2 < |(lam 1 - lam (1 - dt)) / dt - (-1 * lam 1 - (T 1 - (-1)) + 0)| := by
  intro dt τ v T lam
  have hNt_pos : 0 < Nt := by omega
  have hdt_pos : 0 < dt := meshStep_pos zero_lt_one hNt_pos
  have hdt_le : dt ≤ 1 / 2 := by
    dsimp only [dt]; rw [meshStep_apply, div_le_iff₀ (Nat.cast_pos.mpr hNt_pos)]
    have : (2 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hNt
    linarith
  have hT_zero : ∀ t : ℝ, T t = 0 := fun t ↦ by
    dsimp only [T]; rw [exactState_def]
    simp [show ∀ s : ℝ, bangControl τ 1 v s = 0 from fun s ↦ by
      rw [bangControl_def, Fin.sum_univ_one]; simp [v]]
  have hlam_eq : ∀ t : ℝ, lam t = Real.exp (t - 1) - 1 := fun t ↦ by
    dsimp only [lam]; rw [exactAdjoint_def]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 1)
      (f := fun s ↦ Real.exp (-s)) (f' := fun s ↦ -Real.exp (-s))
      (fun s _ ↦ (hasDerivAt_neg s).exp.congr_deriv (by ring))
      ((Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable t 1)
    rw [intervalIntegral.integral_congr (fun s _ ↦
      show Real.exp (-1 * s) * (-1 - T s + 0) = -Real.exp (-s) by simp [hT_zero s]), hftc,
      mul_sub, ← Real.exp_add, ← Real.exp_add]
    simp [sub_eq_add_neg, add_comm]
  have hexp_le := exp_neg_le_quadratic hdt_pos.le
  have hlow : 3 / 2 < 1 + (1 - Real.exp (-dt)) / dt := by
    have h1 : 1 - dt / 2 ≤ (1 - Real.exp (-dt)) / dt := by rw [le_div_iff₀ hdt_pos]; nlinarith
    linarith
  rw [hlam_eq 1, hlam_eq (1 - dt), hT_zero 1]
  simp only [sub_self, Real.exp_zero, show (1 - dt) - 1 = -dt by ring]
  rw [show (0 - (Real.exp (-dt) - 1)) / dt - (-1 * 0 - (0 - -1) + 0) =
      1 + (1 - Real.exp (-dt)) / dt by ring, abs_of_pos (by linarith)]
  exact hlow

/-- **Erratum 2 weights mismatch**: for `Δt > 0` and `t_n - t_{n-1} = Δt`, the backward weights
`c₁ = -1 / Δt, c₂ = 1 / Δt` satisfy `c₁ + c₂ = 0` and `c₁ * (t_n - α) + c₂ * (t_{n-1} - α) = -1 ≠ 1`
(contradicting the `= 1` moment equation printed in Section 4). -/
theorem erratum2_printed_adjoint_weights_mismatch {dt tPrev tn α : ℝ}
    (hdt : 0 < dt) (hstep : tn - tPrev = dt) :
    let c₁ := -1 / dt
    let c₂ := 1 / dt
    c₁ + c₂ = 0 ∧ c₁ * (tn - α) + c₂ * (tPrev - α) = -1 ∧
      c₁ * (tn - α) + c₂ * (tPrev - α) ≠ 1 := by
  intro c₁ c₂
  have hmom : c₁ * (tn - α) + c₂ * (tPrev - α) = -1 := by
    dsimp only [c₁, c₂]; field_simp [hdt.ne']; linarith
  exact ⟨by dsimp only [c₁, c₂]; ring, hmom, by rw [hmom]; norm_num⟩

end ErrataWitnesses

end Papers.arxiv_2104_08649
