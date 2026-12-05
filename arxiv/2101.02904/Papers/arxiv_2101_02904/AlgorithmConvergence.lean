module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shuaishuai Guo, Haixia Zhang,
   Yuguang Fang, Dongfeng Yuan, "Joint Beamforming and Reflecting Design in Reconfigurable
   Intelligent Surface-Aided Multi-User Communication Systems", arXiv:2101.02904 (v1),
   https://arxiv.org/abs/2101.02904. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2101_02904.PerfectCSI
public import Papers.arxiv_2101_02904.SystemModel

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Algorithm 1 and Convergence Analysis (Perfect CSI)

This module formalizes Section III-B (Algorithm 1 and Proposition 4) and Appendix B of
Ma, Guo, Zhang, Fang, and Yuan (`arXiv:2101.02904v1`): the alternating optimization algorithm
updating `(α, W, Φ)` via closed-form and KKT-optimal updates, step-wise monotonicity of the
Lagrangian dual objective `f_{1a}` and sum-rate objective `f_1`, the uniform sum-rate upper
bound over the power-constrained beamforming ball and unit-modulus RIS torus, and convergence
plus finite-step termination of Algorithm 1.

## Main declarations

- `lagrangianDualObj_optAlpha_eq_sumRate`, `lagrangianDualObj_le_sumRate`: exact equivalence
  between `f_{1a}` at `α^{op}` and the sum-rate objective `sumRate`.
- `Algorithm1State`, `IsFeasibleState`, `algorithm1Init`, `algorithm1Step`, `algorithm1Iter`:
  Algorithm 1 state, initialization, single alternating iteration, and `i`-th iterate.
- `algorithm1_step1_monotone`, `algorithm1_step23_monotone`, `algorithm1_step45_monotone`,
  `algorithm1Step_monotone`, `algorithm1Iter_obj_monotone`, `algorithm1Iter_sumRate_monotone`:
  step-wise and iterate monotonicity of `f_{1a}` and `sumRate`.
- `uniformChannelNormSqBound`, `uniformSumRateBound`, `sumRate_le_uniformSumRateBound`: uniform
  upper bound independent of `(W, Φ)`.
- `algorithm1_converges`, `algorithm1_sumRate_converges`, `algorithm1_terminates`:
  Proposition 4 (monotone bounded convergence and finite-step termination of Algorithm 1).

## Source correspondence

- `Arxiv_MXY.tex` Section III-B (Proposition 4, Algorithm 1
  `\label{alg:SA}`/`\label{alg:algorithm1}` lines 493–513) and Appendix B (`\label{Appendix_B}`
  lines 999–1039).

## Formalization notes

None beyond the Section III-A / Appendix A notes documented in `PerfectCSI.lean` (Algorithm 1
Step 4 uses the `b_{k,k}` numerator in `optEpsilon`).
-/

public section

namespace Papers.arxiv_2101_02904

open scoped BigOperators

section ObjectiveBridges

/-- Proposition 1 bridge: substituting `α^{op} = γ` into `f_{1a}` recovers `sumRate`. -/
theorem lagrangianDualObj_optAlpha_eq_sumRate {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) :
    lagrangianDualObj G h_r σ₀Sq (optAlpha G h_r σ₀Sq w φ) w φ =
      sumRate G h_r σ₀Sq w φ := by
  rw [lagrangianDualObj_optAlpha_eq G h_r hσ w φ, sumRate_def]

/-- Upper bound `f_{1a}(α, W, Φ) ≤ f_1(W, Φ)` whenever `α_k > -1` (in particular `α_k ≥ 0`). -/
theorem lagrangianDualObj_le_sumRate {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, -1 < α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    lagrangianDualObj G h_r σ₀Sq α w φ ≤ sumRate G h_r σ₀Sq w φ := by
  calc
    lagrangianDualObj G h_r σ₀Sq α w φ ≤
        lagrangianDualObj G h_r σ₀Sq (optAlpha G h_r σ₀Sq w φ) w φ :=
      lagrangianDualObj_le_optAlpha G h_r hσ hα w φ
    _ = sumRate G h_r σ₀Sq w φ := lagrangianDualObj_optAlpha_eq_sumRate G h_r hσ w φ

/-- When `ε = optEpsilon`, the coordinate-wise phase sweep never decreases `passiveReflectingObj`,
so `guardedPhiUpdate` selects the swept vector `optPhiSweep`. -/
theorem passiveReflectingObj_le_optPhiSweep {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, 0 ≤ 1 + α k) (w : Fin K → Fin M → ℂ) {ψ : Fin N → ℂ}
    (hψ : IsUnitModulus ψ) :
    passiveReflectingObj G h_r σ₀Sq α w ψ ≤
      passiveReflectingObj G h_r σ₀Sq α w
        (optPhiSweep G h_r α w (optEpsilon G h_r σ₀Sq α w ψ) ψ) := by
  set ε := optEpsilon G h_r σ₀Sq α w ψ
  calc
    passiveReflectingObj G h_r σ₀Sq α w ψ = quadReflectingObj G h_r σ₀Sq α w ψ ε :=
      (quadReflectingObj_optEpsilon_eq G h_r hσ hα w ψ).symm
    _ ≤ quadReflectingObj G h_r σ₀Sq α w (optPhiSweep G h_r α w ε ψ) ε :=
      quadReflectingObj_le_optPhiSweep G h_r σ₀Sq α w ε hψ
    _ ≤ passiveReflectingObj G h_r σ₀Sq α w (optPhiSweep G h_r α w ε ψ) :=
      quadReflectingObj_le_passiveReflectingObj G h_r hσ hα w _ ε

end ObjectiveBridges

section Algorithm1

/-- Iteration state `(α^i, W^i, Φ^i)` of Algorithm 1 (`\label{alg:SA}`). -/
@[ext]
structure Algorithm1State (M N K : ℕ) where
  /-- Auxiliary fractional programming vector `α`. -/
  alpha : Fin K → ℝ
  /-- Active transmit beamforming vectors `w_1, ..., w_K`. -/
  w : Fin K → Fin M → ℂ
  /-- Passive RIS reflecting phase-shift vector `φ`. -/
  phi : Fin N → ℂ

/-- Feasibility invariants preserved across all iterations of Algorithm 1: `α_k ≥ 0`, BS transmit
power constraint `∑_k ‖w_k‖^2 ≤ P_T`, and RIS unit-modulus constraint `|φ_n| = 1`. -/
def IsFeasibleState {M N K : ℕ} (P_T : ℝ) (s : Algorithm1State M N K) : Prop :=
  (∀ k : Fin K, 0 ≤ s.alpha k) ∧ SatisfiesPowerConstraint P_T s.w ∧ IsUnitModulus s.phi

theorem isFeasibleState_iff {M N K : ℕ} (P_T : ℝ) (s : Algorithm1State M N K) :
    IsFeasibleState P_T s ↔
      (∀ k : Fin K, 0 ≤ s.alpha k) ∧ SatisfiesPowerConstraint P_T s.w ∧ IsUnitModulus s.phi := by
  unfold IsFeasibleState
  exact Iff.rfl

/-- Initial Algorithm 1 state from feasible `(W^0, Φ^0)` with `α^0 = optAlpha(W^0, Φ^0)`. -/
noncomputable def algorithm1Init {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w₀ : Fin K → Fin M → ℂ) (φ₀ : Fin N → ℂ) :
    Algorithm1State M N K where
  alpha := optAlpha G h_r σ₀Sq w₀ φ₀
  w := w₀
  phi := φ₀

theorem algorithm1Init_alpha {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w₀ : Fin K → Fin M → ℂ) (φ₀ : Fin N → ℂ) :
    (algorithm1Init G h_r σ₀Sq w₀ φ₀).alpha = optAlpha G h_r σ₀Sq w₀ φ₀ := by
  unfold algorithm1Init
  rfl

theorem algorithm1Init_w {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w₀ : Fin K → Fin M → ℂ) (φ₀ : Fin N → ℂ) :
    (algorithm1Init G h_r σ₀Sq w₀ φ₀).w = w₀ := by
  unfold algorithm1Init
  rfl

theorem algorithm1Init_phi {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w₀ : Fin K → Fin M → ℂ) (φ₀ : Fin N → ℂ) :
    (algorithm1Init G h_r σ₀Sq w₀ φ₀).phi = φ₀ := by
  unfold algorithm1Init
  rfl

theorem algorithm1Init_feasible {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq)
    {w₀ : Fin K → Fin M → ℂ} (hw₀ : SatisfiesPowerConstraint P_T w₀)
    {φ₀ : Fin N → ℂ} (hφ₀ : IsUnitModulus φ₀) :
    IsFeasibleState P_T (algorithm1Init G h_r σ₀Sq w₀ φ₀) := by
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rw [algorithm1Init_alpha]
    exact optAlpha_nonneg G h_r hσ w₀ φ₀ k
  · rw [algorithm1Init_w]; exact hw₀
  · rw [algorithm1Init_phi]; exact hφ₀

/-- One outer iteration of Algorithm 1 (`\label{alg:SA}` Steps 1–5):
1. Update `α` by `optAlpha`.
2. Update `β` by `optBeta`.
3. Update `W` by `optBeamformingUpdate`.
4. Update `ε` by `optEpsilon` on `ψ = star φ`.
5. Sweep coordinates via `optPhiSweep` with the monotonicity guard `guardedPhiUpdate`, then
   conjugate back `φ' = star ψ'`. -/
noncomputable def algorithm1Step {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hP : 0 < P_T)
    (s : Algorithm1State M N K) : Algorithm1State M N K :=
  let α₁ := optAlpha G h_r σ₀Sq s.w s.phi
  let h₁ := equivChannel G h_r s.phi
  let β₁ := optBeta h₁ σ₀Sq α₁ s.w
  let w₁ := optBeamformingUpdate h₁ hP α₁ β₁
  let ψ₀ := star s.phi
  let ε₁ := optEpsilon G h_r σ₀Sq α₁ w₁ ψ₀
  let ψCand := optPhiSweep G h_r α₁ w₁ ε₁ ψ₀
  let ψ₁ := guardedPhiUpdate G h_r σ₀Sq α₁ w₁ ψ₀ ψCand
  ⟨α₁, w₁, star ψ₁⟩

theorem algorithm1Step_alpha {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hP : 0 < P_T)
    (s : Algorithm1State M N K) :
    (algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s).alpha = optAlpha G h_r σ₀Sq s.w s.phi := by
  unfold algorithm1Step
  rfl

theorem algorithm1Step_w {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hP : 0 < P_T)
    (s : Algorithm1State M N K) :
    (algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s).w =
      optBeamformingUpdate (equivChannel G h_r s.phi) hP
        (optAlpha G h_r σ₀Sq s.w s.phi)
        (optBeta (equivChannel G h_r s.phi) σ₀Sq (optAlpha G h_r σ₀Sq s.w s.phi) s.w) := by
  unfold algorithm1Step
  rfl

theorem algorithm1Step_phi {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hP : 0 < P_T)
    (s : Algorithm1State M N K) :
    (algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s).phi =
      let α₁ := optAlpha G h_r σ₀Sq s.w s.phi
      let w₁ := (algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s).w
      let ψ₀ := star s.phi
      let ε₁ := optEpsilon G h_r σ₀Sq α₁ w₁ ψ₀
      star (guardedPhiUpdate G h_r σ₀Sq α₁ w₁ ψ₀ (optPhiSweep G h_r α₁ w₁ ε₁ ψ₀)) := by
  unfold algorithm1Step
  rfl

private lemma isUnitModulus_star {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    IsUnitModulus (star φ) := by
  rw [isUnitModulus_iff] at hφ ⊢
  intro n
  rw [Pi.star_apply, norm_star, hφ n]

/-- `algorithm1Step` preserves all feasibility constraints `(α ≥ 0, power, unit modulus)`. -/
theorem algorithm1Step_feasible {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s : Algorithm1State M N K} (hs : IsFeasibleState P_T s) :
    IsFeasibleState P_T (algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s) := by
  rcases hs with ⟨_, _, hφ⟩
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rw [algorithm1Step_alpha]
    exact optAlpha_nonneg G h_r hσ s.w s.phi k
  · rw [algorithm1Step_w]
    exact ((isOptimalBeamformingUpdate_iff _ _ _ _ _).mp
      (optBeamformingUpdate_spec _ hP _ _)).1
  · rw [algorithm1Step_phi]
    refine isUnitModulus_star ?_
    refine isUnitModulus_guardedPhiUpdate _ _ _ _ _ (isUnitModulus_star hφ) ?_
    exact isUnitModulus_optPhiSweep _ _ _ _ _ (isUnitModulus_star hφ)

/-- Sequence of iterates `(α^i, W^i, Φ^i)` produced by Algorithm 1 from initial state `s₀`. -/
noncomputable def algorithm1Iter {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 < P_T)
    (s₀ : Algorithm1State M N K) : ℕ → Algorithm1State M N K
  | 0 => s₀
  | i + 1 => algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP (algorithm1Iter G h_r σ₀Sq hP s₀ i)

@[simp]
theorem algorithm1Iter_zero {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 < P_T)
    (s₀ : Algorithm1State M N K) :
    algorithm1Iter G h_r σ₀Sq hP s₀ 0 = s₀ := by
  unfold algorithm1Iter
  rfl

@[simp]
theorem algorithm1Iter_succ {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 < P_T)
    (s₀ : Algorithm1State M N K) (i : ℕ) :
    algorithm1Iter G h_r σ₀Sq hP s₀ (i + 1) =
      algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP (algorithm1Iter G h_r σ₀Sq hP s₀ i) := by
  rfl

theorem algorithm1Iter_feasible {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) (i : ℕ) :
    IsFeasibleState P_T (algorithm1Iter G h_r σ₀Sq hP s₀ i) := by
  induction i with
  | zero => exact hs₀
  | succ i ih => exact algorithm1Step_feasible G h_r hσ hP ih

end Algorithm1

section MonotonicityAndConvergence

/-- Appendix B Step 1 monotonicity: updating `α` increases `f_{1a}`. -/
theorem algorithm1_step1_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s : Algorithm1State M N K} (hs : IsFeasibleState P_T s) :
    lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi ≤
      lagrangianDualObj G h_r σ₀Sq (algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s).alpha s.w s.phi := by
  rw [algorithm1Step_alpha]
  have hα : ∀ k : Fin K, -1 < s.alpha k := fun k ↦ by linarith [hs.1 k]
  exact lagrangianDualObj_le_optAlpha G h_r hσ hα s.w s.phi

/-- Appendix B Steps 2–3 monotonicity: updating `W` increases `f_{1a}` for fixed `α_1` and `φ`. -/
theorem algorithm1_step23_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s : Algorithm1State M N K} (hs : IsFeasibleState P_T s) :
    let s₁ := algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s
    lagrangianDualObj G h_r σ₀Sq s₁.alpha s.w s.phi ≤
      lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s.phi := by
  intro s₁
  have hs₁_alpha : s₁.alpha = optAlpha G h_r σ₀Sq s.w s.phi := algorithm1Step_alpha G h_r hP s
  have hα : ∀ k : Fin K, 0 ≤ 1 + s₁.alpha k := fun k ↦ by
    rw [hs₁_alpha]
    linarith [optAlpha_nonneg G h_r hσ s.w s.phi k]
  set h := equivChannel G h_r s.phi
  set β₁ := optBeta h σ₀Sq s₁.alpha s.w
  rw [lagrangianDualObj_def, lagrangianDualObj_def,
    lagrangianDualObjOfChannels_eq_add_fracBeamformingObj h hσ s₁.alpha s.w,
    lagrangianDualObjOfChannels_eq_add_fracBeamformingObj h hσ s₁.alpha s₁.w]
  refine add_le_add (le_refl _) ?_
  calc
    fracBeamformingObj h σ₀Sq s₁.alpha s.w =
        quadBeamformingObj h σ₀Sq s₁.alpha s.w β₁ :=
      (quadBeamformingObj_optBeta_eq h hσ hα s.w).symm
    _ ≤ quadBeamformingObj h σ₀Sq s₁.alpha s₁.w β₁ := by
      refine quadBeamformingObj_le_of_isOptimalBeamformingUpdate h σ₀Sq P_T s₁.alpha β₁ hs.2.1 ?_
      have hs₁_w : s₁.w = optBeamformingUpdate h hP s₁.alpha β₁ := by
        dsimp only [s₁, β₁, h]
        rw [algorithm1Step_w, hs₁_alpha]
      rw [hs₁_w]
      exact optBeamformingUpdate_spec h hP s₁.alpha β₁
    _ ≤ fracBeamformingObj h σ₀Sq s₁.alpha s₁.w :=
      quadBeamformingObj_le_fracBeamformingObj h hσ hα s₁.w β₁

/-- Appendix B Steps 4–5 monotonicity: updating `φ` increases `f_{1a}` for fixed `α_1` and `w_1`. -/
theorem algorithm1_step45_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    (s : Algorithm1State M N K) :
    let s₁ := algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s
    lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s.phi ≤
      lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s₁.phi := by
  intro s₁
  rw [lagrangianDualObj_def, lagrangianDualObj_def,
    lagrangianDualObjOfChannels_eq_add_fracBeamformingObj _ hσ s₁.alpha s₁.w,
    lagrangianDualObjOfChannels_eq_add_fracBeamformingObj _ hσ s₁.alpha s₁.w,
    fracBeamformingObj_equivChannel_eq_passiveReflectingObj,
    fracBeamformingObj_equivChannel_eq_passiveReflectingObj]
  refine add_le_add (le_refl _) ?_
  have hs₁_phi : star s₁.phi =
      guardedPhiUpdate G h_r σ₀Sq s₁.alpha s₁.w (star s.phi)
        (optPhiSweep G h_r s₁.alpha s₁.w
          (optEpsilon G h_r σ₀Sq s₁.alpha s₁.w (star s.phi)) (star s.phi)) := by
    dsimp only [s₁]
    rw [algorithm1Step_phi, algorithm1Step_alpha, star_star]
  rw [hs₁_phi]
  exact passiveReflectingObj_le_guardedPhiUpdate G h_r σ₀Sq s₁.alpha s₁.w (star s.phi) _

/-- Single outer-iteration monotonicity of `f_{1a}` in Algorithm 1. -/
theorem algorithm1Step_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s : Algorithm1State M N K} (hs : IsFeasibleState P_T s) :
    let s₁ := algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s
    lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi ≤
      lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s₁.phi := by
  intro s₁
  calc
    lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi ≤
        lagrangianDualObj G h_r σ₀Sq s₁.alpha s.w s.phi :=
      algorithm1_step1_monotone G h_r hσ hP hs
    _ ≤ lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s.phi :=
      algorithm1_step23_monotone G h_r hσ hP hs
    _ ≤ lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s₁.phi :=
      algorithm1_step45_monotone G h_r hσ hP s

/-- Monotonicity of the sequence `i ↦ f_{1a}(α^i, W^i, Φ^i)` generated by Algorithm 1. -/
theorem algorithm1Iter_obj_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) :
    Monotone fun i : ℕ ↦
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [algorithm1Iter_succ]
  exact algorithm1Step_monotone G h_r hσ hP (algorithm1Iter_feasible G h_r hσ hP hs₀ i)

/-- Single outer-iteration monotonicity of the actual sum-rate objective `f_1(W^i, Φ^i)`. -/
theorem algorithm1Step_sumRate_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s : Algorithm1State M N K} (hs : IsFeasibleState P_T s) :
    let s₁ := algorithm1Step G h_r (σ₀Sq := σ₀Sq) hP s
    sumRate G h_r σ₀Sq s.w s.phi ≤ sumRate G h_r σ₀Sq s₁.w s₁.phi := by
  intro s₁
  have hs₁_alpha : s₁.alpha = optAlpha G h_r σ₀Sq s.w s.phi := algorithm1Step_alpha G h_r hP s
  have hα₁ : ∀ k : Fin K, -1 < s₁.alpha k := fun k ↦ by
    rw [hs₁_alpha]
    linarith [optAlpha_nonneg G h_r hσ s.w s.phi k]
  calc
    sumRate G h_r σ₀Sq s.w s.phi =
        lagrangianDualObj G h_r σ₀Sq (optAlpha G h_r σ₀Sq s.w s.phi) s.w s.phi :=
      (lagrangianDualObj_optAlpha_eq_sumRate G h_r hσ s.w s.phi).symm
    _ = lagrangianDualObj G h_r σ₀Sq s₁.alpha s.w s.phi := by rw [hs₁_alpha]
    _ ≤ lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s.phi :=
      algorithm1_step23_monotone G h_r hσ hP hs
    _ ≤ lagrangianDualObj G h_r σ₀Sq s₁.alpha s₁.w s₁.phi :=
      algorithm1_step45_monotone G h_r hσ hP s
    _ ≤ sumRate G h_r σ₀Sq s₁.w s₁.phi :=
      lagrangianDualObj_le_sumRate G h_r hσ hα₁ s₁.w s₁.phi

/-- Monotonicity of the sum-rate sequence `i ↦ f_1(W^i, Φ^i)` generated by Algorithm 1. -/
theorem algorithm1Iter_sumRate_monotone {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) :
    Monotone fun i : ℕ ↦
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      sumRate G h_r σ₀Sq s.w s.phi := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [algorithm1Iter_succ]
  exact algorithm1Step_sumRate_monotone G h_r hσ hP (algorithm1Iter_feasible G h_r hσ hP hs₀ i)

/-- Uniform upper bound on `‖h_k(φ)‖^2` over all unit-modulus RIS vectors `φ`. -/
noncomputable def uniformChannelNormSqBound {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (k : Fin K) : ℝ :=
  ∑ m : Fin M, (∑ n : Fin N, ‖G m n‖ * ‖h_r k n‖) ^ 2

theorem uniformChannelNormSqBound_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (k : Fin K) :
    uniformChannelNormSqBound G h_r k = ∑ m : Fin M, (∑ n : Fin N, ‖G m n‖ * ‖h_r k n‖) ^ 2 := by
  unfold uniformChannelNormSqBound
  rfl

theorem uniformChannelNormSqBound_nonneg {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (k : Fin K) :
    0 ≤ uniformChannelNormSqBound G h_r k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vecNormSq_equivChannel_le {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) (k : Fin K) :
    vecNormSq (equivChannel G h_r φ k) ≤ uniformChannelNormSqBound G h_r k := by
  rw [vecNormSq_def, uniformChannelNormSqBound_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [equivChannel_apply]
  have h1 : ‖∑ n : Fin N, G m n * star (φ n) * h_r k n‖ ≤
      ∑ n : Fin N, ‖G m n‖ * ‖h_r k n‖ := by
    calc
      ‖∑ n : Fin N, G m n * star (φ n) * h_r k n‖ ≤
          ∑ n : Fin N, ‖G m n * star (φ n) * h_r k n‖ := norm_sum_le _ _
      _ = ∑ n : Fin N, ‖G m n‖ * ‖h_r k n‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star, (isUnitModulus_iff φ).mp hφ n, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Uniform upper bound on `f_1(W, Φ)` over all feasible `(W, Φ)`. -/
noncomputable def uniformSumRateBound {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq P_T : ℝ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + uniformChannelNormSqBound G h_r k * P_T / σ₀Sq)

theorem uniformSumRateBound_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq P_T : ℝ) :
    uniformSumRateBound G h_r σ₀Sq P_T =
      ∑ k : Fin K, Real.log (1 + uniformChannelNormSqBound G h_r k * P_T / σ₀Sq) := by
  unfold uniformSumRateBound
  rfl

/-- Uniform upper bound on `sumRate G h_r σ₀Sq w φ` for all power-feasible `w` and unit-modulus
`φ` (Appendix B). -/
theorem sumRate_le_uniformSumRateBound {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T)
    {w : Fin K → Fin M → ℂ} (hw : SatisfiesPowerConstraint P_T w)
    {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    sumRate G h_r σ₀Sq w φ ≤ uniformSumRateBound G h_r σ₀Sq P_T := by
  calc
    sumRate G h_r σ₀Sq w φ ≤
        ∑ k : Fin K, Real.log (1 + sinrMaxBound G h_r σ₀Sq P_T φ k) :=
      sumRate_le_maxBound G h_r hσ hw φ
    _ ≤ uniformSumRateBound G h_r σ₀Sq P_T := by
      rw [uniformSumRateBound_def]
      refine Finset.sum_le_sum fun k _ ↦ Real.log_le_log ?_ ?_
      · have hs : 0 ≤ sinrMaxBound G h_r σ₀Sq P_T φ k := by
          rw [sinrMaxBound_def]
          exact div_nonneg (mul_nonneg (vecNormSq_nonneg _) hP) (le_of_lt hσ)
        linarith
      · rw [sinrMaxBound_def]
        have hbd := vecNormSq_equivChannel_le G h_r hφ k
        linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbd hP) (le_of_lt hσ)]

theorem algorithm1Iter_obj_bddAbove {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) :
    BddAbove (Set.range fun i : ℕ ↦
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi) := by
  refine ⟨uniformSumRateBound G h_r σ₀Sq P_T, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hsi := algorithm1Iter_feasible G h_r hσ hP hs₀ i
  have hα : ∀ k : Fin K, -1 < (algorithm1Iter G h_r σ₀Sq hP s₀ i).alpha k := fun k ↦ by
    linarith [hsi.1 k]
  calc
    lagrangianDualObj G h_r σ₀Sq (algorithm1Iter G h_r σ₀Sq hP s₀ i).alpha
        (algorithm1Iter G h_r σ₀Sq hP s₀ i).w (algorithm1Iter G h_r σ₀Sq hP s₀ i).phi ≤
        sumRate G h_r σ₀Sq (algorithm1Iter G h_r σ₀Sq hP s₀ i).w
          (algorithm1Iter G h_r σ₀Sq hP s₀ i).phi :=
      lagrangianDualObj_le_sumRate G h_r hσ hα _ _
    _ ≤ uniformSumRateBound G h_r σ₀Sq P_T :=
      sumRate_le_uniformSumRateBound G h_r hσ (le_of_lt hP) hsi.2.1 hsi.2.2

theorem algorithm1Iter_sumRate_bddAbove {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) :
    BddAbove (Set.range fun i : ℕ ↦
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      sumRate G h_r σ₀Sq s.w s.phi) := by
  refine ⟨uniformSumRateBound G h_r σ₀Sq P_T, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hsi := algorithm1Iter_feasible G h_r hσ hP hs₀ i
  exact sumRate_le_uniformSumRateBound G h_r hσ (le_of_lt hP) hsi.2.1 hsi.2.2

/-- Proposition 4 (convergence of Algorithm 1, Appendix B): the Lagrangian dual objective sequence
`i ↦ f_{1a}(α^i, W^i, Φ^i)` converges to its finite supremum. -/
theorem algorithm1_converges {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) :
    ∃ L : ℝ, Filter.Tendsto (fun i : ℕ ↦
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi) Filter.atTop (nhds L) := by
  let f : ℕ → ℝ := fun i ↦
    let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
    lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi
  have hmono : Monotone f := algorithm1Iter_obj_monotone G h_r hσ hP hs₀
  have hbdd : BddAbove (Set.range f) := algorithm1Iter_obj_bddAbove G h_r hσ hP hs₀
  exact ⟨⨆ i, f i, tendsto_atTop_ciSup hmono hbdd⟩

/-- Proposition 4 (sum-rate convergence): the sum-rate objective sequence `i ↦ f_1(W^i, Φ^i)`
generated by Algorithm 1 converges to a finite limit. -/
theorem algorithm1_sumRate_converges {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) :
    ∃ L : ℝ, Filter.Tendsto (fun i : ℕ ↦
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      sumRate G h_r σ₀Sq s.w s.phi) Filter.atTop (nhds L) := by
  let f : ℕ → ℝ := fun i ↦
    let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
    sumRate G h_r σ₀Sq s.w s.phi
  have hmono : Monotone f := algorithm1Iter_sumRate_monotone G h_r hσ hP hs₀
  have hbdd : BddAbove (Set.range f) := algorithm1Iter_sumRate_bddAbove G h_r hσ hP hs₀
  exact ⟨⨆ i, f i, tendsto_atTop_ciSup hmono hbdd⟩

/-- Finite-step termination of Algorithm 1 under threshold `τ > 0`: for any threshold `τ > 0`,
there exists an iteration index `i` where `f_{1a}(s_{i+1}) - f_{1a}(s_i) ≤ τ`. -/
theorem algorithm1_terminates {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 < P_T)
    {s₀ : Algorithm1State M N K} (hs₀ : IsFeasibleState P_T s₀) {τ : ℝ} (hτ : 0 < τ) :
    ∃ i : ℕ,
      let s := algorithm1Iter G h_r σ₀Sq hP s₀ i
      let s' := algorithm1Iter G h_r σ₀Sq hP s₀ (i + 1)
      lagrangianDualObj G h_r σ₀Sq s'.alpha s'.w s'.phi -
        lagrangianDualObj G h_r σ₀Sq s.alpha s.w s.phi ≤ τ := by
  rcases algorithm1_converges G h_r hσ hP hs₀ with ⟨L, hL⟩
  rw [Metric.tendsto_atTop] at hL
  rcases hL (τ / 2) (half_pos hτ) with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  have h0 := abs_lt.mp (hN₀ N₀ le_rfl)
  have h1 := abs_lt.mp (hN₀ (N₀ + 1) (Nat.le_succ N₀))
  linarith

end MonotonicityAndConvergence

end Papers.arxiv_2101_02904
