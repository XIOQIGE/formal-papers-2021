module

public import Papers.arxiv_2101_04485.BenchmarkBridge

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases

/-!
# Finite-Step Co-Simulation Bridge and Jacobian Discrepancy Analysis

Connects the concrete ODE step integrators `Papers.«arxiv-2101.04485».sys1ExtendedStep` and
`Papers.«arxiv-2101.04485».sys2ExtendedStep` (Section 5.2 of Y. Eguillon, B. Lacabanne, and
D. Tromeur-Dervout, *IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc*,
`arXiv:2101.04485v1`) directly to the stateful worker evaluator
`Papers.«arxiv-2101.04485».zetaEval`, `Papers.«arxiv-2101.04485».jfmCallback`, and
`Papers.«arxiv-2101.04485».fixedPointCallback`.

## Main declarations

- **Coordinate adapters and finite-step callback composition**:
  `Papers.«arxiv-2101.04485».testCaseCoordToIn`,
  `Papers.«arxiv-2101.04485».testCaseCoordFromIn`,
  `Papers.«arxiv-2101.04485».testCaseStepZeta`,
  `Papers.«arxiv-2101.04485».testCaseStepZeta_replay_eq_instant`,
  `Papers.«arxiv-2101.04485».jfmCallback_testCaseStepZeta_eq_zero_iff`.
- **Exact cubic Hermite integration for $(S_2)$**:
  `Papers.«arxiv-2101.04485».cubicHermiteAntideriv`,
  `Papers.«arxiv-2101.04485».sys2ExtendedStep_cubicHermiteVec_out_one`.
- **Finite-step $x_C$ sensitivity and Eq. (33) erratum**:
  `Papers.«arxiv-2101.04485».fixedPointCallback_testCaseStepZeta_xC_eq`,
  `Papers.«arxiv-2101.04485».hasFDerivAt_testCaseStepZeta_xC`,
  `Papers.«arxiv-2101.04485».erratum_finiteStep_xC_sensitivity_ne`,
  `Papers.«arxiv-2101.04485».erratum_finiteStep_jacobian_ne_fixedPointJacobian`,
  `Papers.«arxiv-2101.04485».erratum_finiteStep_defaultParams_witness`,
  `Papers.«arxiv-2101.04485».tendsto_finiteStep_xC_sensitivities_zero`.

## Source correspondence

- Section 5.2 (Eqs. (30)–(32)):
  `Papers.«arxiv-2101.04485».testCaseStepZeta`,
  `Papers.«arxiv-2101.04485».testCaseStepZeta_replay_eq_instant`,
  `Papers.«arxiv-2101.04485».jfmCallback_testCaseStepZeta_eq_zero_iff`.
- Section 5.2 (Eq. (33), lines 1074–1097):
  `Papers.«arxiv-2101.04485».sys2ExtendedStep_cubicHermiteVec_out_one`,
  `Papers.«arxiv-2101.04485».fixedPointCallback_testCaseStepZeta_xC_eq`,
  `Papers.«arxiv-2101.04485».hasFDerivAt_testCaseStepZeta_xC`,
  `Papers.«arxiv-2101.04485».erratum_finiteStep_xC_sensitivity_ne`,
  `Papers.«arxiv-2101.04485».erratum_finiteStep_jacobian_ne_fixedPointJacobian`,
  `Papers.«arxiv-2101.04485».erratum_finiteStep_defaultParams_witness`,
  `Papers.«arxiv-2101.04485».tendsto_finiteStep_xC_sensitivities_zero`.

## Formalization notes

In `arXiv:2101.04485v1` (Eq. (33), lines 1074–1097), the
displayed matrix `fixedPointJacobian p L` has zero entries in row 3 (corresponding to `x_C`) and
in the top-right $3 \times 3$ block (`∂y_C/∂(dy_C)`). That matrix is the exact Jacobian of the
instantaneous / $\delta t \to 0$ frozen-state feedthrough map `testCaseInstantZeta`
(`hasFDerivAt_testCaseFixedPoint_outCoords`), whereas for the finite-step operator $\Psi_\tau$
(`testCaseStepZeta`, backed by `zetaEval`, `sys1ExtendedStep`, and `sys2ExtendedStep`) on any
replay macro-step $\tau$ of length $h > 0$, ODE integration in $(S_2)$ yields
$\partial x_C / \partial f_C = h / (2 D_D) \neq 0$ and
$\partial x_C / \partial \dot{f}_C = -h^2 / (12 D_D) \neq 0$
(`erratum_finiteStep_xC_sensitivity_ne`, `erratum_finiteStep_jacobian_ne_fixedPointJacobian`,
`erratum_finiteStep_defaultParams_witness`), which vanish as $h \to 0$
(`tendsto_finiteStep_xC_sensitivities_zero`).
-/

namespace Papers.arxiv_2101_04485

open Matrix

public section

/-! ### 1. Finite-step `zetaEval` composition for the test case -/

/-- Finite-step extended-output evaluator $\zeta$ for the two test-case subsystems, routing
`(S₁)` and `(S₂)` through `zetaEval` with `sys1ExtendedStep` and `sys2ExtendedStep`. -/
noncomputable def testCaseStepZeta (p : TestCaseParams) (fL : ℝ → ℝ) (hfL : Continuous fL)
    (tInit tEnd : ℝ) (τ : MacroStep tInit tEnd)
    (w₁ : WorkerState tInit tEnd 2 2) (w₂ : WorkerState tInit tEnd 1 1) :
    ∀ k : Fin 2, (Fin (testCaseInDims k) → ℝ) → (Fin (testCaseInDims k) → ℝ) →
      (Fin (testCaseOutDims k) → ℝ) × (Fin (testCaseOutDims k) → ℝ)
  | 0 => fun u₁ du₁ ↦
      (zetaEval (sys1ExtendedStep p fL hfL tInit tEnd) τ w₁ (u₁, du₁)).1
  | 1 => fun u₂ du₂ ↦
      (zetaEval (sys2ExtendedStep p tInit tEnd) τ w₂ (u₂, du₂)).1

private lemma contDiff_replayInputVec {tInit tEnd : ℝ} {nIn : ℕ}
    (τ : MacroStep tInit tEnd) (uLeft duLeft u₁ du₁ : Fin nIn → ℝ) :
    ContDiff ℝ ⊤ (replayInputVec τ uLeft duLeft u₁ du₁) := by
  rw [replayInputVec_def]
  split_ifs
  · exact contDiff_firstStepReplayVec τ.tStart τ.tStop uLeft u₁ du₁
  · exact contDiff_cubicHermiteVec τ.tStart τ.tStop uLeft duLeft u₁ du₁

private lemma replayInputVec_right {tInit tEnd : ℝ} {nIn : ℕ}
    (τ : MacroStep tInit tEnd) (uLeft duLeft u₁ du₁ : Fin nIn → ℝ) :
    replayInputVec τ uLeft duLeft u₁ du₁ τ.tStop = u₁ := by
  rw [replayInputVec_def]
  split_ifs
  · exact firstStepReplayVec_right τ.tStart τ.tStop uLeft u₁ du₁
  · exact cubicHermiteVec_right (ne_of_lt τ.tStart_lt) uLeft duLeft u₁ du₁

private lemma fderiv_replayInputVec_right {tInit tEnd : ℝ} {nIn : ℕ}
    (τ : MacroStep tInit tEnd) (uLeft duLeft u₁ du₁ : Fin nIn → ℝ) :
    fderiv ℝ (replayInputVec τ uLeft duLeft u₁ du₁) τ.tStop 1 = du₁ := by
  have hd : HasDerivAt (replayInputVec τ uLeft duLeft u₁ du₁) du₁ τ.tStop := by
    rw [replayInputVec_def]
    split_ifs
    · exact hasDerivAt_firstStepReplayVec_right τ.tStart τ.tStop uLeft u₁ du₁
    · exact hasDerivAt_cubicHermiteVec_right (ne_of_lt τ.tStart_lt) uLeft duLeft u₁ du₁
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- On any replay call (`w₁.prevStep = some τ` and `w₂.prevStep = some τ`), the finite-step
evaluator `testCaseStepZeta` evaluated at `(u₁, du₁)` and `(u₂, du₂)` equals the instantaneous
evaluator `testCaseInstantZeta` at the ODE end-states `(x₁End, x₂End)` reached at `τ.tStop`. -/
theorem testCaseStepZeta_replay_eq_instant (p : TestCaseParams) (fL : ℝ → ℝ)
    (hfL : Continuous fL) (tInit tEnd : ℝ) {τ : MacroStep tInit tEnd}
    {w₁ : WorkerState tInit tEnd 2 2} {w₂ : WorkerState tInit tEnd 1 1}
    (h₁ : w₁.prevStep = some τ) (h₂ : w₂.prevStep = some τ)
    (u₁ du₁ : Fin 2 → ℝ) (u₂ du₂ : Fin 1 → ℝ) :
    let u₁Traj := replayInputVec τ w₁.uLeft w₁.duLeft u₁ du₁
    let u₂Traj := replayInputVec τ w₂.uLeft w₂.duLeft u₂ du₂
    let x₁End :=
      (sys1ExtendedStep p fL hfL tInit tEnd τ u₁Traj w₁.xCkpt).2
    let x₂End :=
      (sys2ExtendedStep p tInit tEnd τ u₂Traj w₂.xCkpt).2
    testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂ 0 u₁ du₁ =
      testCaseInstantZeta p (fL τ.tStop) x₁End x₂End 0 u₁ du₁ ∧
    testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂ 1 u₂ du₂ =
      testCaseInstantZeta p (fL τ.tStop) x₁End x₂End 1 u₂ du₂ := by
  have hr₁ := (zetaEval_replay_preserves_ckpt (sys1ExtendedStep p fL hfL tInit tEnd) h₁
    (u₁, du₁)).1
  have hr₂ := (zetaEval_replay_preserves_ckpt (sys2ExtendedStep p tInit tEnd) h₂ (u₂, du₂)).1
  have hu₁ : ContDiff ℝ ⊤ (replayInputVec τ w₁.uLeft w₁.duLeft u₁ du₁) :=
    contDiff_replayInputVec τ w₁.uLeft w₁.duLeft u₁ du₁
  have hu₂ : ContDiff ℝ ⊤ (replayInputVec τ w₂.uLeft w₂.duLeft u₂ du₂) :=
    contDiff_replayInputVec τ w₂.uLeft w₂.duLeft u₂ du₂
  have hval₁ := replayInputVec_right τ w₁.uLeft w₁.duLeft u₁ du₁
  have hder₁ := fderiv_replayInputVec_right τ w₁.uLeft w₁.duLeft u₁ du₁
  have hval₂ := replayInputVec_right τ w₂.uLeft w₂.duLeft u₂ du₂
  have hder₂ := fderiv_replayInputVec_right τ w₂.uLeft w₂.duLeft u₂ du₂
  dsimp only [testCaseStepZeta]
  rw [hr₁, hr₂]
  constructor
  · rw [sys1ExtendedStep_of_contDiff p fL hfL tInit tEnd τ hu₁ w₁.xCkpt,
      testCaseInstantZeta_zero, hval₁, hder₁]
  · rw [sys2ExtendedStep_of_contDiff p tInit tEnd τ hu₂ w₂.xCkpt,
      testCaseInstantZeta_one, hval₂, hder₂]

/-- Zeros of the genuine finite-step JFM callback `jfmCallback testCasePhiMatrix
(testCaseStepZeta ...)` on any replay step satisfy the coupled algebraic loop equations
(`algebraicLoop_unique_iff`) and time-derivative equations at the reached ODE end-states
`(x₁End, x₂End)` at `τ.tStop`. -/
theorem jfmCallback_testCaseStepZeta_eq_zero_iff (p : TestCaseParams) (fL : ℝ → ℝ)
    (hfL : Continuous fL) (tInit tEnd : ℝ) {τ : MacroStep tInit tEnd}
    {w₁ : WorkerState tInit tEnd 2 2} {w₂ : WorkerState tInit tEnd 1 1}
    (h₁ : w₁.prevStep = some τ) (h₂ : w₂.prevStep = some τ)
    (vC xC fC dvC dxC dfC : ℝ) :
    let u₁Traj := replayInputVec τ w₁.uLeft w₁.duLeft ![vC, xC] ![dvC, dxC]
    let u₂Traj := replayInputVec τ w₂.uLeft w₂.duLeft ![fC] ![dfC]
    let x₁End := (sys1ExtendedStep p fL hfL tInit tEnd τ u₁Traj w₁.xCkpt).2
    let x₂End := (sys2ExtendedStep p tInit tEnd τ u₂Traj w₂.xCkpt).2
    jfmCallback testCasePhiMatrix (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂)
        (toTestCaseIn ![vC, xC, fC], toTestCaseIn ![dvC, dxC, dfC]) = 0 ↔
      (fC = (p.dD / (p.dD + p.dSD)) * (p.dSD * x₁End 0 + p.kSD * (x₁End 1 - x₂End 0)) ∧
        vC = (1 / (p.dD + p.dSD)) * (p.dSD * x₁End 0 + p.kSD * (x₁End 1 - x₂End 0)) ∧
        xC = x₂End 0 ∧
        (![dfC] : Fin 1 → ℝ) =
          sys1C p *ᵥ (sys1A p *ᵥ x₁End + sys1B p *ᵥ ![vC, xC] + ![fL τ.tStop / p.mL, 0]) +
            sys1D p *ᵥ ![dvC, dxC] ∧
        (![dvC, dxC] : Fin 2 → ℝ) =
          sys2C p *ᵥ (sys2A p *ᵥ x₂End + sys2B p *ᵥ ![fC]) + sys2D p *ᵥ ![dfC]) := by
  dsimp only
  set u₁Traj := replayInputVec τ w₁.uLeft w₁.duLeft ![vC, xC] ![dvC, dxC]
  set u₂Traj := replayInputVec τ w₂.uLeft w₂.duLeft ![fC] ![dfC]
  set x₁End := (sys1ExtendedStep p fL hfL tInit tEnd τ u₁Traj w₁.xCkpt).2
  set x₂End := (sys2ExtendedStep p tInit tEnd τ u₂Traj w₂.xCkpt).2
  have hstep := testCaseStepZeta_replay_eq_instant p fL hfL tInit tEnd h₁ h₂
    ![vC, xC] ![dvC, dxC] ![fC] ![dfC]
  have hoff_in : blockOffset testCaseInDims 1 = 2 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
    simp [blockOffset_zero, testCaseInDims_zero]
  have hr0 : restrictVec testCaseInDims 0 (toTestCaseIn ![vC, xC, fC]) = ![vC, xC] := by
    ext j; fin_cases j <;> (simp [toTestCaseIn_apply, blockOffset_zero]; rfl)
  have hr1 : restrictVec testCaseInDims 1 (toTestCaseIn ![vC, xC, fC]) = ![fC] := by
    ext j; fin_cases j; simp [toTestCaseIn_apply, hoff_in]; rfl
  have hdr0 : restrictVec testCaseInDims 0 (toTestCaseIn ![dvC, dxC, dfC]) = ![dvC, dxC] := by
    ext j; fin_cases j <;> (simp [toTestCaseIn_apply, blockOffset_zero]; rfl)
  have hdr1 : restrictVec testCaseInDims 1 (toTestCaseIn ![dvC, dxC, dfC]) = ![dfC] := by
    ext j; fin_cases j; simp [toTestCaseIn_apply, hoff_in]; rfl
  have hcb_eq :
      fixedPointCallback testCasePhiMatrix (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂)
          (toTestCaseIn ![vC, xC, fC], toTestCaseIn ![dvC, dxC, dfC]) =
        fixedPointCallback testCasePhiMatrix
          (testCaseInstantZeta p (fL τ.tStop) x₁End x₂End)
          (toTestCaseIn ![vC, xC, fC], toTestCaseIn ![dvC, dxC, dfC]) := by
    rw [fixedPointCallback_eq, fixedPointCallback_eq]
    dsimp only
    have hfun1 :
        (fun k ↦ (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂ k
          (restrictVec testCaseInDims k (toTestCaseIn ![vC, xC, fC]))
          (restrictVec testCaseInDims k (toTestCaseIn ![dvC, dxC, dfC]))).1) =
        (fun k ↦ (testCaseInstantZeta p (fL τ.tStop) x₁End x₂End k
          (restrictVec testCaseInDims k (toTestCaseIn ![vC, xC, fC]))
          (restrictVec testCaseInDims k (toTestCaseIn ![dvC, dxC, dfC]))).1) := by
      ext k m
      rcases k with ⟨_ | _ | k, hk⟩
      · exact congr_fun (congr_arg Prod.fst (by simpa [hr0, hdr0] using hstep.1)) m
      · exact congr_fun (congr_arg Prod.fst (by simpa [hr1, hdr1] using hstep.2)) m
      · omega
    have hfun2 :
        (fun k ↦ (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂ k
          (restrictVec testCaseInDims k (toTestCaseIn ![vC, xC, fC]))
          (restrictVec testCaseInDims k (toTestCaseIn ![dvC, dxC, dfC]))).2) =
        (fun k ↦ (testCaseInstantZeta p (fL τ.tStop) x₁End x₂End k
          (restrictVec testCaseInDims k (toTestCaseIn ![vC, xC, fC]))
          (restrictVec testCaseInDims k (toTestCaseIn ![dvC, dxC, dfC]))).2) := by
      ext k m
      rcases k with ⟨_ | _ | k, hk⟩
      · exact congr_fun (congr_arg Prod.snd (by simpa [hr0, hdr0] using hstep.1)) m
      · exact congr_fun (congr_arg Prod.snd (by simpa [hr1, hdr1] using hstep.2)) m
      · omega
    rw [hfun1, hfun2]
  have hjfm :
      jfmCallback testCasePhiMatrix (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂)
          (toTestCaseIn ![vC, xC, fC], toTestCaseIn ![dvC, dxC, dfC]) =
        jfmCallback testCasePhiMatrix
          (testCaseInstantZeta p (fL τ.tStop) x₁End x₂End)
          (toTestCaseIn ![vC, xC, fC], toTestCaseIn ![dvC, dxC, dfC]) := by
    rw [jfmCallback_def, jfmCallback_def, hcb_eq]
  rw [hjfm]
  have hx1 : x₁End = ![x₁End 0, x₁End 1] := by
    ext i; fin_cases i <;> rfl
  have hx2 : x₂End = ![x₂End 0] := by
    ext i; fin_cases i; rfl
  have hinst := jfmCallback_testCaseInstantZeta_eq_zero_iff p (fL τ.tStop)
    (x₁End 0) (x₁End 1) (x₂End 0) vC xC fC dvC dxC dfC
  simpa [← hx1, ← hx2] using hinst

/-! ### 2. Exact closed-form $(S_2)$ integral and finite-step Jacobian erratum -/

/-- Exact antiderivative vanishing at `a` for the scalar cubic Hermite interpolant
`cubicHermitePoly a b u₀ d₀ u₁ d₁` whenever `a ≠ b`. -/
noncomputable def cubicHermiteAntideriv (a b u₀ d₀ u₁ d₁ : ℝ) (t : ℝ) : ℝ :=
  let h := b - a
  let s := h⁻¹ * (t - a)
  h * (u₀ * (s ^ 4 / 2 - s ^ 3 + s) +
    d₀ * h * (s ^ 4 / 4 - 2 * s ^ 3 / 3 + s ^ 2 / 2) +
    u₁ * (-s ^ 4 / 2 + s ^ 3) +
    d₁ * h * (s ^ 4 / 4 - s ^ 3 / 3))

private lemma cubicHermiteAntideriv_left (a b u₀ d₀ u₁ d₁ : ℝ) :
    cubicHermiteAntideriv a b u₀ d₀ u₁ d₁ a = 0 := by
  simp [cubicHermiteAntideriv]

private lemma cubicHermiteAntideriv_right {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : ℝ) :
    cubicHermiteAntideriv a b u₀ d₀ u₁ d₁ b =
      ((b - a) / 2) * (u₀ + u₁) + ((b - a) ^ 2 / 12) * (d₀ - d₁) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  dsimp only [cubicHermiteAntideriv]
  rw [inv_mul_cancel₀ hne]
  ring

private lemma hasDerivAt_cubicHermiteAntideriv {a b : ℝ} (hab : a ≠ b)
    (u₀ d₀ u₁ d₁ t : ℝ) :
    HasDerivAt (cubicHermiteAntideriv a b u₀ d₀ u₁ d₁)
      ((cubicHermitePoly a b u₀ d₀ u₁ d₁).eval t) t := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let s : ℝ → ℝ := fun r ↦ (b - a)⁻¹ * (r - a)
  have hs : HasDerivAt s (b - a)⁻¹ t := by
    simpa [s] using ((hasDerivAt_id t).sub_const a).const_mul (b - a)⁻¹
  have hs2 : HasDerivAt (fun r ↦ s r ^ 2) (2 * s t * (b - a)⁻¹) t :=
    (hs.pow 2).congr_deriv (by ring)
  have hs3 : HasDerivAt (fun r ↦ s r ^ 3) (3 * s t ^ 2 * (b - a)⁻¹) t :=
    (hs.pow 3).congr_deriv (by ring)
  have hs4 : HasDerivAt (fun r ↦ s r ^ 4) (4 * s t ^ 3 * (b - a)⁻¹) t :=
    (hs.pow 4).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun r ↦ s r ^ 4 / 2 - s r ^ 3 + s r)
      ((2 * s t ^ 3 - 3 * s t ^ 2 + 1) * (b - a)⁻¹) t := by
    have hraw := ((hs4.div_const 2).sub hs3).add hs
    exact hraw.congr_deriv (by ring)
  have hp2 : HasDerivAt (fun r ↦ s r ^ 4 / 4 - 2 * s r ^ 3 / 3 + s r ^ 2 / 2)
      ((s t ^ 3 - 2 * s t ^ 2 + s t) * (b - a)⁻¹) t := by
    have hraw := ((hs4.div_const 4).sub ((hs3.const_mul 2).div_const 3)).add (hs2.div_const 2)
    exact hraw.congr_deriv (by ring)
  have hp3 : HasDerivAt (fun r ↦ -s r ^ 4 / 2 + s r ^ 3)
      ((-2 * s t ^ 3 + 3 * s t ^ 2) * (b - a)⁻¹) t := by
    have hraw := (hs4.neg.div_const 2).add hs3
    exact hraw.congr_deriv (by ring)
  have hp4 : HasDerivAt (fun r ↦ s r ^ 4 / 4 - s r ^ 3 / 3)
      ((s t ^ 3 - s t ^ 2) * (b - a)⁻¹) t := by
    have hraw := (hs4.div_const 4).sub (hs3.div_const 3)
    exact hraw.congr_deriv (by ring)
  have hsum :=
    (((hp1.const_mul u₀).add (hp2.const_mul (d₀ * (b - a)))).add
      ((hp3.const_mul u₁).add (hp4.const_mul (d₁ * (b - a))))).const_mul (b - a)
  have hfun : (fun r ↦ (b - a) *
      ((u₀ * (s r ^ 4 / 2 - s r ^ 3 + s r) +
        d₀ * (b - a) * (s r ^ 4 / 4 - 2 * s r ^ 3 / 3 + s r ^ 2 / 2)) +
        (u₁ * (-s r ^ 4 / 2 + s r ^ 3) +
        d₁ * (b - a) * (s r ^ 4 / 4 - s r ^ 3 / 3)))) =
      cubicHermiteAntideriv a b u₀ d₀ u₁ d₁ := by
    ext r
    dsimp only [cubicHermiteAntideriv, s]
    ring
  rw [cubicHermitePoly_eval]
  refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · dsimp only [s]; field_simp [hne]; ring
  · intro r; exact congr_fun hfun.symm r

/-- Exact closed-form integral formula for subsystem `(S₂)` driven by a cubic Hermite input
trajectory `cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁]` over a macro-step `τ` of
length `h = τ.tStop - τ.tStart`: the `x_C` output coordinate (`index 1`) equals
`x₀ 0 + (1 / p.dD) * ((h / 2) * (u₀ + u₁) + (h ^ 2 / 12) * (d₀ - d₁))`. -/
theorem sys2ExtendedStep_cubicHermiteVec_out_one (p : TestCaseParams) (tInit tEnd : ℝ)
    (τ : MacroStep tInit tEnd) (u₀ d₀ u₁ d₁ : ℝ) (x₀ : Fin 1 → ℝ) :
    let h := τ.tStop - τ.tStart
    (sys2ExtendedStep p tInit tEnd τ
      (cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁]) x₀).1.1 1 =
      x₀ 0 + (1 / p.dD) * ((h / 2) * (u₀ + u₁) + (h ^ 2 / 12) * (d₀ - d₁)) := by
  have hu : ContDiff ℝ ⊤ (cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁]) :=
    contDiff_cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁]
  have hab : τ.tStart ≠ τ.tStop := ne_of_lt τ.tStart_lt
  let sol : ℝ → Fin 1 → ℝ := fun t _ ↦
    x₀ 0 + (1 / p.dD) * cubicHermiteAntideriv τ.tStart τ.tStop u₀ d₀ u₁ d₁ t
  have hsol_init : sol τ.tStart = x₀ := by
    ext i; fin_cases i
    simp [sol, cubicHermiteAntideriv_left]
  have hsol_deriv : ∀ t : ℝ, HasDerivAt sol
      (sys2A p *ᵥ sol t +
        sys2B p *ᵥ cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁] t) t := by
    intro t
    have had :=
      ((hasDerivAt_cubicHermiteAntideriv hab u₀ d₀ u₁ d₁ t).const_mul (1 / p.dD)).const_add
        (x₀ 0)
    have hpi : HasDerivAt sol (fun _ ↦ (1 / p.dD) *
        (cubicHermitePoly τ.tStart τ.tStop u₀ d₀ u₁ d₁).eval t) t := by
      simpa [sol] using hasDerivAt_pi.mpr fun _ ↦ had
    have hrhs : (fun _ : Fin 1 ↦ (1 / p.dD) *
        (cubicHermitePoly τ.tStart τ.tStop u₀ d₀ u₁ d₁).eval t) =
        sys2A p *ᵥ sol t +
          sys2B p *ᵥ cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁] t := by
      ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rw [← hrhs]
    exact hpi
  have htraj :
      sys2Traj p tInit tEnd τ (cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁]) hu x₀ =
        sol :=
    (existsUnique_sys2_solution p hu.continuous x₀ τ.tStart).unique
      (sys2Traj_spec p tInit tEnd τ
        (cubicHermiteVec τ.tStart τ.tStop ![u₀] ![d₀] ![u₁] ![d₁]) hu x₀)
      ⟨hsol_init, hsol_deriv⟩
  rw [sys2ExtendedStep_of_contDiff p tInit tEnd τ hu x₀, htraj]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, sys2C_apply_one,
    sys2D_apply_one, one_mul, zero_mul, add_zero, sol]
  rw [cubicHermiteAntideriv_right hab]

/-- Map output coordinates `(f_C, v_C, x_C, df_C, dv_C, dx_C)` (`Fin 3 ⊕ Fin 3 → ℝ`) into the
global input space `(Fin (totalDim testCaseInDims) → ℝ)²`. -/
@[expose] def testCaseCoordToIn (w : Fin 3 ⊕ Fin 3 → ℝ) :
    (Fin (totalDim testCaseInDims) → ℝ) × (Fin (totalDim testCaseInDims) → ℝ) :=
  (toTestCaseIn (fun j ↦ w (Sum.inl (testCaseOutToInEquiv.symm j))),
   toTestCaseIn (fun j ↦ w (Sum.inr (testCaseOutToInEquiv.symm j))))

/-- Map global input coordinates `(Fin (totalDim testCaseInDims) → ℝ)²` back to output
coordinates `(f_C, v_C, x_C, df_C, dv_C, dx_C)` (`Fin 3 ⊕ Fin 3 → ℝ`). -/
@[expose] def testCaseCoordFromIn
    (pIn : (Fin (totalDim testCaseInDims) → ℝ) × (Fin (totalDim testCaseInDims) → ℝ)) :
    Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun i ↦ fromTestCaseIn pIn.1 (testCaseOutToInEquiv i))
           (fun i ↦ fromTestCaseIn pIn.2 (testCaseOutToInEquiv i))

/-- Explicit closed-form `x_C` component (`Sum.inl 2`) of the genuine finite-step fixed-point
callback `fixedPointCallback testCasePhiMatrix (testCaseStepZeta ...)` in output coordinates
`(f_C, v_C, x_C, df_C, dv_C, dx_C)` on any post-first-step replay macro-step `τ`. -/
theorem fixedPointCallback_testCaseStepZeta_xC_eq (p : TestCaseParams) (fL : ℝ → ℝ)
    (hfL : Continuous fL) (tInit tEnd : ℝ) {τ : MacroStep tInit tEnd}
    (ht : τ.tStart ≠ tInit) (w₁ : WorkerState tInit tEnd 2 2)
    {w₂ : WorkerState tInit tEnd 1 1} (h₂ : w₂.prevStep = some τ)
    (z : Fin 3 ⊕ Fin 3 → ℝ) :
    let h := τ.tStop - τ.tStart
    testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
      (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z)) (Sum.inl 2) =
      w₂.xCkpt 0 + (1 / p.dD) * ((h / 2) * (w₂.uLeft 0 + z (Sum.inl 0)) +
        (h ^ 2 / 12) * (w₂.duLeft 0 - z (Sum.inr 0))) := by
  have hoff_in : blockOffset testCaseInDims 1 = 2 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
    simp [blockOffset_zero, testCaseInDims_zero]
  have hr1 : restrictVec testCaseInDims 1 (testCaseCoordToIn z).1 = ![z (Sum.inl 0)] := by
    ext j; fin_cases j
    dsimp only [testCaseCoordToIn]
    simp [toTestCaseIn_apply, hoff_in]
    rfl
  have hdr1 : restrictVec testCaseInDims 1 (testCaseCoordToIn z).2 = ![z (Sum.inr 0)] := by
    ext j; fin_cases j
    dsimp only [testCaseCoordToIn]
    simp [toTestCaseIn_apply, hoff_in]
    rfl
  have hoff : blockOffset testCaseOutDims 1 = 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, blockOffset_succ]
    simp [blockOffset_zero, testCaseOutDims_zero]
  have hb2 : (⟨2, by simp⟩ : Fin (totalDim testCaseOutDims)) =
      blockEquiv testCaseOutDims ⟨1, ⟨1, by rw [testCaseOutDims_one]; omega⟩⟩ := by
    apply Fin.ext
    rw [blockEquiv_apply_val, hoff]
    rfl
  have hdisp2 : ∀ y : ∀ k : Fin 2, Fin (testCaseOutDims k) → ℝ,
      dispatch testCasePhiMatrix (concatVec testCaseOutDims y) ⟨1, by simp⟩ =
        y 1 ⟨1, by rw [testCaseOutDims_one]; omega⟩ := by
    intro y
    have hc2 : concatVec testCaseOutDims y ⟨2, by simp⟩ =
        y 1 ⟨1, by rw [testCaseOutDims_one]; omega⟩ := by
      rw [hb2, concatVec_apply_blockEquiv]
    rw [dispatch_def, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨2, by simp⟩]
    · simp [hc2]
    · intro b _ hne
      fin_cases b <;> first | exact absurd rfl hne | simp
    · simp
  have hlhs :
      testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z)) (Sum.inl 2) =
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂ 1
          (restrictVec testCaseInDims 1 (testCaseCoordToIn z).1)
          (restrictVec testCaseInDims 1 (testCaseCoordToIn z).2)).1
          ⟨1, by rw [testCaseOutDims_one]; omega⟩ := by
    have hcb := congr_fun (congr_arg Prod.fst
      (fixedPointCallback_eq testCasePhiMatrix
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z))) ⟨1, by simp⟩
    have hlhs_cast : testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z)) (Sum.inl 2) =
        (fixedPointCallback testCasePhiMatrix
          (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z)).1
          ⟨1, by simp⟩ := rfl
    rw [hlhs_cast, hcb]
    dsimp only
    exact hdisp2 _
  rw [hlhs, hr1, hdr1]
  have hz := (zetaEval_replay_preserves_ckpt (sys2ExtendedStep p tInit tEnd) h₂
    (![z (Sum.inl 0)], ![z (Sum.inr 0)])).1
  have hrep :
      replayInputVec τ w₂.uLeft w₂.duLeft ![z (Sum.inl 0)] ![z (Sum.inr 0)] =
        cubicHermiteVec τ.tStart τ.tStop ![w₂.uLeft 0] ![w₂.duLeft 0]
          ![z (Sum.inl 0)] ![z (Sum.inr 0)] := by
    simp only [replayInputVec_def, ht, ↓reduceIte]
    have hu : w₂.uLeft = ![w₂.uLeft 0] := by ext j; fin_cases j; rfl
    have hdu : w₂.duLeft = ![w₂.duLeft 0] := by ext j; fin_cases j; rfl
    rw [← hu, ← hdu]
  dsimp only [testCaseStepZeta]
  rw [hz, hrep]
  exact sys2ExtendedStep_cubicHermiteVec_out_one p tInit tEnd τ
    (w₂.uLeft 0) (w₂.duLeft 0) (z (Sum.inl 0)) (z (Sum.inr 0)) w₂.xCkpt

/-- Exact Fréchet derivative of the $x_C$-component of the genuine finite-step fixed-point
callback `testCaseStepZeta` in output coordinates on any post-first-step replay macro-step `τ`:
$\partial x_C / \partial f_C = h / (2 D_D)$ and
$\partial x_C / \partial \dot{f}_C = -h^2 / (12 D_D)$. -/
theorem hasFDerivAt_testCaseStepZeta_xC (p : TestCaseParams) (fL : ℝ → ℝ)
    (hfL : Continuous fL) (tInit tEnd : ℝ) {τ : MacroStep tInit tEnd}
    (ht : τ.tStart ≠ tInit) (w₁ : WorkerState tInit tEnd 2 2)
    {w₂ : WorkerState tInit tEnd 1 1} (h₂ : w₂.prevStep = some τ)
    (z₀ : Fin 3 ⊕ Fin 3 → ℝ) :
    let h := τ.tStop - τ.tStart
    let FxC : (Fin 3 ⊕ Fin 3 → ℝ) → ℝ := fun z ↦
      testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z)) (Sum.inl 2)
    let L : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] ℝ :=
      (h / (2 * p.dD)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inl 0) -
        (h ^ 2 / (12 * p.dD)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inr 0)
    HasFDerivAt FxC L z₀ := by
  dsimp only
  set h := τ.tStop - τ.tStart
  set c : ℝ := w₂.xCkpt 0 + (1 / p.dD) * ((h / 2) * w₂.uLeft 0 + (h ^ 2 / 12) * w₂.duLeft 0)
  let L : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] ℝ :=
    (h / (2 * p.dD)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inl 0) -
      (h ^ 2 / (12 * p.dD)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inr 0)
  have haff : ∀ z : Fin 3 ⊕ Fin 3 → ℝ,
      testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z)) (Sum.inl 2) =
        L z + c := by
    intro z
    rw [fixedPointCallback_testCaseStepZeta_xC_eq p fL hfL tInit tEnd ht w₁ h₂ z]
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, c]
    ring
  exact (L.hasFDerivAt.add_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall haff)

/-- On every post-first-step replay macro-step `τ` of length `h = τ.tStop - τ.tStart > 0`, both
finite-step $x_C$-sensitivities $\partial x_C / \partial f_C = h / (2 D_D)$ and
$\partial x_C / \partial \dot{f}_C = -h^2 / (12 D_D)$ are strictly nonzero. -/
theorem erratum_finiteStep_xC_sensitivity_ne (p : TestCaseParams) {tInit tEnd : ℝ}
    (τ : MacroStep tInit tEnd) :
    let h := τ.tStop - τ.tStart
    h / (2 * p.dD) ≠ 0 ∧ -(h ^ 2 / (12 * p.dD)) ≠ 0 := by
  have hh : 0 < τ.tStop - τ.tStart := sub_pos.mpr τ.tStart_lt
  have hd : 0 < p.dD := p.dD_pos
  exact ⟨by positivity, neg_ne_zero.mpr (by positivity)⟩

/-- Refutation of Eq. (33) for the finite-step operator
$\Psi_\tau$ (`testCaseStepZeta`): for any parameters `p`, any matrix `Lmat`, any replay macro-step
`τ` with `τ.tStart ≠ tInit`, and any `z₀`, `fixedPointJacobian p Lmat` is **not** the Fréchet
derivative of the finite-step fixed-point callback at `z₀`. -/
theorem erratum_finiteStep_jacobian_ne_fixedPointJacobian (p : TestCaseParams)
    (Lmat : Matrix (Fin 3) (Fin 3) ℝ) (fL : ℝ → ℝ) (hfL : Continuous fL) (tInit tEnd : ℝ)
    {τ : MacroStep tInit tEnd} (ht : τ.tStart ≠ tInit)
    (w₁ : WorkerState tInit tEnd 2 2) {w₂ : WorkerState tInit tEnd 1 1}
    (h₂ : w₂.prevStep = some τ) (z₀ : Fin 3 ⊕ Fin 3 → ℝ) :
    let F : (Fin 3 ⊕ Fin 3 → ℝ) → (Fin 3 ⊕ Fin 3 → ℝ) := fun z ↦
      testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
        (testCaseStepZeta p fL hfL tInit tEnd τ w₁ w₂) (testCaseCoordToIn z))
    ¬ HasFDerivAt F (fixedPointJacobian p Lmat).mulVecLin.toContinuousLinearMap z₀ := by
  intro F hderiv
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ)
      (Sum.inl 2)).hasFDerivAt.comp z₀ hderiv
  have hactual := hasFDerivAt_testCaseStepZeta_xC p fL hfL tInit tEnd ht w₁ h₂ z₀
  dsimp only at hactual
  have huniq := hproj.unique hactual
  have heval := congr_arg (fun (T : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] ℝ) ↦ T (Pi.single (Sum.inl 0) 1))
    huniq
  have hzero :
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inl 2)).comp
        (fixedPointJacobian p Lmat).mulVecLin.toContinuousLinearMap)
        (Pi.single (Sum.inl 0) 1) = 0 := by
    simp [Matrix.mulVec_single]
  have hact :
      (((τ.tStop - τ.tStart) / (2 * p.dD)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inl 0) -
        ((τ.tStop - τ.tStart) ^ 2 / (12 * p.dD)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inr 0))
        (Pi.single (Sum.inl 0) (1 : ℝ)) =
        (τ.tStop - τ.tStart) / (2 * p.dD) := by
    simp
  rw [hzero, hact] at heval
  exact (erratum_finiteStep_xC_sensitivity_ne p τ).1 heval.symm

/-- Concrete witness of the finite-step Jacobian discrepancy using the paper's benchmark
parameters `defaultParams 1` (`D_D = 1`) on the replay macro-step `τ = [1/2, 1]` inside `[0, 10]`:
$\partial x_C / \partial f_C = 1/4$ and $\partial x_C / \partial \dot{f}_C = -1/48$, and no
`fixedPointJacobian` matrix is the Fréchet derivative of the finite-step callback. -/
theorem erratum_finiteStep_defaultParams_witness (Lmat : Matrix (Fin 3) (Fin 3) ℝ)
    (z₀ : Fin 3 ⊕ Fin 3 → ℝ) :
    let p := defaultParams 1 zero_lt_one
    let τ : MacroStep 0 10 := ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num⟩
    let w₁ : WorkerState 0 10 2 2 := ⟨0, 0, 0, some τ, 0, 0, 0⟩
    let w₂ : WorkerState 0 10 1 1 := ⟨0, 0, 0, some τ, 0, 0, 0⟩
    let F : (Fin 3 ⊕ Fin 3 → ℝ) → (Fin 3 ⊕ Fin 3 → ℝ) := fun z ↦
      testCaseCoordFromIn (fixedPointCallback testCasePhiMatrix
        (testCaseStepZeta p predefinedForceExt contDiff_predefinedForceExt.continuous 0 10 τ
          w₁ w₂)
        (testCaseCoordToIn z))
    HasFDerivAt (fun z ↦ F z (Sum.inl 2))
      ((1 / 4 : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inl 0) -
        (1 / 48 : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inr 0)) z₀ ∧
    ¬ HasFDerivAt F (fixedPointJacobian p Lmat).mulVecLin.toContinuousLinearMap z₀ := by
  dsimp only
  set p := defaultParams 1 zero_lt_one
  set τ : MacroStep 0 10 := ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num⟩
  set w₁ : WorkerState 0 10 2 2 := ⟨0, 0, 0, some τ, 0, 0, 0⟩
  set w₂ : WorkerState 0 10 1 1 := ⟨0, 0, 0, some τ, 0, 0, 0⟩
  have ht : τ.tStart ≠ 0 := by norm_num [τ]
  have h2 : w₂.prevStep = some τ := rfl
  constructor
  · have hder := hasFDerivAt_testCaseStepZeta_xC p predefinedForceExt
      contDiff_predefinedForceExt.continuous 0 10 ht w₁ h2 z₀
    have hc1 : (τ.tStop - τ.tStart) / (2 * p.dD) = (1 / 4 : ℝ) := by norm_num [τ, p]
    have hc2 : (τ.tStop - τ.tStart) ^ 2 / (12 * p.dD) = (1 / 48 : ℝ) := by norm_num [τ, p]
    simpa [hc1, hc2] using hder
  · exact erratum_finiteStep_jacobian_ne_fixedPointJacobian p Lmat predefinedForceExt
      contDiff_predefinedForceExt.continuous 0 10 ht w₁ h2 z₀

/-- Asymptotic reconciliation: as the macro-step size `h → 0`, both finite-step $x_C$
sensitivities `h / (2 * p.dD)` and `-(h ^ 2 / (12 * p.dD))` tend to `0`, recovering the zero row
and top-right block of `fixedPointJacobian` in the instantaneous limit. -/
theorem tendsto_finiteStep_xC_sensitivities_zero (p : TestCaseParams) :
    Filter.Tendsto (fun h : ℝ ↦ h / (2 * p.dD)) (nhds 0) (nhds 0) ∧
    Filter.Tendsto (fun h : ℝ ↦ -(h ^ 2 / (12 * p.dD))) (nhds 0) (nhds 0) := by
  constructor
  · simpa using (continuous_id.div_const (2 * p.dD)).tendsto 0
  · have h0 := ((continuous_pow 2).div_const (12 * p.dD)).neg.tendsto 0
    simp only [Pi.neg_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      neg_zero] at h0
    exact h0

end

end Papers.arxiv_2101_04485
