module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abanoub M. Girgis, Jihong Park, Mehdi
   Bennis, Mérouane Debbah, "Predictive Control and Communication Co-Design via Two-Way Gaussian
   Process Regression and AoI-Aware Scheduling", arXiv:2101.11647 (v1),
   https://arxiv.org/abs/2101.11647. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2101_11647.ChannelEstimation

import TauCeti.Analysis.Matrix.Sqrt

/-!
# LQR Feedback Control, Stabilizing DARE, and Four-Regime Wireless Actuation

Formalizes Section II-E (`\label{Sec:Sys_Actuation}`) and the closed-loop algebraic foundations of
Section III-A of `arXiv:2101.11647v1` under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` control carriers:

1. **Controller state selection and LQR feedback law**: indicator-switched controller state
   `controllerState`, linear feedback control action `lqrAction` driven by canonical
   `Matrix.lqrGain`, closed-loop state matrix `closedLoopMatrix`, existence and uniqueness of the
   positive-definite stabilizing DARE matrix via `Matrix.IsStabilizingDARE`, and existence and
   uniqueness of the positive-definite discrete-time Stein Lyapunov matrix.
2. **Actuator action selection and four-regime LTI state evolution**: indicator-switched actuator
   action `actuatorAction`, controller-side mirror action observation `controllerActionObs`, the
   four discrete-time evolution regimes (`openLoopNextState`, `sensingLoopNextState`,
   `actuatingLoopNextState`, `closedLoopNextState`), unified indicator-indexed evolution
   `regimeNextState`, four-corner specialization and bilinear decomposition on
   $(\xi^u, \xi^d) \in \{0, 1\}^2$, and exact error-residual decompositions around the predicted
   state $\hat{x}^u$.

## Main declarations

- `Papers.«arxiv-2101.11647».controllerState`, `Papers.«arxiv-2101.11647».lqrAction`,
  `Papers.«arxiv-2101.11647».closedLoopMatrix`.
- `Papers.«arxiv-2101.11647».existsUnique_posDef_isStabilizingDARE`,
  `Papers.«arxiv-2101.11647».existsUnique_posDef_isStabilizingDARE_of_posDef`,
  `Papers.«arxiv-2101.11647».existsUnique_posDef_steinLyapunov`.
- `Papers.«arxiv-2101.11647».actuatorAction`, `Papers.«arxiv-2101.11647».controllerActionObs`,
  `Papers.«arxiv-2101.11647».openLoopNextState`,
  `Papers.«arxiv-2101.11647».sensingLoopNextState`,
  `Papers.«arxiv-2101.11647».actuatingLoopNextState`,
  `Papers.«arxiv-2101.11647».closedLoopNextState`,
  `Papers.«arxiv-2101.11647».regimeNextState`.

## Source correspondence

Compiled source `IEEE_TCOM_V2_JH.tex` (`arXiv:2101.11647v1`):
- `\label{eq20}` (Sec. II-E, line 283): `controllerState`.
- `\label{eq11}` (Sec. II-E, lines 287–288): `lqrAction`, `closedLoopMatrix`,
  `existsUnique_posDef_isStabilizingDARE`, `existsUnique_posDef_isStabilizingDARE_of_posDef`.
- `\label{eq21}` (Sec. II-E, line 314) and Sec. III-A mirror action GPR (line 410):
  `actuatorAction`, `controllerActionObs`.
- `\label{eq22.1}`–`\label{eq22.4}` (Sec. II-E, line 318): `openLoopNextState`,
  `sensingLoopNextState`, `actuatingLoopNextState`, `closedLoopNextState`, `regimeNextState`,
  and error-residual expansions.
- `\label{Lyapunov_fun}` discrete Stein Lyapunov matrix existence/uniqueness (Sec. III-A,
  line 351): `existsUnique_posDef_steinLyapunov`.

## Formalization notes

- In `\label{eq22.1}`–`\label{eq22.4}` (line 318), factoring $-B_i$ out of
  $B_i(-\Phi_i x^c + e^d)$ (where $\hat{u}^d = u^d + e^d$ in `\label{eq9+a}` and
  $\bar{u}^d = u^d + v^d$ in `\label{eq5}`) gives $-B_i(\Phi_i x^c - e^d)$ rather than
  $-B_i(\Phi_i x^c + e^d)$ (an opposite sign convention on zero-mean symmetric action errors
  $e^d, v^d$, leaving all second-moment covariances invariant). Both the exact substitution from
  `plantNextState` and the paper's four regime formulas are proved explicitly below.
-/

@[expose] public section

namespace Papers.arxiv_2101_11647

open Matrix

/-! ### Section II-E: Controller state, LQR feedback gain, DARE, and Stein Lyapunov matrix -/

section ControllerAndLQR

variable {d p q : Type*}

/-- State vector $x^c = \xi^u \bar{x}^u + (1 - \xi^u)\hat{x}^u$ available at the controller from
either uplink MMSE estimation or GPR prediction. -/
def controllerState (ξu : ℝ) (xBar xHat : d → ℝ) : d → ℝ :=
  ξu • xBar + (1 - ξu) • xHat

/-- Definitional formula for `controllerState`. -/
theorem controllerState_def (ξu : ℝ) (xBar xHat : d → ℝ) :
    controllerState ξu xBar xHat = ξu • xBar + (1 - ξu) • xHat := rfl

@[simp, grind =]
lemma controllerState_apply (ξu : ℝ) (xBar xHat : d → ℝ) (j : d) :
    controllerState ξu xBar xHat j = ξu * xBar j + (1 - ξu) * xHat j := rfl

@[simp]
lemma controllerState_zero (xBar xHat : d → ℝ) :
    controllerState 0 xBar xHat = xHat := by
  ext j; simp

@[simp]
lemma controllerState_one (xBar xHat : d → ℝ) :
    controllerState 1 xBar xHat = xBar := by
  ext j; simp

/-- Linear feedback control action $u^d = -\Phi x^c$ computed at the controller. -/
def lqrAction [Fintype d] (Φ : Matrix p d ℝ) (xc : d → ℝ) : p → ℝ :=
  -(Φ *ᵥ xc)

/-- Definitional formula for `lqrAction`. -/
theorem lqrAction_def [Fintype d] (Φ : Matrix p d ℝ) (xc : d → ℝ) :
    lqrAction Φ xc = -(Φ *ᵥ xc) := rfl

@[simp, grind =]
lemma lqrAction_apply [Fintype d] (Φ : Matrix p d ℝ) (xc : d → ℝ) (j : p) :
    lqrAction Φ xc j = -(Φ *ᵥ xc) j := rfl

/-- Explicit expansion of `lqrAction` when the feedback matrix is the canonical LQR gain
$\Phi = (Z^u + B^\top P B)^{-1} B^\top P A$ (`Matrix.lqrGain A B Zu P`). -/
theorem lqrAction_lqrGain [Fintype d] [Fintype p] [DecidableEq p]
    (A : Matrix d d ℝ) (B : Matrix d p ℝ) (Zu : Matrix p p ℝ) (P : Matrix d d ℝ)
    (xc : d → ℝ) :
    lqrAction (Matrix.lqrGain A B Zu P) xc =
      -(((Zu + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)) *ᵥ xc) := by
  rw [lqrAction_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]

/-- Closed-loop state transition matrix $A^c = A - B \Phi$ under linear state feedback
$u = -\Phi x$. -/
def closedLoopMatrix [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) : Matrix d d ℝ :=
  A - B * Φ

/-- Definitional formula for `closedLoopMatrix`. -/
theorem closedLoopMatrix_def [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) : closedLoopMatrix A B Φ = A - B * Φ := rfl

@[simp, grind =]
lemma closedLoopMatrix_apply [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (i j : d) :
    closedLoopMatrix A B Φ i j = (A - B * Φ) i j := rfl

@[simp]
lemma closedLoopMatrix_add_mul [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) : closedLoopMatrix A B Φ + B * Φ = A :=
  sub_add_cancel A (B * Φ)

/-- **Existence, uniqueness, positive definiteness, and closed-loop Schur stability of DARE**:
for stabilizable $(A, B)$, observable $(A, C)$ with state weight $Z^s = C^\top C \succeq 0$, and
positive-definite action weight $Z^u \succ 0$, there exists a unique stabilizing DARE solution
$P$, and moreover $P$ is strictly positive definite and $A - B\,\mathrm{lqrGain}(A, B, Z^u, P)$
is Schur stable. -/
theorem existsUnique_posDef_isStabilizingDARE [Fintype d] [DecidableEq d]
    [Fintype p] [DecidableEq p] [Fintype q]
    {A : Matrix d d ℝ} {B : Matrix d p ℝ} {C : Matrix q d ℝ} {Zu : Matrix p p ℝ}
    (hZu : Zu.PosDef) (hstab : Matrix.IsStabilizable A B) (hobs : Matrix.IsObservable A C) :
    (∃! P : Matrix d d ℝ, Matrix.IsStabilizingDARE A B (Cᵀ * C) Zu P) ∧
      ∀ P : Matrix d d ℝ, Matrix.IsStabilizingDARE A B (Cᵀ * C) Zu P →
        P.PosDef ∧
          P = Aᵀ * P * A - Aᵀ * P * B * (Bᵀ * P * B + Zu)⁻¹ * Bᵀ * P * A + Cᵀ * C ∧
          (closedLoopMatrix A B (Matrix.lqrGain A B Zu P)).IsSchurStable := by
  have hQ : (Cᵀ * C).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self C
  have hexu := Matrix.existsUnique_isStabilizingDARE hZu hstab hobs.isDetectable
  refine ⟨hexu, fun P hP ↦ ?_⟩
  have hPlim : P = Matrix.loewnerLim (Matrix.riccatiIter A B (Cᵀ * C) Zu 0) :=
    Matrix.eq_of_isStabilizingDARE hQ hZu hP
      (Matrix.isStabilizingDARE_loewnerLim_riccatiIter hZu hstab hobs.isDetectable)
  have hPpos : P.PosDef := by
    rw [hPlim]
    exact Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hZu hstab hobs
  obtain ⟨_, hdare, hschur⟩ := Matrix.isStabilizingDARE_iff.mp hP
  refine ⟨hPpos, ?_, ?_⟩
  · nth_rw 1 [← hdare]
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, add_comm Zu (Bᵀ * P * B)]
    simp only [Matrix.mul_assoc]
    abel
  · rwa [closedLoopMatrix_def]

/-- Positive-definite state-cost specialization: whenever $(A, B)$ is stabilizable,
$Z^s \succ 0$, and $Z^u \succ 0$, there exists a unique stabilizing DARE solution $P$, and $P$ is
strictly positive definite with Schur-stable closed-loop matrix. -/
theorem existsUnique_posDef_isStabilizingDARE_of_posDef [Fintype d] [DecidableEq d]
    [Fintype p] [DecidableEq p]
    {A : Matrix d d ℝ} {B : Matrix d p ℝ} {Zs : Matrix d d ℝ} {Zu : Matrix p p ℝ}
    (hZs : Zs.PosDef) (hZu : Zu.PosDef) (hstab : Matrix.IsStabilizable A B) :
    (∃! P : Matrix d d ℝ, Matrix.IsStabilizingDARE A B Zs Zu P) ∧
      ∀ P : Matrix d d ℝ, Matrix.IsStabilizingDARE A B Zs Zu P →
        P.PosDef ∧ (closedLoopMatrix A B (Matrix.lqrGain A B Zu P)).IsSchurStable := by
  obtain ⟨G, hG⟩ := hZs.exists_generalLinearGroup_mul_transpose_eq
  let S : Matrix d d ℝ := (G : Matrix d d ℝ)ᵀ
  have hSS : Sᵀ * S = Zs := by simpa [S] using hG
  have hobs : Matrix.IsObservable A S := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hx0 : S *ᵥ x = 0 := by simpa using hx 0
    let GinvT : Matrix d d ℝ := ((G⁻¹ : Matrix.GeneralLinearGroup d ℝ) : Matrix d d ℝ)ᵀ
    have hinv : GinvT * S = 1 := by
      have hmul : (G : Matrix d d ℝ) * ((G⁻¹ : Matrix.GeneralLinearGroup d ℝ) : Matrix d d ℝ) = 1 :=
        by simp
      change ((G⁻¹ : Matrix.GeneralLinearGroup d ℝ) : Matrix d d ℝ)ᵀ * (G : Matrix d d ℝ)ᵀ = 1
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc
      x = (1 : Matrix d d ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (GinvT * S) *ᵥ x := by rw [hinv]
      _ = GinvT *ᵥ (S *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hx0, Matrix.mulVec_zero]
  obtain ⟨hexu, hprop⟩ := existsUnique_posDef_isStabilizingDARE hZu hstab hobs
  rw [hSS] at hexu hprop
  exact ⟨hexu, fun P hP ↦ ⟨(hprop P hP).1, (hprop P hP).2.2⟩⟩

/-- **Discrete-time Stein Lyapunov existence and uniqueness**: for every Schur-stable closed-loop
matrix $A^c$, there exists a unique positive-definite matrix $\mathcal{Z} \succ 0$ solving the
discrete-time Lyapunov (Stein) equation $(A^c)^\top \mathcal{Z} A^c - \mathcal{Z} = -I$. -/
theorem existsUnique_posDef_steinLyapunov [Fintype d] [DecidableEq d]
    {Ac : Matrix d d ℝ} (hAc : Ac.IsSchurStable) :
    ∃! Z : Matrix d d ℝ, (Acᵀ * Z * Ac - Z = -1) ∧ Z.PosDef := by
  have hstein :=
    (Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap.mp hAc) 1 Matrix.PosDef.one
  have heq : ∀ Z : Matrix d d ℝ, Acᵀ * Z * Ac - Z = -1 ↔ Matrix.steinLinearMap Ac Z = 1 := by
    intro Z
    rw [Matrix.steinLinearMap_apply]
    constructor <;> intro h
    · calc
        Z - Acᵀ * Z * Ac = -(Acᵀ * Z * Ac - Z) := by abel
        _ = -(-1) := by rw [h]
        _ = 1 := neg_neg 1
    · calc
        Acᵀ * Z * Ac - Z = -(Z - Acᵀ * Z * Ac) := by abel
        _ = -1 := by rw [h]
  simpa only [heq] using hstein

end ControllerAndLQR

/-! ### Section II-E: Actuator action and four-regime LTI state evolution -/

section FourRegimes

variable {d p : Type*}

/-- Control action $u^a = \xi^d \bar{u}^d + (1 - \xi^d)\hat{u}^d$ applied at the actuator from
either downlink MMSE estimation or action GPR prediction. -/
def actuatorAction (ξd : ℝ) (uBar uHat : p → ℝ) : p → ℝ :=
  ξd • uBar + (1 - ξd) • uHat

/-- Definitional formula for `actuatorAction`. -/
theorem actuatorAction_def (ξd : ℝ) (uBar uHat : p → ℝ) :
    actuatorAction ξd uBar uHat = ξd • uBar + (1 - ξd) • uHat := rfl

@[simp, grind =]
lemma actuatorAction_apply (ξd : ℝ) (uBar uHat : p → ℝ) (j : p) :
    actuatorAction ξd uBar uHat j = ξd * uBar j + (1 - ξd) * uHat j := rfl

@[simp]
lemma actuatorAction_zero (uBar uHat : p → ℝ) :
    actuatorAction 0 uBar uHat = uHat := by
  ext j; simp

@[simp]
lemma actuatorAction_one (uBar uHat : p → ℝ) :
    actuatorAction 1 uBar uHat = uBar := by
  ext j; simp

/-- Controller-side mirror action observation $\bar{u}^{d_c} = u^d + v^d$ used to replicate the
actuator GPR training set at the base station. -/
def controllerActionObs (ud vd : p → ℝ) : p → ℝ := ud + vd

/-- Definitional formula for `controllerActionObs`. -/
theorem controllerActionObs_def (ud vd : p → ℝ) :
    controllerActionObs ud vd = ud + vd := rfl

@[simp, grind =]
lemma controllerActionObs_apply (ud vd : p → ℝ) (j : p) :
    controllerActionObs ud vd j = ud j + vd j := rfl

/-- Agreement between `controllerActionObs` and the downlink MMSE action estimate $\bar{u}^d$. -/
theorem controllerActionObs_eq_mmseEstimate [Fintype p] [DecidableEq p]
    (P : ℝ) (Su H : Matrix p p ℝ) (N₀ : ℝ) (ud y : p → ℝ) :
    controllerActionObs ud (mmseError P Su H N₀ ud y) = mmseEstimate P Su H N₀ y :=
  add_mmseError_eq_mmseEstimate P Su H N₀ ud y

/-- Open-loop next state $x^o_{k+1} = A x^u_k - B(\Phi \hat{x}^u_k + e^d_k) + w_k$
($\xi^u_k = 0$, $\xi^d_k = 0$). -/
def openLoopNextState [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xHat : d → ℝ) (ed : p → ℝ) (w : d → ℝ) : d → ℝ :=
  A *ᵥ xu - B *ᵥ (Φ *ᵥ xHat + ed) + w

/-- Definitional formula for `openLoopNextState`. -/
theorem openLoopNextState_def [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xHat : d → ℝ) (ed : p → ℝ) (w : d → ℝ) :
    openLoopNextState A B Φ xu xHat ed w = A *ᵥ xu - B *ᵥ (Φ *ᵥ xHat + ed) + w := rfl

/-- Sensing-loop next state $x^s_{k+1} = A x^u_k - B(\Phi \bar{x}^u_k + e^d_k) + w_k$
($\xi^u_k = 1$, $\xi^d_k = 0$). -/
def sensingLoopNextState [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar : d → ℝ) (ed : p → ℝ) (w : d → ℝ) : d → ℝ :=
  A *ᵥ xu - B *ᵥ (Φ *ᵥ xBar + ed) + w

/-- Definitional formula for `sensingLoopNextState`. -/
theorem sensingLoopNextState_def [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar : d → ℝ) (ed : p → ℝ) (w : d → ℝ) :
    sensingLoopNextState A B Φ xu xBar ed w = A *ᵥ xu - B *ᵥ (Φ *ᵥ xBar + ed) + w := rfl

/-- Actuating-loop next state $x^a_{k+1} = A x^u_k - B(\Phi \hat{x}^u_k + v^d_k) + w_k$
($\xi^u_k = 0$, $\xi^d_k = 1$). -/
def actuatingLoopNextState [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xHat : d → ℝ) (vd : p → ℝ) (w : d → ℝ) : d → ℝ :=
  A *ᵥ xu - B *ᵥ (Φ *ᵥ xHat + vd) + w

/-- Definitional formula for `actuatingLoopNextState`. -/
theorem actuatingLoopNextState_def [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xHat : d → ℝ) (vd : p → ℝ) (w : d → ℝ) :
    actuatingLoopNextState A B Φ xu xHat vd w = A *ᵥ xu - B *ᵥ (Φ *ᵥ xHat + vd) + w := rfl

/-- Closed-loop next state $x^c_{k+1} = A x^u_k - B(\Phi \bar{x}^u_k + v^d_k) + w_k$
($\xi^u_k = 1$, $\xi^d_k = 1$). -/
def closedLoopNextState [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar : d → ℝ) (vd : p → ℝ) (w : d → ℝ) : d → ℝ :=
  A *ᵥ xu - B *ᵥ (Φ *ᵥ xBar + vd) + w

/-- Definitional formula for `closedLoopNextState`. -/
theorem closedLoopNextState_def [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar : d → ℝ) (vd : p → ℝ) (w : d → ℝ) :
    closedLoopNextState A B Φ xu xBar vd w = A *ᵥ xu - B *ᵥ (Φ *ᵥ xBar + vd) + w := rfl

/-- Unified indicator-indexed next state generated by feeding `controllerState` into `lqrAction`
and `actuatorAction` into `plantNextState` under negated downlink action errors. -/
def regimeNextState [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (ξu ξd : ℝ) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ)
    (w : d → ℝ) : d → ℝ :=
  plantNextState A B xu
    (actuatorAction ξd
      (lqrAction Φ (controllerState ξu xBar xHat) - vd)
      (lqrAction Φ (controllerState ξu xBar xHat) - ed)) w

/-- Definitional formula for `regimeNextState`. -/
theorem regimeNextState_def [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (ξu ξd : ℝ) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    regimeNextState A B Φ ξu ξd xu xBar xHat vd ed w =
      plantNextState A B xu
        (actuatorAction ξd
          (lqrAction Φ (controllerState ξu xBar xHat) - vd)
          (lqrAction Φ (controllerState ξu xBar xHat) - ed)) w := rfl

/-- Direct substitution of $\bar{u}^d = u^d + v^d$ and $\hat{u}^d = u^d + e^d$ into
`plantNextState` equals `regimeNextState` evaluated at $(-v^d, -e^d)$. -/
theorem plantNextState_actuatorAction_eq_regimeNextState [Fintype d] [Fintype p]
    (A : Matrix d d ℝ) (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (ξu ξd : ℝ)
    (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    plantNextState A B xu
      (actuatorAction ξd
        (lqrAction Φ (controllerState ξu xBar xHat) + vd)
        (lqrAction Φ (controllerState ξu xBar xHat) + ed)) w =
      regimeNextState A B Φ ξu ξd xu xBar xHat (-vd) (-ed) w := by
  simp [regimeNextState_def, sub_neg_eq_add]

/-- Exact vector difference $2 B(\xi^d v^d + (1 - \xi^d) e^d)$ between direct substitution of
$\bar{u}^d = u^d + v^d, \hat{u}^d = u^d + e^d$ into `plantNextState` and `regimeNextState`. -/
theorem plantNextState_actuatorAction_sub_regimeNextState [Fintype d] [Fintype p]
    (A : Matrix d d ℝ) (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (ξu ξd : ℝ)
    (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    plantNextState A B xu
      (actuatorAction ξd
        (lqrAction Φ (controllerState ξu xBar xHat) + vd)
        (lqrAction Φ (controllerState ξu xBar xHat) + ed)) w -
      regimeNextState A B Φ ξu ξd xu xBar xHat vd ed w =
      (2 : ℝ) • (B *ᵥ (ξd • vd + (1 - ξd) • ed)) := by
  let ud := lqrAction Φ (controllerState ξu xBar xHat)
  have hact : actuatorAction ξd (ud + vd) (ud + ed) - actuatorAction ξd (ud - vd) (ud - ed) =
      (2 : ℝ) • (ξd • vd + (1 - ξd) • ed) := by
    ext k; simp only [actuatorAction_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [regimeNextState_def, plantNextState_def, plantNextState_def]
  change (A *ᵥ xu + B *ᵥ actuatorAction ξd (ud + vd) (ud + ed) + w) -
      (A *ᵥ xu + B *ᵥ actuatorAction ξd (ud - vd) (ud - ed) + w) = _
  rw [show (A *ᵥ xu + B *ᵥ actuatorAction ξd (ud + vd) (ud + ed) + w) -
        (A *ᵥ xu + B *ᵥ actuatorAction ξd (ud - vd) (ud - ed) + w) =
      B *ᵥ actuatorAction ξd (ud + vd) (ud + ed) - B *ᵥ actuatorAction ξd (ud - vd) (ud - ed) by
        abel, ← Matrix.mulVec_sub, hact, Matrix.mulVec_smul]

@[simp]
theorem regimeNextState_zero_zero [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    regimeNextState A B Φ 0 0 xu xBar xHat vd ed w =
      openLoopNextState A B Φ xu xHat ed w := by
  ext j
  simp only [regimeNextState_def, plantNextState_apply, actuatorAction_zero, controllerState_zero,
    lqrAction_def, openLoopNextState_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_add]
  ring

@[simp]
theorem regimeNextState_one_zero [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    regimeNextState A B Φ 1 0 xu xBar xHat vd ed w =
      sensingLoopNextState A B Φ xu xBar ed w := by
  ext j
  simp only [regimeNextState_def, plantNextState_apply, actuatorAction_zero, controllerState_one,
    lqrAction_def, sensingLoopNextState_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_add]
  ring

@[simp]
theorem regimeNextState_zero_one [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    regimeNextState A B Φ 0 1 xu xBar xHat vd ed w =
      actuatingLoopNextState A B Φ xu xHat vd w := by
  ext j
  simp only [regimeNextState_def, plantNextState_apply, actuatorAction_one, controllerState_zero,
    lqrAction_def, actuatingLoopNextState_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_add]
  ring

@[simp]
theorem regimeNextState_one_one [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (Φ : Matrix p d ℝ) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    regimeNextState A B Φ 1 1 xu xBar xHat vd ed w =
      closedLoopNextState A B Φ xu xBar vd w := by
  ext j
  simp only [regimeNextState_def, plantNextState_apply, actuatorAction_one, controllerState_one,
    lqrAction_def, closedLoopNextState_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_add]
  ring

/-- Four-corner bilinear combination of the four regime state evolutions for binary transmission
indicators $\xi^u, \xi^d \in \{0, 1\}$. -/
theorem regimeNextState_eq_four_corners [Fintype d] [Fintype p] (A : Matrix d d ℝ)
    (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) {ξu ξd : ℝ} (hξu : ξu = 0 ∨ ξu = 1)
    (hξd : ξd = 0 ∨ ξd = 1) (xu xBar xHat : d → ℝ) (vd ed : p → ℝ) (w : d → ℝ) :
    regimeNextState A B Φ ξu ξd xu xBar xHat vd ed w =
      ((1 - ξu) * (1 - ξd)) • openLoopNextState A B Φ xu xHat ed w +
        (ξu * (1 - ξd)) • sensingLoopNextState A B Φ xu xBar ed w +
        ((1 - ξu) * ξd) • actuatingLoopNextState A B Φ xu xHat vd w +
        (ξu * ξd) • closedLoopNextState A B Φ xu xBar vd w := by
  rcases hξu with rfl | rfl <;> rcases hξd with rfl | rfl <;> simp

/-- Error-residual expansion of `openLoopNextState` when $x^u = \hat{x}^u - e^u$. -/
theorem openLoopNextState_eq_error_decomp [Fintype d] [Fintype p] (A : Matrix d d ℝ)
    (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (xHat eu : d → ℝ) (ed : p → ℝ) (w : d → ℝ) :
    openLoopNextState A B Φ (xHat - eu) xHat ed w =
      closedLoopMatrix A B Φ *ᵥ xHat - A *ᵥ eu - B *ᵥ ed + w := by
  ext j
  simp only [openLoopNextState_def, closedLoopMatrix_def, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
  ring

/-- Error-residual expansion of `sensingLoopNextState` when $x^u = \hat{x}^u - e^u$ and
$\bar{x}^u = x^u + v^u = \hat{x}^u - e^u + v^u$. -/
theorem sensingLoopNextState_eq_error_decomp [Fintype d] [Fintype p] (A : Matrix d d ℝ)
    (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (xHat eu vu : d → ℝ) (ed : p → ℝ) (w : d → ℝ) :
    sensingLoopNextState A B Φ (xHat - eu) (xHat - eu + vu) ed w =
      closedLoopMatrix A B Φ *ᵥ xHat - closedLoopMatrix A B Φ *ᵥ eu -
        (B * Φ) *ᵥ vu - B *ᵥ ed + w := by
  ext j
  simp only [sensingLoopNextState_def, closedLoopMatrix_def, Matrix.mulVec_sub,
    Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
  ring

/-- Error-residual expansion of `actuatingLoopNextState` when $x^u = \hat{x}^u - e^u$. -/
theorem actuatingLoopNextState_eq_error_decomp [Fintype d] [Fintype p] (A : Matrix d d ℝ)
    (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (xHat eu : d → ℝ) (vd : p → ℝ) (w : d → ℝ) :
    actuatingLoopNextState A B Φ (xHat - eu) xHat vd w =
      closedLoopMatrix A B Φ *ᵥ xHat - A *ᵥ eu - B *ᵥ vd + w := by
  ext j
  simp only [actuatingLoopNextState_def, closedLoopMatrix_def, Matrix.mulVec_sub,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
  ring

/-- Error-residual expansion of `closedLoopNextState` when $x^u = \hat{x}^u - e^u$ and
$\bar{x}^u = x^u + v^u = \hat{x}^u - e^u + v^u$. -/
theorem closedLoopNextState_eq_error_decomp [Fintype d] [Fintype p] (A : Matrix d d ℝ)
    (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (xHat eu vu : d → ℝ) (vd : p → ℝ) (w : d → ℝ) :
    closedLoopNextState A B Φ (xHat - eu) (xHat - eu + vu) vd w =
      closedLoopMatrix A B Φ *ᵥ xHat - closedLoopMatrix A B Φ *ᵥ eu -
        (B * Φ) *ᵥ vu - B *ᵥ vd + w := by
  ext j
  simp only [closedLoopNextState_def, closedLoopMatrix_def, Matrix.mulVec_sub,
    Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
  ring

end FourRegimes

end Papers.arxiv_2101_11647
