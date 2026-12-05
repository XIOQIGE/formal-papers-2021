module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, Ryan K. Cosner, Ugo Rosolia,
   Aaron D. Ames, Dimitra Panagou, "Multi-rate Control Design under Input Constraints via
   Fixed-Time Barrier Functions", arXiv:2103.03695 (v1), https://arxiv.org/abs/2103.03695, DOI:
   https://doi.org/10.1109/LCSYS.2021.3084322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FixedTimeBarrier
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.PontryaginDifference
public import PaperLib.Optimization.Control.ZeroOrderHold
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Definitions for Multi-Rate Control via Fixed-Time Barrier Functions

Core mathematical definitions and foundational API lemmas for the multi-rate control framework of
Garg, Cosner, Rosolia, Ames, and Panagou (`arXiv:2103.03695v1`):

1. **Control-affine plant and trajectories**: `gMulVec`, `ControlAffinePlant`,
   `polytopicInputSet`, `closedLoopField`, `IsClosedLoopSol`, and `IsIntervalSol`.
2. **Periodic safety, conditional invariance, FxT-DoA, and FxT barrier functions**:
   `IsPeriodicallySafe`, `IsConditionallyInvariant`, `IsFxTDoA`, `fxtSuperlevelSet`,
   literal-sign (`signedLiteralFxtBarrierRHS`, `literalFxtSettlingTime`, `literalFxtDoA`,
   `IsSignedLiteralFxtBarrier`) and repaired (`repairedFxtDoA`, `IsRepairedFxtBarrier`)
   fixed-time barrier predicates.
3. **Reference model and MPC FTOCP**: `zohA`, `zohB`, `IsRefSegment`, `MpcProblem`,
   `mpcStateSeq`, `mpcCost`, `IsMpcFeasible`, and `IsMpcOptimal`.
4. **Tube balls, quadratic barrier, low-level QP, assumptions, and Segway sets**: `tubeD`,
   `tubeC`, `candidateBarrierH` with derivatives, Lie derivatives, packed QP (`qpVarPack`,
   `lowLevelQPGrad`, `lowLevelQPMat`, `lowLevelQPRhs`, `IsLowLevelQPFeasible`, `IsLowLevelQPOpt`,
   `IsSignedLiteralLowLevelQPFeasible`), standing assumptions (`AssumQPFeasBd`,
   `AssumLowLevelLiteral`, `AssumLowLevelRepaired`, `AssumInvarianceLiteral`,
   `AssumInvarianceRepaired`), and Segway sets.

## Source correspondence

- Problem formulation and safety/barrier notions: `ControlAffinePlant`, `polytopicInputSet`,
  `closedLoopField`, `IsClosedLoopSol`, `IsPeriodicallySafe`, `IsConditionallyInvariant`,
  `IsFxTDoA`, `IsSignedLiteralFxtBarrier`, `IsRepairedFxtBarrier`.
- Multi-rate planner and low-level QP: `zohA`, `zohB`, `IsRefSegment`, `MpcProblem`,
  `mpcStateSeq`, `mpcCost`, `IsMpcFeasible`, `IsMpcOptimal`, `tubeD`, `tubeC`,
  `candidateBarrierH`, `IsLowLevelQPFeasible`, `IsLowLevelQPOpt`,
  `IsSignedLiteralLowLevelQPFeasible`.
- Closed-loop assumptions and Segway case study: `AssumQPFeasBd`,
  `frontier_closedBall_subset_sphere`, `AssumLowLevelLiteral`, `AssumLowLevelRepaired`,
  `AssumInvarianceLiteral`, `AssumInvarianceRepaired`, `segwayTargetSet`,
  `segwayTargetSetScenario2`, `segwayTerminalSet`, `segwayInputSet`, `segwayHighLevelInputSet`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03695

open scoped InnerProductSpace Matrix Pointwise

/-! ## 1. Control-Affine Plant and Polytopic Input Constraints -/

section PlantAndSolutions

/-- Apply input matrix `G` to a Euclidean control vector `u`. -/
def gMulVec {nx nu : ℕ} (G : Matrix (Fin nx) (Fin nu) ℝ)
    (u : EuclideanSpace ℝ (Fin nu)) : EuclideanSpace ℝ (Fin nx) :=
  WithLp.toLp 2 (G *ᵥ u.ofLp)
theorem gMulVec_def {nx nu : ℕ} (G : Matrix (Fin nx) (Fin nu) ℝ)
    (u : EuclideanSpace ℝ (Fin nu)) : gMulVec G u = WithLp.toLp 2 (G *ᵥ u.ofLp) := rfl
@[simp, grind =] theorem gMulVec_zero_mat {nx nu : ℕ} (u : EuclideanSpace ℝ (Fin nu)) :
    gMulVec (0 : Matrix (Fin nx) (Fin nu) ℝ) u = 0 := by ext i; simp [gMulVec_def]
@[simp, grind =] theorem gMulVec_zero_vec {nx nu : ℕ} (G : Matrix (Fin nx) (Fin nu) ℝ) :
    gMulVec G (0 : EuclideanSpace ℝ (Fin nu)) = 0 := by ext i; simp [gMulVec_def]
@[simp, grind =] theorem gMulVec_add_vec {nx nu : ℕ} (G : Matrix (Fin nx) (Fin nu) ℝ)
    (u v : EuclideanSpace ℝ (Fin nu)) :
    gMulVec G (u + v) = gMulVec G u + gMulVec G v := by ext i; simp [gMulVec_def, Matrix.mulVec_add]
@[simp, grind =] theorem gMulVec_smul_vec {nx nu : ℕ} (G : Matrix (Fin nx) (Fin nu) ℝ) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin nu)) :
    gMulVec G (a • u) = a • gMulVec G u := by ext i; simp [gMulVec_def, Matrix.mulVec_smul]

open scoped Matrix.Norms.L2Operator in
/-- Nonlinear control-affine plant $\dot{x} = f(x) + g(x) u$ with locally Lipschitz drift and
input matrix vanishing at the origin. -/
@[ext]
structure ControlAffinePlant (nx nu : ℕ) where
  /-- State drift vector field. -/
  drift : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)
  /-- State-dependent input matrix field. -/
  inputMat : EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nu) ℝ
  /-- Local Lipschitz continuity of `drift`. -/
  drift_locLip : LocallyLipschitz drift
  /-- Local Lipschitz continuity of `inputMat` in the $\ell_2$ operator norm. -/
  inputMat_locLip : LocallyLipschitz inputMat
  /-- Equilibrium condition `drift 0 = 0`. -/
  drift_zero : drift 0 = 0
  /-- Vanishing condition `inputMat 0 = 0`. -/
  inputMat_zero : inputMat 0 = 0

/-- Polytopic input constraint set $\{u \in \mathbb{R}^{n_u} \mid A_u u \le b_u\}$. -/
def polytopicInputSet {nu m : ℕ} (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin nu)) := {u | ∀ j, (Au *ᵥ u.ofLp) j ≤ bu j}
theorem polytopicInputSet_def {nu m : ℕ} (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ) :
    polytopicInputSet Au bu = {u | ∀ j, (Au *ᵥ u.ofLp) j ≤ bu j} := rfl
@[simp, grind =] theorem mem_polytopicInputSet_iff {nu m : ℕ} {Au : Matrix (Fin m) (Fin nu) ℝ}
    {bu : Fin m → ℝ} {u : EuclideanSpace ℝ (Fin nu)} :
    u ∈ polytopicInputSet Au bu ↔ ∀ j, (Au *ᵥ u.ofLp) j ≤ bu j := Iff.rfl

/-- Closed-loop vector field $f_{\mathrm{cl}}(t, x) = f(x) + g(x) u(t, x)$. -/
def closedLoopField {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) :=
  plant.drift x + gMulVec (plant.inputMat x) (u t x)
theorem closedLoopField_def {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (u : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    closedLoopField plant u t x = plant.drift x + gMulVec (plant.inputMat x) (u t x) := rfl

/-- Closed-loop forward solution predicate on `[0, ∞)`. -/
def IsClosedLoopSol {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t
theorem isClosedLoopSol_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) :
    IsClosedLoopSol fcl x₀ x = (x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t) := rfl
@[simp, grind =] theorem isClosedLoopSol_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)} :
    IsClosedLoopSol fcl x₀ x ↔ x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t := Iff.rfl
theorem IsClosedLoopSol.apply_zero {nx : ℕ} {fcl : ℝ → EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nx)} {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hx : IsClosedLoopSol fcl x₀ x) : x 0 = x₀ := hx.1
theorem IsClosedLoopSol.continuousOn {nx : ℕ} {fcl : ℝ → EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nx)} {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hx : IsClosedLoopSol fcl x₀ x) : ContinuousOn x (Set.Ici 0) := hx.2.1
theorem IsClosedLoopSol.hasDerivWithinAt {nx : ℕ} {fcl : ℝ → EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nx)} {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hx : IsClosedLoopSol fcl x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t := hx.2.2 t ht

/-- Finite-interval forward solution predicate on `[a, b]`. -/
def IsIntervalSol {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (a b : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  x a = x₀ ∧ ContinuousOn x (Set.Icc a b) ∧
    ∀ t ∈ Set.Ico a b, HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t
theorem isIntervalSol_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (a b : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) :
    IsIntervalSol fcl a b x₀ x = (x a = x₀ ∧ ContinuousOn x (Set.Icc a b) ∧
      ∀ t ∈ Set.Ico a b, HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t) := rfl
@[simp, grind =] theorem isIntervalSol_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {a b : ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)} :
    IsIntervalSol fcl a b x₀ x ↔ x a = x₀ ∧ ContinuousOn x (Set.Icc a b) ∧
      ∀ t ∈ Set.Ico a b, HasDerivWithinAt x (fcl t (x t)) (Set.Ici t) t := Iff.rfl

/-- Restricting a closed-loop solution to `[a, b]` with `0 ≤ a` yields an `IsIntervalSol`. -/
theorem IsClosedLoopSol.isIntervalSol {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {x₀ : EuclideanSpace ℝ (Fin nx)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hx : IsClosedLoopSol fcl x₀ x) {a b : ℝ} (ha : 0 ≤ a) :
    IsIntervalSol fcl a b (x a) x :=
  ⟨rfl, hx.continuousOn.mono fun _ ht ↦ ha.trans ht.1,
    fun t ht ↦ hx.hasDerivWithinAt (t := t) (ha.trans ht.1)⟩

end PlantAndSolutions

/-! ## 2. Periodic Safety, Conditional Invariance, FxT-DoA, and FxT Barriers -/

section SafetyAndBarriers

/-- Periodic safety of `XT` with respect to safe set `X` and period `T > 0`. -/
def IsPeriodicallySafe {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (XT X : Set (EuclideanSpace ℝ (Fin nx))) (T : ℝ) : Prop :=
  XT ⊆ X ∧ 0 < T ∧ ∀ x₀ ∈ XT, ∀ x, IsClosedLoopSol fcl x₀ x →
    (∀ i : ℕ, 0 < i → x ((i : ℝ) * T) ∈ XT) ∧ ∀ t, 0 ≤ t → x t ∈ X
theorem isPeriodicallySafe_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (XT X : Set (EuclideanSpace ℝ (Fin nx))) (T : ℝ) :
    IsPeriodicallySafe fcl XT X T = (XT ⊆ X ∧ 0 < T ∧
      ∀ x₀ ∈ XT, ∀ x, IsClosedLoopSol fcl x₀ x →
        (∀ i : ℕ, 0 < i → x ((i : ℝ) * T) ∈ XT) ∧ ∀ t, 0 ≤ t → x t ∈ X) := rfl
@[simp, grind =] theorem isPeriodicallySafe_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {XT X : Set (EuclideanSpace ℝ (Fin nx))} {T : ℝ} :
    IsPeriodicallySafe fcl XT X T ↔ XT ⊆ X ∧ 0 < T ∧
      ∀ x₀ ∈ XT, ∀ x, IsClosedLoopSol fcl x₀ x →
        (∀ i : ℕ, 0 < i → x ((i : ℝ) * T) ∈ XT) ∧ ∀ t, 0 ≤ t → x t ∈ X := Iff.rfl

/-- Conditional flow-invariance of `X` from `XT`. -/
def IsConditionallyInvariant {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (XT X : Set (EuclideanSpace ℝ (Fin nx))) : Prop :=
  XT ⊆ X ∧ ∀ x₀ ∈ XT, ∀ x, IsClosedLoopSol fcl x₀ x → ∀ t, 0 ≤ t → x t ∈ X
theorem isConditionallyInvariant_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (XT X : Set (EuclideanSpace ℝ (Fin nx))) :
    IsConditionallyInvariant fcl XT X =
      (XT ⊆ X ∧ ∀ x₀ ∈ XT, ∀ x, IsClosedLoopSol fcl x₀ x → ∀ t, 0 ≤ t → x t ∈ X) := rfl
@[simp, grind =] theorem isConditionallyInvariant_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {XT X : Set (EuclideanSpace ℝ (Fin nx))} :
    IsConditionallyInvariant fcl XT X ↔
      XT ⊆ X ∧ ∀ x₀ ∈ XT, ∀ x, IsClosedLoopSol fcl x₀ x → ∀ t, 0 ≤ t → x t ∈ X := Iff.rfl

/-- Periodic safety implies conditional flow-invariance of `X`. -/
theorem IsPeriodicallySafe.isConditionallyInvariant {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {XT X : Set (EuclideanSpace ℝ (Fin nx))} {T : ℝ}
    (h : IsPeriodicallySafe fcl XT X T) : IsConditionallyInvariant fcl XT X :=
  ⟨h.1, fun x₀ hx₀ x hx ↦ (h.2.2 x₀ hx₀ x hx).2⟩

/-- Fixed-time domain of attraction (`IsFxTDoA`) of target set `C` within horizon `T > 0`. -/
def IsFxTDoA {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (C : Set (EuclideanSpace ℝ (Fin nx))) (T : ℝ)
    (DC : Set (EuclideanSpace ℝ (Fin nx))) : Prop :=
  0 < T ∧ ∀ x₀ ∈ DC, ∀ x, IsClosedLoopSol fcl x₀ x →
    (∀ t ∈ Set.Ico 0 T, x t ∈ DC) ∧
    ∃ TC ∈ Set.Icc 0 T, ∃ y ∈ C, Filter.Tendsto x (nhdsWithin TC (Set.Icc 0 T)) (nhds y)
theorem isFxTDoA_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (C : Set (EuclideanSpace ℝ (Fin nx))) (T : ℝ)
    (DC : Set (EuclideanSpace ℝ (Fin nx))) :
    IsFxTDoA fcl C T DC = (0 < T ∧ ∀ x₀ ∈ DC, ∀ x, IsClosedLoopSol fcl x₀ x →
      (∀ t ∈ Set.Ico 0 T, x t ∈ DC) ∧ ∃ TC ∈ Set.Icc 0 T, ∃ y ∈ C,
        Filter.Tendsto x (nhdsWithin TC (Set.Icc 0 T)) (nhds y)) := rfl
@[simp, grind =] theorem isFxTDoA_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {C : Set (EuclideanSpace ℝ (Fin nx))} {T : ℝ} {DC : Set (EuclideanSpace ℝ (Fin nx))} :
    IsFxTDoA fcl C T DC ↔ 0 < T ∧ ∀ x₀ ∈ DC, ∀ x, IsClosedLoopSol fcl x₀ x →
      (∀ t ∈ Set.Ico 0 T, x t ∈ DC) ∧ ∃ TC ∈ Set.Icc 0 T, ∃ y ∈ C,
        Filter.Tendsto x (nhdsWithin TC (Set.Icc 0 T)) (nhds y) := Iff.rfl

/-- Continuous closed-loop trajectories hitting `C` at some `TC ∈ [0, T]` satisfy `IsFxTDoA`. -/
theorem isFxTDoA_of_mem_Icc {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {C DC : Set (EuclideanSpace ℝ (Fin nx))} {T : ℝ} (hT : 0 < T)
    (h : ∀ x₀ ∈ DC, ∀ x, IsClosedLoopSol fcl x₀ x →
      (∀ t ∈ Set.Ico 0 T, x t ∈ DC) ∧ ∃ TC ∈ Set.Icc 0 T, x TC ∈ C) :
    IsFxTDoA fcl C T DC := by
  refine ⟨hT, fun x₀ hx₀ x hx ↦ ?_⟩
  obtain ⟨hStay, TC, hTC, hxTC⟩ := h x₀ hx₀ x hx
  exact ⟨hStay, TC, hTC, x TC, hxTC, (hx.continuousOn TC hTC.1).mono fun _ hs ↦ hs.1⟩

/-- Zero superlevel set $\{x \mid 0 \le h(x)\}$ of a barrier function `h`. -/
def fxtSuperlevelSet {nx : ℕ} (h : EuclideanSpace ℝ (Fin nx) → ℝ) :
    Set (EuclideanSpace ℝ (Fin nx)) := {x | 0 ≤ h x}
theorem fxtSuperlevelSet_def {nx : ℕ} (h : EuclideanSpace ℝ (Fin nx) → ℝ) :
    fxtSuperlevelSet h = {x | 0 ≤ h x} := rfl
@[simp, grind =] theorem mem_fxtSuperlevelSet_iff {nx : ℕ} {h : EuclideanSpace ℝ (Fin nx) → ℝ}
    {x : EuclideanSpace ℝ (Fin nx)} : x ∈ fxtSuperlevelSet h ↔ 0 ≤ h x := Iff.rfl

/-- Literal-sign barrier right-hand side $-\delta h + \alpha \max(0, -h)^{1+1/\mu} +
\alpha \max(0, -h)^{1-1/\mu}$, using the nonnegative power base $\max(0, -h)$ to avoid
negative-base real power totalizations while preserving the literal linear term $-\delta h$. -/
noncomputable def signedLiteralFxtBarrierRHS (δ α μ hVal : ℝ) : ℝ :=
  -δ * hVal + α * (max 0 (-hVal)) ^ (1 + 1 / μ) + α * (max 0 (-hVal)) ^ (1 - 1 / μ)
theorem signedLiteralFxtBarrierRHS_def (δ α μ hVal : ℝ) : signedLiteralFxtBarrierRHS δ α μ hVal =
    -δ * hVal + α * (max 0 (-hVal)) ^ (1 + 1 / μ) + α * (max 0 (-hVal)) ^ (1 - 1 / μ) := rfl

/-- Literal fixed-time barrier settling time formula from the source paper. -/
noncomputable def literalFxtSettlingTime (α r μ k rBar : ℝ) : ℝ :=
  if r < rBar then μ * Real.pi / (α * Real.sqrt (1 - rBar ^ 2)) else μ * k / (α * (1 - k))
theorem literalFxtSettlingTime_def (α r μ k rBar : ℝ) :
    literalFxtSettlingTime α r μ k rBar = if r < rBar
      then μ * Real.pi / (α * Real.sqrt (1 - rBar ^ 2)) else μ * k / (α * (1 - k)) := rfl

/-- Literal domain of attraction set associated with the source barrier definition. -/
noncomputable def literalFxtDoA {nx : ℕ} (h : EuclideanSpace ℝ (Fin nx) → ℝ) (r k μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx)) :=
  if r < 1 then Set.univ else {x | -(k ^ μ * (r - Real.sqrt (r ^ 2 - 1)) ^ μ) ≤ h x}
theorem literalFxtDoA_def {nx : ℕ} (h : EuclideanSpace ℝ (Fin nx) → ℝ) (r k μ : ℝ) :
    literalFxtDoA h r k μ = if r < 1 then Set.univ
      else {x | -(k ^ μ * (r - Real.sqrt (r ^ 2 - 1)) ^ μ) ≤ h x} := rfl

/-- Literal-sign fixed-time barrier predicate using `literalFxtDoA` and
`signedLiteralFxtBarrierRHS` (positive power base, literal $-\delta h$ sign). -/
def IsSignedLiteralFxtBarrier {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (h : EuclideanSpace ℝ (Fin nx) → ℝ) (δ α μ k rBar : ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ 0 < α ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧ 0 < rBar ∧ rBar < 1 ∧
    ∀ t, 0 ≤ t → ∀ x ∈ literalFxtDoA h (δ / (2 * α)) k μ,
      signedLiteralFxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x)
theorem isSignedLiteralFxtBarrier_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (h : EuclideanSpace ℝ (Fin nx) → ℝ) (δ α μ k rBar : ℝ) :
    IsSignedLiteralFxtBarrier fcl h δ α μ k rBar =
      (ContDiff ℝ 1 h ∧ 0 < α ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧ 0 < rBar ∧ rBar < 1 ∧
        ∀ t, 0 ≤ t → ∀ x ∈ literalFxtDoA h (δ / (2 * α)) k μ,
          signedLiteralFxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x)) := rfl
@[simp, grind =] theorem isSignedLiteralFxtBarrier_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ k rBar : ℝ} :
    IsSignedLiteralFxtBarrier fcl h δ α μ k rBar ↔
      ContDiff ℝ 1 h ∧ 0 < α ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧ 0 < rBar ∧ rBar < 1 ∧
        ∀ t, 0 ≤ t → ∀ x ∈ literalFxtDoA h (δ / (2 * α)) k μ,
          signedLiteralFxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x) := Iff.rfl

/-- Repaired sublevel domain of attraction $\{x \mid -\mathrm{ODE.fxtDoaBound}(r,k,\mu) \le h(x)\}$.
-/
noncomputable def repairedFxtDoA {nx : ℕ} (h : EuclideanSpace ℝ (Fin nx) → ℝ)
    (r k μ : ℝ) : Set (EuclideanSpace ℝ (Fin nx)) := {x | -ODE.fxtDoaBound r k μ ≤ h x}
theorem repairedFxtDoA_def {nx : ℕ} (h : EuclideanSpace ℝ (Fin nx) → ℝ) (r k μ : ℝ) :
    repairedFxtDoA h r k μ = {x | -ODE.fxtDoaBound r k μ ≤ h x} := rfl
@[simp, grind =] theorem mem_repairedFxtDoA_iff {nx : ℕ} {h : EuclideanSpace ℝ (Fin nx) → ℝ}
    {r k μ : ℝ} {x : EuclideanSpace ℝ (Fin nx)} :
    x ∈ repairedFxtDoA h r k μ ↔ -ODE.fxtDoaBound r k μ ≤ h x := Iff.rfl

/-- Repaired fixed-time barrier predicate using `repairedFxtDoA` and `ODE.fxtBarrierRHS`. -/
def IsRepairedFxtBarrier {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (h : EuclideanSpace ℝ (Fin nx) → ℝ) (δ α μ k : ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ 0 < α ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
    ∀ t, 0 ≤ t → ∀ x ∈ repairedFxtDoA h (δ / (2 * α)) k μ,
      ODE.fxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x)
theorem isRepairedFxtBarrier_def {nx : ℕ}
    (fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (h : EuclideanSpace ℝ (Fin nx) → ℝ) (δ α μ k : ℝ) :
    IsRepairedFxtBarrier fcl h δ α μ k =
      (ContDiff ℝ 1 h ∧ 0 < α ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
        ∀ t, 0 ≤ t → ∀ x ∈ repairedFxtDoA h (δ / (2 * α)) k μ,
          ODE.fxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x)) := rfl
@[simp, grind =] theorem isRepairedFxtBarrier_iff {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ k : ℝ} :
    IsRepairedFxtBarrier fcl h δ α μ k ↔
      ContDiff ℝ 1 h ∧ 0 < α ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
        ∀ t, 0 ≤ t → ∀ x ∈ repairedFxtDoA h (δ / (2 * α)) k μ,
          ODE.fxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x) := Iff.rfl

end SafetyAndBarriers

/-! ## 3. Reference Model and High-Level MPC FTOCP -/

section ReferenceAndMPC

/-- Zero-order hold discrete-time state transition matrix $\bar{A} = e^{AT}$. -/
noncomputable def zohA {nx : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ) (T : ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ := Dynamics.zohStateMat A T
theorem zohA_def {nx : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ) (T : ℝ) :
    zohA A T = Dynamics.zohStateMat A T := rfl

/-- Zero-order hold discrete-time input matrix $\bar{B} = \int_0^T e^{A(T-\eta)} B \, d\eta$. -/
noncomputable def zohB {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (T : ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  Dynamics.zohInputMat A B T
theorem zohB_def {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (T : ℝ) : zohB A B T = Dynamics.zohInputMat A B T := rfl

/-- Continuous-time reference trajectory segment on `[i * T, (i + 1) * T)` under constant
input `um` with left limit `ziNext` at `(i + 1) * T`. -/
def IsRefSegment {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (T : ℝ) (i : ℕ)
    (z : ℝ → EuclideanSpace ℝ (Fin nx)) (ziNext : EuclideanSpace ℝ (Fin nx))
    (um : EuclideanSpace ℝ (Fin nu)) : Prop :=
  0 < T ∧ ContinuousOn z (Set.Ico ((i : ℝ) * T) ((i + 1 : ℕ) * T)) ∧
    (∀ t ∈ Set.Ioo ((i : ℝ) * T) ((i + 1 : ℕ) * T),
      HasDerivAt z (WithLp.toLp 2 (A *ᵥ (z t).ofLp + B *ᵥ um.ofLp)) t) ∧
    Filter.Tendsto z (nhdsWithin ((i + 1 : ℕ) * T) (Set.Iio ((i + 1 : ℕ) * T))) (nhds ziNext)
theorem isRefSegment_def {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (T : ℝ) (i : ℕ)
    (z : ℝ → EuclideanSpace ℝ (Fin nx)) (ziNext : EuclideanSpace ℝ (Fin nx))
    (um : EuclideanSpace ℝ (Fin nu)) :
    IsRefSegment A B T i z ziNext um = (0 < T ∧
      ContinuousOn z (Set.Ico ((i : ℝ) * T) ((i + 1 : ℕ) * T)) ∧
      (∀ t ∈ Set.Ioo ((i : ℝ) * T) ((i + 1 : ℕ) * T),
        HasDerivAt z (WithLp.toLp 2 (A *ᵥ (z t).ofLp + B *ᵥ um.ofLp)) t) ∧
      Filter.Tendsto z (nhdsWithin ((i + 1 : ℕ) * T) (Set.Iio ((i + 1 : ℕ) * T)))
        (nhds ziNext)) := rfl
@[simp, grind =] theorem isRefSegment_iff {nx nu : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ} {T : ℝ} {i : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin nx)} {ziNext : EuclideanSpace ℝ (Fin nx)}
    {um : EuclideanSpace ℝ (Fin nu)} :
    IsRefSegment A B T i z ziNext um ↔ 0 < T ∧
      ContinuousOn z (Set.Ico ((i : ℝ) * T) ((i + 1 : ℕ) * T)) ∧
      (∀ t ∈ Set.Ioo ((i : ℝ) * T) ((i + 1 : ℕ) * T),
        HasDerivAt z (WithLp.toLp 2 (A *ᵥ (z t).ofLp + B *ᵥ um.ofLp)) t) ∧
      Filter.Tendsto z (nhdsWithin ((i + 1 : ℕ) * T) (Set.Iio ((i + 1 : ℕ) * T)))
        (nhds ziNext) := Iff.rfl

/-- Parameter specification of the high-level discrete-time MPC problem of horizon `N`. -/
@[ext]
structure MpcProblem (nx nu N : ℕ) where
  /-- Continuous-time reference drift matrix. -/ A : Matrix (Fin nx) (Fin nx) ℝ
  /-- Continuous-time reference input matrix. -/ B : Matrix (Fin nx) (Fin nu) ℝ
  /-- High-level sampling period. -/ T : ℝ
  /-- Inner tube ball radius. -/ c : ℝ
  /-- Outer tube ball radius. -/ d : ℝ
  /-- Stage state weighting matrix. -/ Q : Matrix (Fin nx) (Fin nx) ℝ
  /-- Terminal state weighting matrix. -/ Qf : Matrix (Fin nx) (Fin nx) ℝ
  /-- Stage input weighting matrix. -/ R : Matrix (Fin nu) (Fin nu) ℝ
  /-- Periodic target set. -/ XT : Set (EuclideanSpace ℝ (Fin nx))
  /-- Terminal invariant set. -/ XF : Set (EuclideanSpace ℝ (Fin nx))
  /-- High-level input constraint set. -/ Um : Set (EuclideanSpace ℝ (Fin nu))

/-- Discrete-time MPC predicted state sequence of length `N + 1`. -/
def mpcStateSeq {nx nu N : ℕ} (Abar : Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Matrix (Fin nx) (Fin nu) ℝ) (z0 : EuclideanSpace ℝ (Fin nx))
    (v : Fin N → EuclideanSpace ℝ (Fin nu)) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin nx) :=
  Nat.rec (motive := fun n ↦ n ≤ N → EuclideanSpace ℝ (Fin nx)) (fun _ ↦ z0)
    (fun j rec hj ↦
      WithLp.toLp 2 (Abar *ᵥ (rec (Nat.le_of_succ_le hj)).ofLp + Bbar *ᵥ (v ⟨j, hj⟩).ofLp))
    k.1 (Nat.lt_succ_iff.mp k.2)
theorem mpcStateSeq_def {nx nu N : ℕ} (Abar : Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Matrix (Fin nx) (Fin nu) ℝ) (z0 : EuclideanSpace ℝ (Fin nx))
    (v : Fin N → EuclideanSpace ℝ (Fin nu)) (k : Fin (N + 1)) :
    mpcStateSeq Abar Bbar z0 v k =
      Nat.rec (motive := fun n ↦ n ≤ N → EuclideanSpace ℝ (Fin nx)) (fun _ ↦ z0)
        (fun j rec hj ↦
          WithLp.toLp 2 (Abar *ᵥ (rec (Nat.le_of_succ_le hj)).ofLp + Bbar *ᵥ (v ⟨j, hj⟩).ofLp))
        k.1 (Nat.lt_succ_iff.mp k.2) := rfl
@[simp, grind =] theorem mpcStateSeq_zero {nx nu N : ℕ} (Abar : Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Matrix (Fin nx) (Fin nu) ℝ) (z0 : EuclideanSpace ℝ (Fin nx))
    (v : Fin N → EuclideanSpace ℝ (Fin nu)) :
    mpcStateSeq Abar Bbar z0 v 0 = z0 := by simp [mpcStateSeq_def]
@[simp, grind =] theorem mpcStateSeq_succ {nx nu N : ℕ} (Abar : Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Matrix (Fin nx) (Fin nu) ℝ) (z0 : EuclideanSpace ℝ (Fin nx))
    (v : Fin N → EuclideanSpace ℝ (Fin nu)) (j : Fin N) :
    mpcStateSeq Abar Bbar z0 v j.succ = WithLp.toLp 2
      (Abar *ᵥ (mpcStateSeq Abar Bbar z0 v j.castSucc).ofLp + Bbar *ᵥ (v j).ofLp) := rfl

/-- Bridge equating `mpcStateSeq` with `Matrix.controlTrajectory`. -/
theorem mpcStateSeq_eq_controlTrajectory {nx nu N : ℕ} (Abar : Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Matrix (Fin nx) (Fin nu) ℝ) (z0 : EuclideanSpace ℝ (Fin nx))
    (v : Fin N → EuclideanSpace ℝ (Fin nu)) (k : Fin (N + 1)) :
    (mpcStateSeq Abar Bbar z0 v k).ofLp = Matrix.controlTrajectory Abar Bbar z0.ofLp
      (fun j ↦ if hj : j < N then (v ⟨j, hj⟩).ofLp else 0) k.1 := by
  induction k using Fin.induction with
  | zero => simp [mpcStateSeq_zero]
  | succ j ih =>
    rw [Fin.val_castSucc] at ih
    rw [mpcStateSeq_succ, Fin.val_succ, Matrix.controlTrajectory_succ, ← ih, dite_eq_left j.isLt]

/-- Quadratic finite-horizon MPC objective cost. -/
noncomputable def mpcCost {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  let z := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
  (∑ k : Fin N, ((z k.castSucc).ofLp ⬝ᵥ (P.Q *ᵥ (z k.castSucc).ofLp) +
      (v k).ofLp ⬝ᵥ (P.R *ᵥ (v k).ofLp))) +
    (z (Fin.last N)).ofLp ⬝ᵥ (P.Qf *ᵥ (z (Fin.last N)).ofLp)
theorem mpcCost_def {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) :
    mpcCost P z0 v = let z := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
      (∑ k : Fin N, ((z k.castSucc).ofLp ⬝ᵥ (P.Q *ᵥ (z k.castSucc).ofLp) +
          (v k).ofLp ⬝ᵥ (P.R *ᵥ (v k).ofLp))) +
        (z (Fin.last N)).ofLp ⬝ᵥ (P.Qf *ᵥ (z (Fin.last N)).ofLp) := rfl

/-- Feasibility predicate for the high-level MPC FTOCP. -/
def IsMpcFeasible {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (xCur z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) : Prop :=
  let z := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
  (∀ k : Fin N, ‖z k.succ - z k.castSucc‖ ≤ P.d - P.c) ∧
    (∀ k : Fin N, z k.castSucc ∈ P.XT.pontryaginDiff (Metric.closedBall 0 P.c)) ∧
    (∀ k : Fin N, v k ∈ P.Um) ∧ (z0 - xCur ∈ Metric.closedBall 0 P.c) ∧ (z (Fin.last N) ∈ P.XF)
theorem isMpcFeasible_def {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (xCur z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) :
    IsMpcFeasible P xCur z0 v = (let z := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
      (∀ k : Fin N, ‖z k.succ - z k.castSucc‖ ≤ P.d - P.c) ∧
        (∀ k : Fin N, z k.castSucc ∈ P.XT.pontryaginDiff (Metric.closedBall 0 P.c)) ∧
        (∀ k : Fin N, v k ∈ P.Um) ∧
        (z0 - xCur ∈ Metric.closedBall 0 P.c) ∧ (z (Fin.last N) ∈ P.XF)) := rfl
@[simp, grind =] theorem isMpcFeasible_iff {nx nu N : ℕ} {P : MpcProblem nx nu N}
    {xCur z0 : EuclideanSpace ℝ (Fin nx)} {v : Fin N → EuclideanSpace ℝ (Fin nu)} :
    IsMpcFeasible P xCur z0 v ↔ let z := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
      (∀ k : Fin N, ‖z k.succ - z k.castSucc‖ ≤ P.d - P.c) ∧
        (∀ k : Fin N, z k.castSucc ∈ P.XT.pontryaginDiff (Metric.closedBall 0 P.c)) ∧
        (∀ k : Fin N, v k ∈ P.Um) ∧
        (z0 - xCur ∈ Metric.closedBall 0 P.c) ∧ (z (Fin.last N) ∈ P.XF) := Iff.rfl

/-- Global optimality predicate for the high-level MPC FTOCP at `xCur`. -/
def IsMpcOptimal {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (xCur z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) : Prop :=
  IsMpcFeasible P xCur z0 v ∧
    ∀ z0' v', IsMpcFeasible P xCur z0' v' → mpcCost P z0 v ≤ mpcCost P z0' v'
theorem isMpcOptimal_def {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (xCur z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) :
    IsMpcOptimal P xCur z0 v = (IsMpcFeasible P xCur z0 v ∧
      ∀ z0' v', IsMpcFeasible P xCur z0' v' → mpcCost P z0 v ≤ mpcCost P z0' v') := rfl
@[simp, grind =] theorem isMpcOptimal_iff {nx nu N : ℕ} {P : MpcProblem nx nu N}
    {xCur z0 : EuclideanSpace ℝ (Fin nx)} {v : Fin N → EuclideanSpace ℝ (Fin nu)} :
    IsMpcOptimal P xCur z0 v ↔ IsMpcFeasible P xCur z0 v ∧
      ∀ z0' v', IsMpcFeasible P xCur z0' v' → mpcCost P z0 v ≤ mpcCost P z0' v' := Iff.rfl
theorem IsMpcOptimal.feasible {nx nu N : ℕ} {P : MpcProblem nx nu N}
    {xCur z0 : EuclideanSpace ℝ (Fin nx)} {v : Fin N → EuclideanSpace ℝ (Fin nu)}
    (h : IsMpcOptimal P xCur z0 v) : IsMpcFeasible P xCur z0 v := h.1
theorem IsMpcOptimal.le_cost {nx nu N : ℕ} {P : MpcProblem nx nu N}
    {xCur z0 z0' : EuclideanSpace ℝ (Fin nx)} {v v' : Fin N → EuclideanSpace ℝ (Fin nu)}
    (h : IsMpcOptimal P xCur z0 v) (hv' : IsMpcFeasible P xCur z0' v') :
    mpcCost P z0 v ≤ mpcCost P z0' v' := h.2 z0' v' hv'

end ReferenceAndMPC

/-! ## 4. Tube Balls, Candidate Barrier, Low-Level QP, and Assumptions -/

section TubeBarrierAndQP

open scoped RealInnerProductSpace

/-- Outer closed ball of radius `d` centered at `zNext`. -/
noncomputable def tubeD {nx : ℕ} (zNext : EuclideanSpace ℝ (Fin nx)) (d : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx)) := Metric.closedBall zNext d
theorem tubeD_def {nx : ℕ} (zNext : EuclideanSpace ℝ (Fin nx)) (d : ℝ) :
    tubeD zNext d = Metric.closedBall zNext d := rfl
theorem tubeD_eq_vadd {nx : ℕ} (zNext : EuclideanSpace ℝ (Fin nx)) (d : ℝ) :
    tubeD zNext d = zNext +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) d :=
  (Set.vadd_closedBall_zero zNext d).symm
@[simp, grind =] theorem mem_tubeD_iff {nx : ℕ} {zNext x : EuclideanSpace ℝ (Fin nx)} {d : ℝ} :
    x ∈ tubeD zNext d ↔ ‖x - zNext‖ ≤ d := by simp [tubeD_def, Metric.mem_closedBall, dist_eq_norm]

/-- Inner closed ball of radius `c` centered at `zNext`. -/
noncomputable def tubeC {nx : ℕ} (zNext : EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx)) := Metric.closedBall zNext c
theorem tubeC_def {nx : ℕ} (zNext : EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    tubeC zNext c = Metric.closedBall zNext c := rfl
theorem tubeC_eq_vadd {nx : ℕ} (zNext : EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    tubeC zNext c = zNext +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) c :=
  (Set.vadd_closedBall_zero zNext c).symm
@[simp, grind =] theorem mem_tubeC_iff {nx : ℕ} {zNext x : EuclideanSpace ℝ (Fin nx)} {c : ℝ} :
    x ∈ tubeC zNext c ↔ ‖x - zNext‖ ≤ c := by simp [tubeC_def, Metric.mem_closedBall, dist_eq_norm]

/-- Candidate quadratic fixed-time barrier function $\frac{1}{2} c^2 - \frac{1}{2} \|x - z\|^2$. -/
noncomputable def candidateBarrierH {nx : ℕ} (c : ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  (1 / 2 : ℝ) * c ^ 2 - (1 / 2 : ℝ) * ‖x - zNext‖ ^ 2
theorem candidateBarrierH_def {nx : ℕ} (c : ℝ) (zNext x : EuclideanSpace ℝ (Fin nx)) :
    candidateBarrierH c zNext x = (1 / 2 : ℝ) * c ^ 2 - (1 / 2 : ℝ) * ‖x - zNext‖ ^ 2 := rfl

/-- For `0 ≤ c`, `x ∈ tubeC zNext c` iff `0 ≤ candidateBarrierH c zNext x`. -/
theorem mem_tubeC_iff_candidateBarrierH_nonneg {nx : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {zNext x : EuclideanSpace ℝ (Fin nx)} :
    x ∈ tubeC zNext c ↔ 0 ≤ candidateBarrierH c zNext x := by
  rw [mem_tubeC_iff, candidateBarrierH_def, ← sq_le_sq₀ (norm_nonneg _) hc]
  constructor <;> intro h <;> linarith

/-- For `0 ≤ c`, `x ∈ Metric.sphere zNext c` iff `candidateBarrierH c zNext x = 0`. -/
theorem mem_sphere_iff_candidateBarrierH_eq_zero {nx : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {zNext x : EuclideanSpace ℝ (Fin nx)} :
    x ∈ Metric.sphere zNext c ↔ candidateBarrierH c zNext x = 0 := by
  rw [Metric.mem_sphere, dist_eq_norm, candidateBarrierH_def, ← sq_eq_sq₀ (norm_nonneg _) hc]
  constructor <;> intro h <;> linarith

/-- For `0 ≤ d`, `x ∈ tubeD zNext d` iff `-((d ^ 2 - c ^ 2) / 2) ≤ candidateBarrierH c zNext x`. -/
theorem mem_tubeD_iff_candidateBarrierH_ge {nx : ℕ} {c d : ℝ} (hd : 0 ≤ d)
    {zNext x : EuclideanSpace ℝ (Fin nx)} :
    x ∈ tubeD zNext d ↔ -((d ^ 2 - c ^ 2) / 2) ≤ candidateBarrierH c zNext x := by
  rw [mem_tubeD_iff, candidateBarrierH_def, ← sq_le_sq₀ (norm_nonneg _) hd]
  constructor <;> intro h <;> linarith

/-- Exact Fréchet derivative of `candidateBarrierH c zNext` at `x`. -/
theorem hasFDerivAt_candidateBarrierH {nx : ℕ} (c : ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) :
    HasFDerivAt (candidateBarrierH c zNext)
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nx)) (x - zNext))) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin nx) ↦ y - zNext)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin nx))) x := (hasFDerivAt_id x).sub_const zNext
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin nx) ↦ ‖y - zNext‖ ^ 2)
      (2 • (innerSL ℝ (x - zNext)).comp (ContinuousLinearMap.id ℝ _)) x := hsub.norm_sq
  have hmul := (hasFDerivAt_const ((1 / 2 : ℝ) * c ^ 2) x).sub (hsq.const_mul (1 / 2 : ℝ))
  refine hmul.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, smul_apply, neg_apply, zero_sub]
  ring

/-- `candidateBarrierH c zNext` is differentiable everywhere. -/
theorem differentiableAt_candidateBarrierH {nx : ℕ} (c : ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) : DifferentiableAt ℝ (candidateBarrierH c zNext) x :=
  (hasFDerivAt_candidateBarrierH c zNext x).differentiableAt

/-- Directional evaluation of `fderiv ℝ (candidateBarrierH c zNext) x`. -/
theorem fderiv_candidateBarrierH_apply {nx : ℕ} (c : ℝ)
    (zNext x v : EuclideanSpace ℝ (Fin nx)) :
    fderiv ℝ (candidateBarrierH c zNext) x v = -⟪x - zNext, v⟫_ℝ := by
  rw [(hasFDerivAt_candidateBarrierH c zNext x).fderiv, neg_apply,
    InnerProductSpace.toDual_apply_apply]

/-- `candidateBarrierH c zNext` is `C^1` smooth on `EuclideanSpace ℝ (Fin nx)`. -/
theorem contDiff_candidateBarrierH {nx : ℕ} (c : ℝ) (zNext : EuclideanSpace ℝ (Fin nx)) :
    ContDiff ℝ 1 (candidateBarrierH c zNext) :=
  contDiff_const.sub <| contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

/-- Lie derivative of `candidateBarrierH c zNext` along the plant drift `f(x)`. -/
noncomputable def lieDerivDrift {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (zNext x : EuclideanSpace ℝ (Fin nx)) : ℝ := -⟪x - zNext, plant.drift x⟫_ℝ
theorem lieDerivDrift_def {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (zNext x : EuclideanSpace ℝ (Fin nx)) :
    lieDerivDrift plant zNext x = -⟪x - zNext, plant.drift x⟫_ℝ := rfl

/-- Row vector representation of the Lie derivative of `candidateBarrierH c zNext` along `g(x)`. -/
noncomputable def lieDerivInputRow {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (zNext x : EuclideanSpace ℝ (Fin nx)) : Fin nu → ℝ :=
  fun j ↦ -⟪x - zNext, gMulVec (plant.inputMat x) (WithLp.toLp 2 (Pi.single j 1))⟫_ℝ
theorem lieDerivInputRow_def {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (zNext x : EuclideanSpace ℝ (Fin nx)) : lieDerivInputRow plant zNext x =
      fun j ↦ -⟪x - zNext, gMulVec (plant.inputMat x) (WithLp.toLp 2 (Pi.single j 1))⟫_ℝ := rfl

private lemma gMulVec_sum {nx nu : ℕ} (G : Matrix (Fin nx) (Fin nu) ℝ)
    (s : Finset (Fin nu)) (f : Fin nu → EuclideanSpace ℝ (Fin nu)) :
    gMulVec G (∑ j ∈ s, f j) = ∑ j ∈ s, gMulVec G (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, gMulVec_add_vec, ih]

/-- Dot-product identity equating `lieDerivInputRow plant zNext x ⬝ᵥ u.ofLp` with
$-\langle x - z_{\mathrm{next}}, g(x) u\rangle$. -/
theorem lieDerivInputRow_dotProduct {nx nu : ℕ} (plant : ControlAffinePlant nx nu)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) :
    lieDerivInputRow plant zNext x ⬝ᵥ u.ofLp =
      -⟪x - zNext, gMulVec (plant.inputMat x) u⟫_ℝ := by
  have hu : u = ∑ j : Fin nu, (u.ofLp j) • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext j; simp [Pi.single_apply]
  conv_rhs => rw [hu]
  rw [gMulVec_sum, inner_sum, ← Finset.sum_neg_distrib]
  simp only [dotProduct, lieDerivInputRow_def, gMulVec_smul_vec, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Pack low-level control `ul` and slack `δ` into a QP vector on `Sum (Fin nu) Unit`. -/
def qpVarPack {nu : ℕ} (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) : Sum (Fin nu) Unit → ℝ :=
  Sum.elim ul.ofLp (fun _ ↦ δ)
theorem qpVarPack_def {nu : ℕ} (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    qpVarPack ul δ = Sum.elim ul.ofLp (fun _ ↦ δ) := rfl
/-- Extract the control component `ul` from a packed QP decision vector `η`. -/
def qpVarInput {nu : ℕ} (η : Sum (Fin nu) Unit → ℝ) : EuclideanSpace ℝ (Fin nu) :=
  WithLp.toLp 2 (fun j ↦ η (Sum.inl j))
theorem qpVarInput_def {nu : ℕ} (η : Sum (Fin nu) Unit → ℝ) :
    qpVarInput η = WithLp.toLp 2 (fun j ↦ η (Sum.inl j)) := rfl
/-- Extract the slack variable `δ` from a packed QP decision vector `η`. -/
def qpVarDelta {nu : ℕ} (η : Sum (Fin nu) Unit → ℝ) : ℝ := η (Sum.inr ())
theorem qpVarDelta_def {nu : ℕ} (η : Sum (Fin nu) Unit → ℝ) :
    qpVarDelta η = η (Sum.inr ()) := rfl
@[simp] theorem qpVarInput_qpVarPack {nu : ℕ} (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    qpVarInput (qpVarPack ul δ) = ul := by ext j; rfl
@[simp] theorem qpVarDelta_qpVarPack {nu : ℕ} (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    qpVarDelta (qpVarPack ul δ) = δ := rfl
@[simp] theorem qpVarPack_eta {nu : ℕ} (η : Sum (Fin nu) Unit → ℝ) :
    qpVarPack (qpVarInput η) (qpVarDelta η) = η := by
  ext s; cases s with | inl j => rfl | inr u => cases u; rfl

/-- Linear gradient vector `(0, cPen)` for the low-level QP objective. -/
def lowLevelQPGrad {nu : ℕ} (cPen : ℝ) : Sum (Fin nu) Unit → ℝ :=
  Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ cPen)
theorem lowLevelQPGrad_def {nu : ℕ} (cPen : ℝ) :
    lowLevelQPGrad (nu := nu) cPen = Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ cPen) := rfl

/-- Inequality constraint matrix for the low-level QP. -/
noncomputable def lowLevelQPMat {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (zNext x : EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    Matrix (Sum (Fin m) Unit) (Sum (Fin nu) Unit) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl k, Sum.inl j => Au k j
    | Sum.inl _, Sum.inr () => 0
    | Sum.inr (), Sum.inl j => -lieDerivInputRow plant zNext x j
    | Sum.inr (), Sum.inr () => -|candidateBarrierH c zNext x|
theorem lowLevelQPMat_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (zNext x : EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    lowLevelQPMat plant Au zNext x c = Matrix.of fun row col ↦ match row, col with
      | Sum.inl k, Sum.inl j => Au k j
      | Sum.inl _, Sum.inr () => 0
      | Sum.inr (), Sum.inl j => -lieDerivInputRow plant zNext x j
      | Sum.inr (), Sum.inr () => -|candidateBarrierH c zNext x| := rfl

/-- Right-hand side vector for the low-level QP inequality constraints. -/
noncomputable def lowLevelQPRhs {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c α μ : ℝ) : Sum (Fin m) Unit → ℝ :=
  Sum.elim (fun k ↦ bu k - (Au *ᵥ um.ofLp) k) fun _ ↦
    lieDerivDrift plant zNext x + lieDerivInputRow plant zNext x ⬝ᵥ um.ofLp -
      α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 + 1 / μ) -
      α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 - 1 / μ)
theorem lowLevelQPRhs_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c α μ : ℝ) :
    lowLevelQPRhs plant Au bu zNext x um c α μ =
      Sum.elim (fun k ↦ bu k - (Au *ᵥ um.ofLp) k) fun _ ↦
        lieDerivDrift plant zNext x + lieDerivInputRow plant zNext x ⬝ᵥ um.ofLp -
          α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 + 1 / μ) -
          α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 - 1 / μ) := rfl

/-- Primal feasibility predicate for the repaired low-level QP at `(x, um, zNext)`. -/
def IsLowLevelQPFeasible {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) : Prop :=
  Optimization.IsQPFeasible (lowLevelQPMat plant Au zNext x c)
    (lowLevelQPRhs plant Au bu zNext x um c α μ) (qpVarPack ul δ)
theorem isLowLevelQPFeasible_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    IsLowLevelQPFeasible plant Au bu zNext x um c α μ ul δ =
      Optimization.IsQPFeasible (lowLevelQPMat plant Au zNext x c)
        (lowLevelQPRhs plant Au bu zNext x um c α μ) (qpVarPack ul δ) := rfl

private lemma lowLevelQPMat_mulVec_inl {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (zNext x : EuclideanSpace ℝ (Fin nx)) (c : ℝ)
    (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) (k : Fin m) :
    (lowLevelQPMat plant Au zNext x c *ᵥ qpVarPack ul δ) (Sum.inl k) = (Au *ᵥ ul.ofLp) k := by
  simp [Matrix.mulVec, dotProduct, lowLevelQPMat_def, qpVarPack_def]

private lemma lowLevelQPMat_mulVec_inr {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (zNext x : EuclideanSpace ℝ (Fin nx)) (c : ℝ)
    (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    (lowLevelQPMat plant Au zNext x c *ᵥ qpVarPack ul δ) (Sum.inr ()) =
      -(lieDerivInputRow plant zNext x ⬝ᵥ ul.ofLp) - δ * |candidateBarrierH c zNext x| := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    lowLevelQPMat_def, Matrix.of_apply, qpVarPack_def, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- Equivalence characterizing `Optimization.IsQPFeasible` for the low-level QP. -/
theorem isQPFeasible_lowLevelQP_iff {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    Optimization.IsQPFeasible (lowLevelQPMat plant Au zNext x c)
        (lowLevelQPRhs plant Au bu zNext x um c α μ) (qpVarPack ul δ) ↔
      ul + um ∈ polytopicInputSet Au bu ∧
        ODE.fxtBarrierRHS δ α μ (candidateBarrierH c zNext x) ≤
          lieDerivDrift plant zNext x +
            (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ) := by
  rw [Optimization.isQPFeasible_iff]
  have hsum : (∀ row : Sum (Fin m) Unit,
      (lowLevelQPMat plant Au zNext x c *ᵥ qpVarPack ul δ) row ≤
        lowLevelQPRhs plant Au bu zNext x um c α μ row) ↔
      (∀ k : Fin m, (Au *ᵥ ul.ofLp) k ≤ bu k - (Au *ᵥ um.ofLp) k) ∧
        -(lieDerivInputRow plant zNext x ⬝ᵥ ul.ofLp) - δ * |candidateBarrierH c zNext x| ≤
          lieDerivDrift plant zNext x + lieDerivInputRow plant zNext x ⬝ᵥ um.ofLp -
            α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 + 1 / μ) -
            α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 - 1 / μ) := by
    refine ⟨fun h ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hk, hb⟩ row ↦ ?_⟩
    · simpa [lowLevelQPMat_mulVec_inl, lowLevelQPRhs_def] using h (Sum.inl k)
    · simpa [lowLevelQPMat_mulVec_inr, lowLevelQPRhs_def] using h (Sum.inr ())
    · cases row with
      | inl k => simpa [lowLevelQPMat_mulVec_inl, lowLevelQPRhs_def] using hk k
      | inr u => cases u; simpa [lowLevelQPMat_mulVec_inr, lowLevelQPRhs_def] using hb
  rw [hsum]
  refine and_congr ?_ ?_
  · rw [mem_polytopicInputSet_iff]
    refine forall_congr' fun k ↦ ?_
    have hadd : (Au *ᵥ (ul + um).ofLp) k = (Au *ᵥ ul.ofLp) k + (Au *ᵥ um.ofLp) k := by
      change (Au *ᵥ (ul.ofLp + um.ofLp)) k = _; rw [Matrix.mulVec_add, Pi.add_apply]
    rw [hadd]; constructor <;> intro h <;> linarith
  · have hdot : lieDerivInputRow plant zNext x ⬝ᵥ um.ofLp +
        lieDerivInputRow plant zNext x ⬝ᵥ ul.ofLp =
        -⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ := by
      rw [← lieDerivInputRow_dotProduct, ← dotProduct_add]; rfl
    rw [ODE.fxtBarrierRHS_def]; constructor <;> intro h <;> linarith

/-- Equivalence characterization for `IsLowLevelQPFeasible`. -/
@[simp] theorem isLowLevelQPFeasible_iff {nx nu m : ℕ} {plant : ControlAffinePlant nx nu}
    {Au : Matrix (Fin m) (Fin nu) ℝ} {bu : Fin m → ℝ}
    {zNext x : EuclideanSpace ℝ (Fin nx)} {um : EuclideanSpace ℝ (Fin nu)}
    {c α μ : ℝ} {ul : EuclideanSpace ℝ (Fin nu)} {δ : ℝ} :
    IsLowLevelQPFeasible plant Au bu zNext x um c α μ ul δ ↔
      ul + um ∈ polytopicInputSet Au bu ∧
        ODE.fxtBarrierRHS δ α μ (candidateBarrierH c zNext x) ≤
          lieDerivDrift plant zNext x +
            (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ) :=
  isQPFeasible_lowLevelQP_iff plant Au bu zNext x um c α μ ul δ

/-- Primal optimality predicate for the repaired low-level QP at `(x, um, zNext)`. -/
def IsLowLevelQPOpt {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) : Prop :=
  Optimization.IsQPPrimalOpt (1 : Matrix (Sum (Fin nu) Unit) (Sum (Fin nu) Unit) ℝ)
    (lowLevelQPGrad cPen) (lowLevelQPMat plant Au zNext x c)
    (lowLevelQPRhs plant Au bu zNext x um c α μ) (qpVarPack ul δ)
theorem isLowLevelQPOpt_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ) (zNext x : EuclideanSpace ℝ (Fin nx))
    (um : EuclideanSpace ℝ (Fin nu)) (c cPen α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ ul δ =
      Optimization.IsQPPrimalOpt (1 : Matrix (Sum (Fin nu) Unit) (Sum (Fin nu) Unit) ℝ)
        (lowLevelQPGrad cPen) (lowLevelQPMat plant Au zNext x c)
        (lowLevelQPRhs plant Au bu zNext x um c α μ) (qpVarPack ul δ) := rfl
theorem IsLowLevelQPOpt.feasible {nx nu m : ℕ} {plant : ControlAffinePlant nx nu}
    {Au : Matrix (Fin m) (Fin nu) ℝ} {bu : Fin m → ℝ} {zNext x : EuclideanSpace ℝ (Fin nx)}
    {um : EuclideanSpace ℝ (Fin nu)} {c cPen α μ : ℝ} {ul : EuclideanSpace ℝ (Fin nu)} {δ : ℝ}
    (h : IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ ul δ) :
    IsLowLevelQPFeasible plant Au bu zNext x um c α μ ul δ :=
  Optimization.IsQPPrimalOpt.feasible h
theorem IsLowLevelQPOpt.le_obj {nx nu m : ℕ} {plant : ControlAffinePlant nx nu}
    {Au : Matrix (Fin m) (Fin nu) ℝ} {bu : Fin m → ℝ} {zNext x : EuclideanSpace ℝ (Fin nx)}
    {um : EuclideanSpace ℝ (Fin nu)} {c cPen α μ : ℝ} {ul ul' : EuclideanSpace ℝ (Fin nu)}
    {δ δ' : ℝ} (h : IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ ul δ)
    (h' : IsLowLevelQPFeasible plant Au bu zNext x um c α μ ul' δ') :
    Optimization.qpObj (1 : Matrix (Sum (Fin nu) Unit) (Sum (Fin nu) Unit) ℝ)
        (lowLevelQPGrad cPen) (qpVarPack ul δ) ≤
      Optimization.qpObj (1 : Matrix (Sum (Fin nu) Unit) (Sum (Fin nu) Unit) ℝ)
        (lowLevelQPGrad cPen) (qpVarPack ul' δ') :=
  Optimization.IsQPPrimalOpt.le_of_feasible h h'

/-- Literal-sign low-level QP feasibility predicate using `signedLiteralFxtBarrierRHS`
(positive power base, literal $-\delta h_i(x)$ slack term). -/
def IsSignedLiteralLowLevelQPFeasible {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) : Prop :=
  ul + um ∈ polytopicInputSet Au bu ∧
    signedLiteralFxtBarrierRHS δ α μ (candidateBarrierH c zNext x) ≤
      lieDerivDrift plant zNext x + (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)
theorem isSignedLiteralLowLevelQPFeasible_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ) (zNext x : EuclideanSpace ℝ (Fin nx))
    (um : EuclideanSpace ℝ (Fin nu)) (c α μ : ℝ) (ul : EuclideanSpace ℝ (Fin nu)) (δ : ℝ) :
    IsSignedLiteralLowLevelQPFeasible plant Au bu zNext x um c α μ ul δ =
      (ul + um ∈ polytopicInputSet Au bu ∧
        signedLiteralFxtBarrierRHS δ α μ (candidateBarrierH c zNext x) ≤
          lieDerivDrift plant zNext x +
            (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)) := rfl
@[simp, grind =] theorem isSignedLiteralLowLevelQPFeasible_iff {nx nu m : ℕ}
    {plant : ControlAffinePlant nx nu} {Au : Matrix (Fin m) (Fin nu) ℝ} {bu : Fin m → ℝ}
    {zNext x : EuclideanSpace ℝ (Fin nx)} {um : EuclideanSpace ℝ (Fin nu)}
    {c α μ : ℝ} {ul : EuclideanSpace ℝ (Fin nu)} {δ : ℝ} :
    IsSignedLiteralLowLevelQPFeasible plant Au bu zNext x um c α μ ul δ ↔
      ul + um ∈ polytopicInputSet Au bu ∧
        signedLiteralFxtBarrierRHS δ α μ (candidateBarrierH c zNext x) ≤
          lieDerivDrift plant zNext x +
            (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ) := Iff.rfl

/-- Boundary feasibility assumption on `Metric.sphere (zSeq i) c` for `i > 0` and `um ∈ Um`. -/
def AssumQPFeasBd {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (Um : Set (EuclideanSpace ℝ (Fin nu))) (zSeq : ℕ → EuclideanSpace ℝ (Fin nx))
    (c : ℝ) : Prop :=
  ∀ i : ℕ, 0 < i → ∀ x ∈ Metric.sphere (zSeq i) c, ∀ um ∈ Um,
    ∃ ul : EuclideanSpace ℝ (Fin nu), ul + um ∈ polytopicInputSet Au bu ∧
      0 ≤ lieDerivDrift plant (zSeq i) x +
        (-⟪x - zSeq i, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)
theorem assumQPFeasBd_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ) (Um : Set (EuclideanSpace ℝ (Fin nu)))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    AssumQPFeasBd plant Au bu Um zSeq c =
      (∀ i : ℕ, 0 < i → ∀ x ∈ Metric.sphere (zSeq i) c, ∀ um ∈ Um,
        ∃ ul : EuclideanSpace ℝ (Fin nu), ul + um ∈ polytopicInputSet Au bu ∧
          0 ≤ lieDerivDrift plant (zSeq i) x +
            (-⟪x - zSeq i, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)) := rfl

/-- Topological boundary containment `frontier (Metric.closedBall z c) ⊆ Metric.sphere z c`. -/
theorem frontier_closedBall_subset_sphere {nx : ℕ} (z : EuclideanSpace ℝ (Fin nx)) (c : ℝ) :
    frontier (Metric.closedBall z c) ⊆ Metric.sphere z c :=
  Metric.frontier_closedBall_subset_sphere

/-- Literal low-level QP continuity and slack-ratio bound assumption from the source paper. -/
def AssumLowLevelLiteral {nu : ℕ} (T c d α μ k : ℝ)
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < c ∧ c < d ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
    α = max (μ * k / ((1 - k) * T)) (μ * Real.pi / T) ∧
    ∀ i : ℕ, 0 < i →
      ContinuousOn ulStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
      ContinuousOn δStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
      ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
        δStar t / (2 * α) ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ
theorem assumLowLevelLiteral_def {nu : ℕ} (T c d α μ k : ℝ)
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ) :
    AssumLowLevelLiteral T c d α μ k ulStar δStar =
      (0 < T ∧ 0 < c ∧ c < d ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
        α = max (μ * k / ((1 - k) * T)) (μ * Real.pi / T) ∧
        ∀ i : ℕ, 0 < i → ContinuousOn ulStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
          ContinuousOn δStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
          ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
            δStar t / (2 * α) ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ) := rfl

/-- Repaired low-level QP continuity and slack-ratio bound assumption, adding
`(d ^ 2 - c ^ 2) / 2 ≤ k ^ μ` and allowing any `α` satisfying `μ * k / ((1 - k) * T) ≤ α`. -/
def AssumLowLevelRepaired {nu : ℕ} (T c d α μ k : ℝ)
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < c ∧ c < d ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
    0 < α ∧ μ * k / ((1 - k) * T) ≤ α ∧ (d ^ 2 - c ^ 2) / 2 ≤ k ^ μ ∧
    ∀ i : ℕ, 0 < i →
      ContinuousOn ulStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
      ContinuousOn δStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
      ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
        δStar t / (2 * α) ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ
theorem assumLowLevelRepaired_def {nu : ℕ} (T c d α μ k : ℝ)
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ) :
    AssumLowLevelRepaired T c d α μ k ulStar δStar =
      (0 < T ∧ 0 < c ∧ c < d ∧ 1 < μ ∧ 0 < k ∧ k < 1 ∧
        0 < α ∧ μ * k / ((1 - k) * T) ≤ α ∧ (d ^ 2 - c ^ 2) / 2 ≤ k ^ μ ∧
        ∀ i : ℕ, 0 < i → ContinuousOn ulStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
          ContinuousOn δStar (Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T)) ∧
          ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
            δStar t / (2 * α) ≤ ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ) := rfl

/-- Literal terminal invariance assumption for `MpcProblem`. -/
def AssumInvarianceLiteral {nx nu N : ℕ} (P : MpcProblem nx nu N) : Prop :=
  Dynamics.IsPositiveInvariantSet (fun z ↦ WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp)) Set.univ P.XF ∧
    ∀ z ∈ P.XF, ‖z - WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp)‖ ≤ P.d - P.c
theorem assumInvarianceLiteral_def {nx nu N : ℕ} (P : MpcProblem nx nu N) :
    AssumInvarianceLiteral P =
      (Dynamics.IsPositiveInvariantSet (fun z ↦ WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp))
          Set.univ P.XF ∧
        ∀ z ∈ P.XF, ‖z - WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp)‖ ≤ P.d - P.c) := rfl

/-- Repaired terminal invariance assumption for `MpcProblem`, adding `XF ⊆ XT ⊖ closedBall 0 c`
and `0 ∈ Um`. -/
def AssumInvarianceRepaired {nx nu N : ℕ} (P : MpcProblem nx nu N) : Prop :=
  Dynamics.IsPositiveInvariantSet (fun z ↦ WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp))
      (P.XT.pontryaginDiff (Metric.closedBall 0 P.c)) P.XF ∧
    (∀ z ∈ P.XF, ‖z - WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp)‖ ≤ P.d - P.c) ∧
    (0 : EuclideanSpace ℝ (Fin nu)) ∈ P.Um
theorem assumInvarianceRepaired_def {nx nu N : ℕ} (P : MpcProblem nx nu N) :
    AssumInvarianceRepaired P =
      (Dynamics.IsPositiveInvariantSet (fun z ↦ WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp))
          (P.XT.pontryaginDiff (Metric.closedBall 0 P.c)) P.XF ∧
        (∀ z ∈ P.XF, ‖z - WithLp.toLp 2 (zohA P.A P.T *ᵥ z.ofLp)‖ ≤ P.d - P.c) ∧
        (0 : EuclideanSpace ℝ (Fin nu)) ∈ P.Um) := rfl

/-- `AssumInvarianceRepaired P` implies `AssumInvarianceLiteral P`. -/
theorem AssumInvarianceRepaired.to_literal {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (h : AssumInvarianceRepaired P) : AssumInvarianceLiteral P :=
  ⟨⟨Set.subset_univ _, h.1.2⟩, h.2.1⟩

end TubeBarrierAndQP

/-! ## 5. Segway Case-Study Sets -/

section SegwaySets

/-- Periodic target set `XT` for the first Segway simulation scenario. -/
noncomputable def segwayTargetSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | |x 0| ≤ 10 ∧ |x 1| ≤ 5 ∧ |x 2| ≤ 3 / 10 ∧ |x 3| ≤ 10 * Real.pi}
theorem segwayTargetSet_def : segwayTargetSet = {x : EuclideanSpace ℝ (Fin 4) |
    |x 0| ≤ 10 ∧ |x 1| ≤ 5 ∧ |x 2| ≤ 3 / 10 ∧ |x 3| ≤ 10 * Real.pi} := rfl
@[simp, grind =] theorem mem_segwayTargetSet_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ segwayTargetSet ↔
      |x 0| ≤ 10 ∧ |x 1| ≤ 5 ∧ |x 2| ≤ 3 / 10 ∧ |x 3| ≤ 10 * Real.pi := Iff.rfl

/-- Periodic target set `XT` for the second Segway simulation scenario. -/
noncomputable def segwayTargetSetScenario2 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | |x 0| ≤ 10 ∧ |x 1| ≤ 5 ∧ |x 2| ≤ 1 / 2 ∧ |x 3| ≤ 10 * Real.pi}
theorem segwayTargetSetScenario2_def : segwayTargetSetScenario2 = {x : EuclideanSpace ℝ (Fin 4) |
    |x 0| ≤ 10 ∧ |x 1| ≤ 5 ∧ |x 2| ≤ 1 / 2 ∧ |x 3| ≤ 10 * Real.pi} := rfl
@[simp, grind =] theorem mem_segwayTargetSetScenario2_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ segwayTargetSetScenario2 ↔
      |x 0| ≤ 10 ∧ |x 1| ≤ 5 ∧ |x 2| ≤ 1 / 2 ∧ |x 3| ≤ 10 * Real.pi := Iff.rfl

/-- Terminal invariant set `{0}` for the Segway MPC planner. -/
def segwayTerminalSet : Set (EuclideanSpace ℝ (Fin 4)) := {0}
theorem segwayTerminalSet_def :
    segwayTerminalSet = ({0} : Set (EuclideanSpace ℝ (Fin 4))) := rfl
@[simp, grind =] theorem mem_segwayTerminalSet_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ segwayTerminalSet ↔ x = 0 := Iff.rfl

/-- Low-level input constraint set `{u | ‖u‖ ≤ 25}` for the Segway motor voltage. -/
def segwayInputSet : Set (EuclideanSpace ℝ (Fin 1)) := {u | ‖u‖ ≤ 25}
theorem segwayInputSet_def : segwayInputSet = {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ ≤ 25} := rfl
@[simp, grind =] theorem mem_segwayInputSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ segwayInputSet ↔ ‖u‖ ≤ 25 := Iff.rfl

/-- Polytopic representation of `segwayInputSet`. -/
theorem segwayInputSet_eq_polytopic :
    segwayInputSet = polytopicInputSet (Matrix.of ![![1], ![-1]]) ![25, 25] := by
  ext u
  rw [mem_segwayInputSet_iff, mem_polytopicInputSet_iff]
  have hnorm : ‖u‖ = |u 0| := by
    have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    rw [← Real.sqrt_sq (norm_nonneg u), hsq, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_le]
  simp only [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, neg_le]
  tauto

/-- High-level MPC input constraint set `{u | ‖u‖ ≤ 15}` for the Segway planner. -/
def segwayHighLevelInputSet : Set (EuclideanSpace ℝ (Fin 1)) := {u | ‖u‖ ≤ 15}
theorem segwayHighLevelInputSet_def :
    segwayHighLevelInputSet = {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ ≤ 15} := rfl
@[simp, grind =] theorem mem_segwayHighLevelInputSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ segwayHighLevelInputSet ↔ ‖u‖ ≤ 15 := Iff.rfl

/-- The high-level Segway input set is contained in the full Segway input set. -/
theorem segwayHighLevelInputSet_subset_segwayInputSet :
    segwayHighLevelInputSet ⊆ segwayInputSet :=
  fun _ hu ↦ (mem_segwayHighLevelInputSet_iff.mp hu).trans (by norm_num)

end SegwaySets

end Papers.arxiv_2103_03695
