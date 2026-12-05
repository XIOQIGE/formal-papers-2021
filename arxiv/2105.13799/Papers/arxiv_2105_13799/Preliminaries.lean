module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.MeshAndNorms
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section II: Preliminaries — Event-Triggered NMPC and Direct Collocation

This module formalizes Section II (`sec:preliminaries`) and the weighted-norm and
prediction-error preliminaries of Section III (`sec:MinIUT_Offline`) of Omar J. Faqir and
Eric C. Kerrigan, *"Inaccuracy matters: accounting for solution accuracy in event-triggered
nonlinear model predictive control"* (`arXiv:2105.13799v1`), under standard Lean axioms:

1. **Continuous-time perturbed plant dynamics and Lipschitz/boundedness assumptions**:
   `lpVecNorm`, `measuredState`, `IsPlantTrajectory`, `IsBoundedSignal`, `IsStateLipschitz`,
   `IsDynamicsBounded`.
2. **Weighted norms, diagonal induced norms, and prediction-error residuals**: `weightedNorm`,
   `diagRootInducedNorm`, `minRootWeight`, `diagInducedNorm`,
   `weightedNorm_le_diagRootInducedNorm_mul`, `minRootWeight_mul_lpVecNorm_le_weightedNorm`,
   `weightedNorm_le_diagInducedNorm_mul_of_one_le`, `weightedNorm_diff_lipschitz`,
   `weightedNorm_diff_lipschitz_of_one_le`, `predictionError`, `measuredPredictionError`,
   `etcTriggerResidual`, `generalEtcTriggerResidual`.
3. **Event-triggered and self-triggered control formulations**: `etcNextUpdateTime`,
   `etcUpdateSequence`, `stcNextPeriod`, `stcUpdateSequence`, `IsGloballyAsymptoticallyStable`,
   `IsContinuousClosedLoopTraj`, `IsSampledEtcTraj`, `IsSampledStcTraj`, `ProblemETC`, `ProblemSTC`.
4. **Continuous-time NMPC Bolza optimal control**: `bolzaObjective`, `IsBolzaAdmissible`,
   `IsBolzaOptimal`.
5. **Partition meshes, direct collocation, and prediction-error bounds**: `Mesh`,
   `IsMeshQuasiUniform`, `meshPoints`, `IsPiecewisePolyOnMesh`, `IsCollocatedOn`,
   `absLocalError`, `quadratureError`, `relErrorScale`, `relLocalError`, `maxRelLocalError`,
   `RelErrorBounded`, `AbsErrorBounded`, `predictionError_weightedNorm_le_integral`,
   `predictionError_weightedNorm_le_gronwall`, `measuredPredictionError_weightedNorm_le_gronwall`,
   `measuredPredictionError_weightedNorm_le_linear_of_le`, `witness_etNmpc_preliminaries`.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, `\label{eq:sysDyn}`,
`\label{prob:ETC}`, `\label{prob:STC}`, `\label{eq:Bolza_cont}`, `\label{def:Mesh}`,
`\label{eq:AbsoluteLocalError}`--`\label{eq:AbsLocErrBound}`,
`\label{eq:EventTriggeringCondition}`--`\label{eq:trigGeneral}`, `\label{eq:PreErrorNorm1}`).

## Source discrepancies

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set

/-! ### 1. System dynamics, state measurements, and Lipschitz bounds -/

section SystemDynamics

/-- Unweighted $\ell^p$ vector norm on `Fin n → ℝ` via unit-weight `weightedLpNorm`. -/
noncomputable def lpVecNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  weightedLpNorm p (fun _ ↦ 1) x

/-- Definitional unfolding of `lpVecNorm`. -/
lemma lpVecNorm_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpVecNorm p x = weightedLpNorm p (fun _ ↦ 1) x := rfl

/-- Nonnegativity of `lpVecNorm`. -/
lemma lpVecNorm_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpVecNorm p x :=
  weightedLpNorm_nonneg p (fun _ ↦ zero_le_one) x

/-- Evaluating `lpVecNorm p` at `0` yields `0` for `0 < p`. -/
@[simp] lemma lpVecNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) : lpVecNorm p (0 : Fin n → ℝ) = 0 :=
  weightedLpNorm_zero hp (fun _ ↦ 1)

/-- Negation invariance of `lpVecNorm`. -/
@[simp, grind =] lemma lpVecNorm_neg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpVecNorm p (-x) = lpVecNorm p x := weightedLpNorm_neg p (fun _ ↦ 1) x

/-- Positive homogeneity of `lpVecNorm` for `0 < p`. -/
lemma lpVecNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (x : Fin n → ℝ) :
    lpVecNorm p (c • x) = |c| * lpVecNorm p x :=
  weightedLpNorm_smul hp (fun _ ↦ zero_le_one) c x

/-- Triangle inequality for `lpVecNorm` when `1 ≤ p`. -/
lemma lpVecNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → ℝ) :
    lpVecNorm p (x + y) ≤ lpVecNorm p x + lpVecNorm p y :=
  weightedLpNorm_add_le hp (fun _ ↦ zero_le_one) x y

/-- Symmetry of `lpVecNorm p (x - y)`. -/
lemma lpVecNorm_sub_comm {n : ℕ} (p : ℝ) (x y : Fin n → ℝ) :
    lpVecNorm p (x - y) = lpVecNorm p (y - x) := by rw [← neg_sub y x, lpVecNorm_neg]

/-- Measured state `y(t) = x(t) + θ(t)` corrupted by additive measurement noise `θ`. -/
def measuredState {n : ℕ} (x θ : ℝ → (Fin n → ℝ)) (t : ℝ) : Fin n → ℝ := x t + θ t

/-- Definitional unfolding of `measuredState`. -/
lemma measuredState_def {n : ℕ} (x θ : ℝ → (Fin n → ℝ)) (t : ℝ) :
    measuredState x θ t = x t + θ t := rfl

/-- Pointwise evaluation of `measuredState`. -/
@[simp, grind =] lemma measuredState_apply {n : ℕ} (x θ : ℝ → (Fin n → ℝ)) (t : ℝ) :
    measuredState x θ t = x t + θ t := rfl

/-- Perturbed continuous-time plant trajectory on `[t₀, t_f]` off switching nodes `nodes`. -/
def IsPlantTrajectory {n m : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (v : ℝ → (Fin n → ℝ))
    (t₀ t_f : ℝ) (nodes : Finset ℝ) : Prop :=
  ContinuousOn x (Icc t₀ t_f) ∧
  (∀ t ∈ Ioo t₀ t_f \ (nodes : Set ℝ), ∀ i : Fin n,
    HasDerivAt (fun s ↦ x s i) (f t (x t) (u t) i + v t i) t) ∧
  (∀ i : Fin n, IntervalIntegrable (fun t ↦ deriv (fun s ↦ x s i) t) volume t₀ t_f)

/-- Definitional unfolding of `IsPlantTrajectory`. -/
lemma isPlantTrajectory_def {n m : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (v : ℝ → (Fin n → ℝ))
    (t₀ t_f : ℝ) (nodes : Finset ℝ) :
    IsPlantTrajectory f x u v t₀ t_f nodes = (ContinuousOn x (Icc t₀ t_f) ∧
      (∀ t ∈ Ioo t₀ t_f \ (nodes : Set ℝ), ∀ i : Fin n,
        HasDerivAt (fun s ↦ x s i) (f t (x t) (u t) i + v t i) t) ∧
      (∀ i : Fin n, IntervalIntegrable (fun t ↦ deriv (fun s ↦ x s i) t) volume t₀ t_f)) := rfl

/-- Characterization of `IsPlantTrajectory`. -/
@[simp, grind =] lemma isPlantTrajectory_iff {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (v : ℝ → (Fin n → ℝ))
    (t₀ t_f : ℝ) (nodes : Finset ℝ) :
    IsPlantTrajectory f x u v t₀ t_f nodes ↔ ContinuousOn x (Icc t₀ t_f) ∧
      (∀ t ∈ Ioo t₀ t_f \ (nodes : Set ℝ), ∀ i : Fin n,
        HasDerivAt (fun s ↦ x s i) (f t (x t) (u t) i + v t i) t) ∧
      (∀ i : Fin n,
        IntervalIntegrable (fun t ↦ deriv (fun s ↦ x s i) t) volume t₀ t_f) := Iff.rfl

/-- Coordinatewise continuity of a plant trajectory on `[t₀, t_f]`. -/
lemma IsPlantTrajectory.continuousOn_coord {n m : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {t₀ t_f : ℝ} {nodes : Finset ℝ} (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (i : Fin n) :
    ContinuousOn (fun s ↦ x s i) (Icc t₀ t_f) := (continuous_apply i).comp_continuousOn hx.1

/-- Coordinatewise differentiability of a plant trajectory off `nodes`. -/
lemma IsPlantTrajectory.differentiableAt_coord {n m : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {t₀ t_f : ℝ} {nodes : Finset ℝ} (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    {t : ℝ} (ht : t ∈ Ioo t₀ t_f \ (nodes : Set ℝ)) (i : Fin n) :
    DifferentiableAt ℝ (fun s ↦ x s i) t := (hx.2.1 t ht i).differentiableAt

/-- Coordinatewise derivative identity for a plant trajectory off `nodes`. -/
lemma IsPlantTrajectory.deriv_eq {n m : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {t₀ t_f : ℝ} {nodes : Finset ℝ} (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    {t : ℝ} (ht : t ∈ Ioo t₀ t_f \ (nodes : Set ℝ)) (i : Fin n) :
    deriv (fun s ↦ x s i) t = f t (x t) (u t) i + v t i := (hx.2.1 t ht i).deriv

/-- Uniform $\ell^p$ bound `lpVecNorm p (w t) ≤ bound` on `[t₀, t_f]`. -/
def IsBoundedSignal {n : ℕ} (p bound : ℝ) (w : ℝ → (Fin n → ℝ)) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, lpVecNorm p (w t) ≤ bound

/-- Definitional unfolding of `IsBoundedSignal`. -/
lemma isBoundedSignal_def {n : ℕ} (p bound : ℝ) (w : ℝ → (Fin n → ℝ)) (t₀ t_f : ℝ) :
    IsBoundedSignal p bound w t₀ t_f = (∀ t ∈ Icc t₀ t_f, lpVecNorm p (w t) ≤ bound) := rfl

/-- Characterization of `IsBoundedSignal`. -/
@[simp, grind =] lemma isBoundedSignal_iff {n : ℕ} (p bound : ℝ) (w : ℝ → (Fin n → ℝ))
    (t₀ t_f : ℝ) : IsBoundedSignal p bound w t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f, lpVecNorm p (w t) ≤ bound :=
  Iff.rfl

/-- Uniform state Lipschitz continuity of `f` on `[t₀, t_f]` in the unweighted $\ell^p$ norm. -/
def IsStateLipschitz {n m : ℕ} (p Lx : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, ∀ x₁ x₂ u, lpVecNorm p (f t x₁ u - f t x₂ u) ≤ Lx * lpVecNorm p (x₁ - x₂)

/-- Definitional unfolding of `IsStateLipschitz`. -/
lemma isStateLipschitz_def {n m : ℕ} (p Lx : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (t₀ t_f : ℝ) :
    IsStateLipschitz p Lx f t₀ t_f = (∀ t ∈ Icc t₀ t_f, ∀ x₁ x₂ u,
      lpVecNorm p (f t x₁ u - f t x₂ u) ≤ Lx * lpVecNorm p (x₁ - x₂)) := rfl

/-- Characterization of `IsStateLipschitz`. -/
@[simp, grind =] lemma isStateLipschitz_iff {n m : ℕ} (p Lx : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (t₀ t_f : ℝ) :
    IsStateLipschitz p Lx f t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f, ∀ x₁ x₂ u,
      lpVecNorm p (f t x₁ u - f t x₂ u) ≤ Lx * lpVecNorm p (x₁ - x₂) := Iff.rfl

/-- Uniform bound on nominal dynamics `lpVecNorm p (f t x u) ≤ Lf` over `[t₀, t_f]`. -/
def IsDynamicsBounded {n m : ℕ} (p Lf : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, ∀ x u, lpVecNorm p (f t x u) ≤ Lf

/-- Definitional unfolding of `IsDynamicsBounded`. -/
lemma isDynamicsBounded_def {n m : ℕ} (p Lf : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (t₀ t_f : ℝ) :
    IsDynamicsBounded p Lf f t₀ t_f =
      (∀ t ∈ Icc t₀ t_f, ∀ x u, lpVecNorm p (f t x u) ≤ Lf) := rfl

/-- Characterization of `IsDynamicsBounded`. -/
@[simp, grind =] lemma isDynamicsBounded_iff {n m : ℕ} (p Lf : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (t₀ t_f : ℝ) :
    IsDynamicsBounded p Lf f t₀ t_f ↔ ∀ t ∈ Icc t₀ t_f, ∀ x u, lpVecNorm p (f t x u) ≤ Lf := Iff.rfl

end SystemDynamics

/-! ### 2. Weighted norms, diagonal induced norms, and trigger residuals -/

section WeightedNormsAndResiduals

/-- Weighted $\ell^p$ vector norm `(∑ i : Fin n, M i * |x i| ^ p) ^ (1 / p)`. -/
noncomputable def weightedNorm {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  weightedLpNorm p M x

/-- Definitional unfolding of `weightedNorm`. -/
lemma weightedNorm_def {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (x : Fin n → ℝ) :
    weightedNorm p M x = weightedLpNorm p M x := rfl

/-- Nonnegativity of `weightedNorm` for nonnegative weights `∀ i, 0 ≤ M i`. -/
lemma weightedNorm_nonneg {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (x : Fin n → ℝ) : 0 ≤ weightedNorm p M x := weightedLpNorm_nonneg p hM x

/-- Evaluating `weightedNorm p M` at `0` yields `0` for `0 < p`. -/
@[simp] lemma weightedNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (M : Fin n → ℝ) :
    weightedNorm p M (0 : Fin n → ℝ) = 0 := weightedLpNorm_zero hp M

/-- Negation invariance of `weightedNorm`. -/
@[simp, grind =] lemma weightedNorm_neg {n : ℕ} (p : ℝ) (M x : Fin n → ℝ) :
    weightedNorm p M (-x) = weightedNorm p M x := weightedLpNorm_neg p M x

/-- Positive homogeneity of `weightedNorm` for `0 < p` and nonnegative weights. -/
lemma weightedNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (c : ℝ) (x : Fin n → ℝ) : weightedNorm p M (c • x) = |c| * weightedNorm p M x :=
  weightedLpNorm_smul hp hM c x

/-- Triangle inequality for `weightedNorm` when `1 ≤ p` and `∀ i, 0 ≤ M i`. -/
lemma weightedNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (x y : Fin n → ℝ) : weightedNorm p M (x + y) ≤ weightedNorm p M x + weightedNorm p M y :=
  weightedLpNorm_add_le hp hM x y

/-- Symmetry of `weightedNorm p M (x - y)`. -/
lemma weightedNorm_sub_comm {n : ℕ} (p : ℝ) (M x y : Fin n → ℝ) :
    weightedNorm p M (x - y) = weightedNorm p M (y - x) := by rw [← neg_sub y x, weightedNorm_neg]

/-- Coordinatewise absolute-value monotonicity of `weightedNorm`. -/
lemma weightedNorm_mono_abs {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {x y : Fin n → ℝ} (hxy : ∀ i, |x i| ≤ |y i|) :
    weightedNorm p M x ≤ weightedNorm p M y := weightedLpNorm_mono_abs hp hM hxy

/-- Minkowski's integral inequality for `weightedNorm`. -/
lemma weightedNorm_integral_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {a b : ℝ} (hab : a ≤ b) {g : ℝ → Fin n → ℝ}
    (hg : ∀ i, IntervalIntegrable (fun t ↦ g t i) volume a b) :
    weightedNorm p M (fun i ↦ ∫ t in a..b, g t i) ≤ ∫ t in a..b, weightedNorm p M (g t) :=
  weightedLpNorm_integral_le hp hM hab hg

/-- Root diagonal induced norm `max_i (M i) ^ (1 / p)` relating `weightedNorm p M` to
`lpVecNorm p`. -/
noncomputable def diagRootInducedNorm {n : ℕ} [NeZero n] (p : ℝ) (M : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (M i) ^ (1 / p))

/-- Definitional unfolding of `diagRootInducedNorm`. -/
lemma diagRootInducedNorm_def {n : ℕ} [NeZero n] (p : ℝ) (M : Fin n → ℝ) :
    diagRootInducedNorm p M = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (M i) ^ (1 / p)) :=
  rfl

/-- Nonnegativity of `diagRootInducedNorm` when `∀ i, 0 ≤ M i`. -/
lemma diagRootInducedNorm_nonneg {n : ℕ} [NeZero n] (p : ℝ) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) : 0 ≤ diagRootInducedNorm p M :=
  (Real.rpow_nonneg (hM 0) (1 / p)).trans
    (Finset.le_sup' (fun i : Fin n ↦ (M i) ^ (1 / p)) (Finset.mem_univ 0))

/-- Minimum root weight `min_i (M i) ^ (1 / p)` lower-bounding `weightedNorm p M`. -/
noncomputable def minRootWeight {n : ℕ} [NeZero n] (p : ℝ) (M : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (M i) ^ (1 / p))

/-- Definitional unfolding of `minRootWeight`. -/
lemma minRootWeight_def {n : ℕ} [NeZero n] (p : ℝ) (M : Fin n → ℝ) :
    minRootWeight p M = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (M i) ^ (1 / p)) := rfl

/-- Nonnegativity of `minRootWeight` when `∀ i, 0 ≤ M i`. -/
lemma minRootWeight_nonneg {n : ℕ} [NeZero n] (p : ℝ) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) : 0 ≤ minRootWeight p M := by
  rw [minRootWeight_def, Finset.le_inf'_iff]; exact fun i _ ↦ Real.rpow_nonneg (hM i) (1 / p)

/-- Strict positivity of `minRootWeight` when `∀ i, 0 < M i`. -/
lemma minRootWeight_pos {n : ℕ} [NeZero n] (p : ℝ) {M : Fin n → ℝ}
    (hM : ∀ i, 0 < M i) : 0 < minRootWeight p M := by
  rw [minRootWeight_def, Finset.lt_inf'_iff]; exact fun i _ ↦ Real.rpow_pos_of_pos (hM i) (1 / p)

/-- Induced $\ell^p$ matrix norm `max_i M i` of a positive diagonal matrix `M`. -/
noncomputable def diagInducedNorm {n : ℕ} [NeZero n] (M : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M

/-- Definitional unfolding of `diagInducedNorm`. -/
lemma diagInducedNorm_def {n : ℕ} [NeZero n] (M : Fin n → ℝ) :
    diagInducedNorm M = Finset.univ.sup' Finset.univ_nonempty M := rfl

/-- Upper comparison `weightedNorm p M x ≤ diagRootInducedNorm p M * lpVecNorm p x` for `0 < p`
and nonnegative diagonal weights `M`. -/
theorem weightedNorm_le_diagRootInducedNorm_mul {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (x : Fin n → ℝ) :
    weightedNorm p M x ≤ diagRootInducedNorm p M * lpVecNorm p x := by
  have hroot_nonneg : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM
  have hle : ∀ i, M i ≤ (diagRootInducedNorm p M) ^ p := fun i ↦ by
    have hi_le := Finset.le_sup' (fun j : Fin n ↦ (M j) ^ (1 / p)) (Finset.mem_univ i)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hM i) (1 / p)) hi_le hp.le
    rwa [← Real.rpow_mul (hM i), one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow
  have hmul := weightedLpNorm_le_mul_lpNorm hp hM hle x
  rwa [← Real.rpow_mul hroot_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hmul

/-- Lower comparison `minRootWeight p M * lpVecNorm p x ≤ weightedNorm p M x` for `0 < p` and
nonnegative diagonal weights `M`. -/
theorem minRootWeight_mul_lpVecNorm_le_weightedNorm {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (x : Fin n → ℝ) :
    minRootWeight p M * lpVecNorm p x ≤ weightedNorm p M x := by
  have hmin_nonneg : 0 ≤ minRootWeight p M := minRootWeight_nonneg p hM
  have hle : ∀ i, (minRootWeight p M) ^ p ≤ M i := fun i ↦ by
    have hi_le := Finset.inf'_le (fun j : Fin n ↦ (M j) ^ (1 / p)) (Finset.mem_univ i)
    have hrpow := Real.rpow_le_rpow hmin_nonneg hi_le hp.le
    rwa [← Real.rpow_mul (hM i), one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow
  have hmul := mul_lpNorm_le_weightedLpNorm hp (Real.rpow_nonneg hmin_nonneg p) hle x
  rwa [← Real.rpow_mul hmin_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at hmul

/-- Upper comparison `weightedNorm p M x ≤ diagInducedNorm M * lpVecNorm p x` when `1 ≤ p` and all
diagonal weights satisfy `1 ≤ M i`. -/
theorem weightedNorm_le_diagInducedNorm_mul_of_one_le {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 ≤ p)
    {M : Fin n → ℝ} (hM : ∀ i, 1 ≤ M i) (x : Fin n → ℝ) :
    weightedNorm p M x ≤ diagInducedNorm M * lpVecNorm p x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ zero_le_one.trans (hM i)
  have h1_le_diag : 1 ≤ diagInducedNorm M := (hM 0).trans (Finset.le_sup' M (Finset.mem_univ 0))
  have hroot_le_diag : diagRootInducedNorm p M ≤ diagInducedNorm M := by
    rw [diagRootInducedNorm_def, Finset.sup'_le_iff]; intro i _
    have h1 := Real.rpow_le_rpow (hM_nonneg i) (Finset.le_sup' M (Finset.mem_univ i))
      (one_div_nonneg.mpr hp_pos.le)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1_le_diag (div_le_self zero_le_one hp)
    rw [Real.rpow_one] at h2; exact h1.trans h2
  exact (weightedNorm_le_diagRootInducedNorm_mul hp_pos hM_nonneg x).trans
    (mul_le_mul_of_nonneg_right hroot_le_diag (lpVecNorm_nonneg p x))

/-- Weighted-norm state Lipschitz bound for general positive diagonal weights `M`. -/
theorem weightedNorm_diff_lipschitz {n m : ℕ} [NeZero n] {p Lx : ℝ} (hp : 0 < p)
    (hLx : 0 ≤ Lx) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {t₀ t_f : ℝ}
    (hf : IsStateLipschitz p Lx f t₀ t_f) {t : ℝ} (ht : t ∈ Icc t₀ t_f)
    (x₁ x₂ : Fin n → ℝ) (u : Fin m → ℝ) :
    weightedNorm p M (f t x₁ u - f t x₂ u) ≤
      (diagRootInducedNorm p M / minRootWeight p M) * Lx * weightedNorm p M (x₁ - x₂) := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hroot_nonneg : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM_nonneg
  have h1 := (weightedNorm_le_diagRootInducedNorm_mul hp hM_nonneg (f t x₁ u - f t x₂ u)).trans
    (mul_le_mul_of_nonneg_left (hf t ht x₁ x₂ u) hroot_nonneg)
  have h3 : lpVecNorm p (x₁ - x₂) ≤ weightedNorm p M (x₁ - x₂) / minRootWeight p M := by
    rw [le_div_iff₀ (minRootWeight_pos p hM), mul_comm]
    exact minRootWeight_mul_lpVecNorm_le_weightedNorm hp hM_nonneg (x₁ - x₂)
  exact (h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 hLx) hroot_nonneg)).trans_eq (by ring)

/-- Weighted-norm state Lipschitz bound when all diagonal weights satisfy `1 ≤ M i`. -/
theorem weightedNorm_diff_lipschitz_of_one_le {n m : ℕ} [NeZero n] {p Lx : ℝ} (hp : 0 < p)
    (hLx : 0 ≤ Lx) {M : Fin n → ℝ} (hM : ∀ i, 1 ≤ M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {t₀ t_f : ℝ}
    (hf : IsStateLipschitz p Lx f t₀ t_f) {t : ℝ} (ht : t ∈ Icc t₀ t_f)
    (x₁ x₂ : Fin n → ℝ) (u : Fin m → ℝ) :
    weightedNorm p M (f t x₁ u - f t x₂ u) ≤
      diagRootInducedNorm p M * Lx * weightedNorm p M (x₁ - x₂) := by
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ zero_le_one.trans (hM i)
  have hroot_nonneg : 0 ≤ diagRootInducedNorm p M := diagRootInducedNorm_nonneg p hM_nonneg
  have h1 := (weightedNorm_le_diagRootInducedNorm_mul hp hM_nonneg (f t x₁ u - f t x₂ u)).trans
    (mul_le_mul_of_nonneg_left (hf t ht x₁ x₂ u) hroot_nonneg)
  have h3 : lpVecNorm p (x₁ - x₂) ≤ weightedNorm p M (x₁ - x₂) :=
    lpNorm_le_weightedLpNorm_of_one_le hp hM (x₁ - x₂)
  exact (h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 hLx) hroot_nonneg)).trans_eq (by ring)

/-- True prediction error `xTilde t - x t` between predicted and actual plant state. -/
def predictionError {n : ℕ} (xTilde x : ℝ → (Fin n → ℝ)) (t : ℝ) : Fin n → ℝ := xTilde t - x t

/-- Definitional unfolding of `predictionError`. -/
lemma predictionError_def {n : ℕ} (xTilde x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    predictionError xTilde x t = xTilde t - x t := rfl

/-- Pointwise evaluation of `predictionError`. -/
@[simp, grind =] lemma predictionError_apply {n : ℕ} (xTilde x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    predictionError xTilde x t = xTilde t - x t := rfl

/-- Measured prediction error `xTilde t - measuredState x θ t`. -/
def measuredPredictionError {n : ℕ} (xTilde x θ : ℝ → (Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  xTilde t - measuredState x θ t

/-- Definitional unfolding of `measuredPredictionError`. -/
lemma measuredPredictionError_def {n : ℕ} (xTilde x θ : ℝ → (Fin n → ℝ)) (t : ℝ) :
    measuredPredictionError xTilde x θ t = xTilde t - measuredState x θ t := rfl

/-- Pointwise evaluation of `measuredPredictionError`. -/
@[simp, grind =] lemma measuredPredictionError_apply {n : ℕ} (xTilde x θ : ℝ → (Fin n → ℝ))
    (t : ℝ) : measuredPredictionError xTilde x θ t = xTilde t - measuredState x θ t := rfl

/-- Decomposition of `measuredPredictionError` into `predictionError` minus noise `θ`. -/
lemma measuredPredictionError_eq_predictionError_sub {n : ℕ}
    (xTilde x θ : ℝ → (Fin n → ℝ)) (t : ℝ) :
    measuredPredictionError xTilde x θ t = predictionError xTilde x t - θ t := by
  simp only [measuredPredictionError_apply, predictionError_apply, measuredState_apply]; abel

/-- Event-triggering residual `Δ - weightedNorm p M δ` for threshold `Δ > 0`. -/
noncomputable def etcTriggerResidual {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ)
    (δ : Fin n → ℝ) : ℝ := Δ - weightedNorm p M δ

/-- Definitional unfolding of `etcTriggerResidual`. -/
lemma etcTriggerResidual_def {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ) (δ : Fin n → ℝ) :
    etcTriggerResidual p M Δ δ = Δ - weightedNorm p M δ := rfl

/-- Pointwise evaluation of `etcTriggerResidual`. -/
@[simp, grind =] lemma etcTriggerResidual_apply {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ)
    (δ : Fin n → ℝ) : etcTriggerResidual p M Δ δ = Δ - weightedNorm p M δ := rfl

/-- Nonnegativity of `etcTriggerResidual p M Δ δ` is equivalent to `weightedNorm p M δ ≤ Δ`. -/
lemma etcTriggerResidual_nonneg_iff {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ) (δ : Fin n → ℝ) :
    0 ≤ etcTriggerResidual p M Δ δ ↔ weightedNorm p M δ ≤ Δ := sub_nonneg

/-- Generalized event-triggering residual `Δ - g (weightedNorm p M δ)`. -/
noncomputable def generalEtcTriggerResidual {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ)
    (g : ℝ → ℝ) (δ : Fin n → ℝ) : ℝ := Δ - g (weightedNorm p M δ)

/-- Definitional unfolding of `generalEtcTriggerResidual`. -/
lemma generalEtcTriggerResidual_def {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ)
    (g : ℝ → ℝ) (δ : Fin n → ℝ) :
    generalEtcTriggerResidual p M Δ g δ = Δ - g (weightedNorm p M δ) := rfl

/-- Pointwise evaluation of `generalEtcTriggerResidual`. -/
@[simp, grind =] lemma generalEtcTriggerResidual_apply {n : ℕ} (p : ℝ) (M : Fin n → ℝ) (Δ : ℝ)
    (g : ℝ → ℝ) (δ : Fin n → ℝ) :
    generalEtcTriggerResidual p M Δ g δ = Δ - g (weightedNorm p M δ) := rfl

/-- When `g` is strictly monotone, `0 ≤ generalEtcTriggerResidual p M Δ g δ` and `Δ ≤ g Δ_eff`
imply `weightedNorm p M δ ≤ Δ_eff`. -/
lemma weightedNorm_le_of_generalEtcTriggerResidual_nonneg {n : ℕ} (p : ℝ) (M : Fin n → ℝ)
    {Δ Δ_eff : ℝ} {g : ℝ → ℝ} (hg : StrictMono g) {δ : Fin n → ℝ}
    (hres : 0 ≤ generalEtcTriggerResidual p M Δ g δ) (hΔ : Δ ≤ g Δ_eff) :
    weightedNorm p M δ ≤ Δ_eff := hg.le_iff_le.mp ((sub_nonneg.mp hres).trans hΔ)

end WeightedNormsAndResiduals

/-! ### 3. Event-triggered and self-triggered control formulations -/

section EventAndSelfTriggeredControl

/-- Next event-triggering update time
`sInf {t : ℝ | 0 ≤ t ∧ t_prev < t ∧ 0 ≤ F_event (x t)}` following `t_prev`. -/
noncomputable def etcNextUpdateTime {n : ℕ} (F_event : (Fin n → ℝ) → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t_prev : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ t_prev < t ∧ 0 ≤ F_event (x t)}

/-- Definitional unfolding of `etcNextUpdateTime`. -/
lemma etcNextUpdateTime_def {n : ℕ} (F_event : (Fin n → ℝ) → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t_prev : ℝ) :
    etcNextUpdateTime F_event x t_prev =
      sInf {t : ℝ | 0 ≤ t ∧ t_prev < t ∧ 0 ≤ F_event (x t)} := rfl

/-- Lower-bound certification for `etcNextUpdateTime`. -/
theorem le_etcNextUpdateTime {n : ℕ} {F_event : (Fin n → ℝ) → ℝ}
    {x : ℝ → (Fin n → ℝ)} {t_prev T : ℝ}
    (hne : {t : ℝ | 0 ≤ t ∧ t_prev < t ∧ 0 ≤ F_event (x t)}.Nonempty)
    (hneg : ∀ t, 0 ≤ t → t_prev < t → t < T → F_event (x t) < 0) :
    T ≤ etcNextUpdateTime F_event x t_prev := by
  refine le_csInf hne fun t ht ↦ ?_
  by_contra hlt; push Not at hlt; exact (hneg t ht.1 ht.2.1 hlt).not_ge ht.2.2

/-- Recursive sequence of event-triggered control update times starting from `t₀`. -/
noncomputable def etcUpdateSequence {n : ℕ} (F_event : (Fin n → ℝ) → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | k + 1 => etcNextUpdateTime F_event x (etcUpdateSequence F_event x t₀ k)

/-- Initial update time of `etcUpdateSequence`. -/
@[simp] lemma etcUpdateSequence_zero {n : ℕ} (F_event : (Fin n → ℝ) → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t₀ : ℝ) : etcUpdateSequence F_event x t₀ 0 = t₀ := rfl

/-- Step relation for `etcUpdateSequence`. -/
@[simp] lemma etcUpdateSequence_succ {n : ℕ} (F_event : (Fin n → ℝ) → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t₀ : ℝ) (k : ℕ) :
    etcUpdateSequence F_event x t₀ (k + 1) =
      etcNextUpdateTime F_event x (etcUpdateSequence F_event x t₀ k) := rfl

/-- Self-triggered inter-sample period `sInf {τ : ℝ | 0 ≤ τ ∧ 0 ≤ F_self x_k τ}`. -/
noncomputable def stcNextPeriod {n : ℕ} (F_self : (Fin n → ℝ) → ℝ → ℝ)
    (x_k : Fin n → ℝ) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ 0 ≤ F_self x_k τ}

/-- Definitional unfolding of `stcNextPeriod`. -/
lemma stcNextPeriod_def {n : ℕ} (F_self : (Fin n → ℝ) → ℝ → ℝ) (x_k : Fin n → ℝ) :
    stcNextPeriod F_self x_k = sInf {τ : ℝ | 0 ≤ τ ∧ 0 ≤ F_self x_k τ} := rfl

/-- Lower-bound certification for `stcNextPeriod`. -/
theorem le_stcNextPeriod {n : ℕ} {F_self : (Fin n → ℝ) → ℝ → ℝ}
    {x_k : Fin n → ℝ} {τ_min : ℝ}
    (hne : {τ : ℝ | 0 ≤ τ ∧ 0 ≤ F_self x_k τ}.Nonempty)
    (hneg : ∀ τ, 0 ≤ τ → τ < τ_min → F_self x_k τ < 0) :
    τ_min ≤ stcNextPeriod F_self x_k := by
  refine le_csInf hne fun τ hτ ↦ ?_
  by_contra hlt; push Not at hlt; exact (hneg τ hτ.1 hlt).not_ge hτ.2

/-- Recursive sequence of self-triggered control update times starting from `t₀`. -/
noncomputable def stcUpdateSequence {n : ℕ} (F_self : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | k + 1 =>
    let t_k := stcUpdateSequence F_self x t₀ k
    t_k + stcNextPeriod F_self (x t_k)

/-- Initial update time of `stcUpdateSequence`. -/
@[simp] lemma stcUpdateSequence_zero {n : ℕ} (F_self : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t₀ : ℝ) : stcUpdateSequence F_self x t₀ 0 = t₀ := rfl

/-- One-step recursion for `stcUpdateSequence`. -/
@[simp] lemma stcUpdateSequence_succ {n : ℕ} (F_self : (Fin n → ℝ) → ℝ → ℝ)
    (x : ℝ → (Fin n → ℝ)) (t₀ : ℝ) (k : ℕ) :
    stcUpdateSequence F_self x t₀ (k + 1) = stcUpdateSequence F_self x t₀ k +
      stcNextPeriod F_self (x (stcUpdateSequence F_self x t₀ k)) := rfl

/-- Inter-update interval identity for `stcUpdateSequence`. -/
lemma stcUpdateSequence_sub {n : ℕ} (F_self : (Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ))
    (t₀ : ℝ) (k : ℕ) :
    stcUpdateSequence F_self x t₀ (k + 1) - stcUpdateSequence F_self x t₀ k =
      stcNextPeriod F_self (x (stcUpdateSequence F_self x t₀ k)) := by simp

/-- Global asymptotic stability (GAS) of a trajectory family `Traj`: Lyapunov stability around
the origin together with global attractivity as `t → ∞`. -/
def IsGloballyAsymptoticallyStable {n : ℕ} (p : ℝ)
    (Traj : ℝ → (Fin n → ℝ) → (ℝ → Fin n → ℝ) → Prop) : Prop :=
  (∀ t₀ ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ x₀, lpVecNorm p x₀ < δ →
    ∀ x, Traj t₀ x₀ x → ∀ t ≥ t₀, lpVecNorm p (x t) < ε) ∧
  (∀ t₀ ≥ 0, ∀ x₀ : Fin n → ℝ, ∀ x, Traj t₀ x₀ x →
    Filter.Tendsto (fun t ↦ lpVecNorm p (x t)) Filter.atTop (nhds 0))

/-- Definitional unfolding of `IsGloballyAsymptoticallyStable`. -/
lemma isGloballyAsymptoticallyStable_def {n : ℕ} (p : ℝ)
    (Traj : ℝ → (Fin n → ℝ) → (ℝ → Fin n → ℝ) → Prop) :
    IsGloballyAsymptoticallyStable p Traj = ((∀ t₀ ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ x₀, lpVecNorm p x₀ < δ →
      ∀ x, Traj t₀ x₀ x → ∀ t ≥ t₀, lpVecNorm p (x t) < ε) ∧ (∀ t₀ ≥ 0, ∀ x₀ : Fin n → ℝ, ∀ x,
      Traj t₀ x₀ x → Filter.Tendsto (fun t ↦ lpVecNorm p (x t)) Filter.atTop (nhds 0))) := rfl

/-- Continuous-time closed-loop trajectory under nominal dynamics `f` and state feedback
`u(t) = μ(x(t), t)` starting from `(t₀, x₀)`. -/
def IsContinuousClosedLoopTraj {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → ℝ → (Fin m → ℝ))
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
  ∀ t > t₀, ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (f t (x t) (μ (x t) t) i) t

/-- Sampled-data closed-loop trajectory driven by event-triggered updates `F_event`. -/
def IsSampledEtcTraj {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → ℝ → (Fin m → ℝ))
    (F_event : (Fin n → ℝ) → ℝ)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
  let tSeq := etcUpdateSequence F_event x t₀
  ((∃ N : ℕ, (∀ k < N,
      {t : ℝ | 0 ≤ t ∧ tSeq k < t ∧ 0 ≤ F_event (x t)}.Nonempty ∧ tSeq k < tSeq (k + 1)) ∧
      {t : ℝ | 0 ≤ t ∧ tSeq N < t ∧ 0 ≤ F_event (x t)} = ∅ ∧
      (∀ k < N, ∀ t ∈ Ioo (tSeq k) (tSeq (k + 1)), ∀ i : Fin n,
        HasDerivAt (fun s ↦ x s i) (f t (x t) (μ (x (tSeq k)) (tSeq k)) i) t) ∧
      (∀ t > tSeq N, ∀ i : Fin n,
        HasDerivAt (fun s ↦ x s i) (f t (x t) (μ (x (tSeq N)) (tSeq N)) i) t)) ∨
   ((∀ k : ℕ,
      {t : ℝ | 0 ≤ t ∧ tSeq k < t ∧ 0 ≤ F_event (x t)}.Nonempty ∧ tSeq k < tSeq (k + 1)) ∧
      Filter.Tendsto tSeq Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, ∀ t ∈ Ioo (tSeq k) (tSeq (k + 1)), ∀ i : Fin n,
        HasDerivAt (fun s ↦ x s i) (f t (x t) (μ (x (tSeq k)) (tSeq k)) i) t)))

/-- Sampled-data closed-loop trajectory driven by self-triggered inter-sample periods `F_self`. -/
def IsSampledStcTraj {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → ℝ → (Fin m → ℝ))
    (F_self : (Fin n → ℝ) → ℝ → ℝ)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
  let tSeq := stcUpdateSequence F_self x t₀
  (∀ k : ℕ,
    {τ : ℝ | 0 ≤ τ ∧ 0 ≤ F_self (x (tSeq k)) τ}.Nonempty ∧ 0 < stcNextPeriod F_self (x (tSeq k))) ∧
  Filter.Tendsto tSeq Filter.atTop Filter.atTop ∧
  (∀ k : ℕ, ∀ t ∈ Ioo (tSeq k) (tSeq (k + 1)), ∀ i : Fin n,
    HasDerivAt (fun s ↦ x s i) (f t (x t) (μ (x (tSeq k)) (tSeq k)) i) t)

/-- Event-triggered control (ETC) design problem. -/
def ProblemETC {n m : ℕ} (p : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → ℝ → (Fin m → ℝ))
    (F_event : (Fin n → ℝ) → ℝ) : Prop :=
  IsGloballyAsymptoticallyStable p (IsContinuousClosedLoopTraj f μ) ∧
  IsGloballyAsymptoticallyStable p (IsSampledEtcTraj f μ F_event)

/-- Self-triggered control (STC) design problem. -/
def ProblemSTC {n m : ℕ} (p : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → ℝ → (Fin m → ℝ))
    (F_self : (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  IsGloballyAsymptoticallyStable p (IsContinuousClosedLoopTraj f μ) ∧
  IsGloballyAsymptoticallyStable p (IsSampledStcTraj f μ F_self)

end EventAndSelfTriggeredControl

/-! ### 4. Continuous-time NMPC Bolza optimal control problem -/

section BolzaOptimalControl

/-- Continuous-time Bolza objective functional
`Φ (xHat t₀) (xHat t_f) + ∫ t in t₀..t_f, L (xHat t) (uHat t) t`. -/
noncomputable def bolzaObjective {n m : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (t₀ t_f : ℝ) (xHat : ℝ → (Fin n → ℝ)) (uHat : ℝ → (Fin m → ℝ)) : ℝ :=
  Φ (xHat t₀) (xHat t_f) + ∫ t in t₀..t_f, L (xHat t) (uHat t) t

/-- Definitional unfolding of `bolzaObjective`. -/
lemma bolzaObjective_def {n m : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (t₀ t_f : ℝ) (xHat : ℝ → (Fin n → ℝ)) (uHat : ℝ → (Fin m → ℝ)) :
    bolzaObjective Φ L t₀ t_f xHat uHat =
      Φ (xHat t₀) (xHat t_f) + ∫ t in t₀..t_f, L (xHat t) (uHat t) t := rfl

/-- Pointwise evaluation of `bolzaObjective`. -/
@[simp, grind =] lemma bolzaObjective_apply {n m : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (t₀ t_f : ℝ) (xHat : ℝ → (Fin n → ℝ)) (uHat : ℝ → (Fin m → ℝ)) :
    bolzaObjective Φ L t₀ t_f xHat uHat =
      Φ (xHat t₀) (xHat t_f) + ∫ t in t₀..t_f, L (xHat t) (uHat t) t := rfl

/-- Admissibility of `(xHat, uHat)` for the continuous-time NMPC Bolza problem on `[t₀, t_f]`
initialized at `x₀`. -/
def IsBolzaAdmissible {n m n_c n_φ : ℕ} (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n_c → ℝ))
    (φ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n_φ → ℝ)) (t₀ t_f : ℝ) (x₀ : Fin n → ℝ)
    (xHat : ℝ → (Fin n → ℝ)) (uHat : ℝ → (Fin m → ℝ)) : Prop :=
  ContinuousOn xHat (Icc t₀ t_f) ∧
  (∀ᵐ t ∂volume, t ∈ Icc t₀ t_f → ∀ i : Fin n,
    HasDerivAt (fun s ↦ xHat s i) (f t (xHat t) (uHat t) i) t) ∧
  (∀ᵐ t ∂volume, t ∈ Icc t₀ t_f → ∀ j : Fin n_c, c (xHat t) (uHat t) t j ≤ 0) ∧
  φ (xHat t₀) (xHat t_f) = 0 ∧ xHat t₀ = x₀ ∧
  IntervalIntegrable (fun t ↦ L (xHat t) (uHat t) t) volume t₀ t_f

/-- Definitional unfolding of `IsBolzaAdmissible`. -/
lemma isBolzaAdmissible_def {n m n_c n_φ : ℕ} (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n_c → ℝ))
    (φ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n_φ → ℝ)) (t₀ t_f : ℝ) (x₀ : Fin n → ℝ)
    (xHat : ℝ → (Fin n → ℝ)) (uHat : ℝ → (Fin m → ℝ)) :
    IsBolzaAdmissible L f c φ t₀ t_f x₀ xHat uHat = (ContinuousOn xHat (Icc t₀ t_f) ∧
      (∀ᵐ t ∂volume, t ∈ Icc t₀ t_f → ∀ i : Fin n,
        HasDerivAt (fun s ↦ xHat s i) (f t (xHat t) (uHat t) i) t) ∧
      (∀ᵐ t ∂volume, t ∈ Icc t₀ t_f → ∀ j : Fin n_c, c (xHat t) (uHat t) t j ≤ 0) ∧
      φ (xHat t₀) (xHat t_f) = 0 ∧ xHat t₀ = x₀ ∧
      IntervalIntegrable (fun t ↦ L (xHat t) (uHat t) t) volume t₀ t_f) := rfl

/-- Global optimality of `(xStar, uStar)` for the continuous-time NMPC Bolza problem. -/
def IsBolzaOptimal {n m n_c n_φ : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n_c → ℝ))
    (φ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n_φ → ℝ)) (t₀ t_f : ℝ) (x₀ : Fin n → ℝ)
    (xStar : ℝ → (Fin n → ℝ)) (uStar : ℝ → (Fin m → ℝ)) : Prop :=
  IsBolzaAdmissible L f c φ t₀ t_f x₀ xStar uStar ∧
  ∀ xHat uHat, IsBolzaAdmissible L f c φ t₀ t_f x₀ xHat uHat →
    bolzaObjective Φ L t₀ t_f xStar uStar ≤ bolzaObjective Φ L t₀ t_f xHat uHat

/-- Definitional unfolding of `IsBolzaOptimal`. -/
lemma isBolzaOptimal_def {n m n_c n_φ : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n_c → ℝ))
    (φ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n_φ → ℝ)) (t₀ t_f : ℝ) (x₀ : Fin n → ℝ)
    (xStar : ℝ → (Fin n → ℝ)) (uStar : ℝ → (Fin m → ℝ)) :
    IsBolzaOptimal Φ L f c φ t₀ t_f x₀ xStar uStar =
      (IsBolzaAdmissible L f c φ t₀ t_f x₀ xStar uStar ∧
      ∀ xHat uHat, IsBolzaAdmissible L f c φ t₀ t_f x₀ xHat uHat →
        bolzaObjective Φ L t₀ t_f xStar uStar ≤ bolzaObjective Φ L t₀ t_f xHat uHat) := rfl

/-- Characterization of `IsBolzaOptimal`. -/
@[simp, grind =] lemma isBolzaOptimal_iff {n m n_c n_φ : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n_c → ℝ))
    (φ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n_φ → ℝ)) (t₀ t_f : ℝ) (x₀ : Fin n → ℝ)
    (xStar : ℝ → (Fin n → ℝ)) (uStar : ℝ → (Fin m → ℝ)) :
    IsBolzaOptimal Φ L f c φ t₀ t_f x₀ xStar uStar ↔
      IsBolzaAdmissible L f c φ t₀ t_f x₀ xStar uStar ∧
      ∀ xHat uHat, IsBolzaAdmissible L f c φ t₀ t_f x₀ xHat uHat →
        bolzaObjective Φ L t₀ t_f xStar uStar ≤ bolzaObjective Φ L t₀ t_f xHat uHat := Iff.rfl

end BolzaOptimalControl

/-! ### 5. Partition meshes, direct collocation, and error metrics -/

section MeshAndDirectCollocation

/-- Quasi-uniformity of a partition mesh with aspect ratio `σ > 0` and maximum step `h > 0`. -/
def IsMeshQuasiUniform {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (σ h : ℝ) : Prop :=
  mesh.IsQuasiUniform σ h

/-- Definitional unfolding of `IsMeshQuasiUniform`. -/
lemma isMeshQuasiUniform_def {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (σ h : ℝ) :
    IsMeshQuasiUniform mesh σ h = mesh.IsQuasiUniform σ h := rfl

/-- Characterization of `IsMeshQuasiUniform`. -/
@[simp, grind =] lemma isMeshQuasiUniform_iff {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (σ h : ℝ) : IsMeshQuasiUniform mesh σ h ↔
      0 < σ ∧ 0 < h ∧ (∀ k, mesh.segLen k ≤ h) ∧ (∀ k, σ * h ≤ mesh.segLen k) :=
  mesh.isQuasiUniform_iff

/-- Finite set of mesh nodes `{mesh.nodes j | j : Fin (K + 1)}`. -/
noncomputable def meshPoints {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) : Finset ℝ :=
  mesh.nodeFinset

/-- Definitional unfolding of `meshPoints`. -/
lemma meshPoints_def {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) :
    meshPoints mesh = mesh.nodeFinset := rfl

/-- Membership characterization for `meshPoints`. -/
@[simp, grind =] lemma mem_meshPoints_iff {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {t : ℝ} :
    t ∈ meshPoints mesh ↔ ∃ j : Fin (K + 1), mesh.nodes j = t := mesh.mem_nodeFinset_iff

/-- Piecewise polynomial state trajectory on `mesh` of maximum coordinatewise degree `deg`. -/
def IsPiecewisePolyOnMesh {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (deg : ℕ)
    (xTilde : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ k : Fin K, ∀ i : Fin n, ∃ P : Polynomial ℝ,
    P.natDegree ≤ deg ∧ ∀ t ∈ Icc (mesh.leftNode k) (mesh.rightNode k), xTilde t i = P.eval t

/-- Definitional unfolding of `IsPiecewisePolyOnMesh`. -/
lemma isPiecewisePolyOnMesh_def {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (deg : ℕ)
    (xTilde : ℝ → (Fin n → ℝ)) :
    IsPiecewisePolyOnMesh mesh deg xTilde = (∀ k : Fin K, ∀ i : Fin n, ∃ P : Polynomial ℝ,
      P.natDegree ≤ deg ∧ ∀ t ∈ Icc (mesh.leftNode k) (mesh.rightNode k), xTilde t i = P.eval t) :=
  rfl

private lemma exists_seg_of_mem_Icc {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    ∃ k : Fin K, t ∈ Icc (mesh.leftNode k) (mesh.rightNode k) := by
  rcases ht.1.eq_or_lt with rfl | ht_gt
  · have h0 : mesh.leftNode ⟨0, hK⟩ = t₀ := mesh.left_eq
    have hle := mesh.leftNode_le_rightNode ⟨0, hK⟩; rw [h0] at hle; exact ⟨⟨0, hK⟩, h0.le, hle⟩
  · have hA : (mesh.activeSegs t).Nonempty := ⟨⟨0, hK⟩, mesh.mem_activeSegs_iff.mpr
      (by simpa [Mesh.leftNode_apply] using ht_gt)⟩
    set kmax : Fin K := (mesh.activeSegs t).max' hA
    have hkmax_lt : mesh.leftNode kmax < t := mesh.mem_activeSegs_iff.mp (Finset.max'_mem _ hA)
    refine ⟨kmax, hkmax_lt.le, ?_⟩
    by_cases hk1 : (kmax : ℕ) + 1 < K
    · have hnot : (⟨(kmax : ℕ) + 1, hk1⟩ : Fin K) ∉ mesh.activeSegs t :=
        fun hmem ↦ (Nat.lt_succ_self _).not_ge (Finset.le_max' _ _ hmem)
      rwa [mesh.mem_activeSegs_iff, not_lt] at hnot
    · have hsucc_eq : kmax.succ = ⟨K, Nat.lt_succ_self K⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [Mesh.rightNode_apply, hsucc_eq, mesh.right_eq]; exact ht.2

private lemma continuous_poly_eval (P : Polynomial ℝ) : Continuous (fun s : ℝ ↦ P.eval s) :=
  Differentiable.continuous fun s ↦ (P.hasDerivAt s).differentiableAt

/-- Every piecewise polynomial trajectory on `mesh` is automatically continuous on `[t₀, t_f]`. -/
theorem IsPiecewisePolyOnMesh.continuousOn {K n : ℕ} {t₀ t_f : ℝ}
    {mesh : Mesh K t₀ t_f} {deg : ℕ} {xTilde : ℝ → (Fin n → ℝ)}
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) : ContinuousOn xTilde (Icc t₀ t_f) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h00 : (0 : Fin (0 + 1)) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
    rw [mesh.left_eq.symm.trans (h00 ▸ mesh.right_eq), Icc_self t_f]
    exact continuousOn_singleton (fun y ↦ xTilde y i) t_f
  · let S : Fin K → Set ℝ := fun k ↦ Icc (mesh.leftNode k) (mesh.rightNode k)
    have hcov : Icc t₀ t_f = ⋃ k ∈ (Finset.univ : Finset (Fin K)), S k := by
      ext t; simp only [mem_iUnion, Finset.mem_univ, exists_true_left, S]
      exact ⟨fun ht ↦ exists_seg_of_mem_Icc mesh hK ht, fun ⟨k, hk⟩ ↦ mesh.Icc_seg_subset_Icc k hk⟩
    rw [hcov]
    refine Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp) fun k s _ ih ↦ ?_
    rw [Finset.set_biUnion_insert]; obtain ⟨P, _, hP⟩ := hxT k i
    have hs_closed : IsClosed (⋃ j ∈ s, S j) := Finset.induction_on s (by simp) fun a u _ hu ↦ by
      rw [Finset.set_biUnion_insert]; exact isClosed_Icc.union hu
    exact ((continuous_poly_eval P).continuousOn.congr fun t ht ↦ hP t ht).union_of_isClosed
      ih isClosed_Icc hs_closed

/-- Every piecewise polynomial trajectory on `mesh` is coordinatewise differentiable on
`(t₀, t_f) \ mesh.nodeFinset`. -/
theorem IsPiecewisePolyOnMesh.differentiableAt_off_nodes {K n : ℕ} {t₀ t_f : ℝ}
    {mesh : Mesh K t₀ t_f} {deg : ℕ} {xTilde : ℝ → (Fin n → ℝ)}
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) :
    ∀ t ∈ Ioo t₀ t_f \ (mesh.nodeFinset : Set ℝ), ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ xTilde s i) t := by
  intro t ht i
  have hK : 0 < K := by
    by_contra hK0
    have hK_eq : K = 0 := Nat.eq_zero_of_not_pos hK0; subst hK_eq
    have h00 : (0 : Fin (0 + 1)) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
    linarith [ht.1.1, ht.1.2, mesh.left_eq.symm.trans (h00 ▸ mesh.right_eq)]
  obtain ⟨k, hk_mem⟩ := exists_seg_of_mem_Icc mesh hK (Ioo_subset_Icc_self ht.1)
  obtain ⟨P, _, hP⟩ := hxT k i
  have hne_left : t ≠ mesh.leftNode k := fun heq ↦ ht.2 (mesh.mem_nodeFinset_iff.mpr
    ⟨k.castSucc, heq ▸ (Mesh.leftNode_apply mesh k).symm⟩)
  have hne_right : t ≠ mesh.rightNode k := fun heq ↦ ht.2 (mesh.mem_nodeFinset_iff.mpr
    ⟨k.succ, heq ▸ (Mesh.rightNode_apply mesh k).symm⟩)
  have ht_Ioo : t ∈ Ioo (mesh.leftNode k) (mesh.rightNode k) :=
    ⟨lt_of_le_of_ne hk_mem.1 hne_left.symm, lt_of_le_of_ne hk_mem.2 hne_right⟩
  exact ((P.hasDerivAt t).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦ hP s (Ioo_subset_Icc_self hs))).differentiableAt

private noncomputable def meshExtNode {K : ℕ} {t₀ t_f : ℝ} (m : Mesh K t₀ t_f) (j : ℕ) : ℝ :=
  if hj : j < K + 1 then m.nodes ⟨j, hj⟩ else t_f

private lemma meshExtNode_of_lt {K : ℕ} {t₀ t_f : ℝ} (m : Mesh K t₀ t_f) {j : ℕ}
    (hj : j < K + 1) : meshExtNode m j = m.nodes ⟨j, hj⟩ := dite_eq_left hj

/-- Every piecewise polynomial trajectory on `mesh` has interval-integrable coordinate
derivatives on `[t₀, t_f]`. -/
theorem IsPiecewisePolyOnMesh.intervalIntegrable_deriv {K n : ℕ} {t₀ t_f : ℝ}
    {mesh : Mesh K t₀ t_f} {deg : ℕ} {xTilde : ℝ → (Fin n → ℝ)}
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) :
    ∀ i : Fin n, IntervalIntegrable (fun t ↦ deriv (fun s ↦ xTilde s i) t) volume t₀ t_f := by
  intro i
  have hseg : ∀ k : Fin K, IntervalIntegrable (fun t ↦ deriv (fun s ↦ xTilde s i) t) volume
      (mesh.leftNode k) (mesh.rightNode k) := by
    intro k; obtain ⟨P, _, hP⟩ := hxT k i
    refine ((continuous_poly_eval P.derivative).intervalIntegrable _ _).congr_ae ?_
    have hae_ne : ∀ᵐ t ∂volume, t ≠ mesh.rightNode k := MeasureTheory.ae_iff.mpr (by simp)
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne] with t ht_ne ht_uIoc
    rw [uIoc_of_le (mesh.leftNode_le_rightNode k)] at ht_uIoc
    have ht_Ioo : t ∈ Ioo (mesh.leftNode k) (mesh.rightNode k) :=
      ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 ht_ne⟩
    have hev : Filter.EventuallyEq (nhds t) (fun s ↦ xTilde s i) (fun s ↦ P.eval s) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦
        hP s (Ioo_subset_Icc_self hs)
    exact (hev.deriv_eq.trans (P.hasDerivAt t).deriv).symm
  have hpref : ∀ N ≤ K, IntervalIntegrable (fun t ↦ deriv (fun s ↦ xTilde s i) t) volume
      (meshExtNode mesh 0) (meshExtNode mesh N) := by
    intro N; induction N with
    | zero => intro _; exact IntervalIntegrable.refl
    | succ m ih =>
      intro hm; have hm_lt : m < K := Nat.lt_of_succ_le hm
      have h1 : meshExtNode mesh m = mesh.leftNode ⟨m, hm_lt⟩ := by
        rw [meshExtNode_of_lt mesh (j := m) (by omega)]; rfl
      have h2 : meshExtNode mesh (m + 1) = mesh.rightNode ⟨m, hm_lt⟩ := by
        rw [meshExtNode_of_lt mesh (j := m + 1) (by omega)]; rfl
      have hstep := hseg ⟨m, hm_lt⟩; rw [← h1, ← h2] at hstep
      exact (ih (Nat.le_of_succ_le hm)).trans hstep
  have h0_idx : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
  have h0 : meshExtNode mesh 0 = t₀ := by
    rw [meshExtNode_of_lt mesh (j := 0) (Nat.zero_lt_succ K), h0_idx, mesh.left_eq]
  have hK : meshExtNode mesh K = t_f := by
    rw [meshExtNode_of_lt mesh (j := K) (Nat.lt_succ_self K), mesh.right_eq]
  have hres := hpref K le_rfl; rwa [h0, hK] at hres

/-- Direct collocation condition on `mesh`. -/
def IsCollocatedOn {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (colPts : Fin K → Finset ℝ) (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) : Prop :=
  (∀ k : Fin K, ∀ t ∈ colPts k, t ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
  (∀ k : Fin K, ∀ t ∈ colPts k, ∀ i : Fin n,
    deriv (fun s ↦ xTilde s i) t = f t (xTilde t) (u t) i)

/-- Definitional unfolding of `IsCollocatedOn`. -/
lemma isCollocatedOn_def {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (colPts : Fin K → Finset ℝ) (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) :
    IsCollocatedOn mesh colPts f xTilde u =
      ((∀ k : Fin K, ∀ t ∈ colPts k, t ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
      (∀ k : Fin K, ∀ t ∈ colPts k, ∀ i : Fin n,
        deriv (fun s ↦ xTilde s i) t = f t (xTilde t) (u t) i)) := rfl

/-- Characterization of `IsCollocatedOn`. -/
@[simp, grind =] lemma isCollocatedOn_iff {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (colPts : Fin K → Finset ℝ) (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) :
    IsCollocatedOn mesh colPts f xTilde u ↔
      (∀ k : Fin K, ∀ t ∈ colPts k, t ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
      (∀ k : Fin K, ∀ t ∈ colPts k, ∀ i : Fin n,
        deriv (fun s ↦ xTilde s i) t = f t (xTilde t) (u t) i) := Iff.rfl

/-- Pointwise absolute local collocation residual `deriv xTilde_i(t) - f_i(t, xTilde(t), u(t))`. -/
noncomputable def absLocalError {n m : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (t : ℝ) (i : Fin n) : ℝ :=
  odeResidual f xTilde u t i

/-- Definitional unfolding of `absLocalError`. -/
lemma absLocalError_def {n m : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (t : ℝ) (i : Fin n) :
    absLocalError f xTilde u t i = odeResidual f xTilde u t i := rfl

/-- Pointwise evaluation of `absLocalError`. -/
@[simp, grind =] lemma absLocalError_apply {n m : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (t : ℝ) (i : Fin n) :
    absLocalError f xTilde u t i = deriv (fun s ↦ xTilde s i) t - f t (xTilde t) (u t) i :=
  odeResidual_apply f xTilde u t i

/-- At any collocation point of `IsCollocatedOn`, `absLocalError` vanishes identically. -/
lemma absLocalError_eq_zero_of_isCollocatedOn {K n m : ℕ} {t₀ t_f : ℝ}
    {mesh : Mesh K t₀ t_f} {colPts : Fin K → Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {xTilde : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)}
    (hcol : IsCollocatedOn mesh colPts f xTilde u) {k : Fin K} {t : ℝ}
    (ht : t ∈ colPts k) (i : Fin n) : absLocalError f xTilde u t i = 0 := by
  rw [absLocalError_apply, hcol.2 k t ht i, sub_self]

/-- Segment quadrature of the absolute local collocation error. -/
noncomputable def quadratureError {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) : ℝ :=
  segQuadratureError mesh f xTilde u k i

/-- Definitional unfolding of `quadratureError`. -/
lemma quadratureError_def {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    quadratureError mesh f xTilde u k i = segQuadratureError mesh f xTilde u k i := rfl

/-- Pointwise evaluation of `quadratureError`. -/
@[simp, grind =] lemma quadratureError_apply {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    quadratureError mesh f xTilde u k i =
      ∫ τ in mesh.leftNode k..mesh.rightNode k, |absLocalError f xTilde u τ i| :=
  segQuadratureError_apply mesh f xTilde u k i

/-- Nonnegativity of `quadratureError`. -/
lemma quadratureError_nonneg {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    0 ≤ quadratureError mesh f xTilde u k i :=
  segQuadratureError_nonneg mesh f xTilde u k i

/-- Segment relative local error `quadratureError / (relErrorScale + 1)`. -/
noncomputable def relLocalError {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) : ℝ :=
  segRelLocalError mesh f xTilde u k i

/-- Definitional unfolding of `relLocalError`. -/
lemma relLocalError_def {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    relLocalError mesh f xTilde u k i = segRelLocalError mesh f xTilde u k i := rfl

/-- Pointwise evaluation of `relLocalError`. -/
@[simp, grind =] lemma relLocalError_apply {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    relLocalError mesh f xTilde u k i =
      quadratureError mesh f xTilde u k i / (relErrorScale mesh xTilde i + 1) :=
  segRelLocalError_apply mesh f xTilde u k i

/-- Nonnegativity of `relLocalError`. -/
lemma relLocalError_nonneg {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    0 ≤ relLocalError mesh f xTilde u k i := segRelLocalError_nonneg mesh f xTilde u k i

/-- Maximum relative local error `max_i relLocalError mesh f xTilde u k i` on mesh segment `k`. -/
noncomputable def maxRelLocalError {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ relLocalError mesh f xTilde u k i

/-- Definitional unfolding of `maxRelLocalError`. -/
lemma maxRelLocalError_def {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) :
    maxRelLocalError mesh f xTilde u k =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ relLocalError mesh f xTilde u k i := rfl

/-- Pointwise evaluation of `maxRelLocalError`. -/
@[simp, grind =] lemma maxRelLocalError_apply {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) :
    maxRelLocalError mesh f xTilde u k =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ relLocalError mesh f xTilde u k i := rfl

/-- Componentwise relative local error is bounded above by `maxRelLocalError`. -/
lemma relLocalError_le_maxRelLocalError {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    relLocalError mesh f xTilde u k i ≤ maxRelLocalError mesh f xTilde u k :=
  Finset.le_sup' (fun j : Fin n ↦ relLocalError mesh f xTilde u k j) (Finset.mem_univ i)

/-- Componentwise relative local error certificate
`relLocalError mesh f xTilde u k i ≤ epsHat i`. -/
def RelErrorBounded {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (epsHat : Fin n → ℝ) : Prop :=
  ∀ k : Fin K, ∀ i : Fin n, relLocalError mesh f xTilde u k i ≤ epsHat i

/-- Definitional unfolding of `RelErrorBounded`. -/
lemma relErrorBounded_def {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (epsHat : Fin n → ℝ) :
    RelErrorBounded mesh f xTilde u epsHat =
      (∀ k : Fin K, ∀ i : Fin n, relLocalError mesh f xTilde u k i ≤ epsHat i) := rfl

/-- Characterization of `RelErrorBounded`. -/
@[simp, grind =] lemma relErrorBounded_iff {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (epsHat : Fin n → ℝ) :
    RelErrorBounded mesh f xTilde u epsHat ↔
      ∀ k : Fin K, ∀ i : Fin n, relLocalError mesh f xTilde u k i ≤ epsHat i := Iff.rfl

/-- Componentwise absolute quadrature error certificate. -/
def AbsErrorBounded {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (etaHat : Fin n → ℝ) : Prop :=
  ∀ k : Fin K, ∀ i : Fin n, quadratureError mesh f xTilde u k i ≤ etaHat i

/-- Definitional unfolding of `AbsErrorBounded`. -/
lemma absErrorBounded_def {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (etaHat : Fin n → ℝ) :
    AbsErrorBounded mesh f xTilde u etaHat =
      (∀ k : Fin K, ∀ i : Fin n, quadratureError mesh f xTilde u k i ≤ etaHat i) := rfl

/-- Characterization of `AbsErrorBounded`. -/
@[simp, grind =] lemma absErrorBounded_iff {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (etaHat : Fin n → ℝ) :
    AbsErrorBounded mesh f xTilde u etaHat ↔
      ∀ k : Fin K, ∀ i : Fin n, quadratureError mesh f xTilde u k i ≤ etaHat i := Iff.rfl

/-- Converting a relative local error bound `epsHat` and scale upper bound `wHat` into an
absolute quadrature error bound `(wHat i + 1) * epsHat i`. -/
theorem RelErrorBounded.absErrorBounded {K n m : ℕ} {t₀ t_f : ℝ}
    {mesh : Mesh K t₀ t_f} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {xTilde : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {epsHat wHat : Fin n → ℝ}
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i) :
    AbsErrorBounded mesh f xTilde u (fun i ↦ (wHat i + 1) * epsHat i) := by
  intro k i
  rw [quadratureError_def, segQuadratureError_eq_segRelLocalError_mul, ← relLocalError_def]
  exact ((mul_le_mul_of_nonneg_right (hrel k i)
    (relErrorScale_add_one_pos mesh xTilde i).le).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (hw i) 1)
      ((relLocalError_nonneg mesh f xTilde u k i).trans (hrel k i)))).trans_eq (mul_comm _ _)

end MeshAndDirectCollocation

/-! ### 6. Prediction-error integral, Grönwall, and trigger-capped bounds -/

section PredictionErrorBounds

private lemma continuous_weightedNorm {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (M : Fin n → ℝ) :
    Continuous (weightedNorm p M) := by
  have hfn : weightedNorm p M = fun x ↦ (∑ i : Fin n, M i * |x i| ^ p) ^ (1 / p) := rfl
  rw [hfn]; have hp_nonneg := zero_le_one.trans hp
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp_nonneg))
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const])
    fun i s his hs ↦ by
      simp_rw [Finset.sum_insert his]
      exact (continuous_const.mul ((continuous_abs.comp (continuous_apply i)).rpow_const
        (fun _ ↦ Or.inr hp_nonneg))).add hs

private lemma intervalIntegrable_pi_of_coord {n : ℕ} {a b : ℝ} {g : ℝ → Fin n → ℝ}
    (hg : ∀ i, IntervalIntegrable (fun τ ↦ g τ i) volume a b) :
    IntervalIntegrable g volume a b := by
  have hsum : IntervalIntegrable
      (∑ i ∈ Finset.univ, fun τ ↦ g τ i • Pi.single i (1 : ℝ)) volume a b :=
    IntervalIntegrable.sum Finset.univ fun i _ ↦ (hg i).smul_continuousOn continuousOn_const
  refine hsum.congr fun τ _ ↦ ?_
  ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private lemma weightedNorm_integral_le_integral_bound {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Fin n → ℝ} {B : ℝ → ℝ}
    (hg : ∀ i, IntervalIntegrable (fun τ ↦ g τ i) volume a b)
    (hB_int : IntervalIntegrable B volume a b)
    (hle : ∀ τ ∈ Icc a b, weightedNorm p M (g τ) ≤ B τ) :
    weightedNorm p M (fun i ↦ ∫ τ in a..b, |g τ i|) ≤ ∫ τ in a..b, B τ := by
  have hmink := weightedNorm_integral_le hp hM hab fun i ↦ (hg i).abs
  have hnorm_eq : (∫ τ in a..b, weightedNorm p M (fun i ↦ |g τ i|)) =
      ∫ τ in a..b, weightedNorm p M (g τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      simp only [weightedNorm_def, weightedLpNorm_def, abs_abs]
  rw [hnorm_eq] at hmink
  have hg_int : IntervalIntegrable (fun τ ↦ weightedNorm p M (g τ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine hB_int.1.mono' ((continuous_weightedNorm hp M).comp_aestronglyMeasurable
      (intervalIntegrable_pi_of_coord hg).1.aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]; filter_upwards with τ hτ
    rw [Real.norm_of_nonneg (weightedNorm_nonneg p hM _)]; exact hle τ (Ioc_subset_Icc_self hτ)
  exact hmink.trans (intervalIntegral.integral_mono_on hab hg_int hB_int hle)

private lemma intervalIntegrable_disturbance_coord {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (i : Fin n) : IntervalIntegrable (fun τ ↦ v τ i) volume t₀ t_f := by
  refine ((hx.2.2 i).sub (hfx_int i)).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [Set.Countable.ae_notMem (nodes ∪ {t₀, t_f}).countable_toSet volume] with
    τ hτ_not hτ_uIoc
  rw [uIoc_of_le mesh.left_le_right] at hτ_uIoc
  simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
    mem_insert_iff, mem_singleton_iff, not_or] at hτ_not
  rw [hx.deriv_eq ⟨⟨hτ_uIoc.1, lt_of_le_of_ne hτ_uIoc.2 hτ_not.2.2⟩, hτ_not.1⟩ i,
    add_sub_cancel_left]

private lemma weightedNorm_init_le {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {x xTilde θ : ℝ → (Fin n → ℝ)} {t₀ t_f thetaHat : ℝ}
    (hle : t₀ ≤ t_f) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) :
    weightedNorm p M (xTilde t₀ - x t₀) ≤ diagRootInducedNorm p M * thetaHat := by
  have hdiff : xTilde t₀ - x t₀ = θ t₀ := by rw [hx₀, measuredState_apply, add_sub_cancel_left]
  rw [hdiff]; exact (weightedNorm_le_diagRootInducedNorm_mul hp hM (θ t₀)).trans
    (mul_le_mul_of_nonneg_left (hθ t₀ (left_mem_Icc.mpr hle)) (diagRootInducedNorm_nonneg p hM))

private lemma measuredPredictionError_weightedNorm_le_add {n : ℕ} [NeZero n] {p : ℝ}
    (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) (x xTilde : ℝ → (Fin n → ℝ))
    {θ : ℝ → (Fin n → ℝ)} {t₀ t_f thetaHat : ℝ} (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    weightedNorm p M (xTilde t - measuredState x θ t) ≤
      weightedNorm p M (xTilde t - x t) + diagRootInducedNorm p M * thetaHat := by
  have htri : weightedNorm p M (xTilde t - measuredState x θ t) ≤
      weightedNorm p M (xTilde t - x t) + weightedNorm p M (θ t) := by
    rw [(by rw [measuredState_apply]; abel :
        xTilde t - measuredState x θ t = (xTilde t - x t) + (-θ t)), ← weightedNorm_neg p M (θ t)]
    exact weightedNorm_add_le hp hM (xTilde t - x t) (-θ t)
  have hθt := (weightedNorm_le_diagRootInducedNorm_mul (zero_lt_one.trans_le hp) hM (θ t)).trans
    (mul_le_mul_of_nonneg_left (hθ t ht) (diagRootInducedNorm_nonneg p hM))
  exact htri.trans (by gcongr)

private lemma integral_deriv_eq_sub_of_continuousOn {t₀ t t_f : ℝ} (ht : t ∈ Icc t₀ t_f)
    {g : ℝ → ℝ} {nodes : Finset ℝ} (hg_cont : ContinuousOn g (Icc t₀ t_f))
    (hg_deriv : ∀ τ ∈ Ioo t₀ t \ (nodes : Set ℝ), HasDerivAt g (deriv g τ) τ)
    (hg_int : IntervalIntegrable (fun τ ↦ deriv g τ) volume t₀ t_f) :
    g t - g t₀ = ∫ τ in t₀..t, deriv g τ :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := nodes) (g := fun τ ↦ deriv g τ)
    (by rw [uIcc_of_le ht.1]; exact hg_cont.mono (Icc_subset_Icc_right ht.2))
    (fun τ hτ ↦ by rw [min_eq_left ht.1, max_eq_right ht.1] at hτ; exact hg_deriv τ hτ)
    (hg_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
                         exact Icc_subset_Icc_right ht.2))).symm

private lemma coord_predictionError_abs_le {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hv_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ v τ i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) (i : Fin n) :
    |(xTilde t - x t) i| ≤ |(xTilde t₀ - x t₀) i| + (∫ τ in t₀..t, |absLocalError f xTilde u τ i|) +
      (∫ τ in t₀..t, |f τ (xTilde τ) (u τ) i - f τ (x τ) (u τ) i|) + (∫ τ in t₀..t, |v τ i|) := by
  have hsub_uIcc : uIcc t₀ t ⊆ uIcc t₀ t_f := by
    rw [uIcc_of_le ht.1, uIcc_of_le mesh.left_le_right]; exact Icc_subset_Icc_right ht.2
  have hx_sub := integral_deriv_eq_sub_of_continuousOn ht (hx.continuousOn_coord i)
    (fun τ hτ ↦ by
      have hd := hx.2.1 τ ⟨⟨hτ.1.1, hτ.1.2.trans_le ht.2⟩, hτ.2⟩ i
      rwa [← hd.deriv] at hd)
    (hx.2.2 i)
  have hxT_sub := integral_deriv_eq_sub_of_continuousOn ht
    ((continuous_apply i).comp_continuousOn hxT.continuousOn)
    (fun τ hτ ↦ (hxT.differentiableAt_off_nodes τ
      ⟨⟨hτ.1.1, hτ.1.2.trans_le ht.2⟩, hτ.2⟩ i).hasDerivAt) (hxT.intervalIntegrable_deriv i)
  dsimp only [Function.comp_def] at hxT_sub
  have he_eq : (xTilde t - x t) i = (xTilde t₀ - x t₀) i +
      ∫ τ in t₀..t, (deriv (fun s ↦ xTilde s i) τ - deriv (fun s ↦ x s i) τ) := by
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub ((hxT.intervalIntegrable_deriv i).mono_set hsub_uIcc)
      ((hx.2.2 i).mono_set hsub_uIcc), ← hxT_sub, ← hx_sub]; ring
  have hres_i : IntervalIntegrable (fun τ ↦ |absLocalError f xTilde u τ i|) volume t₀ t :=
    (by simpa only [absLocalError_apply] using (hxT.intervalIntegrable_deriv i).sub (hfxT_int i) :
      IntervalIntegrable (fun τ ↦ absLocalError f xTilde u τ i) volume t₀ t_f).abs.mono_set
      hsub_uIcc
  have hlip_i := ((hfxT_int i).sub (hfx_int i)).abs.mono_set hsub_uIcc
  have hv_i := (hv_int i).abs.mono_set hsub_uIcc
  have hae_bound : ∀ᵐ τ ∂volume, τ ∈ Ioc t₀ t →
      ‖deriv (fun s ↦ xTilde s i) τ - deriv (fun s ↦ x s i) τ‖ ≤
        |absLocalError f xTilde u τ i| +
        |f τ (xTilde τ) (u τ) i - f τ (x τ) (u τ) i| + |v τ i| := by
    filter_upwards [Set.Countable.ae_notMem (nodes ∪ {t}).countable_toSet volume] with
      τ hτ_not hτ_Ioc
    simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff,
      not_or] at hτ_not
    rw [hx.deriv_eq ⟨⟨hτ_Ioc.1, (lt_of_le_of_ne hτ_Ioc.2 hτ_not.2).trans_le ht.2⟩,
      hτ_not.1⟩ i, Real.norm_eq_abs,
      (by rw [absLocalError_apply]; ring : deriv (fun s ↦ xTilde s i) τ -
        (f τ (x τ) (u τ) i + v τ i) = absLocalError f xTilde u τ i +
        (f τ (xTilde τ) (u τ) i - f τ (x τ) (u τ) i) + (-v τ i))]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact abs_add_le _ _)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1 hae_bound
    ((hres_i.add hlip_i).add hv_i)
  rw [intervalIntegral.integral_add (hres_i.add hlip_i) hv_i,
    intervalIntegral.integral_add hres_i hlip_i, Real.norm_eq_abs] at hint_norm
  have htri : |(xTilde t - x t) i| ≤ |(xTilde t₀ - x t₀) i| +
      |∫ τ in t₀..t, (deriv (fun s ↦ xTilde s i) τ - deriv (fun s ↦ x s i) τ)| := by
    rw [he_eq]; exact abs_add_le _ _
  linarith

/-- **Core prediction-error integral inequality.** Along any perturbed plant trajectory `x` and
piecewise polynomial trajectory `xTilde` on `mesh`, `weightedNorm p M (xTilde t - x t)` is
bounded by the sum of initial error, quadrature residual norm, disturbance integral, and
Lipschitz error integral on `[t₀, t]`. -/
theorem predictionError_weightedNorm_le_integral {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {vHat LxM : ℝ} (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ LxM * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f) :
    weightedNorm p M (xTilde t - x t) ≤
      weightedNorm p M (xTilde t₀ - x t₀) +
      weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) +
      diagRootInducedNorm p M * ((t - t₀) * vHat) +
      LxM * ∫ τ in t₀..t, weightedNorm p M (xTilde τ - x τ) := by
  have hp_pos := zero_lt_one.trans_le hp
  have hroot_nonneg := diagRootInducedNorm_nonneg p hM
  have hv_coord_int := intervalIntegrable_disturbance_coord mesh hx hfx_int
  have hsub_uIcc : uIcc t₀ t ⊆ uIcc t₀ t_f :=
    (uIcc_of_le ht.1).symm ▸ (uIcc_of_le mesh.left_le_right).symm ▸ Icc_subset_Icc_right ht.2
  have hsub_Icc : Icc t₀ t ⊆ Icc t₀ t_f := Icc_subset_Icc_right ht.2
  let e0 : Fin n → ℝ := fun i ↦ |(xTilde t₀ - x t₀) i|
  let e1 : Fin n → ℝ := fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|
  let e2 : Fin n → ℝ := fun i ↦ ∫ τ in t₀..t, |f τ (xTilde τ) (u τ) i - f τ (x τ) (u τ) i|
  let e3 : Fin n → ℝ := fun i ↦ ∫ τ in t₀..t, |v τ i|
  have hinit_eq : weightedNorm p M e0 = weightedNorm p M (xTilde t₀ - x t₀) := by
    simp only [weightedNorm_def, weightedLpNorm_def, e0, abs_abs]
  have h1 : weightedNorm p M (xTilde t - x t) ≤ weightedNorm p M (e0 + e1 + e2 + e3) :=
    weightedNorm_mono_abs hp_pos.le hM fun i ↦
      (coord_predictionError_abs_le mesh hx hxT hfxT_int hfx_int hv_coord_int ht i).trans_eq
        (abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _))
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _))
          (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _))).symm
  have hmono : weightedNorm p M (xTilde t - x t) ≤ weightedNorm p M (xTilde t₀ - x t₀) +
      weightedNorm p M e1 + weightedNorm p M e2 + weightedNorm p M e3 := by
    have h23 := weightedNorm_add_le hp hM (e0 + e1 + e2) e3
    have h12 := weightedNorm_add_le hp hM (e0 + e1) e2
    have h01 := weightedNorm_add_le hp hM e0 e1; linarith
  have hlip_term :
      weightedNorm p M e2 ≤ LxM * ∫ τ in t₀..t, weightedNorm p M (xTilde τ - x τ) := by
    have hcont_err : ContinuousOn (fun τ ↦ LxM * weightedNorm p M (xTilde τ - x τ)) (Icc t₀ t) :=
      continuousOn_const.mul ((continuous_weightedNorm hp M).comp_continuousOn
        ((hxT.continuousOn.sub hx.1).mono hsub_Icc))
    have hbound := weightedNorm_integral_le_integral_bound hp hM ht.1
      (fun i ↦ ((hfxT_int i).sub (hfx_int i)).mono_set hsub_uIcc)
      (hcont_err.intervalIntegrable_of_Icc ht.1)
      fun τ hτ ↦ hf_lip τ (hsub_Icc hτ) (xTilde τ) (x τ)
    rwa [intervalIntegral.integral_const_mul] at hbound
  have hv_term : weightedNorm p M e3 ≤ diagRootInducedNorm p M * ((t - t₀) * vHat) := by
    have hbound := weightedNorm_integral_le_integral_bound hp hM ht.1
      (fun i ↦ (hv_coord_int i).mono_set hsub_uIcc)
      (intervalIntegrable_const (c := diagRootInducedNorm p M * vHat))
      fun τ hτ ↦ (weightedNorm_le_diagRootInducedNorm_mul hp_pos hM (v τ)).trans
        (mul_le_mul_of_nonneg_left (hv τ (hsub_Icc hτ)) hroot_nonneg)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound; exact hbound.trans_eq (by ring)
  linarith

/-- **Grönwall bound for the true prediction error.** Under `xTilde t₀ = measuredState x θ t₀`
and bounded disturbances `thetaHat`, `vHat`, `weightedNorm p M (xTilde t - x t)` grows at most
exponentially at rate `LxM` over `[t₀, t_f]`. -/
theorem predictionError_weightedNorm_le_gronwall {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {thetaHat vHat LxM : ℝ} (hLxM : 0 ≤ LxM)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ LxM * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    ∀ t ∈ Icc t₀ t_f,
      weightedNorm p M (xTilde t - x t) ≤
        (weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) +
          diagRootInducedNorm p M * (thetaHat + (t - t₀) * vHat)) *
          Real.exp (LxM * (t - t₀)) := by
  have hp_pos := zero_lt_one.trans_le hp
  have hroot_nonneg := diagRootInducedNorm_nonneg p hM
  have hthetaHat := (lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hvHat := (lpVecNorm_nonneg p (v t₀)).trans (hv t₀ (left_mem_Icc.mpr mesh.left_le_right))
  let uFn : ℝ → ℝ := fun t ↦ weightedNorm p M (xTilde t - x t)
  let A : ℝ → ℝ := fun t ↦
    weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) +
      diagRootInducedNorm p M * (thetaHat + (t - t₀) * vHat)
  have hu_cont : ContinuousOn uFn (Icc t₀ t_f) :=
    (continuous_weightedNorm hp M).comp_continuousOn (hxT.continuousOn.sub hx.1)
  have hA_mono : MonotoneOn A (Icc t₀ t_f) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hnorm_le : weightedNorm p M (fun i ↦ ∫ τ in t₀..t₁, |absLocalError f xTilde u τ i|) ≤
        weightedNorm p M (fun i ↦ ∫ τ in t₀..t₂, |absLocalError f xTilde u τ i|) := by
      refine weightedNorm_mono_abs hp_pos.le hM fun i ↦ ?_
      have hres_int := ((hxT.intervalIntegrable_deriv i).sub (hfxT_int i)).abs
      have hint1 := hres_int.mono_set (by
        rw [uIcc_of_le ht₁.1, uIcc_of_le mesh.left_le_right]; exact Icc_subset_Icc_right ht₁.2)
      have hint2 := hres_int.mono_set (by
        rw [uIcc_of_le h12, uIcc_of_le mesh.left_le_right]; exact Icc_subset_Icc ht₁.1 ht₂.2)
      simp only [absLocalError_apply]
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) ht₁.1 fun _ _ ↦
          abs_nonneg _), abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) ht₂.1
          fun _ _ ↦ abs_nonneg _), ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg (μ := volume) h12 fun _ _ ↦ abs_nonneg _)
    dsimp only [A]; gcongr
  have hAa_nonneg : 0 ≤ A t₀ := by
    dsimp only [A]; rw [sub_self, zero_mul, add_zero]
    exact add_nonneg (weightedNorm_nonneg p hM _) (mul_nonneg hroot_nonneg hthetaHat)
  have hinit_le := weightedNorm_init_le hp_pos hM mesh.left_le_right hx₀ hθ
  refine intervalIntegral.le_mul_exp_of_integral_le mesh.left_le_right hLxM hu_cont hA_mono
    hAa_nonneg fun t ht ↦ ?_
  have hint_le :=
    predictionError_weightedNorm_le_integral mesh hp hM hx hxT hv hf_lip hfxT_int hfx_int ht
  change uFn t ≤ A t + LxM * ∫ τ in t₀..t, uFn τ; linarith

/-- **Grönwall bound for the measured prediction error.** Under `xTilde t₀ = measuredState x θ t₀`
and bounded disturbances `thetaHat`, `vHat`, `weightedNorm p M (xTilde t - measuredState x θ t)`
is bounded exponentially over `[t₀, t_f]`. -/
theorem measuredPredictionError_weightedNorm_le_gronwall {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {thetaHat vHat LxM : ℝ} (hLxM : 0 ≤ LxM)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ LxM * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    ∀ t ∈ Icc t₀ t_f,
      weightedNorm p M (xTilde t - measuredState x θ t) ≤
        (weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) +
          diagRootInducedNorm p M * (2 * thetaHat + (t - t₀) * vHat)) *
          Real.exp (LxM * (t - t₀)) := by
  intro t ht
  have hthetaHat := (lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))
  have hpred := predictionError_weightedNorm_le_gronwall
    mesh hp hM hLxM hx hxT hx₀ hθ hv hf_lip hfxT_int hfx_int t ht
  have htri := measuredPredictionError_weightedNorm_le_add hp hM x xTilde hθ ht
  have hθt_exp : diagRootInducedNorm p M * thetaHat ≤
      (diagRootInducedNorm p M * thetaHat) * Real.exp (LxM * (t - t₀)) :=
    le_mul_of_one_le_right (mul_nonneg (diagRootInducedNorm_nonneg p hM) hthetaHat)
      (Real.one_le_exp (mul_nonneg hLxM (sub_nonneg.mpr ht.1)))
  linarith

/-- **Linear trigger-capped bound for the measured prediction error.** Whenever the event-triggering
condition holds throughout `[t₀, t]`, `weightedNorm p M (xTilde t - measuredState x θ t)` is
bounded linearly in `t - t₀`. -/
theorem measuredPredictionError_weightedNorm_le_linear_of_le {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ : ℝ → (Fin n → ℝ)} {u : ℝ → (Fin m → ℝ)} {v : ℝ → (Fin n → ℝ)}
    {thetaHat vHat LxM Δ : ℝ} (hLxM : 0 ≤ LxM)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hx₀ : xTilde t₀ = measuredState x θ t₀) (hθ : IsBoundedSignal p thetaHat θ t₀ t_f)
    (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf_lip : ∀ τ ∈ Icc t₀ t_f, ∀ x₁ x₂,
      weightedNorm p M (f τ x₁ (u τ) - f τ x₂ (u τ)) ≤ LxM * weightedNorm p M (x₁ - x₂))
    (hfxT_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f)
    (hcap : ∀ τ ∈ Icc t₀ t, weightedNorm p M (xTilde τ - measuredState x θ τ) ≤ Δ) :
    weightedNorm p M (xTilde t - measuredState x θ t) ≤
      weightedNorm p M (fun i ↦ ∫ τ in t₀..t, |absLocalError f xTilde u τ i|) +
      diagRootInducedNorm p M * (2 * thetaHat + (t - t₀) * vHat) +
      (t - t₀) * LxM * (Δ + diagRootInducedNorm p M * thetaHat) := by
  have hp_pos := zero_lt_one.trans_le hp
  have hsub_Icc : Icc t₀ t ⊆ Icc t₀ t_f := Icc_subset_Icc_right ht.2
  have hint_le :=
    predictionError_weightedNorm_le_integral mesh hp hM hx hxT hv hf_lip hfxT_int hfx_int ht
  have hinit_le := weightedNorm_init_le hp_pos hM mesh.left_le_right hx₀ hθ
  have htri_t := measuredPredictionError_weightedNorm_le_add hp hM x xTilde hθ ht
  have herr_int : IntervalIntegrable (fun τ ↦ weightedNorm p M (xTilde τ - x τ)) volume t₀ t :=
    ((continuous_weightedNorm hp M).comp_continuousOn
      ((hxT.continuousOn.sub hx.1).mono hsub_Icc)).intervalIntegrable_of_Icc ht.1
  have hint_cap := intervalIntegral.integral_mono_on ht.1 herr_int
    (intervalIntegrable_const (c := Δ + diagRootInducedNorm p M * thetaHat)) fun τ hτ ↦ by
    rw [(by rw [measuredState_apply]; abel :
      xTilde τ - x τ = (xTilde τ - measuredState x θ τ) + θ τ)]
    exact (weightedNorm_add_le hp hM _ _).trans (add_le_add (hcap τ hτ)
      ((weightedNorm_le_diagRootInducedNorm_mul hp_pos hM (θ τ)).trans
        (mul_le_mul_of_nonneg_left (hθ τ (hsub_Icc hτ)) (diagRootInducedNorm_nonneg p hM))))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_cap
  have hmul_cap := (mul_le_mul_of_nonneg_left hint_cap hLxM).trans_eq (by ring :
    LxM * ((t - t₀) * (Δ + diagRootInducedNorm p M * thetaHat)) =
      (t - t₀) * LxM * (Δ + diagRootInducedNorm p M * thetaHat))
  linarith

/-- Concrete non-vacuity witness showing that all trajectory, mesh, piecewise-polynomial,
collocation, Lipschitz, bounded-signal, and Bolza-optimality predicates are jointly satisfied
on the nontrivial autonomous exponential system `ẋ = -x + u` over `[0, 1]`. -/
theorem witness_etNmpc_preliminaries :
    ∃ (mesh : Mesh 1 0 1) (f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (x xTilde θ : ℝ → (Fin 1 → ℝ)) (u : ℝ → (Fin 1 → ℝ)) (v : ℝ → (Fin 1 → ℝ)),
      IsPlantTrajectory f x u v 0 1 ∅ ∧ IsPiecewisePolyOnMesh mesh 1 xTilde ∧
      IsCollocatedOn mesh (fun _ ↦ {0}) f xTilde u ∧ IsBoundedSignal 2 0 v 0 1 ∧
      IsBoundedSignal 2 0 θ 0 1 ∧ IsStateLipschitz 2 1 f 0 1 ∧ xTilde 0 = measuredState x θ 0 ∧
      IsBolzaOptimal (fun _ _ ↦ 0) (fun _ u _ ↦ (u 0) ^ 2) f
        (fun _ _ _ ↦ ![0]) (fun _ _ ↦ ![0]) 0 1 ![1] x u := by
  let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
  let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x u ↦ ![-x 0 + u 0]
  let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![Real.exp (-t)]
  let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![1 - t]
  let z : ℝ → (Fin 1 → ℝ) := fun _ ↦ ![0]
  have hx_cont : ContinuousOn x (Icc 0 1) := continuousOn_pi.mpr
    (Fin.forall_fin_one.mpr (Real.continuous_exp.comp continuous_neg).continuousOn)
  have hx_deriv : ∀ t : ℝ, ∀ i : Fin 1, HasDerivAt (fun s ↦ x s i) (f t (x t) (z t) i + z t i) t :=
    fun t ↦ Fin.forall_fin_one.mpr (by simpa [f, x, z] using (hasDerivAt_id t).neg.exp)
  have hx_int : ∀ i : Fin 1, IntervalIntegrable (fun t ↦ deriv (fun s ↦ x s i) t) volume 0 1 :=
    Fin.forall_fin_one.mpr (by
      rw [(funext fun t ↦ by simpa [x] using (hasDerivAt_id t).neg.exp.deriv :
        (fun t ↦ deriv (fun s ↦ x s 0) t) = fun t ↦ -Real.exp (-t))]
      exact (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 1)
  refine ⟨mesh, f, x, xTilde, z, z, z, ⟨hx_cont, fun t _ ↦ hx_deriv t, hx_int⟩,
    fun _ ↦ Fin.forall_fin_one.mpr ⟨Polynomial.C 1 - Polynomial.X,
      (Polynomial.natDegree_sub_le _ _).trans (by simp), fun t _ ↦ by simp [xTilde]⟩,
    ⟨Fin.forall_fin_one.mpr fun t ht ↦ by
      simp only [Finset.mem_singleton] at ht; subst ht
      have h0 : mesh.leftNode 0 = 0 := mesh.left_eq
      have hle := mesh.leftNode_le_rightNode 0; rw [h0] at hle; exact ⟨h0.le, hle⟩,
    fun _ t ht ↦ Fin.forall_fin_one.mpr (by
      simp only [Finset.mem_singleton] at ht; subst ht
      have hd : deriv (fun s : ℝ ↦ 1 - s) 0 = -1 :=
        ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).deriv.trans (by norm_num)
      simp [xTilde, f, z, hd])⟩,
    fun t _ ↦ by simp [lpVecNorm, weightedLpNorm_def, z],
    fun t _ ↦ by simp [lpVecNorm, weightedLpNorm_def, z],
    fun t _ x₁ x₂ u ↦ by
      have h : f t x₁ u - f t x₂ u = -(x₁ - x₂) := by
        ext i; obtain rfl := Fin.eq_zero i; simp [f]; ring
      rw [h, lpVecNorm_neg, one_mul],
    by ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, measuredState, x, z],
    ⟨⟨hx_cont, Filter.Eventually.of_forall fun t _ ↦ by simpa [z] using hx_deriv t,
      Filter.Eventually.of_forall fun _ _ ↦ Fin.forall_fin_one.mpr le_rfl,
      by ext i; obtain rfl := Fin.eq_zero i; rfl, by ext i; obtain rfl := Fin.eq_zero i; simp [x],
      (intervalIntegrable_const (c := (0 : ℝ) ^ 2) :
        IntervalIntegrable (fun t ↦ (z t 0) ^ 2) volume 0 1)⟩, fun xHat uHat _ ↦ by
        simp only [bolzaObjective_apply, z, Matrix.cons_val_zero, zero_pow (by norm_num : 2 ≠ 0),
          intervalIntegral.integral_zero, add_zero, zero_add]
        exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _⟩⟩

end PredictionErrorBounds

end Papers.arxiv_2105_13799
