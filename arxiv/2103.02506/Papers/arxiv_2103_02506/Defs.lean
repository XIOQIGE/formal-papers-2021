module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Michael Lingzhi Li,
   "Stochastic Cutting Planes for Data-Driven Optimization", arXiv:2103.02506,
   https://arxiv.org/abs/2103.02506. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Definitions for Stochastic Cutting Planes in Data-Driven Optimization

Formalizes the data-driven mixed-integer nonlinear optimization (MINLO) framework, Assumptions 1–3,
the NLP subproblem, cutting-plane linearizations, and Algorithms 1–2 from
`Stochastic_Cutting_Planes.tex` (`arXiv:2103.02506`).

## Main declarations

* `Papers.«arxiv-2103.02506».toRealVec`, `joinVec`, `joinState`:
  embeddings into `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2103.02506».DataDrivenMINLO`: data-driven MINLO instance `(Z, Θ, f, g, n)`.
* `Papers.«arxiv-2103.02506».AssConvexity`, `AssCompact`, `AssRandom`, `AssRandomRepaired`:
  Assumptions 1–3 (using `ProbabilityTheory.uniformSubsetMeasure`, including the repaired
  `log (2 / ε)` concentration assumption).
* `Papers.«arxiv-2103.02506».objCut`, `conCut`, `IsMasterFeasible`, `IsMasterOpt`, `IsNLPOpt`:
  outer-approximation master MILO and NLP subproblem specifications.
* `Papers.«arxiv-2103.02506».IsStochasticCuttingPlaneExec`, `etaStar`: execution trace for
  Algorithm 2 (`alg:cutting_plane_sto`) and optimal cutting-plane envelope value `η*`.

## Source correspondence

* `Stochastic_Cutting_Planes.tex`, Section 2 (`\label{sec:probformulation}`):
  problem `\eqref{eq:obj_func}`, `\label{ass:convexity}`, `\label{ass:compact}`,
  `\label{ass:random}`.
* `Stochastic_Cutting_Planes.tex`, Section 3 (`\label{sec:theory}`):
  `\NLP`, `\label{alg:cutting_plane_full}`, `\label{alg:cutting_plane_sto}`, and Appendix B `η*`.

## Formalization notes

* Assumption 3 (`\label{ass:random}`) uses `log (1 / ε)` instead of `log (2 / ε)`, which fails as
  `ε → 1⁻` for any non-constant estimator (`AssRandomRepaired` supplies the `log (2 / ε)` repair).
* Algorithm 2 (`\label{alg:cutting_plane_sto}`) omits feasibility cuts for infeasible NLP
  subproblems and does not enforce `lb ≤ f`.
-/

public section

namespace Papers.arxiv_2103_02506

open Finset MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace

/-! ### Coordinate Embeddings into `EuclideanSpace` -/

section Coordinates

/-- Embed an integer vector `z : Fin p₁ → ℤ` into `EuclideanSpace ℝ (Fin p₁)`. -/
noncomputable def toRealVec {p₁ : ℕ} (z : Fin p₁ → ℤ) : EuclideanSpace ℝ (Fin p₁) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

/-- Definitional unfolding of `toRealVec`. -/
lemma toRealVec_def {p₁ : ℕ} (z : Fin p₁ → ℤ) :
    toRealVec z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by rfl

@[simp, grind =]
lemma toRealVec_apply {p₁ : ℕ} (z : Fin p₁ → ℤ) (i : Fin p₁) :
    toRealVec z i = (z i : ℝ) := by rfl

/-- Concatenate `u : EuclideanSpace ℝ (Fin p₁)` and `v : EuclideanSpace ℝ (Fin p₂)` into
`EuclideanSpace ℝ (Fin (p₁ + p₂))`. -/
noncomputable def joinVec {p₁ p₂ : ℕ} (u : EuclideanSpace ℝ (Fin p₁))
    (v : EuclideanSpace ℝ (Fin p₂)) : EuclideanSpace ℝ (Fin (p₁ + p₂)) :=
  WithLp.toLp 2 (Fin.addCases u v)

/-- Definitional unfolding of `joinVec`. -/
lemma joinVec_def {p₁ p₂ : ℕ} (u : EuclideanSpace ℝ (Fin p₁)) (v : EuclideanSpace ℝ (Fin p₂)) :
    joinVec u v = WithLp.toLp 2 (Fin.addCases u v) := by rfl

@[simp, grind =]
lemma joinVec_castAdd {p₁ p₂ : ℕ} (u : EuclideanSpace ℝ (Fin p₁))
    (v : EuclideanSpace ℝ (Fin p₂)) (i : Fin p₁) :
    joinVec u v (Fin.castAdd p₂ i) = u i := by
  simp [joinVec_def]

@[simp, grind =]
lemma joinVec_natAdd {p₁ p₂ : ℕ} (u : EuclideanSpace ℝ (Fin p₁))
    (v : EuclideanSpace ℝ (Fin p₂)) (j : Fin p₂) :
    joinVec u v (Fin.natAdd p₁ j) = v j := by
  simp [joinVec_def]

/-- Combined embedding `(z, θ) ↦ joinVec (toRealVec z) θ` into
`EuclideanSpace ℝ (Fin (p₁ + p₂))`. -/
noncomputable def joinState {p₁ p₂ : ℕ} (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    EuclideanSpace ℝ (Fin (p₁ + p₂)) :=
  joinVec (toRealVec z) θ

/-- Definitional unfolding of `joinState`. -/
lemma joinState_def {p₁ p₂ : ℕ} (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    joinState z θ = joinVec (toRealVec z) θ := by rfl

@[simp, grind =]
lemma joinState_castAdd {p₁ p₂ : ℕ} (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂))
    (i : Fin p₁) : joinState z θ (Fin.castAdd p₂ i) = (z i : ℝ) := by
  simp [joinState_def]

@[simp, grind =]
lemma joinState_natAdd {p₁ p₂ : ℕ} (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂))
    (j : Fin p₂) : joinState z θ (Fin.natAdd p₁ j) = θ j := by
  simp [joinState_def]

end Coordinates

/-! ### Problem Formulation and Standing Assumptions -/

section Formulation

/-- A data-driven mixed-integer nonlinear optimization problem (`\eqref{eq:obj_func}`):
minimize `f(z, θ; [N])` over `z ∈ Z ⊆ ℤ^{p₁}`, `θ ∈ Θ ⊆ ℝ^{p₂}` subject to `g j (z, θ) ≤ 0` for
`j : Fin m`, with subset objective `f S` evaluated on sample subsets `S ⊆ Fin N` of size `n`. -/
structure DataDrivenMINLO (p₁ p₂ N m : ℕ) where
  /-- Finite integer feasible domain `Z ⊆ ℤ^{p₁}`. -/
  Z : Finset (Fin p₁ → ℤ)
  /-- Continuous parameter domain `Θ ⊆ ℝ^{p₂}`. -/
  Theta : Set (EuclideanSpace ℝ (Fin p₂))
  /-- Subset-indexed objective function `(S, (z, θ)) ↦ f(z, θ; S)`. -/
  f : Finset (Fin N) → EuclideanSpace ℝ (Fin (p₁ + p₂)) → ℝ
  /-- Inequality constraint functions `(j, (z, θ)) ↦ g_j(z, θ)`. -/
  g : Fin m → EuclideanSpace ℝ (Fin (p₁ + p₂)) → ℝ
  /-- Subsample size `n`. -/
  n : ℕ

/-- Feasibility of `(z, θ)` for `P` (`z ∈ P.Z`, `θ ∈ P.Theta`, and `∀ j, P.g j (z, θ) ≤ 0`). -/
def IsFeasible {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (z : Fin p₁ → ℤ)
    (θ : EuclideanSpace ℝ (Fin p₂)) : Prop :=
  z ∈ P.Z ∧ θ ∈ P.Theta ∧ ∀ j : Fin m, P.g j (joinState z θ) ≤ 0

/-- Definitional unfolding of `IsFeasible`. -/
lemma isFeasible_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (z : Fin p₁ → ℤ)
    (θ : EuclideanSpace ℝ (Fin p₂)) :
    IsFeasible P z θ = (z ∈ P.Z ∧ θ ∈ P.Theta ∧ ∀ j : Fin m, P.g j (joinState z θ) ≤ 0) := by
  rfl

@[simp, grind =]
lemma isFeasible_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {z : Fin p₁ → ℤ}
    {θ : EuclideanSpace ℝ (Fin p₂)} :
    IsFeasible P z θ ↔ z ∈ P.Z ∧ θ ∈ P.Theta ∧ ∀ j : Fin m, P.g j (joinState z θ) ≤ 0 := by
  rfl

/-- Optimality of `(zStar, θStar)` for the full-data problem `\eqref{eq:obj_func}`. -/
def IsOptimalSolution {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (zStar : Fin p₁ → ℤ)
    (θStar : EuclideanSpace ℝ (Fin p₂)) : Prop :=
  IsFeasible P zStar θStar ∧
    ∀ z θ, IsFeasible P z θ →
      P.f Finset.univ (joinState zStar θStar) ≤ P.f Finset.univ (joinState z θ)

/-- Definitional unfolding of `IsOptimalSolution`. -/
lemma isOptimalSolution_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (zStar : Fin p₁ → ℤ)
    (θStar : EuclideanSpace ℝ (Fin p₂)) :
    IsOptimalSolution P zStar θStar = (IsFeasible P zStar θStar ∧
      ∀ z θ, IsFeasible P z θ →
        P.f Finset.univ (joinState zStar θStar) ≤ P.f Finset.univ (joinState z θ)) := by rfl

@[simp, grind =]
lemma isOptimalSolution_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {zStar : Fin p₁ → ℤ}
    {θStar : EuclideanSpace ℝ (Fin p₂)} :
    IsOptimalSolution P zStar θStar ↔ IsFeasible P zStar θStar ∧
      ∀ z θ, IsFeasible P z θ →
        P.f Finset.univ (joinState zStar θStar) ≤ P.f Finset.univ (joinState z θ) := by rfl

/-- **Assumption 1 (Convexity, `\label{ass:convexity}`)**: `f(·; [N])` and every `g_j` are
differentiable and convex on `ℝ^{p₁ + p₂}`. -/
def AssConvexity {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) : Prop :=
  Differentiable ℝ (P.f Finset.univ) ∧ ConvexOn ℝ Set.univ (P.f Finset.univ) ∧
    ∀ j : Fin m, Differentiable ℝ (P.g j) ∧ ConvexOn ℝ Set.univ (P.g j)

/-- Definitional unfolding of `AssConvexity`. -/
lemma assConvexity_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) :
    AssConvexity P = (Differentiable ℝ (P.f Finset.univ) ∧ ConvexOn ℝ Set.univ (P.f Finset.univ) ∧
      ∀ j : Fin m, Differentiable ℝ (P.g j) ∧ ConvexOn ℝ Set.univ (P.g j)) := by rfl

@[simp, grind =]
lemma assConvexity_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} :
    AssConvexity P ↔ Differentiable ℝ (P.f Finset.univ) ∧ ConvexOn ℝ Set.univ (P.f Finset.univ) ∧
      ∀ j : Fin m, Differentiable ℝ (P.g j) ∧ ConvexOn ℝ Set.univ (P.g j) := by rfl

/-- **Assumption 2 (Compactness, `\label{ass:compact}`)**: `P.Theta` is compact in `ℝ^{p₂}` (while
`P.Z : Finset` is already finite). -/
def AssCompact {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) : Prop :=
  IsCompact P.Theta

/-- Definitional unfolding of `AssCompact`. -/
lemma assCompact_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) :
    AssCompact P = IsCompact P.Theta := by rfl

@[simp, grind =]
lemma assCompact_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} :
    AssCompact P ↔ IsCompact P.Theta := by rfl

/-- **Assumption 3 (Data Concentration, literal `\label{ass:random}`)**: pointwise concentration
of `f(z, θ; S^n)` and `∇ f(z, θ; S^n)` around the full-data objective and gradient using
`log (1 / ε)`. -/
def AssRandom {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (M M' : ℝ) : Prop :=
  ∀ z ∈ P.Z, ∀ θ ∈ P.Theta, ∀ ε : ℝ, 0 < ε → ε < 1 →
    1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
      {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
        M * Real.sqrt (Real.log (1 / ε) / (P.n : ℝ))} ∧
    1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
      {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
        M' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (1 / ε) / (P.n : ℝ))}

/-- Definitional unfolding of `AssRandom`. -/
lemma assRandom_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (M M' : ℝ) :
    AssRandom P M M' = (∀ z ∈ P.Z, ∀ θ ∈ P.Theta, ∀ ε : ℝ, 0 < ε → ε < 1 →
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
          M * Real.sqrt (Real.log (1 / ε) / (P.n : ℝ))} ∧
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
          M' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (1 / ε) / (P.n : ℝ))}) := by rfl

/-- Characterization of `AssRandom`. -/
lemma assRandom_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {M M' : ℝ} :
    AssRandom P M M' ↔ (∀ z ∈ P.Z, ∀ θ ∈ P.Theta, ∀ ε : ℝ, 0 < ε → ε < 1 →
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
          M * Real.sqrt (Real.log (1 / ε) / (P.n : ℝ))} ∧
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
          M' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (1 / ε) / (P.n : ℝ))}) := by rfl

/-- **Repaired Assumption 3 (`AssRandomRepaired`)**: fixes the missing factor of `2` inside
`log (2 / ε)` so two-sided Hoeffding/Serfling concentration holds for all `ε ∈ (0, 1]`. -/
def AssRandomRepaired {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (M M' : ℝ) : Prop :=
  ∀ z ∈ P.Z, ∀ θ ∈ P.Theta, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
      {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
        M * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ))} ∧
    1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
      {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
        M' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ))}

/-- Definitional unfolding of `AssRandomRepaired`. -/
lemma assRandomRepaired_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (M M' : ℝ) :
    AssRandomRepaired P M M' = (∀ z ∈ P.Z, ∀ θ ∈ P.Theta, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
          M * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ))} ∧
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
          M' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ))}) := by rfl

/-- Characterization of `AssRandomRepaired`. -/
lemma assRandomRepaired_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {M M' : ℝ} :
    AssRandomRepaired P M M' ↔ (∀ z ∈ P.Z, ∀ θ ∈ P.Theta, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
          M * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ))} ∧
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
        {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
          M' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ))}) := by rfl

lemma AssRandom.to_assRandomRepaired {p₁ p₂ N m : ℕ}
    {P : DataDrivenMINLO p₁ p₂ N m} {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (h : AssRandom P M M') :
    AssRandomRepaired P M M' := by
  have : IsFiniteMeasure (uniformSubsetMeasure (Fin N) P.n) := by
    by_cases hn : P.n ≤ N
    · have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hn)
      infer_instance
    · rw [uniformSubsetMeasure_def]
      have hle : (Finset.univ : Finset (Fin N)).card < P.n := by simpa using Nat.lt_of_not_le hn
      rw [Finset.powersetCard_eq_empty.mpr hle, Finset.coe_empty, uniformOn_empty_meas]
      infer_instance
  rw [assRandomRepaired_iff]
  intro z hz θ hθ ε hε0 hε1
  rcases eq_or_lt_of_le hε1 with rfl | hεlt
  · simp only [sub_self, Measure.real_def]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  obtain ⟨h1, h2⟩ := h z hz θ hθ ε hε0 hεlt
  have hlog : Real.log (1 / ε) ≤ Real.log (2 / ε) :=
    Real.log_le_log (one_div_pos.mpr hε0) (div_le_div_of_nonneg_right (by norm_num) hε0.le)
  have hsq1 : Real.sqrt (Real.log (1 / ε) / (P.n : ℝ)) ≤
      Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _))
  have hsq2 : Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (1 / ε) / (P.n : ℝ)) ≤
      Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  refine ⟨h1.trans (measureReal_mono fun S hS ↦ ?_), h2.trans (measureReal_mono fun S hS ↦ ?_)⟩
  · exact le_trans hS (mul_le_mul_of_nonneg_left hsq1 hM)
  · exact le_trans hS (mul_le_mul_of_nonneg_left hsq2 hM')

end Formulation

/-! ### Cutting Planes, Subproblems, and Algorithm 2 Execution -/

section CuttingPlanes

/-- Objective tangent cutting-plane value at `(z', θ')` generated at `(z, θ)` on sample `S`. -/
noncomputable def objCut {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : Finset (Fin N))
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂))
    (z' : Fin p₁ → ℤ) (θ' : EuclideanSpace ℝ (Fin p₂)) : ℝ :=
  P.f S (joinState z θ) +
    ⟪∇ (P.f S) (joinState z θ), joinState z' θ' - joinState z θ⟫_ℝ

/-- Definitional unfolding of `objCut`. -/
lemma objCut_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : Finset (Fin N))
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂))
    (z' : Fin p₁ → ℤ) (θ' : EuclideanSpace ℝ (Fin p₂)) :
    objCut P S z θ z' θ' = P.f S (joinState z θ) +
      ⟪∇ (P.f S) (joinState z θ), joinState z' θ' - joinState z θ⟫_ℝ := by rfl

@[simp, grind =]
lemma objCut_self {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : Finset (Fin N))
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    objCut P S z θ z θ = P.f S (joinState z θ) := by
  simp [objCut_def]

/-- Constraint tangent cutting-plane value for `g j` at `(z', θ')` generated at `(z, θ)`. -/
noncomputable def conCut {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (j : Fin m)
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂))
    (z' : Fin p₁ → ℤ) (θ' : EuclideanSpace ℝ (Fin p₂)) : ℝ :=
  P.g j (joinState z θ) +
    ⟪∇ (P.g j) (joinState z θ), joinState z' θ' - joinState z θ⟫_ℝ

/-- Definitional unfolding of `conCut`. -/
lemma conCut_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (j : Fin m)
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂))
    (z' : Fin p₁ → ℤ) (θ' : EuclideanSpace ℝ (Fin p₂)) :
    conCut P j z θ z' θ' = P.g j (joinState z θ) +
      ⟪∇ (P.g j) (joinState z θ), joinState z' θ' - joinState z θ⟫_ℝ := by rfl

@[simp, grind =]
lemma conCut_self {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (j : Fin m)
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    conCut P j z θ z θ = P.g j (joinState z θ) := by
  simp [conCut_def]

/-- Feasibility of `(z', θ', η')` in the master MILO after `t` cuts `i < t` (`0`-indexed). -/
def IsMasterFeasible {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (lb : ℝ)
    (S : ℕ → Finset (Fin N)) (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂))
    (t : ℕ) (z' : Fin p₁ → ℤ) (θ' : EuclideanSpace ℝ (Fin p₂)) (η' : ℝ) : Prop :=
  z' ∈ P.Z ∧ θ' ∈ P.Theta ∧ lb ≤ η' ∧
    (∀ i < t, objCut P (S i) (zSeq i) (θSeq i) z' θ' ≤ η') ∧
    (∀ i < t, ∀ j : Fin m, conCut P j (zSeq i) (θSeq i) z' θ' ≤ 0)

/-- Definitional unfolding of `IsMasterFeasible`. -/
lemma isMasterFeasible_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (lb : ℝ)
    (S : ℕ → Finset (Fin N)) (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂))
    (t : ℕ) (z' : Fin p₁ → ℤ) (θ' : EuclideanSpace ℝ (Fin p₂)) (η' : ℝ) :
    IsMasterFeasible P lb S zSeq θSeq t z' θ' η' =
      (z' ∈ P.Z ∧ θ' ∈ P.Theta ∧ lb ≤ η' ∧
        (∀ i < t, objCut P (S i) (zSeq i) (θSeq i) z' θ' ≤ η') ∧
        (∀ i < t, ∀ j : Fin m, conCut P j (zSeq i) (θSeq i) z' θ' ≤ 0)) := by rfl

@[simp, grind =]
lemma isMasterFeasible_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {lb : ℝ}
    {S : ℕ → Finset (Fin N)} {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)}
    {t : ℕ} {z' : Fin p₁ → ℤ} {θ' : EuclideanSpace ℝ (Fin p₂)} {η' : ℝ} :
    IsMasterFeasible P lb S zSeq θSeq t z' θ' η' ↔
      z' ∈ P.Z ∧ θ' ∈ P.Theta ∧ lb ≤ η' ∧
        (∀ i < t, objCut P (S i) (zSeq i) (θSeq i) z' θ' ≤ η') ∧
        (∀ i < t, ∀ j : Fin m, conCut P j (zSeq i) (θSeq i) z' θ' ≤ 0) := by rfl

/-- Optimality of `(zNext, ηNext)` for the master MILO at step `t` (with witness `θMaster`). -/
def IsMasterOpt {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (lb : ℝ)
    (S : ℕ → Finset (Fin N)) (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂))
    (t : ℕ) (zNext : Fin p₁ → ℤ) (ηNext : ℝ) : Prop :=
  (∃ θMaster, IsMasterFeasible P lb S zSeq θSeq t zNext θMaster ηNext) ∧
    ∀ z' θ' η', IsMasterFeasible P lb S zSeq θSeq t z' θ' η' → ηNext ≤ η'

/-- Definitional unfolding of `IsMasterOpt`. -/
lemma isMasterOpt_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (lb : ℝ)
    (S : ℕ → Finset (Fin N)) (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂))
    (t : ℕ) (zNext : Fin p₁ → ℤ) (ηNext : ℝ) :
    IsMasterOpt P lb S zSeq θSeq t zNext ηNext =
      ((∃ θMaster, IsMasterFeasible P lb S zSeq θSeq t zNext θMaster ηNext) ∧
        ∀ z' θ' η', IsMasterFeasible P lb S zSeq θSeq t z' θ' η' → ηNext ≤ η') := by rfl

/-- Characterization of `IsMasterOpt`. -/
lemma isMasterOpt_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {lb : ℝ}
    {S : ℕ → Finset (Fin N)} {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)}
    {t : ℕ} {zNext : Fin p₁ → ℤ} {ηNext : ℝ} :
    IsMasterOpt P lb S zSeq θSeq t zNext ηNext ↔
      (∃ θMaster, IsMasterFeasible P lb S zSeq θSeq t zNext θMaster ηNext) ∧
        ∀ z' θ' η', IsMasterFeasible P lb S zSeq θSeq t z' θ' η' → ηNext ≤ η' := by rfl

/-- Optimality of `θ` for the NLP subproblem `\NLP(z, S)` (`min_{θ ∈ Θ, g(z,θ) ≤ 0} f(z, θ; S)`).
-/
def IsNLPOpt {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : Finset (Fin N))
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) : Prop :=
  IsFeasible P z θ ∧ ∀ θ', IsFeasible P z θ' → P.f S (joinState z θ) ≤ P.f S (joinState z θ')

/-- Definitional unfolding of `IsNLPOpt`. -/
lemma isNLPOpt_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : Finset (Fin N))
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    IsNLPOpt P S z θ = (IsFeasible P z θ ∧
      ∀ θ', IsFeasible P z θ' → P.f S (joinState z θ) ≤ P.f S (joinState z θ')) := by rfl

@[simp, grind =]
lemma isNLPOpt_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m} {S : Finset (Fin N)}
    {z : Fin p₁ → ℤ} {θ : EuclideanSpace ℝ (Fin p₂)} :
    IsNLPOpt P S z θ ↔ IsFeasible P z θ ∧
      ∀ θ', IsFeasible P z θ' → P.f S (joinState z θ) ≤ P.f S (joinState z θ') := by rfl

/-- Termination predicate at iterate `t` of Algorithm 2 (`\label{alg:cutting_plane_sto}`):
`f(z_t, θ_t; S_t) ≤ η_t` and `g_j(z_t, θ_t) ≤ 0` for all `j`. -/
def IsTerminationStep {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : ℕ → Finset (Fin N))
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) (ηSeq : ℕ → ℝ)
    (t : ℕ) : Prop :=
  P.f (S t) (joinState (zSeq t) (θSeq t)) ≤ ηSeq t ∧
    ∀ j : Fin m, P.g j (joinState (zSeq t) (θSeq t)) ≤ 0

/-- Definitional unfolding of `IsTerminationStep`. -/
lemma isTerminationStep_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : ℕ → Finset (Fin N))
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) (ηSeq : ℕ → ℝ) (t : ℕ) :
    IsTerminationStep P S zSeq θSeq ηSeq t =
      (P.f (S t) (joinState (zSeq t) (θSeq t)) ≤ ηSeq t ∧
        ∀ j : Fin m, P.g j (joinState (zSeq t) (θSeq t)) ≤ 0) := by rfl

@[simp, grind =]
lemma isTerminationStep_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m}
    {S : ℕ → Finset (Fin N)} {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)}
    {ηSeq : ℕ → ℝ} {t : ℕ} :
    IsTerminationStep P S zSeq θSeq ηSeq t ↔
      P.f (S t) (joinState (zSeq t) (θSeq t)) ≤ ηSeq t ∧
        ∀ j : Fin m, P.g j (joinState (zSeq t) (θSeq t)) ≤ 0 := by rfl

/-- Valid execution trace of Algorithm 2 (`\label{alg:cutting_plane_sto}`, `0`-indexed steps, so
paper iteration `k ≥ 1` corresponds to `t = k - 1`) driven by sample sequence `S`, starting from
`(z₀, θ₀, lb)`. -/
def IsStochasticCuttingPlaneExec {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m)
    (z₀ : Fin p₁ → ℤ) (θ₀ : EuclideanSpace ℝ (Fin p₂)) (lb : ℝ)
    (S : ℕ → Finset (Fin N)) (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂))
    (ηSeq : ℕ → ℝ) : Prop :=
  zSeq 0 = z₀ ∧ θSeq 0 = θ₀ ∧ ηSeq 0 = lb ∧
    ∀ t : ℕ, (∀ s ≤ t, ¬ IsTerminationStep P S zSeq θSeq ηSeq s) →
      IsMasterOpt P lb S zSeq θSeq (t + 1) (zSeq (t + 1)) (ηSeq (t + 1)) ∧
      IsNLPOpt P (S (t + 1)) (zSeq (t + 1)) (θSeq (t + 1))

/-- Definitional unfolding of `IsStochasticCuttingPlaneExec`. -/
lemma isStochasticCuttingPlaneExec_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m)
    (z₀ : Fin p₁ → ℤ) (θ₀ : EuclideanSpace ℝ (Fin p₂)) (lb : ℝ)
    (S : ℕ → Finset (Fin N)) (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂))
    (ηSeq : ℕ → ℝ) :
    IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq =
      (zSeq 0 = z₀ ∧ θSeq 0 = θ₀ ∧ ηSeq 0 = lb ∧
        ∀ t : ℕ, (∀ s ≤ t, ¬ IsTerminationStep P S zSeq θSeq ηSeq s) →
          IsMasterOpt P lb S zSeq θSeq (t + 1) (zSeq (t + 1)) (ηSeq (t + 1)) ∧
          IsNLPOpt P (S (t + 1)) (zSeq (t + 1)) (θSeq (t + 1))) := by rfl

/-- Characterization of `IsStochasticCuttingPlaneExec`. -/
lemma isStochasticCuttingPlaneExec_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m}
    {z₀ : Fin p₁ → ℤ} {θ₀ : EuclideanSpace ℝ (Fin p₂)} {lb : ℝ}
    {S : ℕ → Finset (Fin N)} {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)}
    {ηSeq : ℕ → ℝ} :
    IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq ↔
      zSeq 0 = z₀ ∧ θSeq 0 = θ₀ ∧ ηSeq 0 = lb ∧
        ∀ t : ℕ, (∀ s ≤ t, ¬ IsTerminationStep P S zSeq θSeq ηSeq s) →
          IsMasterOpt P lb S zSeq θSeq (t + 1) (zSeq (t + 1)) (ηSeq (t + 1)) ∧
          IsNLPOpt P (S (t + 1)) (zSeq (t + 1)) (θSeq (t + 1)) := by rfl

/-- Deterministic cutting-plane execution (`\label{alg:cutting_plane_full}`): specialization of
`IsStochasticCuttingPlaneExec` to `S = fun _ ↦ Finset.univ`. -/
def IsFullCuttingPlaneExec {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m)
    (z₀ : Fin p₁ → ℤ) (θ₀ : EuclideanSpace ℝ (Fin p₂)) (lb : ℝ)
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) (ηSeq : ℕ → ℝ) : Prop :=
  IsStochasticCuttingPlaneExec P z₀ θ₀ lb (fun _ ↦ Finset.univ) zSeq θSeq ηSeq

/-- Definitional unfolding of `IsFullCuttingPlaneExec`. -/
lemma isFullCuttingPlaneExec_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m)
    (z₀ : Fin p₁ → ℤ) (θ₀ : EuclideanSpace ℝ (Fin p₂)) (lb : ℝ)
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) (ηSeq : ℕ → ℝ) :
    IsFullCuttingPlaneExec P z₀ θ₀ lb zSeq θSeq ηSeq =
      IsStochasticCuttingPlaneExec P z₀ θ₀ lb (fun _ ↦ Finset.univ) zSeq θSeq ηSeq := by rfl

/-- Characterization of `IsFullCuttingPlaneExec`. -/
lemma isFullCuttingPlaneExec_iff {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m}
    {z₀ : Fin p₁ → ℤ} {θ₀ : EuclideanSpace ℝ (Fin p₂)} {lb : ℝ}
    {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)} {ηSeq : ℕ → ℝ} :
    IsFullCuttingPlaneExec P z₀ θ₀ lb zSeq θSeq ηSeq ↔
      IsStochasticCuttingPlaneExec P z₀ θ₀ lb (fun _ ↦ Finset.univ) zSeq θSeq ηSeq := by rfl

/-- Optimal cutting-plane objective value `η*` (`\max_{i \in [K]} cut_i(z, θ)`, Appendix B) across
the `K` cuts `i < K` (requiring `0 < K` for `Finset.sup'` nonemptiness). -/
noncomputable def etaStar {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : ℕ → Finset (Fin N))
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) (K : ℕ) (hK : 0 < K)
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) : ℝ :=
  (Finset.range K).sup' (Finset.nonempty_range_iff.mpr hK.ne')
    (fun i ↦ objCut P (S i) (zSeq i) (θSeq i) z θ)

/-- Definitional unfolding of `etaStar`. -/
lemma etaStar_def {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : ℕ → Finset (Fin N))
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) (K : ℕ) (hK : 0 < K)
    (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    etaStar P S zSeq θSeq K hK z θ =
      (Finset.range K).sup' (Finset.nonempty_range_iff.mpr hK.ne')
        (fun i ↦ objCut P (S i) (zSeq i) (θSeq i) z θ) := by rfl

lemma objCut_le_etaStar {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : ℕ → Finset (Fin N))
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) {K : ℕ} (hK : 0 < K)
    {i : ℕ} (hi : i < K) (z : Fin p₁ → ℤ) (θ : EuclideanSpace ℝ (Fin p₂)) :
    objCut P (S i) (zSeq i) (θSeq i) z θ ≤ etaStar P S zSeq θSeq K hK z θ := by
  rw [etaStar_def]
  exact Finset.le_sup' (fun j ↦ objCut P (S j) (zSeq j) (θSeq j) z θ) (Finset.mem_range.mpr hi)

lemma etaStar_le_of_forall {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m) (S : ℕ → Finset (Fin N))
    (zSeq : ℕ → Fin p₁ → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)) {K : ℕ} (hK : 0 < K)
    {z : Fin p₁ → ℤ} {θ : EuclideanSpace ℝ (Fin p₂)} {η : ℝ}
    (h : ∀ i < K, objCut P (S i) (zSeq i) (θSeq i) z θ ≤ η) :
    etaStar P S zSeq θSeq K hK z θ ≤ η := by
  rw [etaStar_def]
  exact Finset.sup'_le _ _ fun i hi ↦ h i (Finset.mem_range.mp hi)

end CuttingPlanes

end Papers.arxiv_2103_02506
