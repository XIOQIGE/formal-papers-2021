module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Phase One Convergence Analysis and Modified PASA for NPASA

Convergence theory for the augmented Lagrangian global step and the modified Polyhedral Active Set
Algorithm (PASA) analyzed by Diffenderfer and Hager (`arXiv:2107.07479v1`), proved under standard
Lean axioms:

$$\min_{x \in \Omega} \mathcal{L}_q(x, \bar{\lambda}) = f(x) + \langle \bar{\lambda}, h(x) \rangle
  + q \|h(x)\|^2, \qquad \Omega := \{x \in \mathbb{R}^n : r(x) = A x - b \le 0\}.$$

## Main declarations

- **Hilbert gradient projection & Hager–Zhang inequalities**: `hilbertGradProj`,
  `inner_hilbertGradProj_nonneg`, `norm_hilbertGradProj_sub_mono`,
  `norm_hilbertGradProj_sub_div_anti`, `norm_hilbertGradProj_sub_sq_le`, and specialized
  augmented-Lagrangian projections `NLProblem.pasaProj`, `NLProblem.pasaProj_mem_omega`,
  `NLProblem.inner_pasaProj_nonneg`, `NLProblem.norm_pasaProj_sub_mono`,
  `NLProblem.norm_pasaProj_sub_div_anti`, `NLProblem.norm_pasaProj_sub_sq_le`.
- **Polyhedral projection KKT multipliers & multiplier-error identities**:
  `NLProblem.pasaMultiplier`, `NLProblem.pasaMultiplier_stationarity`,
  `NLProblem.pasaMultiplier_nonneg`, `NLProblem.pasaMultiplier_compl_slackness`,
  `NLProblem.errorMult0_pasaMultiplier_div_eq`, `NLProblem.errorMult0_pasaMultiplier_one_eq`,
  `NLProblem.norm_pasaProj_sub_sq_le_errorMult0`,
  `NLProblem.errorMult0_le_norm_grad_mul_norm_pasaProj_sub`,
  `NLProblem.neg_inner_grad_pasaProj_sub_mono`, `NLProblem.errorMult0_pasaMultiplier_div_anti`.
- **Safeguarded augmented Lagrangian global convergence**:
  `NLProblem.exists_augLag_dual_bound_and_h_le`,
  `NLProblem.tendsto_error0_error1_of_augLag_seq`,
  `NLProblem.tendsto_error0_error1_of_augLag_subseq`,
  `NLProblem.exists_subseq_error0_error1_eq_zero_of_isCompact`.

## Source correspondence

- `\label{section:npasa-phase-one}`, `\label{subsec:gs-conv-analysis}`, `\label{prob:aug-lag-mod}`,
  `\label{prob:pasa-error}`, `\label{prob:pasa-error.1}`–`\label{prob:pasa-error.4}`:
  `NLProblem.pasaProj`, `NLProblem.pasaMultiplier`, and KKT stationarity / complementarity APIs.
- `\label{lem:Em0-Epasa-comparison}`, `\label{eq:aug-lag-mod.4}`, `\label{eq:aug-lag-mod.5}`:
  `NLProblem.errorMult0_pasaMultiplier_div_eq`, `NLProblem.norm_pasaProj_sub_sq_le_errorMult0`,
  `NLProblem.errorMult0_le_norm_grad_mul_norm_pasaProj_sub`.
- `\label{thm:pasa-aug-lag-global-conv}`, `\label{eq:phase-one-convergence.3}`:
  `NLProblem.exists_augLag_dual_bound_and_h_le`,
  `NLProblem.tendsto_error0_error1_of_augLag_seq`,
  `NLProblem.tendsto_error0_error1_of_augLag_subseq`.
- `\label{subsec:gs-mod-pasa}`, `\label{thm:aug-lag-mult-error}`,
  `\label{thm:aug-lag-mult-error.1}`, `\label{thm:aug-lag-mult-error.2}`:
  `NLProblem.neg_inner_grad_pasaProj_sub_mono`, `NLProblem.errorMult0_pasaMultiplier_div_anti`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Hilbert Gradient Projection and Hager–Zhang Inequalities -/

section HilbertGradProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric projection of the forward gradient step `x - α • g` onto a nonempty complete convex set
`K`. -/
def hilbertGradProj (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (x g : E) (α : ℝ) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv (x - α • g)

theorem hilbertGradProj_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x g : E) (α : ℝ) :
    hilbertGradProj K hne hcomp hconv x g α =
      GameTheory.hilbertProjection K hne hcomp hconv (x - α • g) := rfl

/-- Every projected gradient point `hilbertGradProj K hne hcomp hconv x g α` belongs to `K`. -/
theorem hilbertGradProj_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x g : E) (α : ℝ) :
    hilbertGradProj K hne hcomp hconv x g α ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv (x - α • g)

/-- At step size `α = 0`, `hilbertGradProj` fixes every point `x ∈ K`. -/
@[simp] theorem hilbertGradProj_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {x : E} (hx : x ∈ K) (g : E) :
    hilbertGradProj K hne hcomp hconv x g 0 = x := by
  simpa [hilbertGradProj_def] using GameTheory.hilbertProjection_eq_self hne hcomp hconv hx

/-- Variational characterization (property P1) of the projected gradient step: for every `y ∈ K`,
`0 ≤ ⟪y(x, α) - (x - α • g), y - y(x, α)⟫_ℝ`. -/
theorem inner_hilbertGradProj_nonneg {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x g : E) (α : ℝ) {y : E} (hy : y ∈ K) :
    0 ≤ ⟪hilbertGradProj K hne hcomp hconv x g α - (x - α • g),
      y - hilbertGradProj K hne hcomp hconv x g α⟫_ℝ := by
  have h := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - α • g) hy
  rw [← hilbertGradProj_def] at h
  have hneg : hilbertGradProj K hne hcomp hconv x g α - (x - α • g) =
      -((x - α • g) - hilbertGradProj K hne hcomp hconv x g α) := by abel
  rw [hneg, inner_neg_left, Left.nonneg_neg_iff]
  exact h

private lemma hilbertGradProj_norm_factor_nonpos {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x g : E) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) :
    let dα := hilbertGradProj K hne hcomp hconv x g α - x
    let dβ := hilbertGradProj K hne hcomp hconv x g β - x
    (‖dβ‖ - ‖dα‖) * (α * ‖dβ‖ - β * ‖dα‖) ≤ 0 := by
  intro dα dβ
  have hβ : 0 < β := hα.trans_le hαβ
  set yα := hilbertGradProj K hne hcomp hconv x g α
  set yβ := hilbertGradProj K hne hcomp hconv x g β
  have h1 : 0 ≤ ⟪dα + α • g, dβ - dα⟫_ℝ := by
    have hp := inner_hilbertGradProj_nonneg hne hcomp hconv x g α
      (hilbertGradProj_mem K hne hcomp hconv x g β)
    have h1' : yα - (x - α • g) = dα + α • g := by dsimp only [dα, yα]; abel
    have h2' : yβ - yα = dβ - dα := by dsimp only [dα, dβ, yα, yβ]; abel
    change 0 ≤ ⟪yα - (x - α • g), yβ - yα⟫_ℝ at hp
    rwa [h1', h2'] at hp
  have h2 : 0 ≤ ⟪dβ + β • g, dα - dβ⟫_ℝ := by
    have hp := inner_hilbertGradProj_nonneg hne hcomp hconv x g β
      (hilbertGradProj_mem K hne hcomp hconv x g α)
    have h1' : yβ - (x - β • g) = dβ + β • g := by dsimp only [dβ, yβ]; abel
    have h2' : yα - yβ = dα - dβ := by dsimp only [dα, dβ, yα, yβ]; abel
    change 0 ≤ ⟪yβ - (x - β • g), yα - yβ⟫_ℝ at hp
    rwa [h1', h2'] at hp
  have hinner_split1 : ⟪dα + α • g, dβ - dα⟫_ℝ =
      ⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2 + α * (⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ) := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_right dα dβ dα,
      inner_sub_right g dβ dα, real_inner_self_eq_norm_sq, mul_sub]
  have hinner_split2 : ⟪dβ + β • g, dα - dβ⟫_ℝ =
      ⟪dα, dβ⟫_ℝ - ‖dβ‖ ^ 2 + β * (⟪g, dα⟫_ℝ - ⟪g, dβ⟫_ℝ) := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_right dβ dα dβ,
      inner_sub_right g dα dβ, real_inner_self_eq_norm_sq, real_inner_comm dβ dα, mul_sub]
  have h1' : 0 ≤ ⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2 + α * (⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ) := by
    change 0 ≤ ⟪dα + α • g, dβ - dα⟫_ℝ at h1
    rwa [hinner_split1] at h1
  have h2' : 0 ≤ ⟪dα, dβ⟫_ℝ - ‖dβ‖ ^ 2 + β * (⟪g, dα⟫_ℝ - ⟪g, dβ⟫_ℝ) := by
    change 0 ≤ ⟪dβ + β • g, dα - dβ⟫_ℝ at h2
    rwa [hinner_split2] at h2
  have hcs : ⟪dα, dβ⟫_ℝ ≤ ‖dα‖ * ‖dβ‖ := real_inner_le_norm dα dβ
  have hm1 := mul_nonneg hβ.le h1'
  have hm2 := mul_nonneg hα.le h2'
  have hcomb : 0 ≤ (α + β) * ⟪dα, dβ⟫_ℝ - β * ‖dα‖ ^ 2 - α * ‖dβ‖ ^ 2 := by nlinarith
  have hub : (α + β) * ⟪dα, dβ⟫_ℝ ≤ (α + β) * (‖dα‖ * ‖dβ‖) :=
    mul_le_mul_of_nonneg_left hcs (by linarith)
  nlinarith

/-- Step-norm monotonicity (property P4): for `0 < α ≤ β`,
`‖y(x, α) - x‖ ≤ ‖y(x, β) - x‖`. -/
theorem norm_hilbertGradProj_sub_mono {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x g : E) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ‖hilbertGradProj K hne hcomp hconv x g α - x‖ ≤
      ‖hilbertGradProj K hne hcomp hconv x g β - x‖ := by
  have hfac := hilbertGradProj_norm_factor_nonpos hne hcomp hconv x g hα hαβ
  set A := ‖hilbertGradProj K hne hcomp hconv x g α - x‖
  set B := ‖hilbertGradProj K hne hcomp hconv x g β - x‖
  have hB : 0 ≤ B := norm_nonneg _
  by_contra hlt
  push Not at hlt
  have hneg1 : B - A < 0 := by linarith
  have hneg2 : α * B - β * A < 0 := by nlinarith
  nlinarith [mul_pos_of_neg_of_neg hneg1 hneg2]

/-- Divided step-norm antitonicity (property P5): for `0 < α ≤ β`,
`‖y(x, β) - x‖ / β ≤ ‖y(x, α) - x‖ / α`. -/
theorem norm_hilbertGradProj_sub_div_anti {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x g : E) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ‖hilbertGradProj K hne hcomp hconv x g β - x‖ / β ≤
      ‖hilbertGradProj K hne hcomp hconv x g α - x‖ / α := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hfac := hilbertGradProj_norm_factor_nonpos hne hcomp hconv x g hα hαβ
  set A := ‖hilbertGradProj K hne hcomp hconv x g α - x‖
  set B := ‖hilbertGradProj K hne hcomp hconv x g β - x‖
  have hA : 0 ≤ A := norm_nonneg _
  rw [div_le_div_iff₀ hβ hα]
  by_contra hlt
  push Not at hlt
  have hpos1 : 0 < B - A := by nlinarith
  have hpos2 : 0 < α * B - β * A := by linarith
  nlinarith [mul_pos hpos1 hpos2]

/-- Sufficient directional descent (property P6): for `x ∈ K`,
`‖y(x, α) - x‖ ^ 2 ≤ -α * ⟪g, y(x, α) - x⟫_ℝ`. -/
theorem norm_hilbertGradProj_sub_sq_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {x : E} (hx : x ∈ K) (g : E) (α : ℝ) :
    ‖hilbertGradProj K hne hcomp hconv x g α - x‖ ^ 2 ≤
      -α * ⟪g, hilbertGradProj K hne hcomp hconv x g α - x⟫_ℝ := by
  have hp := inner_hilbertGradProj_nonneg hne hcomp hconv x g α hx
  set d := hilbertGradProj K hne hcomp hconv x g α - x
  have h1 : hilbertGradProj K hne hcomp hconv x g α - (x - α • g) = d + α • g := by
    dsimp only [d]; abel
  have h2 : x - hilbertGradProj K hne hcomp hconv x g α = -d := by dsimp only [d]; abel
  rw [h1, h2, inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq,
    real_inner_smul_left] at hp
  linarith

/-- Divided form of property P6: for `x ∈ K` and `0 < α`,
`‖y(x, α) - x‖ ^ 2 / α ≤ -⟪g, y(x, α) - x⟫_ℝ`. -/
theorem norm_hilbertGradProj_sub_sq_div_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {x : E} (hx : x ∈ K) (g : E) {α : ℝ} (hα : 0 < α) :
    ‖hilbertGradProj K hne hcomp hconv x g α - x‖ ^ 2 / α ≤
      -⟪g, hilbertGradProj K hne hcomp hconv x g α - x⟫_ℝ := by
  rw [div_le_iff₀ hα]
  linarith [norm_hilbertGradProj_sub_sq_le hne hcomp hconv hx g α]

/-- Directional-product monotonicity along projected gradient steps: for `0 < α ≤ β`,
`-⟪g, y(x, α) - x⟫_ℝ ≤ -⟪g, y(x, β) - x⟫_ℝ`. -/
theorem neg_inner_hilbertGradProj_sub_mono {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x g : E) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    -⟪g, hilbertGradProj K hne hcomp hconv x g α - x⟫_ℝ ≤
      -⟪g, hilbertGradProj K hne hcomp hconv x g β - x⟫_ℝ := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hmono := norm_hilbertGradProj_sub_mono hne hcomp hconv x g hα hαβ
  have hp := inner_hilbertGradProj_nonneg hne hcomp hconv x g β
    (hilbertGradProj_mem K hne hcomp hconv x g α)
  set dα := hilbertGradProj K hne hcomp hconv x g α - x
  set dβ := hilbertGradProj K hne hcomp hconv x g β - x
  have h1 : hilbertGradProj K hne hcomp hconv x g β - (x - β • g) = dβ + β • g := by
    dsimp only [dβ]; abel
  have h2 : hilbertGradProj K hne hcomp hconv x g α -
      hilbertGradProj K hne hcomp hconv x g β = dα - dβ := by
    dsimp only [dα, dβ]; abel
  have hp' : 0 ≤ ⟪dβ + β • g, dα - dβ⟫_ℝ := by
    change 0 ≤ ⟪hilbertGradProj K hne hcomp hconv x g β - (x - β • g),
      hilbertGradProj K hne hcomp hconv x g α - hilbertGradProj K hne hcomp hconv x g β⟫_ℝ at hp
    rwa [h1, h2] at hp
  have hsplit : ⟪dβ + β • g, dα - dβ⟫_ℝ =
      ⟪dβ, dα⟫_ℝ - ‖dβ‖ ^ 2 + β * (⟪g, dα⟫_ℝ - ⟪g, dβ⟫_ℝ) := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_right dβ dα dβ,
      inner_sub_right g dα dβ, real_inner_self_eq_norm_sq, mul_sub]
  rw [hsplit] at hp'
  have hcs : ⟪dβ, dα⟫_ℝ ≤ ‖dβ‖ * ‖dα‖ := real_inner_le_norm dβ dα
  have hle : ⟪dβ, dα⟫_ℝ - ‖dβ‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg dβ]
  have hmul : 0 ≤ β * ((-⟪g, dβ⟫_ℝ) - (-⟪g, dα⟫_ℝ)) := by linarith
  linarith [nonneg_of_mul_nonneg_right hmul hβ]

end HilbertGradProj

/-! ### 2. Polyhedral Gradient Projection `pasaProj`, Multiplier `pasaMultiplier`, and Bounds -/

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Projected augmented-Lagrangian gradient point `y(x, α)` on the polyhedron `P.omega`. -/
def pasaProj (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection P.omega hne P.isClosed_omega.isComplete P.convex_omega
    (x - α • ∇ (fun z ↦ P.augLagrangian q z barLam) x)

theorem pasaProj_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    P.pasaProj hne q barLam x α =
      GameTheory.hilbertProjection P.omega hne P.isClosed_omega.isComplete P.convex_omega
        (x - α • ∇ (fun z ↦ P.augLagrangian q z barLam) x) := rfl

theorem pasaProj_eq_hilbertGradProj (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    P.pasaProj hne q barLam x α =
      hilbertGradProj P.omega hne P.isClosed_omega.isComplete P.convex_omega x
        (∇ (fun z ↦ P.augLagrangian q z barLam) x) α := rfl

/-- Primal polyhedral feasibility `y(x, α) ∈ P.omega`. -/
theorem pasaProj_mem_omega (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    P.pasaProj hne q barLam x α ∈ P.omega :=
  GameTheory.hilbertProjection_mem P.omega hne P.isClosed_omega.isComplete P.convex_omega _

@[simp] theorem pasaProj_zero (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega) :
    P.pasaProj hne q barLam x 0 = x :=
  hilbertGradProj_zero hne P.isClosed_omega.isComplete P.convex_omega hx _

/-- Variational inequality (property P1) for `P.pasaProj`: for every `y ∈ P.omega`,
`0 ≤ ⟪y(x, α) - (x - α • ∇_x L_q(x, barLam)), y - y(x, α)⟫_ℝ`. -/
theorem inner_pasaProj_nonneg (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.omega) :
    0 ≤ ⟪P.pasaProj hne q barLam x α -
        (x - α • ∇ (fun z ↦ P.augLagrangian q z barLam) x),
      y - P.pasaProj hne q barLam x α⟫_ℝ :=
  inner_hilbertGradProj_nonneg hne P.isClosed_omega.isComplete P.convex_omega x _ α hy

/-- Step-norm monotonicity (property P4) for `P.pasaProj`: for `0 < α ≤ β`,
`‖y(x, α) - x‖ ≤ ‖y(x, β) - x‖`. -/
theorem norm_pasaProj_sub_mono (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) :
    ‖P.pasaProj hne q barLam x α - x‖ ≤ ‖P.pasaProj hne q barLam x β - x‖ :=
  norm_hilbertGradProj_sub_mono hne P.isClosed_omega.isComplete P.convex_omega x _ hα hαβ

/-- Divided step-norm antitonicity (property P5) for `P.pasaProj`: for `0 < α ≤ β`,
`‖y(x, β) - x‖ / β ≤ ‖y(x, α) - x‖ / α`. -/
theorem norm_pasaProj_sub_div_anti (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) :
    ‖P.pasaProj hne q barLam x β - x‖ / β ≤ ‖P.pasaProj hne q barLam x α - x‖ / α :=
  norm_hilbertGradProj_sub_div_anti hne P.isClosed_omega.isComplete P.convex_omega x _ hα hαβ

/-- Sufficient directional descent (property P6) for `P.pasaProj` at `x ∈ P.omega`. -/
theorem norm_pasaProj_sub_sq_le (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    (α : ℝ) :
    ‖P.pasaProj hne q barLam x α - x‖ ^ 2 ≤
      -α * ⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x α - x⟫_ℝ :=
  norm_hilbertGradProj_sub_sq_le hne P.isClosed_omega.isComplete P.convex_omega hx _ α

/-- Divided form of property P6 for `P.pasaProj` at `x ∈ P.omega` and `0 < α`. -/
theorem norm_pasaProj_sub_sq_div_le (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    {α : ℝ} (hα : 0 < α) :
    ‖P.pasaProj hne q barLam x α - x‖ ^ 2 / α ≤
      -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x α - x⟫_ℝ :=
  norm_hilbertGradProj_sub_sq_div_le hne P.isClosed_omega.isComplete P.convex_omega hx _ hα

private lemma hasGradientAt_half_norm_sub_sq (z₀ y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w - z₀‖ ^ 2) (y - z₀) y := by
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - z₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id y).sub_const z₀
  have hsq_comp := (hasStrictFDerivAt_norm_sq (y - z₀)).hasFDerivAt.comp y hsub
  change HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - z₀‖ ^ 2) _ y at hsq_comp
  have hhalf := hsq_comp.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hhalf using 1
  ext v
  simp only [ContinuousLinearMap.comp_id, smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring

private lemma exists_polyhedral_proj_kkt (P : NLProblem n ℓ m) (z₀ y : EuclideanSpace ℝ (Fin n))
    (hy : y ∈ P.omega) (hmin : ∀ w ∈ P.omega, ‖z₀ - y‖ ≤ ‖z₀ - w‖) :
    ∃ μ : EuclideanSpace ℝ (Fin m),
      (y - z₀) + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = 0 ∧
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * P.r y i = 0) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    Set.univ ∩ {w | ∀ i : Fin m, ⟪P.row i, w⟫_ℝ ≤ P.b i}
  have hS_eq : S = P.omega := by
    ext w
    simp only [S, Set.univ_inter, Set.mem_ofPred_eq, P.mem_omega_iff, P.r_apply_eq_inner,
      sub_nonpos]
  have hyS : y ∈ S := hS_eq ▸ hy
  have hloc : IsLocalMinOn (fun w ↦ (1 / 2 : ℝ) * ‖w - z₀‖ ^ 2) S y := by
    refine IsMinOn.isLocalMinOn fun w hw ↦ ?_
    have hle := hmin w (hS_eq ▸ hw)
    rw [norm_sub_rev z₀ y, norm_sub_rev z₀ w] at hle
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)
  obtain ⟨μf, hnonneg, hcomp, hvi, -⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      TauCeti.isConvexPolyhedron_univ P.row (fun i ↦ P.b i) hyS hloc
      (hasGradientAt_half_norm_sub_sq z₀ y)
  let μ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 μf
  refine ⟨μ, ?_, hnonneg, fun i ↦ ?_⟩
  · set v := (y - z₀) + ∑ i : Fin m, μf i • P.row i
    have htest := hvi (y - v) (Set.mem_univ _)
    have hsub : (y - v) - y = -v := by abel
    rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq] at htest
    have hv0 : v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith [sq_nonneg ‖v‖]))
    have hrew : v = (y - z₀) + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) := by
      rw [P.toLp_transpose_mulVec]
    rwa [← hrew]
  · simpa only [P.r_apply_eq_inner] using hcomp i

/-- Existence of a nonnegative KKT inequality multiplier for the polyhedral gradient-projection
subproblem defining `P.pasaProj hne q barLam x α`. -/
theorem exists_pasaMultiplier (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ∃ μ : EuclideanSpace ℝ (Fin m),
      (P.pasaProj hne q barLam x α - x) + α • ∇ (fun z ↦ P.augLagrangian q z barLam) x +
        WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = 0 ∧
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * P.r (P.pasaProj hne q barLam x α) i = 0) := by
  let z₀ := x - α • ∇ (fun z ↦ P.augLagrangian q z barLam) x
  let y := P.pasaProj hne q barLam x α
  have hmin : ∀ w ∈ P.omega, ‖z₀ - y‖ ≤ ‖z₀ - w‖ := fun w hw ↦ by
    have hiInf := GameTheory.norm_sub_hilbertProjection_eq_iInf P.omega hne
      P.isClosed_omega.isComplete P.convex_omega z₀
    have hy_eq : y = GameTheory.hilbertProjection P.omega hne
        P.isClosed_omega.isComplete P.convex_omega z₀ := rfl
    rw [hy_eq, hiInf]
    have hbdd : BddBelow (Set.range fun u : P.omega ↦ ‖z₀ - u.1‖) :=
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨w, hw⟩
  obtain ⟨μ, hstat, hnn, hcs⟩ :=
    P.exists_polyhedral_proj_kkt z₀ y (P.pasaProj_mem_omega hne q barLam x α) hmin
  refine ⟨μ, ?_, hnn, hcs⟩
  have hrew : y - z₀ = (y - x) + α • ∇ (fun z ↦ P.augLagrangian q z barLam) x := by
    dsimp only [z₀]; abel
  change (y - x) + α • ∇ (fun z ↦ P.augLagrangian q z barLam) x +
    WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = 0
  rwa [← hrew]

/-- Nonnegative KKT inequality multiplier `μ(x, α)` associated with the polyhedral projection
subproblem defining `P.pasaProj hne q barLam x α`. -/
def pasaMultiplier (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  (P.exists_pasaMultiplier hne q barLam x α).choose

theorem pasaMultiplier_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    P.pasaMultiplier hne q barLam x α =
      (P.exists_pasaMultiplier hne q barLam x α).choose := rfl

/-- First-order KKT stationarity of `P.pasaMultiplier`:
`(y(x, α) - x) + α • ∇_x L_q(x, barLam) + Aᵀ μ(x, α) = 0`. -/
theorem pasaMultiplier_stationarity (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    (P.pasaProj hne q barLam x α - x) + α • ∇ (fun z ↦ P.augLagrangian q z barLam) x +
      WithLp.toLp 2 (P.Aᵀ *ᵥ (P.pasaMultiplier hne q barLam x α).ofLp) = 0 :=
  (P.exists_pasaMultiplier hne q barLam x α).choose_spec.1

/-- Dual nonnegativity `0 ≤ μ(x, α)_i` for every inequality index `i`. -/
theorem pasaMultiplier_nonneg (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) (i : Fin m) :
    0 ≤ P.pasaMultiplier hne q barLam x α i :=
  (P.exists_pasaMultiplier hne q barLam x α).choose_spec.2.1 i

theorem isNonnegVec_pasaMultiplier (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsNonnegVec (P.pasaMultiplier hne q barLam x α) :=
  isNonnegVec_iff _ |>.2 (P.pasaMultiplier_nonneg hne q barLam x α)

/-- Complementary slackness `μ_i(x, α) * r_i(y(x, α)) = 0` at the projected point `y(x, α)`. -/
theorem pasaMultiplier_compl_slackness (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) (i : Fin m) :
    P.pasaMultiplier hne q barLam x α i * P.r (P.pasaProj hne q barLam x α) i = 0 :=
  (P.exists_pasaMultiplier hne q barLam x α).choose_spec.2.2 i

/-- For `x ∈ P.omega` and `0 ≤ α`, `(x, lam, α⁻¹ • μ(x, α))` lies in `P.domainD0`. -/
theorem pasaMultiplier_div_mem_domainD0 (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam lam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    {α : ℝ} (hα : 0 ≤ α) :
    (x, lam, α⁻¹ • P.pasaMultiplier hne q barLam x α) ∈ P.domainD0 := by
  rw [P.mem_domainD0_iff]
  exact ⟨hx, fun i ↦ mul_nonneg (inv_nonneg.2 hα) (P.pasaMultiplier_nonneg hne q barLam x α i)⟩

/-- For `x ∈ P.omega`, `(x, lam, μ(x, 1))` lies in `P.domainD0`. -/
theorem pasaMultiplier_one_mem_domainD0 (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam lam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega) :
    (x, lam, P.pasaMultiplier hne q barLam x 1) ∈ P.domainD0 := by
  simpa using P.pasaMultiplier_div_mem_domainD0 hne q barLam lam hx zero_le_one

/-- Exact closed-form representation of the multiplier error estimator `E_{m,0}` at the scaled
projection multiplier `α⁻¹ • μ(x, α)` for any `α ≠ 0`. -/
theorem errorMult0_pasaMultiplier_div_eq (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : α ≠ 0)
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.errorMult0 x (barLam + (2 * q) • P.h x) (α⁻¹ • P.pasaMultiplier hne q barLam x α) =
      -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x α - x⟫_ℝ +
        (1 / α ^ 2 - 1 / α) * ‖P.pasaProj hne q barLam x α - x‖ ^ 2 := by
  let g := ∇ (fun z ↦ P.augLagrangian q z barLam) x
  let y := P.pasaProj hne q barLam x α
  let μ := P.pasaMultiplier hne q barLam x α
  have hstat : (y - x) + α • g + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = 0 :=
    P.pasaMultiplier_stationarity hne q barLam x α
  have hAt_eq : WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = -((y - x) + α • g) :=
    eq_neg_of_add_eq_zero_right hstat
  have hAt_smul :
      WithLp.toLp 2 (P.Aᵀ *ᵥ (α⁻¹ • μ).ofLp) = α⁻¹ • WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) := by
    ext j
    simp [Matrix.mulVec_smul]
  have hgrad : P.lagrangianGradX x (barLam + (2 * q) • P.h x) (α⁻¹ • μ) = -(α⁻¹ • (y - x)) := by
    rw [P.lagrangianGradX_add_smul_h q barLam (α⁻¹ • μ) hf hh]
    change g + WithLp.toLp 2 (P.Aᵀ *ᵥ (α⁻¹ • μ).ofLp) = -(α⁻¹ • (y - x))
    rw [hAt_smul, hAt_eq, smul_neg, smul_add, inv_smul_smul₀ hα]
    abel
  have hnorm_sq : ‖P.lagrangianGradX x (barLam + (2 * q) • P.h x) (α⁻¹ • μ)‖ ^ 2 =
      (1 / α ^ 2) * ‖y - x‖ ^ 2 := by
    rw [hgrad, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, one_div]
  have hry0 : ⟪μ, P.r y⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_comm]
    exact P.pasaMultiplier_compl_slackness hne q barLam x α i
  have hrx : ⟪μ, P.r x⟫_ℝ = ‖y - x‖ ^ 2 + α * ⟪g, y - x⟫_ℝ := by
    have hdiff : ⟪μ, P.r x⟫_ℝ = ⟪P.matCLM (x - y), μ⟫_ℝ := by
      calc ⟪μ, P.r x⟫_ℝ = ⟪P.r x, μ⟫_ℝ := real_inner_comm _ _
        _ = ⟪P.r x, μ⟫_ℝ - ⟪P.r y, μ⟫_ℝ := by
            have hry0' : ⟪P.r y, μ⟫_ℝ = 0 := (real_inner_comm _ _).trans hry0
            rw [hry0', sub_zero]
        _ = ⟪P.r x - P.r y, μ⟫_ℝ := (inner_sub_left _ _ _).symm
        _ = ⟪P.matCLM (x - y), μ⟫_ℝ := by rw [P.matCLM_apply, ← P.r_sub_r]
    rw [hdiff, P.inner_matCLM, hAt_eq, show x - y = -(y - x) by abel, inner_neg_left,
      inner_neg_right, neg_neg, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      real_inner_comm (y - x) g]
  rw [P.errorMult0_def, hnorm_sq, real_inner_smul_left]
  change (1 / α ^ 2) * ‖y - x‖ ^ 2 - α⁻¹ * ⟪μ, P.r x⟫_ℝ = _
  rw [hrx]
  field_simp [hα]
  ring

/-- Unit-step closed form
`E_{m,0}(x, barLam + 2 q h(x), μ(x, 1)) = -⟪∇_x L_q(x, barLam), y(x, 1) - x⟫`. -/
theorem errorMult0_pasaMultiplier_one_eq (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) =
      -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x 1 - x⟫_ℝ := by
  simpa using P.errorMult0_pasaMultiplier_div_eq hne q barLam one_ne_zero hf hh

/-- Scaled lower bound `‖y(x, α) - x‖ ^ 2 / α ^ 2 ≤ E_{m,0}(x, barLam + 2 q h(x), α⁻¹ • μ(x, α))`
for `x ∈ P.omega` and `0 < α`. -/
theorem norm_pasaProj_sub_sq_div_le_errorMult0 (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    {α : ℝ} (hα : 0 < α) (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    ‖P.pasaProj hne q barLam x α - x‖ ^ 2 / α ^ 2 ≤
      P.errorMult0 x (barLam + (2 * q) • P.h x) (α⁻¹ • P.pasaMultiplier hne q barLam x α) := by
  rw [P.errorMult0_pasaMultiplier_div_eq hne q barLam hα.ne' hf hh]
  have hp6 := P.norm_pasaProj_sub_sq_div_le hne q barLam hx hα
  have hrew : ‖P.pasaProj hne q barLam x α - x‖ ^ 2 / α +
      (1 / α ^ 2 - 1 / α) * ‖P.pasaProj hne q barLam x α - x‖ ^ 2 =
      ‖P.pasaProj hne q barLam x α - x‖ ^ 2 / α ^ 2 := by
    field_simp [hα.ne']
    ring
  linarith

/-- Unit-step lower bound `‖y(x, 1) - x‖ ^ 2 ≤ E_{m,0}(x, barLam + 2 q h(x), μ(x, 1))` for
`x ∈ P.omega`. -/
theorem norm_pasaProj_sub_sq_le_errorMult0 (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    ‖P.pasaProj hne q barLam x 1 - x‖ ^ 2 ≤
      P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) := by
  simpa using P.norm_pasaProj_sub_sq_div_le_errorMult0 hne q barLam hx one_pos hf hh

/-- Unit-step Cauchy–Schwarz upper bound
`E_{m,0}(x, barLam + 2 q h(x), μ(x, 1)) ≤ ‖∇_x L_q(x, barLam)‖ * ‖y(x, 1) - x‖`. -/
theorem errorMult0_le_norm_grad_mul_norm_pasaProj_sub (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ))
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ P.f x)
    (hh : DifferentiableAt ℝ P.h x) :
    P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) ≤
      ‖∇ (fun z ↦ P.augLagrangian q z barLam) x‖ * ‖P.pasaProj hne q barLam x 1 - x‖ := by
  rw [P.errorMult0_pasaMultiplier_one_eq hne q barLam hf hh, ← inner_neg_left]
  simpa [norm_neg] using real_inner_le_norm (-∇ (fun z ↦ P.augLagrangian q z barLam) x)
    (P.pasaProj hne q barLam x 1 - x)

/-- Stationarity equivalence on `P.omega`: `E_{m,0}(x, barLam + 2 q h(x), μ(x, 1)) = 0` iff
`y(x, 1) = x`. -/
theorem errorMult0_pasaMultiplier_one_eq_zero_iff (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (q : ℝ) (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) = 0 ↔
      P.pasaProj hne q barLam x 1 = x := by
  refine ⟨fun h0 ↦ ?_, fun hfix ↦ ?_⟩
  · have hle := P.norm_pasaProj_sub_sq_le_errorMult0 hne q barLam hx hf hh
    have hnn := sq_nonneg ‖P.pasaProj hne q barLam x 1 - x‖
    rw [h0] at hle
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle hnn)))
  · have hub := P.errorMult0_le_norm_grad_mul_norm_pasaProj_sub hne q barLam hf hh
    have hlb := P.errorMult0_nonneg
      (P.pasaMultiplier_one_mem_domainD0 hne q barLam (barLam + (2 * q) • P.h x) hx)
    rw [hfix, sub_self, norm_zero, mul_zero] at hub
    linarith

/-- Directional-derivative monotonicity in the projection step parameter: for `0 < α ≤ β`,
`-⟪∇_x L_q(x, barLam), y(x, α) - x⟫_ℝ ≤ -⟪∇_x L_q(x, barLam), y(x, β) - x⟫_ℝ`. -/
theorem neg_inner_grad_pasaProj_sub_mono (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) :
    -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x α - x⟫_ℝ ≤
      -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x β - x⟫_ℝ :=
  neg_inner_hilbertGradProj_sub_mono hne P.isClosed_omega.isComplete P.convex_omega x _ hα hαβ

/-- Antitonicity of `E_{m,0}(x, barLam + 2 q h(x), α⁻¹ • μ(x, α))` on `0 < α ≤ β ≤ 1`. -/
theorem errorMult0_pasaMultiplier_div_anti (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.errorMult0 x (barLam + (2 * q) • P.h x) (β⁻¹ • P.pasaMultiplier hne q barLam x β) ≤
      P.errorMult0 x (barLam + (2 * q) • P.h x) (α⁻¹ • P.pasaMultiplier hne q barLam x α) := by
  have hβ : 0 < β := hα.trans_le hαβ
  rw [P.errorMult0_pasaMultiplier_div_eq hne q barLam hβ.ne' hf hh,
    P.errorMult0_pasaMultiplier_div_eq hne q barLam hα.ne' hf hh]
  let g := ∇ (fun z ↦ P.augLagrangian q z barLam) x
  have hp5 := P.norm_pasaProj_sub_div_anti hne q barLam x hα hαβ
  have hp := P.inner_pasaProj_nonneg hne q barLam x α (P.pasaProj_mem_omega hne q barLam x β)
  set dα := P.pasaProj hne q barLam x α - x
  set dβ := P.pasaProj hne q barLam x β - x
  have h1 : P.pasaProj hne q barLam x α - (x - α • g) = dα + α • g := by
    dsimp only [dα, g]; abel
  have h2 : P.pasaProj hne q barLam x β - P.pasaProj hne q barLam x α = dβ - dα := by
    dsimp only [dα, dβ]; abel
  have hp' : 0 ≤ ⟪dα + α • g, dβ - dα⟫_ℝ := by
    change 0 ≤ ⟪P.pasaProj hne q barLam x α - (x - α • g),
      P.pasaProj hne q barLam x β - P.pasaProj hne q barLam x α⟫_ℝ at hp
    rwa [h1, h2] at hp
  have hp_rew : 0 ≤ ⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2 + α * (⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ) := by
    have hsplit : ⟪dα + α • g, dβ - dα⟫_ℝ =
        ⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2 + α * (⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ) := by
      rw [inner_add_left, real_inner_smul_left, inner_sub_right dα dβ dα,
        inner_sub_right g dβ dα, real_inner_self_eq_norm_sq, mul_sub]
    rwa [hsplit] at hp'
  have hcs : ⟪dα, dβ⟫_ℝ ≤ ‖dα‖ * ‖dβ‖ := real_inner_le_norm dα dβ
  have hβ_le : ‖dβ‖ ≤ (β / α) * ‖dα‖ := by
    have hdiv := (div_le_iff₀ hβ).1 hp5
    linarith [show ‖dα‖ / α * β = (β / α) * ‖dα‖ by ring]
  have hprod : ⟪dα, dβ⟫_ℝ ≤ (β / α) * ‖dα‖ ^ 2 := by
    calc ⟪dα, dβ⟫_ℝ ≤ ‖dα‖ * ‖dβ‖ := hcs
      _ ≤ ‖dα‖ * ((β / α) * ‖dα‖) := mul_le_mul_of_nonneg_left hβ_le (norm_nonneg dα)
      _ = (β / α) * ‖dα‖ ^ 2 := by ring
  have hstep1 : -⟪g, dβ⟫_ℝ ≤ -⟪g, dα⟫_ℝ + (β / α ^ 2 - 1 / α) * ‖dα‖ ^ 2 := by
    have hdiv : 0 ≤ (⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2) / α + ⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ := by
      have h0 := div_nonneg hp_rew hα.le
      have hrew : (⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2 + α * (⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ)) / α =
          (⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2) / α + ⟪g, dβ⟫_ℝ - ⟪g, dα⟫_ℝ := by
        field_simp [hα.ne']; ring
      rwa [hrew] at h0
    have hq : (⟪dα, dβ⟫_ℝ - ‖dα‖ ^ 2) / α ≤ (β / α ^ 2 - 1 / α) * ‖dα‖ ^ 2 := by
      have hrew : ((β / α) * ‖dα‖ ^ 2 - ‖dα‖ ^ 2) / α = (β / α ^ 2 - 1 / α) * ‖dα‖ ^ 2 := by
        field_simp [hα.ne']
      rw [← hrew]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    linarith
  have hp5_sq : (‖dβ‖ / β) ^ 2 ≤ (‖dα‖ / α) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg dβ) hβ.le) hp5 2
  have hsq_term : (1 - β) * (‖dβ‖ / β) ^ 2 ≤ (1 - β) * (‖dα‖ / α) ^ 2 :=
    mul_le_mul_of_nonneg_left hp5_sq (sub_nonneg.2 hβ1)
  have hidα : (β / α ^ 2 - 1 / α) * ‖dα‖ ^ 2 =
      (1 / α ^ 2 - 1 / α) * ‖dα‖ ^ 2 - (1 - β) * (‖dα‖ / α) ^ 2 := by
    field_simp [hα.ne']; ring
  have hidβ : (1 - β) * (‖dβ‖ / β) ^ 2 = (1 / β ^ 2 - 1 / β) * ‖dβ‖ ^ 2 := by
    field_simp [hβ.ne']
  change -⟪g, dβ⟫_ℝ + (1 / β ^ 2 - 1 / β) * ‖dβ‖ ^ 2 ≤
    -⟪g, dα⟫_ℝ + (1 / α ^ 2 - 1 / α) * ‖dα‖ ^ 2
  linarith

/-- Uniform directional-descent lower bound in terms of `E_{m,0}(..., μ(x, 1))` for any spectral
step parameter `barAlpha ≥ αMin > 0` at `x ∈ P.omega`. -/
theorem min_one_mul_errorMult0_le_neg_inner (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (q : ℝ)
    (barLam : EuclideanSpace ℝ (Fin ℓ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    {αMin barAlpha : ℝ} (hαMin : 0 < αMin) (hbar : αMin ≤ barAlpha)
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    min 1 αMin * P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) ≤
      -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x barAlpha - x⟫_ℝ := by
  have hbar_pos : 0 < barAlpha := hαMin.trans_le hbar
  have hem_nn := P.errorMult0_nonneg
    (P.pasaMultiplier_one_mem_domainD0 hne q barLam (barLam + (2 * q) • P.h x) hx)
  rcases le_or_gt 1 barAlpha with hge1 | hlt1
  · calc min 1 αMin * P.errorMult0 x (barLam + (2 * q) • P.h x)
          (P.pasaMultiplier hne q barLam x 1)
        ≤ 1 * P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hem_nn
      _ = -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x 1 - x⟫_ℝ := by
          rw [one_mul, P.errorMult0_pasaMultiplier_one_eq hne q barLam hf hh]
      _ ≤ -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x,
          P.pasaProj hne q barLam x barAlpha - x⟫_ℝ :=
          P.neg_inner_grad_pasaProj_sub_mono hne q barLam x one_pos hge1
  · have hanti := P.errorMult0_pasaMultiplier_div_anti hne q barLam hbar_pos hlt1.le le_rfl hf hh
    simp only [inv_one, one_smul] at hanti
    rw [P.errorMult0_pasaMultiplier_div_eq hne q barLam hbar_pos.ne' hf hh] at hanti
    have hp6 := P.norm_pasaProj_sub_sq_div_le hne q barLam hx hbar_pos
    have hcoef_nn : 0 ≤ 1 / barAlpha - 1 := sub_nonneg.2 ((one_le_div hbar_pos).2 hlt1.le)
    let D := -⟪∇ (fun z ↦ P.augLagrangian q z barLam) x, P.pasaProj hne q barLam x barAlpha - x⟫_ℝ
    have hrew : (1 / barAlpha ^ 2 - 1 / barAlpha) *
        ‖P.pasaProj hne q barLam x barAlpha - x‖ ^ 2 =
        (1 / barAlpha - 1) * (‖P.pasaProj hne q barLam x barAlpha - x‖ ^ 2 / barAlpha) := by
      field_simp [hbar_pos.ne']
    rw [hrew] at hanti
    have hmul_p6 : (1 / barAlpha - 1) *
        (‖P.pasaProj hne q barLam x barAlpha - x‖ ^ 2 / barAlpha) ≤ (1 / barAlpha - 1) * D :=
      mul_le_mul_of_nonneg_left hp6 hcoef_nn
    have h1 : P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) ≤
        D + (1 / barAlpha - 1) * D := by
      linarith
    have h2 : barAlpha * P.errorMult0 x (barLam + (2 * q) • P.h x)
        (P.pasaMultiplier hne q barLam x 1) ≤ D := by
      have := mul_le_mul_of_nonneg_left h1 hbar_pos.le
      have hsimp : barAlpha * (D + (1 / barAlpha - 1) * D) = D := by
        field_simp [hbar_pos.ne']; ring
      rwa [hsimp] at this
    calc min 1 αMin * P.errorMult0 x (barLam + (2 * q) • P.h x)
          (P.pasaMultiplier hne q barLam x 1)
        ≤ αMin * P.errorMult0 x (barLam + (2 * q) • P.h x) (P.pasaMultiplier hne q barLam x 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hem_nn
      _ ≤ barAlpha * P.errorMult0 x (barLam + (2 * q) • P.h x)
          (P.pasaMultiplier hne q barLam x 1) := mul_le_mul_of_nonneg_right hbar hem_nn
      _ ≤ D := h2

/-! ### 3. Global Convergence of Safeguarded Augmented Lagrangian Subsequences -/

private lemma continuousAt_gradient_of_contDiffAt {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 1 F x) :
    ContinuousAt (∇ F) x := by
  have hfd : ContinuousAt (fderiv ℝ F) x := (hF.fderiv_right (m := 0) le_rfl).continuousAt
  have heq : ∇ F = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ F :=
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
    hfd

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_feasible_eq_descent_of_hasLICQ (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.omega) (hlicq : P.HasLICQ xStar) :
    ∃ (t : ℝ) (z : EuclideanSpace ℝ (Fin n)), 0 < t ∧ z ∈ P.omega ∧
      ∀ i : Fin ℓ, ⟪∇ (P.hComp i) xStar, z - xStar⟫_ℝ = -t * P.h xStar i := by
  classical
  let A := {j : Fin m // j ∈ P.activeSet xStar}
  let V := EuclideanSpace ℝ (Fin ℓ ⊕ A)
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V :=
    { toFun := fun d ↦
        WithLp.toLp 2 (Sum.elim (fun i ↦ ⟪∇ (P.hComp i) xStar, d⟫_ℝ)
          (fun j ↦ ⟪P.row j.1, d⟫_ℝ))
      map_add' := fun d₁ d₂ ↦ by
        ext (i | j)
        · change ⟪∇ (P.hComp i) xStar, d₁ + d₂⟫_ℝ =
            ⟪∇ (P.hComp i) xStar, d₁⟫_ℝ + ⟪∇ (P.hComp i) xStar, d₂⟫_ℝ
          exact inner_add_right _ _ _
        · change ⟪P.row j.1, d₁ + d₂⟫_ℝ = ⟪P.row j.1, d₁⟫_ℝ + ⟪P.row j.1, d₂⟫_ℝ
          exact inner_add_right _ _ _
      map_smul' := fun c d ↦ by
        ext (i | j)
        · change ⟪∇ (P.hComp i) xStar, c • d⟫_ℝ = c * ⟪∇ (P.hComp i) xStar, d⟫_ℝ
          exact real_inner_smul_right _ _ _
        · change ⟪P.row j.1, c • d⟫_ℝ = c * ⟪P.row j.1, d⟫_ℝ
          exact real_inner_smul_right _ _ _ }
  have hsurj : Function.Surjective L := by
    intro w
    by_contra hnot
    let K : Submodule ℝ V := LinearMap.range L
    have hmem_not : w ∉ K := hnot
    let u : V := w - K.starProjection w
    have hu_ne : u ≠ 0 := sub_ne_zero.2 fun heq ↦ hmem_not (heq ▸ K.starProjection_apply_mem w)
    have hu_orth : ∀ d : EuclideanSpace ℝ (Fin n), ⟪u, L d⟫_ℝ = 0 := fun d ↦
      K.starProjection_inner_eq_zero w (L d) ⟨d, rfl⟩
    let lamU : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 fun i ↦ u (Sum.inl i)
    let μU : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun j ↦ if hj : j ∈ P.activeSet xStar then u (Sum.inr ⟨j, hj⟩) else 0
    have hsupp : ∀ j, j ∉ P.activeSet xStar → μU j = 0 := fun j hj ↦ by simp [μU, hj]
    have hcomb : P.jacobianHTranspose xStar lamU + WithLp.toLp 2 (P.Aᵀ *ᵥ μU.ofLp) = 0 := by
      apply ext_inner_right ℝ
      intro d
      rw [inner_zero_left, inner_add_left, P.jacobianHTranspose_def, P.toLp_transpose_mulVec,
        sum_inner, sum_inner]
      have h0 := hu_orth d
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type] at h0
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, star_trivial,
        WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, real_inner_smul_left] at h0 ⊢
      have hμ_sum : ∑ j : Fin m, μU j * ⟪P.row j, d⟫_ℝ =
          ∑ j : A, u (Sum.inr j) * ⟪P.row j.1, d⟫_ℝ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin m ↦ j ∈ P.activeSet xStar)]
        have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ∉ P.activeSet xStar),
            μU j * ⟪P.row j, d⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hsupp j (Finset.mem_filter.1 hj).2]
        rw [hz, add_zero]
        have hsub_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ∈ P.activeSet xStar),
            μU j * ⟪P.row j, d⟫_ℝ = ∑ j : A, μU j.1 * ⟪P.row j.1, d⟫_ℝ :=
          Finset.sum_subtype (Finset.univ.filter (fun j : Fin m ↦ j ∈ P.activeSet xStar))
            (p := fun j : Fin m ↦ j ∈ P.activeSet xStar) (fun _ ↦ by simp)
            (fun j ↦ μU j * ⟪P.row j, d⟫_ℝ)
        exact hsub_eq.trans (Finset.sum_congr rfl fun j _ ↦ by simp [μU, j.2])
      have hlam_sum : ∑ i : Fin ℓ, lamU i * ⟪∇ (P.hComp i) xStar, d⟫_ℝ =
          ∑ i : Fin ℓ, ⟪∇ (P.hComp i) xStar, d⟫_ℝ * u (Sum.inl i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hμ_comm : ∑ j : A, u (Sum.inr j) * ⟪P.row j.1, d⟫_ℝ =
          ∑ j : A, ⟪P.row j.1, d⟫_ℝ * u (Sum.inr j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hlam_sum, hμ_sum, hμ_comm]
      exact h0
    obtain ⟨hlam0, hμ0⟩ := (P.hasLICQ_iff_forall_eq_zero xStar).1 hlicq lamU μU hsupp hcomb
    apply hu_ne
    ext (i | j)
    · exact congr_arg (fun v ↦ v i) hlam0
    · simpa [μU, j.2] using congr_arg (fun v ↦ v j.1) hμ0
  let target : V := WithLp.toLp 2 (Sum.elim (fun i ↦ -P.h xStar i) (fun _ ↦ 0))
  obtain ⟨d, hd⟩ := hsurj target
  have hd_h : ∀ i : Fin ℓ, ⟪∇ (P.hComp i) xStar, d⟫_ℝ = -P.h xStar i := fun i ↦ by
    simpa [L, target] using congr_arg (fun v : V ↦ v (Sum.inl i)) hd
  have hd_r : ∀ j ∈ P.activeSet xStar, ⟪P.row j, d⟫_ℝ = 0 := fun j hj ↦ by
    simpa [L, target] using congr_arg (fun v : V ↦ v (Sum.inr ⟨j, hj⟩)) hd
  have hevt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), xStar + t • d ∈ P.omega := by
    simp only [P.mem_omega_iff]
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hlin : ∀ t : ℝ, P.r (xStar + t • d) j = P.r xStar j + t * ⟪P.row j, d⟫_ℝ := fun t ↦ by
      rw [P.r_apply_eq_inner, P.r_apply_eq_inner, inner_add_right, real_inner_smul_right]; ring
    by_cases hj : j ∈ P.activeSet xStar
    · filter_upwards [self_mem_nhdsWithin] with t _
      rw [hlin t, P.mem_activeSet_iff.1 hj, hd_r j hj, mul_zero, add_zero]
    · have hlt : P.r xStar j < 0 := lt_of_le_of_ne (P.mem_omega_iff.1 hxStar j) hj
      have hcont : Continuous (fun t : ℝ ↦ P.r xStar j + t * ⟪P.row j, d⟫_ℝ) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), P.r xStar j + t * ⟪P.row j, d⟫_ℝ < 0 :=
        (hcont.tendsto 0).eventually (Iio_mem_nhds (by simpa using hlt))
      filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
      rw [hlin t]; exact ht.le
  obtain ⟨t, ht_mem, ht_pos⟩ := (hevt.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨t, xStar + t • d, ht_pos, ht_mem, fun i ↦ ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_right, hd_h i]
  ring

/-- Asymptotic primal feasibility `h(xStar) = 0`, dual multiplier boundedness, and inverse-penalty
constraint decay `‖h(x_k)‖ ≤ Λ / (2 * q_k)` along a convergent augmented-Lagrangian sequence
satisfying `P.HasLICQ xStar`. -/
theorem exists_augLag_dual_bound_and_h_le (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {barLam lam : ℕ → EuclideanSpace ℝ (Fin ℓ)} {q : ℕ → ℝ} {θ : ℝ}
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hx : ∀ k, x k ∈ P.omega)
    (hxLim : Tendsto x atTop (𝓝 xStar))
    (hlicq : P.HasLICQ xStar)
    (hbarLam : ∃ Λ₀, ∀ k, ‖barLam k‖ ≤ Λ₀)
    (hlam : ∀ k, lam k = barLam k + (2 * q k) • P.h (x k))
    (hq : Tendsto q atTop atTop)
    (hem : ∀ k, P.errorMult0 (x k) (lam k) (P.pasaMultiplier hne (q k) (barLam k) (x k) 1) ≤
      θ * P.errorCon (x k)) :
    P.h xStar = 0 ∧
      ∃ Λ > 0, ∀ᶠ k in atTop,
        ‖lam k‖ ≤ Λ ∧
        ‖P.pasaMultiplier hne (q k) (barLam k) (x k) 1‖ ≤ Λ ∧
        ‖P.h (x k)‖ ≤ Λ / (2 * q k) := by
  have hxStar : xStar ∈ P.omega := P.isClosed_omega.mem_of_tendsto hxLim (.of_forall hx)
  have hfDiff : ∀ k, DifferentiableAt ℝ P.f (x k) :=
    fun k ↦ (hf _ (hx k)).differentiableAt one_ne_zero
  have hhDiff : ∀ k, DifferentiableAt ℝ P.h (x k) :=
    fun k ↦ (hh _ (hx k)).differentiableAt one_ne_zero
  have hhContStar : ContinuousAt P.h xStar := (hh xStar hxStar).continuousAt
  have hfGradCont : ContinuousAt (∇ P.f) xStar := continuousAt_gradient_of_contDiffAt (hf _ hxStar)
  have hhGradCont : ∀ i, ContinuousAt (∇ (P.hComp i)) xStar := fun i ↦
    continuousAt_gradient_of_contDiffAt (((P.contDiffAt_h_iff).1 (hh _ hxStar)) i)
  obtain ⟨Λ₀, hΛ₀⟩ := hbarLam
  have hΛ₀_nn : 0 ≤ Λ₀ := (norm_nonneg (barLam 0)).trans (hΛ₀ 0)
  let y := fun k ↦ P.pasaProj hne (q k) (barLam k) (x k) 1
  let μ := fun k ↦ P.pasaMultiplier hne (q k) (barLam k) (x k) 1
  let g := fun k ↦ ∇ (fun z ↦ P.augLagrangian (q k) z (barLam k)) (x k)
  have hhLim : Tendsto (fun k ↦ P.h (x k)) atTop (𝓝 (P.h xStar)) := hhContStar.tendsto.comp hxLim
  have hfGradLim : Tendsto (fun k ↦ ∇ P.f (x k)) atTop (𝓝 (∇ P.f xStar)) :=
    hfGradCont.tendsto.comp hxLim
  have hhStar0 : P.h xStar = 0 := by
    by_contra hh_ne
    have hnorm_pos : 0 < ‖P.h xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hh_ne)
    obtain ⟨t, z, ht_pos, hz_mem, hz_inner⟩ := P.exists_feasible_eq_descent_of_hasLICQ hxStar hlicq
    have hp1 : ∀ k, -⟪g k, z - x k⟫_ℝ ≤
        P.errorMult0 (x k) (lam k) (μ k) + ⟪y k - x k, z - y k⟫_ℝ := fun k ↦ by
      have hp := P.inner_pasaProj_nonneg hne (q k) (barLam k) (x k) 1 hz_mem
      change 0 ≤ ⟪y k - (x k - (1 : ℝ) • g k), z - y k⟫_ℝ at hp
      rw [one_smul] at hp
      have h1 : y k - (x k - g k) = (y k - x k) + g k := by abel
      have h2 : z - y k = (z - x k) - (y k - x k) := by abel
      rw [h1, inner_add_left] at hp
      have hg_split : ⟪g k, z - y k⟫_ℝ = ⟪g k, z - x k⟫_ℝ - ⟪g k, y k - x k⟫_ℝ := by
        rw [h2, inner_sub_right]
      have hem_eq := P.errorMult0_pasaMultiplier_one_eq hne (q k) (barLam k) (hfDiff k) (hhDiff k)
      rw [← hlam k] at hem_eq
      change P.errorMult0 (x k) (lam k) (μ k) = -⟪g k, y k - x k⟫_ℝ at hem_eq
      linarith
    have hrhs_bdd : ∃ C : ℝ, ∀ᶠ k in atTop,
        P.errorMult0 (x k) (lam k) (μ k) + ⟪y k - x k, z - y k⟫_ℝ ≤ C := by
      have hcon_lim : Tendsto (fun k ↦ P.errorCon (x k)) atTop (𝓝 (‖P.h xStar‖ ^ 2)) := by
        simpa only [P.errorCon_def] using hhLim.norm.pow 2
      have hcon_ev : ∀ᶠ k in atTop, P.errorCon (x k) ≤ ‖P.h xStar‖ ^ 2 + 1 :=
        hcon_lim.eventually (Iic_mem_nhds (by linarith))
      have hzx_ev : ∀ᶠ k in atTop, ‖z - x k‖ ≤ ‖z - xStar‖ + 1 :=
        (tendsto_const_nhds.sub hxLim).norm.eventually (Iic_mem_nhds (by linarith))
      let M₁ : ℝ := max θ 0 * (‖P.h xStar‖ ^ 2 + 1)
      let R₁ : ℝ := Real.sqrt M₁
      refine ⟨M₁ + R₁ * (‖z - xStar‖ + 1 + R₁), ?_⟩
      filter_upwards [hcon_ev, hzx_ev] with k hk_con hk_zx
      have hem_le : P.errorMult0 (x k) (lam k) (μ k) ≤ M₁ :=
        (hem k).trans <| (mul_le_mul_of_nonneg_right (le_max_left θ 0)
          (P.errorCon_nonneg (x k))).trans
          (mul_le_mul_of_nonneg_left hk_con (le_max_right θ 0))
      have hdy_sq : ‖y k - x k‖ ^ 2 ≤ M₁ := by
        have hsq := P.norm_pasaProj_sub_sq_le_errorMult0 hne (q k) (barLam k) (hx k)
          (hfDiff k) (hhDiff k)
        rw [← hlam k] at hsq
        exact hsq.trans hem_le
      have hdy : ‖y k - x k‖ ≤ R₁ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hdy_sq
      have hzy : ‖z - y k‖ ≤ ‖z - xStar‖ + 1 + R₁ := by
        calc ‖z - y k‖ = ‖(z - x k) - (y k - x k)‖ := by congr 1; abel
          _ ≤ ‖z - x k‖ + ‖y k - x k‖ := norm_sub_le _ _
          _ ≤ ‖z - xStar‖ + 1 + R₁ := add_le_add hk_zx hdy
      have hcs : ⟪y k - x k, z - y k⟫_ℝ ≤ R₁ * (‖z - xStar‖ + 1 + R₁) :=
        (real_inner_le_norm _ _).trans (mul_le_mul hdy hzy (norm_nonneg _) (Real.sqrt_nonneg _))
      linarith
    obtain ⟨C, hC_ev⟩ := hrhs_bdd
    have hjh_lim : Tendsto (fun k ↦ -⟪P.jacobianHTranspose (x k) (P.h (x k)), z - x k⟫_ℝ)
        atTop (𝓝 (t * ‖P.h xStar‖ ^ 2)) := by
      have hsum_lim : Tendsto
          (fun k ↦ -∑ i : Fin ℓ, P.h (x k) i * ⟪∇ (P.hComp i) (x k), z - x k⟫_ℝ) atTop
          (𝓝 (-∑ i : Fin ℓ, P.h xStar i * ⟪∇ (P.hComp i) xStar, z - xStar⟫_ℝ)) := by
        refine (tendsto_sum_finset Finset.univ fun i _ ↦ ?_).neg
        exact (((EuclideanSpace.proj i).continuous.tendsto _).comp hhLim).mul
          (((hhGradCont i).tendsto.comp hxLim).inner (tendsto_const_nhds.sub hxLim))
      have htarget : -∑ i : Fin ℓ, P.h xStar i * ⟪∇ (P.hComp i) xStar, z - xStar⟫_ℝ =
          t * ‖P.h xStar‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [hz_inner, Real.norm_eq_abs, sq_abs]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← htarget]
      refine hsum_lim.congr fun k ↦ ?_
      rw [P.jacobianHTranspose_def, sum_inner]
      simp [real_inner_smul_left]
    have hjh_ev : ∀ᶠ k in atTop,
        (t / 2) * ‖P.h xStar‖ ^ 2 ≤ -⟪P.jacobianHTranspose (x k) (P.h (x k)), z - x k⟫_ℝ :=
      hjh_lim.eventually (Ici_mem_nhds (by nlinarith))
    have hfg_ev : ∀ᶠ k in atTop, -⟪∇ P.f (x k), z - x k⟫_ℝ ≥
        -⟪∇ P.f xStar, z - xStar⟫_ℝ - 1 :=
      ((hfGradLim.inner (tendsto_const_nhds.sub hxLim)).neg).eventually (Ici_mem_nhds (by linarith))
    have hbar_bdd : ∃ B : ℝ, ∀ᶠ k in atTop,
        |⟪P.jacobianHTranspose (x k) (barLam k), z - x k⟫_ℝ| ≤ B := by
      have hgrad_bdd : ∀ᶠ k in atTop,
          ∀ i : Fin ℓ, ‖∇ (P.hComp i) (x k)‖ ≤ ‖∇ (P.hComp i) xStar‖ + 1 :=
        Filter.eventually_all.2 fun i ↦
          ((hhGradCont i).tendsto.comp hxLim).norm.eventually (Iic_mem_nhds (by linarith))
      have hzx_ev : ∀ᶠ k in atTop, ‖z - x k‖ ≤ ‖z - xStar‖ + 1 :=
        (tendsto_const_nhds.sub hxLim).norm.eventually (Iic_mem_nhds (by linarith))
      refine ⟨(∑ i : Fin ℓ, Λ₀ * (‖∇ (P.hComp i) xStar‖ + 1)) * (‖z - xStar‖ + 1), ?_⟩
      filter_upwards [hgrad_bdd, hzx_ev] with k hgk hzxk
      calc |⟪P.jacobianHTranspose (x k) (barLam k), z - x k⟫_ℝ|
          ≤ ‖P.jacobianHTranspose (x k) (barLam k)‖ * ‖z - x k‖ := abs_real_inner_le_norm _ _
        _ ≤ (∑ i : Fin ℓ, ‖barLam k i • ∇ (P.hComp i) (x k)‖) * ‖z - x k‖ := by
            rw [P.jacobianHTranspose_def]; gcongr; exact norm_sum_le _ _
        _ ≤ (∑ i : Fin ℓ, Λ₀ * (‖∇ (P.hComp i) xStar‖ + 1)) * (‖z - xStar‖ + 1) := by
            refine mul_le_mul (Finset.sum_le_sum fun i _ ↦ ?_) hzxk (norm_nonneg _)
              (Finset.sum_nonneg fun i _ ↦ by positivity)
            rw [norm_smul]
            exact mul_le_mul ((PiLp.norm_apply_le (barLam k) i).trans (hΛ₀ k)) (hgk i)
              (norm_nonneg _) hΛ₀_nn
    obtain ⟨B, hB_ev⟩ := hbar_bdd
    let δ₀ : ℝ := t * ‖P.h xStar‖ ^ 2
    have hδ₀_pos : 0 < δ₀ := mul_pos ht_pos hnorm_pos
    have hq_large : ∀ᶠ k in atTop,
        (C + B - (-⟪∇ P.f xStar, z - xStar⟫_ℝ - 1) + 1) / δ₀ ≤ q k :=
      hq.eventually (tendsto_atTop.1 tendsto_id _)
    obtain ⟨k, hkC, hkj, hkfg, hkB, hkq, hkq0⟩ :=
      (hC_ev.and (hjh_ev.and (hfg_ev.and (hB_ev.and
        (hq_large.and (hq.eventually (eventually_gt_atTop (0 : ℝ)))))))).exists
    have hg_exp : -⟪g k, z - x k⟫_ℝ =
        -⟪∇ P.f (x k), z - x k⟫_ℝ - ⟪P.jacobianHTranspose (x k) (barLam k), z - x k⟫_ℝ +
          (2 * q k) * (-⟪P.jacobianHTranspose (x k) (P.h (x k)), z - x k⟫_ℝ) := by
      dsimp only [g]
      rw [P.gradient_augLagrangian (q k) (barLam k) (hfDiff k) (hhDiff k),
        P.jacobianHTranspose_add, P.jacobianHTranspose_smul, inner_add_left, inner_add_left,
        real_inner_smul_left]
      ring
    have hbar_low : -B ≤ -⟪P.jacobianHTranspose (x k) (barLam k), z - x k⟫_ℝ := by
      linarith [(abs_le.1 hkB).2]
    have hprod_low : 2 * q k * ((t / 2) * ‖P.h xStar‖ ^ 2) ≤
        (2 * q k) * (-⟪P.jacobianHTranspose (x k) (P.h (x k)), z - x k⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hkj (by positivity)
    have hq_mul : C + B - (-⟪∇ P.f xStar, z - xStar⟫_ℝ - 1) + 1 ≤ q k * δ₀ :=
      (div_le_iff₀ hδ₀_pos).1 hkq
    have h2q : 2 * q k * ((t / 2) * ‖P.h xStar‖ ^ 2) = q k * δ₀ := by dsimp only [δ₀]; ring
    have hlhs_gt : C + 1 ≤ -⟪g k, z - x k⟫_ℝ := by linarith [hg_exp]
    linarith [hp1 k]
  rw [hhStar0] at hhLim
  have hcon_lim : Tendsto (fun k ↦ P.errorCon (x k)) atTop (𝓝 0) := by
    simpa [P.errorCon_def] using hhLim.norm.pow 2
  have hem_lim : Tendsto (fun k ↦ P.errorMult0 (x k) (lam k) (μ k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hcon_lim.const_mul (max θ 0))
      (fun k ↦ P.errorMult0_nonneg
        (P.pasaMultiplier_one_mem_domainD0 hne (q k) (barLam k) (lam k) (hx k)))
      fun k ↦ (hem k).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) (P.errorCon_nonneg _))
  have hdy_lim : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hem_lim
        (fun k ↦ sq_nonneg _) fun k ↦ by
          have h := P.norm_pasaProj_sub_sq_le_errorMult0 hne (q k) (barLam k) (hx k)
            (hfDiff k) (hhDiff k)
          rwa [← hlam k] at h
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    have hsub : Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hdy_lim
    simpa using hsub.add hxLim
  have hact_ev : ∀ᶠ k in atTop, P.activeSet (y k) ⊆ P.activeSet xStar :=
    hy_lim.eventually (P.eventually_activeSet_subset xStar)
  have hsupp_ev : ∀ᶠ k in atTop, ∀ j, j ∉ P.activeSet xStar → μ k j = 0 := by
    filter_upwards [hact_ev] with k hk j hj
    have hj_not : P.r (y k) j ≠ 0 := fun hr0 ↦ hj (hk (P.mem_activeSet_iff.2 hr0))
    exact (mul_eq_zero.1
      (P.pasaMultiplier_compl_slackness hne (q k) (barLam k) (x k) 1 j)).resolve_right hj_not
  obtain ⟨M, hM_pos, U, hU_nhds, hcoerc⟩ := hlicq.exists_uniform_coercivity hhGradCont
  have hxU_ev : ∀ᶠ k in atTop, x k ∈ U := hxLim.eventually hU_nhds
  have hrhs_lim : Tendsto (fun k ↦ (x k - y k) - ∇ P.f (x k)) atTop (𝓝 (-∇ P.f xStar)) := by
    have hxy0 : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_sub_rev] using hdy_lim
    simpa using hxy0.sub hfGradLim
  have hrhs_ev : ∀ᶠ k in atTop, ‖(x k - y k) - ∇ P.f (x k)‖ ≤ ‖∇ P.f xStar‖ + 1 :=
    hrhs_lim.norm.eventually (Iic_mem_nhds (by simp))
  have hq_pos_ev : ∀ᶠ k in atTop, 0 < q k := hq.eventually (eventually_gt_atTop 0)
  let Λ : ℝ := max 1 (M * (‖∇ P.f xStar‖ + 1) + Λ₀)
  refine ⟨hhStar0, Λ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hxU_ev, hsupp_ev, hrhs_ev, hq_pos_ev] with k hxkU hsuppk hrhsk hqk
  have hstat := P.pasaMultiplier_stationarity hne (q k) (barLam k) (x k) 1
  rw [one_smul, P.gradient_augLagrangian (q k) (barLam k) (hfDiff k) (hhDiff k), ← hlam k] at hstat
  have hlin_eq : P.jacobianHTranspose (x k) (lam k) + WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp) =
      (x k - y k) - ∇ P.f (x k) := by
    have h1 : (y k - x k) + (∇ P.f (x k) + P.jacobianHTranspose (x k) (lam k)) +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp) = 0 := hstat
    calc P.jacobianHTranspose (x k) (lam k) + WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp)
        = ((y k - x k) + (∇ P.f (x k) + P.jacobianHTranspose (x k) (lam k)) +
            WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp)) + ((x k - y k) - ∇ P.f (x k)) := by abel
      _ = (x k - y k) - ∇ P.f (x k) := by rw [h1, zero_add]
  have hbound := hcoerc (x k) hxkU (lam k) (μ k) hsuppk
  rw [hlin_eq] at hbound
  have hsum_le : ‖lam k‖ + ‖μ k‖ ≤ M * (‖∇ P.f xStar‖ + 1) :=
    hbound.trans (mul_le_mul_of_nonneg_left hrhsk hM_pos.le)
  have hM_le_Λ : M * (‖∇ P.f xStar‖ + 1) + Λ₀ ≤ Λ := le_max_right _ _
  have hlam_le : ‖lam k‖ ≤ Λ := by linarith [norm_nonneg (μ k), hΛ₀_nn]
  have hμ_le : ‖μ k‖ ≤ Λ := by linarith [norm_nonneg (lam k), hΛ₀_nn]
  have hh_eq : (2 * q k) • P.h (x k) = lam k - barLam k := by rw [hlam k]; abel
  have hh_norm : 2 * q k * ‖P.h (x k)‖ ≤ Λ := by
    have h1 : ‖(2 * q k) • P.h (x k)‖ = 2 * q k * ‖P.h (x k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← h1, hh_eq]
    calc ‖lam k - barLam k‖ ≤ ‖lam k‖ + ‖barLam k‖ := norm_sub_le _ _
      _ ≤ M * (‖∇ P.f xStar‖ + 1) + Λ₀ := by linarith [norm_nonneg (μ k), hΛ₀ k]
      _ ≤ Λ := hM_le_Λ
  exact ⟨hlam_le, hμ_le, (le_div_iff₀ (by positivity : 0 < 2 * q k)).2
    (by linarith [mul_comm (2 * q k) ‖P.h (x k)‖])⟩

/-- Full primal-dual KKT convergence along a convergent sequence `{x_k}` in `P.omega` satisfying
`P.HasLICQ xStar`, safeguarded multiplier updates `lam k = barLam k + (2 * q k) • P.h (x k)`,
`q_k → ∞`, and `E_{m,0}(x_k, lam_k, μ(x_k, 1)) ≤ θ * E_c(x_k)`. -/
theorem tendsto_error0_error1_of_augLag_seq (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {barLam lam : ℕ → EuclideanSpace ℝ (Fin ℓ)} {q : ℕ → ℝ} {θ : ℝ}
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hx : ∀ k, x k ∈ P.omega)
    (hxLim : Tendsto x atTop (𝓝 xStar))
    (hlicq : P.HasLICQ xStar)
    (hbarLam : ∃ Λ₀, ∀ k, ‖barLam k‖ ≤ Λ₀)
    (hlam : ∀ k, lam k = barLam k + (2 * q k) • P.h (x k))
    (hq : Tendsto q atTop atTop)
    (hem : ∀ k, P.errorMult0 (x k) (lam k) (P.pasaMultiplier hne (q k) (barLam k) (x k) 1) ≤
      θ * P.errorCon (x k)) :
    ∃ lamStar : EuclideanSpace ℝ (Fin ℓ),
      Tendsto lam atTop (𝓝 lamStar) ∧
      (∀ qStar : ℝ, Tendsto (fun k ↦ P.pasaMultiplier hne (q k) (barLam k) (x k) 1)
        atTop (𝓝 (P.pasaMultiplier hne qStar lamStar xStar 1))) ∧
      (∀ qStar : ℝ, P.IsKKT xStar lamStar (P.pasaMultiplier hne qStar lamStar xStar 1)) ∧
      (∀ qStar : ℝ,
        P.error1 xStar lamStar (P.pasaMultiplier hne qStar lamStar xStar 1) = 0 ∧
        P.error0 xStar lamStar (P.pasaMultiplier hne qStar lamStar xStar 1) = 0) ∧
      Tendsto (fun k ↦ P.error1 (x k) (lam k) (P.pasaMultiplier hne (q k) (barLam k) (x k) 1))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ P.error0 (x k) (lam k) (P.pasaMultiplier hne (q k) (barLam k) (x k) 1))
        atTop (𝓝 0) := by
  have hxStar : xStar ∈ P.omega := P.isClosed_omega.mem_of_tendsto hxLim (.of_forall hx)
  have hfDiff : ∀ k, DifferentiableAt ℝ P.f (x k) :=
    fun k ↦ (hf _ (hx k)).differentiableAt one_ne_zero
  have hhDiff : ∀ k, DifferentiableAt ℝ P.h (x k) :=
    fun k ↦ (hh _ (hx k)).differentiableAt one_ne_zero
  have hfDiffStar : DifferentiableAt ℝ P.f xStar := (hf _ hxStar).differentiableAt one_ne_zero
  have hhDiffStar : DifferentiableAt ℝ P.h xStar := (hh _ hxStar).differentiableAt one_ne_zero
  have hfGradCont : ContinuousAt (∇ P.f) xStar := continuousAt_gradient_of_contDiffAt (hf _ hxStar)
  have hhGradCont : ∀ i, ContinuousAt (∇ (P.hComp i)) xStar := fun i ↦
    continuousAt_gradient_of_contDiffAt (((P.contDiffAt_h_iff).1 (hh _ hxStar)) i)
  obtain ⟨hhStar0, Λ, hΛ_pos, hΛ_ev⟩ := P.exists_augLag_dual_bound_and_h_le hne hf hh hx hxLim
    hlicq hbarLam hlam hq hem
  let y := fun k ↦ P.pasaProj hne (q k) (barLam k) (x k) 1
  let μ := fun k ↦ P.pasaMultiplier hne (q k) (barLam k) (x k) 1
  have hhLim : Tendsto (fun k ↦ P.h (x k)) atTop (𝓝 0) := by
    have h := (hh xStar hxStar).continuousAt.tendsto.comp hxLim
    rw [hhStar0] at h
    exact h
  have hcon_lim : Tendsto (fun k ↦ P.errorCon (x k)) atTop (𝓝 0) := by
    simpa [P.errorCon_def] using hhLim.norm.pow 2
  have hem_lim : Tendsto (fun k ↦ P.errorMult0 (x k) (lam k) (μ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hcon_lim.const_mul (max θ 0))
      (fun k ↦ P.errorMult0_nonneg
        (P.pasaMultiplier_one_mem_domainD0 hne (q k) (barLam k) (lam k) (hx k)))
      fun k ↦ (hem k).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) (P.errorCon_nonneg _))
  have herr0_lim : Tendsto (fun k ↦ P.error0 (x k) (lam k) (μ k)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ P.error0 (x k) (lam k) (μ k) ^ 2) atTop (𝓝 0) := by
      have hadd := hem_lim.add hcon_lim
      rw [add_zero] at hadd
      exact hadd.congr fun k ↦ (P.error0_sq_eq
        (P.pasaMultiplier_one_mem_domainD0 hne (q k) (barLam k) (lam k) (hx k))).symm
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
      fun k ↦ Real.sqrt_sq (P.error0_nonneg _ _ _)
  have herr1_lim : Tendsto (fun k ↦ P.error1 (x k) (lam k) (μ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr0_lim
      (fun k ↦ P.error1_nonneg _ _ _) fun k ↦
        P.error1_le_error0 (P.pasaMultiplier_one_mem_domainD0 hne (q k) (barLam k) (lam k) (hx k))
  have hdy_lim : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hem_lim
        (fun k ↦ sq_nonneg _) fun k ↦ by
          have h := P.norm_pasaProj_sub_sq_le_errorMult0 hne (q k) (barLam k) (hx k)
            (hfDiff k) (hhDiff k)
          rwa [← hlam k] at h
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hdy_lim).add hxLim
  have hsupp_ev : ∀ᶠ k in atTop, ∀ j, j ∉ P.activeSet xStar → μ k j = 0 := by
    filter_upwards [hy_lim.eventually (P.eventually_activeSet_subset xStar)] with k hk j hj
    have hj_not : P.r (y k) j ≠ 0 := fun hr0 ↦ hj (hk (P.mem_activeSet_iff.2 hr0))
    exact (mul_eq_zero.1
      (P.pasaMultiplier_compl_slackness hne (q k) (barLam k) (x k) 1 j)).resolve_right hj_not
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hΛ_ev.and hsupp_ev)
  have hlam_ball : ∀ k, lam (k + k₀) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) Λ := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).1.1
  obtain ⟨lamStar, -, φ₁, hφ₁_mono, hlam_sub⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin ℓ)) Λ).tendsto_subseq hlam_ball
  have hμ_ball : ∀ k, μ (φ₁ k + k₀) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) Λ := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (hk₀ (φ₁ k + k₀) (Nat.le_add_left k₀ _)).1.2.1
  obtain ⟨μStar, -, φ₂, hφ₂_mono, hμ_sub⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Λ).tendsto_subseq hμ_ball
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k) + k₀
  have hψ_top : Tendsto ψ atTop atTop :=
    (tendsto_add_atTop_nat k₀).comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop
  have hlam_ψ : Tendsto (lam ∘ ψ) atTop (𝓝 lamStar) := hlam_sub.comp hφ₂_mono.tendsto_atTop
  have hμ_ψ : Tendsto (μ ∘ ψ) atTop (𝓝 μStar) := hμ_sub
  have hlin_eq : ∀ k, P.jacobianHTranspose (x k) (lam k) + WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp) =
      (x k - y k) - ∇ P.f (x k) := fun k ↦ by
    have hstat := P.pasaMultiplier_stationarity hne (q k) (barLam k) (x k) 1
    rw [one_smul, P.gradient_augLagrangian (q k) (barLam k) (hfDiff k) (hhDiff k),
      ← hlam k] at hstat
    calc P.jacobianHTranspose (x k) (lam k) + WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp)
        = ((y k - x k) + (∇ P.f (x k) + P.jacobianHTranspose (x k) (lam k)) +
            WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp)) + ((x k - y k) - ∇ P.f (x k)) := by abel
      _ = (x k - y k) - ∇ P.f (x k) := by rw [hstat, zero_add]
  have hrhs_lim : Tendsto (fun k ↦ (x k - y k) - ∇ P.f (x k)) atTop (𝓝 (-∇ P.f xStar)) := by
    have hxy0 : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_sub_rev] using hdy_lim
    simpa using hxy0.sub (hfGradCont.tendsto.comp hxLim)
  have hstat_star :
      P.jacobianHTranspose xStar lamStar + WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) = -∇ P.f xStar := by
    have hlhs_ψ : Tendsto
        (fun k ↦ P.jacobianHTranspose (x (ψ k)) (lam (ψ k)) +
          WithLp.toLp 2 (P.Aᵀ *ᵥ (μ (ψ k)).ofLp)) atTop
        (𝓝 (P.jacobianHTranspose xStar lamStar + WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp))) := by
      have hjh : Tendsto (fun k ↦ P.jacobianHTranspose (x (ψ k)) (lam (ψ k))) atTop
          (𝓝 (P.jacobianHTranspose xStar lamStar)) := by
        simp_rw [P.jacobianHTranspose_def]
        refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
        exact (((EuclideanSpace.proj i).continuous.tendsto _).comp hlam_ψ).smul
          ((hhGradCont i).tendsto.comp (hxLim.comp hψ_top))
      have hAt : Tendsto (fun k ↦ WithLp.toLp 2 (P.Aᵀ *ᵥ (μ (ψ k)).ofLp)) atTop
          (𝓝 (WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp))) := by
        simp_rw [P.toLp_transpose_mulVec]
        refine tendsto_sum_finset Finset.univ fun j _ ↦ ?_
        exact (((EuclideanSpace.proj j).continuous.tendsto _).comp hμ_ψ).smul_const (P.row j)
      exact hjh.add hAt
    exact tendsto_nhds_unique hlhs_ψ ((hrhs_lim.comp hψ_top).congr fun k ↦ (hlin_eq (ψ k)).symm)
  have hμStar_nn : ∀ j, 0 ≤ μStar j := fun j ↦
    ge_of_tendsto (((EuclideanSpace.proj j).continuous.tendsto _).comp hμ_ψ)
      (.of_forall fun k ↦ P.pasaMultiplier_nonneg hne _ _ _ 1 j)
  have hμStar_supp : ∀ j, j ∉ P.activeSet xStar → μStar j = 0 := fun j hj ↦ by
    have hconst : Tendsto (fun k ↦ μ (ψ k) j) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦
        ((hk₀ (ψ k) (Nat.le_add_left k₀ _)).2 j hj).symm
    exact tendsto_nhds_unique (((EuclideanSpace.proj j).continuous.tendsto _).comp hμ_ψ) hconst
  have hkkt_star : P.IsKKT xStar lamStar μStar := by
    rw [P.isKKT_iff, P.lagrangianGradX_eq lamStar μStar hfDiffStar hhDiffStar]
    refine ⟨by rw [add_assoc, hstat_star]; abel, hhStar0, hxStar, hμStar_nn, fun j ↦ ?_⟩
    by_cases hj : j ∈ P.activeSet xStar
    · rw [P.mem_activeSet_iff.1 hj, zero_mul]
    · rw [hμStar_supp j hj, mul_zero]
  obtain ⟨M, hM_pos, U, hU_nhds, hcoerc⟩ := hlicq.exists_uniform_coercivity hhGradCont
  have hxStarU : xStar ∈ U := mem_of_mem_nhds hU_nhds
  have hdiff_tend : Tendsto (fun k ↦ ‖lam k - lamStar‖ + ‖μ k - μStar‖) atTop (𝓝 0) := by
    let errVec := fun k ↦ ((x k - y k) - ∇ P.f (x k) + ∇ P.f xStar) -
      ∑ i : Fin ℓ, lam k i • (∇ (P.hComp i) (x k) - ∇ (P.hComp i) xStar)
    have herr_lim : Tendsto errVec atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ((x k - y k) - ∇ P.f (x k)) + ∇ P.f xStar) atTop (𝓝 0) := by
        simpa [add_neg_cancel] using hrhs_lim.add_const (∇ P.f xStar)
      have h2 : Tendsto
          (fun k ↦ ∑ i : Fin ℓ, lam k i • (∇ (P.hComp i) (x k) - ∇ (P.hComp i) xStar))
          atTop (𝓝 0) := by
        suffices ∀ i : Fin ℓ,
            Tendsto (fun k ↦ lam k i • (∇ (P.hComp i) (x k) - ∇ (P.hComp i) xStar))
              atTop (𝓝 0) by
          simpa using tendsto_sum_finset Finset.univ fun i _ ↦ this i
        intro i
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hgi : Tendsto (fun k ↦ Λ * ‖∇ (P.hComp i) (x k) - ∇ (P.hComp i) xStar‖)
            atTop (𝓝 0) := by
          have hg0 : Tendsto (fun k ↦ ‖∇ (P.hComp i) (x k) - ∇ (P.hComp i) xStar‖)
              atTop (𝓝 0) := by
            simpa [sub_self, norm_zero] using
              (((hhGradCont i).tendsto.comp hxLim).sub_const (∇ (P.hComp i) xStar)).norm
          simpa using hg0.const_mul Λ
        refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hgi
        filter_upwards [Filter.eventually_atTop.2 ⟨k₀, hk₀⟩] with k hk
        rw [norm_smul]
        exact mul_le_mul ((PiLp.norm_apply_le (lam k) i).trans hk.1.1) le_rfl
          (norm_nonneg _) hΛ_pos.le
      simpa [errVec] using h1.sub h2
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
      (by simpa using herr_lim.norm.const_mul M)
    filter_upwards [Filter.eventually_atTop.2 ⟨k₀, hk₀⟩] with k hk
    have hsupp_diff : ∀ j, j ∉ P.activeSet xStar → (μ k - μStar) j = 0 := fun j hj ↦ by
      simp [hk.2 j hj, hμStar_supp j hj]
    have hbound := hcoerc xStar hxStarU (lam k - lamStar) (μ k - μStar) hsupp_diff
    have hvec_eq :
        P.jacobianHTranspose xStar (lam k - lamStar) +
          WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k - μStar).ofLp) = errVec k := by
      have hsub_at : WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k - μStar).ofLp) =
          WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp) - WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) := by
        ext j; simp [Matrix.mulVec_sub]
      have hjh_diff : P.jacobianHTranspose (x k) (lam k) - P.jacobianHTranspose xStar (lam k) =
          ∑ i : Fin ℓ, lam k i • (∇ (P.hComp i) (x k) - ∇ (P.hComp i) xStar) := by
        rw [P.jacobianHTranspose_def, P.jacobianHTranspose_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      have hjh_sub : P.jacobianHTranspose xStar (lam k - lamStar) =
          P.jacobianHTranspose xStar (lam k) - P.jacobianHTranspose xStar lamStar := by
        rw [sub_eq_add_neg, P.jacobianHTranspose_add, ← neg_one_smul ℝ lamStar,
          P.jacobianHTranspose_smul, neg_one_smul, ← sub_eq_add_neg]
      rw [hjh_sub, hsub_at]
      dsimp only [errVec]
      rw [← hjh_diff]
      calc (P.jacobianHTranspose xStar (lam k) - P.jacobianHTranspose xStar lamStar) +
            (WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp) - WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp))
          = (P.jacobianHTranspose (x k) (lam k) + WithLp.toLp 2 (P.Aᵀ *ᵥ (μ k).ofLp)) -
              (P.jacobianHTranspose xStar lamStar + WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp)) -
              (P.jacobianHTranspose (x k) (lam k) - P.jacobianHTranspose xStar (lam k)) := by abel
        _ = (x k - y k - ∇ P.f (x k) + ∇ P.f xStar) -
              (P.jacobianHTranspose (x k) (lam k) - P.jacobianHTranspose xStar (lam k)) := by
            rw [hlin_eq k, hstat_star]; abel
    rwa [hvec_eq] at hbound
  have hlam_lim : Tendsto lam atTop (𝓝 lamStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ le_add_of_nonneg_right (norm_nonneg (μ k - μStar))) hdiff_tend
  have hμ_lim : Tendsto μ atTop (𝓝 μStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (norm_nonneg (lam k - lamStar))) hdiff_tend
  have hμ_eq_pasa : ∀ qStar : ℝ, P.pasaMultiplier hne qStar lamStar xStar 1 = μStar :=
      fun qStar ↦ by
    have hg_star : ∇ (fun z ↦ P.augLagrangian qStar z lamStar) xStar =
        -WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) := by
      rw [P.gradient_augLagrangian qStar lamStar hfDiffStar hhDiffStar, hhStar0, smul_zero,
        add_zero]
      calc ∇ P.f xStar + P.jacobianHTranspose xStar lamStar
          = ∇ P.f xStar + (P.jacobianHTranspose xStar lamStar +
              WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp)) -
              WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) := by abel
        _ = -WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) := by rw [hstat_star]; abel
    have hproj_star : P.pasaProj hne qStar lamStar xStar 1 = xStar := by
      rw [pasaProj_def, eq_comm,
        GameTheory.eq_hilbertProjection_iff hne P.isClosed_omega.isComplete P.convex_omega]
      refine ⟨hxStar, fun w hw ↦ ?_⟩
      have hsub : (xStar - (1 : ℝ) • ∇ (fun z ↦ P.augLagrangian qStar z lamStar) xStar) - xStar =
          WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) := by
        rw [one_smul, hg_star]; abel
      rw [hsub]
      calc ⟪WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp), w - xStar⟫_ℝ
          = ⟪w - xStar, WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp)⟫_ℝ := real_inner_comm _ _
        _ = ⟪P.matCLM (w - xStar), μStar⟫_ℝ := (P.inner_matCLM _ _).symm
        _ = ⟪P.r w - P.r xStar, μStar⟫_ℝ := by rw [P.matCLM_apply, P.r_sub_r]
        _ = ⟪μStar, P.r w⟫_ℝ - ⟪μStar, P.r xStar⟫_ℝ := by
              rw [inner_sub_left, real_inner_comm (P.r w) μStar,
                real_inner_comm (P.r xStar) μStar]
        _ ≤ 0 := by
              have hrstar : ⟪μStar, P.r xStar⟫_ℝ = 0 := by
                rw [EuclideanSpace.inner_eq_star_dotProduct]
                simp only [star_trivial, dotProduct]
                exact Finset.sum_eq_zero fun j _ ↦
                  ((P.isKKT_iff _ _ _).1 hkkt_star).2.2.2.2 j
              rw [hrstar, sub_zero]
              exact P.inner_mu_r_nonpos_of_mem_domainD0
                ((P.mem_domainD0_iff (x := w) (lam := lamStar) (μ := μStar)).2 ⟨hw, hμStar_nn⟩)
    let μ' := P.pasaMultiplier hne qStar lamStar xStar 1
    have hμ'_supp : ∀ j, j ∉ P.activeSet xStar → μ' j = 0 := fun j hj ↦ by
      have hcs := P.pasaMultiplier_compl_slackness hne qStar lamStar xStar 1 j
      rw [hproj_star] at hcs
      exact (mul_eq_zero.1 hcs).resolve_right hj
    have hμ'_stat := P.pasaMultiplier_stationarity hne qStar lamStar xStar 1
    rw [hproj_star, sub_self, zero_add, one_smul, hg_star] at hμ'_stat
    have hdiff_at : P.jacobianHTranspose xStar 0 +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (μ' - μStar).ofLp) = 0 := by
      rw [P.jacobianHTranspose_zero, zero_add]
      have hsub : WithLp.toLp 2 (P.Aᵀ *ᵥ (μ' - μStar).ofLp) =
          -WithLp.toLp 2 (P.Aᵀ *ᵥ μStar.ofLp) + WithLp.toLp 2 (P.Aᵀ *ᵥ μ'.ofLp) := by
        ext j; simp [Matrix.mulVec_sub]; ring
      rwa [hsub]
    have hsupp_sub : ∀ j, j ∉ P.activeSet xStar → (μ' - μStar) j = 0 := fun j hj ↦ by
      simp [hμ'_supp j hj, hμStar_supp j hj]
    exact sub_eq_zero.1
      ((P.hasLICQ_iff_forall_eq_zero xStar).1 hlicq 0 (μ' - μStar) hsupp_sub hdiff_at).2
  refine ⟨lamStar, hlam_lim, fun qStar ↦ hμ_eq_pasa qStar ▸ hμ_lim,
    fun qStar ↦ hμ_eq_pasa qStar ▸ hkkt_star, fun qStar ↦ ?_, herr1_lim, herr0_lim⟩
  rw [hμ_eq_pasa qStar]
  exact ⟨(P.error1_eq_zero_iff _ _ _).2 hkkt_star,
    (P.error0_eq_zero_iff (P.mem_domainD0_iff.2 ⟨hxStar, hμStar_nn⟩)).2 hkkt_star⟩

/-- Subsequential KKT global convergence for safeguarded augmented-Lagrangian updates
`lam k = projBox (-lamBar) lamBar (lamPrev k) + (2 * q k) • P.h (x k)`. -/
theorem tendsto_error0_error1_of_augLag_subseq (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamPrev lam : ℕ → EuclideanSpace ℝ (Fin ℓ)} {q : ℕ → ℝ} {lamBar θ : ℝ} {φ : ℕ → ℕ}
    (hlamBar : 0 ≤ lamBar)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hx : ∀ k, x k ∈ P.omega)
    (hlam : ∀ k, lam k = projBox (-lamBar) lamBar (lamPrev k) + (2 * q k) • P.h (x k))
    (hq : Tendsto q atTop atTop)
    (hem : ∀ k, P.errorMult0 (x k) (lam k)
      (P.pasaMultiplier hne (q k) (projBox (-lamBar) lamBar (lamPrev k)) (x k) 1) ≤
      θ * P.errorCon (x k))
    (hφ : StrictMono φ)
    (hxLim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hlicq : P.HasLICQ xStar) :
    ∃ lamStar : EuclideanSpace ℝ (Fin ℓ),
      Tendsto (lam ∘ φ) atTop (𝓝 lamStar) ∧
      (∀ qStar : ℝ, Tendsto
        (fun k ↦ P.pasaMultiplier hne (q (φ k)) (projBox (-lamBar) lamBar (lamPrev (φ k)))
          (x (φ k)) 1)
        atTop (𝓝 (P.pasaMultiplier hne qStar lamStar xStar 1))) ∧
      (∀ qStar : ℝ, P.IsKKT xStar lamStar (P.pasaMultiplier hne qStar lamStar xStar 1)) ∧
      (∀ qStar : ℝ,
        P.error1 xStar lamStar (P.pasaMultiplier hne qStar lamStar xStar 1) = 0 ∧
        P.error0 xStar lamStar (P.pasaMultiplier hne qStar lamStar xStar 1) = 0) ∧
      Tendsto (fun k ↦ P.error1 (x (φ k)) (lam (φ k))
        (P.pasaMultiplier hne (q (φ k)) (projBox (-lamBar) lamBar (lamPrev (φ k))) (x (φ k)) 1))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ P.error0 (x (φ k)) (lam (φ k))
        (P.pasaMultiplier hne (q (φ k)) (projBox (-lamBar) lamBar (lamPrev (φ k))) (x (φ k)) 1))
        atTop (𝓝 0) :=
  P.tendsto_error0_error1_of_augLag_seq hne hf hh (fun k ↦ hx (φ k)) hxLim hlicq
    ⟨Real.sqrt ℓ * lamBar, fun k ↦ norm_projBox_le hlamBar (lamPrev (φ k))⟩
    (fun k ↦ hlam (φ k)) (hq.comp hφ.tendsto_atTop) (fun k ↦ hem (φ k))

/-- Compactness corollary: when `P.omega` is compact and every cluster point of `{x_k}` satisfies
`P.HasLICQ`, `{x_k}` admits a convergent subsequence along which `E_1` and `E_0` converge to `0` at
a KKT point `(xStar, lamStar, μ(xStar, 1))`. -/
theorem exists_subseq_error0_error1_eq_zero_of_isCompact (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (hcomp : IsCompact P.omega)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lamPrev lam : ℕ → EuclideanSpace ℝ (Fin ℓ)}
    {q : ℕ → ℝ} {lamBar θ : ℝ}
    (hlamBar : 0 ≤ lamBar)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hx : ∀ k, x k ∈ P.omega)
    (hlam : ∀ k, lam k = projBox (-lamBar) lamBar (lamPrev k) + (2 * q k) • P.h (x k))
    (hq : Tendsto q atTop atTop)
    (hem : ∀ k, P.errorMult0 (x k) (lam k)
      (P.pasaMultiplier hne (q k) (projBox (-lamBar) lamBar (lamPrev k)) (x k) 1) ≤
      θ * P.errorCon (x k))
    (hlicq : ∀ xStar ∈ P.omega, MapClusterPt xStar atTop x → P.HasLICQ xStar) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin ℓ)) (φ : ℕ → ℕ),
      xStar ∈ P.omega ∧ StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧
      Tendsto (lam ∘ φ) atTop (𝓝 lamStar) ∧
      P.IsKKT xStar lamStar (P.pasaMultiplier hne 0 lamStar xStar 1) ∧
      P.error1 xStar lamStar (P.pasaMultiplier hne 0 lamStar xStar 1) = 0 ∧
      P.error0 xStar lamStar (P.pasaMultiplier hne 0 lamStar xStar 1) = 0 ∧
      Tendsto (fun k ↦ P.error1 (x (φ k)) (lam (φ k))
        (P.pasaMultiplier hne (q (φ k)) (projBox (-lamBar) lamBar (lamPrev (φ k))) (x (φ k)) 1))
        atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar, φ, hφ, hxLim⟩ := hcomp.tendsto_subseq hx
  have hclus : MapClusterPt xStar atTop x :=
    hxLim.mapClusterPt.of_comp hφ.tendsto_atTop
  obtain ⟨lamStar, hlamLim, -, hkkt, herr0, herr1Lim, -⟩ :=
    P.tendsto_error0_error1_of_augLag_subseq hne hlamBar hf hh hx hlam hq hem hφ hxLim
      (hlicq xStar hxStar hclus)
  exact ⟨xStar, lamStar, φ, hxStar, hφ, hxLim, hlamLim, hkkt 0, (herr0 0).1, (herr0 0).2, herr1Lim⟩

end NLProblem

end Papers.arxiv_2107_07479
