module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Modified Constricted Conjugate Gradient Algorithm and Line Search

Formalization of Section 3 of Zhenyue Zhang and Bingjie Li, *Exterior Point Method for Completely
Positive Factorization* (`arXiv:2102.08048v1`), on universe-polymorphic real inner product spaces
coupled to `Optimization.SatisfiesArmijo`, `Optimization.SatisfiesWeakWolfe`, and
`Optimization.SatisfiesStrongWolfe` from `PaperLib.Optimization.FirstOrder.WolfeLineSearch`.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.08048».ncgNextPoint`, `ncgNextDir`, `betaFR`, `betaPRP`, `betaMPRP`,
  `betaMMPRP`, `mmprpMu`, `inner_ncgNextDir_betaMPRP_le`, `inner_ncgNextDir_betaMMPRP_le`,
  `norm_ncgNextDir_betaMMPRP_le`, `inner_ncgNextDir_betaMMPRP_le_neg_mmprpMu`: conjugate gradient
  formulas (`§3.1–3.2`), MPRP descent, and Lemma 4 (`\label{lma:sdc}`).
- `Papers.«arxiv-2102.08048».IsMMPRPTrajectory`, `isMMPRPTrajectory_of_forall_strongWolfe`,
  `conv_CG_monotone_and_liminf`, `conv_CG_tendsto_zero_of_uniformContinuousOn`,
  `conv_CG_tendsto_zero_of_isBounded_sublevel`,
  `not_conv_CG_tendsto_zero_unbounded_counterexample`: Theorem 5 (`\label{conv_CG}`) and smooth
  `ContDiff ℝ (⊤ : ℕ∞)` bounded-below `EuclideanSpace ℝ (Fin 2)` counterexample.
- `Papers.«arxiv-2102.08048».armijoSupStep`, `satisfiesWeakWolfe_armijoSupStep`,
  `IsLineSearchBracket`, `lineSearchBracket_slope_gt`, `lineSearchQuadInterp`,
  `lineSearchQuadMin`, `lineSearchMinDerivRatio`, `lineSearchQuadMin_bounds`, `lineSearchEta`,
  `safeguardedTrial`, `shrinkBracket`, `shrinkBracket_preserves`,
  `exists_initRightEndpoint_pow_two`, `exists_finite_iter_safeguardedTrial_satisfiesWeakWolfe`,
  `exists_finite_iter_line_satisfiesWeakWolfe`: Section 3.2 safeguarded quadratic-interpolation
  line search and finite-termination lemma.

## Formalization Notes

- In Theorem 5 (`\label{conv_CG}`), full convergence `∇φ(x_k) → 0` requires uniform continuity of
  `∇φ` on `{x : φ(x) ≤ φ(x_0)}` (automatic in finite dimensions when the sublevel set is bounded,
  e.g. for the paper's coercive exterior point objective); otherwise `liminf ‖∇φ(x_k)‖ = 0` holds
  unconditionally while `∇φ(x_k) → 0` fails (`not_conv_CG_tendsto_zero_unbounded_counterexample`).
-/

public section

namespace Papers.arxiv_2102_08048

open Filter Set Metric
open scoped InnerProductSpace Topology

/-! ### Section 3.1 & 3.2: Conjugate Gradient Update Formulas & Lemma 4 -/

section CGFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Next iterate `x + α • d` of a nonlinear conjugate gradient step. -/
def ncgNextPoint (x d : E) (α : ℝ) : E := x + α • d
theorem ncgNextPoint_def (x d : E) (α : ℝ) : ncgNextPoint x d α = x + α • d := by rfl
@[simp, grind =]
theorem ncgNextPoint_apply (x d : E) (α : ℝ) : ncgNextPoint x d α = x + α • d := by rfl

/-- Updated search direction `-gNext + β • d` of a nonlinear conjugate gradient step. -/
def ncgNextDir (gNext d : E) (β : ℝ) : E := -gNext + β • d
theorem ncgNextDir_def (gNext d : E) (β : ℝ) : ncgNextDir gNext d β = -gNext + β • d := by rfl
@[simp, grind =]
theorem ncgNextDir_apply (gNext d : E) (β : ℝ) : ncgNextDir gNext d β = -gNext + β • d := by rfl

/-- Fletcher–Reeves conjugate gradient parameter `‖gNext‖² / ‖g‖²`. -/
noncomputable def betaFR (g gNext : E) : ℝ := ‖gNext‖ ^ 2 / ‖g‖ ^ 2
omit [InnerProductSpace ℝ E] in
theorem betaFR_def (g gNext : E) : betaFR g gNext = ‖gNext‖ ^ 2 / ‖g‖ ^ 2 := by rfl
omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem betaFR_apply (g gNext : E) : betaFR g gNext = ‖gNext‖ ^ 2 / ‖g‖ ^ 2 := by rfl

/-- Polak–Ribière–Polyak conjugate gradient parameter `⟪gNext, gNext - g⟫ / ‖g‖²`. -/
noncomputable def betaPRP (g gNext : E) : ℝ := ⟪gNext, gNext - g⟫_ℝ / ‖g‖ ^ 2
theorem betaPRP_def (g gNext : E) : betaPRP g gNext = ⟪gNext, gNext - g⟫_ℝ / ‖g‖ ^ 2 := by rfl
@[simp, grind =]
theorem betaPRP_apply (g gNext : E) : betaPRP g gNext = ⟪gNext, gNext - g⟫_ℝ / ‖g‖ ^ 2 := by rfl

/-- Modified Polak–Ribière–Polyak parameter `β^MPRP`. -/
noncomputable def betaMPRP (ν : ℝ) (g gNext d : E) : ℝ :=
  betaPRP g gNext - min (betaPRP g gNext) (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 4 * ⟪gNext, d⟫_ℝ)
theorem betaMPRP_def (ν : ℝ) (g gNext d : E) :
    betaMPRP ν g gNext d =
      betaPRP g gNext - min (betaPRP g gNext) (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 4 * ⟪gNext, d⟫_ℝ) := by
  rfl

/-- Algebraic positive-part representation of `betaMPRP`. -/
theorem betaMPRP_eq_max (ν : ℝ) (g gNext d : E) :
    betaMPRP ν g gNext d =
      max (⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ / ‖g‖ ^ 2) 0 := by
  rw [betaMPRP_def, betaPRP_apply]
  by_cases hg : ‖g‖ = 0
  · simp [hg]
  · rw [show ⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ / ‖g‖ ^ 2 =
        ⟪gNext, gNext - g⟫_ℝ / ‖g‖ ^ 2 - ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 4 * ⟪gNext, d⟫_ℝ by
      rw [inner_sub_right, inner_smul_right]; field_simp [hg]]
    rcases le_total (⟪gNext, gNext - g⟫_ℝ / ‖g‖ ^ 2)
        (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 4 * ⟪gNext, d⟫_ℝ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- `betaMPRP` is always nonnegative. -/
theorem betaMPRP_nonneg (ν : ℝ) (g gNext d : E) : 0 ≤ betaMPRP ν g gNext d := by
  rw [betaMPRP_eq_max]; exact le_max_right _ _

/-- MPRP sufficient-descent inequality: for `ν > 0`,
`⟪ncgNextDir gNext d (betaMPRP ν g gNext d), gNext⟫ ≤ -(1 - 1 / (4 * ν)) * ‖gNext‖²`. -/
theorem inner_ncgNextDir_betaMPRP_le {ν : ℝ} (hν : 0 < ν) (g gNext d : E) :
    ⟪ncgNextDir gNext d (betaMPRP ν g gNext d), gNext⟫_ℝ ≤ -(1 - 1 / (4 * ν)) * ‖gNext‖ ^ 2 := by
  rw [ncgNextDir_apply, inner_add_left, inner_neg_left, inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  set β := betaMPRP ν g gNext d
  have hβ_eq : β = max (⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ / ‖g‖ ^ 2) 0 :=
    betaMPRP_eq_max ν g gNext d
  by_cases hβ0 : β = 0
  · rw [hβ0, zero_mul, add_zero]; linarith [show 0 ≤ 1 / (4 * ν) * ‖gNext‖ ^ 2 by positivity]
  · have hg : ‖g‖ ≠ 0 := fun h0 ↦ hβ0 (by simpa [h0] using hβ_eq)
    have hpos : 0 < ⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ / ‖g‖ ^ 2 := by
      by_contra hle; push Not at hle; exact hβ0 (hβ_eq.trans (max_eq_right hle))
    have hβ_val :
        β = ⟪gNext, gNext - g⟫_ℝ / ‖g‖ ^ 2 - ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 4 * ⟪d, gNext⟫_ℝ := by
      rw [hβ_eq, max_eq_left hpos.le, inner_sub_right, inner_smul_right, real_inner_comm gNext d]
      field_simp [hg]
    have hcs : ⟪gNext, gNext - g⟫_ℝ * ⟪d, gNext⟫_ℝ ≤ ‖gNext‖ * ‖gNext - g‖ * |⟪d, gNext⟫_ℝ| :=
      (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm gNext _) (abs_nonneg _)
    set t : ℝ := ‖gNext - g‖ * |⟪d, gNext⟫_ℝ| / ‖g‖ ^ 2
    have hsq_compl : ‖gNext‖ * t - ν * t ^ 2 ≤ 1 / (4 * ν) * ‖gNext‖ ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith : (0 : ℝ) < 4 * ν)]
      nlinarith [sq_nonneg (2 * ν * t - ‖gNext‖)]
    have h1 : β * ⟪d, gNext⟫_ℝ = ⟪gNext, gNext - g⟫_ℝ * ⟪d, gNext⟫_ℝ / ‖g‖ ^ 2 - ν * t ^ 2 := by
      rw [hβ_val]; simp only [t]; field_simp [hg]; rw [sq_abs]; ring
    linarith [(div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq
      (by simp only [t]; ring : (‖gNext‖ * ‖gNext - g‖ * |⟪d, gNext⟫_ℝ|) / ‖g‖ ^ 2 = ‖gNext‖ * t)]

/-- Further-modified Polak–Ribière–Polyak parameter `β_k` (`\label{MMPRP}`). -/
noncomputable def betaMMPRP (ν κ : ℝ) (g gNext d : E) : ℝ :=
  min (max (⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ) 0 / ‖g‖ ^ 2)
    (κ * ‖gNext‖ / ‖d‖)
theorem betaMMPRP_def (ν κ : ℝ) (g gNext d : E) :
    betaMMPRP ν κ g gNext d =
      min (max (⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ) 0 / ‖g‖ ^ 2)
        (κ * ‖gNext‖ / ‖d‖) := by rfl

/-- Equivalence of the first branch of `betaMMPRP` with `betaMPRP`. -/
theorem betaMMPRP_eq_min_betaMPRP (ν κ : ℝ) (g gNext d : E) :
    betaMMPRP ν κ g gNext d = min (betaMPRP ν g gNext d) (κ * ‖gNext‖ / ‖d‖) := by
  rw [betaMMPRP_def, betaMPRP_eq_max]; congr 1
  by_cases hg : ‖g‖ = 0
  · simp [hg]
  · have hpos : 0 < ‖g‖ ^ 2 := sq_pos_of_ne_zero hg
    rcases le_total (⟪gNext, gNext - g - (ν * ‖gNext - g‖ ^ 2 / ‖g‖ ^ 2) • d⟫_ℝ) 0 with h | h
    · rw [max_eq_right h, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hpos.le)]
    · rw [max_eq_left h, max_eq_left (div_nonneg h hpos.le)]

theorem betaMMPRP_nonneg {ν κ : ℝ} (hκ : 0 ≤ κ) (g gNext d : E) :
    0 ≤ betaMMPRP ν κ g gNext d := by
  rw [betaMMPRP_eq_min_betaMPRP]; exact le_min (betaMPRP_nonneg ν g gNext d) (by positivity)
theorem betaMMPRP_le_betaMPRP (ν κ : ℝ) (g gNext d : E) :
    betaMMPRP ν κ g gNext d ≤ betaMPRP ν g gNext d := by
  rw [betaMMPRP_eq_min_betaMPRP]; exact min_le_left _ _
theorem betaMMPRP_le_cap (ν κ : ℝ) (g gNext d : E) :
    betaMMPRP ν κ g gNext d ≤ κ * ‖gNext‖ / ‖d‖ := by
  rw [betaMMPRP_eq_min_betaMPRP]; exact min_le_right _ _

/-- Sufficient-descent constant `μ = (4 * ν - 1) / (4 * ν * (1 + κ))`. -/
noncomputable def mmprpMu (ν κ : ℝ) : ℝ := (4 * ν - 1) / (4 * ν * (1 + κ))
theorem mmprpMu_def (ν κ : ℝ) : mmprpMu ν κ = (4 * ν - 1) / (4 * ν * (1 + κ)) := by rfl
@[simp, grind =]
theorem mmprpMu_apply (ν κ : ℝ) : mmprpMu ν κ = (4 * ν - 1) / (4 * ν * (1 + κ)) := by rfl
theorem mmprpMu_pos {ν κ : ℝ} (hν : 1 / 4 < ν) (hκ : 0 ≤ κ) : 0 < mmprpMu ν κ := by
  rw [mmprpMu_apply]; exact div_pos (by linarith) (by nlinarith)

/-- First part of Lemma 4: quadratic sufficient-descent bound for `betaMMPRP`. -/
theorem inner_ncgNextDir_betaMMPRP_le {ν κ : ℝ} (hν : 1 / 4 < ν) (hκ : 0 ≤ κ) (g gNext d : E) :
    ⟪ncgNextDir gNext d (betaMMPRP ν κ g gNext d), gNext⟫_ℝ ≤
      -((4 * ν - 1) / (4 * ν)) * ‖gNext‖ ^ 2 := by
  have hν0 : 0 < ν := by linarith
  set β := betaMMPRP ν κ g gNext d; set βt := betaMPRP ν g gNext d
  have hβ_nonneg : 0 ≤ β := betaMMPRP_nonneg hκ g gNext d
  have hβ_le : β ≤ βt := betaMMPRP_le_betaMPRP ν κ g gNext d
  by_cases hβt0 : βt = 0
  · rw [ncgNextDir_apply, le_antisymm (hβt0 ▸ hβ_le) hβ_nonneg, zero_smul, add_zero,
      inner_neg_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖gNext‖, (div_le_one (by linarith : (0 : ℝ) < 4 * ν)).mpr
      (by linarith : 4 * ν - 1 ≤ 4 * ν)]
  · have hβt_pos : 0 < βt := lt_of_le_of_ne (betaMPRP_nonneg ν g gNext d) (Ne.symm hβt0)
    set r : ℝ := β / βt
    have hr0 : 0 ≤ r := div_nonneg hβ_nonneg hβt_pos.le
    have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one hβt_pos).mpr hβ_le)
    have hβ_eq : β = r * βt := by simp only [r]; field_simp [hβt_pos.ne']
    have hd_decomp : ncgNextDir gNext d β = r • ncgNextDir gNext d βt + (r - 1) • gNext := by
      rw [ncgNextDir_apply, ncgNextDir_apply, hβ_eq, smul_add, smul_neg, mul_smul]; module
    rw [hd_decomp, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 := mul_le_mul_of_nonneg_left (inner_ncgNextDir_betaMPRP_le hν0 g gNext d) hr0
    have h3 : 0 ≤ (1 - r) * (1 / (4 * ν)) * ‖gNext‖ ^ 2 := by positivity
    have halg : r * (-(1 - 1 / (4 * ν)) * ‖gNext‖ ^ 2) + (r - 1) * ‖gNext‖ ^ 2 +
        (1 - r) * (1 / (4 * ν)) * ‖gNext‖ ^ 2 = -((4 * ν - 1) / (4 * ν)) * ‖gNext‖ ^ 2 := by
      field_simp [hν0.ne']; ring
    linarith

/-- Second part of Lemma 4: direction-norm upper bound `‖dNext‖ ≤ (1 + κ) * ‖gNext‖`. -/
theorem norm_ncgNextDir_betaMMPRP_le {ν κ : ℝ} (hκ : 0 ≤ κ) (g gNext d : E) :
    ‖ncgNextDir gNext d (betaMMPRP ν κ g gNext d)‖ ≤ (1 + κ) * ‖gNext‖ := by
  rw [ncgNextDir_apply]
  have htri : ‖-gNext + betaMMPRP ν κ g gNext d • d‖ ≤
      ‖gNext‖ + betaMMPRP ν κ g gNext d * ‖d‖ :=
    (norm_add_le _ _).trans <| by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (betaMMPRP_nonneg hκ g gNext d)]
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0, mul_zero, add_zero] at htri; nlinarith [norm_nonneg gNext]
  · linarith [(mul_le_mul_of_nonneg_right (betaMMPRP_le_cap ν κ g gNext d) (norm_nonneg d)).trans
      (div_mul_cancel₀ _ hd0).le]

/-- Lemma 4 (`\label{lma:sdc}`): stronger sufficient-descent inequality
`⟪dNext, gNext⟫ ≤ -mmprpMu ν κ * ‖dNext‖ * ‖gNext‖` for `betaMMPRP`. -/
theorem inner_ncgNextDir_betaMMPRP_le_neg_mmprpMu {ν κ : ℝ} (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (g gNext d : E) :
    ⟪ncgNextDir gNext d (betaMMPRP ν κ g gNext d), gNext⟫_ℝ ≤
      -mmprpMu ν κ * ‖ncgNextDir gNext d (betaMMPRP ν κ g gNext d)‖ * ‖gNext‖ := by
  have h1 := inner_ncgNextDir_betaMMPRP_le hν hκ g gNext d
  have h2 := mul_le_mul_of_nonneg_right (norm_ncgNextDir_betaMMPRP_le (ν := ν) hκ g gNext d)
    (norm_nonneg gNext)
  have hmul := mul_le_mul_of_nonneg_left (by nlinarith :
    ‖ncgNextDir gNext d (betaMMPRP ν κ g gNext d)‖ * ‖gNext‖ ≤ (1 + κ) * ‖gNext‖ ^ 2)
    (mmprpMu_pos hν hκ).le
  have heq : mmprpMu ν κ * ((1 + κ) * ‖gNext‖ ^ 2) = ((4 * ν - 1) / (4 * ν)) * ‖gNext‖ ^ 2 := by
    rw [mmprpMu_apply]
    field_simp [(by linarith : (0 : ℝ) < 1 + κ).ne', (by linarith : (4 : ℝ) * ν ≠ 0)]
  linarith

/-- At initialization `d₀ = -g₀`, the stronger sufficient-descent inequality holds. -/
theorem inner_neg_self_le_neg_mmprpMu {ν κ : ℝ} (hν : 1 / 4 < ν) (hκ : 0 ≤ κ) (g0 : E) :
    ⟪-g0, g0⟫_ℝ ≤ -mmprpMu ν κ * ‖-g0‖ * ‖g0‖ := by
  rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_neg]
  have hmu_le : mmprpMu ν κ ≤ 1 := by
    rw [mmprpMu_apply, div_le_one (by nlinarith : 0 < 4 * ν * (1 + κ))]; nlinarith
  nlinarith [sq_nonneg ‖g0‖]

end CGFormulas

/-! ### Section 3.3: Theorem 5 (Global Convergence Analysis) -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional derivative of `t ↦ φ (x + t • d)` from an explicit gradient map `g`. -/
theorem hasDerivAt_line_of_hasFDerivAt {φ : E → ℝ} {g : E → E}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (x d : E) (t : ℝ) :
    HasDerivAt (fun α : ℝ ↦ φ (x + α • d)) ⟪g (x + t • d), d⟫_ℝ t := by
  have hray : HasDerivAt (fun α : ℝ ↦ x + α • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (hg (x + t • d)).comp_hasDerivAt t hray

/-- An MMPRP nonlinear conjugate gradient trajectory `(x, d, α)` with weak Wolfe step sizes at
every non-stationary iterate (and stationary steps `α k = 0` when `g (x k) = 0`). -/
def IsMMPRPTrajectory (φ : E → ℝ) (g : E → E) (ρ σ ν κ : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) : Prop :=
  d 0 = -g (x 0) ∧
    (∀ k, (g (x k) ≠ 0 → Optimization.SatisfiesWeakWolfe (fun t ↦ φ (x k + t • d k)) ρ σ (α k)) ∧
      (g (x k) = 0 → α k = 0)) ∧
    (∀ k, x (k + 1) = ncgNextPoint (x k) (d k) (α k)) ∧
    (∀ k, d (k + 1) = ncgNextDir (g (x (k + 1))) (d k)
      (betaMMPRP ν κ (g (x k)) (g (x (k + 1))) (d k)))
theorem isMMPRPTrajectory_def (φ : E → ℝ) (g : E → E) (ρ σ ν κ : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) :
    IsMMPRPTrajectory φ g ρ σ ν κ x d α =
      (d 0 = -g (x 0) ∧
        (∀ k, (g (x k) ≠ 0 →
            Optimization.SatisfiesWeakWolfe (fun t ↦ φ (x k + t • d k)) ρ σ (α k)) ∧
          (g (x k) = 0 → α k = 0)) ∧
        (∀ k, x (k + 1) = ncgNextPoint (x k) (d k) (α k)) ∧
        (∀ k, d (k + 1) = ncgNextDir (g (x (k + 1))) (d k)
          (betaMMPRP ν κ (g (x k)) (g (x (k + 1))) (d k)))) := by rfl
@[simp, grind =]
theorem isMMPRPTrajectory_iff (φ : E → ℝ) (g : E → E) (ρ σ ν κ : ℝ) (x d : ℕ → E) (α : ℕ → ℝ) :
    IsMMPRPTrajectory φ g ρ σ ν κ x d α ↔
      d 0 = -g (x 0) ∧
        (∀ k, (g (x k) ≠ 0 →
            Optimization.SatisfiesWeakWolfe (fun t ↦ φ (x k + t • d k)) ρ σ (α k)) ∧
          (g (x k) = 0 → α k = 0)) ∧
        (∀ k, x (k + 1) = ncgNextPoint (x k) (d k) (α k)) ∧
        (∀ k, d (k + 1) = ncgNextDir (g (x (k + 1))) (d k)
          (betaMMPRP ν κ (g (x k)) (g (x (k + 1))) (d k))) := Iff.rfl

/-- Constructor for an MMPRP trajectory when weak Wolfe holds at every step `k`. -/
theorem isMMPRPTrajectory_of_forall_weakWolfe {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ}
    {x d : ℕ → E} {α : ℕ → ℝ} (hd0 : d 0 = -g (x 0))
    (hww : ∀ k, Optimization.SatisfiesWeakWolfe (fun t ↦ φ (x k + t • d k)) ρ σ (α k))
    (hgnz : ∀ k, g (x k) ≠ 0) (hx : ∀ k, x (k + 1) = ncgNextPoint (x k) (d k) (α k))
    (hd : ∀ k, d (k + 1) = ncgNextDir (g (x (k + 1))) (d k)
      (betaMMPRP ν κ (g (x k)) (g (x (k + 1))) (d k))) :
    IsMMPRPTrajectory φ g ρ σ ν κ x d α :=
  ⟨hd0, fun k ↦ ⟨fun _ ↦ hww k, fun h0 ↦ absurd h0 (hgnz k)⟩, hx, hd⟩

/-- Constructor for an MMPRP trajectory when strong Wolfe (`Optimization.SatisfiesStrongWolfe`)
holds at every step `k` (`\label{wolfe3}`). -/
theorem isMMPRPTrajectory_of_forall_strongWolfe {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ}
    {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (hd0 : d 0 = -g (x 0))
    (hsw : ∀ k, Optimization.SatisfiesStrongWolfe (fun t ↦ φ (x k + t • d k)) ρ σ (α k))
    (hgnz : ∀ k, g (x k) ≠ 0)
    (hx : ∀ k, x (k + 1) = ncgNextPoint (x k) (d k) (α k))
    (hd : ∀ k, d (k + 1) = ncgNextDir (g (x (k + 1))) (d k)
      (betaMMPRP ν κ (g (x k)) (g (x (k + 1))) (d k))) :
    IsMMPRPTrajectory φ g ρ σ ν κ x d α := by
  refine isMMPRPTrajectory_of_forall_weakWolfe hd0 (fun k ↦ (hsw k).satisfiesWeakWolfe ?_)
    hgnz hx hd
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ φ (x k + t • d k)) ⟪g (x k), d k⟫_ℝ 0 := by
    simpa using hasDerivAt_line_of_hasFDerivAt hg (x k) (d k) 0
  rw [hderiv0.deriv, real_inner_comm]
  have hsdc : ⟪d k, g (x k)⟫_ℝ ≤ -mmprpMu ν κ * ‖d k‖ * ‖g (x k)‖ := by
    cases k with
    | zero => rw [hd0]; exact inner_neg_self_le_neg_mmprpMu hν hκ (g (x 0))
    | succ m => rw [hd m]; exact inner_ncgNextDir_betaMMPRP_le_neg_mmprpMu hν hκ _ _ _
  linarith [mul_nonneg (mul_nonneg (mmprpMu_pos hν hκ).le (norm_nonneg (d k)))
    (norm_nonneg (g (x k)))]

private lemma trajectory_sdc {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hν : 1 / 4 < ν) (hκ : 0 ≤ κ) (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) (k : ℕ) :
    ⟪d k, g (x k)⟫_ℝ ≤ -mmprpMu ν κ * ‖d k‖ * ‖g (x k)‖ := by
  rcases htraj with ⟨hd0, _, _, hd⟩; cases k with
  | zero => rw [hd0]; exact inner_neg_self_le_neg_mmprpMu hν hκ (g (x 0))
  | succ m => rw [hd m]; exact inner_ncgNextDir_betaMMPRP_le_neg_mmprpMu hν hκ _ _ _

private lemma trajectory_step_decrease {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ}
    {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hρ : 0 < ρ) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) (k : ℕ) :
    φ (x (k + 1)) - φ (x k) ≤ -ρ * mmprpMu ν κ * (‖g (x k)‖ * ‖x (k + 1) - x k‖) := by
  have hsdc := trajectory_sdc hν hκ htraj k; rcases htraj with ⟨_, hstep, hx, _⟩
  have hdiff : x (k + 1) - x k = α k • d k := by
    rw [hx k, ncgNextPoint_apply, add_sub_cancel_left]
  by_cases hgk : g (x k) = 0
  · simp [hx k, ncgNextPoint_apply, (hstep k).2 hgk]
  · obtain ⟨hαpos, harm⟩ := (Optimization.satisfiesArmijo_iff_of_hasDerivAt
      (hasDerivAt_line_of_hasFDerivAt hg (x k) (d k) 0)).mp (((hstep k).1 hgk).satisfiesArmijo)
    simp only [zero_smul, add_zero] at harm
    rw [← ncgNextPoint_apply, ← hx k, real_inner_comm] at harm
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hαpos]
    linarith [mul_le_mul_of_nonneg_left hsdc (mul_pos hρ hαpos).le]

private lemma trajectory_curvature_grad_diff {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ}
    {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hσ : σ < 1) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) (k : ℕ) :
    (1 - σ) * mmprpMu ν κ * ‖g (x k)‖ ≤ ‖g (x (k + 1)) - g (x k)‖ := by
  have hsdc := trajectory_sdc hν hκ htraj k; rcases htraj with ⟨hd0_eq, hstep, hx, hd_rec⟩
  by_cases hgk : g (x k) = 0
  · rw [hgk, norm_zero, mul_zero]; exact norm_nonneg _
  · obtain ⟨_, _, hcurv⟩ := (Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt
      (hasDerivAt_line_of_hasFDerivAt hg (x k) (d k) 0)
      (hasDerivAt_line_of_hasFDerivAt hg (x k) (d k) (α k))).mp ((hstep k).1 hgk)
    simp only [zero_smul, add_zero] at hcurv; rw [← ncgNextPoint_apply, ← hx k] at hcurv
    have hdiff_inner : (1 - σ) * (-⟪g (x k), d k⟫_ℝ) ≤ ⟪g (x (k + 1)) - g (x k), d k⟫_ℝ := by
      rw [inner_sub_left]; linarith
    have hneg_inner : mmprpMu ν κ * ‖d k‖ * ‖g (x k)‖ ≤ -⟪g (x k), d k⟫_ℝ := by
      rw [real_inner_comm]; linarith
    have hcomb : (1 - σ) * mmprpMu ν κ * ‖g (x k)‖ * ‖d k‖ ≤
        ‖g (x (k + 1)) - g (x k)‖ * ‖d k‖ := by
      calc (1 - σ) * mmprpMu ν κ * ‖g (x k)‖ * ‖d k‖
          = (1 - σ) * (mmprpMu ν κ * ‖d k‖ * ‖g (x k)‖) := by ring
        _ ≤ (1 - σ) * (-⟪g (x k), d k⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hneg_inner (sub_nonneg.mpr hσ.le)
        _ ≤ ‖g (x (k + 1)) - g (x k)‖ * ‖d k‖ := hdiff_inner.trans (real_inner_le_norm _ _)
    have hdk_ne : ‖d k‖ ≠ 0 := fun hd0_norm ↦ by
      have hquad : ⟪d k, g (x k)⟫_ℝ ≤ -((4 * ν - 1) / (4 * ν)) * ‖g (x k)‖ ^ 2 := by
        cases k with
        | zero =>
          rw [hd0_eq, inner_neg_left, real_inner_self_eq_norm_sq]
          nlinarith [sq_nonneg ‖g (x 0)‖,
            (div_le_one (by linarith : (0 : ℝ) < 4 * ν)).mpr (by linarith : 4 * ν - 1 ≤ 4 * ν)]
        | succ m => rw [hd_rec m]; exact inner_ncgNextDir_betaMMPRP_le hν hκ _ _ _
      rw [norm_eq_zero.mp hd0_norm, inner_zero_left] at hquad
      nlinarith [div_pos (by linarith : (0 : ℝ) < 4 * ν - 1) (by linarith : (0 : ℝ) < 4 * ν),
        sq_pos_of_pos (norm_pos_iff.mpr hgk)]
    exact le_of_mul_le_mul_right hcomb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdk_ne))

private lemma trajectory_antitone_and_summable {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ}
    {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hbdd : BddBelow (Set.range φ))
    (hρ : 0 < ρ) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ) (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) :
    Antitone (fun k ↦ φ (x k)) ∧ Summable (fun k ↦ ‖g (x k)‖ * ‖x (k + 1) - x k‖) := by
  have hmu_pos : 0 < mmprpMu ν κ := mmprpMu_pos hν hκ
  have hdec := trajectory_step_decrease hg hρ hν hκ htraj
  have hanti : Antitone (fun k ↦ φ (x k)) := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdec k, show 0 ≤ ρ * mmprpMu ν κ * (‖g (x k)‖ * ‖x (k + 1) - x k‖) by positivity]
  rcases hbdd with ⟨M, hM⟩
  refine ⟨hanti, summable_of_sum_range_le (c := (φ (x 0) - M) / (ρ * mmprpMu ν κ))
    (fun _ ↦ by positivity) fun n ↦ ?_⟩
  rw [le_div_iff₀ (mul_pos hρ hmu_pos), mul_comm, Finset.mul_sum]
  have htel : ∑ k ∈ Finset.range n, (φ (x k) - φ (x (k + 1))) = φ (x 0) - φ (x n) := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
    (by linarith [hdec k] : ρ * mmprpMu ν κ * (‖g (x k)‖ * ‖x (k + 1) - x k‖) ≤
      φ (x k) - φ (x (k + 1))), hM ⟨x n, rfl⟩]

/-- Theorem 5 (unconditional part): along any MMPRP weak-Wolfe trajectory of a lower-bounded `C¹`
objective, `φ (x k)` is antitone and converges, `∑ ‖g (x k)‖ * ‖x (k + 1) - x k‖` converges, and
in a complete inner product space `liminf ‖g (x k)‖ = 0` unconditionally. -/
theorem conv_CG_monotone_and_liminf [CompleteSpace E]
    {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z)
    (hcont : Continuous g) (hbdd : BddBelow (Set.range φ))
    (hρ : 0 < ρ) (hσ : σ < 1) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) :
    Antitone (fun k ↦ φ (x k)) ∧
      (∃ L : ℝ, Tendsto (fun k ↦ φ (x k)) atTop (𝓝 L)) ∧
      Summable (fun k ↦ ‖g (x k)‖ * ‖x (k + 1) - x k‖) ∧
      Tendsto (fun k ↦ ‖g (x k)‖ * ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      liminf (fun k ↦ (‖g (x k)‖ : EReal)) atTop = 0 := by
  obtain ⟨hanti, hsum⟩ := trajectory_antitone_and_summable hg hbdd hρ hν hκ htraj
  have hbdd_seq : BddBelow (Set.range (fun k ↦ φ (x k))) := by
    rcases hbdd with ⟨M, hM⟩; exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM ⟨x k, rfl⟩⟩
  have hliminf0 : liminf (fun k ↦ (‖g (x k)‖ : EReal)) atTop = 0 := by
    refine le_antisymm ?_ (le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)))
    by_contra hpos; push Not at hpos
    rcases EReal.exists_between_coe_real hpos with ⟨ε, h0ε, hεlt⟩
    have hεpos : 0 < ε := EReal.coe_lt_coe_iff.mp h0ε
    rcases Filter.eventually_atTop.mp (eventually_lt_of_lt_liminf hεlt) with ⟨N, hN⟩
    have hsum_step : Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
      rw [← summable_nat_add_iff N]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((hsum.comp_injective (add_left_injective N)).mul_left ε⁻¹)
      have hge : ε ≤ ‖g (x (k + N))‖ :=
        (EReal.coe_lt_coe_iff.mp (hN (k + N) (Nat.le_add_left N k))).le
      calc ‖x (k + N + 1) - x (k + N)‖
          = ε⁻¹ * (ε * ‖x (k + N + 1) - x (k + N)‖) := by field_simp [hεpos.ne']
        _ ≤ ε⁻¹ * (‖g (x (k + N))‖ * ‖x (k + N + 1) - x (k + N)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge (norm_nonneg _))
              (inv_nonneg.mpr hεpos.le)
    obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_dist_le_of_summable (f := x) _
        (fun k ↦ by rw [dist_comm, dist_eq_norm]) hsum_step
    have hgx := (hcont.tendsto xStar).comp hxStar
    have hdiff_zero : Tendsto (fun k ↦ ‖g (x (k + 1)) - g (x k)‖) atTop (𝓝 0) := by
      simpa using ((hgx.comp (tendsto_add_atTop_nat 1)).sub hgx).norm
    have hmu_pos : 0 < mmprpMu ν κ := mmprpMu_pos hν hκ
    have hpos_c : 0 < (1 - σ) * mmprpMu ν κ * ε := by
      have : 0 < 1 - σ := sub_pos.mpr hσ; positivity
    rcases Filter.eventually_atTop.mp (hdiff_zero.eventually (gt_mem_nhds hpos_c)) with ⟨M0, hM0⟩
    let k := max N M0
    have hge : ε ≤ ‖g (x k)‖ := (EReal.coe_lt_coe_iff.mp (hN k (le_max_left N M0))).le
    linarith [hM0 k (le_max_right N M0), (mul_le_mul_of_nonneg_left hge
      (mul_nonneg (sub_nonneg.mpr hσ.le) hmu_pos.le)).trans
      (trajectory_curvature_grad_diff hg hσ hν hκ htraj k)]
  exact ⟨hanti, ⟨⨅ k, φ (x k), tendsto_atTop_ciInf hanti hbdd_seq⟩,
    hsum, hsum.tendsto_atTop_zero, hliminf0⟩

/-- Theorem 5 (full gradient convergence under uniform continuity on the sublevel set):
if `g` is uniformly continuous on `{z | φ z ≤ φ (x 0)}`, then `g (x k) → 0`. -/
theorem conv_CG_tendsto_zero_of_uniformContinuousOn
    {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hbdd : BddBelow (Set.range φ))
    (hunif : UniformContinuousOn g {z : E | φ z ≤ φ (x 0)})
    (hρ : 0 < ρ) (hσ : σ < 1) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) :
    Tendsto (fun k ↦ g (x k)) atTop (𝓝 0) := by
  obtain ⟨hanti, hsum⟩ := trajectory_antitone_and_summable hg hbdd hρ hν hκ htraj
  have hmu_pos : 0 < mmprpMu ν κ := mmprpMu_pos hν hκ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη_pos : 0 < (1 - σ) * mmprpMu ν κ * ε := by
    have : 0 < 1 - σ := sub_pos.mpr hσ; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif _ hη_pos
  rcases Filter.eventually_atTop.mp
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (mul_pos hε hδ_pos))) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_zero_right]; by_contra hge; push Not at hge
  have hstep_lt : ‖x (k + 1) - x k‖ < δ := by nlinarith [hN k hk, norm_nonneg (x (k + 1) - x k)]
  have hdist_g := hδ (x (k + 1)) (hanti (Nat.zero_le _)) (x k) (hanti (Nat.zero_le _))
    (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at hdist_g
  linarith [(mul_le_mul_of_nonneg_left hge (mul_nonneg (sub_nonneg.mpr hσ.le) hmu_pos.le)).trans
    (trajectory_curvature_grad_diff hg hσ hν hκ htraj k)]

/-- Theorem 5 (finite-dimensional bounded-sublevel corollary): if `E` is finite-dimensional and
the sublevel set `{z | φ z ≤ φ (x 0)}` is bounded, then `g (x k) → 0`. -/
theorem conv_CG_tendsto_zero_of_isBounded_sublevel [FiniteDimensional ℝ E]
    {φ : E → ℝ} {g : E → E} {ρ σ ν κ : ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hcont : Continuous g)
    (hbdd : BddBelow (Set.range φ)) (hbdd_sub : Bornology.IsBounded {z : E | φ z ≤ φ (x 0)})
    (hρ : 0 < ρ) (hσ : σ < 1) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    (htraj : IsMMPRPTrajectory φ g ρ σ ν κ x d α) :
    Tendsto (fun k ↦ g (x k)) atTop (𝓝 0) :=
  conv_CG_tendsto_zero_of_uniformContinuousOn hg hbdd
    ((Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_iff_continuousAt.mpr fun z ↦ (hg z).continuousAt) continuous_const)
      hbdd_sub).uniformContinuousOn_of_continuous hcont.continuousOn)
    hρ hσ hν hκ htraj

end Convergence

/-! ### Section 3.3: Smooth `C^∞` Unbounded-Sublevel Counterexample -/

section Counterexample

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def ceEps (i : ℕ) : ℝ := (1 / 8 : ℝ) ^ (i + 1)
private noncomputable def ceDelta (i : ℕ) : ℝ := (1 / 16 : ℝ) ^ (i + 2)
private noncomputable def ceU : ℕ → ℝ | 0 => 2 | i + 1 => ceU i - 2 * ceEps i * ceDelta i + 2
private noncomputable def ceV : ℕ → ℝ | 0 => 0 | i + 1 => ceV i - ceDelta i
private noncomputable def ceVec (a b : ℝ) : R2 :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)

@[simp] private lemma ceVec_zero (a b : ℝ) : ceVec a b 0 = a := by simp [ceVec]
@[simp] private lemma ceVec_one (a b : ℝ) : ceVec a b 1 = b := by simp [ceVec]
private lemma ceVec_inner (a b c d : ℝ) : ⟪ceVec a b, ceVec c d⟫_ℝ = a * c + b * d := by
  simp [ceVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]; ring
private lemma ceVec_norm_sq (a b : ℝ) : ‖ceVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ceVec_inner]; ring
private lemma ceVec_add (a b c d : ℝ) : ceVec a b + ceVec c d = ceVec (a + c) (b + d) := by
  ext j; fin_cases j <;> simp [ceVec]
private lemma ceVec_sub (a b c d : ℝ) : ceVec a b - ceVec c d = ceVec (a - c) (b - d) := by
  ext j; fin_cases j <;> simp [ceVec]
private lemma ceVec_smul (t a b : ℝ) : t • ceVec a b = ceVec (t * a) (t * b) := by
  ext j; fin_cases j <;> simp [ceVec]
private lemma ceVec_neg (a b : ℝ) : -ceVec a b = ceVec (-a) (-b) := by
  ext j; fin_cases j <;> simp [ceVec]

private lemma ceEps_pos (i : ℕ) : 0 < ceEps i := by unfold ceEps; positivity
private lemma ceDelta_pos (i : ℕ) : 0 < ceDelta i := by unfold ceDelta; positivity
private lemma ceEps_succ (i : ℕ) : ceEps (i + 1) = ceEps i / 8 := by
  unfold ceEps; rw [pow_succ]; ring
private lemma ceEps_le (i : ℕ) : ceEps i ≤ 1 / 8 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le i))).trans
    (by norm_num)
private lemma ceDelta_le (i : ℕ) : ceDelta i ≤ 1 / 256 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.add_le_add_right (Nat.zero_le i) 2)).trans (by norm_num)
private lemma ceU_step (i : ℕ) : ceU i + 3 / 2 < ceU (i + 1) := by
  simp only [ceU]; nlinarith [ceEps_le i, ceDelta_le i, ceEps_pos i, ceDelta_pos i]
private lemma ceU_ge_add (i j : ℕ) (hij : i ≤ j) :
    ceU i + (3 / 2 : ℝ) * ((j - i : ℕ) : ℝ) ≤ ceU j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Nat.succ_sub hm]; push_cast; linarith [ceU_step m]

private noncomputable def ceCenter : ℕ → R2 | 0 => ceVec 0 0 | i + 1 => ceVec (ceU i) (ceV i)

private lemma ceCenter_sep {m n : ℕ} (hmn : m < n) :
    (3 / 2 : ℝ) ≤ dist (ceCenter m) (ceCenter n) := by
  have hcoord : (3 / 2 : ℝ) ≤ (ceCenter n) 0 - (ceCenter m) 0 := by
    cases m <;> cases n
    · exact absurd hmn (lt_irrefl 0)
    · rename_i j; have := ceU_ge_add 0 j (Nat.zero_le j)
      simp only [ceCenter, ceVec_zero, ceU, Nat.sub_zero] at this ⊢
      linarith [Nat.cast_nonneg (α := ℝ) j]
    · exact absurd hmn (Nat.not_lt_zero _)
    · rename_i i j; simp only [ceCenter, ceVec_zero]
      linarith [ceU_ge_add (i + 1) j (Nat.lt_succ_iff.mp hmn), ceU_step i,
        Nat.cast_nonneg (α := ℝ) (j - (i + 1))]
  rw [dist_comm, dist_eq_norm]
  exact (hcoord.trans (le_abs_self _)).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ceCenter n - ceCenter m) 0)

private lemma ceCenter_sep_ne {m n : ℕ} (hmn : m ≠ n) :
    (3 / 2 : ℝ) ≤ dist (ceCenter m) (ceCenter n) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ceCenter_sep h
  · rw [dist_comm]; exact ceCenter_sep h

private noncomputable def ceX : ℕ → R2
  | 0 => ceVec 0 0
  | k + 1 => if k % 2 = 0 then ceVec (ceU (k / 2)) (ceV (k / 2))
    else ceVec (ceU (k / 2) - 2 * ceEps (k / 2) * ceDelta (k / 2)) (ceV (k / 2) - ceDelta (k / 2))

private lemma ceX_odd (i : ℕ) : ceX (2 * i + 1) = ceVec (ceU i) (ceV i) := by
  simp [ceX, Nat.mul_mod_right, show (2 * i) / 2 = i by omega]
private lemma ceX_even_succ (i : ℕ) :
    ceX (2 * i + 2) = ceVec (ceU i - 2 * ceEps i * ceDelta i) (ceV i - ceDelta i) := by
  simp [ceX, show (2 * i + 1) / 2 = i by omega]

private noncomputable def ceG : ℕ → R2
  | 0 => ceVec (-ceEps 0) 0
  | k + 1 => if k % 2 = 0 then ceVec (2 * ceEps (k / 2)) 1 else ceVec (-ceEps (k / 2 + 1)) 0

private lemma ceG_even (i : ℕ) : ceG (2 * i) = ceVec (-ceEps i) 0 := by
  cases i with
  | zero => rfl
  | succ j =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
    simp [ceG, show (2 * j + 1) / 2 = j by omega]
private lemma ceG_odd (i : ℕ) : ceG (2 * i + 1) = ceVec (2 * ceEps i) 1 := by
  simp [ceG, Nat.mul_mod_right, show (2 * i) / 2 = i by omega]

private noncomputable def ceAlpha (k : ℕ) : ℝ :=
  if k % 2 = 0 then 2 / ceEps (k / 2) else ceDelta (k / 2)
private lemma ceAlpha_even (i : ℕ) : ceAlpha (2 * i) = 2 / ceEps i := by
  simp [ceAlpha, Nat.mul_mod_right, show (2 * i) / 2 = i by omega]
private lemma ceAlpha_odd (i : ℕ) : ceAlpha (2 * i + 1) = ceDelta i := by
  simp [ceAlpha, show (2 * i + 1) / 2 = i by omega]

private noncomputable def ceVal : ℕ → ℝ
  | 0 => 2
  | k + 1 => if k % 2 = 0 then ceVal k - (1 / 2) * ceEps (k / 2)
    else ceVal k - (1 / 2) * (1 + 4 * ceEps (k / 2) ^ 2 -
      2 * ceEps (k / 2) * ceEps (k / 2 + 1)) * ceDelta (k / 2)

private lemma ceVal_even_step (i : ℕ) :
    ceVal (2 * i + 1) = ceVal (2 * i) - (1 / 2) * ceEps i := by
  simp [ceVal, Nat.mul_mod_right, show (2 * i) / 2 = i by omega]
private lemma ceVal_odd_step (i : ℕ) :
    ceVal (2 * i + 2) = ceVal (2 * i + 1) -
      (1 / 2) * (1 + 4 * ceEps i ^ 2 - 2 * ceEps i * ceEps (i + 1)) * ceDelta i := by
  simp [ceVal, show (2 * i + 1) / 2 = i by omega]

private lemma ceVal_ge_one (k : ℕ) : (1 : ℝ) + (1 / 2 : ℝ) ^ k ≤ ceVal k := by
  induction k with
  | zero => simp [ceVal]; norm_num
  | succ m ih =>
    by_cases hm : m % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      have hpow : (1 / 2 : ℝ) * ceEps i ≤ (1 / 2 : ℝ) ^ (2 * i + 1) := by
        unfold ceEps; rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, ← pow_mul, ← pow_succ']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [ceVal_even_step]
      linarith [show (1 / 2 : ℝ) ^ (2 * i + 1) * 2 = (1 / 2 : ℝ) ^ (2 * i) by rw [pow_succ]; ring]
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
      have hcoef : (1 / 2 : ℝ) * (1 + 4 * ceEps i ^ 2 - 2 * ceEps i * ceEps (i + 1)) ≤ 1 := by
        nlinarith [ceEps_le i, ceEps_pos i, ceEps_pos (i + 1)]
      have hd_le : ceDelta i ≤ (1 / 2 : ℝ) ^ (2 * i + 2) := by
        unfold ceDelta; rw [show (1 / 16 : ℝ) = (1 / 2) ^ 4 by norm_num, ← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [ceVal_odd_step]
      linarith [(mul_le_mul_of_nonneg_right hcoef (ceDelta_pos i).le).trans
        (one_mul (ceDelta i) ▸ hd_le),
        show (1 / 2 : ℝ) ^ (2 * i + 2) * 2 = (1 / 2 : ℝ) ^ (2 * i + 1) by rw [pow_succ]; ring]

private noncomputable def cePatchPoly (n : ℕ) (z : R2) : ℝ :=
  match n with
  | 0 => ceVal 0 - ceEps 0 * z 0
  | i + 1 =>
    let w0 := z 0 - ceU i; let w1 := z 1 - ceV i
    let a := (2 * ceEps i + ceEps (i + 1)) / ceDelta i
    let b := (1 - 2 * ceEps i * a * ceDelta i) / ceDelta i
    ceVal (2 * i + 1) + 2 * ceEps i * w0 + w1 + a * w0 * w1 + (b / 2) * w1 ^ 2

private lemma cePatchPoly_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cePatchPoly n) := by
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  cases n with
  | zero => exact contDiff_const.sub (contDiff_const.mul hp0)
  | succ i =>
    have h0 := hp0.sub (contDiff_const (c := ceU i))
    have h1 := hp1.sub (contDiff_const (c := ceV i))
    exact (((contDiff_const.add (contDiff_const.mul h0)).add h1).add
      ((contDiff_const.mul h0).mul h1)).add (contDiff_const.mul (h1.pow 2))

private lemma cePatchPoly_val_even (i : ℕ) :
    cePatchPoly (i + 1) (ceX (2 * i + 2)) = ceVal (2 * i + 2) := by
  simp only [cePatchPoly, ceX_even_succ, ceVec_zero, ceVec_one, ceVal_odd_step]
  field_simp [(ceDelta_pos i).ne']; ring

private lemma cePatchPoly_hasGradientAt_zero (z : R2) :
    HasGradientAt (cePatchPoly 0) (ceG 0) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  exact (by ext v; simp [p0, ceG, ceVec, EuclideanSpace.inner_single_left] :
    (0 - ceEps 0 • p0) = InnerProductSpace.toDual ℝ R2 (ceG 0)) ▸
    (hasFDerivAt_const (ceVal 0) z).fun_sub ((p0.hasFDerivAt (x := z)).const_mul (ceEps 0))

private lemma cePatchPoly_hasGradientAt_succ (i : ℕ) (z : R2) :
    let w0 := z 0 - ceU i; let w1 := z 1 - ceV i
    let a := (2 * ceEps i + ceEps (i + 1)) / ceDelta i
    let b := (1 - 2 * ceEps i * a * ceDelta i) / ceDelta i
    HasGradientAt (cePatchPoly (i + 1))
      (ceVec (2 * ceEps i + a * w1) (1 + a * w0 + b * w1)) z := by
  intro w0 w1 a b; rw [hasGradientAt_iff_hasFDerivAt]
  set p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  set p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : R2 ↦ y 0 - ceU i) p0 z := (p0.hasFDerivAt (x := z)).sub_const _
  have h1 : HasFDerivAt (fun y : R2 ↦ y 1 - ceV i) p1 z := (p1.hasFDerivAt (x := z)).sub_const _
  have h1_sq : HasFDerivAt (fun y : R2 ↦ (y 1 - ceV i) ^ 2) (w1 • p1 + w1 • p1) z := by
    simpa [sq] using h1.fun_mul h1
  exact (by ext v; simp [p0, p1, w0, w1, ceVec, EuclideanSpace.inner_single_left]; ring :
    ((0 + (2 * ceEps i) • p0 + p1) + ((a * w0) • p1 + w1 • (a • p0)) +
      (b / 2) • (w1 • p1 + w1 • p1)) =
    InnerProductSpace.toDual ℝ R2 (ceVec (2 * ceEps i + a * w1) (1 + a * w0 + b * w1))) ▸
    ((((hasFDerivAt_const (ceVal (2 * i + 1)) z).fun_add
      (h0.const_mul (2 * ceEps i))).fun_add h1).fun_add ((h0.const_mul a).fun_mul h1)).fun_add
      (h1_sq.const_mul (b / 2))

private lemma cePatchPoly_grad_odd (i : ℕ) :
    HasGradientAt (cePatchPoly (i + 1)) (ceG (2 * i + 1)) (ceX (2 * i + 1)) := by
  have h := cePatchPoly_hasGradientAt_succ i (ceX (2 * i + 1))
  dsimp only at h; rw [ceX_odd] at h ⊢; rw [ceG_odd]; convert h using 2 <;> simp

private lemma cePatchPoly_grad_even (i : ℕ) :
    HasGradientAt (cePatchPoly (i + 1)) (ceG (2 * i + 2)) (ceX (2 * i + 2)) := by
  have h := cePatchPoly_hasGradientAt_succ i (ceX (2 * i + 2))
  dsimp only at h; have hd : ceDelta i ≠ 0 := (ceDelta_pos i).ne'
  rw [ceX_even_succ] at h ⊢
  rw [show ceG (2 * i + 2) = ceVec (-ceEps (i + 1)) 0 by
    simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using ceG_even (i + 1)]
  convert h using 2 <;> { simp only [ceVec_zero, ceVec_one]; field_simp [hd]; ring }

private noncomputable def ceRIn : ℕ → ℝ | 0 => 1 / 4 | i + 1 => 3 * ceDelta i
private noncomputable def ceROut : ℕ → ℝ | 0 => 1 / 2 | i + 1 => 4 * ceDelta i
private lemma ceRIn_pos (n : ℕ) : 0 < ceRIn n := by
  cases n with | zero => norm_num [ceRIn] | succ i => simp [ceRIn]; linarith [ceDelta_pos i]
private lemma ceRIn_lt_ceROut (n : ℕ) : ceRIn n < ceROut n := by
  cases n with
  | zero => norm_num [ceRIn, ceROut]
  | succ i => simp [ceRIn, ceROut]; linarith [ceDelta_pos i]
private lemma ceROut_le_half (n : ℕ) : ceROut n ≤ 1 / 2 := by
  cases n with | zero => norm_num [ceROut] | succ i => simp [ceROut]; linarith [ceDelta_le i]
private noncomputable def ceLocalBump (n : ℕ) : ContDiffBump (ceCenter n) :=
  ⟨ceRIn n, ceROut n, ceRIn_pos n, ceRIn_lt_ceROut n⟩

private lemma cePatchPoly_nonneg_on_ball (n : ℕ) (z : R2)
    (hz : z ∈ ball (ceCenter n) (ceROut n)) : 0 ≤ cePatchPoly n z := by
  have hcoord : ∀ j : Fin 2, |z j - (ceCenter n) j| < ceROut n := fun j ↦ by
    have hj : |z j - (ceCenter n) j| ≤ ‖z - ceCenter n‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - ceCenter n) j
    exact hj.trans_lt (dist_eq_norm z (ceCenter n) ▸ mem_ball.mp hz)
  cases n with
  | zero =>
    have hc0 : |z 0| < 1 / 2 := by simpa [ceCenter, ceROut] using hcoord 0
    have hmul : ceEps 0 * z 0 ≤ 1 := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_pos (ceEps_pos 0)]
      exact (mul_le_mul (ceEps_le 0) hc0.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simp only [cePatchPoly, ceVal]; linarith
  | succ i =>
    have hw0 : |z 0 - ceU i| < 4 * ceDelta i := by simpa [ceCenter, ceROut] using hcoord 0
    have hw1 : |z 1 - ceV i| < 4 * ceDelta i := by simpa [ceCenter, ceROut] using hcoord 1
    have hval : 1 ≤ ceVal (2 * i + 1) :=
      by linarith [ceVal_ge_one (2 * i + 1), (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (2 * i + 1))]
    have he := ceEps_le i; have hes := ceEps_le (i + 1)
    have hep := ceEps_pos i; have hesp := ceEps_pos (i + 1)
    have hdp := ceDelta_pos i; have hdl := ceDelta_le i
    set w0 := z 0 - ceU i; set w1 := z 1 - ceV i
    set a := (2 * ceEps i + ceEps (i + 1)) / ceDelta i
    set b := (1 - 2 * ceEps i * a * ceDelta i) / ceDelta i
    have ha_pos : 0 < a := by positivity
    have ha_le : a ≤ 1 / ceDelta i := div_le_div_of_nonneg_right (by linarith) hdp.le
    have hb_abs : |b| ≤ 2 / ceDelta i := by
      have ha_eq : a * ceDelta i = 2 * ceEps i + ceEps (i + 1) := div_mul_cancel₀ _ hdp.ne'
      rw [show b = (1 - 2 * ceEps i * a * ceDelta i) / ceDelta i from rfl,
        abs_div, abs_of_pos hdp]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hdp.le
    have h16d : 16 * ceDelta i ≤ 1 / 8 := by linarith
    have ht3 : -(1 / 8 : ℝ) ≤ a * w0 * w1 := by
      have h1 : |a * w0 * w1| ≤ a * ((4 * ceDelta i) * (4 * ceDelta i)) := by
        rw [abs_mul, abs_mul, abs_of_pos ha_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hw0.le hw1.le (abs_nonneg _) (by positivity)) ha_pos.le
      have h2 := (mul_le_mul_of_nonneg_right ha_le
        (by positivity : 0 ≤ (4 * ceDelta i) * (4 * ceDelta i))).trans_eq
        (by field_simp [hdp.ne']; ring :
          (1 / ceDelta i) * ((4 * ceDelta i) * (4 * ceDelta i)) = 16 * ceDelta i)
      exact (abs_le.mp (h1.trans (h2.trans h16d))).1
    have ht4 : -(1 / 8 : ℝ) ≤ (b / 2) * w1 ^ 2 := by
      have hw1sq : w1 ^ 2 ≤ 16 * ceDelta i ^ 2 := by nlinarith [abs_le.mp hw1.le]
      have h1 : |(b / 2) * w1 ^ 2| ≤ (2 / ceDelta i / 2) * (16 * ceDelta i ^ 2) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg w1)]
        exact mul_le_mul (div_le_div_of_nonneg_right hb_abs (by norm_num)) hw1sq (sq_nonneg _)
          (by positivity)
      have h2 : (2 / ceDelta i / 2) * (16 * ceDelta i ^ 2) = 16 * ceDelta i := by
        field_simp [hdp.ne']
      exact (abs_le.mp (h1.trans (h2.le.trans h16d))).1
    simp only [cePatchPoly]
    linarith [show -(1 / 8 : ℝ) ≤ 2 * ceEps i * w0 by nlinarith [abs_le.mp hw0.le],
      (abs_le.mp hw1.le).1]

private noncomputable def ceObj (z : R2) : ℝ := ∑' n : ℕ, ceLocalBump n z * cePatchPoly n z

private lemma ceObj_local_single (z : R2) :
    ∃ r > 0, (∃ n₀ : ℕ, ∀ y ∈ ball z r, ∀ n ≠ n₀, ceLocalBump n y = 0) ∨
      (∀ y ∈ ball z r, ∀ n : ℕ, ceLocalBump n y = 0) := by
  by_cases hnear : ∃ n₀ : ℕ, dist z (ceCenter n₀) < 3 / 4
  · rcases hnear with ⟨n₀, hn₀⟩
    refine ⟨1 / 4, by norm_num, Or.inl ⟨n₀, fun y hy n hn ↦ ?_⟩⟩
    have htri := (dist_triangle (ceCenter n₀) y (ceCenter n)).trans
      (add_le_add_left (dist_triangle (ceCenter n₀) z y) _)
    rw [dist_comm (ceCenter n₀) z, dist_comm z y] at htri
    exact (ceLocalBump n).zero_of_le_dist
      ((ceROut_le_half n).trans (by linarith [ceCenter_sep_ne hn.symm, mem_ball.mp hy]))
  · push Not at hnear
    refine ⟨1 / 4, by norm_num, Or.inr fun y hy n ↦ ?_⟩
    have htri := dist_triangle z y (ceCenter n); rw [dist_comm z y] at htri
    exact (ceLocalBump n).zero_of_le_dist
      ((ceROut_le_half n).trans (by linarith [hnear n, mem_ball.mp hy]))

private lemma ceObj_contDiff : ContDiff ℝ (⊤ : ℕ∞) ceObj := by
  rw [contDiff_iff_contDiffAt]; intro z
  obtain ⟨r, hr, ⟨n₀, hn₀⟩ | hall⟩ := ceObj_local_single z
  · refine (((ceLocalBump n₀).contDiff (n := (⊤ : ℕ∞))).mul
      (cePatchPoly_contDiff n₀)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z hr] with y hy
    exact tsum_eq_single n₀ fun n hn ↦ by rw [hn₀ y hy n hn, zero_mul]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z hr] with y hy; simp [ceObj, hall y hy]

private lemma ceObj_nonneg (z : R2) : 0 ≤ ceObj z := by
  obtain ⟨r, hr, ⟨n₀, hn₀⟩ | hall⟩ := ceObj_local_single z
  · rw [show ceObj z = ceLocalBump n₀ z * cePatchPoly n₀ z from
      tsum_eq_single n₀ fun n hn ↦ by rw [hn₀ z (mem_ball_self hr) n hn, zero_mul]]
    by_cases hmem : z ∈ ball (ceCenter n₀) (ceROut n₀)
    · exact mul_nonneg (ceLocalBump n₀).nonneg (cePatchPoly_nonneg_on_ball n₀ z hmem)
    · rw [(ceLocalBump n₀).zero_of_le_dist (not_lt.mp (mem_ball.not.mp hmem)), zero_mul]
  · simp [ceObj, hall z (mem_ball_self hr)]

private lemma ceObj_eventuallyEq_patch {n : ℕ} {z : R2}
    (hz : z ∈ ball (ceCenter n) (ceRIn n)) : ceObj =ᶠ[𝓝 z] cePatchPoly n := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  have hother : ∀ m ≠ n, ceLocalBump m y = 0 := fun m hm ↦ by
    have hyn := (mem_ball.mp hy).trans ((ceRIn_lt_ceROut n).trans_le (ceROut_le_half n))
    have htri := dist_triangle (ceCenter n) y (ceCenter m); rw [dist_comm (ceCenter n) y] at htri
    exact (ceLocalBump m).zero_of_le_dist
      ((ceROut_le_half m).trans (by linarith [ceCenter_sep_ne hm.symm]))
  rw [show ceObj y = ceLocalBump n y * cePatchPoly n y from
    tsum_eq_single n fun m hm ↦ by rw [hother m hm, zero_mul],
    (ceLocalBump n).one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

private lemma ceX_mem_ball_even (i : ℕ) :
    ceX (2 * i + 2) ∈ ball (ceCenter (i + 1)) (ceRIn (i + 1)) := by
  rw [mem_ball, dist_eq_norm, ceX_even_succ]; simp only [ceCenter, ceRIn, ceVec_sub]
  rw [show ceVec (ceU i - 2 * ceEps i * ceDelta i - ceU i) (ceV i - ceDelta i - ceV i) =
    ceVec (-2 * ceEps i * ceDelta i) (-ceDelta i) by congr 1 <;> ring]
  have he := ceEps_le i; have hep := ceEps_pos i; have hdp := ceDelta_pos i
  have he2 : ceEps i ^ 2 ≤ 1 := by nlinarith
  have hsq : ‖ceVec (-2 * ceEps i * ceDelta i) (-ceDelta i)‖ ^ 2 < (3 * ceDelta i) ^ 2 := by
    rw [ceVec_norm_sq]
    have h1 : (-2 * ceEps i * ceDelta i) ^ 2 + (-ceDelta i) ^ 2 =
        (4 * ceEps i ^ 2 + 1) * ceDelta i ^ 2 := by ring
    rw [h1]; nlinarith [sq_pos_of_pos hdp]
  nlinarith [norm_nonneg (ceVec (-2 * ceEps i * ceDelta i) (-ceDelta i))]

private lemma ceX_mem_ball_odd (i : ℕ) :
    ceX (2 * i + 1) ∈ ball (ceCenter (i + 1)) (ceRIn (i + 1)) := by
  rw [ceX_odd]; exact mem_ball_self (x := ceCenter (i + 1)) (ceRIn_pos (i + 1))

private lemma ceObj_at_ceX (k : ℕ) : ceObj (ceX k) = ceVal k := by
  cases k with
  | zero =>
    have hmem : ceX 0 ∈ ball (ceCenter 0) (ceRIn 0) := mem_ball_self (ceRIn_pos 0)
    rw [(ceObj_eventuallyEq_patch hmem).eq_of_nhds]; simp [cePatchPoly, ceX]
  | succ m =>
    by_cases hm : m % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      rw [(ceObj_eventuallyEq_patch (ceX_mem_ball_odd i)).eq_of_nhds]
      simp [cePatchPoly, ceX_odd]
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
      rw [(ceObj_eventuallyEq_patch (ceX_mem_ball_even i)).eq_of_nhds, cePatchPoly_val_even]

private lemma ceObj_grad_at_ceX (k : ℕ) : gradient ceObj (ceX k) = ceG k := by
  cases k with
  | zero =>
    have hmem : ceX 0 ∈ ball (ceCenter 0) (ceRIn 0) := mem_ball_self (ceRIn_pos 0)
    rw [(ceObj_eventuallyEq_patch hmem).gradient_eq]
    exact (cePatchPoly_hasGradientAt_zero (ceX 0)).gradient
  | succ m =>
    by_cases hm : m % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      rw [(ceObj_eventuallyEq_patch (ceX_mem_ball_odd i)).gradient_eq]
      exact (cePatchPoly_grad_odd i).gradient
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
      rw [(ceObj_eventuallyEq_patch (ceX_mem_ball_even i)).gradient_eq]
      exact (cePatchPoly_grad_even i).gradient

private lemma ceBetaMMPRP_eq_zero (k : ℕ) :
    betaMMPRP 2 1 (ceG k) (ceG (k + 1)) (-ceG k) = 0 := by
  rw [betaMMPRP_eq_min_betaMPRP]
  have hMPRP0 : betaMPRP 2 (ceG k) (ceG (k + 1)) (-ceG k) = 0 := by
    rw [betaMPRP_eq_max, max_eq_right_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    by_cases hk : k % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
      rw [ceG_even, ceG_odd, ceVec_neg, ceVec_sub, ceVec_smul, ceVec_sub, ceVec_inner]
      have hep := ceEps_pos i
      rw [show ‖ceVec (-ceEps i) 0‖ ^ 2 = ceEps i ^ 2 by rw [ceVec_norm_sq]; ring,
        show ‖ceVec (2 * ceEps i - -ceEps i) (1 - 0)‖ ^ 2 = 9 * ceEps i ^ 2 + 1 by
          rw [ceVec_norm_sq]; ring]
      have hgoal : 2 * ceEps i * (2 * ceEps i - -ceEps i -
          2 * (9 * ceEps i ^ 2 + 1) / ceEps i ^ 2 * - -ceEps i) +
          1 * (1 - 0 - 2 * (9 * ceEps i ^ 2 + 1) / ceEps i ^ 2 * -0) =
          6 * ceEps i ^ 2 + 1 - 4 * (9 * ceEps i ^ 2 + 1) := by field_simp [hep.ne']; ring
      rw [hgoal]; nlinarith
    · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, ceG_odd, ceG_even, ceVec_neg, ceVec_sub,
        ceVec_smul, ceVec_sub, ceVec_inner]
      have he := ceEps_le i; have hep := ceEps_pos i
      have hden : 0 < 4 * ceEps i ^ 2 + 1 := by positivity
      rw [show ‖ceVec (2 * ceEps i) 1‖ ^ 2 = 4 * ceEps i ^ 2 + 1 by rw [ceVec_norm_sq]; ring,
        show ‖ceVec (-ceEps (i + 1) - 2 * ceEps i) (0 - 1)‖ ^ 2 =
          (ceEps (i + 1) + 2 * ceEps i) ^ 2 + 1 by rw [ceVec_norm_sq]; ring]
      have hsimp : -ceEps (i + 1) * (-ceEps (i + 1) - 2 * ceEps i -
          2 * ((ceEps (i + 1) + 2 * ceEps i) ^ 2 + 1) / (4 * ceEps i ^ 2 + 1) * -(2 * ceEps i)) +
          0 * (0 - 1 - 2 * ((ceEps (i + 1) + 2 * ceEps i) ^ 2 + 1) / (4 * ceEps i ^ 2 + 1) * -1) =
          ceEps (i + 1) * ((ceEps (i + 1) + 2 * ceEps i) * (4 * ceEps i ^ 2 + 1) -
            4 * ceEps i * ((ceEps (i + 1) + 2 * ceEps i) ^ 2 + 1)) / (4 * ceEps i ^ 2 + 1) := by
        field_simp [hden.ne']; ring
      rw [hsimp, ceEps_succ i]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
  rw [hMPRP0]; exact min_eq_left (by positivity)

private lemma ceX_step (k : ℕ) : ceX (k + 1) = ncgNextPoint (ceX k) (-ceG k) (ceAlpha k) := by
  rw [ncgNextPoint_apply]
  by_cases hk : k % 2 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
    rw [ceX_odd, ceG_even, ceAlpha_even, ceVec_neg, ceVec_smul]
    have hep : ceEps i ≠ 0 := (ceEps_pos i).ne'
    cases i with
    | zero =>
      rw [show ceX 0 = ceVec 0 0 from rfl, ceVec_add]; congr 1
      · simp [ceU]; field_simp [hep]
      · simp [ceV]
    | succ j =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, ceX_even_succ, ceVec_add]; congr 1
      · simp only [ceU]; field_simp [hep]
      · simp only [ceV]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
    rw [show 2 * i + 1 + 1 = 2 * i + 2 by omega, ceX_even_succ, ceX_odd,
      ceG_odd, ceAlpha_odd, ceVec_neg, ceVec_smul, ceVec_add]
    congr 1 <;> ring

/-- Explicit smooth (`ContDiff ℝ (⊤ : ℕ∞)`), bounded-below counterexample on `ℝ²` showing that
Theorem 5's claim `∇φ(x_k) → 0` fails without uniform continuity / bounded sublevel sets, even
when all Section 3.3 hypotheses (`C^∞`, bounded below, `0 < ρ < σ < 1`, `ν > 1/4`, `κ > 0`, weak
Wolfe at every step) hold. -/
theorem not_conv_CG_tendsto_zero_unbounded_counterexample :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ z, 0 ≤ φ z) ∧
      IsMMPRPTrajectory φ (gradient φ) (1 / 8) (1 / 2) 2 1 x d α ∧
      (∀ i, 1 ≤ ‖gradient φ (x (2 * i + 1))‖) ∧
      ¬ Tendsto (fun k ↦ gradient φ (x k)) atTop (𝓝 0) := by
  have hodd_norm : ∀ i, 1 ≤ ‖gradient ceObj (ceX (2 * i + 1))‖ := fun i ↦ by
    rw [ceObj_grad_at_ceX (2 * i + 1), ceG_odd]
    have h1 : (1 : ℝ) ≤ ‖ceVec (2 * ceEps i) 1‖ ^ 2 := by
      rw [ceVec_norm_sq]; nlinarith [sq_nonneg (2 * ceEps i)]
    nlinarith [norm_nonneg (ceVec (2 * ceEps i) 1)]
  refine ⟨ceObj, ceX, fun k ↦ -ceG k, ceAlpha, ceObj_contDiff, ceObj_nonneg, ?_, hodd_norm, ?_⟩
  · have hdiff : Differentiable ℝ ceObj := ceObj_contDiff.differentiable (by simp)
    have hgrad_fd : ∀ z, HasFDerivAt ceObj (innerSL ℝ (gradient ceObj z)) z := fun z ↦
      (by ext v; simp [innerSL_apply_apply] :
        InnerProductSpace.toDual ℝ R2 (gradient ceObj z) = innerSL ℝ (gradient ceObj z)) ▸
        hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt
    refine isMMPRPTrajectory_of_forall_weakWolfe (by rw [ceObj_grad_at_ceX 0]) ?_ ?_ ceX_step ?_
    · intro k
      rw [Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt
        (hasDerivAt_line_of_hasFDerivAt hgrad_fd (ceX k) (-ceG k) 0)
        (hasDerivAt_line_of_hasFDerivAt hgrad_fd (ceX k) (-ceG k) (ceAlpha k))]
      simp only [zero_smul, add_zero]
      rw [← ncgNextPoint_apply, ← ceX_step k, ceObj_at_ceX, ceObj_at_ceX,
        ceObj_grad_at_ceX, ceObj_grad_at_ceX]
      by_cases hk : k % 2 = 0
      · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
        rw [ceAlpha_even, ceVal_even_step, ceG_even, ceG_odd, ceVec_neg, ceVec_inner, ceVec_inner]
        have hep := ceEps_pos i
        refine ⟨by positivity, ?_, by nlinarith⟩
        linarith [show (1 / 8 : ℝ) * (2 / ceEps i) * (-ceEps i * - -ceEps i + 0 * -0) =
          -(1 / 4) * ceEps i by field_simp [hep.ne']; ring]
      · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
        rw [ceAlpha_odd, show 2 * i + 1 + 1 = 2 * i + 2 by omega, ceVal_odd_step,
          show 2 * i + 2 = 2 * (i + 1) by omega, ceG_odd, ceG_even, ceVec_neg,
          ceVec_inner, ceVec_inner, ceEps_succ i]
        have hep := ceEps_pos i; have he := ceEps_le i; have hdp := ceDelta_pos i
        exact ⟨hdp, by nlinarith, by nlinarith⟩
    · intro k h0; rw [ceObj_grad_at_ceX k] at h0
      by_cases hk : k % 2 = 0
      · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
        have := congr_arg (fun v : R2 ↦ v 0) (ceG_even i ▸ h0); simp at this
        linarith [ceEps_pos i]
      · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
        have := congr_arg (fun v : R2 ↦ v 1) (ceG_odd i ▸ h0); simp at this
    · intro k
      rw [ceObj_grad_at_ceX k, ceObj_grad_at_ceX (k + 1), ncgNextDir_apply,
        ceBetaMMPRP_eq_zero k, zero_smul, add_zero]
  · intro htend
    rcases Filter.eventually_atTop.mp
      ((by simpa using htend.norm : Tendsto (fun k ↦ ‖gradient ceObj (ceX k)‖) atTop (𝓝 0))
        |>.eventually (gt_mem_nhds one_pos)) with ⟨N, hN⟩
    linarith [hodd_norm N, hN (2 * N + 1) (by omega)]

end Counterexample

/-! ### Section 3.2: Safeguarded Quadratic-Interpolation Line Search -/

section LineSearch

/-- Theoretical supremum Armijo step length `α*` (`\label{alpha}`). -/
noncomputable def armijoSupStep (ψ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  sSup {αHat : ℝ | 0 < αHat ∧ ∀ α ∈ Ioo 0 αHat, ψ α ≤ ψ 0 + ρ * α * deriv ψ 0}
theorem armijoSupStep_def (ψ : ℝ → ℝ) (ρ : ℝ) :
    armijoSupStep ψ ρ =
      sSup {αHat : ℝ | 0 < αHat ∧ ∀ α ∈ Ioo 0 αHat, ψ α ≤ ψ 0 + ρ * α * deriv ψ 0} := by rfl

private lemma exists_small_armijo_interval {ψ : ℝ → ℝ} {ρ : ℝ}
    (hdiff0 : DifferentiableAt ℝ ψ 0) (hd0 : deriv ψ 0 < 0) (hρ : ρ < 1) :
    ∃ δ > 0, ∀ α ∈ Ioo 0 δ, ψ α < ψ 0 + ρ * α * deriv ψ 0 := by
  let h : ℝ → ℝ := fun t ↦ ψ t - (ψ 0 + ρ * t * deriv ψ 0)
  have hmul : HasDerivAt (fun t ↦ (ρ * deriv ψ 0) * t) (ρ * deriv ψ 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ρ * deriv ψ 0)
  have hh : HasDerivAt h ((1 - ρ) * deriv ψ 0) 0 :=
    (by ring : deriv ψ 0 - ρ * deriv ψ 0 = (1 - ρ) * deriv ψ 0) ▸
      hdiff0.hasDerivAt.fun_sub ((funext fun t ↦ by ring :
        (fun t ↦ ψ 0 + ρ * t * deriv ψ 0) = fun t ↦ ψ 0 + (ρ * deriv ψ 0) * t) ▸
        hmul.const_add (ψ 0))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * h t < 0 := by
    simpa [h, smul_eq_mul] using hh.tendsto_slope_zero_right.eventually
      (gt_mem_nhds (mul_neg_of_pos_of_neg (sub_pos.mpr hρ) hd0))
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun t ht ↦ sub_neg.mp ?_⟩
  have hmem : t⁻¹ * h t < 0 := hsub ht
  rcases mul_neg_iff.mp hmem with ⟨_, hgt_neg⟩ | ⟨ht_neg, _⟩
  · exact hgt_neg
  · linarith [inv_pos.mpr ht.1]

/-- The supremum Armijo step `α*` is positive, attains exact Armijo equality, and satisfies the
weak Wolfe conditions (`lines 674–682`). -/
theorem satisfiesWeakWolfe_armijoSupStep {ψ : ℝ → ℝ} {ρ σ : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hbdd : BddBelow (ψ '' Ici 0)) (hd0 : deriv ψ 0 < 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρσ : ρ ≤ σ) :
    0 < armijoSupStep ψ ρ ∧
      ψ (armijoSupStep ψ ρ) = ψ 0 + ρ * armijoSupStep ψ ρ * deriv ψ 0 ∧
      Optimization.SatisfiesWeakWolfe ψ ρ σ (armijoSupStep ψ ρ) := by
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  let S : Set ℝ := {αHat : ℝ | 0 < αHat ∧ ∀ α ∈ Ioo 0 αHat, ψ α ≤ ψ 0 + ρ * α * deriv ψ 0}
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_small_armijo_interval (hdiff 0) hd0 hρ1
  have hS_ne : S.Nonempty := ⟨δ, hδ_pos, fun α hα ↦ (hδ α hα).le⟩
  obtain ⟨b, hb_pos, hbr⟩ : ∃ b > 0, ψ 0 + ρ * b * deriv ψ 0 < ψ b := by
    rcases hbdd with ⟨M, hM⟩
    have hden : 0 < ρ * (-deriv ψ 0) := mul_pos hρ0 (neg_pos.mpr hd0)
    let b : ℝ := (ψ 0 - M) / (ρ * (-deriv ψ 0)) + 1
    have hbp : 0 < b := by
      dsimp [b]; linarith [div_nonneg (sub_nonneg.mpr (hM ⟨0, le_rfl, rfl⟩)) hden.le]
    have hcalc : ψ 0 + ρ * b * deriv ψ 0 = M - ρ * (-deriv ψ 0) := by
      dsimp [b]; field_simp [hρ0.ne', hd0.ne]; ring
    exact ⟨b, hbp, by linarith [hM ⟨b, hbp.le, rfl⟩]⟩
  have hS_bdd : BddAbove S := ⟨b, fun αHat hαHat ↦ by
    by_contra hlt; push Not at hlt; linarith [hαHat.2 b ⟨hb_pos, hlt⟩]⟩
  set αStar := armijoSupStep ψ ρ; have hαStar_eq : αStar = sSup S := rfl
  have hαStar_pos : 0 < αStar :=
    hδ_pos.trans_le (hαStar_eq ▸ le_csSup hS_bdd ⟨hδ_pos, fun α hα ↦ (hδ α hα).le⟩)
  have harm_Ioo : ∀ α ∈ Ioo 0 αStar, ψ α ≤ ψ 0 + ρ * α * deriv ψ 0 := fun α hα ↦ by
    obtain ⟨αHat, hmem, hlt⟩ := exists_lt_of_lt_csSup hS_ne (hαStar_eq ▸ hα.2)
    exact hmem.2 α ⟨hα.1, hlt⟩
  let g : ℝ → ℝ := fun t ↦ ψ 0 + ρ * t * deriv ψ 0 - ψ t
  have hg_cont : Continuous g :=
    (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).sub
      hdiff.continuous
  have hg_nonneg : ∀ α ∈ Ioo 0 αStar, 0 ≤ g α := fun α hα ↦ sub_nonneg.mpr (harm_Ioo α hα)
  have hg_star_nonneg : 0 ≤ g αStar := by
    have hne : (𝓝[Ioo 0 αStar] αStar).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hαStar_pos.ne]
      exact ⟨hαStar_pos.le, le_rfl⟩
    exact ge_of_tendsto (hg_cont.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hg_nonneg)
  have hg_star_nonpos : g αStar ≤ 0 := by
    by_contra hpos; push Not at hpos
    rcases Metric.eventually_nhds_iff.mp (hg_cont.continuousAt.eventually (lt_mem_nhds hpos))
      with ⟨ε, hε_pos, hε⟩
    have hmem : αStar + ε / 2 ∈ S := ⟨by linarith, fun α hα ↦ by
      by_cases hlt : α < αStar
      · exact harm_Ioo α ⟨hα.1, hlt⟩
      · push Not at hlt
        exact sub_nonneg.mp (hε (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlt)]; linarith [hα.2])).le⟩
    linarith [hαStar_eq ▸ le_csSup hS_bdd hmem]
  have hg_star_zero : g αStar = 0 := le_antisymm hg_star_nonpos hg_star_nonneg
  have hψ_star : ψ αStar = ψ 0 + ρ * αStar * deriv ψ 0 := by dsimp [g] at hg_star_zero; linarith
  have hdg : HasDerivAt g (ρ * deriv ψ 0 - deriv ψ αStar) αStar := by
    have hmul : HasDerivAt (fun t ↦ (ρ * deriv ψ 0) * t) (ρ * deriv ψ 0) αStar := by
      simpa using (hasDerivAt_id αStar).const_mul (ρ * deriv ψ 0)
    exact ((funext fun t ↦ by ring : (fun t ↦ ψ 0 + ρ * t * deriv ψ 0) =
      fun t ↦ ψ 0 + (ρ * deriv ψ 0) * t) ▸ hmul.const_add (ψ 0)).fun_sub (hdiff αStar).hasDerivAt
  have hdg_nonpos : ρ * deriv ψ 0 - deriv ψ αStar ≤ 0 := by
    have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (g (αStar + t) - g αStar) ≤ 0 := by
      rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ioo_subset]
      refine ⟨-αStar, neg_lt_zero.mpr hαStar_pos, fun t ht ↦ ?_⟩
      change t⁻¹ * (g (αStar + t) - g αStar) ≤ 0; rw [hg_star_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le)
        (hg_nonneg (αStar + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact le_of_tendsto hdg.tendsto_slope_zero_left (by simpa [smul_eq_mul] using hneg)
  exact ⟨hαStar_pos, hψ_star, ⟨⟨hαStar_pos, hψ_star.le⟩,
    by linarith [mul_le_mul_of_nonpos_right hρσ hd0.le]⟩⟩

/-- Line-search bracket condition (`\label{cond_end}`): `0 ≤ αL < αR`, `αL` satisfies Armijo but
fails weak Wolfe curvature, and `αR` fails Armijo. -/
def IsLineSearchBracket (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) : Prop :=
  0 ≤ αL ∧ αL < αR ∧ ψ αL ≤ ψ 0 + ρ * αL * deriv ψ 0 ∧
    ψ 0 + ρ * αR * deriv ψ 0 < ψ αR ∧ deriv ψ αL < σ * deriv ψ 0
theorem isLineSearchBracket_def (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) :
    IsLineSearchBracket ψ ρ σ αL αR =
      (0 ≤ αL ∧ αL < αR ∧ ψ αL ≤ ψ 0 + ρ * αL * deriv ψ 0 ∧
        ψ 0 + ρ * αR * deriv ψ 0 < ψ αR ∧ deriv ψ αL < σ * deriv ψ 0) := by rfl
@[simp, grind =]
theorem isLineSearchBracket_iff (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) :
    IsLineSearchBracket ψ ρ σ αL αR ↔
      0 ≤ αL ∧ αL < αR ∧ ψ αL ≤ ψ 0 + ρ * αL * deriv ψ 0 ∧
        ψ 0 + ρ * αR * deriv ψ 0 < ψ αR ∧ deriv ψ αL < σ * deriv ψ 0 := Iff.rfl

/-- Endpoint slope inequalities (`\label{cond_alpha''}`, lines 692–697). -/
theorem lineSearchBracket_slope_gt {ψ : ℝ → ℝ} {ρ σ αL αR : ℝ}
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hd0 : deriv ψ 0 < 0) (hbr : IsLineSearchBracket ψ ρ σ αL αR) :
    deriv ψ αL < 0 ∧
      ψ αL + (ρ / σ) * (αR - αL) * deriv ψ αL < ψ αL + ρ * (αR - αL) * deriv ψ 0 ∧
      ψ αL + ρ * (αR - αL) * deriv ψ 0 < ψ αR := by
  rcases hbr with ⟨_, hlt, hL, hR, hdL⟩
  have hσ : 0 < σ := hρ.trans hρσ
  have hmul := mul_lt_mul_of_pos_left hdL (div_pos hρ hσ)
  rw [show (ρ / σ) * (σ * deriv ψ 0) = ρ * deriv ψ 0 by field_simp [hσ.ne']] at hmul
  exact ⟨hdL.trans (mul_neg_of_pos_of_neg hσ hd0), by nlinarith [sub_pos.mpr hlt], by linarith⟩

/-- Quadratic interpolant `q(α)` matching `ψ(αL)`, `ψ'(αL)`, and `ψ(αR)` (`lines 706–710`). -/
noncomputable def lineSearchQuadInterp (ψ : ℝ → ℝ) (αL αR α : ℝ) : ℝ :=
  ψ αL + (α - αL) * deriv ψ αL +
    (ψ αR - ψ αL - (αR - αL) * deriv ψ αL) * ((α - αL) ^ 2 / (αR - αL) ^ 2)
theorem lineSearchQuadInterp_def (ψ : ℝ → ℝ) (αL αR α : ℝ) :
    lineSearchQuadInterp ψ αL αR α = ψ αL + (α - αL) * deriv ψ αL +
      (ψ αR - ψ αL - (αR - αL) * deriv ψ αL) * ((α - αL) ^ 2 / (αR - αL) ^ 2) := by rfl
@[simp, grind =]
theorem lineSearchQuadInterp_apply (ψ : ℝ → ℝ) (αL αR α : ℝ) :
    lineSearchQuadInterp ψ αL αR α = ψ αL + (α - αL) * deriv ψ αL +
      (ψ αR - ψ αL - (αR - αL) * deriv ψ αL) * ((α - αL) ^ 2 / (αR - αL) ^ 2) := by rfl

/-- Minimizer `c_ℓ` of the quadratic interpolant `q` (`\label{alpha_k}`). -/
noncomputable def lineSearchQuadMin (ψ : ℝ → ℝ) (αL αR : ℝ) : ℝ :=
  αL + ((αR - αL) / 2) * ((-(αR - αL) * deriv ψ αL) / (ψ αR - ψ αL - (αR - αL) * deriv ψ αL))
theorem lineSearchQuadMin_def (ψ : ℝ → ℝ) (αL αR : ℝ) :
    lineSearchQuadMin ψ αL αR = αL + ((αR - αL) / 2) *
      ((-(αR - αL) * deriv ψ αL) / (ψ αR - ψ αL - (αR - αL) * deriv ψ αL)) := by rfl
@[simp, grind =]
theorem lineSearchQuadMin_apply (ψ : ℝ → ℝ) (αL αR : ℝ) :
    lineSearchQuadMin ψ αL αR = αL + ((αR - αL) / 2) *
      ((-(αR - αL) * deriv ψ αL) / (ψ αR - ψ αL - (αR - αL) * deriv ψ αL)) := by rfl

/-- Interpolation properties and global minimality of `lineSearchQuadMin` for `q`. -/
theorem lineSearchQuadInterp_spec {ψ : ℝ → ℝ} {ρ σ αL αR : ℝ}
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hd0 : deriv ψ 0 < 0) (hbr : IsLineSearchBracket ψ ρ σ αL αR) :
    lineSearchQuadInterp ψ αL αR αL = ψ αL ∧
      deriv (lineSearchQuadInterp ψ αL αR) αL = deriv ψ αL ∧
      lineSearchQuadInterp ψ αL αR αR = ψ αR ∧
      IsMinOn (lineSearchQuadInterp ψ αL αR) univ (lineSearchQuadMin ψ αL αR) := by
  have hlt : αL < αR := hbr.2.1; have hlen : αR - αL ≠ 0 := (sub_pos.mpr hlt).ne'
  obtain ⟨hdL_neg, hmid, hright⟩ := lineSearchBracket_slope_gt hρ hρσ hd0 hbr
  have hA_pos : 0 < ψ αR - ψ αL - (αR - αL) * deriv ψ αL := by
    nlinarith [(div_lt_one (hρ.trans hρσ)).mpr hρσ,
      mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hdL_neg]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · have hq : HasDerivAt (lineSearchQuadInterp ψ αL αR) (deriv ψ αL) αL := by
      unfold lineSearchQuadInterp
      have hlin : HasDerivAt (fun α ↦ ψ αL + (α - αL) * deriv ψ αL) (deriv ψ αL) αL := by
        simpa using (((hasDerivAt_id αL).sub_const αL).mul_const (deriv ψ αL)).const_add (ψ αL)
      have hsq : HasDerivAt (fun α ↦ (α - αL) ^ 2) 0 αL := by
        simpa using ((hasDerivAt_id αL).sub_const αL).fun_pow 2
      simpa using hlin.fun_add ((hsq.div_const ((αR - αL) ^ 2)).const_mul _)
    exact hq.deriv
  · rw [lineSearchQuadInterp_apply, div_self (pow_ne_zero 2 hlen)]; ring
  · intro α _
    change lineSearchQuadInterp ψ αL αR (lineSearchQuadMin ψ αL αR) ≤
      lineSearchQuadInterp ψ αL αR α
    rw [lineSearchQuadInterp_apply, lineSearchQuadInterp_apply, lineSearchQuadMin_apply]
    set A := ψ αR - ψ αL - (αR - αL) * deriv ψ αL; set L := αR - αL
    have hdiff : ψ αL + (α - αL) * deriv ψ αL + A * ((α - αL) ^ 2 / L ^ 2) -
        (ψ αL + (αL + L / 2 * (-L * deriv ψ αL / A) - αL) * deriv ψ αL +
          A * ((αL + L / 2 * (-L * deriv ψ αL / A) - αL) ^ 2 / L ^ 2)) =
        (A / L ^ 2) * ((α - αL) + L ^ 2 * deriv ψ αL / (2 * A)) ^ 2 := by
      field_simp [hlen, hA_pos.ne']; ring
    linarith [mul_nonneg (div_nonneg hA_pos.le (sq_nonneg L))
      (sq_nonneg ((α - αL) + L ^ 2 * deriv ψ αL / (2 * A)))]

/-- Minimum derivative ratio `M_ℓ = inf_{α ∈ [αL, αR]} ψ'(α) / ψ'(αL)` (`lines 736–742`). -/
noncomputable def lineSearchMinDerivRatio (ψ : ℝ → ℝ) (αL αR : ℝ) : ℝ :=
  sInf ((fun α ↦ deriv ψ α / deriv ψ αL) '' Icc αL αR)
theorem lineSearchMinDerivRatio_def (ψ : ℝ → ℝ) (αL αR : ℝ) :
    lineSearchMinDerivRatio ψ αL αR =
      sInf ((fun α ↦ deriv ψ α / deriv ψ αL) '' Icc αL αR) := by rfl

/-- Mean-value ratio and strict bounds (`\label{sigma}`, `\label{c_ell bound}`, lines 722–749). -/
theorem lineSearchQuadMin_bounds {ψ : ℝ → ℝ} {ρ σ αL αR : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ)
    (hd0 : deriv ψ 0 < 0) (hbr : IsLineSearchBracket ψ ρ σ αL αR) :
    (∃ αBar ∈ Icc αL αR,
        lineSearchMinDerivRatio ψ αL αR < deriv ψ αBar / deriv ψ αL ∧
        deriv ψ αBar / deriv ψ αL < ρ / σ) ∧
      αL < αL + (1 / (2 * (1 - lineSearchMinDerivRatio ψ αL αR))) * (αR - αL) ∧
      αL + (1 / (2 * (1 - lineSearchMinDerivRatio ψ αL αR))) * (αR - αL) <
        lineSearchQuadMin ψ αL αR ∧
      lineSearchQuadMin ψ αL αR < αL + (σ / (2 * (σ - ρ))) * (αR - αL) ∧
      αL + (σ / (2 * (σ - ρ))) * (αR - αL) < αR := by
  have hρσ : ρ < σ := by linarith
  have hlt : αL < αR := hbr.2.1; have hlen : 0 < αR - αL := sub_pos.mpr hlt
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hd_cont : Continuous (deriv ψ) := hψ.continuous_deriv_one
  obtain ⟨hdL_neg, hmid, hright⟩ := lineSearchBracket_slope_gt hρ hρσ hd0 hbr
  obtain ⟨αBar, hαBar_mem, hslope⟩ := exists_deriv_eq_slope ψ hlt
    hdiff.continuous.continuousOn (fun t _ ↦ (hdiff t).differentiableWithinAt)
  have hratio_lt : deriv ψ αBar / deriv ψ αL < ρ / σ := by
    rw [hslope, div_lt_iff_of_neg hdL_neg, lt_div_iff₀ hlen]; linarith
  set M := lineSearchMinDerivRatio ψ αL αR
  have hS_bdd : BddBelow ((fun α ↦ deriv ψ α / deriv ψ αL) '' Icc αL αR) :=
    (isCompact_Icc.image (hd_cont.div_const (deriv ψ αL))).bddBelow
  have hM_le_all : ∀ α ∈ Icc αL αR, M ≤ deriv ψ α / deriv ψ αL := fun α hα ↦
    csInf_le hS_bdd ⟨α, hα, rfl⟩
  have hM_lt_bar : M < deriv ψ αBar / deriv ψ αL := by
    refine lt_of_le_of_ne (hM_le_all αBar (Ioo_subset_Icc_self hαBar_mem)) fun heq ↦ ?_
    have hd_le_bar : ∀ α ∈ Icc αL αR, deriv ψ α ≤ deriv ψ αBar := fun α hα ↦
      (div_le_div_right_of_neg hdL_neg).mp (heq ▸ hM_le_all α hα)
    have hdL_lt_bar : deriv ψ αL < deriv ψ αBar :=
      (div_lt_one_of_neg hdL_neg).mp (hratio_lt.trans ((div_lt_one (hρ.trans hρσ)).mpr hρσ))
    rcases Metric.eventually_nhds_iff.mp
        (hd_cont.continuousAt.eventually (gt_mem_nhds hdL_lt_bar)) with ⟨ε, hε_pos, hε⟩
    let δ : ℝ := min (ε / 2) ((αR - αL) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hlen)
    have hδ_lt : αL + δ < αR := by linarith [min_le_right (ε / 2) ((αR - αL) / 2)]
    obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_deriv_eq_slope ψ (by linarith : αL < αL + δ)
      hdiff.continuous.continuousOn (fun t _ ↦ (hdiff t).differentiableWithinAt)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_deriv_eq_slope ψ hδ_lt
      hdiff.continuous.continuousOn (fun t _ ↦ (hdiff t).differentiableWithinAt)
    have hξ₁_lt : deriv ψ ξ₁ < deriv ψ αBar := hε <| by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ₁_mem.1)]
      linarith [hξ₁_mem.2, min_le_left (ε / 2) ((αR - αL) / 2)]
    have hξ₂_le := hd_le_bar ξ₂ ⟨by linarith [hξ₂_mem.1], hξ₂_mem.2.le⟩
    have hinc1 : ψ (αL + δ) - ψ αL = δ * deriv ψ ξ₁ := by rw [hξ₁]; field_simp [hδ_pos.ne']; ring
    have hinc2 : ψ αR - ψ (αL + δ) = (αR - (αL + δ)) * deriv ψ ξ₂ := by
      rw [hξ₂]; field_simp [(sub_pos.mpr hδ_lt).ne']
    have htot : ψ αR - ψ αL = (αR - αL) * deriv ψ αBar := by rw [hslope]; field_simp [hlen.ne']
    nlinarith
  have hbar_lt1 : deriv ψ αBar / deriv ψ αL < 1 :=
    hratio_lt.trans ((div_lt_one (hρ.trans hρσ)).mpr hρσ)
  have hM_lt1 : M < 1 := hM_lt_bar.trans hbar_lt1
  have hden_eq : (-(αR - αL) * deriv ψ αL) / (ψ αR - ψ αL - (αR - αL) * deriv ψ αL) =
      1 / (1 - deriv ψ αBar / deriv ψ αL) := by
    rw [show ψ αR - ψ αL = (αR - αL) * deriv ψ αBar by rw [hslope]; field_simp [hlen.ne']]
    have hne : deriv ψ αBar - deriv ψ αL ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0, div_self hdL_neg.ne] at hbar_lt1; linarith
    rw [div_eq_div_iff (by rw [← mul_sub]; exact mul_ne_zero hlen.ne' hne)
      (sub_pos.mpr hbar_lt1).ne']
    field_simp [hdL_neg.ne]; ring
  have h1 : αL < αL + (1 / (2 * (1 - M))) * (αR - αL) := by
    have : 0 < 1 - M := sub_pos.mpr hM_lt1
    linarith [show 0 < (1 / (2 * (1 - M))) * (αR - αL) by positivity]
  have h2 : αL + (1 / (2 * (1 - M))) * (αR - αL) < lineSearchQuadMin ψ αL αR := by
    rw [lineSearchQuadMin_apply, hden_eq]
    have hinv := one_div_lt_one_div_of_lt (sub_pos.mpr hbar_lt1)
      (by linarith : 1 - deriv ψ αBar / deriv ψ αL < 1 - M)
    have hlhs : 1 / (2 * (1 - M)) * (αR - αL) = ((αR - αL) / 2) * (1 / (1 - M)) := by
      field_simp [(sub_pos.mpr hM_lt1).ne']
    linarith [mul_lt_mul_of_pos_left hinv (half_pos hlen)]
  have h3 : lineSearchQuadMin ψ αL αR < αL + (σ / (2 * (σ - ρ))) * (αR - αL) := by
    rw [lineSearchQuadMin_apply, hden_eq]
    have hσ_pos : 0 < σ := hρ.trans hρσ; have hσρ_pos : 0 < σ - ρ := sub_pos.mpr hρσ
    have hinv := one_div_lt_one_div_of_lt (by rw [sub_pos, div_lt_one hσ_pos]; exact hρσ)
      (by linarith : 1 - ρ / σ < 1 - deriv ψ αBar / deriv ψ αL)
    rw [show 1 / (1 - ρ / σ) = σ / (σ - ρ) by field_simp [hσ_pos.ne', hσρ_pos.ne']] at hinv
    have hrhs : ((αR - αL) / 2) * (σ / (σ - ρ)) = (σ / (2 * (σ - ρ))) * (αR - αL) := by
      field_simp [hσρ_pos.ne']
    linarith [mul_lt_mul_of_pos_left hinv (half_pos hlen)]
  have h4 : αL + (σ / (2 * (σ - ρ))) * (αR - αL) < αR := by
    have hratio1 : σ / (2 * (σ - ρ)) < 1 :=
      (div_lt_one (by linarith : (0 : ℝ) < 2 * (σ - ρ))).mpr (by linarith : σ < 2 * (σ - ρ))
    nlinarith
  exact ⟨⟨αBar, Ioo_subset_Icc_self hαBar_mem, hM_lt_bar, hratio_lt⟩, h1, h2, h3, h4⟩

/-- Shrinking factor `η = σ / (2 * (σ - ρ))` (`line 757`). -/
noncomputable def lineSearchEta (ρ σ : ℝ) : ℝ := σ / (2 * (σ - ρ))
theorem lineSearchEta_def (ρ σ : ℝ) : lineSearchEta ρ σ = σ / (2 * (σ - ρ)) := by rfl
@[simp, grind =]
theorem lineSearchEta_apply (ρ σ : ℝ) : lineSearchEta ρ σ = σ / (2 * (σ - ρ)) := by rfl

theorem lineSearchEta_mem_Ioo {ρ σ : ℝ} (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ) :
    1 / 2 < lineSearchEta ρ σ ∧ lineSearchEta ρ σ < 1 := by
  rw [lineSearchEta_apply]; have hden : 0 < 2 * (σ - ρ) := by linarith
  exact ⟨(div_lt_div_iff₀ (by norm_num) hden).mpr (by linarith),
    (div_lt_one hden).mpr (by linarith)⟩

/-- Safeguarded quadratic-interpolation trial step `c̃_ℓ` (`\label{tilde_c}`). -/
noncomputable def safeguardedTrial (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) : ℝ :=
  max (lineSearchQuadMin ψ αL αR) (lineSearchEta ρ σ * αL + (1 - lineSearchEta ρ σ) * αR)
theorem safeguardedTrial_def (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) :
    safeguardedTrial ψ ρ σ αL αR = max (lineSearchQuadMin ψ αL αR)
      (lineSearchEta ρ σ * αL + (1 - lineSearchEta ρ σ) * αR) := by rfl

/-- One interval-shrinking update (`\label{interval_alpha}`). -/
noncomputable def shrinkBracket (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) : ℝ × ℝ :=
  let c := safeguardedTrial ψ ρ σ αL αR
  if ψ 0 + ρ * c * deriv ψ 0 < ψ c then (αL, c) else (c, αR)

theorem shrinkBracket_def (ψ : ℝ → ℝ) (ρ σ αL αR : ℝ) :
    shrinkBracket ψ ρ σ αL αR =
      let c := safeguardedTrial ψ ρ σ αL αR
      if ψ 0 + ρ * c * deriv ψ 0 < ψ c then (αL, c) else (c, αR) := by rfl

/-- `shrinkBracket` preserves `IsLineSearchBracket`, nests inside `[αL, αR]`, and contracts the
interval length by at least `lineSearchEta ρ σ` whenever `safeguardedTrial` does not satisfy weak
Wolfe (`lines 757–780`). -/
theorem shrinkBracket_preserves {ψ : ℝ → ℝ} {ρ σ αL αR : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ)
    (hd0 : deriv ψ 0 < 0) (hbr : IsLineSearchBracket ψ ρ σ αL αR)
    (hnot : ¬ Optimization.SatisfiesWeakWolfe ψ ρ σ (safeguardedTrial ψ ρ σ αL αR)) :
    let p := shrinkBracket ψ ρ σ αL αR
    IsLineSearchBracket ψ ρ σ p.1 p.2 ∧ αL ≤ p.1 ∧ p.2 ≤ αR ∧
      0 < p.2 - p.1 ∧ p.2 - p.1 ≤ lineSearchEta ρ σ * (αR - αL) := by
  obtain ⟨_, _, _, h3, h4⟩ := lineSearchQuadMin_bounds hψ hρ h2ρσ hd0 hbr
  obtain ⟨hη_gt, hη_lt⟩ := lineSearchEta_mem_Ioo hρ h2ρσ
  set η := lineSearchEta ρ σ; set c := safeguardedTrial ψ ρ σ αL αR
  have hc_def : c = max (lineSearchQuadMin ψ αL αR) (η * αL + (1 - η) * αR) :=
    safeguardedTrial_def ψ ρ σ αL αR
  have hlen : 0 < αR - αL := sub_pos.mpr hbr.2.1
  have hc_gt_L : αL < c := (by nlinarith : αL < η * αL + (1 - η) * αR).trans_le
    (hc_def ▸ le_max_right _ _)
  have hc_lt_R : c < αR := by rw [hc_def]; exact max_lt (h3.trans h4) (by nlinarith)
  have hc_pos : 0 < c := lt_of_le_of_lt hbr.1 hc_gt_L
  have hsubR : αR - c ≤ η * (αR - αL) := by
    linarith [show η * αL + (1 - η) * αR ≤ c from hc_def ▸ le_max_right _ _]
  have hsubL : c - αL ≤ η * (αR - αL) := by
    have hη_eq : η = σ / (2 * (σ - ρ)) := lineSearchEta_apply ρ σ
    have hhi : c ≤ αL + η * (αR - αL) := by
      rw [hc_def]; exact max_le (hη_eq ▸ h3.le) (by nlinarith)
    linarith
  rw [shrinkBracket_def]; dsimp only
  change (let p := if ψ 0 + ρ * c * deriv ψ 0 < ψ c then (αL, c) else (c, αR)
    IsLineSearchBracket ψ ρ σ p.1 p.2 ∧ αL ≤ p.1 ∧ p.2 ≤ αR ∧
      0 < p.2 - p.1 ∧ p.2 - p.1 ≤ η * (αR - αL))
  split_ifs with hfail
  · exact ⟨⟨hbr.1, hc_gt_L, hbr.2.2.1, hfail, hbr.2.2.2.2⟩, le_rfl, hc_lt_R.le,
      sub_pos.mpr hc_gt_L, hsubL⟩
  · push Not at hfail
    have hdc : deriv ψ c < σ * deriv ψ 0 := by
      by_contra hge; push Not at hge; exact hnot ⟨⟨hc_pos, hfail⟩, hge⟩
    exact ⟨⟨hc_pos.le, hc_lt_R, hfail, hbr.2.2.2.1, hdc⟩, hc_gt_L.le, le_rfl,
      sub_pos.mpr hc_lt_R, hsubR⟩

/-- Existence of the smallest `p : ℕ` giving the initial right bracket endpoint `α_0'' = 2^p η`
(`\label{alpha_0''}`, lines 800–803). -/
theorem exists_initRightEndpoint_pow_two {ψ : ℝ → ℝ} {ρ σ : ℝ}
    (hbdd : BddBelow (ψ '' Ici 0)) (hd0 : deriv ψ 0 < 0)
    (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ) (hσ1 : σ < 1) :
    ∃ p : ℕ,
      (∀ q < p, ψ ((2 : ℝ) ^ q * lineSearchEta ρ σ) ≤
        ψ 0 + ρ * ((2 : ℝ) ^ q * lineSearchEta ρ σ) * deriv ψ 0) ∧
      IsLineSearchBracket ψ ρ σ 0 ((2 : ℝ) ^ p * lineSearchEta ρ σ) := by
  have hη_pos : 0 < lineSearchEta ρ σ := by linarith [(lineSearchEta_mem_Ioo hρ h2ρσ).1]
  have hex : ∃ p : ℕ, ψ 0 + ρ * ((2 : ℝ) ^ p * lineSearchEta ρ σ) * deriv ψ 0 <
      ψ ((2 : ℝ) ^ p * lineSearchEta ρ σ) := by
    rcases hbdd with ⟨M, hM⟩
    have hden : 0 < ρ * (-deriv ψ 0) := mul_pos hρ (neg_pos.mpr hd0)
    obtain ⟨p, hp⟩ := exists_nat_gt ((ψ 0 - M) / (ρ * (-deriv ψ 0) * lineSearchEta ρ σ))
    have h2p : (p : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self (n := p)
    have hα_pos : 0 < (2 : ℝ) ^ p * lineSearchEta ρ σ := by positivity
    have hlt1 := (div_lt_iff₀ (mul_pos hden hη_pos)).mp (hp.trans h2p)
    exact ⟨p, by linarith [hM ⟨_, hα_pos.le, rfl⟩]⟩
  classical
  exact ⟨Nat.find hex, fun q hq ↦ not_lt.mp (Nat.find_min hex hq),
    ⟨le_rfl, by positivity, by simp, Nat.find_spec hex, by nlinarith⟩⟩

/-- Finite-termination lemma (`lines 782–796`, Algorithm 1 soundness): starting from any valid
bracket `(αL₀, αR₀)`, iterating `shrinkBracket` produces within finitely many steps a safeguarded
trial point satisfying weak Wolfe. -/
theorem exists_finite_iter_safeguardedTrial_satisfiesWeakWolfe {ψ : ℝ → ℝ} {ρ σ αL₀ αR₀ : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ)
    (hd0 : deriv ψ 0 < 0) (hbr₀ : IsLineSearchBracket ψ ρ σ αL₀ αR₀) :
    ∃ ℓ : ℕ,
      let p := (fun q : ℝ × ℝ ↦ shrinkBracket ψ ρ σ q.1 q.2)^[ℓ] (αL₀, αR₀)
      Optimization.SatisfiesWeakWolfe ψ ρ σ (safeguardedTrial ψ ρ σ p.1 p.2) := by
  by_contra hnever; push Not at hnever
  set F : ℝ × ℝ → ℝ × ℝ := fun q ↦ shrinkBracket ψ ρ σ q.1 q.2
  set aL : ℕ → ℝ := fun ℓ ↦ (F^[ℓ] (αL₀, αR₀)).1
  set aR : ℕ → ℝ := fun ℓ ↦ (F^[ℓ] (αL₀, αR₀)).2
  have hbr : ∀ ℓ, IsLineSearchBracket ψ ρ σ (aL ℓ) (aR ℓ) := fun ℓ ↦ by
    induction ℓ with
    | zero => exact hbr₀
    | succ m ih =>
      simpa [aL, aR, F, Function.iterate_succ_apply'] using
        (shrinkBracket_preserves hψ hρ h2ρσ hd0 ih (hnever m)).1
  have hstep_all : ∀ ℓ, aL ℓ ≤ aL (ℓ + 1) ∧ aR (ℓ + 1) ≤ aR ℓ ∧
      aR (ℓ + 1) - aL (ℓ + 1) ≤ lineSearchEta ρ σ * (aR ℓ - aL ℓ) := fun ℓ ↦ by
    have hstep := shrinkBracket_preserves hψ hρ h2ρσ hd0 (hbr ℓ) (hnever ℓ)
    exact ⟨by simpa [aL, F, Function.iterate_succ_apply'] using hstep.2.1,
      by simpa [aR, F, Function.iterate_succ_apply'] using hstep.2.2.1,
      by simpa only [aL, aR, F, Function.iterate_succ_apply'] using hstep.2.2.2.2⟩
  have hmonoL : Monotone aL := monotone_nat_of_le_succ fun ℓ ↦ (hstep_all ℓ).1
  have hantiR : Antitone aR := antitone_nat_of_succ_le fun ℓ ↦ (hstep_all ℓ).2.1
  have hbddL : BddAbove (range aL) :=
    ⟨αR₀, by rintro _ ⟨ℓ, rfl⟩; exact (hbr ℓ).2.1.le.trans (hantiR (Nat.zero_le ℓ))⟩
  set αStar : ℝ := ⨆ ℓ, aL ℓ
  have hlimL : Tendsto aL atTop (𝓝 αStar) := tendsto_atTop_ciSup hmonoL hbddL
  obtain ⟨hη_gt, hη_lt⟩ := lineSearchEta_mem_Ioo hρ h2ρσ
  have hgap : ∀ ℓ, aR ℓ - aL ℓ ≤ lineSearchEta ρ σ ^ ℓ * (αR₀ - αL₀) := fun ℓ ↦ by
    induction ℓ with
    | zero => simp [aL, aR]
    | succ m ih =>
      calc aR (m + 1) - aL (m + 1)
          ≤ lineSearchEta ρ σ * (aR m - aL m) := (hstep_all m).2.2
        _ ≤ lineSearchEta ρ σ * (lineSearchEta ρ σ ^ m * (αR₀ - αL₀)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = lineSearchEta ρ σ ^ (m + 1) * (αR₀ - αL₀) := by rw [pow_succ']; ring
  have hgap0 : Tendsto (fun ℓ ↦ aR ℓ - aL ℓ) atTop (𝓝 0) :=
    squeeze_zero (fun ℓ ↦ sub_nonneg.mpr (hbr ℓ).2.1.le) hgap
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hη_lt).mul_const _)
  have hlimR : Tendsto aR atTop (𝓝 αStar) := by
    rw [show aR = fun ℓ ↦ aL ℓ + (aR ℓ - aL ℓ) from funext fun ℓ ↦ by ring]
    simpa using hlimL.add hgap0
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hd_cont : Continuous (deriv ψ) := hψ.continuous_deriv_one
  choose ξ hξ_mem hξ_eq using fun ℓ ↦ exists_deriv_eq_slope ψ (hbr ℓ).2.1
    hdiff.continuous.continuousOn (fun t _ ↦ (hdiff t).differentiableWithinAt)
  have hlim_xi : Tendsto ξ atTop (𝓝 αStar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlimL hlimR
      (fun ℓ ↦ (hξ_mem ℓ).1.le) (fun ℓ ↦ (hξ_mem ℓ).2.le)
  have hdStar_ge : ρ * deriv ψ 0 ≤ deriv ψ αStar :=
    ge_of_tendsto ((hd_cont.tendsto αStar).comp hlim_xi) (Eventually.of_forall fun ℓ ↦ by
      change ρ * deriv ψ 0 ≤ deriv ψ (ξ ℓ)
      rw [hξ_eq ℓ, le_div_iff₀ (sub_pos.mpr (hbr ℓ).2.1)]
      linarith [(lineSearchBracket_slope_gt hρ (by linarith) hd0 (hbr ℓ)).2.2])
  have hdStar_le : deriv ψ αStar ≤ σ * deriv ψ 0 :=
    le_of_tendsto ((hd_cont.tendsto αStar).comp hlimL)
      (Eventually.of_forall fun ℓ ↦ (hbr ℓ).2.2.2.2.le)
  linarith [mul_lt_mul_of_neg_right (by linarith : ρ < σ) hd0]

/-- End-to-end Algorithm 1 soundness from `αL₀ = 0` and `αR₀ = 2^p η`. -/
theorem exists_finite_iter_from_zero_satisfiesWeakWolfe {ψ : ℝ → ℝ} {ρ σ : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hbdd : BddBelow (ψ '' Ici 0)) (hd0 : deriv ψ 0 < 0)
    (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ) (hσ1 : σ < 1) :
    ∃ p ℓ : ℕ,
      let αR₀ := (2 : ℝ) ^ p * lineSearchEta ρ σ
      let q := (fun r : ℝ × ℝ ↦ shrinkBracket ψ ρ σ r.1 r.2)^[ℓ] (0, αR₀)
      Optimization.SatisfiesWeakWolfe ψ ρ σ (safeguardedTrial ψ ρ σ q.1 q.2) := by
  obtain ⟨p, _, hbr₀⟩ := exists_initRightEndpoint_pow_two hbdd hd0 hρ h2ρσ hσ1
  obtain ⟨ℓ, hℓ⟩ := exists_finite_iter_safeguardedTrial_satisfiesWeakWolfe hψ hρ h2ρσ hd0 hbr₀
  exact ⟨p, ℓ, hℓ⟩

/-- Inner-product-space corollary for Algorithm 1 along the ray `α ↦ φ (x + α • d)`. -/
theorem exists_finite_iter_line_satisfiesWeakWolfe
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {g : E → E} {x d : E} {ρ σ : ℝ}
    (hg : ∀ z, HasFDerivAt φ (innerSL ℝ (g z)) z) (hcont : Continuous g)
    (hbdd : BddBelow (range φ)) (hdesc : ⟪g x, d⟫_ℝ < 0)
    (hρ : 0 < ρ) (h2ρσ : 2 * ρ < σ) (hσ1 : σ < 1) :
    ∃ p ℓ : ℕ,
      let ψ := fun α : ℝ ↦ φ (x + α • d)
      let αR₀ := (2 : ℝ) ^ p * lineSearchEta ρ σ
      let q := (fun r : ℝ × ℝ ↦ shrinkBracket ψ ρ σ r.1 r.2)^[ℓ] (0, αR₀)
      Optimization.SatisfiesWeakWolfe ψ ρ σ (safeguardedTrial ψ ρ σ q.1 q.2) := by
  set ψ : ℝ → ℝ := fun α ↦ φ (x + α • d)
  have hψ_deriv := hasDerivAt_line_of_hasFDerivAt hg x d
  have hψ_c1 : ContDiff ℝ 1 ψ := contDiff_one_iff_deriv.mpr
    ⟨fun α ↦ (hψ_deriv α).differentiableAt, by
      rw [show deriv ψ = fun α ↦ ⟪g (x + α • d), d⟫_ℝ from funext fun α ↦ (hψ_deriv α).deriv]
      exact Continuous.inner (hcont.comp (continuous_const.add (continuous_id.smul
        continuous_const))) continuous_const⟩
  have hbdd_ray : BddBelow (ψ '' Ici 0) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨α, _, rfl⟩; exact hM ⟨x + α • d, rfl⟩⟩
  have hd0 : deriv ψ 0 < 0 := by rw [(hψ_deriv 0).deriv, zero_smul, add_zero]; exact hdesc
  exact exists_finite_iter_from_zero_satisfiesWeakWolfe hψ_c1 hbdd_ray hd0 hρ h2ρσ hσ1

end LineSearch

end Papers.arxiv_2102_08048
