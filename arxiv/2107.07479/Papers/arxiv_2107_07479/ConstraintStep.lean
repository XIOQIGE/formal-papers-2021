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

public import Papers.arxiv_2107_07479.PhaseTwoBase

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Constraint Step Subproblem, Armijo Line Search, and Contraction for Phase Two of NPASA

Formalization of the Constraint Step convergence analysis for Phase Two of the Nonlinear Polyhedral
Active Set Algorithm (NPASA) of Diffenderfer and Hager (arXiv:2107.07479v1), proved under standard
Lean axioms:

1. **Constraint step subproblem & unscaled equivalence**: unique solvability of the slack-perturbed
   linearized constraint subproblem on `P.omega` via `perturbedGraphProj` (`constraintStepSol`,
   `wBarNext`, `yNext`, `isMinOn_constraintStepSol`) and equivalence with the unscaled `p * ‖y‖^2`
   formulation (`isMinOn_constraintStepSol_unscaled`).
2. **Backtracking Armijo line search & contraction**: vector-valued Lipschitz-Jacobian Taylor bound
   along the Constraint Step segment (`norm_h_add_smul_le_of_constraintStep`), finite termination of
   backtracking powers `σ ^ j` (`exists_constraintArmijo_pow`), and explicit step-length lower bound
   and single-step contraction factor (`constraintGamma`, `constraintStep_armijo_contraction`).
3. **Asymptotic constraint satisfaction**: vanishing equality residual `P.h (w i) → 0` across Phase
   Two Constraint Step iterations (`tendsto_h_zero_of_constraintStep`).

## Main declarations

- `NLProblem.constraintStepFeasibleSet`, `NLProblem.constraintStepUnscaledSet`: scaled and unscaled
  primal-slack feasible sets for the linearized equality subproblem on `P.omega`.
- `NLProblem.constraintStepSol`, `NLProblem.wBarNext`, `NLProblem.yNext`: unique primal-slack
  minimizer and its primal and slack components.
- `NLProblem.isMinOn_constraintStepSol`, `NLProblem.isMinOn_constraintStepSol_unscaled`: global
  optimality, uniqueness, and unscaled equivalence.
- `NLProblem.ConstraintArmijo`, `NLProblem.constraintGamma`: Armijo sufficient-decrease predicate
  and explicit backtracking step-length lower bound.
- `NLProblem.norm_h_add_smul_le_of_constraintStep`, `NLProblem.exists_constraintArmijo_pow`,
  `NLProblem.constraintStep_armijo_contraction`, `NLProblem.tendsto_h_zero_of_constraintStep`:
  segment residual bound, finite backtracking termination, single-step contraction, and asymptotic
  convergence `P.h (w i) → 0`.

## Source correspondence

- `\label{subsec:constraint-step-analysis}`, `\label{NewtonYScheme}`, `\label{NewtonYScheme.0}`,
  `\label{NewtonArmijo}`, `\label{lem:Lem6.1}`: `NLProblem.constraintStepFeasibleSet`,
  `NLProblem.constraintStepUnscaledSet`, `NLProblem.constraintStepSol`, `NLProblem.wBarNext`,
  `NLProblem.yNext`, `NLProblem.isMinOn_constraintStepSol`,
  `NLProblem.isMinOn_constraintStepSol_unscaled`, `NLProblem.ConstraintArmijo`,
  `NLProblem.constraintGamma`, `NLProblem.norm_h_add_smul_le_of_constraintStep`,
  `NLProblem.exists_constraintArmijo_pow`, `NLProblem.constraintStep_armijo_contraction`,
  `NLProblem.tendsto_h_zero_of_constraintStep`.

-/

public section

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Constraint Step Subproblem, Armijo Line Search, and Contraction -/

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Scaled primal-slack feasible set
`{(u, y) | ∇h(w)(u - w) + (√p)⁻¹ y = -h(w) ∧ u ∈ Ω}` for the Phase Two Constraint Step. -/
def constraintStepFeasibleSet (P : NLProblem n ℓ m) (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) :=
  {uy | P.jacobianH w (uy.1 - w) + (Real.sqrt p)⁻¹ • uy.2 = -P.h w ∧ uy.1 ∈ P.omega}

theorem constraintStepFeasibleSet_def (P : NLProblem n ℓ m)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    P.constraintStepFeasibleSet w p =
      {uy | P.jacobianH w (uy.1 - w) + (Real.sqrt p)⁻¹ • uy.2 = -P.h w ∧ uy.1 ∈ P.omega} := by rfl

@[simp, grind =]
theorem mem_constraintStepFeasibleSet_iff (P : NLProblem n ℓ m) {w : EuclideanSpace ℝ (Fin n)}
    {p : ℝ} {uy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)} :
    uy ∈ P.constraintStepFeasibleSet w p ↔
      P.jacobianH w (uy.1 - w) + (Real.sqrt p)⁻¹ • uy.2 = -P.h w ∧ uy.1 ∈ P.omega := by rfl

/-- Unscaled primal-slack feasible set `{(u, y) | ∇h(w)(u - w) + y = -h(w) ∧ u ∈ Ω}` appearing in
the Local Step pseudocode before rescaling `y` by `√p`. -/
def constraintStepUnscaledSet (P : NLProblem n ℓ m) (w : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) :=
  {uy | P.jacobianH w (uy.1 - w) + uy.2 = -P.h w ∧ uy.1 ∈ P.omega}

theorem constraintStepUnscaledSet_def (P : NLProblem n ℓ m) (w : EuclideanSpace ℝ (Fin n)) :
    P.constraintStepUnscaledSet w =
      {uy | P.jacobianH w (uy.1 - w) + uy.2 = -P.h w ∧ uy.1 ∈ P.omega} := by rfl

@[simp, grind =]
theorem mem_constraintStepUnscaledSet_iff (P : NLProblem n ℓ m) {w : EuclideanSpace ℝ (Fin n)}
    {uy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)} :
    uy ∈ P.constraintStepUnscaledSet w ↔
      P.jacobianH w (uy.1 - w) + uy.2 = -P.h w ∧ uy.1 ∈ P.omega := by rfl

/-- Unique primal-slack minimizer `(wBarNext, yNext)` of `‖u - w‖^2 + ‖y‖^2` over
`P.constraintStepFeasibleSet w p` for `p > 0` and nonempty `P.omega`. -/
def constraintStepSol (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) :=
  perturbedGraphProj P.omega hne P.isClosed_omega P.convex_omega (fderiv ℝ P.h w) (-P.h w) w
    (Real.sqrt p)

theorem constraintStepSol_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    P.constraintStepSol hne w p =
      perturbedGraphProj P.omega hne P.isClosed_omega P.convex_omega (fderiv ℝ P.h w) (-P.h w) w
        (Real.sqrt p) := by rfl

/-- Primal direction target `w̄_{i+1}` of the Constraint Step subproblem. -/
def wBarNext (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (P.constraintStepSol hne w p).1

theorem wBarNext_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    P.wBarNext hne w p = (P.constraintStepSol hne w p).1 := by rfl

/-- Scaled slack residual `y_{i+1}` of the Constraint Step subproblem. -/
def yNext (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) : EuclideanSpace ℝ (Fin ℓ) :=
  (P.constraintStepSol hne w p).2

theorem yNext_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    P.yNext hne w p = (P.constraintStepSol hne w p).2 := by rfl

private lemma mem_constraintStepFeasibleSet_iff_eq (P : NLProblem n ℓ m)
    {w : EuclideanSpace ℝ (Fin n)} {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin ℓ)} :
    (u, y) ∈ P.constraintStepFeasibleSet w p ↔
      y = Real.sqrt p • (-P.h w - fderiv ℝ P.h w (u - w)) ∧ u ∈ P.omega := by
  have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [mem_constraintStepFeasibleSet_iff, P.jacobianH_def]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← smul_inv_smul₀ hs_ne y, eq_sub_of_add_eq' h]
  · rw [h, inv_smul_smul₀ hs_ne, add_sub_cancel]

/-- The primal-slack pair `(P.wBarNext hne w p, P.yNext hne w p)` belongs to
`P.constraintStepFeasibleSet w p` when `0 < p`. -/
theorem constraintStepSol_mem_feasibleSet (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    (P.wBarNext hne w p, P.yNext hne w p) ∈ P.constraintStepFeasibleSet w p := by
  rw [P.mem_constraintStepFeasibleSet_iff_eq hp, wBarNext_def, yNext_def, constraintStepSol_def]
  have hspec := perturbedGraphProj_spec hne P.isClosed_omega P.convex_omega (fderiv ℝ P.h w)
    (-P.h w) w (Real.sqrt p)
  exact ⟨hspec.2.1, hspec.1⟩

/-- The Constraint Step target `P.wBarNext hne w p` lies in `P.omega`. -/
theorem wBarNext_mem_omega (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    P.wBarNext hne w p ∈ P.omega := by
  rw [wBarNext_def, constraintStepSol_def]
  exact (perturbedGraphProj_spec hne P.isClosed_omega P.convex_omega (fderiv ℝ P.h w)
    (-P.h w) w (Real.sqrt p)).1

/-- Linearized constraint identity `∇h(w)(wBarNext - w) = -h(w) - (√p)⁻¹ • yNext` for `0 < p`. -/
theorem jacobianH_wBarNext_sub (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    P.jacobianH w (P.wBarNext hne w p - w) = -P.h w - (Real.sqrt p)⁻¹ • P.yNext hne w p :=
  eq_sub_of_add_eq ((P.mem_constraintStepFeasibleSet_iff).mp
    (P.constraintStepSol_mem_feasibleSet hne w hp)).1

/-- Existence and uniqueness of the minimizer of `‖u - w‖^2 + ‖y‖^2` on
`P.constraintStepFeasibleSet w p` for `0 < p`. -/
theorem isMinOn_constraintStepSol (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    IsMinOn (fun uy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ↦
        ‖uy.1 - w‖ ^ 2 + ‖uy.2‖ ^ 2)
      (P.constraintStepFeasibleSet w p) (P.wBarNext hne w p, P.yNext hne w p) ∧
      ∀ uy ∈ P.constraintStepFeasibleSet w p,
        ‖uy.1 - w‖ ^ 2 + ‖uy.2‖ ^ 2 ≤
          ‖P.wBarNext hne w p - w‖ ^ 2 + ‖P.yNext hne w p‖ ^ 2 →
        uy = (P.wBarNext hne w p, P.yNext hne w p) := by
  have hspec := perturbedGraphProj_spec hne P.isClosed_omega P.convex_omega (fderiv ℝ P.h w)
    (-P.h w) w (Real.sqrt p)
  constructor
  · intro uy huy
    obtain ⟨hy_eq, hu_om⟩ := (P.mem_constraintStepFeasibleSet_iff_eq hp).mp (Prod.eta uy ▸ huy)
    have hm := (hspec.2.2.2 uy.1 hu_om uy.2 hy_eq).1
    rwa [← constraintStepSol_def, ← wBarNext_def, ← yNext_def] at hm
  · intro uy huy hle
    obtain ⟨hy_eq, hu_om⟩ := (P.mem_constraintStepFeasibleSet_iff_eq hp).mp (Prod.eta uy ▸ huy)
    rw [wBarNext_def, yNext_def, constraintStepSol_def] at hle ⊢
    obtain ⟨hu_eq, hy_eq'⟩ := (hspec.2.2.2 uy.1 hu_om uy.2 hy_eq).2 hle
    exact Prod.ext hu_eq hy_eq'

/-- Unscaled optimality equivalence: `(wBarNext, (√p)⁻¹ • yNext)` uniquely minimizes
`‖u - w‖^2 + p * ‖y‖^2` over `P.constraintStepUnscaledSet w` for `0 < p`. -/
theorem isMinOn_constraintStepSol_unscaled (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    (P.wBarNext hne w p, (Real.sqrt p)⁻¹ • P.yNext hne w p) ∈ P.constraintStepUnscaledSet w ∧
    IsMinOn (fun uy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ↦
        ‖uy.1 - w‖ ^ 2 + p * ‖uy.2‖ ^ 2)
      (P.constraintStepUnscaledSet w)
      (P.wBarNext hne w p, (Real.sqrt p)⁻¹ • P.yNext hne w p) := by
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hmem := (P.mem_constraintStepFeasibleSet_iff).mp
    (P.constraintStepSol_mem_feasibleSet hne w hp)
  refine ⟨(P.mem_constraintStepUnscaledSet_iff).mpr hmem, fun uy huy ↦ ?_⟩
  have hscaled_mem : (uy.1, Real.sqrt p • uy.2) ∈ P.constraintStepFeasibleSet w p := by
    obtain ⟨heq, huom⟩ := (P.mem_constraintStepUnscaledSet_iff).mp huy
    rw [mem_constraintStepFeasibleSet_iff]
    exact ⟨by dsimp only; rwa [inv_smul_smul₀ hs_pos.ne'], huom⟩
  have hmin : ‖P.wBarNext hne w p - w‖ ^ 2 + ‖P.yNext hne w p‖ ^ 2 ≤
      ‖uy.1 - w‖ ^ 2 + ‖Real.sqrt p • uy.2‖ ^ 2 :=
    (P.isMinOn_constraintStepSol hne w hp).1 hscaled_mem
  have h1 : ‖Real.sqrt p • uy.2‖ ^ 2 = p * ‖uy.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, Real.sq_sqrt hp.le]
  have h2 : p * ‖(Real.sqrt p)⁻¹ • P.yNext hne w p‖ ^ 2 = ‖P.yNext hne w p‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow,
      Real.sq_sqrt hp.le, mul_inv_cancel_left₀ hp.ne']
  change ‖P.wBarNext hne w p - w‖ ^ 2 + p * ‖(Real.sqrt p)⁻¹ • P.yNext hne w p‖ ^ 2 ≤
    ‖uy.1 - w‖ ^ 2 + p * ‖uy.2‖ ^ 2
  linarith

/-- Armijo sufficient-decrease condition `‖h(w + s (w̄ - w))‖ ≤ (1 - τ α s) ‖h(w)‖` for the
Constraint Step line search. -/
def ConstraintArmijo (P : NLProblem n ℓ m) (w wBar : EuclideanSpace ℝ (Fin n))
    (αNext τ s : ℝ) : Prop :=
  ‖P.h (w + s • (wBar - w))‖ ≤ (1 - τ * αNext * s) * ‖P.h w‖

theorem constraintArmijo_def (P : NLProblem n ℓ m) (w wBar : EuclideanSpace ℝ (Fin n))
    (αNext τ s : ℝ) :
    P.ConstraintArmijo w wBar αNext τ s =
      (‖P.h (w + s • (wBar - w))‖ ≤ (1 - τ * αNext * s) * ‖P.h w‖) := by rfl

@[simp, grind =]
theorem constraintArmijo_iff (P : NLProblem n ℓ m) {w wBar : EuclideanSpace ℝ (Fin n)}
    {αNext τ s : ℝ} :
    P.ConstraintArmijo w wBar αNext τ s ↔
      ‖P.h (w + s • (wBar - w))‖ ≤ (1 - τ * αNext * s) * ‖P.h w‖ := by rfl

/-- Step-length lower bound
`γ(w) = min { 1, r σ / M, 2 α σ (1 - τ) ‖h(w)‖ / (κ M^2) }` for the Constraint Step Armijo line
search. -/
def constraintGamma (P : NLProblem n ℓ m) (r σ M α τ κ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min 1 (min (r * σ / M) (2 * α * σ * (1 - τ) * ‖P.h w‖ / (κ * M ^ 2)))

theorem constraintGamma_def (P : NLProblem n ℓ m) (r σ M α τ κ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    P.constraintGamma r σ M α τ κ w =
      min 1 (min (r * σ / M) (2 * α * σ * (1 - τ) * ‖P.h w‖ / (κ * M ^ 2))) := by rfl

/-- Fundamental-theorem-of-calculus residual bound along the Constraint Step segment `[w, w + s d]`
inside `Metric.ball w r` under `P.h w ≠ 0` and `p ≥ ‖h(w)‖⁻²`:
`‖h(w + s (w̄ - w))‖ ≤ (1 - (1 - ‖y‖) s) ‖h(w)‖ + (κ / 2) s^2 ‖w̄ - w‖^2`. -/
theorem norm_h_add_smul_le_of_constraintStep (P : NLProblem n ℓ m)
    {w wBar : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin ℓ)}
    {p r κ s : ℝ} (hh_ne : P.h w ≠ 0) (hp_pos : 0 < p) (hp_ge : ‖P.h w‖⁻¹ ^ 2 ≤ p)
    (hlin : P.jacobianH w (wBar - w) + (Real.sqrt p)⁻¹ • y = -P.h w)
    (hs_nn : 0 ≤ s) (hs_le : s ≤ 1)
    (hseg_lt : s * ‖wBar - w‖ < r)
    (hdiff : ∀ u ∈ Metric.ball w r, DifferentiableAt ℝ P.h u)
    (hlip : ∀ u ∈ Metric.ball w r, ∀ v ∈ Metric.ball w r,
      ‖fderiv ℝ P.h u - fderiv ℝ P.h v‖ ≤ κ * ‖u - v‖) :
    ‖P.h (w + s • (wBar - w))‖ ≤
      (1 - (1 - ‖y‖) * s) * ‖P.h w‖ + (κ / 2) * s ^ 2 * ‖wBar - w‖ ^ 2 := by
  let d := wBar - w
  have hseg : ∀ t ∈ Icc 0 s, w + t • d ∈ Metric.ball w r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)).trans_lt hseg_lt
  have htaylor := Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment hs_nn hseg hdiff
    hlip
  have hjac : fderiv ℝ P.h w d = -P.h w - (Real.sqrt p)⁻¹ • y := by
    rw [← P.jacobianH_def]; exact eq_sub_of_add_eq hlin
  have hlin_comb : P.h w + s • fderiv ℝ P.h w d =
      (1 - s) • P.h w - (s * (Real.sqrt p)⁻¹) • y := by
    rw [hjac, smul_sub, smul_neg, sub_smul, one_smul, smul_smul]; abel
  have hhw_pos : 0 < ‖P.h w‖ := norm_pos_iff.mpr hh_ne
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hp_inv_le : (Real.sqrt p)⁻¹ ≤ ‖P.h w‖ := by
    have h1 : ‖P.h w‖⁻¹ ≤ Real.sqrt p := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hhw_pos.le)]
      exact Real.sqrt_le_sqrt hp_ge
    rw [inv_le_comm₀ hsp_pos hhw_pos]
    exact h1
  have hnorm_lin : ‖P.h w + s • fderiv ℝ P.h w d‖ ≤ (1 - (1 - ‖y‖) * s) * ‖P.h w‖ := by
    rw [hlin_comb]
    calc ‖(1 - s) • P.h w - (s * (Real.sqrt p)⁻¹) • y‖
        ≤ ‖(1 - s) • P.h w‖ + ‖(s * (Real.sqrt p)⁻¹) • y‖ := norm_sub_le _ _
      _ = (1 - s) * ‖P.h w‖ + s * ((Real.sqrt p)⁻¹ * ‖y‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_le),
            Real.norm_of_nonneg (mul_nonneg hs_nn (inv_nonneg.mpr hsp_pos.le)), mul_assoc]
      _ ≤ (1 - s) * ‖P.h w‖ + s * (‖P.h w‖ * ‖y‖) := by
          gcongr
      _ = (1 - (1 - ‖y‖) * s) * ‖P.h w‖ := by ring
  have hsplit : P.h (w + s • d) =
      (P.h w + s • fderiv ℝ P.h w d) + (P.h (w + s • d) - P.h w - s • fderiv ℝ P.h w d) := by
    abel
  calc ‖P.h (w + s • d)‖
      ≤ ‖P.h w + s • fderiv ℝ P.h w d‖ +
          ‖P.h (w + s • d) - P.h w - s • fderiv ℝ P.h w d‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
    _ ≤ (1 - (1 - ‖y‖) * s) * ‖P.h w‖ + (κ / 2) * s ^ 2 * ‖d‖ ^ 2 :=
        add_le_add hnorm_lin htaylor

/-- Finite termination of backtracking Armijo line search `s = σ^j` in the Constraint Step whenever
`P.h w ≠ 0` and `‖y‖ ≤ 1 - α` (`α > 0`). -/
theorem exists_constraintArmijo_pow (P : NLProblem n ℓ m)
    {w wBar : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin ℓ)}
    {p r κ α σ τ : ℝ} (hh_ne : P.h w ≠ 0) (hp_pos : 0 < p) (hp_ge : ‖P.h w‖⁻¹ ^ 2 ≤ p)
    (hlin : P.jacobianH w (wBar - w) + (Real.sqrt p)⁻¹ • y = -P.h w)
    (hα_pos : 0 < α) (hy_le : ‖y‖ ≤ 1 - α)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hτ_lt : τ < 1)
    (hr_pos : 0 < r)
    (hdiff : ∀ u ∈ Metric.ball w r, DifferentiableAt ℝ P.h u)
    (hlip : ∀ u ∈ Metric.ball w r, ∀ v ∈ Metric.ball w r,
      ‖fderiv ℝ P.h u - fderiv ℝ P.h v‖ ≤ κ * ‖u - v‖) :
    ∃ j : ℕ, P.ConstraintArmijo w wBar (1 - ‖y‖) τ (σ ^ j) := by
  have hpow_zero : Tendsto (fun j : ℕ ↦ σ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hσ_pos.le hσ_lt
  have hseg_ev : ∀ᶠ j : ℕ in atTop, σ ^ j * ‖wBar - w‖ < r := by
    have hlim : Tendsto (fun j : ℕ ↦ σ ^ j * ‖wBar - w‖) atTop (𝓝 (0 * ‖wBar - w‖)) :=
      hpow_zero.mul tendsto_const_nhds
    rw [zero_mul] at hlim
    exact hlim.eventually (gt_mem_nhds hr_pos)
  have hhw_pos : 0 < ‖P.h w‖ := norm_pos_iff.mpr hh_ne
  have hrhs_pos : 0 < (1 - τ) * (1 - ‖y‖) * ‖P.h w‖ :=
    mul_pos (mul_pos (sub_pos.mpr hτ_lt) (by linarith)) hhw_pos
  have hquad_ev : ∀ᶠ j : ℕ in atTop,
      (κ / 2) * σ ^ j * ‖wBar - w‖ ^ 2 < (1 - τ) * (1 - ‖y‖) * ‖P.h w‖ := by
    have hlim : Tendsto (fun j : ℕ ↦ (κ / 2) * σ ^ j * ‖wBar - w‖ ^ 2) atTop
        (𝓝 ((κ / 2) * 0 * ‖wBar - w‖ ^ 2)) :=
      (tendsto_const_nhds.mul hpow_zero).mul tendsto_const_nhds
    simp only [mul_zero, zero_mul] at hlim
    exact hlim.eventually (gt_mem_nhds hrhs_pos)
  obtain ⟨j, hj_seg, hj_quad⟩ := (hseg_ev.and hquad_ev).exists
  refine ⟨j, (P.constraintArmijo_iff).mpr ?_⟩
  have hs_pos : 0 < σ ^ j := pow_pos hσ_pos j
  have hs_le : σ ^ j ≤ 1 := pow_le_one₀ hσ_pos.le hσ_lt.le
  have hbound := P.norm_h_add_smul_le_of_constraintStep hh_ne hp_pos hp_ge hlin hs_pos.le hs_le
    hj_seg hdiff hlip
  have hmul := mul_lt_mul_of_pos_left hj_quad hs_pos
  nlinarith

/-- **Constraint Step Armijo contraction**: for any backtracking step `s ≤ 1` satisfying the Armijo
condition (with `σ⁻¹ * s ≤ 1` violating Armijo whenever `s < 1`), the Constraint Step contracts
`‖P.h w‖` by at least `1 - constraintGamma * (1 - ‖y‖) * τ`. -/
theorem constraintStep_armijo_contraction (P : NLProblem n ℓ m)
    {w wBar : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin ℓ)}
    {p r σ M α τ κ s : ℝ}
    (hh_ne : P.h w ≠ 0) (hp_pos : 0 < p) (hp_ge : ‖P.h w‖⁻¹ ^ 2 ≤ p)
    (hlin : P.jacobianH w (wBar - w) + (Real.sqrt p)⁻¹ • y = -P.h w)
    (hM_pos : 0 < M) (hd_le : ‖wBar - w‖ ≤ M)
    (hα_pos : 0 < α) (hy_le : ‖y‖ ≤ 1 - α)
    (hσ_pos : 0 < σ) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (hκ_pos : 0 < κ)
    (hdiff : ∀ u ∈ Metric.ball w r, DifferentiableAt ℝ P.h u)
    (hlip : ∀ u ∈ Metric.ball w r, ∀ v ∈ Metric.ball w r,
      ‖fderiv ℝ P.h u - fderiv ℝ P.h v‖ ≤ κ * ‖u - v‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1)
    (harm : P.ConstraintArmijo w wBar (1 - ‖y‖) τ s)
    (hback : s < 1 → σ⁻¹ * s ≤ 1 ∧ ¬ P.ConstraintArmijo w wBar (1 - ‖y‖) τ (σ⁻¹ * s)) :
    P.constraintGamma r σ M α τ κ w ≤ s ∧
    ‖P.h (w + s • (wBar - w))‖ ≤
      (1 - P.constraintGamma r σ M α τ κ w * (1 - ‖y‖) * τ) * ‖P.h w‖ := by
  have hs_ge : P.constraintGamma r σ M α τ κ w ≤ s := by
    rw [constraintGamma_def]
    rcases hs_le.eq_or_lt with rfl | hs_lt
    · exact min_le_left _ _
    · obtain ⟨hs'_le, hnot_arm⟩ := hback hs_lt
      let s' := σ⁻¹ * s
      have hs'_pos : 0 < s' := mul_pos (inv_pos.mpr hσ_pos) hs_pos
      by_cases hcase : r ≤ s' * ‖wBar - w‖
      · have h1 : r ≤ σ⁻¹ * s * M :=
          hcase.trans (mul_le_mul_of_nonneg_left hd_le hs'_pos.le)
        have h2 : r * σ / M ≤ s := by
          rw [div_le_iff₀ hM_pos]
          have hm := mul_le_mul_of_nonneg_right h1 hσ_pos.le
          have hcancel : σ⁻¹ * s * M * σ = s * M := by field_simp [hσ_pos.ne']
          linarith
        exact (min_le_right _ _).trans ((min_le_left _ _).trans h2)
      · push Not at hcase
        rw [P.constraintArmijo_iff, not_le] at hnot_arm
        have htay := P.norm_h_add_smul_le_of_constraintStep hh_ne hp_pos hp_ge hlin hs'_pos.le
          hs'_le hcase hdiff hlip
        have hlt_sq : (1 - τ * (1 - ‖y‖) * s') * ‖P.h w‖ <
            (1 - (1 - ‖y‖) * s') * ‖P.h w‖ + (κ / 2) * s' ^ 2 * M ^ 2 := by
          have hd_sq : ‖wBar - w‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hd_le 2
          have hterm : (κ / 2) * s' ^ 2 * ‖wBar - w‖ ^ 2 ≤ (κ / 2) * s' ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_left hd_sq (by positivity)
          linarith
        have hdiv_s' : (1 - τ) * (1 - ‖y‖) * ‖P.h w‖ < (κ / 2) * s' * M ^ 2 := by
          have hm : s' * ((1 - τ) * (1 - ‖y‖) * ‖P.h w‖) < s' * ((κ / 2) * s' * M ^ 2) := by
            nlinarith
          exact lt_of_mul_lt_mul_left hm hs'_pos.le
        have hstep_gt : 2 * α * σ * (1 - τ) * ‖P.h w‖ / (κ * M ^ 2) ≤ s := by
          have hκM_pos : 0 < κ * M ^ 2 := by positivity
          rw [div_le_iff₀ hκM_pos]
          have hα_le : α ≤ 1 - ‖y‖ := by linarith
          have hhw_nn : 0 ≤ ‖P.h w‖ := norm_nonneg _
          have hmono : (1 - τ) * α * ‖P.h w‖ ≤ (1 - τ) * (1 - ‖y‖) * ‖P.h w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hα_le (sub_pos.mpr hτ_lt).le) hhw_nn
          have hlt2 : 2 * σ * ((1 - τ) * α * ‖P.h w‖) < 2 * σ * ((κ / 2) * s' * M ^ 2) :=
            mul_lt_mul_of_pos_left (hmono.trans_lt hdiv_s') (by positivity)
          have hrhs_eq : 2 * σ * ((κ / 2) * s' * M ^ 2) = s * (κ * M ^ 2) := by
            dsimp only [s']; field_simp [hσ_pos.ne']
          linarith
        exact (min_le_right _ _).trans ((min_le_right _ _).trans hstep_gt)
  refine ⟨hs_ge, ?_⟩
  rw [P.constraintArmijo_iff] at harm
  have hα_nn : 0 ≤ 1 - ‖y‖ := by linarith
  have hhw_nn : 0 ≤ ‖P.h w‖ := norm_nonneg _
  have hmul : P.constraintGamma r σ M α τ κ w * ((1 - ‖y‖) * τ * ‖P.h w‖) ≤
      s * ((1 - ‖y‖) * τ * ‖P.h w‖) :=
    mul_le_mul_of_nonneg_right hs_ge (by positivity)
  nlinarith

/-- **Asymptotic vanishing of constraint violation in the Constraint Step**: if at each step `i`
either `P.h (w i) = 0` (with `P.h (w (i + 1)) = 0`) or the Armijo contraction bound holds with
`α ≤ αSeq i ≤ 1`, then `P.h (w i) → 0` as `i → ∞`. -/
theorem tendsto_h_zero_of_constraintStep (P : NLProblem n ℓ m)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq : ℕ → ℝ} {r σ M α τ κ : ℝ}
    (hr_pos : 0 < r) (hσ_pos : 0 < σ) (hM_pos : 0 < M)
    (hα_pos : 0 < α) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (hκ_pos : 0 < κ)
    (hstep : ∀ i : ℕ, (P.h (w i) = 0 ∧ P.h (w (i + 1)) = 0) ∨
      (α ≤ αSeq i ∧ αSeq i ≤ 1 ∧
        ‖P.h (w (i + 1))‖ ≤
          (1 - P.constraintGamma r σ M α τ κ (w i) * αSeq i * τ) * ‖P.h (w i)‖)) :
    Tendsto (fun i ↦ P.h (w i)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun i ↦ ‖P.h (w i)‖
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ norm_nonneg _
  have hγ_nn : ∀ i, 0 ≤ P.constraintGamma r σ M α τ κ (w i) := fun i ↦ by
    rw [constraintGamma_def]
    refine le_min zero_le_one (le_min (by positivity) ?_)
    exact div_nonneg (mul_nonneg (by positivity) (ha_nn i)) (by positivity)
  have hγ_le1 : ∀ i, P.constraintGamma r σ M α τ κ (w i) ≤ 1 := fun i ↦ by
    rw [constraintGamma_def]; exact min_le_left _ _
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun i ↦ by
    rcases hstep i with ⟨h0, h0'⟩ | ⟨hα_le, hα_le1, hcon⟩
    · dsimp only [a]; rw [h0, h0', norm_zero]
    · have hprod_nn : 0 ≤ P.constraintGamma r σ M α τ κ (w i) * αSeq i * τ :=
        mul_nonneg (mul_nonneg (hγ_nn i) (hα_pos.le.trans hα_le)) hτ_pos.le
      dsimp only [a] at hcon ⊢
      nlinarith [ha_nn i]
  have ha_bdd : BddBelow (Set.range a) := ⟨0, Set.forall_mem_range.mpr ha_nn⟩
  let L : ℝ := ⨅ i, a i
  have ha_tend : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hL_nn : 0 ≤ L := le_ciInf ha_nn
  have hL_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    have ha_ge : ∀ i, L ≤ a i := fun i ↦ ciInf_le ha_bdd i
    let γStar : ℝ := min 1 (min (r * σ / M) (2 * α * σ * (1 - τ) * L / (κ * M ^ 2)))
    have hγStar_pos : 0 < γStar :=
      lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hcon_unif : ∀ i, a (i + 1) ≤ (1 - γStar * α * τ) * a i := fun i ↦ by
      rcases hstep i with ⟨h0, _⟩ | ⟨hα_le, _, hcon⟩
      · exfalso
        have h := ha_ge i
        dsimp only [a] at h
        rw [h0, norm_zero] at h
        linarith
      · have hγ_ge : γStar ≤ P.constraintGamma r σ M α τ κ (w i) := by
          rw [constraintGamma_def]
          refine min_le_min_left 1 (min_le_min_left _ ?_)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (ha_ge i) (by positivity)
        have hprod_ge : γStar * α * τ ≤ P.constraintGamma r σ M α τ κ (w i) * αSeq i * τ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hγ_ge hα_le hα_pos.le (hγ_nn i)) hτ_pos.le
        dsimp only [a] at hcon ⊢
        nlinarith [ha_nn i]
    have hlim_succ : Tendsto (fun i ↦ a (i + 1)) atTop (𝓝 L) :=
      ha_tend.comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun i ↦ (1 - γStar * α * τ) * a i) atTop
        (𝓝 ((1 - γStar * α * τ) * L)) :=
      tendsto_const_nhds.mul ha_tend
    have hineq : L ≤ (1 - γStar * α * τ) * L :=
      le_of_tendsto_of_tendsto' hlim_succ hlim_rhs hcon_unif
    nlinarith [mul_pos (mul_pos hγStar_pos hα_pos) hτ_pos]
  rw [hL_zero] at ha_tend
  exact tendsto_zero_iff_norm_tendsto_zero.mpr ha_tend

end NLProblem

end Papers.arxiv_2107_07479
