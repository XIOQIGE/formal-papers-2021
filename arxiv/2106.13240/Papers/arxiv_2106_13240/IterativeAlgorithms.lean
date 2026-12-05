module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sleiman Mhanna, Isam Saedi, Pierluigi
   Mancarella, "Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow
   Problem", arXiv:2106.13240 (v1), https://arxiv.org/abs/2106.13240, DOI:
   https://doi.org/10.1109/TPWRS.2021.3092760. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13240.AveragePressureConvex
public import Papers.arxiv_2106_13240.GeneralForm
public import Papers.arxiv_2106_13240.Model
public import Papers.arxiv_2106_13240.PolyhedralEnvelopes
public import Papers.arxiv_2106_13240.PolyhedralRelaxation
public import Papers.arxiv_2106_13240.TaylorGradients

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative MILP-based and LP-based Algorithms (`Alg_SMILP` and `Alg_SLPH`)

Formalization of Sections V (``), VI (``), and the optimality gap
metrics of Section VII (``) of `arXiv:2106.13240v1` (building on the
coordinate Fréchet gradients and Taylor cuts in `Papers.arxiv_2106_13240.TaylorGradients`):

1. **Algorithm 1 (``, `(28a)`–`(29c)`)**:
   Phase I LP subproblem `OEGF_TaylorI` (`(28a)`–`(28g)`), Phase II MILP subproblem
   `OEGF_TaylorI_MILP` (`(29a)`–`(29c)`), polyhedral-LP and general-form penalized objectives
   (`smilpMoegfPenalty`, `smilpPolyObj`, `smilpGeneralObj`) with nonnegativity, zero-slack fixed
   point, and `ℓ₁`-epigraph linearization theorems, cut-set update `updateCutSets`,
   two-constraint automatic step-size penalty update `updateAlphaTwo` covering both `(1m)` and
   `(1o)` per pipe/period, full iteration step `smilpStepState` with positivity and upper-bound
   invariants, non-stationary electrical feasibility (`isSmilpRepaired_elec_of_isFeasible`) and
   repaired-subproblem feasibility on `moegfGeneralMinlp` using `moegfElecGrad` and `moegfGasGrad`,
   non-stationary cold-start witness on `sampleNetwork`, and exact-tolerance feasibility recovery.
2. **Algorithm 2 (``, `(30a)`–`(30b)`)**:
   Phase II LP steering subproblem `OEGF_TaylorII` (`(30a)`–`(30b)`), objective `slphPolyObj` /
   `slphGeneralObj`, initial flow-based steering targets `initSteeringTarget`, nonnegativity and
   zero-penalty integrality of `steeringPenalty`, `K_f`-periodic steering flip `flipSteeringTarget`
   and Phase II step `slphStepPhase2` (matching Algorithm 2 lines 9–26), and termination
   feasibility recovery on both `GeneralMinlp` and `MoegfDispatch`.
3. **Optimality gap metrics (Section VII)**: `optGap` and `relOptGap` with lower/upper bounds and
   direct composition with `micp_relaxation_lower_bound`.

## Source correspondence (`arXiv:2106.13240v1`)

* Section V (``), Algorithm 1 (``), Problem `(28)`
  (``, `(28a)`–`(28g)`), and Problem `(29)` (``,
  `(29a)`–`(29c)`): `SmilpControl`, `SmilpIterate`, `smilpMoegfPenalty`, `smilpPolyObj`,
  `smilpGeneralObj`, `abs_penalty_epigraph_iff`, `IsSmilpGeneralSubproblemFeasible`,
  `IsSmilpRepairedSubproblemFeasible`, `isSmilpRepaired_elec_of_isFeasible`,
  `isSmilpRepaired_of_isFeasible`, `isSmilpRepaired_moegf_of_isMoegfFeasible`, `updateCutSets`,
  `updateAlpha`, `updateAlphaTwo`, `smilpStepState`, `smilpStepState_alpha_bounds`,
  `smilp_phaseII_exact_feasible`, `smilpRepaired_phaseII_exact_feasible`.
* Section VI (``), Algorithm 2 (``), and Problem `(30)`
  (``, `(30a)`–`(30b)`): `SlphControl`, `SlphIterate`, `initSteeringTarget`,
  `steeringPenalty`, `slphPolyObj`, `slphGeneralObj`, `steeringPenalty_eq_zero_iff`,
  `isNonPipeBinary_of_steeringPenalty_eq_zero`, `flipSteeringTarget`, `slphStepPhase2`,
  `slphStepPhase2_target_binary`, `slph_termination_feasible`,
  `slph_moegf_termination_of_steeringPenalty_eq_zero`.
* Section VII (``) optimality gap metrics `Ogap` and `ROgap`:
  `optGap`, `relOptGap`, `optGap_nonneg`, `optGap_le_100`, `relOptGap_nonneg`,
  `optGap_nonneg_of_micp_lower_bound`.
-/

namespace Papers.arxiv_2106_13240

@[expose] public section

open scoped BigOperators

section AlgorithmSmilp

/-! ### Section V: Iterative MILP-based Method (``, `(28a)`–`(29c)`) -/

/-- Algorithmic control constants for the iterative MILP-based successive linearization method. -/
structure SmilpControl where
  /-- Maximum iteration count `\overline{K}` (default `40`). -/
  maxIter : ℕ := 40
  /-- Feasibility tolerance `ε ∈ [10^{-10}, 10^{-4}]`. -/
  tol : ℝ
  /-- Slack penalty weight `σ ≫ 0` for electrical linearization residuals `r_i`. -/
  sigma : ℝ
  /-- Step-size penalty multiplier `γ > 0`. -/
  gamma : ℝ
  /-- Upper bound `\overline{α}` on gas step-size penalty weights. -/
  alphaMax : ℝ

/-- Iteration state across Phase I (LP) and Phase II (MILP) of the successive linearization loop. -/
structure SmilpIterate (ι ElecIdx P : Type*) (H : ℕ) where
  /-- Iteration counter `k ≥ 1`. -/
  iter : ℕ
  /-- History of all iterates `κ ↦ x^{(κ)}`. -/
  history : ℕ → (ι → ℝ)
  /-- Registered cut iteration indices `\mathcal{I}_i` for each electrical constraint `i`. -/
  cuts : ElecIdx → Finset ℕ
  /-- Pipeline flow step-size penalty weights `α_{mn}^{t,(k)}`. -/
  alpha : P → Fin H → ℝ

/-- Additional penalty objective terms on a `MoegfDispatch`:
`∑_t (∑_e σ (rFwd_e^t + rRev_e^t) + ∑_mn α_{mn}^{t,(k)} |φ_{mn}^t - φ_{mn}^{t,(k)}|)`. -/
def smilpMoegfPenalty {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype P]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (sigma : ℝ) (alpha : P → Fin net.horizon → ℝ)
    (xk x : MoegfDispatch net) (rFwd rRev : L → Fin net.horizon → ℝ) : ℝ :=
  ∑ t : Fin net.horizon,
    ((∑ e : L, sigma * (rFwd e t + rRev e t)) +
      ∑ e : P, alpha e t * |x.phiPipe e t - xk.phiPipe e t|)

lemma smilpMoegfPenalty_def {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype P]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (sigma : ℝ) (alpha : P → Fin net.horizon → ℝ)
    (xk x : MoegfDispatch net) (rFwd rRev : L → Fin net.horizon → ℝ) :
    smilpMoegfPenalty net sigma alpha xk x rFwd rRev =
      ∑ t : Fin net.horizon,
        ((∑ e : L, sigma * (rFwd e t + rRev e t)) +
          ∑ e : P, alpha e t * |x.phiPipe e t - xk.phiPipe e t|) := rfl

/-- Full linearized LP/MILP subproblem objective combining `polyObjective` with
`smilpMoegfPenalty`. -/
def smilpPolyObj {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma : ℝ) (alpha : P → Fin net.horizon → ℝ)
    (xk : MoegfDispatch net) (y : PolyDispatch net numPairs)
    (rFwd rRev : L → Fin net.horizon → ℝ) : ℝ :=
  polyObjective net y + smilpMoegfPenalty net sigma alpha xk y.toMoegfDispatch rFwd rRev

lemma smilpPolyObj_def {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma : ℝ) (alpha : P → Fin net.horizon → ℝ)
    (xk : MoegfDispatch net) (y : PolyDispatch net numPairs)
    (rFwd rRev : L → Fin net.horizon → ℝ) :
    smilpPolyObj net sigma alpha xk y rFwd rRev =
      polyObjective net y + smilpMoegfPenalty net sigma alpha xk y.toMoegfDispatch rFwd rRev := rfl

/-- General-form penalized subproblem objective adding electrical slack and pipeline step-size
penalties to a base objective `f0`. -/
def smilpGeneralObj {ι ElecIdx PipeIdx : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι)
    (sigma : ℝ) (alpha : PipeIdx → ℝ)
    (xk x : ι → ℝ) (r : ElecIdx → ℝ) : ℝ :=
  f0 x + (∑ i : ElecIdx, sigma * r i) +
    ∑ p : PipeIdx, alpha p * |x (pipeCoord p) - xk (pipeCoord p)|

lemma smilpGeneralObj_def {ι ElecIdx PipeIdx : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι)
    (sigma : ℝ) (alpha : PipeIdx → ℝ)
    (xk x : ι → ℝ) (r : ElecIdx → ℝ) :
    smilpGeneralObj f0 pipeCoord sigma alpha xk x r =
      f0 x + (∑ i : ElecIdx, sigma * r i) +
        ∑ p : PipeIdx, alpha p * |x (pipeCoord p) - xk (pipeCoord p)| := rfl

/-- Exact LP epigraph equivalence for weighted `ℓ₁` penalty terms: for `0 ≤ w`, `w * |a - b| ≤ v`
if and only if there exists an auxiliary variable `u` satisfying `a - b ≤ u`, `b - a ≤ u`, and
`w * u ≤ v`. -/
theorem abs_penalty_epigraph_iff {w a b v : ℝ} (hw : 0 ≤ w) :
    w * |a - b| ≤ v ↔ ∃ u : ℝ, a - b ≤ u ∧ b - a ≤ u ∧ w * u ≤ v := by
  constructor
  · intro h
    refine ⟨|a - b|, le_abs_self _, ?_, h⟩
    have : b - a = -(a - b) := by ring
    rw [this]; exact neg_le_abs _
  · rintro ⟨u, h1, h2, hwu⟩
    have habs : |a - b| ≤ u := abs_le.mpr ⟨by linarith, h1⟩
    exact (mul_le_mul_of_nonneg_left habs hw).trans hwu

/-- Nonnegativity of `smilpMoegfPenalty` whenever penalty weights and electrical slacks are
nonnegative. -/
theorem smilpMoegfPenalty_nonneg {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype P]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    {sigma : ℝ} {alpha : P → Fin net.horizon → ℝ}
    (hsigma : 0 ≤ sigma) (halpha : ∀ e t, 0 ≤ alpha e t)
    (xk x : MoegfDispatch net) {rFwd rRev : L → Fin net.horizon → ℝ}
    (hrFwd : ∀ e t, 0 ≤ rFwd e t) (hrRev : ∀ e t, 0 ≤ rRev e t) :
    0 ≤ smilpMoegfPenalty net sigma alpha xk x rFwd rRev := by
  unfold smilpMoegfPenalty
  refine Finset.sum_nonneg fun t _ ↦ add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun e _ ↦ mul_nonneg hsigma (add_nonneg (hrFwd e t) (hrRev e t))
  · exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (halpha e t) (abs_nonneg _)

/-- `polyObjective net y ≤ smilpPolyObj ...` for nonnegative penalty weights and slacks. -/
theorem polyObjective_le_smilpPolyObj {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    {sigma : ℝ} {alpha : P → Fin net.horizon → ℝ}
    (hsigma : 0 ≤ sigma) (halpha : ∀ e t, 0 ≤ alpha e t)
    (xk : MoegfDispatch net) (y : PolyDispatch net numPairs)
    {rFwd rRev : L → Fin net.horizon → ℝ}
    (hrFwd : ∀ e t, 0 ≤ rFwd e t) (hrRev : ∀ e t, 0 ≤ rRev e t) :
    polyObjective net y ≤ smilpPolyObj net sigma alpha xk y rFwd rRev := by
  rw [smilpPolyObj_def]
  linarith [smilpMoegfPenalty_nonneg net hsigma halpha xk y.toMoegfDispatch hrFwd hrRev]

/-- Exact objective agreement at a zero-slack stationary point: `smilpPolyObj` equals
`polyObjective net y` when `xk = y.toMoegfDispatch` and `rFwd = rRev = 0`. -/
@[simp]
theorem smilpPolyObj_self_zero {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma : ℝ) (alpha : P → Fin net.horizon → ℝ) (y : PolyDispatch net numPairs) :
    smilpPolyObj net sigma alpha y.toMoegfDispatch y (fun _ _ ↦ 0) (fun _ _ ↦ 0) =
      polyObjective net y := by
  simp [smilpPolyObj, smilpMoegfPenalty]

/-- `f0 x ≤ smilpGeneralObj ...` whenever `0 ≤ sigma`, `0 ≤ alpha`, and `0 ≤ r`. -/
theorem f0_le_smilpGeneralObj {ι ElecIdx PipeIdx : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι)
    {sigma : ℝ} {alpha : PipeIdx → ℝ}
    (hsigma : 0 ≤ sigma) (halpha : ∀ p, 0 ≤ alpha p)
    (xk x : ι → ℝ) {r : ElecIdx → ℝ} (hr : ∀ i, 0 ≤ r i) :
    f0 x ≤ smilpGeneralObj f0 pipeCoord sigma alpha xk x r := by
  rw [smilpGeneralObj_def]
  have h1 : 0 ≤ ∑ i : ElecIdx, sigma * r i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hsigma (hr i)
  have h2 : 0 ≤ ∑ p : PipeIdx, alpha p * |x (pipeCoord p) - xk (pipeCoord p)| :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (halpha p) (abs_nonneg _)
  linarith

/-- Exact general-form objective agreement at a zero-slack stationary point `x = xk`, `r = 0`. -/
@[simp]
theorem smilpGeneralObj_self_zero {ι ElecIdx PipeIdx : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι)
    (sigma : ℝ) (alpha : PipeIdx → ℝ) (x : ι → ℝ) :
    smilpGeneralObj f0 pipeCoord sigma alpha x x (fun _ : ElecIdx ↦ 0) = f0 x := by
  simp [smilpGeneralObj]

/-- Unmodified general-form linearized subproblem feasibility predicate (Phase I LP when
`phaseII = false` and Phase II MILP when `phaseII = true`), with `elec_cuts` stated as `≤ 0`. -/
structure IsSmilpGeneralSubproblemFeasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (gradGas : GasIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ) (xk : ι → ℝ)
    (phaseII : Bool) (x : ι → ℝ) (r : ElecIdx → ℝ) : Prop where
  lin_le : ∀ i : LinIdx, (∑ j : ι, P.linA i j * x j) ≤ P.linB i
  elec_eq : ∀ i : ElecIdx, taylorApprox (P.hElec i) (gradElec i) xk x = r i
  elec_cuts : ∀ i : ElecIdx, ∀ κ ∈ cuts i,
    taylorApprox (P.hElec i) (gradElec i) (history κ) x ≤ 0
  slack_nonneg : ∀ i : ElecIdx, 0 ≤ r i
  gas_eq : ∀ i : GasIdx, taylorApprox (P.hGas i) (gradGas i) xk x = 0
  bin_or_box : if phaseII
    then ∀ j ∈ P.binSet, x j = 0 ∨ x j = 1
    else ∀ j ∈ P.binSet, 0 ≤ x j ∧ x j ≤ 1

/-- Sign-repaired linearized subproblem feasibility predicate matching concave electrical residuals
`P.hElec i = p - q(θ)` (`q` convex): preserves `elec_eq : taylorApprox ... xk x = r i` (`0 ≤ r i`)
while orienting accumulated supporting cuts as `0 ≤ taylorApprox ... (history κ) x`. -/
structure IsSmilpRepairedSubproblemFeasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (gradGas : GasIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ) (xk : ι → ℝ)
    (phaseII : Bool) (x : ι → ℝ) (r : ElecIdx → ℝ) : Prop where
  lin_le : ∀ i : LinIdx, (∑ j : ι, P.linA i j * x j) ≤ P.linB i
  elec_eq : ∀ i : ElecIdx, taylorApprox (P.hElec i) (gradElec i) xk x = r i
  elec_cuts : ∀ i : ElecIdx, ∀ κ ∈ cuts i,
    0 ≤ taylorApprox (P.hElec i) (gradElec i) (history κ) x
  slack_nonneg : ∀ i : ElecIdx, 0 ≤ r i
  gas_eq : ∀ i : GasIdx, taylorApprox (P.hGas i) (gradGas i) xk x = 0
  bin_or_box : if phaseII
    then ∀ j ∈ P.binSet, x j = 0 ∨ x j = 1
    else ∀ j ∈ P.binSet, 0 ≤ x j ∧ x j ≤ 1

/-- Non-stationary electrical feasibility under the repaired sign convention: whenever `-P.hElec i`
is convex with Fréchet gradient `-gradElec i`, every feasible point `x` of `P` satisfies all
repaired electrical linearization and supporting-cut inequalities around an **arbitrary** reference
point `xk` and arbitrary cut history `history`, with nonnegative slack
`r i = taylorApprox (P.hElec i) (gradElec i) xk x ≥ 0`. -/
theorem isSmilpRepaired_elec_of_isFeasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ) (xk : ι → ℝ)
    (hconc : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ -P.hElec i y))
    (hgrad : ∀ i y0, HasFDerivAt (P.hElec i)
      (∑ j : ι, gradElec i y0 j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) y0)
    {x : ι → ℝ} (hx : P.IsFeasible x) :
    ∃ r : ElecIdx → ℝ,
      (∀ i, taylorApprox (P.hElec i) (gradElec i) xk x = r i) ∧
      (∀ i, 0 ≤ r i) ∧
      (∀ i, ∀ κ ∈ cuts i, 0 ≤ taylorApprox (P.hElec i) (gradElec i) (history κ) x) := by
  have hnonneg : ∀ i y0, 0 ≤ taylorApprox (P.hElec i) (gradElec i) y0 x := by
    intro i y0
    have hfd := (hgrad i y0).neg
    have hineq := convexOn_ge_add_fderiv (hconc i) (Set.mem_univ y0) (Set.mem_univ x) hfd
    have happ : (-∑ j : ι,
        gradElec i y0 j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) (x - y0) =
        -∑ j : ι, gradElec i y0 j * (x j - y0 j) := by
      simp [smul_eq_mul]
    rw [happ, hx.1 i, neg_zero] at hineq
    rw [taylorApprox_def]
    linarith
  exact ⟨fun i ↦ taylorApprox (P.hElec i) (gradElec i) xk x, fun _ ↦ rfl,
    fun i ↦ hnonneg i xk, fun i κ _ ↦ hnonneg i (history κ)⟩

/-- Stationary repaired-subproblem feasibility: when `-P.hElec i` is convex with Fréchet gradient
`-gradElec i`, every feasible point `x` of `P` satisfies `IsSmilpRepairedSubproblemFeasible` at
`xk = x` with zero slack `r = 0` for any cut history and cut sets. -/
theorem isSmilpRepaired_of_isFeasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (gradGas : GasIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ)
    (hconc : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ -P.hElec i y))
    (hgrad : ∀ i y0, HasFDerivAt (P.hElec i)
      (∑ j : ι, gradElec i y0 j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) y0)
    {x : ι → ℝ} (hx : P.IsFeasible x) (phaseII : Bool) :
    IsSmilpRepairedSubproblemFeasible P gradElec gradGas history cuts x phaseII x (fun _ ↦ 0) := by
  obtain ⟨_, _, _, hcuts⟩ :=
    isSmilpRepaired_elec_of_isFeasible P gradElec history cuts x hconc hgrad hx
  rcases hx with ⟨helec, hgas, hlin, hbin⟩
  refine ⟨hlin, fun i ↦ by simp [helec i], hcuts, fun _ ↦ le_rfl, fun i ↦ by simp [hgas i], ?_⟩
  cases phaseII
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro j hj
    rcases hbin j hj with h0 | h1
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · simp only [↓reduceIte]
    exact hbin

/-- Unconditional repaired-subproblem feasibility on `moegfGeneralMinlp net` using the concrete
coordinate gradients `moegfElecGrad net` and `moegfGasGrad net`: whenever branch conductances
`gLineFwd` and `gLineRev` are nonnegative, every MOEGF-feasible dispatch `x` satisfies
`IsSmilpRepairedSubproblemFeasible` at `xk = x.toCoord` for arbitrary cut histories. -/
theorem isSmilpRepaired_moegf_of_isMoegfFeasible {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S] [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (hgFwd : ∀ e, 0 ≤ net.gLineFwd e) (hgRev : ∀ e, 0 ≤ net.gLineRev e)
    (history : ℕ → (MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ))
    (cuts : (L × Fin net.horizon ⊕ L × Fin net.horizon) → Finset ℕ)
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) (phaseII : Bool) :
    IsSmilpRepairedSubproblemFeasible (moegfGeneralMinlp net) (moegfElecGrad net)
      (moegfGasGrad net) history cuts x.toCoord phaseII x.toCoord (fun _ ↦ 0) := by
  have hx_gen := (isMoegfFeasible_iff_generalMinlp net x).mp hx
  rcases hx_gen with ⟨helec, hgas, hlin, hbin⟩
  refine ⟨hlin, fun i ↦ by simp [helec i], fun i κ _ ↦ ?_,
    fun _ ↦ le_rfl, fun i ↦ by simp [hgas i], ?_⟩
  · rcases i with ⟨e, t⟩ | ⟨e, t⟩
    · rw [moegfElecGrad_taylor_inl, MoegfDispatch.ofCoord_toCoord]
      exact elecFwdTaylor_nonneg_of_feasible net
        (MoegfDispatch.ofCoord net (history κ)) x e t (hgFwd e) (hx.elec.pFwd_eq e t)
    · rw [moegfElecGrad_taylor_inr, MoegfDispatch.ofCoord_toCoord]
      exact elecRevTaylor_nonneg_of_feasible net
        (MoegfDispatch.ofCoord net (history κ)) x e t (hgRev e) (hx.elec.pRev_eq e t)
  · cases phaseII
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro j hj
      rcases hbin j hj with h0 | h1
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · simp only [↓reduceIte]
      exact hbin

/-- Cut-set augmentation rule: append iteration index `k` to `\mathcal{I}_i` whenever
`h_i(x^{(k+1)}) < 0`. -/
noncomputable def updateCutSets {ι ElecIdx : Type*}
    (hElec : ElecIdx → (ι → ℝ) → ℝ)
    (cuts : ElecIdx → Finset ℕ) (xNext : ι → ℝ) (k : ℕ) : ElecIdx → Finset ℕ :=
  fun i ↦
    @ite (Finset ℕ) (hElec i xNext < 0) (Classical.propDecidable _) (insert k (cuts i)) (cuts i)

lemma mem_updateCutSets_iff {ι ElecIdx : Type*}
    (hElec : ElecIdx → (ι → ℝ) → ℝ)
    (cuts : ElecIdx → Finset ℕ) (xNext : ι → ℝ) (k : ℕ) (i : ElecIdx) (κ : ℕ) :
    κ ∈ updateCutSets hElec cuts xNext k i ↔
      κ ∈ cuts i ∨ (κ = k ∧ hElec i xNext < 0) := by
  unfold updateCutSets
  split_ifs with h
  · simp only [Finset.mem_insert]
    exact ⟨fun hm ↦ hm.elim (fun heq ↦ Or.inr ⟨heq, h⟩) Or.inl,
      fun hm ↦ hm.elim Or.inr (fun ⟨heq, _⟩ ↦ Or.inl heq)⟩
  · exact ⟨Or.inl, fun hm ↦ hm.elim id (fun ⟨_, hlt⟩ ↦ absurd hlt h)⟩

lemma cuts_subset_updateCutSets {ι ElecIdx : Type*}
    (hElec : ElecIdx → (ι → ℝ) → ℝ)
    (cuts : ElecIdx → Finset ℕ) (xNext : ι → ℝ) (k : ℕ) (i : ElecIdx) :
    cuts i ⊆ updateCutSets hElec cuts xNext k i := fun κ hκ ↦
  (mem_updateCutSets_iff hElec cuts xNext k i κ).mpr (Or.inl hκ)

/-- Automatic step-size penalty update for a single gas residual:
`α := min(ᾱ, γ α)` when `oldViol ≤ newViol` and `tol < newViol`. -/
noncomputable def updateAlpha (alphaBar gamma tol oldViol newViol alpha : ℝ) : ℝ :=
  @ite ℝ (oldViol ≤ newViol ∧ tol < newViol) (Classical.propDecidable _)
    (min alphaBar (gamma * alpha)) alpha

/-- Two-constraint automatic step-size penalty update testing both pipeline gas residuals
(Weymouth flow and average pressure) for a pipe/period pair `(mn, t)`:
`α := min(ᾱ, γ α)` whenever either violation fails to decrease and remains above `tol`. -/
noncomputable def updateAlphaTwo (alphaBar gamma tol oldV1 newV1 oldV2 newV2 alpha : ℝ) : ℝ :=
  @ite ℝ ((oldV1 ≤ newV1 ∧ tol < newV1) ∨ (oldV2 ≤ newV2 ∧ tol < newV2))
    (Classical.propDecidable _) (min alphaBar (gamma * alpha)) alpha

/-- Invariant bounds `0 < α ≤ ᾱ` preserved by `updateAlpha`. -/
theorem alpha_bounds_invariant {alphaBar gamma tol oldViol newViol alpha : ℝ}
    (hpos : 0 < alpha) (hle : alpha ≤ alphaBar) (hgamma : 0 < gamma) :
    0 < updateAlpha alphaBar gamma tol oldViol newViol alpha ∧
      updateAlpha alphaBar gamma tol oldViol newViol alpha ≤ alphaBar := by
  unfold updateAlpha
  have hbar : 0 < alphaBar := hpos.trans_le hle
  split_ifs
  · exact ⟨lt_min hbar (mul_pos hgamma hpos), min_le_left _ _⟩
  · exact ⟨hpos, hle⟩

lemma alpha_monotone_of_gamma_ge_one {alphaBar gamma tol oldViol newViol alpha : ℝ}
    (hpos : 0 < alpha) (hle : alpha ≤ alphaBar) (hgamma : 1 ≤ gamma) :
    alpha ≤ updateAlpha alphaBar gamma tol oldViol newViol alpha := by
  unfold updateAlpha
  split_ifs
  · exact le_min hle (le_mul_of_one_le_left hpos.le hgamma)
  · exact le_rfl

/-- Invariant bounds `0 < α ≤ ᾱ` preserved by `updateAlphaTwo`. -/
theorem updateAlphaTwo_bounds_invariant {alphaBar gamma tol oldV1 newV1 oldV2 newV2 alpha : ℝ}
    (hpos : 0 < alpha) (hle : alpha ≤ alphaBar) (hgamma : 0 < gamma) :
    0 < updateAlphaTwo alphaBar gamma tol oldV1 newV1 oldV2 newV2 alpha ∧
      updateAlphaTwo alphaBar gamma tol oldV1 newV1 oldV2 newV2 alpha ≤ alphaBar := by
  unfold updateAlphaTwo
  have hbar : 0 < alphaBar := hpos.trans_le hle
  split_ifs
  · exact ⟨lt_min hbar (mul_pos hgamma hpos), min_le_left _ _⟩
  · exact ⟨hpos, hle⟩

lemma updateAlphaTwo_monotone_of_gamma_ge_one
    {alphaBar gamma tol oldV1 newV1 oldV2 newV2 alpha : ℝ}
    (hpos : 0 < alpha) (hle : alpha ≤ alphaBar) (hgamma : 1 ≤ gamma) :
    alpha ≤ updateAlphaTwo alphaBar gamma tol oldV1 newV1 oldV2 newV2 alpha := by
  unfold updateAlphaTwo
  split_ifs
  · exact le_min hle (le_mul_of_one_le_left hpos.le hgamma)
  · exact le_rfl

/-- Combined outer-loop state update of the successive linearization loop: records `xNext` at
`iter + 1`, augments cut sets via `updateCutSets`, and updates each `α_{mn}^{t,(k+1)}` via
`updateAlphaTwo` across both gas residuals (`gasViol1` and `gasViol2`). -/
noncomputable def smilpStepState {ι ElecIdx P : Type*} {H : ℕ}
    (ctrl : SmilpControl)
    (hElec : ElecIdx → (ι → ℝ) → ℝ)
    (gasViol1 gasViol2 : P → Fin H → (ι → ℝ) → ℝ)
    (st : SmilpIterate ι ElecIdx P H) (xNext : ι → ℝ) :
    SmilpIterate ι ElecIdx P H where
  iter := st.iter + 1
  history κ := if κ = st.iter + 1 then xNext else st.history κ
  cuts := updateCutSets hElec st.cuts xNext st.iter
  alpha e t := updateAlphaTwo ctrl.alphaMax ctrl.gamma ctrl.tol
    |gasViol1 e t (st.history st.iter)| |gasViol1 e t xNext|
    |gasViol2 e t (st.history st.iter)| |gasViol2 e t xNext|
    (st.alpha e t)

/-- `smilpStepState` preserves positivity and upper-bound invariants `0 < α ≤ ᾱ` across all
pipelines and time periods, and monotonically grows all cut sets `\mathcal{I}_i`. -/
theorem smilpStepState_alpha_bounds {ι ElecIdx P : Type*} {H : ℕ}
    (ctrl : SmilpControl) (hgamma : 0 < ctrl.gamma)
    (hElec : ElecIdx → (ι → ℝ) → ℝ)
    (gasViol1 gasViol2 : P → Fin H → (ι → ℝ) → ℝ)
    (st : SmilpIterate ι ElecIdx P H) (xNext : ι → ℝ)
    (halpha : ∀ e t, 0 < st.alpha e t ∧ st.alpha e t ≤ ctrl.alphaMax) :
    (∀ e t,
      0 < (smilpStepState ctrl hElec gasViol1 gasViol2 st xNext).alpha e t ∧
      (smilpStepState ctrl hElec gasViol1 gasViol2 st xNext).alpha e t ≤ ctrl.alphaMax) ∧
    (∀ i, st.cuts i ⊆ (smilpStepState ctrl hElec gasViol1 gasViol2 st xNext).cuts i) :=
  ⟨fun e t ↦ updateAlphaTwo_bounds_invariant (halpha e t).1 (halpha e t).2 hgamma,
    fun i ↦ cuts_subset_updateCutSets hElec st.cuts xNext st.iter i⟩

/-- Termination residual condition `max_i |h_i(x)| ≤ tol` expressed pointwisely over all
electrical and gas nonlinear equality constraints. -/
def IsResidualWithinTol {ι ElecIdx GasIdx : Type*}
    (hElec : ElecIdx → (ι → ℝ) → ℝ) (hGas : GasIdx → (ι → ℝ) → ℝ)
    (x : ι → ℝ) (tol : ℝ) : Prop :=
  (∀ i : ElecIdx, |hElec i x| ≤ tol) ∧ (∀ i : GasIdx, |hGas i x| ≤ tol)

lemma isResidualWithinTol_zero_iff {ι ElecIdx GasIdx : Type*}
    (hElec : ElecIdx → (ι → ℝ) → ℝ) (hGas : GasIdx → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    IsResidualWithinTol hElec hGas x 0 ↔
      (∀ i : ElecIdx, hElec i x = 0) ∧ (∀ i : GasIdx, hGas i x = 0) := by
  simp [IsResidualWithinTol, abs_nonpos_iff]

/-- Exact termination recovery for the Phase II MILP subproblem: any Phase II iterate satisfying the
linear and binary constraints together with `IsResidualWithinTol ... x 0` is feasible for
`GeneralMinlp`. -/
theorem smilp_phaseII_exact_feasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (gradGas : GasIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ) (xk : ι → ℝ)
    {x : ι → ℝ} {r : ElecIdx → ℝ}
    (hsub : IsSmilpGeneralSubproblemFeasible P gradElec gradGas history cuts xk true x r)
    (htol : IsResidualWithinTol P.hElec P.hGas x 0) :
    P.IsFeasible x := by
  have ⟨helec, hgas⟩ := (isResidualWithinTol_zero_iff P.hElec P.hGas x).mp htol
  have hbin : ∀ j ∈ P.binSet, x j = 0 ∨ x j = 1 := by simpa using hsub.bin_or_box
  exact ⟨helec, hgas, hsub.lin_le, hbin⟩

/-- Exact termination recovery for the sign-repaired Phase II MILP subproblem. -/
theorem smilpRepaired_phaseII_exact_feasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (gradGas : GasIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ) (xk : ι → ℝ)
    {x : ι → ℝ} {r : ElecIdx → ℝ}
    (hsub : IsSmilpRepairedSubproblemFeasible P gradElec gradGas history cuts xk true x r)
    (htol : IsResidualWithinTol P.hElec P.hGas x 0) :
    P.IsFeasible x := by
  have ⟨helec, hgas⟩ := (isResidualWithinTol_zero_iff P.hElec P.hGas x).mp htol
  have hbin : ∀ j ∈ P.binSet, x j = 0 ∨ x j = 1 := by simpa using hsub.bin_or_box
  exact ⟨helec, hgas, hsub.lin_le, hbin⟩

end AlgorithmSmilp

section AlgorithmSlph

/-! ### Section VI: Iterative LP-based Method with Steering (``, `(30a)`–`(30b)`) -/

/-- Control constants for the iterative LP-based steering method, adding Phase II steering penalty
`β > 0` and flip period `K_f` (default `2`) to `SmilpControl`. -/
structure SlphControl extends SmilpControl where
  /-- Steering penalty weight `β > 0`. -/
  beta : ℝ
  /-- Period `K_f` (default `2`) controlling periodic flips of steering targets `I_{mn}^t`. -/
  flipPeriod : ℕ := 2

/-- Phase II iterate state of the iterative LP-based steering method, extending `SmilpIterate`
with the Phase II counter `k_2` and binary steering targets `I_{mn}^t`. -/
structure SlphIterate (ι ElecIdx P E : Type*) (H : ℕ) extends SmilpIterate ι ElecIdx P H where
  /-- Phase II iteration counter `k_2`. -/
  iterPhase2 : ℕ
  /-- Binary steering targets `I_{mn}^t ∈ {0, 1}` for non-pipe elements. -/
  target : E → Fin H → ℝ

/-- Initialize integer steering target `I_{mn}^t ∈ {0, 1}` from Phase I non-pipe flows
(`0` if `φ ≤ 0`, `1` if `φ > 0`). -/
noncomputable def initSteeringTarget {E : Type*} {H : ℕ}
    (phi : E → Fin H → ℝ) : E → Fin H → ℝ :=
  fun e t ↦ @ite ℝ (phi e t ≤ 0) (Classical.propDecidable _) 0 1

lemma initSteeringTarget_binary {E : Type*} {H : ℕ}
    (phi : E → Fin H → ℝ) (e : E) (t : Fin H) :
    initSteeringTarget phi e t = 0 ∨ initSteeringTarget phi e t = 1 := by
  unfold initSteeringTarget
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Steering objective penalty term `∑_{mn, t} β |z_{mn}^t - I_{mn}^t|`. -/
def steeringPenalty {E : Type*} [Fintype E] {H : ℕ}
    (beta : ℝ) (z target : E → Fin H → ℝ) : ℝ :=
  ∑ e : E, ∑ t : Fin H, beta * |z e t - target e t|

lemma steeringPenalty_def {E : Type*} [Fintype E] {H : ℕ}
    (beta : ℝ) (z target : E → Fin H → ℝ) :
    steeringPenalty beta z target = ∑ e : E, ∑ t : Fin H, beta * |z e t - target e t| := rfl

/-- Full Phase II LP steering objective on `PolyDispatch` combining `smilpPolyObj` with
`steeringPenalty`. -/
def slphPolyObj {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma beta : ℝ) (alpha : P → Fin net.horizon → ℝ)
    (target : (C ⊕ R) → Fin net.horizon → ℝ)
    (xk : MoegfDispatch net) (y : PolyDispatch net numPairs)
    (rFwd rRev : L → Fin net.horizon → ℝ) : ℝ :=
  smilpPolyObj net sigma alpha xk y rFwd rRev + steeringPenalty beta y.zElem target

lemma slphPolyObj_def {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma beta : ℝ) (alpha : P → Fin net.horizon → ℝ)
    (target : (C ⊕ R) → Fin net.horizon → ℝ)
    (xk : MoegfDispatch net) (y : PolyDispatch net numPairs)
    (rFwd rRev : L → Fin net.horizon → ℝ) :
    slphPolyObj net sigma beta alpha target xk y rFwd rRev =
      smilpPolyObj net sigma alpha xk y rFwd rRev + steeringPenalty beta y.zElem target := rfl

/-- General-form Phase II LP objective adding the `ℓ₁` binary steering penalty to
`smilpGeneralObj`. -/
def slphGeneralObj {ι ElecIdx PipeIdx E : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx] [Fintype E]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι) (elemCoord : E → ι)
    (sigma beta : ℝ) (alpha : PipeIdx → ℝ) (target : E → ℝ)
    (xk x : ι → ℝ) (r : ElecIdx → ℝ) : ℝ :=
  smilpGeneralObj f0 pipeCoord sigma alpha xk x r +
    ∑ e : E, beta * |x (elemCoord e) - target e|

lemma slphGeneralObj_def {ι ElecIdx PipeIdx E : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx] [Fintype E]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι) (elemCoord : E → ι)
    (sigma beta : ℝ) (alpha : PipeIdx → ℝ) (target : E → ℝ)
    (xk x : ι → ℝ) (r : ElecIdx → ℝ) :
    slphGeneralObj f0 pipeCoord elemCoord sigma beta alpha target xk x r =
      smilpGeneralObj f0 pipeCoord sigma alpha xk x r +
        ∑ e : E, beta * |x (elemCoord e) - target e| := rfl

/-- Nonnegativity of `steeringPenalty` whenever `0 ≤ β`. -/
theorem steeringPenalty_nonneg {E : Type*} [Fintype E] {H : ℕ}
    {beta : ℝ} (hbeta : 0 ≤ beta) (z target : E → Fin H → ℝ) :
    0 ≤ steeringPenalty beta z target := by
  unfold steeringPenalty
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  exact mul_nonneg hbeta (abs_nonneg _)

/-- `smilpPolyObj ≤ slphPolyObj` whenever `0 ≤ beta`. -/
theorem smilpPolyObj_le_slphPolyObj {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) (alpha : P → Fin net.horizon → ℝ)
    (target : (C ⊕ R) → Fin net.horizon → ℝ)
    (xk : MoegfDispatch net) (y : PolyDispatch net numPairs)
    (rFwd rRev : L → Fin net.horizon → ℝ) :
    smilpPolyObj net sigma alpha xk y rFwd rRev ≤
      slphPolyObj net sigma beta alpha target xk y rFwd rRev := by
  rw [slphPolyObj_def]
  linarith [steeringPenalty_nonneg hbeta y.zElem target]

/-- Exact Phase II objective agreement at a zero-slack stationary point matching its steering
target `y.zElem = target`. -/
theorem slphPolyObj_self_zero {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (sigma beta : ℝ) (alpha : P → Fin net.horizon → ℝ) (y : PolyDispatch net numPairs) :
    slphPolyObj net sigma beta alpha y.zElem y.toMoegfDispatch y (fun _ _ ↦ 0) (fun _ _ ↦ 0) =
      polyObjective net y := by
  simp [slphPolyObj, steeringPenalty]

/-- `smilpGeneralObj ≤ slphGeneralObj` whenever `0 ≤ beta`. -/
theorem smilpGeneralObj_le_slphGeneralObj {ι ElecIdx PipeIdx E : Type*}
    [Fintype ElecIdx] [Fintype PipeIdx] [Fintype E]
    (f0 : (ι → ℝ) → ℝ) (pipeCoord : PipeIdx → ι) (elemCoord : E → ι)
    (sigma : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) (alpha : PipeIdx → ℝ) (target : E → ℝ)
    (xk x : ι → ℝ) (r : ElecIdx → ℝ) :
    smilpGeneralObj f0 pipeCoord sigma alpha xk x r ≤
      slphGeneralObj f0 pipeCoord elemCoord sigma beta alpha target xk x r := by
  rw [slphGeneralObj_def]
  have hnn : 0 ≤ ∑ e : E, beta * |x (elemCoord e) - target e| :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg hbeta (abs_nonneg _)
  linarith

/-- Exact zero-penalty characterization: for `β > 0`, `steeringPenalty beta z target = 0`
if and only if `z e t = target e t` everywhere. -/
theorem steeringPenalty_eq_zero_iff {E : Type*} [Fintype E] {H : ℕ}
    {beta : ℝ} (hbeta : 0 < beta) (z target : E → Fin H → ℝ) :
    steeringPenalty beta z target = 0 ↔ ∀ e t, z e t = target e t := by
  unfold steeringPenalty
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg hbeta.le (abs_nonneg _))]
  constructor
  · intro h e t
    have he := h e (Finset.mem_univ e)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun t' _ ↦
      mul_nonneg hbeta.le (abs_nonneg _))] at he
    have ht := he t (Finset.mem_univ t)
    rcases mul_eq_zero.mp ht with hb0 | habs0
    · exact absurd hb0 hbeta.ne'
    · exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  · intro h e _
    exact Finset.sum_eq_zero fun t _ ↦ by simp [h e t]

/-- Whenever `target e t ∈ {0, 1}` and `β > 0`, zero steering penalty guarantees binary integrality
`z e t ∈ {0, 1}` on `MoegfDispatch`. -/
theorem isNonPipeBinary_of_steeringPenalty_eq_zero
    {B L Gg Gng N P C R S : Type*} [Fintype C] [Fintype R]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    {beta : ℝ} (hbeta : 0 < beta) {x : MoegfDispatch net}
    {target : (C ⊕ R) → Fin net.horizon → ℝ}
    (htarg : ∀ e t, target e t = 0 ∨ target e t = 1)
    (hzero : steeringPenalty beta x.zElem target = 0) :
    IsNonPipeBinary net x := by
  have heq := (steeringPenalty_eq_zero_iff hbeta x.zElem target).mp hzero
  intro e t
  rw [heq e t]
  exact htarg e t

/-- `K_f`-periodic steering target flip rule `I_{mn}^t`: when `mod(k_2, K_f) = 0`, flips `0 → 1`
if `z > ε` and `1 → 0` if `z < 1 - ε`. -/
noncomputable def flipSteeringTarget {E : Type*} {H : ℕ}
    (k2 Kf : ℕ) (tol : ℝ) (z target : E → Fin H → ℝ) : E → Fin H → ℝ :=
  fun e t ↦
    if k2 % Kf = 0 then
      @ite ℝ (target e t = 0 ∧ tol < z e t) (Classical.propDecidable _) 1
        (@ite ℝ (target e t = 1 ∧ z e t < 1 - tol) (Classical.propDecidable _) 0 (target e t))
    else target e t

/-- `flipSteeringTarget` preserves `{0, 1}` integrality of the steering targets `I_{mn}^t`. -/
theorem flipSteeringTarget_binary {E : Type*} {H : ℕ}
    (k2 Kf : ℕ) (tol : ℝ) (z target : E → Fin H → ℝ)
    (htarg : ∀ e t, target e t = 0 ∨ target e t = 1) (e : E) (t : Fin H) :
    flipSteeringTarget k2 Kf tol z target e t = 0 ∨
      flipSteeringTarget k2 Kf tol z target e t = 1 := by
  unfold flipSteeringTarget
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact htarg e t
  · exact htarg e t

/-- Between flip epochs (`k_2 mod K_f ≠ 0`), `flipSteeringTarget` leaves targets invariant. -/
lemma flipSteeringTarget_eq_of_mod_ne_zero {E : Type*} {H : ℕ}
    {k2 Kf : ℕ} (hmod : k2 % Kf ≠ 0) (tol : ℝ) (z target : E → Fin H → ℝ) :
    flipSteeringTarget k2 Kf tol z target = target := by
  ext e t
  simp [flipSteeringTarget, hmod]

/-- When all variables `z_{mn}^t` already lie within `tol` of their targets `I_{mn}^t`,
`flipSteeringTarget` leaves `target` unchanged. -/
lemma flipSteeringTarget_fixed_of_near_target {E : Type*} {H : ℕ}
    (k2 Kf : ℕ) (tol : ℝ) (z target : E → Fin H → ℝ)
    (hnear : ∀ e t, (target e t = 0 → z e t ≤ tol) ∧ (target e t = 1 → 1 - tol ≤ z e t)) :
    flipSteeringTarget k2 Kf tol z target = target := by
  ext e t
  unfold flipSteeringTarget
  split_ifs with hmod h01 h10
  · exact absurd h01.2 (not_lt.mpr ((hnear e t).1 h01.1))
  · exact absurd h10.2 (not_lt.mpr ((hnear e t).2 h10.1))
  · rfl
  · rfl

/-- Phase II steering iteration step: records `xNext` at `iter + 1`, increments `iter` and
`iterPhase2`, applies `flipSteeringTarget` to the binary steering targets, and keeps Phase I
`cuts` and `alpha` fixed during Phase II. -/
noncomputable def slphStepPhase2 {ι ElecIdx P E : Type*} {H : ℕ}
    (ctrl : SlphControl)
    (zCoord : E → Fin H → ι)
    (st : SlphIterate ι ElecIdx P E H) (xNext : ι → ℝ) :
    SlphIterate ι ElecIdx P E H where
  iter := st.iter + 1
  history κ := if κ = st.iter + 1 then xNext else st.history κ
  cuts := st.cuts
  alpha := st.alpha
  iterPhase2 := st.iterPhase2 + 1
  target := flipSteeringTarget st.iterPhase2 ctrl.flipPeriod ctrl.tol
    (fun e t ↦ xNext (zCoord e t)) st.target

/-- `slphStepPhase2` preserves `{0, 1}` integrality of `target` as well as `cuts` and `alpha`
bounds. -/
theorem slphStepPhase2_target_binary {ι ElecIdx P E : Type*} {H : ℕ}
    (ctrl : SlphControl)
    (zCoord : E → Fin H → ι)
    (st : SlphIterate ι ElecIdx P E H) (xNext : ι → ℝ)
    (htarg : ∀ e t, st.target e t = 0 ∨ st.target e t = 1)
    (halpha : ∀ e t, 0 < st.alpha e t ∧ st.alpha e t ≤ ctrl.alphaMax) :
    (∀ e t,
      (slphStepPhase2 ctrl zCoord st xNext).target e t = 0 ∨
      (slphStepPhase2 ctrl zCoord st xNext).target e t = 1) ∧
    (∀ e t,
      0 < (slphStepPhase2 ctrl zCoord st xNext).alpha e t ∧
      (slphStepPhase2 ctrl zCoord st xNext).alpha e t ≤ ctrl.alphaMax) :=
  ⟨fun e t ↦ flipSteeringTarget_binary st.iterPhase2 ctrl.flipPeriod ctrl.tol
      (fun e' t' ↦ xNext (zCoord e' t')) st.target htarg e t,
    halpha⟩

/-- Termination recovery for the iterative LP-based steering method: when the Phase II LP iterate
satisfies linear constraints, `IsResidualWithinTol ... x 0`, and binary integrality on `P.binSet`,
`x` is feasible for `GeneralMinlp`. -/
theorem slph_termination_feasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx)
    (gradElec : ElecIdx → (ι → ℝ) → (ι → ℝ))
    (gradGas : GasIdx → (ι → ℝ) → (ι → ℝ))
    (history : ℕ → (ι → ℝ)) (cuts : ElecIdx → Finset ℕ) (xk : ι → ℝ)
    {x : ι → ℝ} {r : ElecIdx → ℝ}
    (hsub : IsSmilpGeneralSubproblemFeasible P gradElec gradGas history cuts xk false x r)
    (htol : IsResidualWithinTol P.hElec P.hGas x 0)
    (hbin : ∀ j ∈ P.binSet, x j = 0 ∨ x j = 1) :
    P.IsFeasible x := by
  have ⟨helec, hgas⟩ := (isResidualWithinTol_zero_iff P.hElec P.hGas x).mp htol
  exact ⟨helec, hgas, hsub.lin_le, hbin⟩

/-- End-to-end Phase II MOEGF feasibility recovery using the concrete gradients `moegfElecGrad net`
and `moegfGasGrad net`: when a Phase II LP iterate `x` achieves zero nonlinear residual and zero
steering penalty (`β > 0`) against binary targets `target`, `x` is a feasible MINLP dispatch
(`IsMoegfFeasible net x`). -/
theorem slph_moegf_termination_of_steeringPenalty_eq_zero
    {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S] [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (history : ℕ → (MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ))
    (cuts : (L × Fin net.horizon ⊕ L × Fin net.horizon) → Finset ℕ)
    (xk : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ)
    {x : MoegfDispatch net} {r : (L × Fin net.horizon ⊕ L × Fin net.horizon) → ℝ}
    {beta : ℝ} (hbeta : 0 < beta)
    {target : (C ⊕ R) → Fin net.horizon → ℝ}
    (htarg : ∀ e t, target e t = 0 ∨ target e t = 1)
    (hsub : IsSmilpRepairedSubproblemFeasible (moegfGeneralMinlp net) (moegfElecGrad net)
      (moegfGasGrad net) history cuts xk false x.toCoord r)
    (htol : IsResidualWithinTol (moegfGeneralMinlp net).hElec (moegfGeneralMinlp net).hGas
      x.toCoord 0)
    (hsteer : steeringPenalty beta x.zElem target = 0) :
    IsMoegfFeasible net x := by
  have hbin_z := isNonPipeBinary_of_steeringPenalty_eq_zero net hbeta htarg hsteer
  have ⟨helec, hgas⟩ := (isResidualWithinTol_zero_iff
    (moegfGeneralMinlp net).hElec (moegfGeneralMinlp net).hGas x.toCoord).mp htol
  refine (isMoegfFeasible_iff_generalMinlp net x).mpr ⟨helec, hgas, hsub.lin_le, ?_⟩
  rintro c ⟨e, t, rfl⟩
  exact hbin_z e t

end AlgorithmSlph

section OptimalityMetrics

/-! ### Section VII: Optimality Gap Metrics (`Ogap` and `ROgap`) -/

/-- Optimality gap `(%)`: `Ogap = (f_0(x^*) - f_0(x^{cvx})) / f_0(x^*) × 100`. -/
noncomputable def optGap {α : Type*} (f0 : α → ℝ) (xStar xCvx : α) : ℝ :=
  (f0 xStar - f0 xCvx) / f0 xStar * 100

/-- Relative optimality gap `(%)`: `ROgap = (f_0(x^\dagger) - f_0(x^*)) / f_0(x^\dagger) × 100`. -/
noncomputable def relOptGap {α : Type*} (f0 : α → ℝ) (xDagger xStar : α) : ℝ :=
  (f0 xDagger - f0 xStar) / f0 xDagger * 100

/-- When the convex relaxation lower-bounds `x^*` (`f_0(x^{cvx}) ≤ f_0(x^*)`) and `f_0(x^*) > 0`,
`optGap` is nonnegative. -/
theorem optGap_nonneg {α : Type*} (f0 : α → ℝ) {xStar xCvx : α}
    (hpos : 0 < f0 xStar) (hlb : f0 xCvx ≤ f0 xStar) :
    0 ≤ optGap f0 xStar xCvx := by
  unfold optGap
  have hdiff : 0 ≤ f0 xStar - f0 xCvx := sub_nonneg.mpr hlb
  positivity

/-- When both objectives are nonnegative with `0 < f_0(x^*)`, `optGap ≤ 100`. -/
theorem optGap_le_100 {α : Type*} (f0 : α → ℝ) {xStar xCvx : α}
    (hpos : 0 < f0 xStar) (hnn : 0 ≤ f0 xCvx) :
    optGap f0 xStar xCvx ≤ 100 := by
  unfold optGap
  have hdiv : (f0 xStar - f0 xCvx) / f0 xStar ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  linarith

/-- When `f_0(x^*) ≤ f_0(x^\dagger)` and `0 < f_0(x^\dagger)`, `relOptGap` is nonnegative. -/
theorem relOptGap_nonneg {α : Type*} (f0 : α → ℝ) {xDagger xStar : α}
    (hpos : 0 < f0 xDagger) (hle : f0 xStar ≤ f0 xDagger) :
    0 ≤ relOptGap f0 xDagger xStar := by
  unfold relOptGap
  have hdiff : 0 ≤ f0 xDagger - f0 xStar := sub_nonneg.mpr hle
  positivity

/-- Composition of `micp_relaxation_lower_bound` with `optGap_nonneg`: for any MICP-optimal
relaxation solution `xCvx` achieving a lower bound on the MICP objective and any feasible MOEGF
dispatch `xStar` with positive cost,
`0 ≤ optGap (moegfObjective net) xStar xCvx.toMoegfDispatch`. -/
theorem optGap_nonneg_of_micp_lower_bound {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (hwp : ∀ m, 0 ≤ net.wpMin m) (hΦ : ∀ e, 0 < net.weymouthPhi e)
    {xStar : MoegfDispatch net} (hx : IsMoegfFeasible net xStar)
    (hpos : 0 < moegfObjective net xStar)
    {xCvx : MicpDispatch net}
    (hopt : ∀ y : MicpDispatch net, IsMicpFeasible net y →
      moegfObjective net xCvx.toMoegfDispatch ≤ moegfObjective net y.toMoegfDispatch) :
    0 ≤ optGap (moegfObjective net) xStar xCvx.toMoegfDispatch := by
  have hbdd : BddBelow {v | ∃ y : MicpDispatch net,
      IsMicpFeasible net y ∧ v = moegfObjective net y.toMoegfDispatch} :=
    ⟨moegfObjective net xCvx.toMoegfDispatch, by
      rintro v ⟨y, hy, rfl⟩
      exact hopt y hy⟩
  obtain ⟨yStar, hy_eq, hy_feas⟩ := isMicpFeasible_of_isMoegfFeasible hwp hΦ hx
  have hle : moegfObjective net xCvx.toMoegfDispatch ≤ moegfObjective net xStar := by
    calc moegfObjective net xCvx.toMoegfDispatch
      _ ≤ sInf {v | ∃ y : MicpDispatch net,
            IsMicpFeasible net y ∧ v = moegfObjective net y.toMoegfDispatch} :=
          le_csInf ⟨moegfObjective net yStar.toMoegfDispatch, yStar, hy_feas, rfl⟩
            (by rintro v ⟨y, hy, rfl⟩; exact hopt y hy)
      _ ≤ moegfObjective net xStar := micp_relaxation_lower_bound hwp hΦ hbdd hx
  exact optGap_nonneg (moegfObjective net) hpos hle

end OptimalityMetrics

section SampleAlgorithmWitnesses

/-! ### Non-Vacuity Witnesses on `sampleNetwork` -/

/-- Default control configuration (`maxIter = 40`, `tol = 1e-6`, `σ = 100`, `γ = 1.5`,
`ᾱ = 10`). -/
def sampleSmilpControl : SmilpControl where
  maxIter := 40
  tol := 1e-6
  sigma := 100
  gamma := 1.5
  alphaMax := 10

/-- Initial iterate on `sampleNetwork` starting from `sampleDispatch.toCoord`. -/
noncomputable def sampleSmilpIterate :
    SmilpIterate
      (MoegfCoord (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 3) (Fin 1) (Fin 1) Empty (Fin 1)
        sampleNetwork.horizon)
      (Fin 1 × Fin sampleNetwork.horizon ⊕ Fin 1 × Fin sampleNetwork.horizon)
      (Fin 1) sampleNetwork.horizon where
  iter := 1
  history _ := sampleDispatch.toCoord
  cuts _ := ∅
  alpha _ _ := 1

/-- Default steering control configuration extending `sampleSmilpControl` with `β = 10` and
`K_f = 2`. -/
def sampleSlphControl : SlphControl where
  toSmilpControl := sampleSmilpControl
  beta := 10
  flipPeriod := 2

/-- Initial Phase II steering iterate on `sampleNetwork` with flow-initialized binary steering
targets `initSteeringTarget sampleDispatch.phiElem`. -/
noncomputable def sampleSlphIterate :
    SlphIterate
      (MoegfCoord (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 3) (Fin 1) (Fin 1) Empty (Fin 1)
        sampleNetwork.horizon)
      (Fin 1 × Fin sampleNetwork.horizon ⊕ Fin 1 × Fin sampleNetwork.horizon)
      (Fin 1) (Fin 1 ⊕ Empty) sampleNetwork.horizon where
  toSmilpIterate := sampleSmilpIterate
  iterPhase2 := 1
  target := initSteeringTarget sampleDispatch.phiElem

/-- Cold-start reference dispatch on `sampleNetwork` sharing the gas operating point of
`sampleDispatch` while setting bus angles and branch flows to zero (`θ = 0 ≠ 1`). -/
noncomputable def sampleColdStartDispatch : MoegfDispatch sampleNetwork :=
  { sampleDispatch with
    theta := fun _ _ ↦ 0
    pFwd := fun _ _ ↦ 0
    pRev := fun _ _ ↦ 0 }

/-- Non-stationary joint satisfiability witness on `sampleNetwork`: expanding around the distinct
cold-start reference `sampleColdStartDispatch.toCoord ≠ sampleDispatch.toCoord` with both concrete
gradients `moegfElecGrad sampleNetwork` and `moegfGasGrad sampleNetwork`, `sampleDispatch`
satisfies `IsSmilpRepairedSubproblemFeasible` with strictly positive slack `r = fun _ ↦ 1`
(alongside zero nonlinear residual `IsResidualWithinTol ... 0`). -/
theorem isSmilpRepaired_nonstationary_sampleDispatch
    (history : ℕ →
      (MoegfCoord (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 3) (Fin 1) (Fin 1) Empty (Fin 1)
        sampleNetwork.horizon → ℝ))
    (cuts : (Fin 1 × Fin sampleNetwork.horizon ⊕ Fin 1 × Fin sampleNetwork.horizon) → Finset ℕ)
    (phaseII : Bool) :
    sampleColdStartDispatch.toCoord ≠ sampleDispatch.toCoord ∧
    IsSmilpRepairedSubproblemFeasible sampleGeneralMinlp (moegfElecGrad sampleNetwork)
      (moegfGasGrad sampleNetwork) history cuts sampleColdStartDispatch.toCoord phaseII
      sampleDispatch.toCoord (fun _ ↦ 1) := by
  have hx := isMoegfFeasible_sampleDispatch
  have hx_gen := (isMoegfFeasible_iff_generalMinlp sampleNetwork sampleDispatch).mp hx
  have hgF : ∀ e, 0 ≤ sampleNetwork.gLineFwd e := fun _ ↦ by change (0 : ℝ) ≤ 2; norm_num
  have hgR : ∀ e, 0 ≤ sampleNetwork.gLineRev e := fun _ ↦ by change (0 : ℝ) ≤ 2; norm_num
  have hne : sampleColdStartDispatch.toCoord ≠ sampleDispatch.toCoord := by
    intro h
    have hhor : sampleNetwork.horizon = 2 := sampleNetwork_pipe_eval.1
    let t0 : Fin sampleNetwork.horizon := ⟨0, by rw [hhor]; norm_num⟩
    have hv := congrFun h (.theta 0 t0)
    change (0 : ℝ) = (if (0 : Fin 2) = 0 then 1 else 0) at hv
    norm_num at hv
  refine ⟨hne, hx_gen.2.2.1, ?_, ?_, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro idx
    rcases idx with ⟨e, t⟩ | ⟨e, t⟩
    · obtain rfl : e = 0 := Subsingleton.elim e 0
      rw [moegfElecGrad_taylor_inl, MoegfDispatch.ofCoord_toCoord, MoegfDispatch.ofCoord_toCoord]
      have hsub :=
        elecFwdResidual_sub_taylor sampleNetwork sampleColdStartDispatch sampleDispatch 0 t
      rw [hx.elec.pFwd_eq 0 t] at hsub
      have hg : sampleNetwork.gLineFwd 0 = 2 := rfl
      have hd0 : branchAngleDiff sampleNetwork sampleColdStartDispatch 0 t = 0 := by
        rw [branchAngleDiff_def]; simp [sampleColdStartDispatch]
      have hd1 : branchAngleDiff sampleNetwork sampleDispatch 0 t = 1 := by
        rw [branchAngleDiff_def]
        have hf : sampleNetwork.fromBus 0 = 0 := rfl
        have ht : sampleNetwork.toBus 0 = 1 := rfl
        rw [hf, ht]
        change (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) -
          (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 1
        simp
      rw [hg, hd0, hd1] at hsub
      linarith
    · obtain rfl : e = 0 := Subsingleton.elim e 0
      rw [moegfElecGrad_taylor_inr, MoegfDispatch.ofCoord_toCoord, MoegfDispatch.ofCoord_toCoord]
      have hsub :=
        elecRevResidual_sub_taylor sampleNetwork sampleColdStartDispatch sampleDispatch 0 t
      rw [hx.elec.pRev_eq 0 t] at hsub
      have hg : sampleNetwork.gLineRev 0 = 2 := rfl
      have hd0 : branchAngleDiff sampleNetwork sampleColdStartDispatch 0 t = 0 := by
        rw [branchAngleDiff_def]; simp [sampleColdStartDispatch]
      have hd1 : branchAngleDiff sampleNetwork sampleDispatch 0 t = 1 := by
        rw [branchAngleDiff_def]
        have hf : sampleNetwork.fromBus 0 = 0 := rfl
        have ht : sampleNetwork.toBus 0 = 1 := rfl
        rw [hf, ht]
        change (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) -
          (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 1
        simp
      rw [hg, hd0, hd1] at hsub
      linarith
  · intro idx κ _
    rcases idx with ⟨e, t⟩ | ⟨e, t⟩
    · rw [moegfElecGrad_taylor_inl, MoegfDispatch.ofCoord_toCoord]
      exact elecFwdTaylor_nonneg_of_feasible sampleNetwork
        (MoegfDispatch.ofCoord sampleNetwork (history κ)) sampleDispatch e t (hgF e)
        (hx.elec.pFwd_eq e t)
    · rw [moegfElecGrad_taylor_inr, MoegfDispatch.ofCoord_toCoord]
      exact elecRevTaylor_nonneg_of_feasible sampleNetwork
        (MoegfDispatch.ofCoord sampleNetwork (history κ)) sampleDispatch e t (hgR e)
        (hx.elec.pRev_eq e t)
  · intro idx
    rcases idx with ⟨e, t⟩ | ⟨e, t⟩
    · rw [moegfGasGrad_taylor_inl, MoegfDispatch.ofCoord_toCoord, MoegfDispatch.ofCoord_toCoord]
      have hres : pipeFlowResidual sampleNetwork sampleColdStartDispatch e t =
          pipeFlowResidual sampleNetwork sampleDispatch e t := by
        simp [pipeFlowResidual_def, sampleColdStartDispatch]
      rw [pipeFlowTaylor_def, hres, hx.gas.pipe_weymouth e t]
      simp [sampleColdStartDispatch]
    · rw [moegfGasGrad_taylor_inr, MoegfDispatch.ofCoord_toCoord, MoegfDispatch.ofCoord_toCoord]
      have hres : avgPressureResidual sampleNetwork sampleColdStartDispatch e t =
          avgPressureResidual sampleNetwork sampleDispatch e t := by
        simp [avgPressureResidual_def, sampleColdStartDispatch]
      rw [avgPressureTaylor_def, hres, hx.gas.pipe_avg_pressure e t]
      simp [sampleColdStartDispatch]
  · cases phaseII
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro j hj
      rcases hx_gen.2.2.2 j hj with h0 | h1
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · simp only [↓reduceIte]
      exact hx_gen.2.2.2

/-- Joint satisfiability witness on `sampleNetwork`: stationary repaired-subproblem feasibility with
concrete gradients `moegfElecGrad sampleNetwork` and `moegfGasGrad sampleNetwork`, two-constraint
`smilpStepState` invariant preservation across both `(Sum.inl, Sum.inr)` gas residuals, and
Phase II steering binary preservation under `slphStepPhase2`. -/
theorem isSmilpRepaired_sampleDispatch (phaseII : Bool) :
    IsSmilpRepairedSubproblemFeasible sampleGeneralMinlp (moegfElecGrad sampleNetwork)
      (moegfGasGrad sampleNetwork) sampleSmilpIterate.history sampleSmilpIterate.cuts
      sampleDispatch.toCoord phaseII sampleDispatch.toCoord (fun _ ↦ 0) ∧
    (∀ e t,
      0 < (smilpStepState sampleSmilpControl sampleGeneralMinlp.hElec
        (fun e' t' v ↦ sampleGeneralMinlp.hGas (Sum.inl (e', t')) v)
        (fun e' t' v ↦ sampleGeneralMinlp.hGas (Sum.inr (e', t')) v)
        sampleSmilpIterate sampleDispatch.toCoord).alpha e t ∧
      (smilpStepState sampleSmilpControl sampleGeneralMinlp.hElec
        (fun e' t' v ↦ sampleGeneralMinlp.hGas (Sum.inl (e', t')) v)
        (fun e' t' v ↦ sampleGeneralMinlp.hGas (Sum.inr (e', t')) v)
        sampleSmilpIterate sampleDispatch.toCoord).alpha e t ≤ sampleSmilpControl.alphaMax) ∧
    (∀ e t,
      (slphStepPhase2 sampleSlphControl (fun e' t' ↦ .zElem e' t')
        sampleSlphIterate sampleDispatch.toCoord).target e t = 0 ∨
      (slphStepPhase2 sampleSlphControl (fun e' t' ↦ .zElem e' t')
        sampleSlphIterate sampleDispatch.toCoord).target e t = 1) := by
  have hgF : ∀ e, 0 ≤ sampleNetwork.gLineFwd e := fun _ ↦ by
    change (0 : ℝ) ≤ 2; norm_num
  have hgR : ∀ e, 0 ≤ sampleNetwork.gLineRev e := fun _ ↦ by
    change (0 : ℝ) ≤ 2; norm_num
  have hgamma : 0 < sampleSmilpControl.gamma := by
    change (0 : ℝ) < 1.5; norm_num
  have halpha : ∀ e t, 0 < sampleSmilpIterate.alpha e t ∧
      sampleSmilpIterate.alpha e t ≤ sampleSmilpControl.alphaMax := fun _ _ ↦ by
    change (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 10; norm_num
  refine ⟨isSmilpRepaired_moegf_of_isMoegfFeasible hgF hgR
      sampleSmilpIterate.history sampleSmilpIterate.cuts isMoegfFeasible_sampleDispatch phaseII,
    (smilpStepState_alpha_bounds sampleSmilpControl hgamma sampleGeneralMinlp.hElec
      (fun e' t' v ↦ sampleGeneralMinlp.hGas (Sum.inl (e', t')) v)
      (fun e' t' v ↦ sampleGeneralMinlp.hGas (Sum.inr (e', t')) v)
      sampleSmilpIterate sampleDispatch.toCoord halpha).1, ?_⟩
  exact (slphStepPhase2_target_binary sampleSlphControl (fun e' t' ↦ .zElem e' t')
    sampleSlphIterate sampleDispatch.toCoord
    (initSteeringTarget_binary sampleDispatch.phiElem) halpha).1

end SampleAlgorithmWitnesses

end

end Papers.arxiv_2106_13240
