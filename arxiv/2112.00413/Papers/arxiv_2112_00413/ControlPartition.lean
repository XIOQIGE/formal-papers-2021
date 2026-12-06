module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.GenericReformulation

/-!
# Variable-Partition Grid, Reformulation Predicates, and Block Equivalences

Infrastructure for the Section 3.1 generic discrete optimal control reformulation `(R^\Lambda)`:
partition index grids `lam0`, reformulation objectives and feasibility/optimality predicates on
`DiscreteControlProblem`, canonical `ContinuousLinearEquiv` partition maps `partitionControlCLE`,
`SingularNLP` embeddings `toSingularNLP` and primal correspondence, and block extraction/assembly
equivalences (`extractBlockMid`, `extractBlockCtrl`, `ctrlBlockEquiv`, `zToBlocksEquiv`,
`assembleStateFromBlocks`, `assembleCtrlFromBlocks`).

## Main declarations

- **Partition grid & reformulation predicates**: `lam0`, `lam0_lt_succ`, `lam0_last`,
  `lam_le_horizon`, `lam0_monotone_le`, `lam0_le_horizon`, `DiscreteControlProblem.xLambdaOrInit`,
  `DiscreteControlProblem.mayerAtLambda`, `DiscreteControlProblem.IsLambdaBlockFeasible`,
  `DiscreteControlProblem.IsLambdaReformFeasible`, `DiscreteControlProblem.lambdaReformObj`,
  `DiscreteControlProblem.IsLambdaReformF`, `DiscreteControlProblem.IsLambdaReformFD`,
  `DiscreteControlProblem.IsLambdaReformOpt`, `DiscreteControlProblem.IsLambdaReformFWD`.
- **Canonical partition equivalences & `SingularNLP` embedding**: `lamFin`, `lamFinset`,
  `stateIndexEquiv`, `partitionControlCLE`, `DiscreteControlProblem.toNLPEquiv`,
  `DiscreteControlProblem.toSingularNLP`, `toSingularNLP_isF_iff`, `toSingularNLP_isFD_iff`,
  `toSingularNLP_isOpt_iff`, `toSingularNLP_isFWD_iff`.
- **Block extraction & assembly**: `extractBlockMid`, `extractBlockCtrl`, `ctrlBlockForNat`,
  `ctrlBlockEquiv`, `midStateBlockEquiv`, `zToBlocksEquiv`, `assembleStateFromBlocks`,
  `assembleCtrlFromBlocks`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 3.1 (,
  lines 834–854): `lam0`, `xLambdaOrInit`, `mayerAtLambda`, `IsLambdaBlockFeasible`,
  `IsLambdaReformFeasible`, `lambdaReformObj`, `IsLambdaReformF`, `IsLambdaReformFD`,
  `IsLambdaReformOpt`, `IsLambdaReformFWD`, `stateIndexEquiv`, `partitionControlCLE`,
  `toSingularNLP`, `toSingularNLP_isF_iff`–`toSingularNLP_isFWD_iff`, `extractBlockMid`,
  `extractBlockCtrl`, `ctrlBlockEquiv`, `zToBlocksEquiv`, `assembleStateFromBlocks`,
  `assembleCtrlFromBlocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00413

open Set
open scoped BigOperators ENNReal

/-! ### 1. Partition Index Grid `λ₀ = 0 < λ₁ < ... < λ_r = N` -/

section LambdaGrid

/-- Extended partition index sequence `λ₀ = 0`, `λ_{i+1} = lam ⟨i, hi⟩` for `i < r`. -/
@[expose] def lam0 (r : ℕ) (lam : Fin r → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if h : i < r then lam ⟨i, h⟩ else 0

theorem lam0_def (r : ℕ) (lam : Fin r → ℕ) :
    lam0 r lam = fun k ↦ match k with
      | 0 => 0
      | i + 1 => if h : i < r then lam ⟨i, h⟩ else 0 := rfl

@[simp, grind =] theorem lam0_zero (r : ℕ) (lam : Fin r → ℕ) : lam0 r lam 0 = 0 := rfl

@[simp, grind =] theorem lam0_succ_of_lt {r : ℕ} (lam : Fin r → ℕ) {i : ℕ} (hi : i < r) :
    lam0 r lam (i + 1) = lam ⟨i, hi⟩ := dite_eq_left hi

theorem lam0_succ_of_ge {r : ℕ} (lam : Fin r → ℕ) {i : ℕ} (hi : r ≤ i) :
    lam0 r lam (i + 1) = 0 := dite_eq_right (Nat.not_lt_of_ge hi)

/-- Strict adjacent increase `λ_i < λ_{i+1}` for all `i : Fin r`. -/
theorem lam0_lt_succ {r : ℕ} {lam : Fin r → ℕ} (hlam_mono : StrictMono lam)
    (hlam_pos : ∀ i, 1 ≤ lam i) (i : Fin r) : lam0 r lam i.1 < lam0 r lam (i.1 + 1) := by
  rw [lam0_succ_of_lt lam i.2]
  by_cases hi0 : i.1 = 0
  · have h0 : lam0 r lam i.1 = 0 := by rw [hi0, lam0_zero]
    rw [h0]; exact Nat.lt_of_lt_of_le (hlam_pos i) le_rfl
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hs : lam0 r lam i.1 = lam ⟨j, by omega⟩ := by rw [hj, lam0_succ_of_lt lam (by omega)]
    rw [hs]; exact hlam_mono (by simp [Fin.lt_def, hj])

/-- Last partition index `λ_r = N`. -/
theorem lam0_last {r N : ℕ} (hr : 0 < r) {lam : Fin r → ℕ}
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) : lam0 r lam r = N := by
  have h : lam0 r lam r = lam0 r lam ((r - 1) + 1) := by rw [Nat.sub_add_cancel hr]
  rw [h, lam0_succ_of_lt lam (Nat.sub_lt hr zero_lt_one)]
  exact hlam_last

/-- Upper bound `lam i ≤ N` for all `i : Fin r`. -/
theorem lam_le_horizon {r N : ℕ} (hr : 0 < r) {lam : Fin r → ℕ} (hlam_mono : StrictMono lam)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) (i : Fin r) : lam i ≤ N :=
  (hlam_mono.monotone (by simp only [Fin.le_def]; omega :
    i ≤ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)).trans_eq hlam_last

/-- Monotonicity of `lam0` on `{0, ..., r}`. -/
theorem lam0_monotone_le {r : ℕ} {lam : Fin r → ℕ} (hlam_mono : StrictMono lam)
    (hlam_pos : ∀ i, 1 ≤ lam i) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) :
    lam0 r lam a ≤ lam0 r lam b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hj : j < r := by omega
      exact (ih (by omega) hj.le).trans (lam0_lt_succ hlam_mono hlam_pos ⟨j, hj⟩).le

/-- Upper bound `lam0 r lam a ≤ N` for `a ≤ r`. -/
theorem lam0_le_horizon {r N : ℕ} (hr : 0 < r) {lam : Fin r → ℕ} (hlam_mono : StrictMono lam)
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    {a : ℕ} (ha : a ≤ r) : lam0 r lam a ≤ N :=
  (lam0_monotone_le hlam_mono hlam_pos ha le_rfl).trans_eq (lam0_last hr hlam_last)

end LambdaGrid

/-! ### 2. Reformulation `(R^\Lambda)` Predicates on `DiscreteControlProblem` -/

namespace DiscreteControlProblem

section ReformulationDefs

variable {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
  (P : DiscreteControlProblem n m N Ω d dN) {r : ℕ}

/-- Partition boundary state map `x_{λ_0} = P.x₀`, `x_{λ_{i+1}} = xLambda ⟨i, hi⟩`. -/
@[expose] def xLambdaOrInit (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => P.x₀
  | i + 1 => if h : i < r then xLambda ⟨i, h⟩ else 0

theorem xLambdaOrInit_def (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.xLambdaOrInit xLambda = fun k ↦ match k with
      | 0 => P.x₀
      | i + 1 => if h : i < r then xLambda ⟨i, h⟩ else 0 := rfl

@[simp, grind =] theorem xLambdaOrInit_zero (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.xLambdaOrInit xLambda 0 = P.x₀ := rfl

@[simp, grind =] theorem xLambdaOrInit_succ_of_lt
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : i < r) :
    P.xLambdaOrInit xLambda (i + 1) = xLambda ⟨i, hi⟩ := dite_eq_left hi

theorem xLambdaOrInit_succ_of_ge
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : r ≤ i) :
    P.xLambdaOrInit xLambda (i + 1) = 0 := dite_eq_right (Nat.not_lt_of_ge hi)

/-- Mayer cost evaluated at `xLambda : Fin r → ℝⁿ` using `Ω ⊆ range lam`. -/
@[expose] noncomputable def mayerAtLambda (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.mayer (fun k ↦ xLambda (Classical.choose (hΩ k.1 k.2)))

theorem mayerAtLambda_def (lam : Fin r → ℕ) (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    P.mayerAtLambda lam hΩ =
      fun xLambda ↦ P.mayer (fun k ↦ xLambda (Classical.choose (hΩ k.1 k.2))) := rfl

/-- When `P.stateAt xVec (lam i) = xLambda i` for all `i`, `P.mayerAtLambda` agrees with `P.mayer`
along `P.stateAt xVec`. -/
theorem mayerAtLambda_eq_mayer_stateAt {lam : Fin r → ℕ}
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    {xVec : Fin N → EuclideanSpace ℝ (Fin n)} {xLambda : Fin r → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin r, P.stateAt xVec (lam i) = xLambda i) :
    P.mayerAtLambda lam hΩ xLambda = P.mayer (fun k ↦ P.stateAt xVec k.1) := by
  change P.mayer _ = _; congr 1; funext k
  rw [← hx (Classical.choose (hΩ k.1 k.2)), Classical.choose_spec (hΩ k.1 k.2)]

/-- When `lam` is `StrictMono`, `P.mayerAtLambda` depends only on the values at the canonical
unique indices witnessing `Ω ⊆ range lam`. -/
theorem mayerAtLambda_eq_of_strictMono {lam : Fin r → ℕ} (hlam : StrictMono lam)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    (idx : ↥(Ω : Set ℕ) → Fin r) (hidx : ∀ k, lam (idx k) = k.1)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.mayerAtLambda lam hΩ xLambda = P.mayer (fun k ↦ xLambda (idx k)) := by
  change P.mayer _ = _; congr 1; funext k
  rw [hlam.injective ((Classical.choose_spec (hΩ k.1 k.2)).trans (hidx k).symm)]

/-- Feasibility of all `r` independent block subproblems `S(λ_i, x_{λ_i}, λ_{i+1}, x_{λ_{i+1}})`. -/
@[expose] def IsLambdaBlockFeasible (r : ℕ) (lam : Fin r → ℕ)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin r, ∃ xMid uBlock,
    P.IsSubproblemFeasible (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
      (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) xMid uBlock

theorem isLambdaBlockFeasible_def (r : ℕ) (lam : Fin r → ℕ)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.IsLambdaBlockFeasible r lam xLambda = (∀ i : Fin r, ∃ xMid uBlock,
      P.IsSubproblemFeasible (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) xMid uBlock) := rfl

@[simp, grind =] theorem isLambdaBlockFeasible_iff (r : ℕ) (lam : Fin r → ℕ)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.IsLambdaBlockFeasible r lam xLambda ↔ ∀ i : Fin r, ∃ xMid uBlock,
      P.IsSubproblemFeasible (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) xMid uBlock := Iff.rfl

/-- Feasibility of `xLambda : Fin r → ℝⁿ` for `(R^\Lambda)`. -/
@[expose] def IsLambdaReformFeasible (hr : 0 < r) (lam : Fin r → ℕ)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsLambdaBlockFeasible r lam xLambda ∧
    ∀ q : Fin dN, P.termCon (xLambda ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0

theorem isLambdaReformFeasible_def (hr : 0 < r) (lam : Fin r → ℕ)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.IsLambdaReformFeasible hr lam xLambda = (P.IsLambdaBlockFeasible r lam xLambda ∧
      ∀ q : Fin dN, P.termCon (xLambda ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0) := rfl

@[simp, grind =] theorem isLambdaReformFeasible_iff (hr : 0 < r) (lam : Fin r → ℕ)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.IsLambdaReformFeasible hr lam xLambda ↔ P.IsLambdaBlockFeasible r lam xLambda ∧
      ∀ q : Fin dN, P.termCon (xLambda ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0 := Iff.rfl

/-- Objective of `(R^\Lambda)` in `EReal`, guarded against `⊤ + ⊥` by branching on block
feasibility and `⊥` block values before coercing finite block lower bounds. -/
@[expose] noncomputable def lambdaReformObj (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) : EReal := by
  classical
  exact if ¬ P.IsLambdaBlockFeasible r lam xLambda then ⊤
    else if ∃ i : Fin r,
        P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
          (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) = ⊥
    then ⊥
    else ((P.mayerAtLambda lam hΩ xLambda + ∑ i : Fin r,
      (P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1))).toReal : ℝ) : EReal)

/-- When `IsLambdaBlockFeasible` fails, `lambdaReformObj` evaluates to `⊤`. -/
theorem lambdaReformObj_eq_top_of_not_blockFeasible {lam : Fin r → ℕ}
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) {xLambda : Fin r → EuclideanSpace ℝ (Fin n)}
    (h : ¬ P.IsLambdaBlockFeasible r lam xLambda) : P.lambdaReformObj lam hΩ xLambda = ⊤ := by
  classical
  change (if ¬ P.IsLambdaBlockFeasible r lam xLambda then ⊤ else _) = ⊤
  rw [ite_eq_left_iff]; exact fun hc ↦ absurd h hc

/-- When all blocks are feasible and at least one has lower bound `⊥`, `lambdaReformObj = ⊥`. -/
theorem lambdaReformObj_eq_bot_of_exists_bot {lam : Fin r → ℕ}
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) {xLambda : Fin r → EuclideanSpace ℝ (Fin n)}
    (hfeas : P.IsLambdaBlockFeasible r lam xLambda)
    (hbot : ∃ i : Fin r, P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
      (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) = ⊥) :
    P.lambdaReformObj lam hΩ xLambda = ⊥ := by
  classical
  change (if ¬ P.IsLambdaBlockFeasible r lam xLambda then ⊤
    else if ∃ i : Fin r, _ = ⊥ then ⊥ else _) = ⊥
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hfeas h, ite_eq_left_iff.mpr fun hc ↦ absurd hbot hc]

/-- When all blocks are feasible and finite below, `lambdaReformObj` is the coerced finite sum. -/
theorem lambdaReformObj_eq_coe_of_finite {lam : Fin r → ℕ}
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) {xLambda : Fin r → EuclideanSpace ℝ (Fin n)}
    (hfeas : P.IsLambdaBlockFeasible r lam xLambda)
    (hfin : ∀ i : Fin r, P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
      (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) ≠ ⊥) :
    P.lambdaReformObj lam hΩ xLambda = ((P.mayerAtLambda lam hΩ xLambda + ∑ i : Fin r,
      (P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1)
        (P.xLambdaOrInit xLambda (i.1 + 1))).toReal : ℝ) : EReal) := by
  classical
  change (if ¬ P.IsLambdaBlockFeasible r lam xLambda then ⊤
    else if ∃ i : Fin r, _ = ⊥ then ⊥ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hfeas h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_exists.mpr hfin)]

/-- Feasibility (`F`) of `(R^\Lambda)`. -/
@[expose] def IsLambdaReformF (hr : 0 < r) (lam : Fin r → ℕ) : Prop :=
  ∃ xLambda : Fin r → EuclideanSpace ℝ (Fin n), P.IsLambdaReformFeasible hr lam xLambda

theorem isLambdaReformF_def (hr : 0 < r) (lam : Fin r → ℕ) :
    P.IsLambdaReformF hr lam =
      ∃ xLambda : Fin r → EuclideanSpace ℝ (Fin n), P.IsLambdaReformFeasible hr lam xLambda := rfl

@[simp, grind =] theorem isLambdaReformF_iff (hr : 0 < r) (lam : Fin r → ℕ) :
    P.IsLambdaReformF hr lam ↔
      ∃ xLambda : Fin r → EuclideanSpace ℝ (Fin n), P.IsLambdaReformFeasible hr lam xLambda :=
  Iff.rfl

/-- Feasible-definedness (`FD`) of `(R^\Lambda)`. -/
@[expose] def IsLambdaReformFD (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) : Prop :=
  P.IsLambdaReformF hr lam ∧ Optimization.IsRealBddBelow
    (P.lambdaReformObj lam hΩ '' {xLambda | P.IsLambdaReformFeasible hr lam xLambda})

theorem isLambdaReformFD_def (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    P.IsLambdaReformFD hr lam hΩ = (P.IsLambdaReformF hr lam ∧ Optimization.IsRealBddBelow
      (P.lambdaReformObj lam hΩ '' {xLambda | P.IsLambdaReformFeasible hr lam xLambda})) := rfl

@[simp, grind =] theorem isLambdaReformFD_iff (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    P.IsLambdaReformFD hr lam hΩ ↔ P.IsLambdaReformF hr lam ∧ Optimization.IsRealBddBelow
      (P.lambdaReformObj lam hΩ '' {xLambda | P.IsLambdaReformFeasible hr lam xLambda}) :=
  Iff.rfl

/-- Global optimality of `xLambda` for `(R^\Lambda)`. -/
@[expose] def IsLambdaReformOpt (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsLambdaReformFeasible hr lam xLambda ∧ ⊥ < P.lambdaReformObj lam hΩ xLambda ∧
    ∀ xLambda', P.IsLambdaReformFeasible hr lam xLambda' →
      P.lambdaReformObj lam hΩ xLambda ≤ P.lambdaReformObj lam hΩ xLambda'

theorem isLambdaReformOpt_def (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.IsLambdaReformOpt hr lam hΩ xLambda =
      (P.IsLambdaReformFeasible hr lam xLambda ∧ ⊥ < P.lambdaReformObj lam hΩ xLambda ∧
        ∀ xLambda', P.IsLambdaReformFeasible hr lam xLambda' →
          P.lambdaReformObj lam hΩ xLambda ≤ P.lambdaReformObj lam hΩ xLambda') := rfl

@[simp, grind =] theorem isLambdaReformOpt_iff (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) (xLambda : Fin r → EuclideanSpace ℝ (Fin n)) :
    P.IsLambdaReformOpt hr lam hΩ xLambda ↔
      P.IsLambdaReformFeasible hr lam xLambda ∧ ⊥ < P.lambdaReformObj lam hΩ xLambda ∧
        ∀ xLambda', P.IsLambdaReformFeasible hr lam xLambda' →
          P.lambdaReformObj lam hΩ xLambda ≤ P.lambdaReformObj lam hΩ xLambda' := Iff.rfl

/-- Feasible-well-definedness (`FWD`) of `(R^\Lambda)`. -/
@[expose] def IsLambdaReformFWD (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) : Prop :=
  P.IsLambdaReformFD hr lam hΩ ∧ ∃ xLambda, P.IsLambdaReformFeasible hr lam xLambda ∧
    ∀ xLambda', P.IsLambdaReformFeasible hr lam xLambda' →
      P.lambdaReformObj lam hΩ xLambda ≤ P.lambdaReformObj lam hΩ xLambda'

theorem isLambdaReformFWD_def (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    P.IsLambdaReformFWD hr lam hΩ = (P.IsLambdaReformFD hr lam hΩ ∧
      ∃ xLambda, P.IsLambdaReformFeasible hr lam xLambda ∧
        ∀ xLambda', P.IsLambdaReformFeasible hr lam xLambda' →
          P.lambdaReformObj lam hΩ xLambda ≤ P.lambdaReformObj lam hΩ xLambda') := rfl

@[simp, grind =] theorem isLambdaReformFWD_iff (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    P.IsLambdaReformFWD hr lam hΩ ↔ P.IsLambdaReformFD hr lam hΩ ∧
      ∃ xLambda, P.IsLambdaReformFeasible hr lam xLambda ∧
        ∀ xLambda', P.IsLambdaReformFeasible hr lam xLambda' →
          P.lambdaReformObj lam hΩ xLambda ≤ P.lambdaReformObj lam hΩ xLambda' := Iff.rfl

/-- `(R^\Lambda)` is `FWD` iff it admits an optimal solution `xLambda`. -/
theorem isLambdaReformFWD_iff_exists_isLambdaReformOpt (hr : 0 < r) (lam : Fin r → ℕ)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    P.IsLambdaReformFWD hr lam hΩ ↔ ∃ xLambda, P.IsLambdaReformOpt hr lam hΩ xLambda := by
  constructor
  · rintro ⟨⟨_, hbdd⟩, xLambda, hx, hmin⟩
    exact ⟨xLambda, hx, bot_lt_iff_ne_bot.mpr (hbdd.mem_ne_bot ⟨xLambda, hx, rfl⟩), hmin⟩
  · rintro ⟨xLambda, hx, hbot, hmin⟩
    refine ⟨⟨⟨xLambda, hx⟩, (P.lambdaReformObj lam hΩ xLambda).toReal, ?_⟩, xLambda, hx, hmin⟩
    rintro _ ⟨xLambda', hx', rfl⟩; exact (EReal.coe_toReal_le hbot.ne').trans (hmin xLambda' hx')

end ReformulationDefs

end DiscreteControlProblem

/-! ### 3. Partition `ContinuousLinearEquiv`s and Index Splitting -/

section PartitionCLEs

/-- Embedding of partition indices `Fin r` into `Fin N` via `i ↦ ⟨lam i - 1, _⟩`. -/
@[expose] def lamFin {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ) (hlam_mono : StrictMono lam)
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (i : Fin r) : Fin N :=
  ⟨lam i - 1, by have := hlam_pos i; have := lam_le_horizon hr hlam_mono hlam_last i; omega⟩

@[simp, grind =] theorem lamFin_val {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) (i : Fin r) :
    (lamFin hr lam hlam_mono hlam_pos hlam_last i).1 = lam i - 1 := rfl

/-- Strict monotonicity of `lamFin`. -/
theorem lamFin_strictMono {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    StrictMono (lamFin hr lam hlam_mono hlam_pos hlam_last) := fun i j hij ↦ by
  have := hlam_pos i; have := hlam_mono hij; simp only [lamFin_val, Fin.lt_def]; omega

/-- Partition cardinality bound `r ≤ N`. -/
theorem lam_card_le_horizon {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) : r ≤ N := by
  simpa using Fintype.card_le_of_injective _
    (lamFin_strictMono hr lam hlam_mono hlam_pos hlam_last).injective

/-- Finset of selected state indices `{lam i - 1 | i : Fin r} ⊆ Fin N`. -/
@[expose] def lamFinset {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ) (hlam_mono : StrictMono lam)
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    Finset (Fin N) := Finset.univ.image (lamFin hr lam hlam_mono hlam_pos hlam_last)

theorem lamFinset_def {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ) (hlam_mono : StrictMono lam)
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    lamFinset hr lam hlam_mono hlam_pos hlam_last =
      Finset.univ.image (lamFin hr lam hlam_mono hlam_pos hlam_last) := rfl

/-- Cardinality of `(lamFinset ...)ᶜ` is `N - r`. -/
theorem lamFinset_compl_card {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    (lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ.card = N - r := by
  have _ := hrN
  have hc : (lamFinset hr lam hlam_mono hlam_pos hlam_last).card = r := by
    rw [lamFinset_def, Finset.card_image_of_injective _
      (lamFin_strictMono hr lam hlam_mono hlam_pos hlam_last).injective, Finset.card_fin]
  rw [Finset.card_compl, Fintype.card_fin, hc]

/-- Equivalence splitting `Fin N` into the `r` indices `lam i - 1` and their `N - r`
complementary indices ordered via `Finset.orderIsoOfFin`. -/
@[expose] noncomputable def stateIndexEquiv (r N : ℕ) (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    Fin r ⊕ Fin (N - r) ≃ Fin N where
  toFun
    | .inl i => lamFin hr lam hlam_mono hlam_pos hlam_last i
    | .inr j => ((lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ.orderIsoOfFin
        (lamFinset_compl_card hr hrN lam hlam_mono hlam_pos hlam_last) j).1
  invFun k := by
    classical
    exact if hk : k ∈ lamFinset hr lam hlam_mono hlam_pos hlam_last then
        .inl (Classical.choose (Finset.mem_image.mp hk))
      else .inr (((lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ.orderIsoOfFin
        (lamFinset_compl_card hr hrN lam hlam_mono hlam_pos hlam_last)).symm
          ⟨k, Finset.mem_compl.mpr hk⟩)
  left_inv x := by
    classical
    cases x with
    | inl i =>
      have hk : lamFin hr lam hlam_mono hlam_pos hlam_last i ∈
          lamFinset hr lam hlam_mono hlam_pos hlam_last :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      dsimp only; rw [dite_eq_left hk]; congr 1
      exact (lamFin_strictMono hr lam hlam_mono hlam_pos hlam_last).injective
        (Classical.choose_spec (Finset.mem_image.mp hk)).2
    | inr j =>
      set iso := (lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ.orderIsoOfFin
        (lamFinset_compl_card hr hrN lam hlam_mono hlam_pos hlam_last)
      dsimp only; rw [dite_eq_right (Finset.mem_compl.mp (iso j).2)]; congr 1
      exact iso.symm_apply_apply j
  right_inv k := by
    classical
    dsimp only; by_cases hk : k ∈ lamFinset hr lam hlam_mono hlam_pos hlam_last
    · rw [dite_eq_left hk]; exact (Classical.choose_spec (Finset.mem_image.mp hk)).2
    · rw [dite_eq_right hk]; exact congrArg Subtype.val
        (((lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ.orderIsoOfFin _).apply_symm_apply
          ⟨k, Finset.mem_compl.mpr hk⟩)

@[simp] theorem stateIndexEquiv_apply_inl {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) (i : Fin r) :
    stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last (.inl i) =
      lamFin hr lam hlam_mono hlam_pos hlam_last i := rfl

@[simp] theorem stateIndexEquiv_symm_lam {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) (i : Fin r) :
    (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last).symm
        ⟨lam i - 1, by
          have := hlam_pos i; have := lam_le_horizon hr hlam_mono hlam_last i; omega⟩ =
      .inl i :=
  (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last).symm_apply_apply (.inl i)

/-- Continuous linear equivalence partitioning `(Fin N → ℝⁿ) × (Fin N → ℝᵐ)` into the singular
boundary-state block `EuclideanSpace ℝ (Fin (r * n))` and the smooth interior-state and control
block `EuclideanSpace ℝ (Fin ((N - r) * n + N * m))`. -/
@[expose] noncomputable def partitionControlCLE (N n m r : ℕ) (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    ((Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m))) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (r * n)) × EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) :=
  let e := stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last
  let inv : EuclideanSpace ℝ (Fin (r * n)) × EuclideanSpace ℝ (Fin ((N - r) * n + N * m)) →
      (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m)) := fun yz ↦
    (fun k ↦ match e.symm k with
      | .inl i => (finFunEuclideanCLE r n).symm yz.1 i
      | .inr j => (finFunEuclideanCLE (N - r) n).symm
          (splitEuclideanCLE ((N - r) * n) (N * m) yz.2).1 j,
     (finFunEuclideanCLE N m).symm (splitEuclideanCLE ((N - r) * n) (N * m) yz.2).2)
  { toFun := fun xu ↦
      (finFunEuclideanCLE r n (fun i ↦ xu.1 (e (.inl i))),
       (splitEuclideanCLE ((N - r) * n) (N * m)).symm
         (finFunEuclideanCLE (N - r) n (fun j ↦ xu.1 (e (.inr j))),
          finFunEuclideanCLE N m xu.2))
    invFun := inv
    left_inv := fun ⟨xVec, uVec⟩ ↦ by
      ext k i
      · dsimp only [inv]; cases h : e.symm k with
        | inl a => simp only [ContinuousLinearEquiv.symm_apply_apply]
                   exact congrArg (fun p ↦ xVec p i) ((congrArg e h).symm.trans
                     (e.apply_symm_apply k))
        | inr b => simp only [ContinuousLinearEquiv.apply_symm_apply,
                     ContinuousLinearEquiv.symm_apply_apply]
                   exact congrArg (fun p ↦ xVec p i) ((congrArg e h).symm.trans
                     (e.apply_symm_apply k))
      · simp [inv]
    right_inv := fun ⟨y, z⟩ ↦ by
      ext p
      · dsimp only [inv]; simp
      · dsimp only [inv]; simp
    map_add' := fun x y ↦ by
      apply Prod.ext
      · rw [Prod.fst_add]
        exact (finFunEuclideanCLE r n).map_add _ _
      · have h1 : (fun j ↦ (x + y).1 (e (.inr j))) =
            (fun j ↦ x.1 (e (.inr j))) + (fun j ↦ y.1 (e (.inr j))) := rfl
        rw [Prod.snd_add, h1, map_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, map_add]
    map_smul' := fun c x ↦ by
      apply Prod.ext
      · change (finFunEuclideanCLE r n) (fun i ↦ (c • x).1 (e (.inl i))) =
          c • (finFunEuclideanCLE r n) (fun i ↦ x.1 (e (.inl i)))
        exact (finFunEuclideanCLE r n).map_smul c (fun i ↦ x.1 (e (.inl i)))
      · have h1 : (fun j ↦ (c • x).1 (e (.inr j))) = c • (fun j ↦ x.1 (e (.inr j))) := rfl
        have h2 : (c • x).2 = c • x.2 := rfl
        change (splitEuclideanCLE ((N - r) * n) (N * m)).symm
            (finFunEuclideanCLE (N - r) n (fun j ↦ (c • x).1 (e (.inr j))),
              finFunEuclideanCLE N m (c • x).2) =
          c • (splitEuclideanCLE ((N - r) * n) (N * m)).symm
            (finFunEuclideanCLE (N - r) n (fun j ↦ x.1 (e (.inr j))),
              finFunEuclideanCLE N m x.2)
        rw [h1, h2, map_smul, map_smul, ← Prod.smul_mk, map_smul]
    continuous_toFun := by fun_prop
    continuous_invFun := by
      refine Continuous.prodMk (continuous_pi fun k ↦ ?_) (by fun_prop)
      cases e.symm k <;> fun_prop }

@[simp] theorem partitionControlCLE_apply_fst_symm {N n m r : ℕ} (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (uVec : Fin N → EuclideanSpace ℝ (Fin m))
    (i : Fin r) :
    (finFunEuclideanCLE r n).symm
        ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last (xVec, uVec)).1) i =
      xVec ⟨lam i - 1, by
        have := hlam_pos i; have := lam_le_horizon hr hlam_mono hlam_last i; omega⟩ := by
  change (finFunEuclideanCLE r n).symm (finFunEuclideanCLE r n (fun j ↦ xVec _)) i = _
  rw [ContinuousLinearEquiv.symm_apply_apply]; rfl

@[simp] theorem partitionControlCLE_symm_fst_at_lam {N n m r : ℕ} (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (y : EuclideanSpace ℝ (Fin (r * n))) (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m)))
    (i : Fin r) :
    ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)).1
        ⟨lam i - 1, by
          have := hlam_pos i; have := lam_le_horizon hr hlam_mono hlam_last i; omega⟩ =
      (finFunEuclideanCLE r n).symm y i := by
  change (match (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last).symm _ with
    | .inl i' => (finFunEuclideanCLE r n).symm y i' | .inr j' => _) = _
  rw [stateIndexEquiv_symm_lam]

end PartitionCLEs

/-! ### 4. Embedding `DiscreteControlProblem` into `SingularNLP` -/

namespace DiscreteControlProblem

section ToSingularNLP

variable {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
  (P : DiscreteControlProblem n m N Ω d dN)

/-- Equivalence transferring `DiscreteControlProblem` pairs `(xVec, uVec)` to
`EuclideanSpace ℝ (Fin (r * n + ((N - r) * n + N * m)))`. -/
@[expose] noncomputable def toNLPEquiv (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m)) ≃
      EuclideanSpace ℝ (Fin (r * n + ((N - r) * n + N * m))) :=
  (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).toEquiv.trans
    (splitEuclideanEquiv (r * n) ((N - r) * n + N * m)).symm

theorem toNLPEquiv_def (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last =
      (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).toEquiv.trans
        (splitEuclideanEquiv (r * n) ((N - r) * n + N * m)).symm := rfl

@[simp] theorem toNLPEquiv_symm_apply (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (w : EuclideanSpace ℝ (Fin (r * n + ((N - r) * n + N * m)))) :
    (toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w =
      (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
        (splitEuclideanCLE (r * n) ((N - r) * n + N * m) w) := rfl

/-- Embedding of `DiscreteControlProblem` into `SingularNLP`, encoding each dynamic equality
`x_{k+1} - f_k(x_k, u_k) = 0` via `v ≤ 0` and `-v ≤ 0`, plus `pathCon` and `termCon`. -/
@[expose] noncomputable def toSingularNLP (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    SingularNLP (r * n + ((N - r) * n + N * m)) (2 * (N * n) + (∑ k : Fin N, d k.1) + dN) where
  obj w :=
    let xu := (toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w
    P.obj xu.1 xu.2
  con w :=
    let xu := (toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w
    let dynVec : EuclideanSpace ℝ (Fin (N * n)) := finFunEuclideanCLE N n
      (fun k : Fin N ↦ P.stateAt xu.1 (k.1 + 1) - P.dynamics k.1 (P.stateAt xu.1 k.1) (xu.2 k))
    let dynCon : EuclideanSpace ℝ (Fin (2 * (N * n))) := finFunEuclideanCLE 2 (N * n)
      (fun b : Fin 2 ↦ if b = 0 then dynVec else -dynVec)
    let pathVec : EuclideanSpace ℝ (Fin (∑ k : Fin N, d k.1)) := WithLp.toLp 2
      (fun idx ↦ let ⟨k, q⟩ := finSigmaFinEquiv.symm idx
        P.pathCon k.1 (P.stateAt xu.1 k.1) (xu.2 k) q)
    (splitEuclideanCLE (2 * (N * n) + ∑ k : Fin N, d k.1) dN).symm
      ((splitEuclideanCLE (2 * (N * n)) (∑ k : Fin N, d k.1)).symm (dynCon, pathVec),
        P.termCon (P.stateAt xu.1 N))

theorem toSingularNLP_obj (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (w : EuclideanSpace ℝ (Fin (r * n + ((N - r) * n + N * m)))) :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).obj w =
      let xu := (toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w
      P.obj xu.1 xu.2 := rfl

/-- Componentwise constraint equivalence between `P.toSingularNLP` and `P.IsFeasible`. -/
theorem toSingularNLP_con_le_iff (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (w : EuclideanSpace ℝ (Fin (r * n + ((N - r) * n + N * m)))) :
    (∀ idx : Fin (2 * (N * n) + (∑ k : Fin N, d k.1) + dN),
        (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).con w idx ≤ 0) ↔
      let xu := (toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w
      P.IsFeasible xu.1 xu.2 := by
  dsimp only [toSingularNLP]
  set xu := (toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w
  rw [P.isFeasible_iff]
  constructor
  · intro h; refine ⟨fun k ↦ ?_, fun k q ↦ ?_, fun q ↦ ?_⟩
    · ext j
      have h0 := h (Fin.castAdd dN (Fin.castAdd (∑ k : Fin N, d k.1)
        (finProdFinEquiv (0, finProdFinEquiv (k, j)))))
      have h1 := h (Fin.castAdd dN (Fin.castAdd (∑ k : Fin N, d k.1)
        (finProdFinEquiv (1, finProdFinEquiv (k, j)))))
      rw [splitEuclideanCLE_symm_apply_castAdd, splitEuclideanCLE_symm_apply_castAdd,
        finFunEuclideanCLE_apply_finProdFinEquiv] at h0 h1
      simp only [↓reduceIte, finFunEuclideanCLE_apply_finProdFinEquiv, PiLp.sub_apply] at h0
      simp only [Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, PiLp.neg_apply,
        finFunEuclideanCLE_apply_finProdFinEquiv, PiLp.sub_apply] at h1
      linarith
    · have hp := h (Fin.castAdd dN (Fin.natAdd (2 * (N * n)) (finSigmaFinEquiv ⟨k, q⟩)))
      rw [splitEuclideanCLE_symm_apply_castAdd, splitEuclideanCLE_symm_apply_natAdd] at hp
      exact le_trans (le_of_eq (congrArg (fun p : (k : Fin N) × Fin (d k.1) ↦
        (P.pathCon p.1 (P.stateAt xu.1 p.1) (xu.2 p.1)).ofLp p.2)
          ((finSigmaFinEquiv (n := fun k : Fin N ↦ d k.1)).symm_apply_apply ⟨k, q⟩)).symm) hp
    · have ht := h (Fin.natAdd (2 * (N * n) + ∑ k : Fin N, d k.1) q)
      rwa [splitEuclideanCLE_symm_apply_natAdd] at ht
  · rintro ⟨hdyn, hpath, hterm⟩ idx
    obtain ⟨s1, rfl⟩ := finSumFinEquiv.surjective idx
    cases s1 with
    | inl idx1 =>
      rw [finSumFinEquiv_apply_left, splitEuclideanCLE_symm_apply_castAdd]
      obtain ⟨s2, rfl⟩ := finSumFinEquiv.surjective idx1
      cases s2 with
      | inl idxDyn =>
        rw [finSumFinEquiv_apply_left, splitEuclideanCLE_symm_apply_castAdd]
        obtain ⟨⟨b, p⟩, rfl⟩ := finProdFinEquiv.surjective idxDyn
        rw [finFunEuclideanCLE_apply_finProdFinEquiv]
        obtain ⟨kj, hkj⟩ := finProdFinEquiv.surjective p
        have hdk : (P.stateAt xu.1 (kj.1.1 + 1) - P.dynamics kj.1.1 (P.stateAt xu.1 kj.1.1)
            (xu.2 kj.1)) kj.2 = 0 := by rw [hdyn kj.1, sub_self]; rfl
        rw [← hkj]
        fin_cases b <;> dsimp only <;> split_ifs with hb
        · rw [finFunEuclideanCLE_apply_finProdFinEquiv, hdk]
        · exact absurd rfl hb
        · exact absurd hb (by decide)
        · rw [PiLp.neg_apply, finFunEuclideanCLE_apply_finProdFinEquiv, hdk, neg_zero]
      | inr idxPath =>
        rw [finSumFinEquiv_apply_right, splitEuclideanCLE_symm_apply_natAdd]
        simpa using hpath (finSigmaFinEquiv.symm idxPath).1 (finSigmaFinEquiv.symm idxPath).2
    | inr idxTerm =>
      rw [finSumFinEquiv_apply_right, splitEuclideanCLE_symm_apply_natAdd]
      exact hterm idxTerm

end ToSingularNLP

end DiscreteControlProblem

section PrimalNLPCorrespondence

variable {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
  (P : DiscreteControlProblem n m N Ω d dN)
  {r : ℕ} (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
  (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
  (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)

/-- Exact feasibility equivalence between `(P)` and `P.toSingularNLP`. -/
theorem toSingularNLP_isF_iff :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsF ↔
      ∃ xVec uVec, P.IsFeasible xVec uVec := by
  rw [SingularNLP.isF_iff_exists]; constructor
  · rintro ⟨w, hw⟩; rw [P.toSingularNLP_con_le_iff] at hw; exact ⟨_, _, hw⟩
  · rintro ⟨xVec, uVec, hfeas⟩
    refine ⟨DiscreteControlProblem.toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last
      (xVec, uVec), ?_⟩
    rw [P.toSingularNLP_con_le_iff, Equiv.symm_apply_apply]; exact hfeas

/-- Feasible-definedness (`FD`) equivalence between `(P)` and `P.toSingularNLP`. -/
theorem toSingularNLP_isFD_iff :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsFD ↔ P.IsFD := by
  rw [SingularNLP.isFD_iff_bddBelow, P.isFD_iff,
    toSingularNLP_isF_iff P hr hrN lam hlam_mono hlam_pos hlam_last]
  refine and_congr_right fun _ ↦ ?_
  have himg : (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).obj ''
      (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).feasibleSetEps 0 =
      (fun p : (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m)) ↦
        P.obj p.1 p.2) '' {p | P.IsFeasible p.1 p.2} := by
    ext v; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [SingularNLP.mem_feasibleSetEps_zero_iff, P.toSingularNLP_con_le_iff] at hw
      exact ⟨_, hw, (P.toSingularNLP_obj r hr hrN lam hlam_mono hlam_pos hlam_last w).symm⟩
    · rintro ⟨⟨xVec, uVec⟩, hfeas, rfl⟩
      refine ⟨DiscreteControlProblem.toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last
        (xVec, uVec), ?_, ?_⟩
      · rw [SingularNLP.mem_feasibleSetEps_zero_iff, P.toSingularNLP_con_le_iff,
          Equiv.symm_apply_apply]; exact hfeas
      · rw [P.toSingularNLP_obj, Equiv.symm_apply_apply]
  rw [himg]

/-- Optimality equivalence between `(P)` and `P.toSingularNLP`. -/
theorem toSingularNLP_isOpt_iff
    (w : EuclideanSpace ℝ (Fin (r * n + ((N - r) * n + N * m)))) :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsOpt w ↔
      let xu := (DiscreteControlProblem.toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last).symm w
      P.IsOptimal xu.1 xu.2 := by
  rw [SingularNLP.isOpt_iff_forall, P.isOptimal_iff, P.toSingularNLP_con_le_iff,
    P.toSingularNLP_obj]
  refine and_congr_right fun _ ↦ ⟨fun h x' u' hfeas' ↦ ?_, fun h w' hw' ↦ ?_⟩
  · have hw' : ∀ idx, (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).con
        (DiscreteControlProblem.toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last (x', u'))
        idx ≤ 0 := by rw [P.toSingularNLP_con_le_iff, Equiv.symm_apply_apply]; exact hfeas'
    have hle := h _ hw'; rwa [P.toSingularNLP_obj, Equiv.symm_apply_apply] at hle
  · rw [P.toSingularNLP_con_le_iff] at hw'; rw [P.toSingularNLP_obj]; exact h _ _ hw'

/-- Feasible-well-definedness (`FWD`) equivalence between `(P)` and `P.toSingularNLP`. -/
theorem toSingularNLP_isFWD_iff :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsFWD ↔ P.IsFWD := by
  rw [SingularNLP.isFWD_iff_exists_isOpt, P.isFWD_iff_exists_isOptimal]; constructor
  · rintro ⟨w, hw⟩; rw [toSingularNLP_isOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last] at hw
    exact ⟨_, _, hw⟩
  · rintro ⟨xVec, uVec, hopt⟩
    refine ⟨DiscreteControlProblem.toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last
      (xVec, uVec), ?_⟩
    rw [toSingularNLP_isOpt_iff, Equiv.symm_apply_apply]; exact hopt

end PrimalNLPCorrespondence

/-! ### 5. Block Extraction, Index Bijections, and State/Control Assembly -/

section BlockExtractionAndEquivs

/-- Extract interior states `Fin (λ_{i+1} - λ_i - 1) → ℝⁿ` for block `i` from `xVec`. -/
@[expose] def extractBlockMid {n N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin r)
    (t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1)) : EuclideanSpace ℝ (Fin n) :=
  xVec ⟨lam0 r lam i.1 + t.1, by
    have := t.2; have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
    omega⟩

theorem extractBlockMid_def {n N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    extractBlockMid hr lam hlam_mono hlam_pos hlam_last xVec i = fun t ↦
      xVec ⟨lam0 r lam i.1 + t.1, by
        have := t.2
        have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
        omega⟩ := rfl

@[simp, grind =] theorem extractBlockMid_apply {n N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin r)
    (t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1)) :
    extractBlockMid hr lam hlam_mono hlam_pos hlam_last xVec i t =
      xVec ⟨lam0 r lam i.1 + t.1, by
        have := t.2
        have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
        omega⟩ := rfl

/-- Extract controls `Fin (λ_{i+1} - λ_i) → ℝᵐ` for block `i` from `uVec`. -/
@[expose] def extractBlockCtrl {m N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin r)
    (t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1)) : EuclideanSpace ℝ (Fin m) :=
  uVec ⟨lam0 r lam i.1 + t.1, by
    have := t.2; have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
    omega⟩

theorem extractBlockCtrl_def {m N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin r) :
    extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last uVec i = fun t ↦
      uVec ⟨lam0 r lam i.1 + t.1, by
        have := t.2
        have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
        omega⟩ := rfl

@[simp, grind =] theorem extractBlockCtrl_apply {m N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin r)
    (t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1)) :
    extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last uVec i t =
      uVec ⟨lam0 r lam i.1 + t.1, by
        have := t.2
        have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
        omega⟩ := rfl

/-- Partition block index and local offset associated to global step `k : Fin N`. -/
@[expose] def ctrlBlockForNat {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) (k : Fin N) :
    (i : Fin r) × Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) :=
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ lam0 r lam i.1 ≤ k.1)
  have hS : S.Nonempty := ⟨⟨0, hr⟩, by simp [S]⟩
  let i : Fin r := S.max' hS
  have hi_le : lam0 r lam i.1 ≤ k.1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hk_lt : k.1 < lam0 r lam (i.1 + 1) := by
    by_cases hlast : i.1 + 1 = r
    · rw [hlast, lam0_last hr hlam_last]; exact k.2
    · have hnot : (⟨i.1 + 1, by omega⟩ : Fin r) ∉ S := fun hm ↦
        absurd (Finset.le_max' S ⟨i.1 + 1, by omega⟩ hm) (by simp only [Fin.le_def]; omega)
      rw [Finset.mem_filter] at hnot; push Not at hnot; exact hnot (Finset.mem_univ _)
  ⟨i, ⟨k.1 - lam0 r lam i.1, by omega⟩⟩

theorem ctrlBlockForNat_bounds {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) (k : Fin N) :
    lam0 r lam (ctrlBlockForNat hr lam hlam_last k).1.1 ≤ k.1 ∧
    k.1 < lam0 r lam ((ctrlBlockForNat hr lam hlam_last k).1.1 + 1) := by
  dsimp only [ctrlBlockForNat]
  set S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ lam0 r lam i.1 ≤ k.1)
  have hS : S.Nonempty := ⟨⟨0, hr⟩, by simp [S]⟩
  refine ⟨(Finset.mem_filter.mp (S.max'_mem hS)).2, ?_⟩
  by_cases hlast : (S.max' hS).1 + 1 = r
  · rw [hlast, lam0_last hr hlam_last]; exact k.2
  · have hnot : (⟨(S.max' hS).1 + 1, by omega⟩ : Fin r) ∉ S := fun hm ↦
      absurd (Finset.le_max' S ⟨(S.max' hS).1 + 1, by omega⟩ hm) (by simp only [Fin.le_def]; omega)
    rw [Finset.mem_filter] at hnot; push Not at hnot; exact hnot (Finset.mem_univ _)

/-- Equivalence between block-local step pairs `⟨i, t⟩` and global step indices `Fin N`. -/
@[expose] def ctrlBlockEquiv {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    (i : Fin r) × Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) ≃ Fin N where
  toFun p := ⟨lam0 r lam p.1.1 + p.2.1, by
    have := p.2.2
    have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : p.1.1 + 1 ≤ r); omega⟩
  invFun := ctrlBlockForNat hr lam hlam_last
  left_inv p := by
    rcases p with ⟨i, t⟩
    have hval : lam0 r lam i.1 + t.1 < N := by
      have := t.2; have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
      omega
    let k : Fin N := ⟨lam0 r lam i.1 + t.1, hval⟩
    set S := Finset.univ.filter (fun j : Fin r ↦ lam0 r lam j.1 ≤ k.1)
    have hS : S.Nonempty := ⟨⟨0, hr⟩, by simp [S]⟩
    have hmax_le : S.max' hS ≤ i := by
      by_contra hgt; push Not at hgt
      have hmem := (Finset.mem_filter.mp (S.max'_mem hS)).2
      have hmono := lam0_monotone_le hlam_mono hlam_pos
        (by simp only [Fin.lt_def] at hgt; omega : i.1 + 1 ≤ (S.max' hS).1) (S.max' hS).2.le
      have := t.2; have hk_eq : k.1 = lam0 r lam i.1 + t.1 := rfl; omega
    have hi_eq : S.max' hS = i := le_antisymm hmax_le
      (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [k]⟩))
    have hq1 : (ctrlBlockForNat hr lam hlam_last k).1 = i := hi_eq
    have hq2 : (ctrlBlockForNat hr lam hlam_last k).2.1 = t.1 := by
      change k.1 - lam0 r lam (S.max' hS).1 = t.1; rw [hi_eq]; simp [k]
    cases hq : ctrlBlockForNat hr lam hlam_last k with
    | mk qi qt =>
      rw [hq] at hq1 hq2; dsimp only at hq1 hq2; subst hq1; congr 1; exact Fin.ext hq2
  right_inv k := by
    ext
    have hb := ctrlBlockForNat_bounds hr lam hlam_last k
    change lam0 r lam (ctrlBlockForNat hr lam hlam_last k).1.1 +
      (k.1 - lam0 r lam (ctrlBlockForNat hr lam hlam_last k).1.1) = k.1
    omega

@[simp, grind =] theorem ctrlBlockEquiv_apply_val {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (p : (i : Fin r) × Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1)) :
    (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last p).1 = lam0 r lam p.1.1 + p.2.1 := rfl

/-- Injection from block interior-state pairs `⟨i, t⟩` into the complement of `lamFinset`. -/
@[expose] def midToCompl {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (p : (i : Fin r) × Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1)) :
    ↥(lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ :=
  ⟨⟨lam0 r lam p.1.1 + p.2.1, by
    have := p.2.2
    have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : p.1.1 + 1 ≤ r)
    omega⟩, by
    rw [Finset.mem_compl, lamFinset_def, Finset.mem_image]; rintro ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj; dsimp only [lamFin] at hval
    have hj_pos := hlam_pos j
    have hp_lt : p.2.1 < lam p.1 - lam0 r lam p.1.1 - 1 := by
      have hp' := p.2.2
      exact lt_of_lt_of_eq hp' (by rw [lam0_succ_of_lt lam p.1.2, Fin.eta])
    rcases lt_trichotomy j p.1 with hlt | rfl | hgt
    · have hle := lam0_monotone_le hlam_mono hlam_pos
        (by simp only [Fin.lt_def] at hlt; omega : j.1 + 1 ≤ p.1.1) p.1.2.le
      rw [lam0_succ_of_lt lam j.2] at hle
      change lam j ≤ lam0 r lam p.1.1 at hle
      omega
    · omega
    · have hle : lam p.1 ≤ lam j := hlam_mono.monotone (le_of_lt hgt)
      omega⟩

/-- `midToCompl` is a bijection onto the complement of `lamFinset`. -/
theorem midToCompl_bijective {r N : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    Function.Bijective (midToCompl hr lam hlam_mono hlam_pos hlam_last) := by
  constructor
  · intro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
    have hctrl : ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last
        ⟨i₁, ⟨t₁.1, by have := t₁.2; omega⟩⟩ =
        ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last
        ⟨i₂, ⟨t₂.1, by have := t₂.2; omega⟩⟩ :=
      Fin.ext (congrArg (fun x ↦ x.1.1) heq)
    have hfst : i₁ = i₂ := congrArg Sigma.fst
      ((ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).injective hctrl)
    subst hfst
    have hval : lam0 r lam i₁.1 + t₁.1 = lam0 r lam i₁.1 + t₂.1 := congrArg Fin.val hctrl
    congr 1; exact Fin.ext (by omega)
  · rintro ⟨k, hk⟩
    set p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
    have hp_val : lam0 r lam p.1.1 + p.2.1 = k.1 :=
      congrArg Fin.val ((ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).apply_symm_apply k)
    have hnot_last : p.2.1 < lam0 r lam (p.1.1 + 1) - lam0 r lam p.1.1 - 1 := by
      by_contra hge; have := p.2.2
      have hEq : k = lamFin hr lam hlam_mono hlam_pos hlam_last p.1 := by
        ext; dsimp only [lamFin]; rw [← hp_val, ← lam0_succ_of_lt lam p.1.2]; omega
      rw [Finset.mem_compl, lamFinset_def, Finset.mem_image] at hk
      exact hk ⟨p.1, Finset.mem_univ _, hEq.symm⟩
    exact ⟨⟨p.1, ⟨p.2.1, hnot_last⟩⟩, by ext; exact hp_val⟩

/-- Bijection between block interior state pairs `⟨i, t⟩` and complementary indices
`Fin (N - r)`. -/
@[expose] noncomputable def midStateBlockEquiv {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    (i : Fin r) × Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) ≃ Fin (N - r) :=
  (Equiv.ofBijective _ (midToCompl_bijective hr lam hlam_mono hlam_pos hlam_last)).trans
    ((lamFinset hr lam hlam_mono hlam_pos hlam_last)ᶜ.orderIsoOfFin
      (lamFinset_compl_card hr hrN lam hlam_mono hlam_pos hlam_last)).symm.toEquiv

theorem stateIndexEquiv_midStateBlockEquiv_val {r N : ℕ} (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (i : Fin r) (t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1)) :
    (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last
      (.inr (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩))).1 =
      lam0 r lam i.1 + t.1 := by
  dsimp only [stateIndexEquiv, midStateBlockEquiv, Equiv.coe_fn_mk, Equiv.trans_apply,
    RelIso.coe_fn_toEquiv]
  rw [OrderIso.apply_symm_apply]; rfl

/-- Equivalence decomposing the smooth vector `z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))`
into block interior-state and control pairs `(xMid i, uBlock i)`. -/
@[expose] noncomputable def zToBlocksEquiv {n m r N : ℕ} (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N) :
    EuclideanSpace ℝ (Fin ((N - r) * n + N * m)) ≃
      (∀ i : Fin r,
        (Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) → EuclideanSpace ℝ (Fin n)) ×
        (Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) → EuclideanSpace ℝ (Fin m))) where
  toFun z i :=
    (fun t ↦ (finFunEuclideanCLE (N - r) n).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).1
        (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩),
     fun t ↦ (finFunEuclideanCLE N m).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).2
        (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩))
  invFun blocks :=
    let emid := midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last
    let ectrl := ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last
    (splitEuclideanCLE ((N - r) * n) (N * m)).symm
      (finFunEuclideanCLE (N - r) n (fun j ↦ (blocks (emid.symm j).1).1 (emid.symm j).2),
       finFunEuclideanCLE N m (fun k ↦ (blocks (ectrl.symm k).1).2 (ectrl.symm k).2))
  left_inv z := by
    dsimp only
    have hx : (fun j ↦ (finFunEuclideanCLE (N - r) n).symm
        (splitEuclideanCLE ((N - r) * n) (N * m) z).1
        (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last
          ((midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last).symm j))) =
        (finFunEuclideanCLE (N - r) n).symm
          (splitEuclideanCLE ((N - r) * n) (N * m) z).1 := by funext j; simp
    have hu : (fun k ↦ (finFunEuclideanCLE N m).symm
        (splitEuclideanCLE ((N - r) * n) (N * m) z).2
        (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last
          ((ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k))) =
        (finFunEuclideanCLE N m).symm
          (splitEuclideanCLE ((N - r) * n) (N * m) z).2 := by funext k; simp
    rw [show (fun j ↦ (finFunEuclideanCLE (N - r) n).symm
        (splitEuclideanCLE ((N - r) * n) (N * m) z).1
        (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last
          ((midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last).symm j))) =
        (finFunEuclideanCLE (N - r) n).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).1 from hx,
      show (fun k ↦ (finFunEuclideanCLE N m).symm
        (splitEuclideanCLE ((N - r) * n) (N * m) z).2
        (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last
          ((ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k))) =
        (finFunEuclideanCLE N m).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).2 from hu]
    simp
  right_inv blocks := by
    funext i; apply Prod.ext <;> funext t
    · dsimp only
      simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (fun p ↦ (blocks p.1).1 p.2)
        ((midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last).symm_apply_apply ⟨i, t⟩)
    · dsimp only
      simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (fun p ↦ (blocks p.1).2 p.2)
        ((ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm_apply_apply ⟨i, t⟩)

@[simp] theorem zToBlocksEquiv_apply {n m r N : ℕ} (hr : 0 < r) (hrN : r ≤ N)
    (lam : Fin r → ℕ) (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) (i : Fin r) :
    zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last z i =
      (fun t ↦ (finFunEuclideanCLE (N - r) n).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).1
          (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩),
       fun t ↦ (finFunEuclideanCLE N m).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).2
          (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩)) := rfl

/-- Assemble a full state sequence `Fin N → ℝⁿ` from boundary values `xLambda : Fin r → ℝⁿ` and
interior block sequences `xMid`. -/
@[expose] def assembleStateFromBlocks {n N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n))
    (xMid : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n)) (k : Fin N) : EuclideanSpace ℝ (Fin n) :=
  let p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
  if h : p.2.1 < lam0 r lam (p.1.1 + 1) - lam0 r lam p.1.1 - 1 then xMid p.1 ⟨p.2.1, h⟩
  else xLambda p.1

theorem assembleStateFromBlocks_def {n N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n))
    (xMid : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n)) :
    assembleStateFromBlocks hr lam hlam_mono hlam_pos hlam_last xLambda xMid = fun k ↦
      let p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
      if h : p.2.1 < lam0 r lam (p.1.1 + 1) - lam0 r lam p.1.1 - 1 then xMid p.1 ⟨p.2.1, h⟩
      else xLambda p.1 := rfl

theorem assembleStateFromBlocks_apply {n N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n))
    (xMid : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n)) (k : Fin N) :
    assembleStateFromBlocks hr lam hlam_mono hlam_pos hlam_last xLambda xMid k =
      let p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
      if h : p.2.1 < lam0 r lam (p.1.1 + 1) - lam0 r lam p.1.1 - 1 then xMid p.1 ⟨p.2.1, h⟩
      else xLambda p.1 := rfl

/-- Assemble a full control sequence `Fin N → ℝᵐ` from block controls `uBlock`. -/
@[expose] def assembleCtrlFromBlocks {m N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (uBlock : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) →
      EuclideanSpace ℝ (Fin m)) (k : Fin N) : EuclideanSpace ℝ (Fin m) :=
  let p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
  uBlock p.1 p.2

theorem assembleCtrlFromBlocks_def {m N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (uBlock : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) →
      EuclideanSpace ℝ (Fin m)) :
    assembleCtrlFromBlocks hr lam hlam_mono hlam_pos hlam_last uBlock = fun k ↦
      let p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
      uBlock p.1 p.2 := rfl

@[simp, grind =] theorem assembleCtrlFromBlocks_apply {m N r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (uBlock : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) →
      EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    assembleCtrlFromBlocks hr lam hlam_mono hlam_pos hlam_last uBlock k =
      let p := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).symm k
      uBlock p.1 p.2 := rfl

end BlockExtractionAndEquivs

end Papers.arxiv_2112_00413
