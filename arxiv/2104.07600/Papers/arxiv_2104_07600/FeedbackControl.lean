module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Butler, Ciyuan Zhang, Ian Walter,
   Nishant Nair, Raphael Stern, Philip E. Paré, "The Effect of Population Flow on Epidemic
   Spread: Analysis and Control", arXiv:2104.07600 (v1), https://arxiv.org/abs/2104.07600.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_07600.SubthresholdStability

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section IV: Proportional Flow Feedback Control

Formalization of Section IV of Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael
Stern, and Philip E. Paré, *"The Effect of Population Flow on Epidemic Spread: Analysis and
Control"* (`arXiv:2104.07600v1`), under standard Lean axioms.

## Main declarations

- **Feedback penalty & flow scaling**: `feedbackPenalty` (with simplex range, sensitivity and
  infection antitonicity, and strict high/low sensitivity comparisons), `controlledFlowMatrix`,
  `outflowRate_controlledFlowMatrix`, `controlledFlowMatrix_eq_controlledOutflow_mul_routingWeight`,
  `controlledFlowSeq`, `isFlowBalanced_controlledFlow`, `routingWeight_controlledFlowMatrix`,
  `controlledProbSeq`, `nonInfectedTravelProb_controlledFlow`, `feedbackSeirStep`,
  `controlledSeirTraj`, `feedbackSeirTraj`, `feedbackPenaltySeq`, and
  `feedbackSeirTraj_eq_controlledSeirTraj`.
- **Well-definedness & simplex invariance under control**: `proposition1_controlled_of_step_bounds`,
  `proposition1_controlled_eq_outflowRate`, `proposition1_feedback_eq_outflowRate`,
  `proposition1_controlled_static_bound`, and `proposition1_feedback_static_bound`.
- **Counterexamples, partial unscaled sufficiency, closed-loop convergence & non-vacuity**:
  `counterexample_proposition1_unbalanced_flow`, `counterexample_proposition1_unscaled_px`,
  `proposition1_unscaled_px_of_bounds`, `theorem1_feedback_equilibrium_convergence`, and
  `exists_feedbackControlled_subthreshold_network`.

## Source correspondence (`arXiv2021.tex`, `arXiv:2104.07600v1`, §IV)

- `\eqref{eq:control}` (line 930), `\eqref{eq:theta}` (line 938), lines 960–984: `feedbackPenalty`,
  `controlledFlowMatrix`, `outflowRate_controlledFlowMatrix`,
  `controlledFlowMatrix_eq_controlledOutflow_mul_routingWeight`, `controlledFlowSeq`,
  `controlledProbSeq`, `nonInfectedTravelProb_controlledFlow`,
  `nonInfectedTravelProb_controlledFlow_weighted_sum`, `feedbackSeirStep`, `controlledSeirTraj`,
  `feedbackSeirTraj`, `feedbackPenaltySeq`
- `` (lines 951–972): `isFlowBalanced_controlledFlow`,
  `proposition1_controlled_of_step_bounds`, `proposition1_controlled_eq_outflowRate`,
  `proposition1_feedback_eq_outflowRate`, `proposition1_controlled_static_bound`,
  `proposition1_feedback_static_bound`, `proposition1_unscaled_px_of_bounds`,
  `counterexample_proposition1_unbalanced_flow`, `counterexample_proposition1_unscaled_px`
- Closed-loop healthy equilibrium convergence & joint non-vacuity:
  `theorem1_feedback_equilibrium_convergence`, `exists_feedbackControlled_subthreshold_network`

## Formalization Notes

In ``, the statement omits `` (`IsFlowBalanced F`) and uses
literal `` (`counterexample_proposition1_unbalanced_flow`); moreover,
scaling `F` without proportionally scaling `p_i^{x,k}` (`\tilde{p}_i^{x,k} = \theta^k p_i^{x,k}`)
violates simplex invariance (`counterexample_proposition1_unscaled_px`) unless
`p_i^{x,k} \leq \theta^k \gamma_i^k` and `h(\delta_i^k + p_i^{x,k}) \leq 1` hold
(`proposition1_unscaled_px_of_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_2104_07600

section FeedbackControllerAndFlowScaling

variable {n : ℕ}

/-- Feedback flow restriction penalty `θ(z) = 1 - (x̄)^(1 / η)` driven by mean network infection. -/
noncomputable def feedbackPenalty (η : ℝ) (z : PopulationProportions n) : ℝ :=
  1 - (meanInfected z) ^ (1 / η)
lemma feedbackPenalty_def (η : ℝ) :
    (feedbackPenalty (n := n) η) = fun z ↦ 1 - (meanInfected z) ^ (1 / η) := rfl
@[simp, grind =] theorem feedbackPenalty_apply (η : ℝ) (z : PopulationProportions n) :
    feedbackPenalty η z = 1 - (meanInfected z) ^ (1 / η) := rfl

/-- When all nodal infected coordinates lie in `[0, 1]`, their mean lies in `[0, 1]`. -/
theorem meanInfected_mem_Icc {z : PopulationProportions n} (hz : ∀ i, z.x i ∈ Set.Icc 0 1) :
    meanInfected z ∈ Set.Icc 0 1 := by
  rw [meanInfected_apply]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hz i).1) hn'.le,
      (div_le_one hn').mpr (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        (hz i).2)⟩

/-- For `η > 0` and nodal infected values in `[0, 1]`, `feedbackPenalty η z ∈ [0, 1]`. -/
theorem feedbackPenalty_mem_Icc {η : ℝ} {z : PopulationProportions n} (hη : 0 < η)
    (hz : ∀ i, z.x i ∈ Set.Icc 0 1) : feedbackPenalty η z ∈ Set.Icc 0 1 :=
  have hm := meanInfected_mem_Icc hz
  ⟨sub_nonneg.mpr (Real.rpow_le_one hm.1 hm.2 (div_nonneg zero_le_one hη.le)),
    sub_le_self 1 (Real.rpow_nonneg hm.1 (1 / η))⟩

/-- On any simplex state, `feedbackPenalty η z ∈ [0, 1]` whenever `η > 0`. -/
theorem feedbackPenalty_mem_Icc_of_simplex {η : ℝ} {z : PopulationProportions n} (hη : 0 < η)
    (hz : IsSimplexState z) : feedbackPenalty η z ∈ Set.Icc 0 1 :=
  feedbackPenalty_mem_Icc hη fun i ↦ ((isSimplexState_iff z).mp hz i).2.2.1

/-- Zero network infection imposes no flow restriction (`θ = 1`). -/
theorem feedbackPenalty_eq_one_of_zero {η : ℝ} {z : PopulationProportions n} (hη : 0 < η)
    (hx : ∀ i, z.x i = 0) : feedbackPenalty η z = 1 := by
  simp [feedbackPenalty_apply, meanInfected_apply, hx, inv_ne_zero hη.ne']

/-- Complete infection (`x i = 1` across `n > 0` nodes) halts travel completely (`θ = 0`). -/
theorem feedbackPenalty_eq_zero_of_one {z : PopulationProportions n} (hn : 0 < n)
    (hx : ∀ i, z.x i = 1) (η : ℝ) : feedbackPenalty η z = 0 := by
  simp [feedbackPenalty_apply, meanInfected_apply, hx, Nat.cast_ne_zero.mpr hn.ne']

/-- Higher mean infection produces a stronger restriction (smaller `feedbackPenalty`). -/
theorem feedbackPenalty_antitone_meanInfected {η : ℝ} {z₁ z₂ : PopulationProportions n}
    (hη : 0 < η) (h1 : 0 ≤ meanInfected z₁) (hle : meanInfected z₁ ≤ meanInfected z₂) :
    feedbackPenalty η z₂ ≤ feedbackPenalty η z₁ := by
  simpa only [feedbackPenalty_apply] using
    sub_le_sub_left (Real.rpow_le_rpow h1 hle (div_nonneg zero_le_one hη.le)) 1

/-- Larger sensitivity `η` produces a stronger flow restriction (`feedbackPenalty η₂ z ≤ ...`). -/
theorem feedbackPenalty_antitone_sensitivity {η₁ η₂ : ℝ} {z : PopulationProportions n}
    (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) (hz : ∀ i, z.x i ∈ Set.Icc 0 1) :
    feedbackPenalty η₂ z ≤ feedbackPenalty η₁ z := by
  have hm := meanInfected_mem_Icc hz; have hη₂ := lt_of_lt_of_le hη₁ hle
  rw [feedbackPenalty_apply, feedbackPenalty_apply]; rcases eq_or_lt_of_le hm.1 with hm0 | hm_pos
  · rw [← hm0, Real.zero_rpow (one_div_ne_zero hη₂.ne'), Real.zero_rpow (one_div_ne_zero hη₁.ne')]
  · exact sub_le_sub_left
      (Real.rpow_le_rpow_of_exponent_ge hm_pos hm.2 (one_div_le_one_div_of_le hη₁ hle)) 1

/-- High sensitivity (`η > 1`) gives strictly stronger restriction than linear (`1 - x̄`). -/
theorem feedbackPenalty_lt_linear_of_one_lt {η : ℝ} {z : PopulationProportions n}
    (hη : 1 < η) (hm : meanInfected z ∈ Set.Ioo 0 1) :
    feedbackPenalty η z < 1 - meanInfected z := by
  have := Real.rpow_lt_rpow_of_exponent_gt hm.1 hm.2
    ((div_lt_one (zero_lt_one.trans hη)).mpr hη)
  rw [Real.rpow_one] at this; rw [feedbackPenalty_apply]; linarith

/-- Low sensitivity (`0 < η < 1`) gives strictly weaker restriction than linear (`1 - x̄`). -/
theorem linear_lt_feedbackPenalty_of_lt_one {η : ℝ} {z : PopulationProportions n}
    (hη : η ∈ Set.Ioo 0 1) (hm : meanInfected z ∈ Set.Ioo 0 1) :
    1 - meanInfected z < feedbackPenalty η z := by
  have := Real.rpow_lt_rpow_of_exponent_gt hm.1 hm.2 ((one_lt_div hη.1).mpr hη.2)
  rw [Real.rpow_one] at this; rw [feedbackPenalty_apply]; linarith

/-- Proportionally scaled flow matrix `θ • F`. -/
def controlledFlowMatrix (θ : ℝ) (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  θ • F
lemma controlledFlowMatrix_def (θ : ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    controlledFlowMatrix θ F = θ • F := rfl
@[simp, grind =] theorem controlledFlowMatrix_apply (θ : ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : controlledFlowMatrix θ F i j = θ * F i j := rfl

/-- Zero-diagonal flows remain zero-diagonal under proportional scaling. -/
theorem controlledFlowMatrix_diag_eq_zero {θ : ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, F i i = 0) (i : Fin n) : controlledFlowMatrix θ F i i = 0 := by simp [hdiag i]

/-- Nonnegative flows remain nonnegative under nonnegative scaling `0 ≤ θ`. -/
theorem controlledFlowMatrix_nonneg {θ : ℝ} {F : Matrix (Fin n) (Fin n) ℝ} (hθ : 0 ≤ θ)
    (hF : ∀ i j, 0 ≤ F i j) (i j : Fin n) : 0 ≤ controlledFlowMatrix θ F i j :=
  mul_nonneg hθ (hF i j)

/-- Controlled nodal outflow rate equals `θ * outflowRate N F i`. -/
theorem outflowRate_controlledFlowMatrix (θ : ℝ) (N : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : outflowRate N (controlledFlowMatrix θ F) i = θ * outflowRate N F i := by
  simp [outflowRate_apply, ← Finset.mul_sum, mul_div_assoc]

/-- Entry recovery of `controlledFlowMatrix θ F i j` from controlled outflow rate and routing
weight. -/
theorem controlledFlowMatrix_eq_controlledOutflow_mul_routingWeight {θ : ℝ} {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} (hN : N j ≠ 0) (hF : ∀ l, 0 ≤ F l j)
    (hdiag : F j j = 0) : controlledFlowMatrix θ F i j =
      outflowRate N (controlledFlowMatrix θ F) j * routingWeight F i j * N j := by
  rw [controlledFlowMatrix_apply, outflowRate_controlledFlowMatrix,
    flow_eq_outflowRate_mul_routingWeight_mul_pop hN hF hdiag (i := i)]; ring

/-- Time-varying proportionally controlled flow matrix sequence `k ↦ θ k • F k`. -/
def controlledFlowSeq (θ : ℕ → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := controlledFlowMatrix (θ k) (F k)
lemma controlledFlowSeq_def (θ : ℕ → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    controlledFlowSeq θ F = fun k ↦ controlledFlowMatrix (θ k) (F k) := rfl
@[simp, grind =] theorem controlledFlowSeq_apply (θ : ℕ → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) : controlledFlowSeq θ F k = controlledFlowMatrix (θ k) (F k) := rfl

/-- Flow balance (`IsFlowBalanced`) is preserved by proportional scaling. -/
theorem isFlowBalanced_controlledFlow {θ : ℕ → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hbal : IsFlowBalanced F) : IsFlowBalanced (controlledFlowSeq θ F) := fun k i ↦ by
  simp only [controlledFlowSeq_apply, controlledFlowMatrix_apply, ← Finset.mul_sum]
  rw [(isFlowBalanced_iff F).mp hbal k i]

/-- Positive proportional scaling preserves normalized routing weights `w_{ij}`. -/
theorem routingWeight_controlledFlowMatrix {θ : ℝ} {F : Matrix (Fin n) (Fin n) ℝ} (hθ : 0 < θ)
    (i j : Fin n) : routingWeight (controlledFlowMatrix θ F) i j = routingWeight F i j := by
  by_cases hij : i = j <;> [subst hij; skip] <;>
    simp [*, ← Finset.mul_sum, mul_div_mul_left _ _ hθ.ne']

/-- Proportionally controlled infected travel probability sequence `k ↦ θ k • px k`. -/
def controlledProbSeq (θ : ℕ → ℝ) (px : ℕ → Fin n → ℝ) (k : ℕ) : Fin n → ℝ := θ k • px k
lemma controlledProbSeq_def (θ : ℕ → ℝ) (px : ℕ → Fin n → ℝ) :
    controlledProbSeq θ px = fun k ↦ θ k • px k := rfl
@[simp, grind =] theorem controlledProbSeq_apply (θ : ℕ → ℝ) (px : ℕ → Fin n → ℝ) (k : ℕ)
    (i : Fin n) : controlledProbSeq θ px k i = θ k * px k i := rfl

/-- Scaling both `F` and `px` by `θ` scales `nonInfectedTravelProb` unconditionally. -/
theorem nonInfectedTravelProb_controlledFlow (θ : ℝ) (N : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (px : Fin n → ℝ) (z : PopulationProportions n) (i : Fin n) :
    nonInfectedTravelProb N (controlledFlowMatrix θ F) (θ • px) z i =
      θ * nonInfectedTravelProb N F px z i := by
  simp only [nonInfectedTravelProb_apply, outflowRate_controlledFlowMatrix, Pi.smul_apply,
    smul_eq_mul]
  rw [show θ * outflowRate N F i - θ * px i * z.x i = θ * (outflowRate N F i - px i * z.x i) by
    ring, mul_div_assoc]

/-- Sequence form of `nonInfectedTravelProb_controlledFlow`. -/
theorem nonInfectedTravelProb_controlledFlowSeq (θ : ℕ → ℝ) (N : Fin n → ℝ)
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ) (z : PopulationProportions n)
    (k : ℕ) (i : Fin n) : nonInfectedTravelProb N (controlledFlowSeq θ F k)
      (controlledProbSeq θ px k) z i = θ k * nonInfectedTravelProb N (F k) (px k) z i :=
  nonInfectedTravelProb_controlledFlow (θ k) N (F k) (px k) z i

/-- Weighted travel-rate identity under proportional scaling by `θ`. -/
theorem nonInfectedTravelProb_controlledFlow_weighted_sum {θ : ℝ} {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n} {i : Fin n}
    (hm : nonInfectedMass z i ≠ 0 ∨ px i * z.x i = outflowRate N F i) :
    θ * (nonInfectedTravelProb N F px z i * nonInfectedMass z i + px i * z.x i) =
      θ * outflowRate N F i := by rw [nonInfectedTravelProb_weighted_sum_eq hm]

/-- Single closed-loop feedback Euler step with penalty `θ = feedbackPenalty η z`. -/
noncomputable def feedbackSeirStep (h : ℝ) (N β σ δ : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (px : Fin n → ℝ) (η : ℝ) (z : PopulationProportions n) : PopulationProportions n :=
  seirFlowStep h N β σ δ
    (controlledFlowMatrix (feedbackPenalty η z) F) (feedbackPenalty η z • px) z
@[simp, grind =] theorem feedbackSeirStep_apply (h : ℝ) (N β σ δ : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (px : Fin n → ℝ) (η : ℝ) (z : PopulationProportions n) :
    feedbackSeirStep h N β σ δ F px η z = seirFlowStep h N β σ δ
      (controlledFlowMatrix (feedbackPenalty η z) F) (feedbackPenalty η z • px) z := rfl

section
variable (h : ℝ) (N : Fin n → ℝ) (β σ δ : ℕ → Fin n → ℝ)
  (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ)

/-- Open-loop controlled discrete-time SEIR trajectory. -/
noncomputable def controlledSeirTraj (θ : ℕ → ℝ) (z₀ : PopulationProportions n) :
    ℕ → PopulationProportions n :=
  seirFlowTraj h N β σ δ (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀
@[simp, grind =] theorem controlledSeirTraj_apply (θ : ℕ → ℝ) (z₀ : PopulationProportions n)
    (k : ℕ) : controlledSeirTraj h N β σ δ F px θ z₀ k =
      seirFlowTraj h N β σ δ (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀ k := rfl

section
variable (η : ℝ) (z₀ : PopulationProportions n)

/-- Closed-loop feedback discrete-time SEIR trajectory `k ↦ z^k`. -/
noncomputable def feedbackSeirTraj : ℕ → PopulationProportions n
  | 0 => z₀
  | k + 1 => feedbackSeirStep h N (β k) (σ k) (δ k) (F k) (px k) η (feedbackSeirTraj k)
@[simp, grind =] theorem feedbackSeirTraj_zero :
    feedbackSeirTraj h N β σ δ F px η z₀ 0 = z₀ := rfl
@[simp, grind =] theorem feedbackSeirTraj_succ (k : ℕ) :
    feedbackSeirTraj h N β σ δ F px η z₀ (k + 1) = feedbackSeirStep h N (β k) (σ k) (δ k)
      (F k) (px k) η (feedbackSeirTraj h N β σ δ F px η z₀ k) := rfl

/-- Sequence of feedback restriction penalties `k ↦ feedbackPenalty η (z^k)`. -/
noncomputable def feedbackPenaltySeq (k : ℕ) : ℝ :=
  feedbackPenalty η (feedbackSeirTraj h N β σ δ F px η z₀ k)
lemma feedbackPenaltySeq_def : feedbackPenaltySeq h N β σ δ F px η z₀ =
    fun k ↦ feedbackPenalty η (feedbackSeirTraj h N β σ δ F px η z₀ k) := rfl
@[simp, grind =] theorem feedbackPenaltySeq_apply (k : ℕ) :
    feedbackPenaltySeq h N β σ δ F px η z₀ k =
      feedbackPenalty η (feedbackSeirTraj h N β σ δ F px η z₀ k) := rfl

/-- Closed-loop `feedbackSeirTraj` agrees pointwise with open-loop `controlledSeirTraj`. -/
theorem feedbackSeirTraj_eq_controlledSeirTraj (k : ℕ) :
    feedbackSeirTraj h N β σ δ F px η z₀ k =
      controlledSeirTraj h N β σ δ F px (feedbackPenaltySeq h N β σ δ F px η z₀) z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [feedbackSeirTraj_succ, feedbackSeirStep_apply, controlledSeirTraj_apply,
      seirFlowTraj_succ, ← controlledSeirTraj_apply, ← ih]; rfl

end
end
end FeedbackControllerAndFlowScaling

section Proposition1WellDefinedness

variable {n : ℕ} {h η : ℝ} {N : Fin n → ℝ} {β σ δ : ℕ → Fin n → ℝ}
  {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ} {θ : ℕ → ℝ}
  {z₀ : PopulationProportions n}

private lemma isWellPosed_of_step_bounds (hh : 0 < h) (hN : ∀ i, 0 < N i)
    (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0) (hbal : IsFlowBalanced F)
    (hpx : ∀ k i, px k i ∈ Set.Icc 0 1) (hz₀ : IsSimplexState z₀)
    (hstep : let z := seirFlowTraj h N β σ δ F px z₀
      ∀ k, IsSimplexState (z k) → ∀ i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i ∧
        h * (β k i + nonInfectedTravelProb N (F k) (px k) (z k) i) ≤ 1 ∧
        h * (σ k i + nonInfectedTravelProb N (F k) (px k) (z k) i) ≤ 1 ∧
        h * (δ k i + nonInfectedTravelProb N (F k) (px k) (z k) i) ≤ 1 ∧
        h * (δ k i + px k i) ≤ 1 ∧ px k i * (z k).x i ≤ outflowRate N (F k) i ∧
        (nonInfectedMass (z k) i = 0 → px k i * (z k).x i = outflowRate N (F k) i)) :
    (∀ k, IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k)) ∧
      IsWellPosedParams h N β σ δ F px z₀ := by
  have hinv : ∀ k, IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k) := fun k ↦ by
    induction k with
    | zero => exact hz₀
    | succ k ih =>
      rw [seirFlowTraj_succ]
      exact isSimplexState_seirFlowStep_of_bounds hh hN (hF k) (hdiag k)
        ((isFlowBalanced_iff F).mp hbal k) (hpx k) (hstep k ih) ih
  refine ⟨hinv, ?_⟩; rw [isWellPosedParams_iff, isPaperParamAssump_iff]
  refine ⟨hh, hN, hF, hdiag, hpx, fun k i ↦ ?_, fun k i ↦ (hstep k (hinv k) i).2.2.2.2.2.2⟩
  obtain ⟨hβ, hδ, hσ, hhβ, hhσ, hhδ, _, hle, _⟩ := hstep k (hinv k) i
  have hzi := (isSimplexState_iff _).mp (hinv k) i
  have hpT := nonInfectedTravelProb_nonneg hle
    (by rw [nonInfectedMass_apply]; linarith [hzi.1.1, hzi.2.1.1, hzi.2.2.2.1.1])
  have hbd (a : ℝ) (ha : 0 < a) (hha : h * (a + nonInfectedTravelProb N (F k) (px k)
      (seirFlowTraj h N β σ δ F px z₀ k) i) ≤ 1) : 0 < h * a ∧ h * a ≤ 1 :=
    ⟨mul_pos hh ha, (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpT) hh.le).trans hha⟩
  exact ⟨hβ, hδ, hσ, hbd _ hβ hhβ, hbd _ hδ hhδ, hbd _ hσ hhσ, hhβ, hhσ, hhδ⟩

private lemma feedbackSeirTraj_invariant {P : PopulationProportions n → Prop} (hη : 0 < η)
    (hz₀ : IsSimplexState z₀) (hP₀ : P z₀)
    (hstep : ∀ k z, IsSimplexState z → P z → feedbackPenalty η z ∈ Set.Icc 0 1 →
      let z' := controlledSeirTraj h N (fun _ ↦ β k) (fun _ ↦ σ k) (fun _ ↦ δ k)
        (fun _ ↦ F k) (fun _ ↦ px k) (fun _ ↦ feedbackPenalty η z) z 1
      IsSimplexState z' ∧ P z') (k : ℕ) :
    (IsSimplexState (feedbackSeirTraj h N β σ δ F px η z₀ k) ∧
      P (feedbackSeirTraj h N β σ δ F px η z₀ k)) ∧
      feedbackPenaltySeq h N β σ δ F px η z₀ k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => exact ⟨⟨hz₀, hP₀⟩, feedbackPenalty_mem_Icc_of_simplex hη hz₀⟩
  | succ k ih =>
    have hnext := hstep k _ ih.1.1 ih.1.2 ih.2
    simp only [controlledSeirTraj_apply, seirFlowTraj_succ, seirFlowTraj_zero,
      controlledFlowSeq_apply, controlledProbSeq_def, ← feedbackSeirStep_apply,
      ← feedbackSeirTraj_succ] at hnext
    exact ⟨hnext, feedbackPenalty_mem_Icc_of_simplex hη hnext.1⟩

/-- Under balanced flows, standing positivity, `θ k ∈ [0, 1]`, simplex initial conditions, and
step-wise uncontrolled bounds along `controlledSeirTraj`, the controlled system is flow-balanced,
well-posed, and simplex-invariant. -/
theorem proposition1_controlled_of_step_bounds (hθ : ∀ k, θ k ∈ Set.Icc 0 1)
    (hbal : IsFlowBalanced F) (hh : 0 < h) (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j)
    (hdiag : ∀ k i, F k i i = 0) (hpx : ∀ k i, px k i ∈ Set.Icc 0 1) (hz₀ : IsSimplexState z₀)
    (hstep : let z := controlledSeirTraj h N β σ δ F px θ z₀
      ∀ k i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i ∧
        h * (β k i + nonInfectedTravelProb N (F k) (px k) (z k) i) ≤ 1 ∧
        h * (σ k i + nonInfectedTravelProb N (F k) (px k) (z k) i) ≤ 1 ∧
        h * (δ k i + nonInfectedTravelProb N (F k) (px k) (z k) i) ≤ 1 ∧
        h * (δ k i + px k i) ≤ 1 ∧ px k i * (z k).x i ≤ outflowRate N (F k) i ∧
        (nonInfectedMass (z k) i = 0 → px k i * (z k).x i = outflowRate N (F k) i)) :
    IsFlowBalanced (controlledFlowSeq θ F) ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀ ∧
      ∀ k, IsSimplexState (controlledSeirTraj h N β σ δ F px θ z₀ k) := by
  have hbal_c := isFlowBalanced_controlledFlow (θ := θ) hbal
  have hwp := isWellPosed_of_step_bounds (β := β) (σ := σ) (δ := δ)
    (F := controlledFlowSeq θ F) (px := controlledProbSeq θ px) (z₀ := z₀) hh hN
    (fun k i j ↦ controlledFlowMatrix_nonneg (hθ k).1 (hF k) i j)
    (fun k i ↦ controlledFlowMatrix_diag_eq_zero (hdiag k) i) hbal_c
    (fun k i ↦ ⟨mul_nonneg (hθ k).1 (hpx k i).1,
      (mul_le_of_le_one_left (hpx k i).1 (hθ k).2).trans (hpx k i).2⟩) hz₀ fun k hz i ↦ by
    simp only [controlledSeirTraj_apply] at hstep
    obtain ⟨hβ, hδ, hσ, hhβ, hhσ, hhδ, hhpx, hle, hzero⟩ := hstep k i
    have hzi := (isSimplexState_iff _).mp hz i
    have hpT_le := mul_le_of_le_one_left (nonInfectedTravelProb_nonneg hle
      (by rw [nonInfectedMass_apply]; linarith [hzi.1.1, hzi.2.1.1, hzi.2.2.2.1.1])) (hθ k).2
    have hbd (a : ℝ) (ha : h * (a + nonInfectedTravelProb N (F k) (px k) (seirFlowTraj h N β σ δ
        (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀ k) i) ≤ 1) :=
      (mul_le_mul_of_nonneg_left (add_le_add_right hpT_le _) hh.le).trans ha
    refine ⟨hβ, hδ, hσ, ?_, ?_, ?_, ?_, ?_, fun hm0 ↦ ?_⟩
    · rw [nonInfectedTravelProb_controlledFlowSeq]; exact hbd _ hhβ
    · rw [nonInfectedTravelProb_controlledFlowSeq]; exact hbd _ hhσ
    · rw [nonInfectedTravelProb_controlledFlowSeq]; exact hbd _ hhδ
    · rw [controlledProbSeq_apply]; exact (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_left (hpx k i).1 (hθ k).2) _) hh.le).trans hhpx
    · rw [controlledProbSeq_apply, controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]
      linarith [mul_le_mul_of_nonneg_left hle (hθ k).1]
    · rw [controlledProbSeq_apply, controlledFlowSeq_apply, outflowRate_controlledFlowMatrix,
        mul_assoc, hzero hm0]
  exact ⟨hbal_c, hwp.2, hwp.1⟩

/-- When `px = outflowRate` and `θ k ∈ [0, 1]`, arbitrary simplex initial states stay
simplex-invariant and well-posed under open-loop proportional flow control. -/
theorem proposition1_controlled_eq_outflowRate (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (hh : 0 < h)
    (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (hpx_eq : ∀ k i, px k i = outflowRate N (F k) i)
    (hγ_le : ∀ k i, outflowRate N (F k) i ≤ 1)
    (hrate_pos : ∀ k i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i)
    (hstep_le : ∀ k i, h * (β k i + outflowRate N (F k) i) ≤ 1 ∧
      h * (σ k i + outflowRate N (F k) i) ≤ 1 ∧ h * (δ k i + outflowRate N (F k) i) ≤ 1)
    (hz₀ : IsSimplexState z₀) :
    (∀ k, IsSimplexState (controlledSeirTraj h N β σ δ F px θ z₀ k)) ∧
      IsFlowBalanced (controlledFlowSeq θ F) ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀ := by
  have hbal_c := isFlowBalanced_controlledFlow (θ := θ) hbal
  have hle : ∀ k i, outflowRate N (controlledFlowSeq θ F k) i ≤ outflowRate N (F k) i :=
    fun k i ↦ by rw [controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]; exact
      mul_le_of_le_one_left (outflowRate_nonneg (hN i).le fun j _ ↦ hF k j i) (hθ k).2
  have hwp := isWellPosedParams_of_eq_outflowRate (F := controlledFlowSeq θ F)
    (px := controlledProbSeq θ px) (z₀ := z₀) hh hN
    (fun k i j ↦ controlledFlowMatrix_nonneg (hθ k).1 (hF k) i j)
    (fun k i ↦ controlledFlowMatrix_diag_eq_zero (hdiag k) i) hbal_c
    (fun k i ↦ by rw [controlledProbSeq_apply, hpx_eq k i, controlledFlowSeq_apply,
      outflowRate_controlledFlowMatrix]) (fun k i ↦ (hle k i).trans (hγ_le k i)) hrate_pos
    (fun k i ↦ let hbd (a : ℝ) (ha : h * (a + outflowRate N (F k) i) ≤ 1) :=
        (mul_le_mul_of_nonneg_left (add_le_add_right (hle k i) _) hh.le).trans ha
      ⟨hbd _ (hstep_le k i).1, hbd _ (hstep_le k i).2.1, hbd _ (hstep_le k i).2.2⟩) hz₀
  exact ⟨hwp.1, hbal_c, hwp.2⟩

/-- Under `η > 0` and equal-outflow assumptions, `feedbackSeirTraj` keeps
`feedbackPenaltySeq ∈ [0, 1]`, remains simplex-invariant, and is well-posed. -/
theorem proposition1_feedback_eq_outflowRate (hη : 0 < η) (hh : 0 < h) (hN : ∀ i, 0 < N i)
    (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0) (hbal : IsFlowBalanced F)
    (hpx_eq : ∀ k i, px k i = outflowRate N (F k) i) (hγ_le : ∀ k i, outflowRate N (F k) i ≤ 1)
    (hrate_pos : ∀ k i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i)
    (hstep_le : ∀ k i, h * (β k i + outflowRate N (F k) i) ≤ 1 ∧
      h * (σ k i + outflowRate N (F k) i) ≤ 1 ∧ h * (δ k i + outflowRate N (F k) i) ≤ 1)
    (hz₀ : IsSimplexState z₀) :
    (∀ k, IsSimplexState (feedbackSeirTraj h N β σ δ F px η z₀ k) ∧
      feedbackPenaltySeq h N β σ δ F px η z₀ k ∈ Set.Icc 0 1) ∧
      IsFlowBalanced (controlledFlowSeq (feedbackPenaltySeq h N β σ δ F px η z₀) F) ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq (feedbackPenaltySeq h N β σ δ F px η z₀) F)
        (controlledProbSeq (feedbackPenaltySeq h N β σ δ F px η z₀) px) z₀ := by
  have hinv := feedbackSeirTraj_invariant (h := h) (N := N) (β := β) (σ := σ) (δ := δ) (F := F)
    (px := px) (P := fun _ ↦ True) hη hz₀ trivial fun k z hz _ hpen ↦
      ⟨(proposition1_controlled_eq_outflowRate (θ := fun _ ↦ feedbackPenalty η z) (fun _ ↦ hpen)
        hh hN (fun _ ↦ hF k) (fun _ ↦ hdiag k) (fun _ ↦ (isFlowBalanced_iff F).mp hbal k)
        (fun _ ↦ hpx_eq k) (fun _ ↦ hγ_le k) (fun _ ↦ hrate_pos k) (fun _ ↦ hstep_le k) hz).1 1,
        trivial⟩
  have hctrl := proposition1_controlled_eq_outflowRate (fun k ↦ (hinv k).2) hh hN hF hdiag hbal
    hpx_eq hγ_le hrate_pos hstep_le hz₀
  exact ⟨fun k ↦ ⟨(hinv k).1.1, (hinv k).2⟩, hctrl.2.1, hctrl.2.2⟩

/-- Heterogeneous static bounds with `px ≤ outflowRate` and `θ k ∈ [0, 1]` preserve
`IsSimplexState`, `x i ≤ Xmax`, flow balance, and `IsWellPosedParams` under open-loop control. -/
theorem proposition1_controlled_static_bound {Xmax : ℝ} (hθ : ∀ k, θ k ∈ Set.Icc 0 1)
    (hh : 0 < h) (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (hβ : ∀ k i, 0 < β k i) (hδ : ∀ k i, 0 < δ k i)
    (hσ : ∀ k i, 0 < σ k i)
    (hpx : ∀ k i, 0 ≤ px k i ∧ px k i ≤ outflowRate N (F k) i ∧ outflowRate N (F k) i ≤ 1)
    (hz₀ : IsSimplexState z₀) (hXmax : Xmax ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : ∀ i, z₀.x i ≤ Xmax)
    (hdrift : ∀ k i, σ k i * (1 - Xmax) + outflowRate N (F k) i * Xmax ≤
      (δ k i + px k i) * Xmax) (hstep_bd : ∀ k i, h * (δ k i + px k i + σ k i) ≤ 1 ∧
      let pMax := px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)
      h * (β k i + pMax) ≤ 1 ∧ h * (σ k i + pMax) ≤ 1 ∧ h * (δ k i + pMax) ≤ 1) :
    (∀ k, IsSimplexState (controlledSeirTraj h N β σ δ F px θ z₀ k) ∧
      ∀ i, (controlledSeirTraj h N β σ δ F px θ z₀ k).x i ≤ Xmax) ∧
      IsFlowBalanced (controlledFlowSeq θ F) ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀ := by
  have hbal_c := isFlowBalanced_controlledFlow (θ := θ) hbal
  have hwp := isWellPosedParams_of_static_bound (F := controlledFlowSeq θ F)
    (px := controlledProbSeq θ px) (z₀ := z₀) (Xmax := Xmax) hh hN
    (fun k i j ↦ controlledFlowMatrix_nonneg (hθ k).1 (hF k) i j)
    (fun k i ↦ controlledFlowMatrix_diag_eq_zero (hdiag k) i) hbal_c hβ hδ hσ
    (fun k i ↦ by rw [controlledProbSeq_apply, controlledFlowSeq_apply,
      outflowRate_controlledFlowMatrix]; exact ⟨mul_nonneg (hθ k).1 (hpx k i).1,
        mul_le_mul_of_nonneg_left (hpx k i).2.1 (hθ k).1, (mul_le_of_le_one_left
          (outflowRate_nonneg (hN i).le fun j _ ↦ hF k j i) (hθ k).2).trans (hpx k i).2.2⟩)
    hz₀ hXmax hx₀ (fun k i ↦ by
      rw [controlledProbSeq_apply, controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]
      have := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (hpx k i).2.1) hXmax.1.le)
        (hθ k).2; linarith [hdrift k i])
    (fun k i ↦ by
      obtain ⟨hhδpxσ, hhβM, hhσM, hhδM⟩ := hstep_bd k i
      have hpMax_le : θ k * px k i + (outflowRate N (controlledFlowSeq θ F k) i - θ k * px k i) /
          (1 - Xmax) ≤ px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax) := by
        rw [controlledFlowSeq_apply, outflowRate_controlledFlowMatrix,
          show θ k * px k i + (θ k * outflowRate N (F k) i - θ k * px k i) / (1 - Xmax) =
            θ k * (px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)) by ring]
        exact mul_le_of_le_one_left (add_nonneg (hpx k i).1 (div_nonneg
          (sub_nonneg.mpr (hpx k i).2.1) (sub_pos.mpr hXmax.2).le)) (hθ k).2
      have hbd (a : ℝ) (ha : h * (a + (px k i + (outflowRate N (F k) i - px k i) /
          (1 - Xmax))) ≤ 1) :=
        (mul_le_mul_of_nonneg_left (add_le_add_right hpMax_le _) hh.le).trans ha
      rw [controlledProbSeq_apply]
      exact ⟨(mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_left (hpx k i).1 (hθ k).2])
        hh.le).trans hhδpxσ, hbd _ hhβM, hbd _ hhσM, hbd _ hhδM⟩)
  exact ⟨hwp.1, hbal_c, hwp.2⟩

/-- Heterogeneous static bounds under `η > 0` yield simplex invariance, `x i ≤ Xmax`,
`feedbackPenaltySeq ∈ [0, 1]`, flow balance, and `IsWellPosedParams` for `feedbackSeirTraj`. -/
theorem proposition1_feedback_static_bound {Xmax : ℝ} (hη : 0 < η) (hh : 0 < h)
    (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (hβ : ∀ k i, 0 < β k i) (hδ : ∀ k i, 0 < δ k i)
    (hσ : ∀ k i, 0 < σ k i)
    (hpx : ∀ k i, 0 ≤ px k i ∧ px k i ≤ outflowRate N (F k) i ∧ outflowRate N (F k) i ≤ 1)
    (hz₀ : IsSimplexState z₀) (hXmax : Xmax ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : ∀ i, z₀.x i ≤ Xmax)
    (hdrift : ∀ k i, σ k i * (1 - Xmax) + outflowRate N (F k) i * Xmax ≤
      (δ k i + px k i) * Xmax) (hstep_bd : ∀ k i, h * (δ k i + px k i + σ k i) ≤ 1 ∧
      let pMax := px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)
      h * (β k i + pMax) ≤ 1 ∧ h * (σ k i + pMax) ≤ 1 ∧ h * (δ k i + pMax) ≤ 1) :
    (∀ k, IsSimplexState (feedbackSeirTraj h N β σ δ F px η z₀ k) ∧
      ∀ i, (feedbackSeirTraj h N β σ δ F px η z₀ k).x i ≤ Xmax) ∧
      (∀ k, feedbackPenaltySeq h N β σ δ F px η z₀ k ∈ Set.Icc 0 1) ∧
      IsFlowBalanced (controlledFlowSeq (feedbackPenaltySeq h N β σ δ F px η z₀) F) ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq (feedbackPenaltySeq h N β σ δ F px η z₀) F)
        (controlledProbSeq (feedbackPenaltySeq h N β σ δ F px η z₀) px) z₀ := by
  have hinv := feedbackSeirTraj_invariant (h := h) (N := N) (β := β) (σ := σ) (δ := δ) (F := F)
    (px := px) (P := fun z ↦ ∀ i, z.x i ≤ Xmax) hη hz₀ hx₀ fun k z hz hzx hpen ↦
      (proposition1_controlled_static_bound (θ := fun _ ↦ feedbackPenalty η z) (fun _ ↦ hpen)
        hh hN (fun _ ↦ hF k) (fun _ ↦ hdiag k) (fun _ ↦ (isFlowBalanced_iff F).mp hbal k)
        (fun _ ↦ hβ k) (fun _ ↦ hδ k) (fun _ ↦ hσ k) (fun _ ↦ hpx k) hz hXmax hzx
        (fun _ ↦ hdrift k) (fun _ ↦ hstep_bd k)).1 1
  have hctrl := proposition1_controlled_static_bound (fun k ↦ (hinv k).2) hh hN hF hdiag hbal
    hβ hδ hσ hpx hz₀ hXmax hx₀ hdrift hstep_bd
  exact ⟨fun k ↦ (hinv k).1, fun k ↦ (hinv k).2, hctrl.2.1, hctrl.2.2⟩

end Proposition1WellDefinedness

section Proposition1ErrataAndPartialUnscaled

variable {n : ℕ}

/-- **Unbalanced controlled-flow counterexample**: Without `IsFlowBalanced F`, proportional flow
scaling with `θ = 1 / 2` breaks simplex invariance at `k = 1` (`s_0^1 = 5 / 4 > 1`) even when
`IsWellPosedParams` holds for both the uncontrolled and controlled systems. -/
theorem counterexample_proposition1_unbalanced_flow :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ) (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (px : ℕ → Fin 2 → ℝ) (θ : ℕ → ℝ) (z₀ : PopulationProportions 2),
      (∀ k, θ k ∈ Set.Icc 0 1) ∧ IsSimplexState z₀ ∧ ¬ IsFlowBalanced F ∧
      IsWellPosedParams h N β σ δ F px z₀ ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq θ F) (controlledProbSeq θ px) z₀ ∧
      (controlledSeirTraj h N β σ δ F px θ z₀ 1).s 0 = 5 / 4 ∧
      ¬ IsSimplexState (controlledSeirTraj h N β σ δ F px θ z₀ 1) := by
  let h : ℝ := 1; let N : Fin 2 → ℝ := fun _ ↦ 1
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let θ : ℕ → ℝ := fun _ ↦ 1 / 2
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 2 else 0 else 0
  let px : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![0, 1 / 2] else 0
  let z₀ : PopulationProportions 2 := { s := ![1, 1], e := ![0, 0], x := ![0, 0], r := ![0, 0] }
  have hz₀ : IsSimplexState z₀ := fun i ↦ by fin_cases i <;> simp [nodeMass_apply, z₀]
  have hγ0 : ∀ i, outflowRate N (F 0) i = if i.val = 0 then 0 else 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [outflowRate_apply, F, N]
  have hpT0 : ∀ i, nonInfectedTravelProb N (F 0) (px 0) z₀ i = if i.val = 0 then 0 else 1 / 2 :=
    fun i ↦ by rw [nonInfectedTravelProb_apply, hγ0 i, nonInfectedMass_apply]
               fin_cases i <;> simp [px, z₀]
  have hs10 : (controlledSeirTraj h N β σ δ F px θ z₀ 1).s 0 = 5 / 4 := by
    have hw01 : routingWeight (F 0) 0 1 = 1 := by
      rw [routingWeight_of_ne (F 0) (by decide), show (Finset.univ.erase (1 : Fin 2)) = {0} by
        decide]; simp [F]
    rw [controlledSeirTraj_apply, seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_s,
      show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton,
      controlledFlowSeq_apply, routingWeight_controlledFlowMatrix (by norm_num [θ]),
      ← controlledFlowSeq_apply, nonInfectedTravelProb_controlledFlowSeq,
      nonInfectedTravelProb_controlledFlowSeq, hw01, hpT0 0, hpT0 1]; simp [h, N, θ, z₀]; norm_num
  have hwp_aux : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsWellPosedParams h N β σ δ
      (controlledFlowSeq (fun _ ↦ t) F) (controlledProbSeq (fun _ ↦ t) px) z₀ := fun t ht ↦ by
    rw [isWellPosedParams_iff, isPaperParamAssump_iff]
    refine ⟨by norm_num [h], fun _ ↦ by norm_num [N],
      fun k i j ↦ controlledFlowMatrix_nonneg ht.1 (fun i j ↦ by
        rcases k with _ | m <;> [fin_cases i <;> fin_cases j <;> simp [F]; simp [F]]) i j,
      fun k i ↦ controlledFlowMatrix_diag_eq_zero (fun i ↦ by
        rcases k with _ | m <;> [fin_cases i <;> simp [F]; simp [F]]) i,
      fun k i ↦ by
        rcases k with _ | m
        · fin_cases i
          · simp [px]
          · suffices t * (1 / 2) ∈ Set.Icc 0 1 by simpa [px] using this
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · simp [px],
      fun k i ↦ ?_, fun k i ↦ ?_⟩
    · dsimp only; have hle : nonInfectedTravelProb N (controlledFlowSeq (fun _ ↦ t) F k)
          (controlledProbSeq (fun _ ↦ t) px k) (seirFlowTraj h N β σ δ
            (controlledFlowSeq (fun _ ↦ t) F) (controlledProbSeq (fun _ ↦ t) px) z₀ k) i ≤
          1 / 2 := by
        rcases k with _ | m
        · rw [seirFlowTraj_zero, nonInfectedTravelProb_controlledFlowSeq, hpT0 i]
          split_ifs <;> linarith [ht.1, ht.2]
        · rw [nonInfectedTravelProb_controlledFlowSeq, nonInfectedTravelProb_apply,
            outflowRate_apply, show F (m + 1) = 0 from rfl, show px (m + 1) = 0 from rfl]; simp
      refine ⟨by norm_num [β], by norm_num [δ], by norm_num [σ], ⟨by norm_num [h, β],
        by norm_num [h, β]⟩, ⟨by norm_num [h, δ], by norm_num [h, δ]⟩, ⟨by norm_num [h, σ],
        by norm_num [h, σ]⟩, by simp only [h, β]; linarith, by simp only [h, σ]; linarith,
        by simp only [h, δ]; linarith⟩
    · rcases k with _ | m
      · rw [seirFlowTraj_zero, controlledFlowSeq_apply, controlledProbSeq_apply,
          outflowRate_controlledFlowMatrix, hγ0 i]
        fin_cases i
        · simp [h, δ, px, z₀, nonInfectedMass_apply]; norm_num
        · suffices 1 / 4 + t * (1 / 2) ≤ 1 ∧ 0 ≤ t * (1 / 2) by
            simpa [h, δ, px, z₀, nonInfectedMass_apply] using this
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · simp [F, px, h, δ, outflowRate_apply]; norm_num
  have hwp1 := hwp_aux 1 ⟨zero_le_one, le_rfl⟩
  rw [show controlledFlowSeq (fun _ : ℕ ↦ (1 : ℝ)) F = F by ext k i j; simp,
    show controlledProbSeq (fun _ : ℕ ↦ (1 : ℝ)) px = px by ext k i; simp] at hwp1
  refine ⟨h, N, β, σ, δ, F, px, θ, z₀, fun _ ↦ ⟨by norm_num [θ], by norm_num [θ]⟩, hz₀, ?_,
    hwp1, hwp_aux (1 / 2) ⟨by norm_num, by norm_num⟩, hs10,
    fun hsim ↦ by linarith [((isSimplexState_iff _).mp hsim 0).1.2]⟩
  intro hbal; have h0 := (isFlowBalanced_iff F).mp hbal 0 0
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide] at h0; simp [F] at h0

/-- **Unscaled `px` counterexample**: Scaling `F` by `feedbackPenalty 2`
(`θ₀ = 1 - (1 / 2) ^ (1 / 2)`) while keeping `px` unscaled violates simplex invariance at `k = 1`
(`(z 1).s 1 < 0`), even though the uncontrolled model satisfies
`isWellPosedParams_of_eq_outflowRate` for every simplex initial state. -/
theorem counterexample_proposition1_unscaled_px :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ) (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (px : ℕ → Fin 2 → ℝ) (z₀ : PopulationProportions 2), IsSimplexState z₀ ∧
      (∀ w : PopulationProportions 2, IsSimplexState w → IsWellPosedParams h N β σ δ F px w) ∧
      feedbackPenalty 2 z₀ = 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ∧
      let θ := fun _ : ℕ ↦ feedbackPenalty 2 z₀
      let z₁ := seirFlowTraj h N β σ δ (controlledFlowSeq θ F) px z₀ 1
      z₁.s 1 < 0 ∧ ¬ IsSimplexState z₁ := by
  let h : ℝ := 1; let N : Fin 2 → ℝ := fun _ ↦ 1
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let px : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1 / 2
  let z₀ : PopulationProportions 2 :=
    { s := ![1 / 4, 0], e := ![0, 0], x := ![3 / 4, 1 / 4], r := ![0, 3 / 4] }
  have hz₀ : IsSimplexState z₀ := fun i ↦ by
    fin_cases i <;> simp [nodeMass_apply, z₀] <;> norm_num
  have hγ : ∀ k i, outflowRate N (F k) i = 1 / 2 := fun _ i ↦ by
    fin_cases i <;> simp [outflowRate_apply, F, N]
  have hwp_all : ∀ w : PopulationProportions 2, IsSimplexState w →
      IsWellPosedParams h N β σ δ F px w := fun w hw ↦
    (isWellPosedParams_of_eq_outflowRate (by norm_num [h]) (fun _ ↦ by norm_num [N])
      (fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [F]) (fun _ i ↦ by simp [F])
      (fun _ i ↦ by fin_cases i <;> simp [F]) (fun k i ↦ by rw [hγ k i])
      (fun k i ↦ by rw [hγ k i]; norm_num) (fun _ _ ↦ ⟨by norm_num [β], by norm_num [δ],
        by norm_num [σ]⟩) (fun k i ↦ by rw [hγ k i]; exact ⟨by norm_num [h, β],
          by norm_num [h, σ], by norm_num [h, δ]⟩) hw).2
  have hpen : feedbackPenalty 2 z₀ = 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [feedbackPenalty_apply, show meanInfected z₀ = 1 / 2 by
      simp [meanInfected_apply, Fin.sum_univ_two, z₀]; norm_num]
  have hθ_pos : 0 < feedbackPenalty 2 z₀ := by
    rw [hpen, sub_pos]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hpen_lt : feedbackPenalty 2 z₀ < 3 / 4 := by
    have h16 : ((1 / 4 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h16
    norm_num at h16; linarith [hpen]
  let θ := fun _ : ℕ ↦ feedbackPenalty 2 z₀
  have hz₁_s1 : (seirFlowTraj h N β σ δ (controlledFlowSeq θ F) px z₀ 1).s 1 =
      (1 / 2 : ℝ) * (feedbackPenalty 2 z₀ - 3 / 4) := by
    have hw10 : routingWeight (controlledFlowMatrix (feedbackPenalty 2 z₀) (F 0)) 1 0 = 1 := by
      rw [routingWeight_controlledFlowMatrix hθ_pos, routingWeight_of_ne (F 0) (by decide),
        show (Finset.univ.erase (0 : Fin 2)) = {1} by decide]; simp [F]
    have hpT0 : nonInfectedTravelProb N (controlledFlowMatrix (feedbackPenalty 2 z₀) (F 0))
        (px 0) z₀ 0 = 2 * (feedbackPenalty 2 z₀ - 3 / 4) := by
      rw [nonInfectedTravelProb_apply, outflowRate_controlledFlowMatrix, hγ 0 0,
        nonInfectedMass_apply]; simp [px, z₀]; ring
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_s,
      show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
      controlledFlowSeq_apply, hw10, hpT0]; simp [h, N, θ, z₀]; ring
  exact ⟨h, N, β, σ, δ, F, px, z₀, hz₀, hwp_all, hpen, by rw [hz₁_s1]; linarith,
    fun hsim ↦ by linarith [((isSimplexState_iff _).mp hsim 1).1.1]⟩

/-- When `px k i ≤ θ k * outflowRate N (F k) i` and `h * (δ k i + px k i) ≤ 1` hold along with
controlled `p^T` step bounds, scaling only `F` while keeping `px` unscaled preserves
`IsSimplexState` and yields `IsWellPosedParams`. -/
theorem proposition1_unscaled_px_of_bounds {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {θ : ℕ → ℝ} {z₀ : PopulationProportions n} (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (hh : 0 < h)
    (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (hpx : ∀ k i, px k i ∈ Set.Icc 0 1)
    (hpx_le : ∀ k i, px k i ≤ θ k * outflowRate N (F k) i)
    (hδpx : ∀ k i, h * (δ k i + px k i) ≤ 1)
    (hrate_pos : ∀ k i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i) (hz₀ : IsSimplexState z₀)
    (hpT_bd : let z := seirFlowTraj h N β σ δ (controlledFlowSeq θ F) px z₀
      ∀ k i, h * (β k i + nonInfectedTravelProb N (controlledFlowSeq θ F k) (px k) (z k) i) ≤ 1 ∧
        h * (σ k i + nonInfectedTravelProb N (controlledFlowSeq θ F k) (px k) (z k) i) ≤ 1 ∧
        h * (δ k i + nonInfectedTravelProb N (controlledFlowSeq θ F k) (px k) (z k) i) ≤ 1 ∧
        (nonInfectedMass (z k) i = 0 → px k i = θ k * outflowRate N (F k) i)) :
    (∀ k, IsSimplexState (seirFlowTraj h N β σ δ (controlledFlowSeq θ F) px z₀ k)) ∧
      IsWellPosedParams h N β σ δ (controlledFlowSeq θ F) px z₀ :=
  isWellPosed_of_step_bounds hh hN (fun k i j ↦ controlledFlowMatrix_nonneg (hθ k).1 (hF k) i j)
    (fun k i ↦ controlledFlowMatrix_diag_eq_zero (hdiag k) i) (isFlowBalanced_controlledFlow hbal)
    hpx hz₀ fun k hz i ↦ by
    have hzi := (isSimplexState_iff _).mp hz i
    refine ⟨(hrate_pos k i).1, (hrate_pos k i).2.1, (hrate_pos k i).2.2, (hpT_bd k i).1,
      (hpT_bd k i).2.1, (hpT_bd k i).2.2.1, hδpx k i, ?_, fun hm0 ↦ ?_⟩
    · rw [controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]
      exact (mul_le_of_le_one_right (hpx k i).1 hzi.2.2.1.2).trans (hpx_le k i)
    · have hx1 : (seirFlowTraj h N β σ δ (controlledFlowSeq θ F) px z₀ k).x i = 1 := by
        have hm := hzi.2.2.2.2; rw [nodeMass_apply] at hm; rw [nonInfectedMass_apply] at hm0
        linarith
      rw [hx1, mul_one, controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]
      exact (hpT_bd k i).2.2.2 hm0

end Proposition1ErrataAndPartialUnscaled

section FeedbackConvergenceAndNonVacuity

variable {n : ℕ}

/-- **Closed-loop convergence**: Along any well-posed closed-loop feedback trajectory on a
flow-balanced, uniformly `K`-strongly connected network with uniform progression/recovery bounds
`μ > 0` and positive sensitivity `η > 0`, the feedback penalty converges to `1` and the trajectory
converges to a homogeneous healthy equilibrium `(α, 0, 0, 1 - α)` with `α ∈ [0, 1]`. -/
theorem theorem1_feedback_equilibrium_convergence {h η : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} {K : ℕ} (hbal : IsFlowBalanced F)
    (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i)
    (hy : ∃ y : ℝ, 0 < y ∧ (∀ k i, y ≤ 1 - h * outflowRate N (F k) i) ∧
      (∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i)))
    (hconn : IsKStronglyConnectedNetwork N F K) (hz₀ : IsSimplexState z₀) (hη : 0 < η)
    (hwp : IsWellPosedParams h N β σ δ
      (controlledFlowSeq (feedbackPenaltySeq h N β σ δ F px η z₀) F)
      (controlledProbSeq (feedbackPenaltySeq h N β σ δ F px η z₀) px) z₀) :
    Filter.Tendsto (feedbackPenaltySeq h N β σ δ F px η z₀) Filter.atTop (nhds 1) ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin n,
        Filter.Tendsto (fun k ↦ (feedbackSeirTraj h N β σ δ F px η z₀ k).s i)
          Filter.atTop (nhds α) ∧ Filter.Tendsto (fun k ↦
            (feedbackSeirTraj h N β σ δ F px η z₀ k).e i) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ (feedbackSeirTraj h N β σ δ F px η z₀ k).x i)
          Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun k ↦
            (feedbackSeirTraj h N β σ δ F px η z₀ k).r i) Filter.atTop (nhds (1 - α)) := by
  let θ := feedbackPenaltySeq h N β σ δ F px η z₀
  let z := feedbackSeirTraj h N β σ δ F px η z₀
  have hbal_c := isFlowBalanced_controlledFlow (θ := θ) hbal
  have hz_eq : ∀ k, z k = seirFlowTraj h N β σ δ (controlledFlowSeq θ F)
      (controlledProbSeq θ px) z₀ k := feedbackSeirTraj_eq_controlledSeirTraj h N β σ δ F px η z₀
  have hex0 := tendsto_exposed_and_infected_zero hbal_c hwp hz₀ hμ
  have hmean_lim : Filter.Tendsto (fun k ↦ meanInfected (z k)) Filter.atTop (nhds 0) := by
    simp_rw [meanInfected_apply]
    have hsum : Filter.Tendsto (fun k ↦ ∑ i : Fin n, (z k).x i) Filter.atTop (nhds 0) :=
      Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun i s hi ih ↦ by
        simpa [hi, hz_eq] using (hex0 i).2.add ih
    simpa using hsum.div_const (n : ℝ)
  have hθ_lim : Filter.Tendsto θ Filter.atTop (nhds 1) := by
    simpa only [θ, feedbackPenaltySeq_def, feedbackPenalty_apply, sub_zero, ← one_div,
      Real.zero_rpow (one_div_ne_zero hη.ne')] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hmean_lim.rpow_const (Or.inr (one_div_pos.mpr hη).le))
  refine ⟨hθ_lim, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun i ↦ i.elim0⟩
  · obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hθ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hz_sim : ∀ k, IsSimplexState (z k) := fun k ↦ by
      rw [hz_eq k]; exact isSimplexState_seirFlowTraj hbal_c hwp hz₀ k
    let β' := fun m ↦ β (m + K₀); let σ' := fun m ↦ σ (m + K₀); let δ' := fun m ↦ δ (m + K₀)
    let F' := fun m ↦ F (m + K₀); let px' := fun m ↦ px (m + K₀); let θ' := fun m ↦ θ (m + K₀)
    let z' :=
      seirFlowTraj h N β' σ' δ' (controlledFlowSeq θ' F') (controlledProbSeq θ' px') (z K₀)
    have hz'_eq : ∀ m, z' m = z (m + K₀) := fun m ↦ by
      induction m with
      | zero => simp [z']
      | succ m ih => rw [Nat.add_right_comm m 1 K₀, hz_eq (m + K₀ + 1), seirFlowTraj_succ,
          ← hz_eq (m + K₀), ← ih]; rfl
    obtain ⟨hh, hN, hFc, hdiagc, hpxc, hpaperc, hextrac⟩ := hwp
    have hwp' : IsWellPosedParams h N β' σ' δ'
        (controlledFlowSeq θ' F') (controlledProbSeq θ' px') (z K₀) := by
      rw [isWellPosedParams_iff, isPaperParamAssump_iff]; rw [isPaperParamAssump_iff] at hpaperc
      refine ⟨hh, hN, fun m ↦ hFc (m + K₀), fun m ↦ hdiagc (m + K₀), fun m ↦ hpxc (m + K₀),
        fun m i ↦ by have hi := hpaperc (m + K₀) i
                     rwa [← (hz'_eq m).trans (hz_eq (m + K₀))] at hi,
        fun m i ↦ by have hi := hextrac (m + K₀) i
                     rwa [← (hz'_eq m).trans (hz_eq (m + K₀))] at hi⟩
    obtain ⟨y, hy_pos, hy_diag, hy_off⟩ := hy
    have hθ_ge : ∀ m, 1 / 2 ≤ θ' m := fun m ↦ (hK₀ (m + K₀) (Nat.le_add_left K₀ m)).le
    have hθ_pos : ∀ m, 0 < θ' m := fun m ↦ lt_of_lt_of_le (by norm_num) (hθ_ge m)
    have hy' : ∃ y' : ℝ, 0 < y' ∧
        (∀ m i, y' ≤ 1 - h * outflowRate N (controlledFlowSeq θ' F' m) i) ∧
        (∀ m i j, 0 < controlledFlowSeq θ' F' m i j →
          y' ≤ h * (controlledFlowSeq θ' F' m i j / N i)) := by
      refine ⟨y / 2, half_pos hy_pos, fun m i ↦ ?_, fun m i j hij ↦ ?_⟩
      · have hγ'_nn : 0 ≤ outflowRate N (F' m) i := outflowRate_nonneg (hN i).le fun l _ ↦
          nonneg_of_mul_nonneg_right (hFc (m + K₀) l i) (hθ_pos m)
        have hθ_le : θ' m ≤ 1 := (feedbackPenalty_mem_Icc_of_simplex hη (hz_sim (m + K₀))).2
        rw [controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]
        linarith [hy_diag (m + K₀) i,
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hγ'_nn hθ_le) hh.le]
      · rw [controlledFlowSeq_apply, controlledFlowMatrix_apply] at hij ⊢
        have hy_le := hy_off (m + K₀) i j (pos_of_mul_pos_right hij (hθ_pos m).le)
        rw [show h * (θ' m * F' m i j / N i) = θ' m * (h * (F' m i j / N i)) by ring]
        nlinarith [hθ_ge m, hy_pos]
    have hconn' : IsKStronglyConnectedNetwork N (controlledFlowSeq θ' F') K := by
      rw [isKStronglyConnectedNetwork_iff] at hconn ⊢
      refine ⟨hconn.1, fun m ↦ (hconn.2 (m + K₀)).mono fun u v huv ↦ ?_⟩
      simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Ico] at huv ⊢
      obtain ⟨hvu, t, ⟨ht_lo, ht_hi⟩, hw_pos, hγ_pos⟩ := huv
      have hsub := Nat.sub_add_cancel (le_trans (Nat.le_add_left K₀ m) ht_lo)
      refine ⟨hvu, t - K₀, ⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [controlledFlowSeq_apply, routingWeight_controlledFlowMatrix (hθ_pos (t - K₀))]
        simpa [F', hsub] using hw_pos
      · rw [controlledFlowSeq_apply, outflowRate_controlledFlowMatrix]
        simpa [F', hsub] using mul_pos (hθ_pos (t - K₀)) hγ_pos
    obtain ⟨α, hα, hlim'⟩ := theorem1_equilibrium_convergence
      (isFlowBalanced_controlledFlow fun m i ↦ (isFlowBalanced_iff F).mp hbal (m + K₀) i) hwp'
      (hz_sim K₀) ⟨hμ.choose, hμ.choose_spec.1, fun m i ↦ hμ.choose_spec.2 (m + K₀) i⟩ hy' hconn'
    have hshift (g : PopulationProportions n → ℝ) {l : ℝ}
        (hg : Filter.Tendsto (fun m ↦ g (z' m)) Filter.atTop (nhds l)) :
        Filter.Tendsto (fun k ↦ g (z k)) Filter.atTop (nhds l) :=
      (Filter.tendsto_add_atTop_iff_nat K₀).mp ((show (fun m ↦ g (z' m)) = fun m ↦ g (z (m + K₀))
        from funext fun m ↦ by rw [hz'_eq]) ▸ hg)
    exact ⟨α, hα, fun i ↦ ⟨hshift (fun w ↦ w.s i) (hlim' i).1, hshift (fun w ↦ w.e i)
      (hlim' i).2.1, hshift (fun w ↦ w.x i) (hlim' i).2.2.1, hshift (fun w ↦ w.r i)
      (hlim' i).2.2.2⟩⟩

/-- Joint intended-domain non-vacuity witness showing that ALL hypotheses of
`proposition1_feedback_static_bound` and `theorem1_feedback_equilibrium_convergence` hold
simultaneously on a heterogeneous `2`-node network (`N = ![10, 20]`, `η = 2`) with active seed. -/
theorem exists_feedbackControlled_subthreshold_network :
    ∃ (h η : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ) (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (px : ℕ → Fin 2 → ℝ) (z₀ : PopulationProportions 2) (Xmax : ℝ) (K : ℕ),
      N = ![10, 20] ∧ η = 2 ∧ 0 < η ∧ 0 < h ∧ (∀ i, 0 < N i) ∧
      (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧ IsFlowBalanced F ∧
      (∀ k i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i) ∧
      (∀ k i, 0 ≤ px k i ∧ px k i ≤ outflowRate N (F k) i ∧ outflowRate N (F k) i ≤ 1) ∧
      IsSimplexState z₀ ∧ (∃ i : Fin 2, z₀.x i ∈ Set.Ioc 0 1 ∨ z₀.e i ∈ Set.Ioc 0 1) ∧
      Xmax ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ i, z₀.x i ≤ Xmax) ∧
      (∀ k i, σ k i * (1 - Xmax) + outflowRate N (F k) i * Xmax ≤ (δ k i + px k i) * Xmax) ∧
      (∀ k i, h * (δ k i + px k i + σ k i) ≤ 1 ∧
        let pMax := px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)
        h * (β k i + pMax) ≤ 1 ∧ h * (σ k i + pMax) ≤ 1 ∧ h * (δ k i + pMax) ≤ 1) ∧
      IsWellPosedParams h N β σ δ
        (controlledFlowSeq (feedbackPenaltySeq h N β σ δ F px η z₀) F)
        (controlledProbSeq (feedbackPenaltySeq h N β σ δ F px η z₀) px) z₀ ∧
      IsKStronglyConnectedNetwork N F K ∧
      (∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i) ∧
      (∃ y : ℝ, 0 < y ∧ (∀ k i, y ≤ 1 - h * outflowRate N (F k) i) ∧
        (∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i))) := by
  let h : ℝ := 1 / 2; let η : ℝ := 2; let N : Fin 2 → ℝ := ![10, 20]
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2; let px : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 20
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
  let Xmax : ℝ := 1 / 2
  let z₀ : PopulationProportions 2 :=
    { s := ![1 / 2, 1 / 2], e := ![1 / 4, 0], x := ![1 / 4, 0], r := ![0, 1 / 2] }
  have hN : ∀ i : Fin 2, 0 < N i := fun i ↦ by fin_cases i <;> norm_num [N]
  have hF : ∀ k (i j : Fin 2), 0 ≤ F k i j := fun _ i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [F]
  have hdiag : ∀ k (i : Fin 2), F k i i = 0 := fun _ _ ↦ by simp [F]
  have hbal : IsFlowBalanced F := fun _ i ↦ by fin_cases i <;> simp [F]
  have hγ : ∀ k (i : Fin 2), outflowRate N (F k) i = if i = 0 then 1 / 10 else 1 / 20 :=
    fun _ i ↦ by fin_cases i <;> simp [outflowRate_apply, F, N]
  have hpx_bd : ∀ k (i : Fin 2), 0 ≤ px k i ∧ px k i ≤ outflowRate N (F k) i ∧
      outflowRate N (F k) i ≤ 1 := fun k i ↦ by
    rw [hγ k i]; fin_cases i <;> simp [px] <;> norm_num
  have hz₀ : IsSimplexState z₀ := fun i ↦ by
    fin_cases i <;> simp [nodeMass_apply, z₀] <;> norm_num
  have hdrift : ∀ k (i : Fin 2), σ k i * (1 - Xmax) + outflowRate N (F k) i * Xmax ≤
      (δ k i + px k i) * Xmax := fun k i ↦ by
    rw [hγ k i]; fin_cases i <;> simp [σ, δ, px, Xmax] <;> norm_num
  have hstep_bd : ∀ k (i : Fin 2), h * (δ k i + px k i + σ k i) ≤ 1 ∧
      let pMax := px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)
      h * (β k i + pMax) ≤ 1 ∧ h * (σ k i + pMax) ≤ 1 ∧ h * (δ k i + pMax) ≤ 1 := fun k i ↦ by
    rw [hγ k i]; fin_cases i <;> simp [h, β, σ, δ, px, Xmax] <;> norm_num
  have hwp := (proposition1_feedback_static_bound (h := h) (η := η) (by norm_num [η])
    (by norm_num [h]) hN hF hdiag hbal (fun _ _ ↦ by norm_num [β]) (fun _ _ ↦ by norm_num [δ])
    (fun _ _ ↦ by norm_num [σ]) hpx_bd hz₀ ⟨by norm_num [Xmax], by norm_num [Xmax]⟩
    (fun i ↦ by fin_cases i <;> simp [z₀, Xmax]; norm_num) hdrift hstep_bd).2.2.2
  have hconn : IsKStronglyConnectedNetwork N F 1 := by
    rw [isKStronglyConnectedNetwork_iff_pos_flow hN hF]; refine ⟨le_rfl, fun k u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact .refl | exact .single ⟨by decide, k,
      Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩, by simp [F]⟩
  exact ⟨h, η, N, β, σ, δ, F, px, z₀, Xmax, 1, rfl, rfl, by norm_num [η], by norm_num [h], hN,
    hF, hdiag, hbal, fun _ _ ↦ ⟨by norm_num [β], by norm_num [δ], by norm_num [σ]⟩, hpx_bd, hz₀,
    ⟨0, Or.inl ⟨by norm_num [z₀], by norm_num [z₀]⟩⟩, ⟨by norm_num [Xmax], by norm_num [Xmax]⟩,
    fun i ↦ by fin_cases i <;> simp [z₀, Xmax]; norm_num, hdrift, hstep_bd, hwp, hconn,
    ⟨1 / 8, by norm_num, fun _ _ ↦ by norm_num [h, σ, δ]⟩,
    ⟨1 / 40, by norm_num, fun k i ↦ by rw [hγ k i]; fin_cases i <;> simp [h] <;> norm_num,
      fun k i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢ <;> norm_num [h, N]⟩⟩

end FeedbackConvergenceAndNonVacuity

end Papers.arxiv_2104_07600
