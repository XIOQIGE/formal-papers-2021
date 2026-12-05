module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil Łopuszański, Jacek Miękisz, "Random
   walks with asymmetric time delays", arXiv:2104.05342 (v1), https://arxiv.org/abs/2104.05342,
   DOI: https://doi.org/10.1103/PhysRevE.105.064131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_05342.StochasticModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Step-Function Fitness Model, Spatial Reflection, and Reduced State Space

This module formalizes the setup of Section "Analytical results" (lines 162–191 and Eqs. (4a)–(4b))
of Kamil Łopuszański and Jacek Miękisz, *Random walks with asymmetric time delays*,
`arXiv:2104.05342` (`v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `stepFitnessA`, `stepFitnessB`: indicator step fitness functions (Eqs. (4a)–(4b)) approximating
  the hyperbolic-tangent fitnesses, with `[0, 1]` bounds, monotonicity, and spatial reflection
  symmetries.
* `stepRightProb`, `stepLeftProb`, `stepHistoryKernel`: single-step transition probabilities and
  Markov kernel on `History τ` at noise parameter `ω = 1`, taking values exclusively in
  `{0, 1 / 2, 1}`.
* `negHistory`: spatial reflection `x ↦ -x` on `History τ`, proving that the chain at parameter
  `-d - 1` is the exact spatial reflection of the chain at parameter `d` for every `d : ℤ` and
  `τ : ℕ`.
* `reducedStateSet`, `reducedHistorySet`, `generalInvariantBox`: the reduced state interval
  `S' = {-(d + 1), ..., d + τ + 1}` and its exact invariance under `stepHistoryKernel d τ` when
  `0 < d` and `τ ≤ 2 * d + 1` (plus the general invariant box `{-max (d + 1) (τ - d), ...,
  d + τ + 1}` for arbitrary `τ : ℕ`, and a counterexample showing `S'` fails invariance when
  `τ > 2 * d + 1`).

## Source correspondence

* Step fitness functions `f_A`, `f_B` at `ω = 1` (Eqs. (4a)–(4b)) ↦
  `stepFitnessA`, `stepFitnessB`, `stepRightProb`, `stepLeftProb`, `stepHistoryKernel`.
* Reduced state space `S' = {-(d + 1), ..., d + τ + 1}` for `d > 0` (line 191) ↦
  `reducedStateSet`, `reducedHistorySet`, `reducedHistorySet_invariant`, `generalInvariantBox`.

## Formalization Notes

* Line 191 states for `d > 0` that `S' = {-(d + 1), ..., d + τ + 1}` is invariant for general `τ`.
  While true whenever `τ ≤ 2 * d + 1` (in particular for `τ = 1` and all `d ≥ 0`), for
  `τ > 2 * d + 1` a history with `x(t - τ) > d` and `x(t) = -(d + 1)` has left-step probability
  `1 / 2` and steps to `-(d + 2) ∉ S'` (`reducedStateSet_not_invariant_of_large_delay` at `d = 1`,
  `τ = 4`). The exact invariant box for all `τ : ℕ` is `{-max (d + 1) (τ - d), ..., d + τ + 1}`
  (`generalInvariantBox_invariant`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_05342

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Step-Function Fitnesses (Eqs. 4a–4b) -/

/-- Step fitness function `f_A(x) = 1` for `x ≤ d` and `0` for `x > d` (Eq. (4a)). -/
def stepFitnessA (d : ℤ) (x : ℤ) : ℝ :=
  if x ≤ d then 1 else 0

/-- Step fitness function `f_B(x) = 0` for `x < -d` and `1` for `x ≥ -d` (Eq. (4b)). -/
def stepFitnessB (d : ℤ) (x : ℤ) : ℝ :=
  if x < -d then 0 else 1

/-- Unapplied formula for `stepFitnessA`. -/
theorem stepFitnessA_def (d : ℤ) (x : ℤ) :
    stepFitnessA d x = if x ≤ d then 1 else 0 := by
  unfold stepFitnessA
  rfl

/-- Unapplied formula for `stepFitnessB`. -/
theorem stepFitnessB_def (d : ℤ) (x : ℤ) :
    stepFitnessB d x = if x < -d then 0 else 1 := by
  unfold stepFitnessB
  rfl

@[simp]
theorem stepFitnessA_of_le {d x : ℤ} (h : x ≤ d) : stepFitnessA d x = 1 := by
  simp [stepFitnessA, h]

@[simp]
theorem stepFitnessA_of_gt {d x : ℤ} (h : d < x) : stepFitnessA d x = 0 := by
  simp [stepFitnessA, not_le.mpr h]

@[simp]
theorem stepFitnessB_of_lt {d x : ℤ} (h : x < -d) : stepFitnessB d x = 0 := by
  simp [stepFitnessB, h]

@[simp]
theorem stepFitnessB_of_ge {d x : ℤ} (h : -d ≤ x) : stepFitnessB d x = 1 := by
  simp [stepFitnessB, not_lt.mpr h]

/-- `stepFitnessA` takes values in `[0, 1]`. -/
theorem stepFitnessA_nonneg_le_one (d x : ℤ) :
    0 ≤ stepFitnessA d x ∧ stepFitnessA d x ≤ 1 := by
  by_cases h : x ≤ d
  · simp [h]
  · simp [not_le.mp h]

/-- `stepFitnessB` takes values in `[0, 1]`. -/
theorem stepFitnessB_nonneg_le_one (d x : ℤ) :
    0 ≤ stepFitnessB d x ∧ stepFitnessB d x ≤ 1 := by
  by_cases h : x < -d
  · simp [h]
  · simp [not_lt.mp h]

/-- `stepFitnessA d` is antitone on `ℤ`. -/
theorem stepFitnessA_antitone (d : ℤ) : Antitone (stepFitnessA d) := by
  intro x y hxy
  by_cases hy : y ≤ d
  · have hx : x ≤ d := le_trans hxy hy
    simp [hx, hy]
  · simp only [stepFitnessA_of_gt (not_le.mp hy)]
    exact (stepFitnessA_nonneg_le_one d x).1

/-- `stepFitnessB d` is monotone on `ℤ`. -/
theorem stepFitnessB_monotone (d : ℤ) : Monotone (stepFitnessB d) := by
  intro x y hxy
  by_cases hx : x < -d
  · simp only [stepFitnessB_of_lt hx]
    exact (stepFitnessB_nonneg_le_one d y).1
  · have hy : -d ≤ y := le_trans (not_lt.mp hx) hxy
    simp [not_lt.mp hx, hy]

/-- Spatial reflection at fixed `d` relates `stepFitnessA` and `stepFitnessB`:
`f_A(-x) = f_B(x)`. -/
theorem stepFitnessA_neg_eq_stepFitnessB (d x : ℤ) :
    stepFitnessA d (-x) = stepFitnessB d x := by
  by_cases hx : x < -d
  · have hnx : d < -x := by omega
    simp [hx, hnx]
  · have hge : -d ≤ x := not_lt.mp hx
    have hnx : -x ≤ d := by omega
    simp [hge, hnx]

/-- Shifting `d ↦ -d - 1` and reflecting `x ↦ -x` complements `stepFitnessA`. -/
theorem stepFitnessA_neg_sub_one_neg (d x : ℤ) :
    stepFitnessA (-d - 1) (-x) = 1 - stepFitnessA d x := by
  by_cases hx : x ≤ d
  · have hnx : -d - 1 < -x := by omega
    simp [hx, hnx]
  · have hgt : d < x := not_le.mp hx
    have hnx : -x ≤ -d - 1 := by omega
    simp [hgt, hnx]

/-- Shifting `d ↦ -d - 1` and reflecting `x ↦ -x` complements `stepFitnessB`. -/
theorem stepFitnessB_neg_sub_one_neg (d x : ℤ) :
    stepFitnessB (-d - 1) (-x) = 1 - stepFitnessB d x := by
  by_cases hx : x < -d
  · have hnx : -(-d - 1) ≤ -x := by omega
    rw [stepFitnessB_of_ge hnx, stepFitnessB_of_lt hx]
    ring
  · have hge : -d ≤ x := not_lt.mp hx
    have hnx : -x < -(-d - 1) := by omega
    rw [stepFitnessB_of_lt hnx, stepFitnessB_of_ge hge]
    ring

/-! ### Step-Function Transition Probabilities and Markov Kernel at `ω = 1` -/

/-- Right-step transition probability at `ω = 1` for the step fitness functions (line 163). -/
def stepRightProb (d : ℤ) {τ : ℕ} (h : History τ) : ℝ :=
  rightProb (stepFitnessA d) (stepFitnessB d) 1 h

/-- Left-step transition probability at `ω = 1` for the step fitness functions. -/
def stepLeftProb (d : ℤ) {τ : ℕ} (h : History τ) : ℝ :=
  leftProb (stepFitnessA d) (stepFitnessB d) 1 h

/-- Unapplied formula for `stepRightProb`. -/
theorem stepRightProb_def (d : ℤ) {τ : ℕ} (h : History τ) :
    stepRightProb d h =
      1 / 2 + (stepFitnessA d (h.1 0) - stepFitnessB d (h.1 (Fin.last τ))) / 2 := by
  unfold stepRightProb
  rw [rightProb_def]
  ring

/-- Unapplied formula for `stepLeftProb`. -/
theorem stepLeftProb_def (d : ℤ) {τ : ℕ} (h : History τ) :
    stepLeftProb d h = 1 - stepRightProb d h := by
  unfold stepLeftProb stepRightProb
  exact leftProb_def _ _ _ _

@[simp]
theorem stepRightProb_add_stepLeftProb (d : ℤ) {τ : ℕ} (h : History τ) :
    stepRightProb d h + stepLeftProb d h = 1 :=
  rightProb_add_leftProb _ _ _ _

theorem stepRightProb_eq_one {d : ℤ} {τ : ℕ} {h : History τ}
    (h0 : h.1 0 ≤ d) (hlast : h.1 (Fin.last τ) < -d) :
    stepRightProb d h = 1 := by
  rw [stepRightProb_def, stepFitnessA_of_le h0, stepFitnessB_of_lt hlast]
  norm_num

theorem stepLeftProb_eq_zero_of_stepRightProb_eq_one {d : ℤ} {τ : ℕ} {h : History τ}
    (h0 : h.1 0 ≤ d) (hlast : h.1 (Fin.last τ) < -d) :
    stepLeftProb d h = 0 := by
  rw [stepLeftProb_def, stepRightProb_eq_one h0 hlast]
  norm_num

theorem stepRightProb_eq_zero {d : ℤ} {τ : ℕ} {h : History τ}
    (h0 : d < h.1 0) (hlast : -d ≤ h.1 (Fin.last τ)) :
    stepRightProb d h = 0 := by
  rw [stepRightProb_def, stepFitnessA_of_gt h0, stepFitnessB_of_ge hlast]
  norm_num

theorem stepLeftProb_eq_one_of_stepRightProb_eq_zero {d : ℤ} {τ : ℕ} {h : History τ}
    (h0 : d < h.1 0) (hlast : -d ≤ h.1 (Fin.last τ)) :
    stepLeftProb d h = 1 := by
  rw [stepLeftProb_def, stepRightProb_eq_zero h0 hlast]
  norm_num

theorem stepRightProb_eq_half_of_le_ge {d : ℤ} {τ : ℕ} {h : History τ}
    (h0 : h.1 0 ≤ d) (hlast : -d ≤ h.1 (Fin.last τ)) :
    stepRightProb d h = 1 / 2 := by
  rw [stepRightProb_def, stepFitnessA_of_le h0, stepFitnessB_of_ge hlast]
  norm_num

theorem stepRightProb_eq_half_of_gt_lt {d : ℤ} {τ : ℕ} {h : History τ}
    (h0 : d < h.1 0) (hlast : h.1 (Fin.last τ) < -d) :
    stepRightProb d h = 1 / 2 := by
  rw [stepRightProb_def, stepFitnessA_of_gt h0, stepFitnessB_of_lt hlast]
  norm_num

/-- At `ω = 1`, `stepRightProb d h` takes values exclusively in `{0, 1 / 2, 1}` (line 163). -/
theorem stepRightProb_mem_zero_half_one (d : ℤ) {τ : ℕ} (h : History τ) :
    stepRightProb d h = 0 ∨ stepRightProb d h = 1 / 2 ∨ stepRightProb d h = 1 := by
  by_cases h0 : h.1 0 ≤ d <;> by_cases hlast : h.1 (Fin.last τ) < -d
  · exact Or.inr (Or.inr (stepRightProb_eq_one h0 hlast))
  · exact Or.inr (Or.inl (stepRightProb_eq_half_of_le_ge h0 (not_lt.mp hlast)))
  · exact Or.inr (Or.inl (stepRightProb_eq_half_of_gt_lt (not_le.mp h0) hlast))
  · exact Or.inl (stepRightProb_eq_zero (not_le.mp h0) (not_lt.mp hlast))

private theorem omega_one_bounds : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 :=
  ⟨zero_le_one, le_refl 1⟩

/-- Higher-order Markov kernel on `History τ` for step fitness functions at `ω = 1`. -/
def stepHistoryKernel (d : ℤ) (τ : ℕ) : Kernel (History τ) (History τ) :=
  historyKernel (stepFitnessA d) (stepFitnessB d) 1
    (stepFitnessA_nonneg_le_one d) (stepFitnessB_nonneg_le_one d) omega_one_bounds τ

instance (d : ℤ) (τ : ℕ) : IsMarkovKernel (stepHistoryKernel d τ) := by
  unfold stepHistoryKernel
  infer_instance

@[simp]
theorem stepHistoryKernel_apply_stepRight (d : ℤ) (τ : ℕ) (h : History τ) :
    stepHistoryKernel d τ h {stepRight h} = ENNReal.ofReal (stepRightProb d h) :=
  historyKernel_apply_stepRight _ _ _ _ _ _ _ _

@[simp]
theorem stepHistoryKernel_apply_stepLeft (d : ℤ) (τ : ℕ) (h : History τ) :
    stepHistoryKernel d τ h {stepLeft h} = ENNReal.ofReal (stepLeftProb d h) :=
  historyKernel_apply_stepLeft _ _ _ _ _ _ _ _

theorem stepHistoryKernel_apply_eq_zero_of_ne (d : ℤ) (τ : ℕ) {h h' : History τ}
    (hneR : h' ≠ stepRight h) (hneL : h' ≠ stepLeft h) :
    stepHistoryKernel d τ h {h'} = 0 :=
  historyKernel_apply_eq_zero_of_ne _ _ _ _ _ _ _ hneR hneL

/-! ### Spatial Reflection Symmetry under `(d, x) ↦ (-d - 1, -x)` -/

/-- Spatial reflection `x ↦ -x` on consistent walk histories. -/
def negHistory {τ : ℕ} (h : History τ) : History τ :=
  ⟨fun i => -h.1 i, fun i => by
    rw [show -h.1 i.succ - -h.1 i.castSucc = -(h.1 i.succ - h.1 i.castSucc) by ring, abs_neg]
    exact h.2 i⟩

@[simp]
theorem negHistory_apply {τ : ℕ} (h : History τ) (i : Fin (τ + 1)) :
    (negHistory h).1 i = -h.1 i := by
  unfold negHistory
  rfl

@[simp]
theorem negHistory_negHistory {τ : ℕ} (h : History τ) :
    negHistory (negHistory h) = h := by
  ext i
  simp

/-- Involution equivalence `History τ ≃ History τ` given by spatial reflection. -/
def negHistoryEquiv (τ : ℕ) : History τ ≃ History τ where
  toFun := negHistory
  invFun := negHistory
  left_inv := negHistory_negHistory
  right_inv := negHistory_negHistory

@[simp]
theorem negHistoryEquiv_apply {τ : ℕ} (h : History τ) : negHistoryEquiv τ h = negHistory h := by
  simp [negHistoryEquiv]

@[simp]
theorem negHistory_stepRight {τ : ℕ} (h : History τ) :
    negHistory (stepRight h) = stepLeft (negHistory h) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [negHistory_apply]; ring
  · intro j
    simp [negHistory_apply]

@[simp]
theorem negHistory_stepLeft {τ : ℕ} (h : History τ) :
    negHistory (stepLeft h) = stepRight (negHistory h) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [negHistory_apply]; ring
  · intro j
    simp [negHistory_apply]

/-- Reflecting `h ↦ -h` and shifting `d ↦ -d - 1` swaps `stepRightProb` and `stepLeftProb`. -/
theorem stepRightProb_neg_sub_one (d : ℤ) {τ : ℕ} (h : History τ) :
    stepRightProb (-d - 1) (negHistory h) = stepLeftProb d h := by
  rw [stepRightProb_def, stepLeftProb_def, stepRightProb_def]
  simp only [negHistory_apply, stepFitnessA_neg_sub_one_neg, stepFitnessB_neg_sub_one_neg]
  ring

theorem stepLeftProb_neg_sub_one (d : ℤ) {τ : ℕ} (h : History τ) :
    stepLeftProb (-d - 1) (negHistory h) = stepRightProb d h := by
  rw [stepLeftProb_def, stepRightProb_neg_sub_one, stepLeftProb_def]
  ring

/-- Pushing forward an invariant measure of `stepHistoryKernel d τ` along `negHistory` yields an
invariant measure of `stepHistoryKernel (-d - 1) τ`. -/
theorem stepHistoryKernel_invariant_map_negHistory {d : ℤ} {τ : ℕ} {πh : Measure (History τ)}
    (hinv : (stepHistoryKernel d τ).Invariant πh) :
    (stepHistoryKernel (-d - 1) τ).Invariant (πh.map negHistory) := by
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton] at hinv ⊢
  intro y
  have hmap : ∀ z : History τ, (πh.map negHistory) {z} = πh {negHistory z} := by
    intro z
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hw => by rw [← hw, negHistory_negHistory],
      fun hw => by rw [hw, negHistory_negHistory]⟩
  simp_rw [hmap]
  rw [← (negHistoryEquiv τ).tsum_eq]
  have hmain := hinv (negHistory y)
  rw [← hmain]
  refine tsum_congr fun h => ?_
  dsimp [negHistoryEquiv]
  rw [negHistory_negHistory]
  congr 1
  by_cases hR : y = stepRight (negHistory h)
  · subst hR
    have hL : negHistory (stepRight (negHistory h)) = stepLeft h := by simp
    rw [hL, stepHistoryKernel_apply_stepRight, stepHistoryKernel_apply_stepLeft,
      stepRightProb_neg_sub_one]
  · by_cases hL : y = stepLeft (negHistory h)
    · subst hL
      have hR' : negHistory (stepLeft (negHistory h)) = stepRight h := by simp
      rw [hR', stepHistoryKernel_apply_stepLeft, stepHistoryKernel_apply_stepRight,
        stepLeftProb_neg_sub_one]
    · have hneR : negHistory y ≠ stepRight h := by
        intro heq
        apply hL
        calc
          y = negHistory (negHistory y) := (negHistory_negHistory y).symm
          _ = negHistory (stepRight h) := by rw [heq]
          _ = stepLeft (negHistory h) := negHistory_stepRight h
      have hneL : negHistory y ≠ stepLeft h := by
        intro heq
        apply hR
        calc
          y = negHistory (negHistory y) := (negHistory_negHistory y).symm
          _ = negHistory (stepLeft h) := by rw [heq]
          _ = stepRight (negHistory h) := negHistory_stepLeft h
      rw [stepHistoryKernel_apply_eq_zero_of_ne (-d - 1) τ hR hL,
        stepHistoryKernel_apply_eq_zero_of_ne d τ hneR hneL]

/-- Spatial reflection negates the expected physical position of any history distribution. -/
theorem expectedPosition_stateMarginal_map_negHistory {τ : ℕ} (πh : Measure (History τ)) :
    expectedPosition (stateMarginal (πh.map negHistory)) =
      -expectedPosition (stateMarginal πh) := by
  have hmarg : stateMarginal (πh.map negHistory) = (stateMarginal πh).map Neg.neg := by
    simp only [stateMarginal_def]
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  simp only [expectedPosition_def]
  rw [hmarg,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp [integral_neg]

/-! ### Reduced State Space `S'` and Invariant Boxes (Line 191) -/

/-- Reduced physical state space `S' = {-(d + 1), ..., d + τ + 1}` (line 191). -/
def reducedStateSet (d : ℤ) (τ : ℕ) : Set ℤ :=
  Set.Icc (-(d + 1)) (d + (τ : ℤ) + 1)

@[simp]
theorem mem_reducedStateSet_iff {d : ℤ} {τ : ℕ} {x : ℤ} :
    x ∈ reducedStateSet d τ ↔ -(d + 1) ≤ x ∧ x ≤ d + (τ : ℤ) + 1 :=
  Iff.rfl

/-- Histories whose entries all lie in `reducedStateSet d τ`. -/
def reducedHistorySet (d : ℤ) (τ : ℕ) : Set (History τ) :=
  { h | ∀ i : Fin (τ + 1), h.1 i ∈ reducedStateSet d τ }

@[simp]
theorem mem_reducedHistorySet_iff {d : ℤ} {τ : ℕ} {h : History τ} :
    h ∈ reducedHistorySet d τ ↔ ∀ i : Fin (τ + 1), h.1 i ∈ reducedStateSet d τ :=
  Iff.rfl

/-- General invariant physical box `{-max (d + 1) (τ - d), ..., d + τ + 1}` valid for all `d > 0`
and all `τ : ℕ`. -/
def generalInvariantBox (d : ℤ) (τ : ℕ) : Set ℤ :=
  Set.Icc (-max (d + 1) ((τ : ℤ) - d)) (d + (τ : ℤ) + 1)

private theorem history_last_sub_zero_abs_le {τ : ℕ} (h : History τ) :
    |h.1 (Fin.last τ) - h.1 0| ≤ (τ : ℤ) := by
  suffices hstep : ∀ k (hk : k ≤ τ),
      |h.1 ⟨k, Nat.lt_succ_of_le hk⟩ - h.1 0| ≤ (k : ℤ) from
    hstep τ (le_refl τ)
  intro k hk
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (τ + 1)) = 0 := Fin.ext rfl
    rw [h0, sub_self, abs_zero]
    rfl
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    let i : Fin τ := ⟨k, hk⟩
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (τ + 1)) = i.castSucc :=
      Fin.ext rfl
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (τ + 1)) = i.succ := Fin.ext rfl
    have hstepEq : h.1 ⟨k + 1, Nat.lt_succ_of_le hk⟩ - h.1 0 =
        (h.1 i.succ - h.1 i.castSucc) +
          (h.1 ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ - h.1 0) := by
      rw [hsucc, hcast]
      ring
    calc |h.1 ⟨k + 1, Nat.lt_succ_of_le hk⟩ - h.1 0|
        = |(h.1 i.succ - h.1 i.castSucc) +
            (h.1 ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ - h.1 0)| := by rw [hstepEq]
      _ ≤ |h.1 i.succ - h.1 i.castSucc| +
            |h.1 ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ - h.1 0| := abs_add_le _ _
      _ ≤ 1 + (k : ℤ) := add_le_add (h.2 i) ihk
      _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring

/-- For any `d ≥ 0`, `τ : ℕ`, and history `h` with `h(t) = d + τ + 1`, the right-step probability is
`0`. -/
theorem stepRightProb_eq_zero_at_upper_bound {d : ℤ} (hd : 0 ≤ d) {τ : ℕ} {h : History τ}
    (htop : h.1 (Fin.last τ) = d + (τ : ℤ) + 1) :
    stepRightProb d h = 0 := by
  have hdiff := history_last_sub_zero_abs_le h
  rw [abs_le] at hdiff
  apply stepRightProb_eq_zero <;> omega

/-- For `d ≥ 0`, `τ ≤ 2 * d + 1`, and `h(t) = -(d + 1)`, the left-step probability is `0`. -/
theorem stepLeftProb_eq_zero_at_lower_bound {d : ℤ} {τ : ℕ} (hτ : (τ : ℤ) ≤ 2 * d + 1)
    {h : History τ} (hbot : h.1 (Fin.last τ) = -(d + 1)) :
    stepLeftProb d h = 0 := by
  have hdiff := history_last_sub_zero_abs_le h
  rw [abs_le] at hdiff
  apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;> omega

/-- For `0 ≤ d` and `τ ≤ 2 * d + 1`, `reducedHistorySet d τ` is closed under every positive-mass
transition of `stepHistoryKernel d τ` (line 191). -/
theorem reducedHistorySet_closed {d : ℤ} (hd : 0 ≤ d) {τ : ℕ} (hτ : (τ : ℤ) ≤ 2 * d + 1)
    {h h' : History τ} (hh : h ∈ reducedHistorySet d τ)
    (hpos : stepHistoryKernel d τ h {h'} ≠ 0) :
    h' ∈ reducedHistorySet d τ := by
  have hor : h' = stepRight h ∨ h' = stepLeft h := by
    by_contra hnot
    push Not at hnot
    exact hpos (stepHistoryKernel_apply_eq_zero_of_ne d τ hnot.1 hnot.2)
  rcases hor with rfl | rfl
  · by_cases htop : h.1 (Fin.last τ) = d + (τ : ℤ) + 1
    · exfalso
      rw [stepHistoryKernel_apply_stepRight, stepRightProb_eq_zero_at_upper_bound hd htop,
        ENNReal.ofReal_zero] at hpos
      exact hpos rfl
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [stepRight_apply_last, reducedStateSet, Set.mem_Icc]
        have hlast := hh (Fin.last τ)
        simp only [reducedStateSet, Set.mem_Icc] at hlast
        omega
      · intro j
        simpa using hh j.succ
  · by_cases hbot : h.1 (Fin.last τ) = -(d + 1)
    · exfalso
      rw [stepHistoryKernel_apply_stepLeft, stepLeftProb_eq_zero_at_lower_bound hτ hbot,
        ENNReal.ofReal_zero] at hpos
      exact hpos rfl
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [stepLeft_apply_last, reducedStateSet, Set.mem_Icc]
        have hlast := hh (Fin.last τ)
        simp only [reducedStateSet, Set.mem_Icc] at hlast
        omega
      · intro j
        simpa using hh j.succ

/-- For `0 ≤ d` and arbitrary `τ : ℕ`, the enlarged box `{-max (d + 1) (τ - d), ..., d + τ + 1}`
is closed under every positive-mass transition of `stepHistoryKernel d τ`. -/
theorem generalInvariantBox_closed {d : ℤ} (hd : 0 ≤ d) (τ : ℕ) {h h' : History τ}
    (hh : ∀ i, h.1 i ∈ generalInvariantBox d τ)
    (hpos : stepHistoryKernel d τ h {h'} ≠ 0) :
    ∀ i, h'.1 i ∈ generalInvariantBox d τ := by
  have hor : h' = stepRight h ∨ h' = stepLeft h := by
    by_contra hnot
    push Not at hnot
    exact hpos (stepHistoryKernel_apply_eq_zero_of_ne d τ hnot.1 hnot.2)
  rcases hor with rfl | rfl
  · by_cases htop : h.1 (Fin.last τ) = d + (τ : ℤ) + 1
    · exfalso
      rw [stepHistoryKernel_apply_stepRight, stepRightProb_eq_zero_at_upper_bound hd htop,
        ENNReal.ofReal_zero] at hpos
      exact hpos rfl
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [stepRight_apply_last, generalInvariantBox, Set.mem_Icc]
        have hlast := hh (Fin.last τ)
        simp only [generalInvariantBox, Set.mem_Icc] at hlast
        omega
      · intro j
        simpa using hh j.succ
  · by_cases hbot : h.1 (Fin.last τ) = -max (d + 1) ((τ : ℤ) - d)
    · exfalso
      have hdiff := history_last_sub_zero_abs_le h
      rw [abs_le] at hdiff
      have hlp : stepLeftProb d h = 0 := by
        apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;> omega
      rw [stepHistoryKernel_apply_stepLeft, hlp, ENNReal.ofReal_zero] at hpos
      exact hpos rfl
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [stepLeft_apply_last, generalInvariantBox, Set.mem_Icc]
        have hlast := hh (Fin.last τ)
        simp only [generalInvariantBox, Set.mem_Icc] at hlast
        omega
      · intro j
        simpa using hh j.succ

/-- Counterexample showing that for `d = 1` and `τ = 4 > 2 * d + 1`, `reducedStateSet 1 4` is not
invariant: starting from `(2, 1, 0, -1, -2)`, the walker steps to `(1, 0, -1, -2, -3)` with
probability `1 / 2`. -/
theorem reducedStateSet_not_invariant_of_large_delay :
    let h : History 4 := ⟨![2, 1, 0, -1, -2], fun i => by fin_cases i <;> decide⟩
    h ∈ reducedHistorySet 1 4 ∧
      stepHistoryKernel 1 4 h {stepLeft h} = ENNReal.ofReal (1 / 2) ∧
      stepLeft h ∉ reducedHistorySet 1 4 := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h, reducedStateSet]
  · rw [stepHistoryKernel_apply_stepLeft, stepLeftProb_def,
      stepRightProb_eq_half_of_gt_lt (by decide : (1 : ℤ) < h.1 0)
        (by decide : h.1 (Fin.last 4) < -(1 : ℤ))]
    norm_num
  · intro hmem
    have hlast := hmem (Fin.last 4)
    simp only [stepLeft_apply_last, reducedStateSet, Set.mem_Icc] at hlast
    have hv : h.1 (Fin.last 4) = -2 := by decide
    omega

end Papers.arxiv_2104_05342
