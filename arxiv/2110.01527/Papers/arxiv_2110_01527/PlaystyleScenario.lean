module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy C. Y. Chan, Douglas S. Fearing,
   Craig Fernandes, Stephanie Kovalchik, "A Markov process approach to untangling intention
   versus execution in tennis", arXiv:2110.01527 (v1), https://arxiv.org/abs/2110.01527. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01527.BellmanOperator

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State-Subset Execution-Error Scenarios, Starting-State Rollbacks, and Playstyle Tilts

State-subset execution-error transition kernels, court shot-type scenario sets, empirical
starting-state value rollbacks across serve and serve-return states, and conservative versus
aggressive playstyle intention distributions formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01527.scenarioTransition`,
  `Papers.arxiv_2110_01527.CourtTransientState.serveStates`,
  `Papers.arxiv_2110_01527.CourtTransientState.serveReturnStates`,
  `Papers.arxiv_2110_01527.CourtTransientState.rallyStates`,
  `Papers.arxiv_2110_01527.CourtTransientState.sideRallyStates`: state-subset execution-error
  transition kernels applying error level `ε` on a chosen subset of transient states and perfect
  execution `1` elsewhere, together with canonical serve, serve-return, rally, and ad/deuce rally
  state subsets.
- `Papers.arxiv_2110_01527.weightedServeValue`,
  `Papers.arxiv_2110_01527.weightedServeReturnValue`,
  `Papers.arxiv_2110_01527.startingStateValue`: empirical starting-state value rollbacks across
  serve states, serve-return states, and equal-weighted point starts.
- `Papers.arxiv_2110_01527.conservativeMass`,
  `Papers.arxiv_2110_01527.playstyleTiltedPMF`,
  `Papers.arxiv_2110_01527.playstyleMassScaledPMF`,
  `Papers.arxiv_2110_01527.uniformActionCategory_conservative_playstyle_fifty_percent`:
  multiplicatively weight-tilted and total-mass-scaled playstyle intention distributions (`50%`
  conservative/aggressive shifts), admissibility preservation, and strict monotonicity of
  target-style probability mass.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 5.2 and 5.3:
- Section 5.2 (Impact of particular types of execution error and `V(starting-state)`):
  `scenarioTransition`, `CourtTransientState.serveStates`,
  `CourtTransientState.serveReturnStates`, `CourtTransientState.rallyStates`,
  `CourtTransientState.sideRallyStates`, `weightedServeValue`, `weightedServeReturnValue`,
  `startingStateValue`.
- Section 5.3 (Impact of execution error on conservative vs. aggressive play styles):
  `conservativeMass`, `playstyleTiltedPMF`, `playstyleMassScaledPMF`,
  `uniformActionCategory_conservative_playstyle_fifty_percent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_01527

/-! ### 1. State-Subset Execution-Error Scenarios and Starting-State Value -/

section ScenariosAndStartingState

variable {T A : Type*}

/-- State-subset execution-error scenario transition kernel: applies execution-error transition
probabilities `P ε s a` when `s = .transient t` lies in the scenario subset `E_states ⊆ T` (e.g.,
ad serves, deuce rallies, ad rallies, all serves, all serve returns, or `Set.univ` for total
error), and applies perfect-execution transition probabilities `P 1 s a` in all other states. -/
def scenarioTransition (P : ℝ → PointState T → A → PMF (PointState T))
    (E_states : Set T) (ε : ℝ) (s : PointState T) (a : A) : PMF (PointState T) := by
  classical
  exact match s with
    | .transient t => if t ∈ E_states then P ε (.transient t) a else P 1 (.transient t) a
    | .win => P 1 .win a
    | .lose => P 1 .lose a

lemma scenarioTransition_def (P : ℝ → PointState T → A → PMF (PointState T))
    (E_states : Set T) (ε : ℝ) (s : PointState T) (a : A) :
    scenarioTransition P E_states ε s a = by
      classical
      exact match s with
        | .transient t => if t ∈ E_states then P ε (.transient t) a else P 1 (.transient t) a
        | .win => P 1 .win a
        | .lose => P 1 .lose a := by
  cases s <;> rfl

@[simp, grind =] lemma scenarioTransition_transient_of_mem
    (P : ℝ → PointState T → A → PMF (PointState T)) {E_states : Set T} (ε : ℝ) {t : T}
    (ht : t ∈ E_states) (a : A) :
    scenarioTransition P E_states ε (.transient t) a = P ε (.transient t) a := by
  classical simp [scenarioTransition_def, ht]

@[simp, grind =] lemma scenarioTransition_transient_of_notMem
    (P : ℝ → PointState T → A → PMF (PointState T)) {E_states : Set T} (ε : ℝ) {t : T}
    (ht : t ∉ E_states) (a : A) :
    scenarioTransition P E_states ε (.transient t) a = P 1 (.transient t) a := by
  classical simp [scenarioTransition_def, ht]

@[simp, grind =] lemma scenarioTransition_win (P : ℝ → PointState T → A → PMF (PointState T))
    (E_states : Set T) (ε : ℝ) (a : A) :
    scenarioTransition P E_states ε .win a = P 1 .win a := (rfl)

@[simp, grind =] lemma scenarioTransition_lose (P : ℝ → PointState T → A → PMF (PointState T))
    (E_states : Set T) (ε : ℝ) (a : A) :
    scenarioTransition P E_states ε .lose a = P 1 .lose a := (rfl)

/-- At unit error scale `ε = 1`, every state-subset scenario coincides with `P 1`. -/
@[simp, grind =] theorem scenarioTransition_one (P : ℝ → PointState T → A → PMF (PointState T))
    (E_states : Set T) : scenarioTransition P E_states 1 = P 1 := by
  ext s a s'; cases s <;> simp [scenarioTransition_def]

/-- For the empty scenario subset `E_states = ∅`, `scenarioTransition` coincides with perfect
execution `P 1` for every `ε`. -/
@[simp, grind =] theorem scenarioTransition_empty (P : ℝ → PointState T → A → PMF (PointState T))
    (ε : ℝ) : scenarioTransition P ∅ ε = P 1 := by
  ext s a s'; cases s <;> simp [scenarioTransition_def]

/-- Total-error scenario (`E_states = Set.univ`): when both `P ε` and `P 1` satisfy
`IsAbsorbingTransition`, `scenarioTransition P Set.univ ε` equals `P ε` across all states. -/
@[simp] theorem scenarioTransition_univ {P : ℝ → PointState T → A → PMF (PointState T)} {ε : ℝ}
    (hPε : IsAbsorbingTransition (P ε)) (hP1 : IsAbsorbingTransition (P 1)) :
    scenarioTransition P Set.univ ε = P ε := by
  rcases isAbsorbingTransition_iff.mp hPε with ⟨hwε, hlε⟩
  rcases isAbsorbingTransition_iff.mp hP1 with ⟨hw1, hl1⟩
  ext s a s'
  cases s with
  | transient t => simp [scenarioTransition_def]
  | win => rw [scenarioTransition_win, hw1 a, hwε a]
  | lose => rw [scenarioTransition_lose, hl1 a, hlε a]

/-- `scenarioTransition P E_states ε` inherits `IsAbsorbingTransition` from `P 1`. -/
theorem isAbsorbingTransition_scenarioTransition
    {P : ℝ → PointState T → A → PMF (PointState T)} (hP1 : IsAbsorbingTransition (P 1))
    (E_states : Set T) (ε : ℝ) :
    IsAbsorbingTransition (scenarioTransition P E_states ε) := by
  rcases isAbsorbingTransition_iff.mp hP1 with ⟨hw1, hl1⟩
  rw [isAbsorbingTransition_iff]
  exact ⟨fun a ↦ hw1 a, fun a ↦ hl1 a⟩

/-- If both `P 1` and `P ε` have positive one-step terminal (`win` or `lose`) probability on every
permissible state-action pair, then `scenarioTransition P E_states ε` is an `IsAbsorbingMDP` for
every target state subset `E_states ⊆ T`. -/
theorem isAbsorbingMDP_scenarioTransition {P : ℝ → PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} (hA : ∀ s, (A_s s).Nonempty)
    (hP1 : IsAbsorbingTransition (P 1)) (E_states : Set T) {ε : ℝ}
    (hTerm1 : ∀ t a, a ∈ A_s (.transient t) →
      P 1 (.transient t) a .win ≠ 0 ∨ P 1 (.transient t) a .lose ≠ 0)
    (hTermε : ∀ t a, a ∈ A_s (.transient t) →
      P ε (.transient t) a .win ≠ 0 ∨ P ε (.transient t) a .lose ≠ 0) :
    IsAbsorbingMDP (scenarioTransition P E_states ε) A_s := by
  refine isAbsorbingMDP_of_pos_terminal hA
    (isAbsorbingTransition_scenarioTransition hP1 E_states ε) fun t a ha ↦ ?_
  by_cases ht : t ∈ E_states
  · simpa [scenarioTransition_transient_of_mem P ε ht a] using hTermε t a ha
  · simpa [scenarioTransition_transient_of_notMem P ε ht a] using hTerm1 t a ha

/-- Empirical starting-state weighted value across serve states:
$\sum_{t \in T} w_{\mathrm{serve}}(t)\,V(\mathrm{transient}(t))$. -/
def weightedServeValue [Fintype T] (wServe : PMF T) (V : PointState T → ℝ) : ℝ :=
  ∑ t : T, (wServe t).toReal * V (.transient t)

lemma weightedServeValue_def [Fintype T] (wServe : PMF T) (V : PointState T → ℝ) :
    weightedServeValue wServe V = ∑ t : T, (wServe t).toReal * V (.transient t) := (rfl)

@[simp, grind =] lemma weightedServeValue_apply [Fintype T] (wServe : PMF T)
    (V : PointState T → ℝ) :
    weightedServeValue wServe V = ∑ t : T, (wServe t).toReal * V (.transient t) := (rfl)

theorem weightedServeValue_mono [Fintype T] (wServe : PMF T) {V₁ V₂ : PointState T → ℝ}
    (hV : ∀ t : T, V₁ (.transient t) ≤ V₂ (.transient t)) :
    weightedServeValue wServe V₁ ≤ weightedServeValue wServe V₂ := by
  rw [weightedServeValue_def, weightedServeValue_def]
  exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hV t) ENNReal.toReal_nonneg

theorem weightedServeValue_bounds [Fintype T] (wServe : PMF T) {V : PointState T → ℝ}
    (hV0 : ∀ t : T, 0 ≤ V (.transient t)) (hV1 : ∀ t : T, V (.transient t) ≤ 1) :
    0 ≤ weightedServeValue wServe V ∧ weightedServeValue wServe V ≤ 1 := by
  rw [weightedServeValue_def]
  exact ⟨Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg (hV0 t),
    wServe.sum_toReal_mul_le Finset.univ zero_le_one fun t _ ↦ hV1 t⟩

/-- Empirical starting-state weighted value across serve-return states:
$\sum_{t \in T} w_{\mathrm{return}}(t)\,V(\mathrm{transient}(t))$. -/
def weightedServeReturnValue [Fintype T] (wReturn : PMF T) (V : PointState T → ℝ) : ℝ :=
  ∑ t : T, (wReturn t).toReal * V (.transient t)

lemma weightedServeReturnValue_def [Fintype T] (wReturn : PMF T) (V : PointState T → ℝ) :
    weightedServeReturnValue wReturn V = ∑ t : T, (wReturn t).toReal * V (.transient t) := (rfl)

@[simp, grind =] lemma weightedServeReturnValue_apply [Fintype T] (wReturn : PMF T)
    (V : PointState T → ℝ) :
    weightedServeReturnValue wReturn V = ∑ t : T, (wReturn t).toReal * V (.transient t) := (rfl)

theorem weightedServeReturnValue_mono [Fintype T] (wReturn : PMF T) {V₁ V₂ : PointState T → ℝ}
    (hV : ∀ t : T, V₁ (.transient t) ≤ V₂ (.transient t)) :
    weightedServeReturnValue wReturn V₁ ≤ weightedServeReturnValue wReturn V₂ := by
  rw [weightedServeReturnValue_def, weightedServeReturnValue_def]
  exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hV t) ENNReal.toReal_nonneg

theorem weightedServeReturnValue_bounds [Fintype T] (wReturn : PMF T) {V : PointState T → ℝ}
    (hV0 : ∀ t : T, 0 ≤ V (.transient t)) (hV1 : ∀ t : T, V (.transient t) ≤ 1) :
    0 ≤ weightedServeReturnValue wReturn V ∧ weightedServeReturnValue wReturn V ≤ 1 := by
  rw [weightedServeReturnValue_def]
  exact ⟨Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg (hV0 t),
    wReturn.sum_toReal_mul_le Finset.univ zero_le_one fun t _ ↦ hV1 t⟩

/-- Catch-all starting-state value $V(\text{starting-state})$ averaging the empirical serve
starting value and serve-return starting value under equal server/returner probability `1 / 2`. -/
def startingStateValue [Fintype T] (wServe wReturn : PMF T) (V : PointState T → ℝ) : ℝ :=
  (weightedServeValue wServe V + weightedServeReturnValue wReturn V) / 2

lemma startingStateValue_def [Fintype T] (wServe wReturn : PMF T) (V : PointState T → ℝ) :
    startingStateValue wServe wReturn V =
      (weightedServeValue wServe V + weightedServeReturnValue wReturn V) / 2 := (rfl)

@[simp, grind =] lemma startingStateValue_apply [Fintype T] (wServe wReturn : PMF T)
    (V : PointState T → ℝ) :
    startingStateValue wServe wReturn V =
      ((∑ t : T, (wServe t).toReal * V (.transient t)) +
        ∑ t : T, (wReturn t).toReal * V (.transient t)) / 2 := (rfl)

theorem startingStateValue_mono [Fintype T] (wServe wReturn : PMF T)
    {V₁ V₂ : PointState T → ℝ} (hV : ∀ t : T, V₁ (.transient t) ≤ V₂ (.transient t)) :
    startingStateValue wServe wReturn V₁ ≤ startingStateValue wServe wReturn V₂ := by
  rw [startingStateValue_def, startingStateValue_def]
  linarith [weightedServeValue_mono wServe hV, weightedServeReturnValue_mono wReturn hV]

theorem startingStateValue_bounds [Fintype T] (wServe wReturn : PMF T)
    {V : PointState T → ℝ} (hV0 : ∀ t : T, 0 ≤ V (.transient t))
    (hV1 : ∀ t : T, V (.transient t) ≤ 1) :
    0 ≤ startingStateValue wServe wReturn V ∧ startingStateValue wServe wReturn V ≤ 1 := by
  rw [startingStateValue_def]
  have hs := weightedServeValue_bounds wServe hV0 hV1
  have hr := weightedServeReturnValue_bounds wReturn hV0 hV1
  exact ⟨by linarith, by linarith⟩

end ScenariosAndStartingState

/-! ### 2. Canonical Tennis Shot-Type and Court-Side Scenario Subsets -/

/-- Transient court states in which Player A is about to hit a serve (`ω = .serve`). -/
def CourtTransientState.serveStates : Set CourtTransientState :=
  {s | s.shotType = .serve}

/-- Definitional unfolding of `CourtTransientState.serveStates`. -/
lemma CourtTransientState.serveStates_def :
    CourtTransientState.serveStates = {s | s.shotType = .serve} := (rfl)

/-- Membership characterization for `CourtTransientState.serveStates`. -/
@[simp, grind =]
lemma CourtTransientState.mem_serveStates_iff {s : CourtTransientState} :
    s ∈ CourtTransientState.serveStates ↔ s.shotType = .serve := Iff.rfl

/-- Transient court states in which Player A is about to hit a serve return (`ω = .serveReturn`). -/
def CourtTransientState.serveReturnStates : Set CourtTransientState :=
  {s | s.shotType = .serveReturn}

/-- Definitional unfolding of `CourtTransientState.serveReturnStates`. -/
lemma CourtTransientState.serveReturnStates_def :
    CourtTransientState.serveReturnStates = {s | s.shotType = .serveReturn} := (rfl)

/-- Membership characterization for `CourtTransientState.serveReturnStates`. -/
@[simp, grind =]
lemma CourtTransientState.mem_serveReturnStates_iff {s : CourtTransientState} :
    s ∈ CourtTransientState.serveReturnStates ↔ s.shotType = .serveReturn := Iff.rfl

/-- Transient court states in which Player A is about to hit a rally shot (`ω = .rally`). -/
def CourtTransientState.rallyStates : Set CourtTransientState :=
  {s | s.shotType = .rally}

/-- Definitional unfolding of `CourtTransientState.rallyStates`. -/
lemma CourtTransientState.rallyStates_def :
    CourtTransientState.rallyStates = {s | s.shotType = .rally} := (rfl)

/-- Membership characterization for `CourtTransientState.rallyStates`. -/
@[simp, grind =]
lemma CourtTransientState.mem_rallyStates_iff {s : CourtTransientState} :
    s ∈ CourtTransientState.rallyStates ↔ s.shotType = .rally := Iff.rfl

/-- Serve, serve-return, and rally transient state sets partition `CourtTransientState`. -/
theorem CourtTransientState.serve_serveReturn_rally_partition :
    Disjoint CourtTransientState.serveStates CourtTransientState.serveReturnStates ∧
      Disjoint CourtTransientState.serveStates CourtTransientState.rallyStates ∧
      Disjoint CourtTransientState.serveReturnStates CourtTransientState.rallyStates ∧
      CourtTransientState.serveStates ∪ CourtTransientState.serveReturnStates ∪
        CourtTransientState.rallyStates = Set.univ := by
  refine ⟨Set.disjoint_left.mpr fun s h1 h2 ↦ ?_, Set.disjoint_left.mpr fun s h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun s h1 h2 ↦ ?_, ?_⟩
  · rw [mem_serveStates_iff] at h1; rw [mem_serveReturnStates_iff] at h2; rw [h1] at h2; cases h2
  · rw [mem_serveStates_iff] at h1; rw [mem_rallyStates_iff] at h2; rw [h1] at h2; cases h2
  · rw [mem_serveReturnStates_iff] at h1; rw [mem_rallyStates_iff] at h2; rw [h1] at h2; cases h2
  · ext s; cases hs : s.shotType <;> simp [hs]

/-- Rally states originating from a given court side (`ad` or `deuce`) under a cell-side assignment
`cellSide : PlayerACell → CourtSide`, regardless of proximity to the net. -/
def CourtTransientState.sideRallyStates (cellSide : PlayerACell → CourtSide)
    (side : CourtSide) : Set CourtTransientState :=
  {s | s.shotType = .rally ∧ cellSide s.sigmaA = side}

/-- Definitional unfolding of `CourtTransientState.sideRallyStates`. -/
lemma CourtTransientState.sideRallyStates_def (cellSide : PlayerACell → CourtSide)
    (side : CourtSide) :
    CourtTransientState.sideRallyStates cellSide side =
      {s | s.shotType = .rally ∧ cellSide s.sigmaA = side} := (rfl)

/-- Membership characterization for `CourtTransientState.sideRallyStates`. -/
@[simp, grind =]
lemma CourtTransientState.mem_sideRallyStates_iff {cellSide : PlayerACell → CourtSide}
    {side : CourtSide} {s : CourtTransientState} :
    s ∈ CourtTransientState.sideRallyStates cellSide side ↔
      s.shotType = .rally ∧ cellSide s.sigmaA = side := Iff.rfl

/-- Ad and deuce rally state subsets are disjoint and partition
`CourtTransientState.rallyStates`. -/
theorem CourtTransientState.ad_deuce_sideRallyStates_partition
    (cellSide : PlayerACell → CourtSide) :
    Disjoint (CourtTransientState.sideRallyStates cellSide .ad)
        (CourtTransientState.sideRallyStates cellSide .deuce) ∧
      CourtTransientState.sideRallyStates cellSide .ad ∪
        CourtTransientState.sideRallyStates cellSide .deuce =
          CourtTransientState.rallyStates := by
  refine ⟨Set.disjoint_left.mpr fun s h1 h2 ↦ ?_, ?_⟩
  · have h := h1.2.symm.trans h2.2; cases h
  · ext s
    simp only [Set.mem_union, mem_sideRallyStates_iff, mem_rallyStates_iff]
    cases cellSide s.sigmaA <;> tauto

/-! ### 3. Playstyle Intention Distributions -/

section PlaystyleDistributions

/-- Unnormalized weight of action `a` when multiplying target-style actions (`isTarget a = true`)
by `1 + α` (e.g. `α = 1 / 2` for `50%` higher conservative or aggressive propensity). -/
def playstyleTiltWeight {A : Type*} (isTarget : A → Bool) (α : ℝ) (p : PMF A) (a : A) : ℝ≥0∞ :=
  (if isTarget a then ENNReal.ofReal (1 + α) else 1) * p a

lemma playstyleTiltWeight_def {A : Type*} (isTarget : A → Bool) (α : ℝ) (p : PMF A) (a : A) :
    playstyleTiltWeight isTarget α p a =
      (if isTarget a then ENNReal.ofReal (1 + α) else 1) * p a := (rfl)

@[simp, grind =] lemma playstyleTiltWeight_apply {A : Type*} (isTarget : A → Bool) (α : ℝ)
    (p : PMF A) (a : A) :
    playstyleTiltWeight isTarget α p a =
      (if isTarget a then ENNReal.ofReal (1 + α) else 1) * p a := (rfl)

variable {T A : Type*} [Fintype A]

/-- Total probability mass placed by an intention distribution `p : PMF A` on actions satisfying a
playstyle predicate `isCons : A → Bool` (e.g., conservative or aggressive shots). -/
def conservativeMass (isCons : A → Bool) (p : PMF A) : ℝ :=
  ∑ a : A, if isCons a then (p a).toReal else 0

lemma conservativeMass_def (isCons : A → Bool) (p : PMF A) :
    conservativeMass isCons p = ∑ a : A, if isCons a then (p a).toReal else 0 := (rfl)

@[simp, grind =] lemma conservativeMass_eq_sum_filter (isCons : A → Bool) (p : PMF A) :
    conservativeMass isCons p =
      ∑ a ∈ Finset.univ.filter (fun a ↦ isCons a = true), (p a).toReal := by
  rw [conservativeMass_def, Finset.sum_filter]

theorem conservativeMass_bounds (isCons : A → Bool) (p : PMF A) :
    0 ≤ conservativeMass isCons p ∧ conservativeMass isCons p ≤ 1 := by
  rw [conservativeMass_eq_sum_filter]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
    p.sum_toReal_eq_one

theorem conservativeMass_add_compl (isCons : A → Bool) (p : PMF A) :
    conservativeMass isCons p + conservativeMass (fun a ↦ !isCons a) p = 1 := by
  rw [conservativeMass_def, conservativeMass_def, ← Finset.sum_add_distrib]
  have hterm : ∀ a : A,
      ((if isCons a then (p a).toReal else 0) + (if !isCons a then (p a).toReal else 0)) =
        (p a).toReal := fun a ↦ by cases isCons a <;> simp
  simp_rw [hterm]; exact p.sum_toReal_eq_one

lemma sum_playstyleTiltWeight_ne_zero (isTarget : A → Bool) {α : ℝ} (hα : -1 < α) (p : PMF A) :
    (∑ a : A, playstyleTiltWeight isTarget α p a) ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  rw [PMF.mem_support_iff] at ha₀
  intro hzero
  have h0 := Finset.sum_eq_zero_iff.mp hzero a₀ (Finset.mem_univ a₀)
  rw [playstyleTiltWeight_apply, mul_eq_zero] at h0
  rcases h0 with hw | hp0
  · split_ifs at hw
    · exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hw
    · exact one_ne_zero hw
  · exact ha₀ hp0

lemma sum_playstyleTiltWeight_ne_top (isTarget : A → Bool) (α : ℝ) (p : PMF A) :
    (∑ a : A, playstyleTiltWeight isTarget α p a) ≠ ∞ := by
  refine ne_of_lt (ENNReal.sum_lt_top.mpr fun a _ ↦ ?_)
  rw [playstyleTiltWeight_apply]
  refine ENNReal.mul_lt_top ?_ (p.apply_lt_top a)
  split_ifs <;> simp

lemma sum_playstyleTilted_weights_eq_one (isTarget : A → Bool) {α : ℝ} (hα : -1 < α) (p : PMF A) :
    ∑ a : A, playstyleTiltWeight isTarget α p a *
      (∑ b : A, playstyleTiltWeight isTarget α p b)⁻¹ = 1 := by
  rw [← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel (sum_playstyleTiltWeight_ne_zero isTarget hα p)
    (sum_playstyleTiltWeight_ne_top isTarget α p)

/-- Multiplicatively tilted and renormalized playstyle intention distribution (`PMF A`): scales
probabilities on target-style actions (`isTarget a = true`) by `1 + α` (with `α = 1 / 2` for a
`50%` conservative or aggressive tilt) and normalizes over `A`, valid for all `α > -1` and all
baseline distributions `p : PMF A`. -/
def playstyleTiltedPMF (isTarget : A → Bool) (α : ℝ) (hα : -1 < α) (p : PMF A) : PMF A :=
  PMF.ofFintype
    (fun a ↦ playstyleTiltWeight isTarget α p a *
      (∑ b : A, playstyleTiltWeight isTarget α p b)⁻¹)
    (sum_playstyleTilted_weights_eq_one isTarget hα p)

lemma playstyleTiltedPMF_def (isTarget : A → Bool) (α : ℝ) (hα : -1 < α) (p : PMF A) :
    playstyleTiltedPMF isTarget α hα p =
      PMF.ofFintype
        (fun a ↦ playstyleTiltWeight isTarget α p a *
          (∑ b : A, playstyleTiltWeight isTarget α p b)⁻¹)
        (sum_playstyleTilted_weights_eq_one isTarget hα p) := (rfl)

@[simp, grind =] lemma playstyleTiltedPMF_apply (isTarget : A → Bool) (α : ℝ) (hα : -1 < α)
    (p : PMF A) (a : A) :
    playstyleTiltedPMF isTarget α hα p a =
      playstyleTiltWeight isTarget α p a *
        (∑ b : A, playstyleTiltWeight isTarget α p b)⁻¹ := (rfl)

lemma toReal_sum_playstyleTiltWeight (isTarget : A → Bool) {α : ℝ} (hα : -1 < α) (p : PMF A) :
    (∑ b : A, playstyleTiltWeight isTarget α p b).toReal =
      1 + α * conservativeMass isTarget p := by
  have h1α : 0 ≤ 1 + α := by linarith
  have hne_top : ∀ b : A, playstyleTiltWeight isTarget α p b ≠ ∞ := fun b ↦ by
    rw [playstyleTiltWeight_apply]; refine (ENNReal.mul_lt_top ?_ (p.apply_lt_top b)).ne
    split_ifs <;> simp
  rw [ENNReal.toReal_sum fun b _ ↦ hne_top b]
  have hterm : ∀ b : A, (playstyleTiltWeight isTarget α p b).toReal =
      (p b).toReal + α * (if isTarget b then (p b).toReal else 0) := fun b ↦ by
    rw [playstyleTiltWeight_apply, ENNReal.toReal_mul]
    cases isTarget b <;> simp [ENNReal.toReal_ofReal h1α]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_toReal_eq_one, ← conservativeMass_def]

theorem toReal_playstyleTiltedPMF_apply (isTarget : A → Bool) {α : ℝ} (hα : -1 < α)
    (p : PMF A) (a : A) :
    (playstyleTiltedPMF isTarget α hα p a).toReal =
      ((if isTarget a then 1 + α else 1) * (p a).toReal) /
        (1 + α * conservativeMass isTarget p) := by
  have h1α : 0 ≤ 1 + α := by linarith
  rw [playstyleTiltedPMF_apply, ← div_eq_mul_inv, ENNReal.toReal_div,
    toReal_sum_playstyleTiltWeight isTarget hα p, playstyleTiltWeight_apply, ENNReal.toReal_mul]
  congr 2
  cases isTarget a <;> simp [ENNReal.toReal_ofReal h1α]

/-- Statewise application of `playstyleTiltedPMF` preserves `IsPermissibleIntentionDist A_s`. -/
theorem isPermissibleIntentionDist_playstyleTiltedPMF {A_s : PointState T → Finset A}
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f)
    (isTarget : A → Bool) {α : ℝ} (hα : -1 < α) :
    IsPermissibleIntentionDist A_s (fun s ↦ playstyleTiltedPMF isTarget α hα (f s)) := by
  rw [isPermissibleIntentionDist_iff] at hf ⊢
  intro s a ha
  rw [playstyleTiltedPMF_apply, playstyleTiltWeight_apply, hf s a ha, mul_zero, zero_mul]

/-- Closed-form target-style probability mass of `playstyleTiltedPMF`:
$m_{\mathrm{tilt}} = \frac{(1 + \alpha) m}{1 + \alpha m}$ where $m = \mathrm{conservativeMass}$. -/
theorem conservativeMass_playstyleTiltedPMF (isTarget : A → Bool) {α : ℝ} (hα : -1 < α)
    (p : PMF A) :
    conservativeMass isTarget (playstyleTiltedPMF isTarget α hα p) =
      (1 + α) * conservativeMass isTarget p / (1 + α * conservativeMass isTarget p) := by
  rw [conservativeMass_eq_sum_filter]
  have hcongr :
      ∑ a ∈ Finset.univ.filter (fun a ↦ isTarget a = true),
          (playstyleTiltedPMF isTarget α hα p a).toReal =
        ∑ a ∈ Finset.univ.filter (fun a ↦ isTarget a = true),
          ((1 + α) * (p a).toReal) / (1 + α * conservativeMass isTarget p) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    rw [toReal_playstyleTiltedPMF_apply isTarget hα p a, ha.2]; simp
  rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum, ← conservativeMass_eq_sum_filter]

/-- Positive multiplicative playstyle tilt (`0 ≤ α`, e.g. `α = 1 / 2` for `50%` conservative boost)
weakly increases target-style shot probability mass. -/
theorem conservativeMass_le_playstyleTiltedPMF (isTarget : A → Bool) {α : ℝ} (hα0 : 0 ≤ α)
    (p : PMF A) :
    conservativeMass isTarget p ≤
      conservativeMass isTarget (playstyleTiltedPMF isTarget α (by linarith) p) := by
  obtain ⟨hm0, hm1⟩ := conservativeMass_bounds isTarget p
  have hden : 0 < 1 + α * conservativeMass isTarget p := by nlinarith
  rw [conservativeMass_playstyleTiltedPMF isTarget (by linarith) p, le_div_iff₀ hden]
  have hdiff : (1 + α) * conservativeMass isTarget p -
      conservativeMass isTarget p * (1 + α * conservativeMass isTarget p) =
      α * conservativeMass isTarget p * (1 - conservativeMass isTarget p) := by ring
  have hnn : 0 ≤ α * conservativeMass isTarget p * (1 - conservativeMass isTarget p) :=
    mul_nonneg (mul_nonneg hα0 hm0) (sub_nonneg.mpr hm1)
  linarith

/-- Strict increase of target-style shot probability mass under `playstyleTiltedPMF` when `0 < α`
and both target and non-target actions have positive baseline mass. -/
theorem conservativeMass_lt_playstyleTiltedPMF (isTarget : A → Bool) {α : ℝ} (hα : 0 < α)
    {p : PMF A} (hm0 : 0 < conservativeMass isTarget p) (hm1 : conservativeMass isTarget p < 1) :
    conservativeMass isTarget p <
      conservativeMass isTarget (playstyleTiltedPMF isTarget α (by linarith) p) := by
  have hden : 0 < 1 + α * conservativeMass isTarget p := by nlinarith
  rw [conservativeMass_playstyleTiltedPMF isTarget (by linarith) p, lt_div_iff₀ hden]
  have hdiff : (1 + α) * conservativeMass isTarget p -
      conservativeMass isTarget p * (1 + α * conservativeMass isTarget p) =
      α * conservativeMass isTarget p * (1 - conservativeMass isTarget p) := by ring
  have hpos : 0 < α * conservativeMass isTarget p * (1 - conservativeMass isTarget p) :=
    mul_pos (mul_pos hα hm0) (sub_pos.mpr hm1)
  linarith

lemma sum_playstyleMassScaled_weights_eq_one (isTarget : A → Bool) {α : ℝ} {p : PMF A}
    (h1α : 0 ≤ 1 + α) (hfeas : (1 + α) * conservativeMass isTarget p ≤ 1)
    (hlt1 : conservativeMass isTarget p < 1) :
    ∑ a : A,
      (if isTarget a then ENNReal.ofReal (1 + α) * p a
       else ENNReal.ofReal ((1 - (1 + α) * conservativeMass isTarget p) /
         (1 - conservativeMass isTarget p)) * p a) = 1 := by
  let m := conservativeMass isTarget p
  have hm_compl_pos : 0 < 1 - m := sub_pos.mpr hlt1
  have hc_nonneg : 0 ≤ (1 - (1 + α) * m) / (1 - m) :=
    div_nonneg (sub_nonneg.mpr hfeas) hm_compl_pos.le
  have hne_top : ∀ a : A,
      (if isTarget a then ENNReal.ofReal (1 + α) * p a
       else ENNReal.ofReal ((1 - (1 + α) * m) / (1 - m)) * p a) ≠ ∞ := fun a ↦ by
    split_ifs <;> exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (p.apply_lt_top a)).ne
  rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum fun a _ ↦ hne_top a]
  have hterm : ∀ a : A,
      (if isTarget a then ENNReal.ofReal (1 + α) * p a
       else ENNReal.ofReal ((1 - (1 + α) * m) / (1 - m)) * p a).toReal =
        (1 + α) * (if isTarget a then (p a).toReal else 0) +
          ((1 - (1 + α) * m) / (1 - m)) * (if !isTarget a then (p a).toReal else 0) := fun a ↦ by
    cases isTarget a <;>
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α, ENNReal.toReal_ofReal hc_nonneg]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← conservativeMass_def, ← conservativeMass_def]
  have hcompl : conservativeMass (fun a ↦ !isTarget a) p = 1 - m := by
    linarith [conservativeMass_add_compl isTarget p]
  rw [hcompl, div_mul_cancel₀ _ hm_compl_pos.ne']; ring

/-- Total-mass-scaled playstyle intention distribution (`PMF A`): scales the total probability mass
on target-style actions (`isTarget a = true`) directly from $m$ to $(1 + \alpha) m$ (so at
$\alpha = 1 / 2$ the player hits literally $1.5\times$ as many conservative or aggressive shots)
while proportionally rescaling complementary actions by $(1 - (1 + \alpha) m) / (1 - m)$, valid
under the sharp feasibility bounds `0 ≤ 1 + α`, `(1 + α) * m ≤ 1`, and `m < 1`. -/
def playstyleMassScaledPMF (isTarget : A → Bool) (α : ℝ) (p : PMF A)
    (h1α : 0 ≤ 1 + α) (hfeas : (1 + α) * conservativeMass isTarget p ≤ 1)
    (hlt1 : conservativeMass isTarget p < 1) : PMF A :=
  PMF.ofFintype
    (fun a ↦ if isTarget a then ENNReal.ofReal (1 + α) * p a
      else ENNReal.ofReal ((1 - (1 + α) * conservativeMass isTarget p) /
        (1 - conservativeMass isTarget p)) * p a)
    (sum_playstyleMassScaled_weights_eq_one isTarget h1α hfeas hlt1)

lemma playstyleMassScaledPMF_def (isTarget : A → Bool) (α : ℝ) (p : PMF A)
    (h1α : 0 ≤ 1 + α) (hfeas : (1 + α) * conservativeMass isTarget p ≤ 1)
    (hlt1 : conservativeMass isTarget p < 1) :
    playstyleMassScaledPMF isTarget α p h1α hfeas hlt1 =
      PMF.ofFintype
        (fun a ↦ if isTarget a then ENNReal.ofReal (1 + α) * p a
          else ENNReal.ofReal ((1 - (1 + α) * conservativeMass isTarget p) /
            (1 - conservativeMass isTarget p)) * p a)
        (sum_playstyleMassScaled_weights_eq_one isTarget h1α hfeas hlt1) := (rfl)

@[simp, grind =] lemma playstyleMassScaledPMF_apply (isTarget : A → Bool) (α : ℝ) (p : PMF A)
    (h1α : 0 ≤ 1 + α) (hfeas : (1 + α) * conservativeMass isTarget p ≤ 1)
    (hlt1 : conservativeMass isTarget p < 1) (a : A) :
    playstyleMassScaledPMF isTarget α p h1α hfeas hlt1 a =
      if isTarget a then ENNReal.ofReal (1 + α) * p a
      else ENNReal.ofReal ((1 - (1 + α) * conservativeMass isTarget p) /
        (1 - conservativeMass isTarget p)) * p a := (rfl)

/-- Statewise application of `playstyleMassScaledPMF` preserves `IsPermissibleIntentionDist A_s`. -/
theorem isPermissibleIntentionDist_playstyleMassScaledPMF {A_s : PointState T → Finset A}
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f)
    (isTarget : A → Bool) {α : ℝ} (h1α : 0 ≤ 1 + α)
    (hfeas : ∀ s, (1 + α) * conservativeMass isTarget (f s) ≤ 1)
    (hlt1 : ∀ s, conservativeMass isTarget (f s) < 1) :
    IsPermissibleIntentionDist A_s
      (fun s ↦ playstyleMassScaledPMF isTarget α (f s) h1α (hfeas s) (hlt1 s)) := by
  rw [isPermissibleIntentionDist_iff] at hf ⊢
  intro s a ha; rw [playstyleMassScaledPMF_apply]; split_ifs <;> simp [hf s a ha]

/-- Under `playstyleMassScaledPMF`, the total probability of selecting a target-style action equals
exactly `(1 + α) * conservativeMass isTarget p` (e.g., `1.5 ×` at `α = 1 / 2`). -/
theorem conservativeMass_playstyleMassScaledPMF (isTarget : A → Bool) (α : ℝ) (p : PMF A)
    (h1α : 0 ≤ 1 + α) (hfeas : (1 + α) * conservativeMass isTarget p ≤ 1)
    (hlt1 : conservativeMass isTarget p < 1) :
    conservativeMass isTarget (playstyleMassScaledPMF isTarget α p h1α hfeas hlt1) =
      (1 + α) * conservativeMass isTarget p := by
  rw [conservativeMass_eq_sum_filter]
  have hcongr :
      ∑ a ∈ Finset.univ.filter (fun a ↦ isTarget a = true),
          (playstyleMassScaledPMF isTarget α p h1α hfeas hlt1 a).toReal =
        ∑ a ∈ Finset.univ.filter (fun a ↦ isTarget a = true), (1 + α) * (p a).toReal := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    rw [playstyleMassScaledPMF_apply, ha.2]; simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α]
  rw [hcongr, ← Finset.mul_sum, ← conservativeMass_eq_sum_filter]

/-- Under `playstyleMassScaledPMF` with `0 ≤ α`, target-style probability mass increases weakly
(`≥`), and increases strictly (`>`) whenever `0 < α` and `0 < conservativeMass isTarget p`. -/
theorem conservativeMass_le_and_lt_playstyleMassScaledPMF (isTarget : A → Bool) {α : ℝ}
    (p : PMF A) (h1α : 0 ≤ 1 + α) (hfeas : (1 + α) * conservativeMass isTarget p ≤ 1)
    (hlt1 : conservativeMass isTarget p < 1) :
    (0 ≤ α → conservativeMass isTarget p ≤
      conservativeMass isTarget (playstyleMassScaledPMF isTarget α p h1α hfeas hlt1)) ∧
    (0 < α → 0 < conservativeMass isTarget p →
      conservativeMass isTarget p <
        conservativeMass isTarget (playstyleMassScaledPMF isTarget α p h1α hfeas hlt1)) := by
  rw [conservativeMass_playstyleMassScaledPMF]
  obtain ⟨hm0, _⟩ := conservativeMass_bounds isTarget p
  exact ⟨fun hα0 ↦ by nlinarith, fun hα hm_pos ↦ by nlinarith⟩

/-- Concrete `50%` conservative playstyle instantiation on the `9` tennis `ActionCategory`
targets: starting from the uniform distribution over all `9` court categories (conservative mass
`2 / 9`), the `50%` total-mass-scaled conservative playstyle raises conservative shot probability
mass to `1 / 3` (`3 / 9`), and the `50%` multiplicatively tilted conservative playstyle raises it
to `3 / 10`. -/
theorem uniformActionCategory_conservative_playstyle_fifty_percent :
    ∃ pUnif : PMF ActionCategory,
      conservativeMass ActionCategory.isConservative pUnif = 2 / 9 ∧
      (∃ (h1 : (0 : ℝ) ≤ 1 + 1 / 2)
          (h2 : (1 + 1 / 2) * conservativeMass ActionCategory.isConservative pUnif ≤ 1)
          (h3 : conservativeMass ActionCategory.isConservative pUnif < 1),
        conservativeMass ActionCategory.isConservative
          (playstyleMassScaledPMF ActionCategory.isConservative (1 / 2) pUnif h1 h2 h3) =
            1 / 3) ∧
      conservativeMass ActionCategory.isConservative
        (playstyleTiltedPMF ActionCategory.isConservative (1 / 2) (by norm_num) pUnif) =
          3 / 10 := by
  have hsum : ∑ _ : ActionCategory, ((9 : ℝ≥0∞)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_actionCategory, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let pUnif : PMF ActionCategory := PMF.ofFintype (fun _ ↦ (9 : ℝ≥0∞)⁻¹) hsum
  have hm : conservativeMass ActionCategory.isConservative pUnif = 2 / 9 := by
    rw [conservativeMass_eq_sum_filter]
    have hconst : ∀ c ∈ Finset.univ.filter
        (fun c : ActionCategory ↦ c.isConservative = true), (pUnif c).toReal = 1 / 9 := by
      intro c _; change ((9 : ℝ≥0∞)⁻¹).toReal = 1 / 9; rw [ENNReal.toReal_inv]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_conservative_and_aggressive_categories.1, nsmul_eq_mul]; norm_num
  refine ⟨pUnif, hm, ⟨by norm_num, by rw [hm]; norm_num, by rw [hm]; norm_num, ?_⟩, ?_⟩
  · rw [conservativeMass_playstyleMassScaledPMF, hm]; norm_num
  · rw [conservativeMass_playstyleTiltedPMF, hm]; norm_num

end PlaystyleDistributions

end Papers.arxiv_2110_01527
