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

public import Papers.arxiv_2110_01527.LookaheadPolicy
public import Papers.arxiv_2110_01527.TransitionKernel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Selective Epoch Optimization, Rollback Independence, and Calibrated Court Gaussian Models

Selective state-subset Bellman optimization across decision epochs, closed-subset invariance of
serve and serve-return starting-state value rollbacks, and end-to-end calibrated 2D Gaussian MDP
non-vacuity and statement-discrepancy counterexamples on the `5,292`-state / `45`-intention tennis
court model formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01527.selectiveBellmanOp`,
  `Papers.arxiv_2110_01527.selectiveRolloutValue`,
  `Papers.arxiv_2110_01527.selectiveRolloutValue_mono_masks`,
  `Papers.arxiv_2110_01527.startingStateValue_selectiveRolloutValue_sandwich`: selective Bellman
  optimization over chosen transient state subsets $O \subseteq T$ (modeling optimization restricted
  to serves, serve returns, or initial rally shots), subset/horizon monotonicity, and induced
  starting-state value sandwich bounds.
- `Papers.arxiv_2110_01527.mrpValue_eqOn_of_closed_subset`,
  `Papers.arxiv_2110_01527.weightedServeValue_scenarioTransition_eq_of_subset_serveReturnStates`,
  `Papers.arxiv_2110_01527.weightedServeReturnValue_scenarioTransition_eq_of_subset_serveStates`:
  closed-subset invariance of `mrpValue` and independence of serve versus serve-return starting
  values under scenario error perturbations.
- `Papers.arxiv_2110_01527.zero_lt_mrpValue_transient_of_exists_pos_win`,
  `Papers.arxiv_2110_01527.mdpOptimalValue_transient_lt_one_of_forall_lose_ne_zero`,
  `Papers.arxiv_2110_01527.exists_tennisCourt_gaussianMDP_nonvacuous`: strict interiority bounds
  `(0, 1)` on transient value functions and joint intended-domain non-vacuity of pairwise-disjoint
  inbound calibrated $90\%$ 2D Gaussian targets (`StarConvex ℝ`), positive-definite covariances,
  out-of-bounds absorption, and `defaultFirstServeFaultProb` (`0.91`) on `CourtTransientState` and
  `TennisAction`.
- `Papers.arxiv_2110_01527.exists_court_gaussian_mrpValue_win_ne_eventuallyWin_prob`,
  `Papers.arxiv_2110_01527.exists_court_gaussian_chronological_lt_nStepLookaheadValue`,
  `Papers.arxiv_2110_01527.exists_court_gaussian_chronological_winProb_lt_nStepLookaheadValue`:
  calibrated Gaussian `twoShotTransitionPMF` court instantiations of the $s = W$ boundary
  convention in Theorem 1 and the $n = 2$ chronological versus backward rollout separation in
  Equation (7).

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 4.1.3, 4.2.2–4.2.3, 5.2, and 5.5:
- Section 5.2 (Independent serve and serve-return starting-state value rollbacks):
  `mrpValue_eqOn_of_closed_subset`,
  `weightedServeValue_scenarioTransition_eq_of_subset_serveReturnStates`,
  `weightedServeReturnValue_scenarioTransition_eq_of_subset_serveStates`.
- Section 5.5 (Varying the number and shot types of optimal actions in $\pi_\varepsilon^n$):
  `selectiveBellmanOp`, `selectiveRolloutValue`, `selectiveRolloutValue_mono_masks`,
  `startingStateValue_selectiveRolloutValue_sandwich`.
- Sections 4.1.1–4.2.3 (End-to-end calibrated Gaussian MDP consistency and rollout/boundary
  analysis on court states and intentions): `exists_tennisCourt_gaussianMDP_nonvacuous`,
  `exists_court_gaussian_mrpValue_win_ne_eventuallyWin_prob`,
  `exists_court_gaussian_chronological_winProb_lt_nStepLookaheadValue`.

## Formalization Notes

Instantiates on calibrated 2D Gaussian `twoShotTransitionPMF` kernels over
`PointState CourtTransientState` and `TennisAction` (satisfying all standing Section 4.1.3
calibration, disjoint-inbound-region, covariance, and out-of-bounds hypotheses) both statement
notes documented in `README.md#formalization-notes`: the $n = 2$ chronological versus backward
rollout ordering in Section 4.2.2 Equation (7) and the $s = W$ boundary convention in Section 4.2.3
Theorem 1 (``).
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators ENNReal NNReal Real Topology unitInterval MatrixOrder

namespace Papers.arxiv_2110_01527

noncomputable section

/-! ### 1. Selective State-Subset Bellman Optimization and Closed-Subset Rollback Independence -/

section SelectiveAndClosedSubset

variable {T A : Type*} [Fintype T] [Fintype A]

section SelectiveBellman

variable (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
  (hA : ∀ s, (A_s s).Nonempty) (f : PointState T → PMF A)

/-- Selective Bellman operator applying `mdpBellmanOp` on transient states in $O \subseteq T$ and
`mrpBellmanOp` elsewhere. -/
def selectiveBellmanOp (O : Set T) (V : PointState T → ℝ) (s : PointState T) : ℝ := by
  classical
  exact match s with
    | .transient t =>
      if t ∈ O then mdpBellmanOp P A_s hA V (.transient t) else mrpBellmanOp P f V (.transient t)
    | .win => mrpBellmanOp P f V .win
    | .lose => mrpBellmanOp P f V .lose

/-- Definitional unfolding of `selectiveBellmanOp`. -/
lemma selectiveBellmanOp_def (O : Set T) (V : PointState T → ℝ) (s : PointState T) :
    selectiveBellmanOp P A_s hA f O V s = by
      classical
      exact match s with
        | .transient t => if t ∈ O then mdpBellmanOp P A_s hA V (.transient t)
            else mrpBellmanOp P f V (.transient t)
        | .win => mrpBellmanOp P f V .win
        | .lose => mrpBellmanOp P f V .lose := by cases s <;> rfl

/-- Evaluation of `selectiveBellmanOp` on an optimized transient state $t \in O$. -/
@[simp, grind =] lemma selectiveBellmanOp_transient_of_mem {O : Set T} (V : PointState T → ℝ)
    {t : T} (ht : t ∈ O) :
    selectiveBellmanOp P A_s hA f O V (.transient t) =
      mdpBellmanOp P A_s hA V (.transient t) := by classical simp [selectiveBellmanOp_def, ht]

/-- Evaluation of `selectiveBellmanOp` on a non-optimized transient state $t \notin O$. -/
@[simp, grind =] lemma selectiveBellmanOp_transient_of_notMem {O : Set T} (V : PointState T → ℝ)
    {t : T} (ht : t ∉ O) :
    selectiveBellmanOp P A_s hA f O V (.transient t) =
      mrpBellmanOp P f V (.transient t) := by classical simp [selectiveBellmanOp_def, ht]

/-- Evaluation of `selectiveBellmanOp` at `win`. -/
@[simp, grind =] lemma selectiveBellmanOp_win (O : Set T) (V : PointState T → ℝ) :
    selectiveBellmanOp P A_s hA f O V .win = mrpBellmanOp P f V .win := (rfl)

/-- Evaluation of `selectiveBellmanOp` at `lose`. -/
@[simp, grind =] lemma selectiveBellmanOp_lose (O : Set T) (V : PointState T → ℝ) :
    selectiveBellmanOp P A_s hA f O V .lose = mrpBellmanOp P f V .lose := (rfl)

/-- On $O = \emptyset$, `selectiveBellmanOp` equals `mrpBellmanOp`. -/
@[simp, grind =] theorem selectiveBellmanOp_empty (V : PointState T → ℝ) :
    selectiveBellmanOp P A_s hA f ∅ V = mrpBellmanOp P f V := by
  ext s; cases s <;> simp [selectiveBellmanOp_def]

/-- Monotonicity of `selectiveBellmanOp` in the continuation value vector `V`. -/
theorem selectiveBellmanOp_mono_val (O : Set T) {V₁ V₂ : PointState T → ℝ} (hV : V₁ ≤ V₂) :
    selectiveBellmanOp P A_s hA f O V₁ ≤ selectiveBellmanOp P A_s hA f O V₂ := by
  intro s; cases s with
  | transient t =>
    by_cases ht : t ∈ O
    · simp only [selectiveBellmanOp_transient_of_mem _ _ _ _ _ ht]
      exact mdpBellmanOp_mono P A_s hA hV (.transient t)
    · simp only [selectiveBellmanOp_transient_of_notMem _ _ _ _ _ ht]
      exact mrpBellmanOp_mono P f hV (.transient t)
  | win => exact mrpBellmanOp_mono P f hV .win
  | lose => exact mrpBellmanOp_mono P f hV .lose

end SelectiveBellman

/-- Under `IsAbsorbingTransition`, optimizing over $O = \mathrm{univ}$ equals `mdpBellmanOp`. -/
@[simp] theorem selectiveBellmanOp_univ {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    (f : PointState T → PMF A) (V : PointState T → ℝ) :
    selectiveBellmanOp P A_s hA f Set.univ V = mdpBellmanOp P A_s hA V := by
  ext s; cases s with
  | transient _ => simp [selectiveBellmanOp_def]
  | win =>
    have hact : ∀ a : A, actionBellmanVal P V .win a = V .win := fun a ↦ by
      rw [actionBellmanVal_def, sum_pointState]
      simp [hP.win_apply_transient, hP.win_apply_lose, hP.win_apply_win]
    rw [selectiveBellmanOp_win, mrpBellmanOp_apply, mdpBellmanOp_apply]
    simp_rw [hact, ← Finset.sum_mul, (f .win).sum_toReal_eq_one, one_mul, Finset.sup'_const]
  | lose =>
    have hact : ∀ a : A, actionBellmanVal P V .lose a = V .lose := fun a ↦ by
      rw [actionBellmanVal_def, sum_pointState]
      simp [hP.lose_apply_transient, hP.lose_apply_win, hP.lose_apply_lose]
    rw [selectiveBellmanOp_lose, mrpBellmanOp_apply, mdpBellmanOp_apply]
    simp_rw [hact, ← Finset.sum_mul, (f .lose).sum_toReal_eq_one, one_mul, Finset.sup'_const]

/-- `selectiveBellmanOp` preserves `IsZeroAtAbsorbing` under `IsAbsorbingTransition`. -/
theorem isZeroAtAbsorbing_selectiveBellmanOp {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    (f : PointState T → PMF A) (O : Set T) {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) :
    IsZeroAtAbsorbing (selectiveBellmanOp P A_s hA f O V) := by
  have hZ := isZeroAtAbsorbing_mrpBellmanOp hP f hV
  exact isZeroAtAbsorbing_iff.mpr ⟨hZ.win_eq, hZ.lose_eq⟩

/-- Monotonicity of `selectiveBellmanOp` with respect to inclusion $O_1 \subseteq O_2$. -/
theorem selectiveBellmanOp_mono_set (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) {f : PointState T → PMF A}
    (hf : IsPermissibleIntentionDist A_s f) {O₁ O₂ : Set T} (hO : O₁ ⊆ O₂)
    (V : PointState T → ℝ) :
    selectiveBellmanOp P A_s hA f O₁ V ≤ selectiveBellmanOp P A_s hA f O₂ V := by
  intro s; cases s with
  | transient t =>
    by_cases ht1 : t ∈ O₁
    · simp [ht1, hO ht1]
    · by_cases ht2 : t ∈ O₂
      · simp only [selectiveBellmanOp_transient_of_notMem _ _ _ _ _ ht1,
          selectiveBellmanOp_transient_of_mem _ _ _ _ _ ht2]
        exact mrpBellmanOp_le_mdpBellmanOp P A_s hA hf V (.transient t)
      · simp [ht1, ht2]
  | win => exact le_rfl
  | lose => exact le_rfl

section SelectiveRollout

variable (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
  (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A) (hf : IsPermissibleIntentionDist A_s f)

/-- Selective multi-epoch rollout value folding `selectiveBellmanOp` across `masks` with terminal
value `mrpValue`. -/
def selectiveRolloutValue (masks : List (Set T)) : PointState T → ℝ :=
  masks.foldr (selectiveBellmanOp P A_s hMDP.permissible_nonempty f) (mrpValue P A_s hMDP f hf)

/-- Definitional unfolding of `selectiveRolloutValue`. -/
lemma selectiveRolloutValue_def (masks : List (Set T)) :
    selectiveRolloutValue P A_s hMDP f hf masks =
      masks.foldr (selectiveBellmanOp P A_s hMDP.permissible_nonempty f)
        (mrpValue P A_s hMDP f hf) := (rfl)

/-- For an empty mask list, `selectiveRolloutValue` equals `mrpValue`. -/
@[simp, grind =] lemma selectiveRolloutValue_nil :
    selectiveRolloutValue P A_s hMDP f hf [] = mrpValue P A_s hMDP f hf := (rfl)

/-- Prepending `O` applies `selectiveBellmanOp ... O` to the remaining rollout value. -/
@[simp, grind =] lemma selectiveRolloutValue_cons (O : Set T) (masks : List (Set T)) :
    selectiveRolloutValue P A_s hMDP f hf (O :: masks) =
      selectiveBellmanOp P A_s hMDP.permissible_nonempty f O
        (selectiveRolloutValue P A_s hMDP f hf masks) := (rfl)

/-- `selectiveRolloutValue` vanishes at `win` and `lose` for every mask list. -/
theorem isZeroAtAbsorbing_selectiveRolloutValue (masks : List (Set T)) :
    IsZeroAtAbsorbing (selectiveRolloutValue P A_s hMDP f hf masks) := by
  induction masks with
  | nil => exact isZeroAtAbsorbing_mrpValue P A_s hMDP f hf
  | cons O _ ih =>
    exact isZeroAtAbsorbing_selectiveBellmanOp hMDP.isAbsorbingTransition A_s
      hMDP.permissible_nonempty f O ih

/-- Replicating `Set.univ` $n$ times in `selectiveRolloutValue` recovers `nStepLookaheadValue`. -/
@[simp] theorem selectiveRolloutValue_replicate_univ (n : ℕ) :
    selectiveRolloutValue P A_s hMDP f hf (List.replicate n Set.univ) =
      nStepLookaheadValue P A_s hMDP f hf n := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [List.replicate_succ, selectiveRolloutValue_cons, ih,
      selectiveBellmanOp_univ hMDP.isAbsorbingTransition, nStepLookaheadValue_succ]

/-- Coordinatewise enlargement of optimization masks weakly increases `selectiveRolloutValue`. -/
theorem selectiveRolloutValue_mono_masks {masks₁ masks₂ : List (Set T)}
    (hmasks : List.Forall₂ (· ⊆ ·) masks₁ masks₂) :
    selectiveRolloutValue P A_s hMDP f hf masks₁ ≤
      selectiveRolloutValue P A_s hMDP f hf masks₂ := by
  induction hmasks with
  | nil => exact le_rfl
  | @cons O₁ O₂ _ _ hO _ ih =>
    exact (selectiveBellmanOp_mono_set P A_s hMDP.permissible_nonempty hf hO _).trans
      (selectiveBellmanOp_mono_val P A_s hMDP.permissible_nonempty f O₂ ih)

/-- Every selective rollout value is bounded below pointwise by `mrpValue`. -/
theorem mrpValue_le_selectiveRolloutValue (masks : List (Set T)) :
    mrpValue P A_s hMDP f hf ≤ selectiveRolloutValue P A_s hMDP f hf masks := by
  induction masks with
  | nil => exact le_rfl
  | cons O ms ih =>
    have h0 := (selectiveBellmanOp_empty P A_s hMDP.permissible_nonempty f
      (selectiveRolloutValue P A_s hMDP f hf ms)).symm.le
    exact (mrpBellmanOp_mrpValue P A_s hMDP f hf).symm.le.trans
      ((mrpBellmanOp_mono P f ih).trans (h0.trans
        (selectiveBellmanOp_mono_set P A_s hMDP.permissible_nonempty hf (Set.empty_subset O) _)))

/-- Appending additional selectively optimized epochs weakly increases `selectiveRolloutValue`. -/
theorem selectiveRolloutValue_le_append (masks₁ masks₂ : List (Set T)) :
    selectiveRolloutValue P A_s hMDP f hf masks₁ ≤
      selectiveRolloutValue P A_s hMDP f hf (masks₁ ++ masks₂) := by
  induction masks₁ with
  | nil => exact mrpValue_le_selectiveRolloutValue P A_s hMDP f hf masks₂
  | cons O _ ih => exact selectiveBellmanOp_mono_val P A_s hMDP.permissible_nonempty f O ih

/-- `selectiveRolloutValue` across `masks` is bounded above by `nStepLookaheadValue` at horizon
`masks.length`. -/
theorem selectiveRolloutValue_le_nStepLookaheadValue (masks : List (Set T)) :
    selectiveRolloutValue P A_s hMDP f hf masks ≤
      nStepLookaheadValue P A_s hMDP f hf masks.length := by
  rw [← selectiveRolloutValue_replicate_univ P A_s hMDP f hf masks.length]
  refine selectiveRolloutValue_mono_masks P A_s hMDP f hf ?_
  induction masks with
  | nil => exact List.Forall₂.nil
  | cons O _ ih => exact List.Forall₂.cons (Set.subset_univ O) ih

/-- Every selective rollout value is bounded above pointwise by `mdpOptimalValue`. -/
theorem selectiveRolloutValue_le_mdpOptimalValue (masks : List (Set T)) :
    selectiveRolloutValue P A_s hMDP f hf masks ≤ mdpOptimalValue P A_s hMDP :=
  (selectiveRolloutValue_le_nStepLookaheadValue P A_s hMDP f hf masks).trans
    (nStepLookaheadValue_le_mdpOptimalValue P A_s hMDP f hf masks.length)

end SelectiveRollout

/-- Induced starting-state value sandwich ordering `mrpValue`, `selectiveRolloutValue`,
`nStepLookaheadValue`, and `mdpOptimalValue`. -/
theorem startingStateValue_selectiveRolloutValue_sandwich (wServe wReturn : PMF T)
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (masks : List (Set T)) :
    startingStateValue wServe wReturn (mrpValue P A_s hMDP f hf) ≤
        startingStateValue wServe wReturn (selectiveRolloutValue P A_s hMDP f hf masks) ∧
      startingStateValue wServe wReturn (selectiveRolloutValue P A_s hMDP f hf masks) ≤
        startingStateValue wServe wReturn (nStepLookaheadValue P A_s hMDP f hf masks.length) ∧
      startingStateValue wServe wReturn (nStepLookaheadValue P A_s hMDP f hf masks.length) ≤
        startingStateValue wServe wReturn (mdpOptimalValue P A_s hMDP) :=
  ⟨startingStateValue_mono wServe wReturn fun t ↦
      mrpValue_le_selectiveRolloutValue P A_s hMDP f hf masks (.transient t),
    startingStateValue_mono wServe wReturn fun t ↦
      selectiveRolloutValue_le_nStepLookaheadValue P A_s hMDP f hf masks (.transient t),
    startingStateValue_mono wServe wReturn fun t ↦
      nStepLookaheadValue_le_mdpOptimalValue P A_s hMDP f hf masks.length (.transient t)⟩

private lemma mrpBellmanOp_eqOn_of_closed_subset
    {P₁ P₂ : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    {f₁ f₂ : PointState T → PMF A} (hf₁ : IsPermissibleIntentionDist A_s f₁)
    (hf₂ : IsPermissibleIntentionDist A_s f₂) {C : Set T}
    (hClosed : ∀ t ∈ C, ∀ a ∈ A_s (.transient t), ∀ t' ∉ C,
      P₁ (.transient t) a (.transient t') = 0)
    (hP_eq : ∀ t ∈ C, ∀ a ∈ A_s (.transient t), P₁ (.transient t) a = P₂ (.transient t) a)
    (hf_eq : ∀ t ∈ C, f₁ (.transient t) = f₂ (.transient t))
    {V₁ V₂ : PointState T → ℝ} (hZV₁ : IsZeroAtAbsorbing V₁) (hZV₂ : IsZeroAtAbsorbing V₂)
    (hV_eq : ∀ t ∈ C, V₁ (.transient t) = V₂ (.transient t)) :
    ∀ t ∈ C, mrpBellmanOp P₁ f₁ V₁ (.transient t) = mrpBellmanOp P₂ f₂ V₂ (.transient t) := by
  intro t ht
  rw [mrpBellmanOp_eq_sum_permissible P₁ hf₁ V₁ (.transient t),
    mrpBellmanOp_eq_sum_permissible P₂ hf₂ V₂ (.transient t)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [hf_eq t ht, actionBellmanVal_transient P₁ hZV₁ t a, actionBellmanVal_transient P₂ hZV₂ t a]
  congr 1; rw [hP_eq t ht a ha]; congr 1
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  by_cases ht' : t' ∈ C <;> [rw [hV_eq t' ht']; simp [hP_eq t ht a ha ▸ hClosed t ht a ha t' ht']]

/-- Closed-subset invariance of `mrpValue`: if $C \subseteq T$ is closed under permissible
transient transitions of $P_1$, and $(P_1, f_1)$ agrees with $(P_2, f_2)$ on $C$, then `mrpValue`
for $(P_1, f_1)$ and $(P_2, f_2)$ agree at every $t \in C$. -/
theorem mrpValue_eqOn_of_closed_subset
    {P₁ P₂ : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hMDP₁ : IsAbsorbingMDP P₁ A_s) (hMDP₂ : IsAbsorbingMDP P₂ A_s)
    {f₁ f₂ : PointState T → PMF A} (hf₁ : IsPermissibleIntentionDist A_s f₁)
    (hf₂ : IsPermissibleIntentionDist A_s f₂) {C : Set T}
    (hClosed : ∀ t ∈ C, ∀ a ∈ A_s (.transient t), ∀ t' ∉ C,
      P₁ (.transient t) a (.transient t') = 0)
    (hP_eq : ∀ t ∈ C, ∀ a ∈ A_s (.transient t), P₁ (.transient t) a = P₂ (.transient t) a)
    (hf_eq : ∀ t ∈ C, f₁ (.transient t) = f₂ (.transient t)) :
    ∀ t ∈ C, mrpValue P₁ A_s hMDP₁ f₁ hf₁ (.transient t) =
      mrpValue P₂ A_s hMDP₂ f₂ hf₂ (.transient t) := by
  have hiter : ∀ (k : ℕ), ∀ t ∈ C, ((mrpBellmanOp P₁ f₁)^[k] 0) (.transient t) =
      ((mrpBellmanOp P₂ f₂)^[k] 0) (.transient t) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro t ht; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact mrpBellmanOp_eqOn_of_closed_subset hf₁ hf₂ hClosed hP_eq hf_eq
        (isZeroAtAbsorbing_iterate_mrpBellmanOp hMDP₁.isAbsorbingTransition f₁
          isZeroAtAbsorbing_zero k)
        (isZeroAtAbsorbing_iterate_mrpBellmanOp hMDP₂.isAbsorbingTransition f₂
          isZeroAtAbsorbing_zero k) ih t ht
  intro t ht
  have ht₁ := tendsto_pi_nhds.mp (tendsto_iterate_mrpBellmanOp_mrpValue P₁ A_s hMDP₁ f₁ hf₁
    isZeroAtAbsorbing_zero) (.transient t)
  have ht₂ := tendsto_pi_nhds.mp (tendsto_iterate_mrpBellmanOp_mrpValue P₂ A_s hMDP₂ f₂ hf₂
    isZeroAtAbsorbing_zero) (.transient t)
  simp_rw [← hiter _ t ht] at ht₂; exact tendsto_nhds_unique ht₁ ht₂

end SelectiveAndClosedSubset

section ServeReturnRollbackIndependence

/-- Serve-state rollback independence from serve-return execution error: varying error on any
`E_ret ⊆ serveReturnStates` leaves `mrpValue` on `serveStates ∪ rallyStates` and
`weightedServeValue` unchanged from `P 1`. -/
theorem weightedServeValue_scenarioTransition_eq_of_subset_serveReturnStates
    {P : ℝ → PointState CourtTransientState → TennisAction → PMF (PointState CourtTransientState)}
    {E_ret : Set CourtTransientState} (hE : E_ret ⊆ CourtTransientState.serveReturnStates) {ε : ℝ}
    (hMDP_scen : IsAbsorbingMDP (scenarioTransition P E_ret ε) tennisPermissibleActions)
    (hMDP_one : IsAbsorbingMDP (P 1) tennisPermissibleActions)
    {f : PointState CourtTransientState → PMF TennisAction}
    (hf : IsPermissibleIntentionDist tennisPermissibleActions f)
    (hNoServeToReturn : ∀ t ∈ CourtTransientState.serveStates ∪ CourtTransientState.rallyStates,
      ∀ a ∈ tennisPermissibleActions (.transient t),
        ∀ t' ∈ CourtTransientState.serveReturnStates, P 1 (.transient t) a (.transient t') = 0)
    {wServe : PMF CourtTransientState}
    (hwServe : ∀ t ∉ CourtTransientState.serveStates, wServe t = 0) :
    (∀ t ∈ CourtTransientState.serveStates ∪ CourtTransientState.rallyStates,
      mrpValue (scenarioTransition P E_ret ε) tennisPermissibleActions hMDP_scen f hf
        (.transient t) = mrpValue (P 1) tennisPermissibleActions hMDP_one f hf (.transient t)) ∧
      weightedServeValue wServe
          (mrpValue (scenarioTransition P E_ret ε) tennisPermissibleActions hMDP_scen f hf) =
        weightedServeValue wServe (mrpValue (P 1) tennisPermissibleActions hMDP_one f hf) := by
  let C := CourtTransientState.serveStates ∪ CourtTransientState.rallyStates
  have hpart := CourtTransientState.serve_serveReturn_rally_partition
  have hnotMemE : ∀ t ∈ C, t ∉ E_ret := by
    rintro t (hts | htr) htE
    · exact Set.disjoint_left.mp hpart.1 hts (hE htE)
    · exact Set.disjoint_left.mp hpart.2.2.1 (hE htE) htr
  have hClosed : ∀ t ∈ C, ∀ a ∈ tennisPermissibleActions (.transient t), ∀ t' ∉ C,
      P 1 (.transient t) a (.transient t') = 0 := fun t ht a ha t' ht' ↦
    hNoServeToReturn t ht a ha t' (CourtTransientState.mem_serveReturnStates_iff.mpr <| by
      cases hs : t'.shotType with
      | serve => exact absurd (Or.inl (CourtTransientState.mem_serveStates_iff.mpr hs)) ht'
      | serveReturn => rfl
      | rally => exact absurd (Or.inr (CourtTransientState.mem_rallyStates_iff.mpr hs)) ht')
  have hval_eq : ∀ t ∈ C,
      mrpValue (scenarioTransition P E_ret ε) tennisPermissibleActions hMDP_scen f hf
        (.transient t) = mrpValue (P 1) tennisPermissibleActions hMDP_one f hf (.transient t) :=
    fun t ht ↦ (mrpValue_eqOn_of_closed_subset hMDP_one hMDP_scen hf hf hClosed
      (fun u hu a _ ↦ (scenarioTransition_transient_of_notMem P ε (hnotMemE u hu) a).symm)
      (fun _ _ ↦ rfl) t ht).symm
  refine ⟨hval_eq, ?_⟩; rw [weightedServeValue_def, weightedServeValue_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hts : t ∈ CourtTransientState.serveStates <;>
    [rw [hval_eq t (Or.inl hts)]; simp [hwServe t hts]]

/-- Serve-return rollback independence from serve execution error: varying error on any
`E_srv ⊆ serveStates` leaves `mrpValue` on `serveReturnStates ∪ rallyStates` and
`weightedServeReturnValue` unchanged from `P 1`. -/
theorem weightedServeReturnValue_scenarioTransition_eq_of_subset_serveStates
    {P : ℝ → PointState CourtTransientState → TennisAction → PMF (PointState CourtTransientState)}
    {E_srv : Set CourtTransientState} (hE : E_srv ⊆ CourtTransientState.serveStates) {ε : ℝ}
    (hMDP_scen : IsAbsorbingMDP (scenarioTransition P E_srv ε) tennisPermissibleActions)
    (hMDP_one : IsAbsorbingMDP (P 1) tennisPermissibleActions)
    {f : PointState CourtTransientState → PMF TennisAction}
    (hf : IsPermissibleIntentionDist tennisPermissibleActions f)
    (hNoReturnToServe :
      ∀ t ∈ CourtTransientState.serveReturnStates ∪ CourtTransientState.rallyStates,
        ∀ a ∈ tennisPermissibleActions (.transient t),
          ∀ t' ∈ CourtTransientState.serveStates, P 1 (.transient t) a (.transient t') = 0)
    {wReturn : PMF CourtTransientState}
    (hwReturn : ∀ t ∉ CourtTransientState.serveReturnStates, wReturn t = 0) :
    (∀ t ∈ CourtTransientState.serveReturnStates ∪ CourtTransientState.rallyStates,
      mrpValue (scenarioTransition P E_srv ε) tennisPermissibleActions hMDP_scen f hf
        (.transient t) = mrpValue (P 1) tennisPermissibleActions hMDP_one f hf (.transient t)) ∧
      weightedServeReturnValue wReturn
          (mrpValue (scenarioTransition P E_srv ε) tennisPermissibleActions hMDP_scen f hf) =
        weightedServeReturnValue wReturn
          (mrpValue (P 1) tennisPermissibleActions hMDP_one f hf) := by
  let C := CourtTransientState.serveReturnStates ∪ CourtTransientState.rallyStates
  have hpart := CourtTransientState.serve_serveReturn_rally_partition
  have hnotMemE : ∀ t ∈ C, t ∉ E_srv := by
    rintro t (htr | htl) htE
    · exact Set.disjoint_left.mp hpart.1 (hE htE) htr
    · exact Set.disjoint_left.mp hpart.2.1 (hE htE) htl
  have hClosed : ∀ t ∈ C, ∀ a ∈ tennisPermissibleActions (.transient t), ∀ t' ∉ C,
      P 1 (.transient t) a (.transient t') = 0 := fun t ht a ha t' ht' ↦
    hNoReturnToServe t ht a ha t' (CourtTransientState.mem_serveStates_iff.mpr <| by
      cases hs : t'.shotType with
      | serve => rfl
      | serveReturn =>
        exact absurd (Or.inl (CourtTransientState.mem_serveReturnStates_iff.mpr hs)) ht'
      | rally => exact absurd (Or.inr (CourtTransientState.mem_rallyStates_iff.mpr hs)) ht')
  have hval_eq : ∀ t ∈ C,
      mrpValue (scenarioTransition P E_srv ε) tennisPermissibleActions hMDP_scen f hf
        (.transient t) = mrpValue (P 1) tennisPermissibleActions hMDP_one f hf (.transient t) :=
    fun t ht ↦ (mrpValue_eqOn_of_closed_subset hMDP_one hMDP_scen hf hf hClosed
      (fun u hu a _ ↦ (scenarioTransition_transient_of_notMem P ε (hnotMemE u hu) a).symm)
      (fun _ _ ↦ rfl) t ht).symm
  refine ⟨hval_eq, ?_⟩; rw [weightedServeReturnValue_def, weightedServeReturnValue_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases htr : t ∈ CourtTransientState.serveReturnStates <;>
    [rw [hval_eq t (Or.inl htr)]; simp [hwReturn t htr]]

end ServeReturnRollbackIndependence


/-! ### 2. End-to-End Joint Non-Vacuity on `CourtTransientState` and `TennisAction` -/

section CourtGaussianNonVacuity

private def twoPointPMF {α : Type*} (a₀ a₁ : α) (hne : a₀ ≠ a₁) (p : unitInterval) : PMF α := by
  classical
  refine PMF.ofFinset (fun a ↦ if a = a₀ then ENNReal.ofReal p.1
      else if a = a₁ then ENNReal.ofReal (1 - p.1) else 0) {a₀, a₁} ?_ ?_
  · rw [Finset.sum_pair hne]; simp only [↓reduceIte, hne.symm,
      ← ENNReal.ofReal_add p.2.1 (unitInterval.one_sub_nonneg p), add_sub_cancel,
      ENNReal.ofReal_one]
  · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [ha.1, ha.2]

private lemma twoPointPMF_apply {α : Type*} [DecidableEq α] (a₀ a₁ : α) (hne : a₀ ≠ a₁)
    (p : unitInterval) (a : α) : twoPointPMF a₀ a₁ hne p a =
      if a = a₀ then ENNReal.ofReal p.1 else if a = a₁ then ENNReal.ofReal (1 - p.1) else 0 := by
  simp only [twoPointPMF, PMF.ofFinset_apply]; split_ifs <;> rfl

/-- Discrete measurable space (`⊤`) on `CourtTransientState`. -/
scoped instance instMeasurableSpaceCourtTransientStateTop :
    MeasurableSpace CourtTransientState := ⊤

/-- Every subset of `CourtTransientState` is measurable under the discrete structure. -/
scoped instance instDiscreteMeasurableSpaceCourtTransientStateTop :
    DiscreteMeasurableSpace CourtTransientState := ⟨fun _ ↦ trivial⟩

/-- Strict positivity of `mrpValue` at `t₀` when a positive-mass permissible action has positive
one-step win probability. -/
theorem zero_lt_mrpValue_transient_of_exists_pos_win {T A : Type*} [Fintype T] [Fintype A]
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hMDP : IsAbsorbingMDP P A_s) {f : PointState T → PMF A}
    (hf : IsPermissibleIntentionDist A_s f) {t₀ : T} {a₀ : A}
    (ha₀ : a₀ ∈ A_s (.transient t₀)) (hfa₀ : f (.transient t₀) a₀ ≠ 0)
    (hwin : P (.transient t₀) a₀ .win ≠ 0) :
    0 < mrpValue P A_s hMDP f hf (.transient t₀) := by
  let V := mrpValue P A_s hMDP f hf
  have hZV : IsZeroAtAbsorbing V := isZeroAtAbsorbing_mrpValue P A_s hMDP f hf
  have hV_nn : ∀ s, 0 ≤ V s := zero_le_mrpValue P A_s hMDP f hf
  have hf_pos : 0 < (f (.transient t₀) a₀).toReal :=
    ENNReal.toReal_pos hfa₀ ((f (.transient t₀)).apply_ne_top a₀)
  have hw_pos : 0 < (P (.transient t₀) a₀ .win).toReal :=
    ENNReal.toReal_pos hwin ((P (.transient t₀) a₀).apply_ne_top .win)
  have hsum_nn : ∀ a : A, 0 ≤ ∑ t' : T,
      (P (.transient t₀) a (.transient t')).toReal * V (.transient t') := fun a ↦
    Finset.sum_nonneg fun t' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hV_nn (.transient t'))
  have hact_pos : 0 < actionBellmanVal P V (.transient t₀) a₀ := by
    rw [actionBellmanVal_transient P hZV t₀ a₀]; linarith [hsum_nn a₀]
  have hterm_le : (f (.transient t₀) a₀).toReal * actionBellmanVal P V (.transient t₀) a₀ ≤
      mrpBellmanOp P f V (.transient t₀) := by
    rw [mrpBellmanOp_eq_sum_permissible P hf V (.transient t₀)]
    refine Finset.single_le_sum (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_) ha₀
    rw [actionBellmanVal_transient P hZV t₀ a]; exact add_nonneg ENNReal.toReal_nonneg (hsum_nn a)
  exact (mul_pos hf_pos hact_pos).trans_le
    (hterm_le.trans_eq (congrFun (mrpBellmanOp_mrpValue P A_s hMDP f hf) (.transient t₀)))

/-- Strict upper bound `mdpOptimalValue < 1` at `t₀` whenever every permissible action has
positive one-step point-loss probability. -/
theorem mdpOptimalValue_transient_lt_one_of_forall_lose_ne_zero {T A : Type*} [Fintype T]
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hMDP : IsAbsorbingMDP P A_s) {t₀ : T}
    (hlose : ∀ a ∈ A_s (.transient t₀), P (.transient t₀) a .lose ≠ 0) :
    mdpOptimalValue P A_s hMDP (.transient t₀) < 1 := by
  let V := mdpOptimalValue P A_s hMDP
  have hZV : IsZeroAtAbsorbing V := isZeroAtAbsorbing_mdpOptimalValue P A_s hMDP
  rw [← congrFun (mdpBellmanOp_mdpOptimalValue P A_s hMDP) (.transient t₀), mdpBellmanOp_apply,
    Finset.sup'_lt_iff (hMDP.permissible_nonempty (.transient t₀))]
  intro a ha
  have hl_pos : 0 < (P (.transient t₀) a .lose).toReal :=
    ENNReal.toReal_pos (hlose a ha) ((P (.transient t₀) a).apply_ne_top .lose)
  rw [actionBellmanVal_transient P hZV t₀ a]
  have hle : ∑ t' : T, (P (.transient t₀) a (.transient t')).toReal * V (.transient t') ≤
      ∑ t' : T, (P (.transient t₀) a (.transient t')).toReal :=
    Finset.sum_le_sum fun t' _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (mdpOptimalValue_le_one P A_s hMDP (.transient t'))
        ENNReal.toReal_nonneg
  linarith [sum_transient_toReal_eq_one_sub P (.transient t₀) a]

private lemma posDef_one_covMatrix2 : (1 : CovMatrix2).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  rw [Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (x 1))
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (x 0)) (mul_self_pos.mpr h1)

/-- Every subset of `ShotOutcome CourtTransientState` is measurable under the discrete court state
structure. -/
scoped instance instDiscreteMeasurableSpaceShotOutcomeCourt :
    DiscreteMeasurableSpace (ShotOutcome CourtTransientState) :=
  ⟨fun _ ↦ measurableSet_shotOutcome_iff.mpr MeasurableSet.of_discrete⟩

private lemma measurable_uncurry_of_countable {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {F : α → β → γ}
    (hF : ∀ a, Measurable (F a)) : Measurable (fun p : α × β ↦ F p.1 p.2) := by
  intro S hS
  have hpre : (fun p : α × β ↦ F p.1 p.2) ⁻¹' S = ⋃ a : α, ({a} : Set α) ×ˢ (F a ⁻¹' S) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod (hF a hS)

private def spacedActionCenter (r : ℝ) (a : TennisAction) : CourtPoint :=
  WithLp.toLp 2 ![((Fintype.equivFin TennisAction a : ℕ) : ℝ) * (3 * r + 1), 0]

private lemma spacedActionCenter_zero (r : ℝ) (a : TennisAction) :
    spacedActionCenter r a 0 = ((Fintype.equivFin TennisAction a : ℕ) : ℝ) * (3 * r + 1) := by
  simp [spacedActionCenter]

private lemma spacedActionCenter_one (r : ℝ) (a : TennisAction) :
    spacedActionCenter r a 1 = 0 := by
  simp [spacedActionCenter]

private lemma pairwiseDisjoint_spacedActionRegion {r : ℝ} (hr : 0 < r) :
    Set.PairwiseDisjoint Set.univ (fun a ↦ courtRectangle (spacedActionCenter r a) r) := by
  intro a₁ _ a₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hx₁0 := (mem_courtRectangle_iff.mp hx₁) 0
  have hx₂0 := (mem_courtRectangle_iff.mp hx₂) 0
  rw [spacedActionCenter_zero, Set.mem_Icc] at hx₁0 hx₂0
  let n₁ : ℕ := Fintype.equivFin TennisAction a₁
  let n₂ : ℕ := Fintype.equivFin TennisAction a₂
  have hn_ne : n₁ ≠ n₂ := fun h ↦
    hne ((Fintype.equivFin TennisAction).injective (Fin.ext h))
  have hgap : n₁ + 1 ≤ n₂ ∨ n₂ + 1 ≤ n₁ := by omega
  rcases hgap with h12 | h21
  · have h12r : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast h12
    nlinarith [hx₁0.2, hx₂0.1, hr]
  · have h21r : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast h21
    nlinarith [hx₂0.2, hx₁0.1, hr]

private lemma spacedActionRegion_subset_inboundCourt {r : ℝ} (hr : 0 < r) (a : TennisAction) :
    courtRectangle (spacedActionCenter r a) r ⊆
      Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r) := by
  intro x hx
  have hx0 := (mem_courtRectangle_iff.mp hx) 0
  have hx1 := (mem_courtRectangle_iff.mp hx) 1
  rw [spacedActionCenter_zero, Set.mem_Icc] at hx0
  rw [spacedActionCenter_one, Set.mem_Icc] at hx1
  have hn_lt : (Fintype.equivFin TennisAction a : ℕ) < 45 :=
    (Fintype.equivFin TennisAction a).isLt.trans_eq card_tennisAction
  have hn_le : ((Fintype.equivFin TennisAction a : ℕ) : ℝ) ≤ 45 := by exact_mod_cast hn_lt.le
  have hn_nn : (0 : ℝ) ≤ ((Fintype.equivFin TennisAction a : ℕ) : ℝ) := Nat.cast_nonneg _
  have habs0 : |x 0| ≤ 45 * (3 * r + 1) + r := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have habs1 : |x 1| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [PiLp.zero_apply, Real.dist_eq, sub_zero, sq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1), hr]

private lemma closedBall_subset_courtRectangle (c : CourtPoint) (r : ℝ) :
    Metric.closedBall c r ⊆ courtRectangle c r := by
  intro x hx
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two] at hx
  rw [mem_courtRectangle_iff]
  intro i
  fin_cases i <;> dsimp
  · have hle : |x 0 - c 0| ≤ √(dist (x 0) (c 0) ^ 2 + dist (x 1) (c 1) ^ 2) := by
      rw [← Real.dist_eq]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg (dist (x 1) (c 1))))
    have h0 := abs_le.mp (hle.trans hx)
    exact ⟨by linarith, by linarith⟩
  · have hle : |x 1 - c 1| ≤ √(dist (x 0) (c 0) ^ 2 + dist (x 1) (c 1) ^ 2) := by
      rw [← Real.dist_eq]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg (dist (x 0) (c 0))))
    have h1 := abs_le.mp (hle.trans hx)
    exact ⟨by linarith, by linarith⟩

private lemma toReal_executionGaussian_le_one_tenth_of_ne {S A : Type*}
    {μ : S → A → CourtPoint} {cov : S → A → CovMatrix2} {R : A → Set CourtPoint}
    (hcal : IsPerfectExecutionCalibrated μ cov R)
    (hdisj : Set.PairwiseDisjoint Set.univ R) (hmeas : ∀ a, MeasurableSet (R a))
    (s : S) {a b : A} (hne : b ≠ a) :
    (executionGaussian μ cov 1 s a (R b)).toReal ≤ 1 / 10 := by
  have hsub : R b ⊆ (R a)ᶜ := (hdisj trivial trivial hne).subset_compl_right
  calc
    (executionGaussian μ cov 1 s a (R b)).toReal
        ≤ (executionGaussian μ cov 1 s a (R a)ᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = 1 / 10 := hcal.toReal_compl s (hmeas a)

private def cPiecewise {α β : Type*} (S : Set α) (f g : α → β) (x : α) : β :=
  @ite β (x ∈ S) (Classical.propDecidable _) (f x) (g x)

private lemma cPiecewise_of_mem {α β : Type*} {S : Set α} {f g : α → β} {x : α} (hx : x ∈ S) :
    cPiecewise S f g x = f x := by
  simp [cPiecewise, hx]

private lemma cPiecewise_of_notMem {α β : Type*} {S : Set α} {f g : α → β} {x : α}
    (hx : x ∉ S) : cPiecewise S f g x = g x := by
  simp [cPiecewise, hx]

private lemma measurable_cPiecewise {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set α} (hS : MeasurableSet S) {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (cPiecewise S f g) := by
  intro B hB
  have hpre : cPiecewise S f g ⁻¹' B = (S ∩ f ⁻¹' B) ∪ (Sᶜ ∩ g ⁻¹' B) := by
    ext x
    by_cases hx : x ∈ S <;> simp [cPiecewise, hx]
  rw [hpre]
  exact (hS.inter (hf hB)).union (hS.compl.inter (hg hB))

private abbrev courtSpacedMean (r : ℝ) : CourtTransientState → TennisAction → CourtPoint :=
  fun _ b ↦ spacedActionCenter r b

private abbrev courtUnitCov : CourtTransientState → TennisAction → CovMatrix2 :=
  fun _ _ ↦ (1 : CovMatrix2)

private abbrev courtSpacedRegion (r : ℝ) (a : TennisAction) : Set CourtPoint :=
  courtRectangle (spacedActionCenter r a) r

private abbrev courtRallyState0 : CourtTransientState := ⟨0, 0, .rally⟩

private abbrev courtRallyState1 : CourtTransientState := ⟨1, 0, .rally⟩

private abbrev courtAct0 : TennisAction := .nonServe 0

private abbrev courtAct1 : TennisAction := .nonServe 1

private def courtWinLoseHalfMeasure : Measure (ShotOutcome CourtTransientState) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ShotOutcome.win +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ShotOutcome.lose

private lemma isProbabilityMeasure_courtWinLoseHalfMeasure :
    IsProbabilityMeasure courtWinLoseHalfMeasure := by
  refine ⟨?_⟩
  simp only [courtWinLoseHalfMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private def courtOutOutcomeMeasure (t : CourtTransientState) :
    Measure (ShotOutcome CourtTransientState) :=
  if t.shotType = .serve then Measure.dirac .serveFault else Measure.dirac .lose

private def courtInOutcomeMeasure (t : CourtTransientState) :
    Measure (ShotOutcome CourtTransientState) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ShotOutcome.win +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (.opponentTurn ⟨t.sigmaA, t.sigmaB, .rally⟩)

private lemma isProbabilityMeasure_courtInOutcomeMeasure (t : CourtTransientState) :
    IsProbabilityMeasure (courtInOutcomeMeasure t) := by
  refine ⟨?_⟩
  simp only [courtInOutcomeMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private def courtShotGenFun (r : ℝ) (t : CourtTransientState) :
    CourtPoint → Measure (ShotOutcome CourtTransientState) :=
  if t = ⟨0, 0, .rally⟩ then
    cPiecewise (courtRectangle (spacedActionCenter r (.nonServe 0)) r)
      (fun _ ↦ Measure.dirac (.opponentTurn ⟨1, 0, .rally⟩))
      (cPiecewise (courtRectangle (spacedActionCenter r (.nonServe 1)) r)
        (fun _ ↦ courtWinLoseHalfMeasure) (fun _ ↦ Measure.dirac .lose))
  else if t = ⟨1, 0, .rally⟩ then
    cPiecewise (courtRectangle (spacedActionCenter r (.nonServe 0)) r)
      (fun _ ↦ Measure.dirac .win) (fun _ ↦ Measure.dirac .lose)
  else
    cPiecewise (Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r))
      (fun _ ↦ courtInOutcomeMeasure t) (fun _ ↦ courtOutOutcomeMeasure t)

private lemma courtShotGenFun_t₀ (r : ℝ) :
    courtShotGenFun r courtRallyState0 =
      cPiecewise (courtSpacedRegion r courtAct0)
        (fun _ ↦ Measure.dirac (.opponentTurn courtRallyState1))
        (cPiecewise (courtSpacedRegion r courtAct1)
          (fun _ ↦ courtWinLoseHalfMeasure) (fun _ ↦ Measure.dirac .lose)) := by
  simp [courtShotGenFun, courtRallyState0, courtRallyState1, courtSpacedRegion, courtAct0,
    courtAct1]

private lemma courtShotGenFun_t₁ (r : ℝ) :
    courtShotGenFun r courtRallyState1 =
      cPiecewise (courtSpacedRegion r courtAct0)
        (fun _ ↦ Measure.dirac .win) (fun _ ↦ Measure.dirac .lose) := by
  have hne : courtRallyState1 ≠ courtRallyState0 :=
    fun h ↦ (by decide : (1 : Fin 42) ≠ 0) (congrArg CourtTransientState.sigmaA h)
  simp [courtShotGenFun, courtRallyState1, courtSpacedRegion, courtAct0, hne]

private def courtShotGenA (r : ℝ) :
    Kernel (CourtTransientState × CourtPoint) (ShotOutcome CourtTransientState) :=
  ⟨fun p ↦ courtShotGenFun r p.1 p.2,
    measurable_uncurry_of_countable fun t ↦ by
      dsimp [courtShotGenFun]
      split_ifs
      · exact measurable_cPiecewise (measurableSet_courtRectangle _ r) measurable_const
          (measurable_cPiecewise (measurableSet_courtRectangle _ r)
            measurable_const measurable_const)
      · exact measurable_cPiecewise (measurableSet_courtRectangle _ r)
          measurable_const measurable_const
      · exact measurable_cPiecewise Metric.isClosed_closedBall.measurableSet
          measurable_const measurable_const⟩

private instance instIsMarkovKernelCourtShotGenA (r : ℝ) : IsMarkovKernel (courtShotGenA r) := by
  refine ⟨fun ⟨t, x⟩ ↦ ?_⟩
  change IsProbabilityMeasure (courtShotGenFun r t x)
  dsimp [courtShotGenFun]
  split_ifs with ht0 ht1
  · by_cases hx0 : x ∈ courtRectangle (spacedActionCenter r (.nonServe 0)) r
    · rw [cPiecewise_of_mem hx0]; exact Measure.dirac.isProbabilityMeasure
    · rw [cPiecewise_of_notMem hx0]
      by_cases hx1 : x ∈ courtRectangle (spacedActionCenter r (.nonServe 1)) r
      · rw [cPiecewise_of_mem hx1]; exact isProbabilityMeasure_courtWinLoseHalfMeasure
      · rw [cPiecewise_of_notMem hx1]; exact Measure.dirac.isProbabilityMeasure
  · by_cases hx0 : x ∈ courtRectangle (spacedActionCenter r (.nonServe 0)) r
    · rw [cPiecewise_of_mem hx0]; exact Measure.dirac.isProbabilityMeasure
    · rw [cPiecewise_of_notMem hx0]; exact Measure.dirac.isProbabilityMeasure
  · by_cases hx : x ∈ Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r)
    · rw [cPiecewise_of_mem hx]; exact isProbabilityMeasure_courtInOutcomeMeasure t
    · rw [cPiecewise_of_notMem hx]
      dsimp [courtOutOutcomeMeasure]
      split_ifs <;> exact Measure.dirac.isProbabilityMeasure

private def courtShotGenB : Kernel CourtTransientState (PointState CourtTransientState) :=
  ⟨fun sBar ↦ Measure.dirac (.transient sBar), Measurable.of_discrete⟩

private instance instIsMarkovKernelCourtShotGenB : IsMarkovKernel courtShotGenB :=
  ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩

private lemma courtShotGenA_oob {r : ℝ} (hr : 0 < r) (t : CourtTransientState) (x : CourtPoint)
    (hx : x ∈ (Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r))ᶜ) :
    courtShotGenA r (t, x) {ShotOutcome.lose} ≠ 0 ∨
      courtShotGenA r (t, x) {ShotOutcome.serveFault} ≠ 0 := by
  have hx0 : x ∉ courtRectangle (spacedActionCenter r (.nonServe 0)) r :=
    fun h ↦ hx (spacedActionRegion_subset_inboundCourt hr (.nonServe 0) h)
  have hx1 : x ∉ courtRectangle (spacedActionCenter r (.nonServe 1)) r :=
    fun h ↦ hx (spacedActionRegion_subset_inboundCourt hr (.nonServe 1) h)
  have hx_in : x ∉ Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r) := hx
  change courtShotGenFun r t x {ShotOutcome.lose} ≠ 0 ∨
    courtShotGenFun r t x {ShotOutcome.serveFault} ≠ 0
  dsimp [courtShotGenFun]
  split_ifs with ht0 ht1
  · rw [cPiecewise_of_notMem hx0, cPiecewise_of_notMem hx1]
    exact Or.inl (by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete])
  · rw [cPiecewise_of_notMem hx0]
    exact Or.inl (by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete])
  · rw [cPiecewise_of_notMem hx_in]
    by_cases hs : t.shotType = .serve
    · exact Or.inr (by
        simp [courtOutOutcomeMeasure, hs, Measure.dirac_apply' _ MeasurableSet.of_discrete])
    · exact Or.inl (by
        simp [courtOutOutcomeMeasure, hs, Measure.dirac_apply' _ MeasurableSet.of_discrete])

private def courtBaselineDist (s : PointState CourtTransientState) : PMF TennisAction :=
  have hne_srv : (TennisAction.serve (.deuce, 0)) ≠ .serve (.ad, 0) :=
    fun h ↦ by injection h with h1; cases congrArg Prod.fst h1
  let halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  match s with
  | .transient t =>
    if t.shotType = .serve then
      twoPointPMF (.serve (.deuce, 0)) (.serve (.ad, 0)) hne_srv halfUnit
    else PMF.pure (.nonServe 1)
  | .win => PMF.pure (.nonServe 1)
  | .lose => PMF.pure (.nonServe 1)

private lemma isPermissibleIntentionDist_courtBaselineDist :
    IsPermissibleIntentionDist tennisPermissibleActions courtBaselineDist := by
  rw [isPermissibleIntentionDist_iff]
  intro s a ha
  rcases s with ⟨cA, cB, _ | _ | _⟩ | _ | _
  · rw [tennisPermissibleActions_serve] at ha
    have h0 : a ≠ .serve (.deuce, 0) := fun h ↦ ha (h ▸ serve_mem_serveActionsFinset _)
    have h1 : a ≠ .serve (.ad, 0) := fun h ↦ ha (h ▸ serve_mem_serveActionsFinset _)
    simp [courtBaselineDist, twoPointPMF_apply, h0, h1]
  · rw [tennisPermissibleActions_serveReturn] at ha
    have h1 : a ≠ .nonServe 1 := fun h ↦ ha (h ▸ nonServe_mem_nonServeActionsFinset 1)
    simp [courtBaselineDist, PMF.pure_apply, h1]
  · rw [tennisPermissibleActions_rally] at ha
    have h1 : a ≠ .nonServe 1 := fun h ↦ ha (h ▸ nonServe_mem_nonServeActionsFinset 1)
    simp [courtBaselineDist, PMF.pure_apply, h1]
  · rw [tennisPermissibleActions_win] at ha; exact absurd (Finset.mem_univ a) ha
  · rw [tennisPermissibleActions_lose] at ha; exact absurd (Finset.mem_univ a) ha

private lemma lintegral_resolve_dirac (t : CourtTransientState)
    (o : ShotOutcome CourtTransientState) (S : Set (PointState CourtTransientState)) :
    (∫⁻ u, shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb t u S
      ∂Measure.dirac o) =
      shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb t o S :=
  lintegral_dirac' o ((Measure.measurable_coe MeasurableSet.of_discrete).comp
    (measurable_shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb t))

private lemma lintegral_resolve_winLoseHalf (t : CourtTransientState)
    (S : Set (PointState CourtTransientState)) :
    (∫⁻ u, shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb t u S
      ∂courtWinLoseHalfMeasure) =
      (1 / 2 : ℝ≥0∞) * Measure.dirac .win S + (1 / 2 : ℝ≥0∞) * Measure.dirac .lose S := by
  rw [courtWinLoseHalfMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_resolve_dirac, lintegral_resolve_dirac,
    shotOutcomeResolveMeasure_win, shotOutcomeResolveMeasure_lose]
  simp only [smul_eq_mul]

private lemma courtGaussian_actionBellmanVal_t₁ {r : ℝ} {V : PointState CourtTransientState → ℝ}
    (hZV : IsZeroAtAbsorbing V) (ε : ℝ) (a : TennisAction) :
    actionBellmanVal
        (twoShotTransitionPMF (courtSpacedMean r) courtUnitCov
          (courtShotGenA r) courtShotGenB defaultFirstServeFaultProb ε)
        V (.transient courtRallyState1) a =
      (executionGaussian (courtSpacedMean r) courtUnitCov ε
        courtRallyState1 a (courtSpacedRegion r courtAct0)).toReal := by
  have hland_win : ∀ x,
      twoShotLandingOutcomeMeasure (courtShotGenA r) courtShotGenB defaultFirstServeFaultProb
        courtRallyState1 x {.win} = (courtSpacedRegion r courtAct0).indicator 1 x := by
    intro x
    rw [twoShotLandingOutcomeMeasure_apply]
    change ∫⁻ o, shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb
      courtRallyState1 o {.win} ∂courtShotGenFun r courtRallyState1 x =
      (courtSpacedRegion r courtAct0).indicator 1 x
    rw [courtShotGenFun_t₁]
    by_cases hx : x ∈ courtSpacedRegion r courtAct0
    · rw [cPiecewise_of_mem hx, Set.indicator_of_mem hx, lintegral_resolve_dirac]
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    · rw [cPiecewise_of_notMem hx, Set.indicator_of_notMem hx, lintegral_resolve_dirac]
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hland_tr : ∀ t' x,
      twoShotLandingOutcomeMeasure (courtShotGenA r) courtShotGenB defaultFirstServeFaultProb
        courtRallyState1 x {.transient t'} = 0 := by
    intro t' x
    rw [twoShotLandingOutcomeMeasure_apply]
    change ∫⁻ o, shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb
      courtRallyState1 o {.transient t'} ∂courtShotGenFun r courtRallyState1 x = 0
    rw [courtShotGenFun_t₁]
    by_cases hx : x ∈ courtSpacedRegion r courtAct0
    · rw [cPiecewise_of_mem hx, lintegral_resolve_dirac]
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    · rw [cPiecewise_of_notMem hx, lintegral_resolve_dirac]
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [actionBellmanVal_transient _ hZV courtRallyState1 a, twoShotTransitionPMF_transient_apply]
  simp_rw [hland_win, lintegral_indicator_one (measurableSet_courtRectangle _ r),
    twoShotTransitionPMF_transient_apply, hland_tr, lintegral_zero, ENNReal.toReal_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

private lemma courtGaussian_actionBellmanVal_t₀ {r : ℝ} (hr : 0 < r)
    {V : PointState CourtTransientState → ℝ} (hZV : IsZeroAtAbsorbing V)
    (ε : ℝ) (a : TennisAction) :
    actionBellmanVal
        (twoShotTransitionPMF (courtSpacedMean r) courtUnitCov
          (courtShotGenA r) courtShotGenB defaultFirstServeFaultProb ε)
        V (.transient courtRallyState0) a =
      (1 / 2) * (executionGaussian (courtSpacedMean r) courtUnitCov ε
          courtRallyState0 a (courtSpacedRegion r courtAct1)).toReal +
        (executionGaussian (courtSpacedMean r) courtUnitCov ε
          courtRallyState0 a (courtSpacedRegion r courtAct0)).toReal *
          V (.transient courtRallyState1) := by
  have ha₀₁ : courtAct0 ≠ courtAct1 :=
    fun h ↦ by injection h with h'; exact Fin.zero_ne_one h'
  have hdisj : Disjoint (courtSpacedRegion r courtAct0) (courtSpacedRegion r courtAct1) :=
    pairwiseDisjoint_spacedActionRegion hr trivial trivial ha₀₁
  have hland_win : ∀ x,
      twoShotLandingOutcomeMeasure (courtShotGenA r) courtShotGenB defaultFirstServeFaultProb
        courtRallyState0 x {.win} =
        (courtSpacedRegion r courtAct1).indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) x := by
    intro x
    rw [twoShotLandingOutcomeMeasure_apply]
    change ∫⁻ o, shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb
      courtRallyState0 o {.win} ∂courtShotGenFun r courtRallyState0 x =
      (courtSpacedRegion r courtAct1).indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) x
    rw [courtShotGenFun_t₀]
    by_cases hx0 : x ∈ courtSpacedRegion r courtAct0
    · have hx1 : x ∉ courtSpacedRegion r courtAct1 := Set.disjoint_left.mp hdisj hx0
      rw [cPiecewise_of_mem hx0, Set.indicator_of_notMem hx1, lintegral_resolve_dirac]
      simp [courtShotGenB, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    · rw [cPiecewise_of_notMem hx0]
      by_cases hx1 : x ∈ courtSpacedRegion r courtAct1
      · rw [cPiecewise_of_mem hx1, Set.indicator_of_mem hx1, lintegral_resolve_winLoseHalf]
        simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      · rw [cPiecewise_of_notMem hx1, Set.indicator_of_notMem hx1, lintegral_resolve_dirac]
        simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hland_tr : ∀ t' x,
      twoShotLandingOutcomeMeasure (courtShotGenA r) courtShotGenB defaultFirstServeFaultProb
        courtRallyState0 x {.transient t'} =
        if t' = courtRallyState1 then (courtSpacedRegion r courtAct0).indicator 1 x else 0 := by
    intro t' x
    rw [twoShotLandingOutcomeMeasure_apply]
    change ∫⁻ o, shotOutcomeResolveMeasure courtShotGenB defaultFirstServeFaultProb
      courtRallyState0 o {.transient t'} ∂courtShotGenFun r courtRallyState0 x =
      if t' = courtRallyState1 then (courtSpacedRegion r courtAct0).indicator 1 x else 0
    rw [courtShotGenFun_t₀]
    by_cases hx0 : x ∈ courtSpacedRegion r courtAct0
    · rw [cPiecewise_of_mem hx0, Set.indicator_of_mem hx0, lintegral_resolve_dirac]
      by_cases ht' : t' = courtRallyState1
      · subst ht'
        simp [courtShotGenB, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      · have hne_pt :
            (PointState.transient t' : PointState CourtTransientState) ≠
              .transient courtRallyState1 :=
          fun h ↦ ht' (by injection h)
        simp [courtShotGenB, ht', hne_pt, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    · rw [cPiecewise_of_notMem hx0, Set.indicator_of_notMem hx0, ite_self]
      by_cases hx1 : x ∈ courtSpacedRegion r courtAct1
      · rw [cPiecewise_of_mem hx1, lintegral_resolve_winLoseHalf]
        simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      · rw [cPiecewise_of_notMem hx1, lintegral_resolve_dirac]
        simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [actionBellmanVal_transient _ hZV courtRallyState0 a, twoShotTransitionPMF_transient_apply]
  simp_rw [hland_win, lintegral_indicator (measurableSet_courtRectangle _ r), lintegral_const,
    Measure.restrict_apply_univ, ENNReal.toReal_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [hhalf]
  congr 1
  rw [Finset.sum_eq_single courtRallyState1]
  · rw [twoShotTransitionPMF_transient_apply]
    simp only [hland_tr, ↓reduceIte]
    rw [lintegral_indicator_one (measurableSet_courtRectangle _ r)]
  · intro t' _ ht'
    rw [twoShotTransitionPMF_transient_apply]
    simp only [hland_tr, ht', ↓reduceIte]
    simp
  · intro hmem; exact absurd (Finset.mem_univ courtRallyState1) hmem

/-- End-to-end joint non-vacuity on `CourtTransientState` (`5,292` states), `TennisAction` (`45`
intentions), and `tennisPermissibleActions`: there exist calibrated Gaussian shot parameters `μ`,
`cov`, pairwise-disjoint inbound action regions `R`, a bounded measurable `inboundCourt`, Markov
kernels `G_A` and `G_B`, and a permissible intention distribution `f` jointly satisfying
`IsPerfectExecutionCalibrated μ cov R` ($90\%$ mass at $\varepsilon = 1$), `Set.PairwiseDisjoint`,
`R a ⊆ inboundCourt`, positive-definiteness, bounded convex `StarConvex ℝ` target geometry, and
`isAbsorbingMDP_twoShot_of_oob` with `defaultFirstServeFaultProb` (`0.91`) for all
$\varepsilon > 0$, with $0 < V_\varepsilon^{\hat\pi} \le V_\varepsilon^* < 1$ at a rally state for
every $\varepsilon > 0$ (including $\varepsilon = 1$ and $\varepsilon = 13$). -/
theorem exists_tennisCourt_gaussianMDP_nonvacuous :
    ∃ (μ : CourtTransientState → TennisAction → CourtPoint)
      (cov : CourtTransientState → TennisAction → CovMatrix2)
      (R : TennisAction → Set CourtPoint) (inboundCourt : Set CourtPoint)
      (G_A : Kernel (CourtTransientState × CourtPoint) (ShotOutcome CourtTransientState))
      (G_B : Kernel CourtTransientState (PointState CourtTransientState))
      (_ : IsMarkovKernel G_A) (_ : IsMarkovKernel G_B)
      (f : PointState CourtTransientState → PMF TennisAction)
      (hf : IsPermissibleIntentionDist tennisPermissibleActions f)
      (hMDP : ∀ ε > 0, IsAbsorbingMDP
        (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb ε)
        tennisPermissibleActions) (t₀ : CourtTransientState),
      IsPerfectExecutionCalibrated μ cov R ∧
      (Set.PairwiseDisjoint Set.univ R ∧ ∀ a, R a ⊆ inboundCourt) ∧
      (∀ t a, (cov t a).PosDef ∧ MeasurableSet (R a) ∧ Bornology.IsBounded (R a) ∧
        _root_.Convex ℝ (R a) ∧ _root_.StarConvex ℝ (μ t a) (R a)) ∧
      (Bornology.IsBounded inboundCourt ∧ MeasurableSet inboundCourt ∧
        ∀ t x, x ∈ inboundCourtᶜ →
          G_A (t, x) {ShotOutcome.lose} ≠ 0 ∨ G_A (t, x) {ShotOutcome.serveFault} ≠ 0) ∧
      t₀ ∈ CourtTransientState.rallyStates ∧
      (∀ ε (hε : 0 < ε),
        0 < mrpValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb ε)
            tennisPermissibleActions (hMDP ε hε) f hf (.transient t₀) ∧
        mdpOptimalValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb ε)
            tennisPermissibleActions (hMDP ε hε) (.transient t₀) < 1) := by
  classical
  obtain ⟨r, hr_pos, _, hcal_gen⟩ := exists_calibrated_courtRectangle
  let inboundCourt : Set CourtPoint := Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r)
  have hbdd_in : Bornology.IsBounded inboundCourt := Metric.isBounded_closedBall
  have hmeas_in : MeasurableSet inboundCourt := Metric.isClosed_closedBall.measurableSet
  have hoob := courtShotGenA_oob hr_pos
  have hp_lt : (defaultFirstServeFaultProb : ℝ) < 1 := by
    rw [coe_defaultFirstServeFaultProb]; norm_num
  have hMDP : ∀ ε > 0, IsAbsorbingMDP
      (twoShotTransitionPMF (courtSpacedMean r) courtUnitCov (courtShotGenA r) courtShotGenB
        defaultFirstServeFaultProb ε) tennisPermissibleActions := fun ε hε ↦
    isAbsorbingMDP_twoShot_of_oob (courtSpacedMean r) courtUnitCov (courtShotGenA r) courtShotGenB
      hp_lt hbdd_in tennisPermissibleActions_nonempty (fun _ _ _ ↦ posDef_one_covMatrix2) hoob hε
  have hf := isPermissibleIntentionDist_courtBaselineDist
  refine ⟨courtSpacedMean r, courtUnitCov, courtSpacedRegion r, inboundCourt, courtShotGenA r,
    courtShotGenB, inferInstance, inferInstance, courtBaselineDist, hf, hMDP, courtRallyState0,
    hcal_gen CourtTransientState TennisAction (spacedActionCenter r),
    ⟨pairwiseDisjoint_spacedActionRegion hr_pos, spacedActionRegion_subset_inboundCourt hr_pos⟩,
    fun _ a ↦ ⟨posDef_one_covMatrix2, measurableSet_courtRectangle (spacedActionCenter r a) r,
      isBounded_courtRectangle (spacedActionCenter r a) r,
      convex_courtRectangle (spacedActionCenter r a) r,
      starConvex_courtRectangle (spacedActionCenter r a) hr_pos.le⟩,
    ⟨hbdd_in, hmeas_in, hoob⟩, CourtTransientState.mem_rallyStates_iff.mpr rfl,
    fun ε hε ↦ ⟨?_, ?_⟩⟩
  · have ha₁_mem : courtAct1 ∈ tennisPermissibleActions (.transient courtRallyState0) :=
      (tennisPermissibleActions_rally 0 0).symm ▸ nonServe_mem_nonServeActionsFinset 1
    refine zero_lt_mrpValue_transient_of_exists_pos_win (hMDP ε hε) hf ha₁_mem
      (by simp [courtBaselineDist, courtAct1]) ?_
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hmap_eq : executionGaussian (courtSpacedMean r) courtUnitCov ε courtRallyState0
        courtAct1 =
        (ProbabilityTheory.stdGaussian CourtPoint).map
          (fun z ↦ spacedActionCenter r courtAct1 + Real.sqrt ε • z) := by
      rw [executionGaussian_eq_map_stdGaussian (courtSpacedMean r) courtUnitCov hε.le
        Matrix.PosSemidef.one]
      simp [courtSpacedMean, courtUnitCov]
    have hpre : Metric.closedBall (0 : CourtPoint) (r / Real.sqrt ε) ⊆
        (fun z ↦ spacedActionCenter r courtAct1 + Real.sqrt ε • z) ⁻¹'
          Metric.closedBall (spacedActionCenter r courtAct1) r := by
      intro z hz
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact (mul_le_mul_of_nonneg_left hz hsqrt_pos.le).trans_eq
        (mul_div_cancel₀ r hsqrt_pos.ne')
    have hpos_std : 0 < ProbabilityTheory.stdGaussian CourtPoint
        (Metric.closedBall (0 : CourtPoint) (r / Real.sqrt ε)) := by
      have hreal := (multivariateGaussian_one_closedBall_pos_and_lt_one 0
        (div_pos hr_pos hsqrt_pos)).1
      rw [ProbabilityTheory.multivariateGaussian_zero_one] at hreal
      exact pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hreal; linarith
    have hgauss_pos : 0 < executionGaussian (courtSpacedMean r) courtUnitCov ε courtRallyState0
        courtAct1 (courtSpacedRegion r courtAct1) := by
      refine hpos_std.trans_le ((measure_mono hpre).trans ?_)
      rw [← Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet, ← hmap_eq]
      exact measure_mono (closedBall_subset_courtRectangle (spacedActionCenter r courtAct1) r)
    have hZV : IsZeroAtAbsorbing (0 : PointState CourtTransientState → ℝ) :=
      isZeroAtAbsorbing_iff.mpr ⟨rfl, rfl⟩
    have hact := courtGaussian_actionBellmanVal_t₀ hr_pos hZV ε courtAct1
    rw [actionBellmanVal_transient _ hZV courtRallyState0 courtAct1] at hact
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hact
    intro h0
    rw [h0, ENNReal.toReal_zero] at hact
    have hpos_real : 0 < (executionGaussian (courtSpacedMean r) courtUnitCov ε courtRallyState0
        courtAct1 (courtSpacedRegion r courtAct1)).toReal :=
      ENNReal.toReal_pos hgauss_pos.ne' (measure_ne_top _ _)
    linarith
  · refine mdpOptimalValue_transient_lt_one_of_forall_lose_ne_zero (hMDP ε hε) fun a _ ↦ ?_
    rw [twoShotTransitionPMF_transient_apply]
    have hcompl_ne : executionGaussian (courtSpacedMean r) courtUnitCov ε courtRallyState0 a
        inboundCourtᶜ ≠ 0 :=
      executionGaussian_compl_ne_zero_of_isBounded (courtSpacedMean r) courtUnitCov
        posDef_one_covMatrix2 hε hbdd_in
    have hbound : executionGaussian (courtSpacedMean r) courtUnitCov ε courtRallyState0 a
        inboundCourtᶜ ≤
        ∫⁻ x, twoShotLandingOutcomeMeasure (courtShotGenA r) courtShotGenB
          defaultFirstServeFaultProb courtRallyState0 x {.lose}
          ∂executionGaussian (courtSpacedMean r) courtUnitCov ε courtRallyState0 a := by
      rw [← lintegral_indicator_one hmeas_in.compl]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ inboundCourtᶜ
      · have hx0 : x ∉ courtSpacedRegion r courtAct0 :=
          fun h ↦ hx (spacedActionRegion_subset_inboundCourt hr_pos courtAct0 h)
        have hx1 : x ∉ courtSpacedRegion r courtAct1 :=
          fun h ↦ hx (spacedActionRegion_subset_inboundCourt hr_pos courtAct1 h)
        have hl1 : courtShotGenA r (courtRallyState0, x) {ShotOutcome.lose} = 1 := by
          change courtShotGenFun r courtRallyState0 x {ShotOutcome.lose} = 1
          rw [courtShotGenFun_t₀, cPiecewise_of_notMem hx0, cPiecewise_of_notMem hx1]
          simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
        rw [Set.indicator_of_mem hx, Pi.one_apply,
          (twoShotLandingOutcomeMeasure_of_lose_eq_one (courtShotGenA r) courtShotGenB
            defaultFirstServeFaultProb hl1).1]
      · simp [hx]
    exact fun h0 ↦ hcompl_ne (le_antisymm (h0 ▸ hbound) bot_le)

/-- Calibrated Gaussian `twoShotTransitionPMF` witness on `PointState CourtTransientState` (`5,292`
transient states) and `TennisAction` (`45` pairwise-disjoint inbound intentions) for the absorbing
boundary convention at `s = .win` in Theorem 1 (``): under all standing Section
4.1.3 hypotheses at $\varepsilon = 1$, `mrpValue` and the `winTransitionEvent` probability at `.win`
equal `0`, whereas the state-absorption probability `eventuallyWinEvent` equals `1`. -/
theorem exists_court_gaussian_mrpValue_win_ne_eventuallyWin_prob :
    ∃ (μ : CourtTransientState → TennisAction → CourtPoint)
      (cov : CourtTransientState → TennisAction → CovMatrix2)
      (R : TennisAction → Set CourtPoint) (inboundCourt : Set CourtPoint)
      (G_A : Kernel (CourtTransientState × CourtPoint) (ShotOutcome CourtTransientState))
      (G_B : Kernel CourtTransientState (PointState CourtTransientState))
      (_ : IsMarkovKernel G_A) (_ : IsMarkovKernel G_B)
      (f : PointState CourtTransientState → PMF TennisAction)
      (hf : IsPermissibleIntentionDist tennisPermissibleActions f)
      (hMDP : IsAbsorbingMDP
        (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
        tennisPermissibleActions),
      IsPerfectExecutionCalibrated μ cov R ∧
      (Set.PairwiseDisjoint Set.univ R ∧ ∀ a, R a ⊆ inboundCourt) ∧
      (∀ t a, (cov t a).PosDef ∧ MeasurableSet (R a) ∧ Bornology.IsBounded (R a) ∧
        _root_.Convex ℝ (R a) ∧ _root_.StarConvex ℝ (μ t a) (R a)) ∧
      (Bornology.IsBounded inboundCourt ∧ MeasurableSet inboundCourt ∧
        ∀ t x, x ∈ inboundCourtᶜ →
          G_A (t, x) {ShotOutcome.lose} ≠ 0 ∨ G_A (t, x) {ShotOutcome.serveFault} ≠ 0) ∧
      mrpValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          tennisPermissibleActions hMDP f hf .win = 0 ∧
      (policyPathLaw (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          f .win winTransitionEvent).toReal = 0 ∧
      (policyPathLaw (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          f .win eventuallyWinEvent).toReal = 1 := by
  obtain ⟨μ, cov, R, inboundCourt, G_A, G_B, hMK_A, hMK_B, f, hf, hMDP_all, _,
    hcal, hdisj, hgeom, hoob, _, _⟩ := exists_tennisCourt_gaussianMDP_nonvacuous
  have : IsMarkovKernel G_A := hMK_A
  have : IsMarkovKernel G_B := hMK_B
  let P₁ := twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1
  let hMDP₁ := hMDP_all 1 zero_lt_one
  obtain ⟨hval0, hev1, _⟩ :=
    mrpValue_win_ne_eventuallyWin_prob P₁ tennisPermissibleActions hMDP₁ f hf
  have hwt0 : (policyPathLaw P₁ f .win winTransitionEvent).toReal = 0 := by
    rw [← mrpValue_eq_winTransition_prob P₁ tennisPermissibleActions hMDP₁ f hf .win, hval0]
  exact ⟨μ, cov, R, inboundCourt, G_A, G_B, hMK_A, hMK_B, f, hf, hMDP₁,
    hcal, hdisj, hgeom, hoob, hval0, hwt0, hev1⟩

/-- Calibrated Gaussian `twoShotTransitionPMF` counterexample on `PointState CourtTransientState`
(`5,292` transient states) and `TennisAction` (`45` pairwise-disjoint inbound intentions) for
chronological versus backward two-step rollout indexing in Section 4.2.2 Equation (7): under all
standing Section 4.1.3 calibration, covariance, and out-of-bounds hypotheses at $\varepsilon = 1$,
both greedy decision rules $d_1$ (against `mrpValue`) and $d_2$ (against
`nStepLookaheadValue ... 1`) are uniquely determined at two rally states `t₀` and `t₁`, yet
chronological evaluation `evalDetPrefix P₁ [d₁, d₂]` at `t₀` is at most `27 / 50`, strictly below
`81 / 100 ≤ nStepLookaheadValue P₁ ... 2 (.transient t₀)`. -/
theorem exists_court_gaussian_chronological_lt_nStepLookaheadValue :
    ∃ (μ : CourtTransientState → TennisAction → CourtPoint)
      (cov : CourtTransientState → TennisAction → CovMatrix2)
      (R : TennisAction → Set CourtPoint) (inboundCourt : Set CourtPoint)
      (G_A : Kernel (CourtTransientState × CourtPoint) (ShotOutcome CourtTransientState))
      (G_B : Kernel CourtTransientState (PointState CourtTransientState))
      (_ : IsMarkovKernel G_A) (_ : IsMarkovKernel G_B)
      (f : PointState CourtTransientState → PMF TennisAction)
      (hf : IsPermissibleIntentionDist tennisPermissibleActions f)
      (hMDP : IsAbsorbingMDP
        (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
        tennisPermissibleActions) (t₀ t₁ : CourtTransientState),
      IsPerfectExecutionCalibrated μ cov R ∧
      (Set.PairwiseDisjoint Set.univ R ∧ ∀ a, R a ⊆ inboundCourt) ∧
      (∀ t a, (cov t a).PosDef ∧ MeasurableSet (R a) ∧ Bornology.IsBounded (R a) ∧
        _root_.Convex ℝ (R a) ∧ _root_.StarConvex ℝ (μ t a) (R a)) ∧
      (Bornology.IsBounded inboundCourt ∧ MeasurableSet inboundCourt ∧
        ∀ t x, x ∈ inboundCourtᶜ →
          G_A (t, x) {ShotOutcome.lose} ≠ 0 ∨ G_A (t, x) {ShotOutcome.serveFault} ≠ 0) ∧
      t₀ ∈ CourtTransientState.rallyStates ∧ t₁ ∈ CourtTransientState.rallyStates ∧
      (∀ d₁, IsGreedyRuleFor
          (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          tennisPermissibleActions
          (mrpValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
            tennisPermissibleActions hMDP f hf) d₁ →
        d₁ (.transient t₀) = .nonServe 1 ∧ d₁ (.transient t₁) = .nonServe 0) ∧
      (∀ d₂, IsGreedyRuleFor
          (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          tennisPermissibleActions
          (nStepLookaheadValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
            tennisPermissibleActions hMDP f hf 1) d₂ →
        d₂ (.transient t₀) = .nonServe 0 ∧ d₂ (.transient t₁) = .nonServe 0) ∧
      (∀ d₁ d₂,
        IsGreedyRuleFor
          (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          tennisPermissibleActions
          (mrpValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
            tennisPermissibleActions hMDP f hf) d₁ →
        IsGreedyRuleFor
          (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          tennisPermissibleActions
          (nStepLookaheadValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
            tennisPermissibleActions hMDP f hf 1) d₂ →
        evalDetPrefix (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1) [d₁, d₂]
            (mrpValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
              tennisPermissibleActions hMDP f hf) (.transient t₀) ≤ 27 / 50 ∧
          81 / 100 ≤ nStepLookaheadValue
            (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
            tennisPermissibleActions hMDP f hf 2 (.transient t₀)) := by
  classical
  obtain ⟨r, hr_pos, _, hcal_gen⟩ := exists_calibrated_courtRectangle
  let inboundCourt : Set CourtPoint := Metric.closedBall (0 : CourtPoint) (46 * (3 * r + 1) + 2 * r)
  have hbdd_in : Bornology.IsBounded inboundCourt := Metric.isBounded_closedBall
  have hmeas_in : MeasurableSet inboundCourt := Metric.isClosed_closedBall.measurableSet
  have hoob := courtShotGenA_oob hr_pos
  have hp_lt : (defaultFirstServeFaultProb : ℝ) < 1 := by
    rw [coe_defaultFirstServeFaultProb]; norm_num
  have hMDP : IsAbsorbingMDP
      (twoShotTransitionPMF (courtSpacedMean r) courtUnitCov (courtShotGenA r) courtShotGenB
        defaultFirstServeFaultProb 1) tennisPermissibleActions :=
    isAbsorbingMDP_twoShot_of_oob (courtSpacedMean r) courtUnitCov (courtShotGenA r) courtShotGenB
      hp_lt hbdd_in tennisPermissibleActions_nonempty (fun _ _ _ ↦ posDef_one_covMatrix2) hoob
      zero_lt_one
  let P₁ := twoShotTransitionPMF (courtSpacedMean r) courtUnitCov (courtShotGenA r) courtShotGenB
    defaultFirstServeFaultProb 1
  have hcal : IsPerfectExecutionCalibrated (courtSpacedMean r) courtUnitCov (courtSpacedRegion r) :=
    hcal_gen CourtTransientState TennisAction (spacedActionCenter r)
  have hdisj : Set.PairwiseDisjoint Set.univ (courtSpacedRegion r) :=
    pairwiseDisjoint_spacedActionRegion hr_pos
  have hR_meas : ∀ a, MeasurableSet (courtSpacedRegion r a) :=
    fun a ↦ measurableSet_courtRectangle (spacedActionCenter r a) r
  have hf := isPermissibleIntentionDist_courtBaselineDist
  have ha₀₁ : courtAct0 ≠ courtAct1 := fun h ↦ by injection h with h'; exact Fin.zero_ne_one h'
  have ha₀_mem0 : courtAct0 ∈ tennisPermissibleActions (.transient courtRallyState0) :=
    (tennisPermissibleActions_rally 0 0).symm ▸ nonServe_mem_nonServeActionsFinset 0
  have ha₁_mem0 : courtAct1 ∈ tennisPermissibleActions (.transient courtRallyState0) :=
    (tennisPermissibleActions_rally 0 0).symm ▸ nonServe_mem_nonServeActionsFinset 1
  have ha₀_mem1 : courtAct0 ∈ tennisPermissibleActions (.transient courtRallyState1) :=
    (tennisPermissibleActions_rally 1 0).symm ▸ nonServe_mem_nonServeActionsFinset 0
  let V₀ := mrpValue P₁ tennisPermissibleActions hMDP courtBaselineDist hf
  let V₁ := nStepLookaheadValue P₁ tennisPermissibleActions hMDP courtBaselineDist hf 1
  have hZV₀ : IsZeroAtAbsorbing V₀ :=
    isZeroAtAbsorbing_mrpValue P₁ tennisPermissibleActions hMDP courtBaselineDist hf
  have hZV₁ : IsZeroAtAbsorbing V₁ :=
    isZeroAtAbsorbing_nStepLookaheadValue P₁ tennisPermissibleActions hMDP courtBaselineDist hf 1
  have hp_eq : ∀ t b,
      (executionGaussian (courtSpacedMean r) courtUnitCov 1 t b
        (courtSpacedRegion r b)).toReal = 9 / 10 :=
    (isPerfectExecutionCalibrated_iff (courtSpacedMean r) courtUnitCov (courtSpacedRegion r)).mp
      hcal
  have hp_le : ∀ t a b, b ≠ a →
      (executionGaussian (courtSpacedMean r) courtUnitCov 1 t a
        (courtSpacedRegion r b)).toReal ≤ 1 / 10 :=
    fun t a b hne ↦ toReal_executionGaussian_le_one_tenth_of_ne hcal hdisj hR_meas t hne
  have hV₀_t₁_nn : 0 ≤ V₀ (.transient courtRallyState1) :=
    zero_le_mrpValue P₁ tennisPermissibleActions hMDP courtBaselineDist hf
      (.transient courtRallyState1)
  have hV₀_t₁_le : V₀ (.transient courtRallyState1) ≤ 1 / 10 := by
    have hfix := congrFun (mrpBellmanOp_mrpValue P₁ tennisPermissibleActions hMDP
      courtBaselineDist hf) (.transient courtRallyState1)
    have hf_t₁ : courtBaselineDist (.transient courtRallyState1) = PMF.pure courtAct1 := by
      simp [courtBaselineDist, courtAct1]
    rw [mrpBellmanOp_apply, hf_t₁] at hfix
    simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hfix
    change actionBellmanVal P₁ V₀ (.transient courtRallyState1) courtAct1 =
      V₀ (.transient courtRallyState1) at hfix
    rw [← hfix, courtGaussian_actionBellmanVal_t₁ hZV₀ 1 courtAct1]
    exact hp_le courtRallyState1 courtAct1 courtAct0 ha₀₁
  have hd₁_uniq : ∀ d₁, IsGreedyRuleFor P₁ tennisPermissibleActions V₀ d₁ →
      d₁ (.transient courtRallyState0) = courtAct1 ∧
        d₁ (.transient courtRallyState1) = courtAct0 := by
    intro d₁ hd₁
    refine ⟨hd₁.eq_of_strict_max ha₁_mem0 fun a _ hne1 ↦ ?_,
      hd₁.eq_of_strict_max ha₀_mem1 fun a _ hne0 ↦ ?_⟩
    · rw [courtGaussian_actionBellmanVal_t₀ hr_pos hZV₀ 1 a,
        courtGaussian_actionBellmanVal_t₀ hr_pos hZV₀ 1 courtAct1]
      have h_low :
          (1 / 2) * (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
              (courtSpacedRegion r courtAct1)).toReal +
            (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
              (courtSpacedRegion r courtAct0)).toReal * V₀ (.transient courtRallyState1) ≤
            7 / 50 := by
        have hp1 := hp_le courtRallyState0 a courtAct1 hne1.symm
        have hp0 : (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
            (courtSpacedRegion r courtAct0)).toReal ≤ 9 / 10 := by
          by_cases h0 : a = courtAct0
          · subst h0; exact (hp_eq courtRallyState0 courtAct0).le
          · linarith [hp_le courtRallyState0 a courtAct0 (Ne.symm h0)]
        have hp0_nn : 0 ≤ (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
            (courtSpacedRegion r courtAct0)).toReal := ENNReal.toReal_nonneg
        nlinarith
      have h_high : 9 / 20 ≤
          (1 / 2) * (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0
              courtAct1 (courtSpacedRegion r courtAct1)).toReal +
            (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 courtAct1
              (courtSpacedRegion r courtAct0)).toReal * V₀ (.transient courtRallyState1) := by
        have hp1_eq := hp_eq courtRallyState0 courtAct1
        have hp0_nn : 0 ≤ (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0
            courtAct1 (courtSpacedRegion r courtAct0)).toReal := ENNReal.toReal_nonneg
        nlinarith
      linarith
    · rw [courtGaussian_actionBellmanVal_t₁ hZV₀ 1 a,
        courtGaussian_actionBellmanVal_t₁ hZV₀ 1 courtAct0]
      linarith [hp_le courtRallyState1 a courtAct0 hne0.symm, hp_eq courtRallyState1 courtAct0]
  have hV₁_t₁ : V₁ (.transient courtRallyState1) = 9 / 10 := by
    change nStepLookaheadValue P₁ tennisPermissibleActions hMDP courtBaselineDist hf 1
      (.transient courtRallyState1) = 9 / 10
    rw [← actionBellmanVal_nStepGreedyRule_one P₁ tennisPermissibleActions hMDP courtBaselineDist
      hf (.transient courtRallyState1),
      (hd₁_uniq _ (isGreedyRuleFor_nStepGreedyRule_one P₁ tennisPermissibleActions hMDP
        courtBaselineDist hf)).2,
      courtGaussian_actionBellmanVal_t₁ hZV₀ 1 courtAct0]
    exact hp_eq courtRallyState1 courtAct0
  have hd₂_uniq : ∀ d₂, IsGreedyRuleFor P₁ tennisPermissibleActions V₁ d₂ →
      d₂ (.transient courtRallyState0) = courtAct0 ∧
        d₂ (.transient courtRallyState1) = courtAct0 := by
    intro d₂ hd₂
    refine ⟨hd₂.eq_of_strict_max ha₀_mem0 fun a _ hne0 ↦ ?_,
      hd₂.eq_of_strict_max ha₀_mem1 fun a _ hne0 ↦ ?_⟩
    · rw [courtGaussian_actionBellmanVal_t₀ hr_pos hZV₁ 1 a,
        courtGaussian_actionBellmanVal_t₀ hr_pos hZV₁ 1 courtAct0, hV₁_t₁]
      have h_low :
          (1 / 2) * (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
              (courtSpacedRegion r courtAct1)).toReal +
            (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
              (courtSpacedRegion r courtAct0)).toReal * (9 / 10) ≤ 27 / 50 := by
        have hp0 := hp_le courtRallyState0 a courtAct0 hne0.symm
        have hp1 : (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 a
            (courtSpacedRegion r courtAct1)).toReal ≤ 9 / 10 := by
          by_cases h1 : a = courtAct1
          · subst h1; exact (hp_eq courtRallyState0 courtAct1).le
          · linarith [hp_le courtRallyState0 a courtAct1 (Ne.symm h1)]
        nlinarith
      have h_high : 81 / 100 ≤
          (1 / 2) * (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0
              courtAct0 (courtSpacedRegion r courtAct1)).toReal +
            (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0 courtAct0
              (courtSpacedRegion r courtAct0)).toReal * (9 / 10) := by
        have hp0_eq := hp_eq courtRallyState0 courtAct0
        have hp1_nn : 0 ≤ (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0
            courtAct0 (courtSpacedRegion r courtAct1)).toReal := ENNReal.toReal_nonneg
        nlinarith
      linarith
    · rw [courtGaussian_actionBellmanVal_t₁ hZV₁ 1 a,
        courtGaussian_actionBellmanVal_t₁ hZV₁ 1 courtAct0]
      linarith [hp_le courtRallyState1 a courtAct0 hne0.symm, hp_eq courtRallyState1 courtAct0]
  have hV₂_ge : 81 / 100 ≤ nStepLookaheadValue P₁ tennisPermissibleActions hMDP courtBaselineDist
      hf 2 (.transient courtRallyState0) := by
    have h2 : 1 ≤ 2 := by decide
    have hg2 := isGreedyRuleFor_nStepGreedyRule_of_one_le P₁ tennisPermissibleActions hMDP
      courtBaselineDist hf h2
    rw [← actionBellmanVal_nStepGreedyRule_of_one_le P₁ tennisPermissibleActions hMDP
      courtBaselineDist hf h2 (.transient courtRallyState0), (hd₂_uniq _ hg2).1]
    change 81 / 100 ≤ actionBellmanVal P₁ V₁ (.transient courtRallyState0) courtAct0
    rw [courtGaussian_actionBellmanVal_t₀ hr_pos hZV₁ 1 courtAct0, hV₁_t₁]
    have hp0_eq := hp_eq courtRallyState0 courtAct0
    have hp1_nn : 0 ≤ (executionGaussian (courtSpacedMean r) courtUnitCov 1 courtRallyState0
        courtAct0 (courtSpacedRegion r courtAct1)).toReal := ENNReal.toReal_nonneg
    nlinarith
  refine ⟨courtSpacedMean r, courtUnitCov, courtSpacedRegion r, inboundCourt, courtShotGenA r,
    courtShotGenB, inferInstance, inferInstance, courtBaselineDist, hf, hMDP, courtRallyState0,
    courtRallyState1, hcal, ⟨hdisj, spacedActionRegion_subset_inboundCourt hr_pos⟩,
    fun _ a ↦ ⟨posDef_one_covMatrix2, measurableSet_courtRectangle (spacedActionCenter r a) r,
      isBounded_courtRectangle (spacedActionCenter r a) r,
      convex_courtRectangle (spacedActionCenter r a) r,
      starConvex_courtRectangle (spacedActionCenter r a) hr_pos.le⟩,
    ⟨hbdd_in, hmeas_in, hoob⟩, CourtTransientState.mem_rallyStates_iff.mpr rfl,
    CourtTransientState.mem_rallyStates_iff.mpr rfl, hd₁_uniq, hd₂_uniq,
    fun d₁ d₂ hd₁ hd₂ ↦ ⟨?_, hV₂_ge⟩⟩
  change IsGreedyRuleFor P₁ tennisPermissibleActions V₀ d₁ at hd₁
  change IsGreedyRuleFor P₁ tennisPermissibleActions V₁ d₂ at hd₂
  change evalDetPrefix P₁ [d₁, d₂] V₀ (.transient courtRallyState0) ≤ 27 / 50
  have hZW : IsZeroAtAbsorbing (evalDetPrefix P₁ [d₂] V₀) :=
    isZeroAtAbsorbing_evalDetPrefix hMDP.isAbsorbingTransition [d₂] hZV₀
  have hW_t₁ : evalDetPrefix P₁ [d₂] V₀ (.transient courtRallyState1) = 9 / 10 := by
    rw [evalDetPrefix_cons, evalDetPrefix_nil, (hd₂_uniq d₂ hd₂).2,
      courtGaussian_actionBellmanVal_t₁ hZV₀ 1 courtAct0]
    exact hp_eq courtRallyState1 courtAct0
  rw [evalDetPrefix_cons, (hd₁_uniq d₁ hd₁).1,
    courtGaussian_actionBellmanVal_t₀ hr_pos hZW 1 courtAct1, hW_t₁]
  have hp1_eq := hp_eq courtRallyState0 courtAct1
  have hp0_le := hp_le courtRallyState0 courtAct1 courtAct0 ha₀₁
  nlinarith

/-- Path-space point-win probability separation on calibrated Gaussian `twoShotTransitionPMF`
over `PointState CourtTransientState` (`5,292` transient states) and `TennisAction` (`45`
pairwise-disjoint inbound intentions): under all standing Section 4.1.3 hypotheses at
$\varepsilon = 1$, the `eventuallyWinEvent` probability under chronological rollout
`chronologicalRolloutSchedule` $(d^1, d^2, \hat d, \ldots)$ is at most `27 / 50`, strictly below
`81 / 100 ≤ nStepLookaheadValue ... 2` (the exact `eventuallyWinEvent` probability under backward
dynamic-programming rollout `nStepRolloutSchedule` $(d^2, d^1, \hat d, \ldots)$). -/
theorem exists_court_gaussian_chronological_winProb_lt_nStepLookaheadValue :
    ∃ (μ : CourtTransientState → TennisAction → CourtPoint)
      (cov : CourtTransientState → TennisAction → CovMatrix2)
      (R : TennisAction → Set CourtPoint) (inboundCourt : Set CourtPoint)
      (G_A : Kernel (CourtTransientState × CourtPoint) (ShotOutcome CourtTransientState))
      (G_B : Kernel CourtTransientState (PointState CourtTransientState))
      (_ : IsMarkovKernel G_A) (_ : IsMarkovKernel G_B)
      (f : PointState CourtTransientState → PMF TennisAction)
      (hf : IsPermissibleIntentionDist tennisPermissibleActions f)
      (hMDP : IsAbsorbingMDP
        (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
        tennisPermissibleActions) (t₀ : CourtTransientState),
      IsPerfectExecutionCalibrated μ cov R ∧
      (Set.PairwiseDisjoint Set.univ R ∧ ∀ a, R a ⊆ inboundCourt) ∧
      (∀ t a, (cov t a).PosDef ∧ MeasurableSet (R a) ∧ Bornology.IsBounded (R a) ∧
        _root_.Convex ℝ (R a) ∧ _root_.StarConvex ℝ (μ t a) (R a)) ∧
      (Bornology.IsBounded inboundCourt ∧ MeasurableSet inboundCourt ∧
        ∀ t x, x ∈ inboundCourtᶜ →
          G_A (t, x) {ShotOutcome.lose} ≠ 0 ∨ G_A (t, x) {ShotOutcome.serveFault} ≠ 0) ∧
      t₀ ∈ CourtTransientState.rallyStates ∧
      (nonstatPolicyPathLaw (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
        (chronologicalRolloutSchedule f
          (nStepGreedyRule (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
            tennisPermissibleActions hMDP f hf) 2)
        (.transient t₀) eventuallyWinEvent).toReal ≤ 27 / 50 ∧
      81 / 100 ≤ nStepLookaheadValue
        (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
        tennisPermissibleActions hMDP f hf 2 (.transient t₀) ∧
      nStepLookaheadValue (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          tennisPermissibleActions hMDP f hf 2 (.transient t₀) =
        (nonstatPolicyPathLaw (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
          (nStepRolloutSchedule f
            (nStepGreedyRule (twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1)
              tennisPermissibleActions hMDP f hf) 2)
          (.transient t₀) eventuallyWinEvent).toReal := by
  obtain ⟨μ, cov, R, inboundCourt, G_A, G_B, hMK_A, hMK_B, f, hf, hMDP, t₀, _,
    hcal, hdisj, hgeom, hoob, ht₀, _, _, _, hbounds⟩ :=
    exists_court_gaussian_chronological_lt_nStepLookaheadValue
  have : IsMarkovKernel G_A := hMK_A
  have : IsMarkovKernel G_B := hMK_B
  let P₁ := twoShotTransitionPMF μ cov G_A G_B defaultFirstServeFaultProb 1
  have hne : (PointState.transient t₀ : PointState CourtTransientState) ≠ .win := by simp
  have h2 : 1 ≤ 2 := by decide
  have hpair := hbounds
    (nStepGreedyRule P₁ tennisPermissibleActions hMDP f hf 1)
    (nStepGreedyRule P₁ tennisPermissibleActions hMDP f hf 2)
    (isGreedyRuleFor_nStepGreedyRule_one P₁ tennisPermissibleActions hMDP f hf)
    (isGreedyRuleFor_nStepGreedyRule_of_one_le P₁ tennisPermissibleActions hMDP f hf h2)
  have hlist : chronologicalGreedyPrefix P₁ tennisPermissibleActions hMDP f hf 2 =
      [nStepGreedyRule P₁ tennisPermissibleActions hMDP f hf 1,
        nStepGreedyRule P₁ tennisPermissibleActions hMDP f hf 2] := by
    simp [chronologicalGreedyPrefix_def, List.range_succ]
  refine ⟨μ, cov, R, inboundCourt, G_A, G_B, hMK_A, hMK_B, f, hf, hMDP, t₀,
    hcal, hdisj, hgeom, hoob, ht₀, ?_, hpair.2,
    nStepLookaheadValue_eq_eventuallyWin_prob P₁ tennisPermissibleActions hMDP f hf 2 hne⟩
  rw [← prependDetRules_chronologicalGreedyPrefix_eq P₁ tennisPermissibleActions hMDP f hf 2,
    nonstatPolicyPathLaw_prependDetRules_eventuallyWin_toReal P₁ tennisPermissibleActions hMDP f
      hf _ hne, hlist]
  exact hpair.1

end CourtGaussianNonVacuity

end

end Papers.arxiv_2110_01527
