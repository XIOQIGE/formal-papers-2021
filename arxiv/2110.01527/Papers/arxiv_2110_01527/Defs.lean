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

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Tactic.FinCases

/-!
# Tennis Point States, Court Discretization, Shot Intentions, and Terminal Rewards

Foundational state spaces, court discretizations, intermediate shot outcomes, shot-intention action
sets, conservative/aggressive action classifications, policy admissibility predicates, and terminal
point rewards formalized under standard Lean axioms for a tennis point modeled from Player A's
decision epochs.

## Main declarations

- `Papers.arxiv_2110_01527.ShotType`, `Papers.arxiv_2110_01527.CourtSide`,
  `Papers.arxiv_2110_01527.PlayerACell`, `Papers.arxiv_2110_01527.PlayerBCell`,
  `Papers.arxiv_2110_01527.playerACellNumber`, `Papers.arxiv_2110_01527.playerBCellNumber`:
  shot types (`serve`, `serveReturn`, `rally`), deuce/ad sides, and 84 discretized court cells
  (`1..42` on Player A's half and `43..84` on Player B's half).
- `Papers.arxiv_2110_01527.CourtTransientState`, `Papers.arxiv_2110_01527.PointState`,
  `Papers.arxiv_2110_01527.ShotOutcome`, `Papers.arxiv_2110_01527.card_courtTransientState`,
  `Papers.arxiv_2110_01527.card_filteredTennisStates`: `5,292` unfiltered transient triples
  `(σ_A, σ_B, ω)`, generic point state space adjoining absorbing `win` and `lose` states, `3,602`
  filtered tennis point states (`3,600 + 2`), and intermediate two-shot outcome carrier.
- `Papers.arxiv_2110_01527.ActionCategory`,
  `Papers.arxiv_2110_01527.ActionCategory.isConservative`,
  `Papers.arxiv_2110_01527.ActionCategory.isAggressive`,
  `Papers.arxiv_2110_01527.ServeIntention`, `Papers.arxiv_2110_01527.RallyIntention`,
  `Papers.arxiv_2110_01527.TennisAction`, `Papers.arxiv_2110_01527.tennisPermissibleActions`,
  `Papers.arxiv_2110_01527.IsPermissibleDetPolicy`,
  `Papers.arxiv_2110_01527.IsPermissibleIntentionDist`: nine court intention categories,
  conservative (`MD`, `MA`) versus aggressive classification, `45` total shot intentions (`6` serve
  + `39` non-serve), state-dependent permissible action sets whose union recovers all `45` actions,
  and deterministic/randomized policy admissibility predicates.
- `Papers.arxiv_2110_01527.pointReward`: terminal point-win transition reward equal to `1` when
  entering `win` from a non-`win` state and `0` otherwise.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 4.1 and 5.3:
- Section 4.1.1 (States, Figure 2(a)): `ShotType`, `CourtSide`, `PlayerACell`, `PlayerBCell`,
  `CourtTransientState`, `PointState`, `card_courtTransientState`, `card_filteredTennisStates`.
- Section 4.1.2 and Section 5.3 (Actions, Figure 2(b), and conservative/aggressive shots):
  `ActionCategory`, `ActionCategory.isConservative`, `ActionCategory.isAggressive`,
  `ServeIntention`, `RallyIntention`, `TennisAction`, `serveActionsFinset`,
  `nonServeActionsFinset`, `tennisPermissibleActions`, `IsPermissibleDetPolicy`,
  `IsPermissibleIntentionDist`.
- Section 4.1.3 (Auxiliary shot outcome `s̄`, Algorithm 1): `ShotOutcome`, `shotOutcomeEquiv`.
- Section 4.1.4 (Rewards): `pointReward`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_01527

/-! ### Court Discretization and Point State Space -/

/-- Shot type $\omega$ at the decision epoch when Player A strikes the ball: serve, serve-return,
or rally. -/
inductive ShotType
  | serve
  | serveReturn
  | rally
  deriving DecidableEq, Repr

/-- Default shot type (`serve`). -/
instance instInhabitedShotType : Inhabited ShotType := ⟨.serve⟩

/-- Canonical equivalence between `ShotType` and `Fin 3`. -/
def shotTypeEquiv : ShotType ≃ Fin 3 where
  toFun
    | .serve => 0
    | .serveReturn => 1
    | .rally => 2
  invFun
    | ⟨0, _⟩ => .serve
    | ⟨1, _⟩ => .serveReturn
    | ⟨2, _⟩ => .rally
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional unfolding of `shotTypeEquiv` at any shot type. -/
lemma shotTypeEquiv_def (s : ShotType) :
    shotTypeEquiv s =
      match s with
      | .serve => 0
      | .serveReturn => 1
      | .rally => 2 := by
  cases s <;> rfl

/-- Finite enumeration of `ShotType` induced from `Fin 3`. -/
instance instFintypeShotType : Fintype ShotType :=
  Fintype.ofEquiv (Fin 3) shotTypeEquiv.symm

/-- There are three shot types: serve, serve-return, and rally. -/
@[simp]
theorem card_shotType : Fintype.card ShotType = 3 := by
  rw [Fintype.card_congr shotTypeEquiv, Fintype.card_fin]

/-- Deuce (right) or ad (left) half of the court relative to the center mark. -/
inductive CourtSide
  | deuce
  | ad
  deriving DecidableEq, Repr

/-- Default court side (`deuce`). -/
instance instInhabitedCourtSide : Inhabited CourtSide := ⟨.deuce⟩

/-- Canonical equivalence between `CourtSide` and `Fin 2`. -/
def courtSideEquiv : CourtSide ≃ Fin 2 where
  toFun
    | .deuce => 0
    | .ad => 1
  invFun
    | ⟨0, _⟩ => .deuce
    | ⟨1, _⟩ => .ad
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional unfolding of `courtSideEquiv` at any court side. -/
lemma courtSideEquiv_def (s : CourtSide) :
    courtSideEquiv s =
      match s with
      | .deuce => 0
      | .ad => 1 := by
  cases s <;> rfl

/-- Finite enumeration of `CourtSide` induced from `Fin 2`. -/
instance instFintypeCourtSide : Fintype CourtSide :=
  Fintype.ofEquiv (Fin 2) courtSideEquiv.symm

/-- There are two court sides: deuce and ad. -/
@[simp]
theorem card_courtSide : Fintype.card CourtSide = 2 := by
  rw [Fintype.card_congr courtSideEquiv, Fintype.card_fin]

/-- Discretized location cell index (`Fin 42`) on Player A's half of the court. -/
abbrev PlayerACell := Fin 42

/-- Discretized location cell index (`Fin 42`) on Player B's half of the court. -/
abbrev PlayerBCell := Fin 42

/-- One-indexed court cell number $\sigma_A \in \{1, \ldots, 42\}$ for Player A. -/
def playerACellNumber (c : PlayerACell) : ℕ := c.1 + 1

/-- Definitional unfolding of `playerACellNumber`. -/
lemma playerACellNumber_def (c : PlayerACell) : playerACellNumber c = c.1 + 1 := (rfl)

/-- Evaluation formula for `playerACellNumber`. -/
@[simp, grind =]
lemma playerACellNumber_apply (c : PlayerACell) : playerACellNumber c = c.1 + 1 := (rfl)

/-- Every Player A cell number lies in $\{1, \ldots, 42\}$. -/
theorem playerACellNumber_bounds (c : PlayerACell) :
    1 ≤ playerACellNumber c ∧ playerACellNumber c ≤ 42 := by
  simp only [playerACellNumber_apply]
  omega

/-- Cell numbering on Player A's half of the court is injective. -/
theorem playerACellNumber_injective : Function.Injective playerACellNumber := by
  intro c₁ c₂ h
  simp only [playerACellNumber_apply] at h
  exact Fin.ext (by omega)

/-- One-indexed court cell number $\sigma_B \in \{43, \ldots, 84\}$ for Player B. -/
def playerBCellNumber (c : PlayerBCell) : ℕ := c.1 + 43

/-- Definitional unfolding of `playerBCellNumber`. -/
lemma playerBCellNumber_def (c : PlayerBCell) : playerBCellNumber c = c.1 + 43 := (rfl)

/-- Evaluation formula for `playerBCellNumber`. -/
@[simp, grind =]
lemma playerBCellNumber_apply (c : PlayerBCell) : playerBCellNumber c = c.1 + 43 := (rfl)

/-- Every Player B cell number lies in $\{43, \ldots, 84\}$. -/
theorem playerBCellNumber_bounds (c : PlayerBCell) :
    43 ≤ playerBCellNumber c ∧ playerBCellNumber c ≤ 84 := by
  simp only [playerBCellNumber_apply]
  omega

/-- Cell numbering on Player B's half of the court is injective. -/
theorem playerBCellNumber_injective : Function.Injective playerBCellNumber := by
  intro c₁ c₂ h
  simp only [playerBCellNumber_apply] at h
  exact Fin.ext (by omega)

/-- Player A cell labels (`1..42`) and Player B cell labels (`43..84`) are disjoint. -/
theorem playerACellNumber_ne_playerBCellNumber (cA : PlayerACell) (cB : PlayerBCell) :
    playerACellNumber cA ≠ playerBCellNumber cB := by
  simp only [playerACellNumber_apply, playerBCellNumber_apply]
  omega

/-- Raw transient court state $s = (\sigma_A, \sigma_B, \omega)$ at the moment Player A strikes the
ball. -/
@[ext]
structure CourtTransientState where
  /-- Discretized location cell of Player A. -/
  sigmaA : PlayerACell
  /-- Discretized location cell of Player B. -/
  sigmaB : PlayerBCell
  /-- Type of shot about to be hit by Player A. -/
  shotType : ShotType
  deriving DecidableEq, Repr

/-- Default raw transient court state (`⟨0, 0, .serve⟩`). -/
instance instInhabitedCourtTransientState : Inhabited CourtTransientState :=
  ⟨⟨0, 0, .serve⟩⟩

/-- Canonical equivalence between `CourtTransientState` and
`PlayerACell × PlayerBCell × ShotType`. -/
def courtTransientStateEquiv :
    CourtTransientState ≃ PlayerACell × PlayerBCell × ShotType where
  toFun s := (s.sigmaA, s.sigmaB, s.shotType)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

/-- Definitional unfolding of `courtTransientStateEquiv`. -/
lemma courtTransientStateEquiv_def :
    courtTransientStateEquiv =
      { toFun := fun s ↦ (s.sigmaA, s.sigmaB, s.shotType)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun s ↦ by cases s; rfl
        right_inv := fun p ↦ by rcases p with ⟨_, _, _⟩; rfl } := (rfl)

/-- Forward evaluation of `courtTransientStateEquiv`. -/
@[simp, grind =]
lemma courtTransientStateEquiv_apply (s : CourtTransientState) :
    courtTransientStateEquiv s = (s.sigmaA, s.sigmaB, s.shotType) := (rfl)

/-- Inverse evaluation of `courtTransientStateEquiv`. -/
@[simp, grind =]
lemma courtTransientStateEquiv_symm_apply (p : PlayerACell × PlayerBCell × ShotType) :
    courtTransientStateEquiv.symm p = ⟨p.1, p.2.1, p.2.2⟩ := (rfl)

/-- Finite enumeration of `CourtTransientState` via `courtTransientStateEquiv`. -/
instance instFintypeCourtTransientState : Fintype CourtTransientState :=
  Fintype.ofEquiv (PlayerACell × PlayerBCell × ShotType) courtTransientStateEquiv.symm

/-- The unfiltered court discretization has $42 \times 42 \times 3 = 5{,}292$ transient states. -/
@[simp]
theorem card_courtTransientState : Fintype.card CourtTransientState = 5292 := by
  rw [Fintype.card_congr courtTransientStateEquiv]
  simp

/-- Point state space adjoining absorbing `win` ($W$) and `lose` ($L$) states to a transient state
type `T`. -/
inductive PointState (T : Type*)
  | transient (t : T)
  | win
  | lose
  deriving DecidableEq, Repr

/-- Default point state (`win`). -/
instance instInhabitedPointState (T : Type*) : Inhabited (PointState T) := ⟨.win⟩

/-- Canonical equivalence between `PointState T` and `T ⊕ Bool`, sending `win` to `inr true` and
`lose` to `inr false`. -/
def pointStateEquiv (T : Type*) : PointState T ≃ T ⊕ Bool where
  toFun
    | .transient t => .inl t
    | .win => .inr true
    | .lose => .inr false
  invFun
    | .inl t => .transient t
    | .inr true => .win
    | .inr false => .lose
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with t | (_ | _) <;> rfl

/-- Definitional unfolding of `pointStateEquiv` at any state. -/
lemma pointStateEquiv_def {T : Type*} (s : PointState T) :
    pointStateEquiv T s =
      match s with
      | .transient t => .inl t
      | .win => .inr true
      | .lose => .inr false := by
  cases s <;> rfl

/-- Evaluation of `pointStateEquiv` on a transient state. -/
@[simp, grind =]
lemma pointStateEquiv_transient {T : Type*} (t : T) :
    pointStateEquiv T (.transient t) = .inl t := (rfl)

/-- Evaluation of `pointStateEquiv` on `win`. -/
@[simp, grind =]
lemma pointStateEquiv_win {T : Type*} :
    pointStateEquiv T .win = .inr true := (rfl)

/-- Evaluation of `pointStateEquiv` on `lose`. -/
@[simp, grind =]
lemma pointStateEquiv_lose {T : Type*} :
    pointStateEquiv T .lose = .inr false := (rfl)

/-- Evaluation of `(pointStateEquiv T).symm` on `Sum.inl t`. -/
@[simp, grind =]
lemma pointStateEquiv_symm_inl {T : Type*} (t : T) :
    (pointStateEquiv T).symm (.inl t) = .transient t := (rfl)

/-- Evaluation of `(pointStateEquiv T).symm` on `Sum.inr true`. -/
@[simp, grind =]
lemma pointStateEquiv_symm_inr_true {T : Type*} :
    (pointStateEquiv T).symm (.inr true) = .win := (rfl)

/-- Evaluation of `(pointStateEquiv T).symm` on `Sum.inr false`. -/
@[simp, grind =]
lemma pointStateEquiv_symm_inr_false {T : Type*} :
    (pointStateEquiv T).symm (.inr false) = .lose := (rfl)

/-- Finite enumeration of `PointState T` induced from `T ⊕ Bool`. -/
instance instFintypePointState (T : Type*) [Fintype T] : Fintype (PointState T) :=
  Fintype.ofEquiv (T ⊕ Bool) (pointStateEquiv T).symm

/-- Discrete measurable space (`⊤`) on `PointState T`. -/
instance instMeasurableSpacePointState (T : Type*) : MeasurableSpace (PointState T) := ⊤

/-- Every subset of `PointState T` is measurable under the discrete measurable structure. -/
instance instDiscreteMeasurableSpacePointState (T : Type*) :
    DiscreteMeasurableSpace (PointState T) := ⟨fun _ ↦ trivial⟩

/-- Adjoining `win` and `lose` adds exactly two states to a finite transient state space `T`. -/
@[simp]
theorem card_pointState {T : Type*} [Fintype T] :
    Fintype.card (PointState T) = Fintype.card T + 2 := by
  rw [Fintype.card_congr (pointStateEquiv T)]
  simp

/-- Any admissible transient subset of `3,600` court states yields `3,602` total point states
(`3,600` transient plus `2` absorbing). -/
theorem card_filteredTennisStates (T_adm : Finset CourtTransientState) (hT : T_adm.card = 3600) :
    Fintype.card (PointState T_adm) = 3602 := by
  rw [card_pointState, Fintype.card_coe, hT]

/-- Decomposition of a finite sum over `PointState T` into the transient sum plus the `win` and
`lose` evaluations. -/
theorem sum_pointState {T M : Type*} [Fintype T] [AddCommMonoid M] (g : PointState T → M) :
    ∑ s : PointState T, g s = (∑ t : T, g (.transient t)) + g .win + g .lose := by
  rw [← (pointStateEquiv T).symm.sum_comp g, Fintype.sum_sum_type, Fintype.sum_bool]
  simp [add_assoc]

/-- Predicate characterizing absorbing states (`win` or `lose`) of a tennis point. -/
def PointState.IsAbsorbing {T : Type*} (s : PointState T) : Prop :=
  s = .win ∨ s = .lose

/-- Definitional unfolding of `PointState.IsAbsorbing`. -/
lemma PointState.isAbsorbing_def {T : Type*} (s : PointState T) :
    s.IsAbsorbing = (s = .win ∨ s = .lose) := (rfl)

/-- Logical characterization of `PointState.IsAbsorbing`. -/
lemma PointState.isAbsorbing_iff {T : Type*} {s : PointState T} :
    s.IsAbsorbing ↔ s = .win ∨ s = .lose := Iff.rfl

/-- Transient states are not absorbing. -/
@[simp]
lemma PointState.isAbsorbing_transient {T : Type*} (t : T) :
    ¬ (PointState.transient t).IsAbsorbing := by
  simp [PointState.IsAbsorbing]

/-- The `win` state is absorbing. -/
@[simp]
lemma PointState.isAbsorbing_win {T : Type*} :
    (PointState.win : PointState T).IsAbsorbing :=
  Or.inl rfl

/-- The `lose` state is absorbing. -/
@[simp]
lemma PointState.isAbsorbing_lose {T : Type*} :
    (PointState.lose : PointState T).IsAbsorbing :=
  Or.inr rfl

/-- Predicate characterizing transient states (`PointState.transient t`) of a tennis point. -/
def PointState.IsTransient {T : Type*} (s : PointState T) : Prop :=
  ∃ t : T, s = .transient t

/-- Definitional unfolding of `PointState.IsTransient`. -/
lemma PointState.isTransient_def {T : Type*} (s : PointState T) :
    s.IsTransient = (∃ t : T, s = .transient t) := (rfl)

/-- Logical characterization of `PointState.IsTransient`. -/
lemma PointState.isTransient_iff {T : Type*} {s : PointState T} :
    s.IsTransient ↔ ∃ t : T, s = .transient t := Iff.rfl

/-- Every `PointState.transient t` state is transient. -/
@[simp]
lemma PointState.isTransient_transient {T : Type*} (t : T) :
    (PointState.transient t).IsTransient :=
  ⟨t, rfl⟩

/-- The `win` state is not transient. -/
@[simp]
lemma PointState.isTransient_win {T : Type*} :
    ¬ (PointState.win : PointState T).IsTransient := by
  rintro ⟨_, ⟨⟩⟩

/-- The `lose` state is not transient. -/
@[simp]
lemma PointState.isTransient_lose {T : Type*} :
    ¬ (PointState.lose : PointState T).IsTransient := by
  rintro ⟨_, ⟨⟩⟩

/-- A point state is transient if and only if it is not absorbing. -/
theorem PointState.isTransient_iff_not_isAbsorbing {T : Type*} {s : PointState T} :
    s.IsTransient ↔ ¬ s.IsAbsorbing := by
  cases s <;> simp

/-- A point state is absorbing if and only if it is not transient. -/
theorem PointState.isAbsorbing_iff_not_isTransient {T : Type*} {s : PointState T} :
    s.IsAbsorbing ↔ ¬ s.IsTransient := by
  cases s <;> simp

/-! ### Tennis Court Action Set and Permissible Policies -/

/-- Nine coarse court intention categories: Net (`N`), Sideline Deuce (`SD`), Middle Deuce (`MD`),
Middle Ad (`MA`), Sideline Ad (`SA`), Corner Deuce (`CD`), Baseline Deuce (`BD`), Baseline Ad
(`BA`), and Corner Ad (`CA`). -/
inductive ActionCategory
  | net
  | sidelineDeuce
  | middleDeuce
  | middleAd
  | sidelineAd
  | cornerDeuce
  | baselineDeuce
  | baselineAd
  | cornerAd
  deriving DecidableEq, Repr

/-- Default court action category (`middleDeuce`). -/
instance instInhabitedActionCategory : Inhabited ActionCategory := ⟨.middleDeuce⟩

/-- Canonical equivalence between `ActionCategory` and `Fin 9`. -/
def actionCategoryEquiv : ActionCategory ≃ Fin 9 where
  toFun
    | .net => 0
    | .sidelineDeuce => 1
    | .middleDeuce => 2
    | .middleAd => 3
    | .sidelineAd => 4
    | .cornerDeuce => 5
    | .baselineDeuce => 6
    | .baselineAd => 7
    | .cornerAd => 8
  invFun
    | ⟨0, _⟩ => .net
    | ⟨1, _⟩ => .sidelineDeuce
    | ⟨2, _⟩ => .middleDeuce
    | ⟨3, _⟩ => .middleAd
    | ⟨4, _⟩ => .sidelineAd
    | ⟨5, _⟩ => .cornerDeuce
    | ⟨6, _⟩ => .baselineDeuce
    | ⟨7, _⟩ => .baselineAd
    | ⟨8, _⟩ => .cornerAd
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional unfolding of `actionCategoryEquiv` at any action category. -/
lemma actionCategoryEquiv_def (c : ActionCategory) :
    actionCategoryEquiv c =
      match c with
      | .net => 0
      | .sidelineDeuce => 1
      | .middleDeuce => 2
      | .middleAd => 3
      | .sidelineAd => 4
      | .cornerDeuce => 5
      | .baselineDeuce => 6
      | .baselineAd => 7
      | .cornerAd => 8 := by
  cases c <;> rfl

/-- Finite enumeration of `ActionCategory` induced from `Fin 9`. -/
instance instFintypeActionCategory : Fintype ActionCategory :=
  Fintype.ofEquiv (Fin 9) actionCategoryEquiv.symm

/-- There are nine court action categories. -/
@[simp]
theorem card_actionCategory : Fintype.card ActionCategory = 9 := by
  rw [Fintype.card_congr actionCategoryEquiv, Fintype.card_fin]


/-- A court action category is conservative (`true`) if and only if it targets the middle of the
court (`middleDeuce` / `MD` or `middleAd` / `MA`, i.e., intentions starting with `'M'`). -/
def ActionCategory.isConservative : ActionCategory → Bool
  | .middleDeuce => true
  | .middleAd => true
  | _ => false

lemma ActionCategory.isConservative_def (c : ActionCategory) :
    c.isConservative =
      match c with
      | .middleDeuce => true
      | .middleAd => true
      | _ => false := by
  cases c <;> rfl

/-- A court action category is aggressive (`true`) if it is not aimed at the middle of the court
(short/net, sideline, baseline, and corner intentions). -/
def ActionCategory.isAggressive (c : ActionCategory) : Bool := !c.isConservative

lemma ActionCategory.isAggressive_def (c : ActionCategory) :
    c.isAggressive = !c.isConservative := (rfl)

namespace ActionCategory
@[simp, grind =] lemma isConservative_net : net.isConservative = false := (rfl)
@[simp, grind =] lemma isConservative_sidelineDeuce : sidelineDeuce.isConservative = false := (rfl)
@[simp, grind =] lemma isConservative_middleDeuce : middleDeuce.isConservative = true := (rfl)
@[simp, grind =] lemma isConservative_middleAd : middleAd.isConservative = true := (rfl)
@[simp, grind =] lemma isConservative_sidelineAd : sidelineAd.isConservative = false := (rfl)
@[simp, grind =] lemma isConservative_cornerDeuce : cornerDeuce.isConservative = false := (rfl)
@[simp, grind =] lemma isConservative_baselineDeuce : baselineDeuce.isConservative = false := (rfl)
@[simp, grind =] lemma isConservative_baselineAd : baselineAd.isConservative = false := (rfl)
@[simp, grind =] lemma isConservative_cornerAd : cornerAd.isConservative = false := (rfl)
@[simp, grind =] lemma isAggressive_net : net.isAggressive = true := (rfl)
@[simp, grind =] lemma isAggressive_sidelineDeuce : sidelineDeuce.isAggressive = true := (rfl)
@[simp, grind =] lemma isAggressive_middleDeuce : middleDeuce.isAggressive = false := (rfl)
@[simp, grind =] lemma isAggressive_middleAd : middleAd.isAggressive = false := (rfl)
@[simp, grind =] lemma isAggressive_sidelineAd : sidelineAd.isAggressive = true := (rfl)
@[simp, grind =] lemma isAggressive_cornerDeuce : cornerDeuce.isAggressive = true := (rfl)
@[simp, grind =] lemma isAggressive_baselineDeuce : baselineDeuce.isAggressive = true := (rfl)
@[simp, grind =] lemma isAggressive_baselineAd : baselineAd.isAggressive = true := (rfl)
@[simp, grind =] lemma isAggressive_cornerAd : cornerAd.isAggressive = true := (rfl)
end ActionCategory

theorem ActionCategory.isConservative_eq_true_iff (c : ActionCategory) :
    c.isConservative = true ↔ c = .middleDeuce ∨ c = .middleAd := by cases c <;> simp

theorem ActionCategory.isConservative_eq_true_iff_isAggressive_eq_false (c : ActionCategory) :
    c.isConservative = true ↔ c.isAggressive = false := by cases c <;> simp

/-- Exactly `2` of the `9` coarse court categories are conservative (`MD` and `MA`), and `7` are
aggressive. -/
theorem card_conservative_and_aggressive_categories :
    (Finset.univ.filter fun c : ActionCategory ↦ c.isConservative = true).card = 2 ∧
      (Finset.univ.filter fun c : ActionCategory ↦ c.isAggressive = true).card = 7 := by
  have hcons : (Finset.univ.filter fun c : ActionCategory ↦ c.isConservative = true) =
      {.middleDeuce, .middleAd} := by ext c; cases c <;> simp
  have hagg : (Finset.univ.filter fun c : ActionCategory ↦ c.isAggressive = true) =
      Finset.univ \ {.middleDeuce, .middleAd} := by ext c; cases c <;> simp
  have hcard :
      ({ActionCategory.middleDeuce, ActionCategory.middleAd} : Finset ActionCategory).card = 2 := by
    decide
  refine ⟨by rw [hcons, hcard], ?_⟩
  rw [hagg, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_actionCategory, hcard]


/-- Serve shot intentions: three target zones on the deuce service box and three on the ad service
box (`2 × 3 = 6` actions). -/
abbrev ServeIntention := CourtSide × Fin 3

/-- Non-serve shot intentions: `39` inbound court target zones used on serve-returns and rallies. -/
abbrev RallyIntention := Fin 39

/-- Total action (intention) space $A$ combining the `6` serve intentions and `39` non-serve
intentions (`45` actions in total). -/
inductive TennisAction
  | serve (a : ServeIntention)
  | nonServe (a : RallyIntention)
  deriving DecidableEq, Repr

/-- Default tennis action (`serve (.deuce, 0)`). -/
instance instInhabitedTennisAction : Inhabited TennisAction := ⟨.serve (.deuce, 0)⟩

/-- Canonical equivalence between `TennisAction` and `ServeIntention ⊕ RallyIntention`. -/
def tennisActionEquiv : TennisAction ≃ ServeIntention ⊕ RallyIntention where
  toFun
    | .serve a => .inl a
    | .nonServe a => .inr a
  invFun
    | .inl a => .serve a
    | .inr a => .nonServe a
  left_inv a := by cases a <;> rfl
  right_inv x := by cases x <;> rfl

/-- Definitional unfolding of `tennisActionEquiv` at an action. -/
lemma tennisActionEquiv_def (a : TennisAction) :
    tennisActionEquiv a =
      match a with
      | .serve s => .inl s
      | .nonServe r => .inr r := by
  cases a <;> rfl

/-- Evaluation of `tennisActionEquiv` on a serve action. -/
@[simp, grind =]
lemma tennisActionEquiv_serve (a : ServeIntention) :
    tennisActionEquiv (.serve a) = .inl a := (rfl)

/-- Evaluation of `tennisActionEquiv` on a non-serve action. -/
@[simp, grind =]
lemma tennisActionEquiv_nonServe (a : RallyIntention) :
    tennisActionEquiv (.nonServe a) = .inr a := (rfl)

/-- Finite enumeration of `TennisAction` via `tennisActionEquiv`. -/
instance instFintypeTennisAction : Fintype TennisAction :=
  Fintype.ofEquiv (ServeIntention ⊕ RallyIntention) tennisActionEquiv.symm

/-- The full tennis intention space has `6 + 39 = 45` actions. -/
@[simp]
theorem card_tennisAction : Fintype.card TennisAction = 45 := by
  rw [Fintype.card_congr tennisActionEquiv]
  simp

/-- Finite set of the `6` serve intentions inside `TennisAction`. -/
def serveActionsFinset : Finset TennisAction :=
  Finset.univ.map ⟨TennisAction.serve, fun _ _ h ↦ by injection h⟩

/-- Definitional unfolding of `serveActionsFinset`. -/
lemma serveActionsFinset_def :
    serveActionsFinset = Finset.univ.map ⟨TennisAction.serve, fun _ _ h ↦ by injection h⟩ :=
  (rfl)

/-- Every `TennisAction.serve a` belongs to `serveActionsFinset`. -/
@[simp]
lemma serve_mem_serveActionsFinset (a : ServeIntention) :
    TennisAction.serve a ∈ serveActionsFinset :=
  Finset.mem_map_of_mem _ (Finset.mem_univ a)

/-- No `TennisAction.nonServe a` belongs to `serveActionsFinset`. -/
@[simp]
lemma nonServe_notMem_serveActionsFinset (a : RallyIntention) :
    TennisAction.nonServe a ∉ serveActionsFinset := by
  simp [serveActionsFinset]

/-- Membership characterization for `serveActionsFinset`. -/
lemma mem_serveActionsFinset_iff {a : TennisAction} :
    a ∈ serveActionsFinset ↔ ∃ s : ServeIntention, a = .serve s := by
  cases a <;> simp

/-- There are `6` serve actions (`3` deuce and `3` ad). -/
@[simp]
theorem card_serveActionsFinset : serveActionsFinset.card = 6 := by
  simp [serveActionsFinset]

/-- `serveActionsFinset` is nonempty. -/
theorem serveActionsFinset_nonempty : serveActionsFinset.Nonempty :=
  ⟨.serve (.deuce, 0), serve_mem_serveActionsFinset _⟩

/-- Finite set of the `39` non-serve (serve-return and rally) intentions inside `TennisAction`. -/
def nonServeActionsFinset : Finset TennisAction :=
  Finset.univ.map ⟨TennisAction.nonServe, fun _ _ h ↦ by injection h⟩

/-- Definitional unfolding of `nonServeActionsFinset`. -/
lemma nonServeActionsFinset_def :
    nonServeActionsFinset =
      Finset.univ.map ⟨TennisAction.nonServe, fun _ _ h ↦ by injection h⟩ := (rfl)

/-- Every `TennisAction.nonServe a` belongs to `nonServeActionsFinset`. -/
@[simp]
lemma nonServe_mem_nonServeActionsFinset (a : RallyIntention) :
    TennisAction.nonServe a ∈ nonServeActionsFinset :=
  Finset.mem_map_of_mem _ (Finset.mem_univ a)

/-- No `TennisAction.serve a` belongs to `nonServeActionsFinset`. -/
@[simp]
lemma serve_notMem_nonServeActionsFinset (a : ServeIntention) :
    TennisAction.serve a ∉ nonServeActionsFinset := by
  simp [nonServeActionsFinset]

/-- Membership characterization for `nonServeActionsFinset`. -/
lemma mem_nonServeActionsFinset_iff {a : TennisAction} :
    a ∈ nonServeActionsFinset ↔ ∃ r : RallyIntention, a = .nonServe r := by
  cases a <;> simp

/-- There are `39` non-serve actions for serve-returns and rallies. -/
@[simp]
theorem card_nonServeActionsFinset : nonServeActionsFinset.card = 39 := by
  simp [nonServeActionsFinset]

/-- `nonServeActionsFinset` is nonempty. -/
theorem nonServeActionsFinset_nonempty : nonServeActionsFinset.Nonempty :=
  ⟨.nonServe 0, nonServe_mem_nonServeActionsFinset _⟩

/-- Serve intentions and non-serve intentions are disjoint subsets of `TennisAction`. -/
theorem disjoint_serveActionsFinset_nonServeActionsFinset :
    Disjoint serveActionsFinset nonServeActionsFinset := by
  rw [Finset.disjoint_left]
  rintro (_ | _) h <;> simp at h ⊢

/-- Serve intentions and non-serve intentions partition the full `45`-action space. -/
@[simp]
theorem serveActionsFinset_union_nonServeActionsFinset :
    serveActionsFinset ∪ nonServeActionsFinset = Finset.univ := by
  ext a
  cases a <;> simp

/-- Permissible action set $A_s \subseteq A$ in each court point state: `serveActionsFinset` on
serve states, `nonServeActionsFinset` on serve-return and rally states, and `Finset.univ` at the
absorbing `win`/`lose` states. -/
def tennisPermissibleActions : PointState CourtTransientState → Finset TennisAction
  | .transient s =>
    match s.shotType with
    | .serve => serveActionsFinset
    | .serveReturn => nonServeActionsFinset
    | .rally => nonServeActionsFinset
  | .win => Finset.univ
  | .lose => Finset.univ

/-- Definitional unfolding of `tennisPermissibleActions`. -/
lemma tennisPermissibleActions_def (s : PointState CourtTransientState) :
    tennisPermissibleActions s =
      match s with
      | .transient t =>
        match t.shotType with
        | .serve => serveActionsFinset
        | .serveReturn => nonServeActionsFinset
        | .rally => nonServeActionsFinset
      | .win => Finset.univ
      | .lose => Finset.univ := by
  cases s <;> rfl

/-- Permissible actions in a serve transient state equal `serveActionsFinset`. -/
@[simp, grind =]
lemma tennisPermissibleActions_serve (cA : PlayerACell) (cB : PlayerBCell) :
    tennisPermissibleActions (.transient ⟨cA, cB, .serve⟩) = serveActionsFinset := (rfl)

/-- Permissible actions in a serve-return transient state equal `nonServeActionsFinset`. -/
@[simp, grind =]
lemma tennisPermissibleActions_serveReturn (cA : PlayerACell) (cB : PlayerBCell) :
    tennisPermissibleActions (.transient ⟨cA, cB, .serveReturn⟩) = nonServeActionsFinset := (rfl)

/-- Permissible actions in a rally transient state equal `nonServeActionsFinset`. -/
@[simp, grind =]
lemma tennisPermissibleActions_rally (cA : PlayerACell) (cB : PlayerBCell) :
    tennisPermissibleActions (.transient ⟨cA, cB, .rally⟩) = nonServeActionsFinset := (rfl)

/-- Permissible actions at `win` equal `Finset.univ`. -/
@[simp, grind =]
lemma tennisPermissibleActions_win : tennisPermissibleActions .win = Finset.univ := (rfl)

/-- Permissible actions at `lose` equal `Finset.univ`. -/
@[simp, grind =]
lemma tennisPermissibleActions_lose : tennisPermissibleActions .lose = Finset.univ := (rfl)

/-- Every court point state has at least one permissible tennis action. -/
theorem tennisPermissibleActions_nonempty (s : PointState CourtTransientState) :
    (tennisPermissibleActions s).Nonempty := by
  rcases s with ⟨cA, cB, _ | _ | _⟩ | _ | _
  · exact serveActionsFinset_nonempty
  · exact nonServeActionsFinset_nonempty
  · exact nonServeActionsFinset_nonempty
  · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

/-- The union $\bigcup_{s \in S_{\mathrm{trans}}} A_s$ over transient court states already equals
the full `45`-action set `Finset.univ`. -/
theorem biUnion_transient_tennisPermissibleActions_eq_univ :
    Finset.univ.biUnion (fun t : CourtTransientState ↦ tennisPermissibleActions (.transient t)) =
      Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  cases a with
  | serve s => exact ⟨⟨0, 0, .serve⟩, serve_mem_serveActionsFinset s⟩
  | nonServe r => exact ⟨⟨0, 0, .rally⟩, nonServe_mem_nonServeActionsFinset r⟩

/-- The union $A = \bigcup_{s \in S} A_s$ of permissible actions across all point states equals
`Finset.univ`. -/
@[simp]
theorem biUnion_tennisPermissibleActions_eq_univ :
    Finset.univ.biUnion tennisPermissibleActions = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨PointState.win, by simp⟩

noncomputable section

/-- A deterministic policy $d : \mathrm{PointState}\,T \to A$ is permissible with respect to $A_s$
if $d(s) \in A_s$ for every state $s$. -/
def IsPermissibleDetPolicy {T A : Type*} (A_s : PointState T → Finset A)
    (d : PointState T → A) : Prop :=
  ∀ s, d s ∈ A_s s

/-- Definitional unfolding of `IsPermissibleDetPolicy`. -/
lemma isPermissibleDetPolicy_def {T A : Type*} (A_s : PointState T → Finset A)
    (d : PointState T → A) :
    IsPermissibleDetPolicy A_s d = (∀ s, d s ∈ A_s s) := (rfl)

/-- Pointwise membership characterization of `IsPermissibleDetPolicy`. -/
@[simp, grind =]
lemma isPermissibleDetPolicy_iff {T A : Type*} {A_s : PointState T → Finset A}
    {d : PointState T → A} :
    IsPermissibleDetPolicy A_s d ↔ ∀ s, d s ∈ A_s s := Iff.rfl

/-- Every deterministic policy is permissible when $A_s = \mathrm{univ}$ for all $s$. -/
theorem isPermissibleDetPolicy_univ {T A : Type*} [Fintype A] (d : PointState T → A) :
    IsPermissibleDetPolicy (fun _ ↦ Finset.univ) d :=
  fun _ ↦ Finset.mem_univ _

/-- Whenever every state has a nonempty permissible action set, a permissible deterministic policy
exists. -/
theorem exists_isPermissibleDetPolicy {T A : Type*} {A_s : PointState T → Finset A}
    (hA : ∀ s, (A_s s).Nonempty) : ∃ d, IsPermissibleDetPolicy A_s d :=
  ⟨fun s ↦ (hA s).choose, fun s ↦ (hA s).choose_spec⟩

/-- A randomized intention distribution $f : \mathrm{PointState}\,T \to \mathrm{PMF}\,A$ is
permissible with respect to $A_s$ if $f_s(a) = 0$ for every $a \notin A_s$. -/
def IsPermissibleIntentionDist {T A : Type*} (A_s : PointState T → Finset A)
    (f : PointState T → PMF A) : Prop :=
  ∀ s a, a ∉ A_s s → f s a = 0

/-- Definitional unfolding of `IsPermissibleIntentionDist`. -/
lemma isPermissibleIntentionDist_def {T A : Type*} (A_s : PointState T → Finset A)
    (f : PointState T → PMF A) :
    IsPermissibleIntentionDist A_s f = (∀ s a, a ∉ A_s s → f s a = 0) := (rfl)

/-- Characterization of `IsPermissibleIntentionDist` by zero mass outside $A_s$. -/
@[simp, grind =]
lemma isPermissibleIntentionDist_iff {T A : Type*} {A_s : PointState T → Finset A}
    {f : PointState T → PMF A} :
    IsPermissibleIntentionDist A_s f ↔ ∀ s a, a ∉ A_s s → f s a = 0 := Iff.rfl

/-- Dirac intention distribution $s \mapsto \delta_{d(s)}$ is permissible if and only if $d$ is a
permissible deterministic policy. -/
theorem isPermissibleIntentionDist_pure {T A : Type*} {A_s : PointState T → Finset A}
    {d : PointState T → A} :
    IsPermissibleIntentionDist A_s (fun s ↦ PMF.pure (d s)) ↔ IsPermissibleDetPolicy A_s d := by
  classical
  constructor
  · intro hf s
    by_contra hmem
    have h0 := hf s (d s) hmem
    simp at h0
  · intro hd s a ha
    have hne : a ≠ d s := fun h ↦ ha (h ▸ hd s)
    simp [PMF.pure_apply, hne]

/-- Every randomized intention distribution is permissible when $A_s = \mathrm{univ}$ for all
$s$. -/
theorem isPermissibleIntentionDist_univ {T A : Type*} [Fintype A] (f : PointState T → PMF A) :
    IsPermissibleIntentionDist (fun _ ↦ Finset.univ) f :=
  fun _ a ha ↦ absurd (Finset.mem_univ a) ha

/-- Under a permissible intention distribution, the real probability masses over $A_s$ sum to
`1`. -/
theorem sum_toReal_permissible_eq_one {T A : Type*} {A_s : PointState T → Finset A}
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f) (s : PointState T) :
    ∑ a ∈ A_s s, (f s a).toReal = 1 := by
  have htsum : ∑ a ∈ A_s s, f s a = ∑' a : A, f s a :=
    (tsum_eq_sum fun a ha ↦ hf s a ha).symm
  have hsum : ∑ a ∈ A_s s, f s a = 1 := htsum.trans (f s).tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ (f s).apply_ne_top a, hsum, ENNReal.toReal_one]

end


/-! ### Intermediate Two-Shot Outcome Carrier -/

/-- Auxiliary intermediate outcome after Player A's shot: either play continues to Player B's
return shot from auxiliary terminal shot conditions `sBar : Aux`, or Player A's shot is a serve
fault (`serveFault`), an outright point winner (`win`), or an immediate point-losing error
(`lose`). -/
inductive ShotOutcome (Aux : Type*)
  | opponentTurn (sBar : Aux)
  | serveFault
  | win
  | lose
  deriving DecidableEq, Repr

instance instInhabitedShotOutcome (Aux : Type*) : Inhabited (ShotOutcome Aux) := ⟨.win⟩

/-- Canonical equivalence between `ShotOutcome Aux` and `Aux ⊕ Fin 3`, mapping `opponentTurn sBar`
to `inl sBar` and `serveFault`, `win`, `lose` to `inr 0`, `inr 1`, `inr 2`. -/
def shotOutcomeEquiv (Aux : Type*) : ShotOutcome Aux ≃ Aux ⊕ Fin 3 where
  toFun
    | .opponentTurn sBar => .inl sBar
    | .serveFault => .inr 0
    | .win => .inr 1
    | .lose => .inr 2
  invFun
    | .inl sBar => .opponentTurn sBar
    | .inr ⟨0, _⟩ => .serveFault
    | .inr ⟨1, _⟩ => .win
    | .inr ⟨2, _⟩ => .lose
  left_inv o := by cases o <;> rfl
  right_inv x := by
    rcases x with sBar | i
    · rfl
    · fin_cases i <;> rfl

lemma shotOutcomeEquiv_def {Aux : Type*} (o : ShotOutcome Aux) :
    shotOutcomeEquiv Aux o =
      match o with
      | .opponentTurn sBar => .inl sBar
      | .serveFault => .inr 0
      | .win => .inr 1
      | .lose => .inr 2 := by
  cases o <;> rfl

@[simp, grind =] lemma shotOutcomeEquiv_opponentTurn {Aux : Type*} (sBar : Aux) :
    shotOutcomeEquiv Aux (.opponentTurn sBar) = .inl sBar := (rfl)
@[simp, grind =] lemma shotOutcomeEquiv_serveFault {Aux : Type*} :
    shotOutcomeEquiv Aux .serveFault = .inr 0 := (rfl)
@[simp, grind =] lemma shotOutcomeEquiv_win {Aux : Type*} :
    shotOutcomeEquiv Aux .win = .inr 1 := (rfl)
@[simp, grind =] lemma shotOutcomeEquiv_lose {Aux : Type*} :
    shotOutcomeEquiv Aux .lose = .inr 2 := (rfl)

instance instFintypeShotOutcome (Aux : Type*) [Fintype Aux] : Fintype (ShotOutcome Aux) :=
  Fintype.ofEquiv (Aux ⊕ Fin 3) (shotOutcomeEquiv Aux).symm

/-- Measurable space structure on `ShotOutcome Aux` pulled back from `Aux ⊕ Fin 3`, accommodating
both continuous and discrete auxiliary shot-condition spaces `Aux`. -/
instance instMeasurableSpaceShotOutcome (Aux : Type*) [MeasurableSpace Aux] :
    MeasurableSpace (ShotOutcome Aux) :=
  MeasurableSpace.comap (shotOutcomeEquiv Aux) inferInstance

lemma measurable_shotOutcomeEquiv {Aux : Type*} [MeasurableSpace Aux] :
    Measurable (shotOutcomeEquiv Aux) := comap_measurable (shotOutcomeEquiv Aux)

lemma measurable_shotOutcomeEquiv_symm {Aux : Type*} [MeasurableSpace Aux] :
    Measurable (shotOutcomeEquiv Aux).symm :=
  measurable_comap_iff.mpr <| by
    change Measurable (shotOutcomeEquiv Aux ∘ (shotOutcomeEquiv Aux).symm)
    rw [Equiv.self_comp_symm]; exact measurable_id

lemma measurable_shotOutcome_opponentTurn {Aux : Type*} [MeasurableSpace Aux] :
    Measurable (ShotOutcome.opponentTurn : Aux → ShotOutcome Aux) :=
  measurable_shotOutcomeEquiv_symm.comp measurable_inl

lemma measurableSet_shotOutcome_iff {Aux : Type*} [MeasurableSpace Aux]
    {S : Set (ShotOutcome Aux)} :
    MeasurableSet S ↔ MeasurableSet (ShotOutcome.opponentTurn ⁻¹' S) := by
  refine ⟨fun hS ↦ hS.preimage measurable_shotOutcome_opponentTurn, fun hpre ↦ ?_⟩
  refine ⟨(shotOutcomeEquiv Aux).symm ⁻¹' S, ?_, by ext o; simp⟩
  rw [measurableSet_sum_iff]; exact ⟨hpre, MeasurableSet.of_discrete⟩

@[simp, measurability] lemma measurableSet_singleton_serveFault {Aux : Type*}
    [MeasurableSpace Aux] : MeasurableSet ({ShotOutcome.serveFault} : Set (ShotOutcome Aux)) := by
  rw [measurableSet_shotOutcome_iff]; convert MeasurableSet.empty; ext; simp

@[simp, measurability] lemma measurableSet_singleton_win {Aux : Type*}
    [MeasurableSpace Aux] : MeasurableSet ({ShotOutcome.win} : Set (ShotOutcome Aux)) := by
  rw [measurableSet_shotOutcome_iff]; convert MeasurableSet.empty; ext; simp

@[simp, measurability] lemma measurableSet_singleton_lose {Aux : Type*}
    [MeasurableSpace Aux] : MeasurableSet ({ShotOutcome.lose} : Set (ShotOutcome Aux)) := by
  rw [measurableSet_shotOutcome_iff]; convert MeasurableSet.empty; ext; simp

/-- Elimination map out of `ShotOutcome Aux` is measurable whenever its `Aux` branch is
measurable. -/
lemma measurable_shotOutcome_elim {Aux β : Type*} [MeasurableSpace Aux] [MeasurableSpace β]
    {f : Aux → β} (hf : Measurable f) (bFault bWin bLose : β) :
    Measurable (fun o : ShotOutcome Aux ↦
      match o with
      | .opponentTurn sBar => f sBar
      | .serveFault => bFault
      | .win => bWin
      | .lose => bLose) := by
  let g : Aux ⊕ Fin 3 → β := Sum.elim f fun
    | ⟨0, _⟩ => bFault
    | ⟨1, _⟩ => bWin
    | ⟨2, _⟩ => bLose
  have hg : Measurable (g ∘ shotOutcomeEquiv Aux) :=
    (hf.sumElim (measurable_of_countable _)).comp measurable_shotOutcomeEquiv
  convert hg using 1
  ext o; cases o <;> rfl


noncomputable section

/-! ### Point Reward Function -/

/-- Terminal point reward $r(s, a, s')$, equal to `1` when entering `win` for the first time
($s \neq W$ and $s' = W$) and `0` otherwise. -/
def pointReward {T A : Type*} (s : PointState T) (_a : A) (s' : PointState T) : ℝ := by
  classical exact if s ≠ .win ∧ s' = .win then 1 else 0

/-- Definitional unfolding of `pointReward`. -/
lemma pointReward_def {T A : Type*} (s : PointState T) (a : A) (s' : PointState T) :
    pointReward s a s' = by classical exact if s ≠ .win ∧ s' = .win then 1 else 0 := (rfl)

/-- Transitions out of `win` yield zero reward. -/
@[simp, grind =]
lemma pointReward_win_left {T A : Type*} (a : A) (s' : PointState T) :
    pointReward (.win : PointState T) a s' = 0 := by
  simp [pointReward]

/-- Transitions into `lose` yield zero reward. -/
@[simp, grind =]
lemma pointReward_lose_right {T A : Type*} (s : PointState T) (a : A) :
    pointReward s a .lose = 0 := by
  simp [pointReward]

/-- Transitions into any transient state yield zero reward. -/
@[simp, grind =]
lemma pointReward_transient_right {T A : Type*} (s : PointState T) (a : A) (t' : T) :
    pointReward s a (.transient t') = 0 := by
  simp [pointReward]

/-- Transitions from any transient state into `win` yield reward `1`. -/
@[simp, grind =]
lemma pointReward_transient_win {T A : Type*} (t : T) (a : A) :
    pointReward (.transient t) a .win = 1 := by
  simp [pointReward]

/-- Transitions from `lose` into `win` evaluate to `1` under $s \neq W \land s' = W$ (occurring
with probability `0` under absorbing transitions). -/
@[simp, grind =]
lemma pointReward_lose_win {T A : Type*} (a : A) :
    pointReward (.lose : PointState T) a .win = 1 := by
  simp [pointReward]

/-- Every transition reward is nonnegative. -/
theorem pointReward_nonneg {T A : Type*} (s : PointState T) (a : A) (s' : PointState T) :
    0 ≤ pointReward s a s' := by
  classical
  rw [pointReward_def]
  split_ifs <;> norm_num

/-- Every transition reward is bounded above by `1`. -/
theorem pointReward_le_one {T A : Type*} (s : PointState T) (a : A) (s' : PointState T) :
    pointReward s a s' ≤ 1 := by
  classical
  rw [pointReward_def]
  split_ifs <;> norm_num

/-- `pointReward s a s'` equals `1` if and only if $s \neq W$ and $s' = W$. -/
theorem pointReward_eq_one_iff {T A : Type*} {s : PointState T} {a : A} {s' : PointState T} :
    pointReward s a s' = 1 ↔ s ≠ .win ∧ s' = .win := by
  classical
  rw [pointReward_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `pointReward s a s'` equals `0` if and only if $s = W$ or $s' \neq W$. -/
theorem pointReward_eq_zero_iff {T A : Type*} {s : PointState T} {a : A} {s' : PointState T} :
    pointReward s a s' = 0 ↔ s = .win ∨ s' ≠ .win := by
  classical
  rw [pointReward_def]
  split_ifs with h
  · rcases h with ⟨hs, hs'⟩
    simp [hs, hs']
  · push Not at h
    rcases eq_or_ne s .win with rfl | hs
    · simp
    · simp [hs, h hs]


end

end Papers.arxiv_2110_01527
