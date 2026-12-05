module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06150.StarMul
public import TauCeti.Combinatorics.Digraph.ArrowWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Information State Graph `G_I` and Reduction of the LVGS Problem

This module formalizes visible and invisible connected components, information states
`\widehat{Z}`, clear information states `\widehat{Z}_C`, the state transition function
`F : \widehat{Z} × V^K → \widehat{Z}` (``, correcting the domain/codomain typo
`\widehat{Z}_C` in `main.tex:811–812`), the information digraph `G_I = (V_I, E_I)`
(`main.tex:552–592, 808–822`), and the Main LVGS Problem (`main.tex:859–874`).

## Main definitions

- `Papers.arxiv_2105_06150.InvisibleComp`: connected components of the invisible induced
  subgraph `G.induce (visibleSet B u)ᶜ`.
- `Papers.arxiv_2105_06150.InfoState`, `InfoState.IsClear`, `decodeInfoState`, `infoStep`,
  `infoDigraph`: information state space `\widehat{Z}`, clear states `\widehat{Z}_C`, exact
  decoding into `SearchState V K`, transition function `F`, and information digraph `G_I`.
- `Papers.arxiv_2105_06150.IsInfoClearingSchedule`, `minInfoClearingSteps`:
  clearing schedules and optimal length for the Main LVGS Problem (`main.tex:859–863`).

## Main results

- `Papers.arxiv_2105_06150.decodeInfoState_injective`, `decodeInfoState_infoStep`:
  exact bisimulation embedding `G_I ↪ G'`.
- `Papers.arxiv_2105_06150.isInfoClearingSchedule_iff_isClearingSchedule`,
  `minInfoClearingSteps_eq_minClearingSteps`: exact equivalence of the Preliminary and Main LVGS
  Problems.
- `Papers.arxiv_2105_06150.exists_infoWalk_iff_exists_isClearingSchedule`,
  `minClearingSteps_eq_iInf_infoWalk`: exact reduction of LVGS to shortest directed walks in
  `G_I` from `(λ, [1])` to `\widehat{Z}_C` (`main.tex:867–871`).
- `Papers.arxiv_2105_06150.card_placed_infoState`, `card_infoState_le_card_searchState`,
  `card_infoState_lt_card_searchState`: exact information state count
  `∑_x 2^{|InvisibleComp G B x|}` and strict state-space compression relative to `Z`.
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph TauCeti

universe u

/-! ### Invisible Connected Components and Information States (`main.tex:565–592, 808–810`) -/

/-- The type of invisible connected components for searcher configuration `u : PositionVec V K`
under visibility matrix `B`, defined canonically as the connected components of the induced
subgraph `G.induce (visibleSet B u)ᶜ` (`main.tex:569–580`). -/
abbrev InvisibleComp {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : PositionVec V K) : Type u :=
  (G.induce (visibleSet B u)ᶜ).ConnectedComponent

/-- Noncomputable `Fintype` instance on invisible connected components for finite graphs. -/
@[instance_reducible]
noncomputable def fintypeInvisibleComp {V : Type u} {K : ℕ} [Fintype V]
    (G : SimpleGraph V) (B : Matrix V V Bool) (u : PositionVec V K) :
    Fintype (InvisibleComp G B u) := by
  classical
  exact Fintype.ofSurjective (G.induce (visibleSet B u)ᶜ).connectedComponentMk
    fun C ↦ C.ind fun v ↦ ⟨v, rfl⟩

attribute [local instance] fintypeInvisibleComp

/-- The information state space `\widehat{Z}` consisting of the unplaced all-dirty state
`(λ, [1])` together with pairs `(x, \widehat{d})` assigning a dirty/clear bit to each invisible
connected component of `G \ Vis(x)` (`main.tex:582–592, 808–810`). -/
inductive InfoState {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) : Type u where
  /-- The unique all-dirty initial state `(λ, [1])` before searchers are placed. -/
  | init : InfoState G B K
  /-- A placed information state `(x, \widehat{d})` with searcher positions `x ∈ V^K` and
  component contamination assignment `compDirty : InvisibleComp G B x → Bool`. -/
  | placed (pos : PositionVec V K) (compDirty : InvisibleComp G B pos → Bool) : InfoState G B K

namespace InfoState

/-- Equivalence between `InfoState G B K` and
`Unit ⊕ Σ x : PositionVec V K, InvisibleComp G B x → Bool`. -/
def equivSum {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    InfoState G B K ≃ Unit ⊕ (Σ x : PositionVec V K, InvisibleComp G B x → Bool) where
  toFun
    | .init => Sum.inl ()
    | .placed x c => Sum.inr ⟨x, c⟩
  invFun
    | Sum.inl () => .init
    | Sum.inr ⟨x, c⟩ => .placed x c
  left_inv
    | .init => rfl
    | .placed _ _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Equivalence between placed information states `{z : InfoState G B K // z ≠ .init}` and
`Σ x : PositionVec V K, InvisibleComp G B x → Bool`. -/
def placedEquivSigma {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    {z : InfoState G B K // z ≠ .init} ≃
      (Σ x : PositionVec V K, InvisibleComp G B x → Bool) where
  toFun z :=
    match h : z.1 with
    | .init => absurd h z.2
    | .placed x c => ⟨x, c⟩
  invFun p := ⟨.placed p.1 p.2, by simp⟩
  left_inv z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | init => exact absurd rfl hz
    | placed x c => rfl
  right_inv p := by
    rcases p with ⟨x, c⟩
    rfl

/-- Noncomputable `Fintype` instance on `InfoState G B K` for finite graphs. -/
@[instance_reducible]
noncomputable def instFintype {V : Type u} [Fintype V] (G : SimpleGraph V)
    (B : Matrix V V Bool) (K : ℕ) : Fintype (InfoState G B K) := by
  classical
  exact Fintype.ofEquiv _ (equivSum G B K).symm

/-- Predicate identifying clear information states `\widehat{Z}_C = {(x, [0, ..., 0])}`
(`main.tex:809–810`). -/
def IsClear {V : Type u} {G : SimpleGraph V} {B : Matrix V V Bool} {K : ℕ} :
    InfoState G B K → Prop
  | .init => False
  | .placed _ c => ∀ C, c C = false

@[simp]
theorem isClear_init {V : Type u} {G : SimpleGraph V} {B : Matrix V V Bool} {K : ℕ} :
    ¬ (InfoState.init : InfoState G B K).IsClear := by
  exact id

theorem isClear_placed_iff {V : Type u} {G : SimpleGraph V} {B : Matrix V V Bool} {K : ℕ}
    (x : PositionVec V K) (c : InvisibleComp G B x → Bool) :
    (InfoState.placed x c : InfoState G B K).IsClear ↔ ∀ C, c C = false := by rfl

/-- Legal closed-neighborhood transition condition from an information state. -/
def IsLegalMove {V : Type u} {G : SimpleGraph V} {B : Matrix V V Bool} {K : ℕ} :
    InfoState G B K → ControlVec V K → Prop
  | .init, _ => True
  | .placed x _, u => ∀ k : Fin K, u k = x k ∨ G.Adj (x k) (u k)

@[simp]
theorem isLegalMove_init {V : Type u} {G : SimpleGraph V} {B : Matrix V V Bool} {K : ℕ}
    (u : ControlVec V K) : (InfoState.init : InfoState G B K).IsLegalMove u := by
  trivial

theorem isLegalMove_placed_iff {V : Type u} {G : SimpleGraph V} {B : Matrix V V Bool} {K : ℕ}
    (x : PositionVec V K) (c : InvisibleComp G B x → Bool) (u : ControlVec V K) :
    (InfoState.placed x c : InfoState G B K).IsLegalMove u ↔
      ∀ k : Fin K, u k = x k ∨ G.Adj (x k) (u k) := by rfl

end InfoState

/-- The set `\widehat{Z}_C` of clear information states (`main.tex:809–810`). -/
def clearInfoStates {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    Set (InfoState G B K) :=
  {z | z.IsClear}

/-! ### Decoding Map, State Transition Function `F`, and Bisimulation -/

/-- Canonical decoding map `\widehat{Z} → Z`: expands each placed information state `(x, c)` into
the vertex contamination vector marking `v` dirty iff `v ∉ Vis(x)` and its invisible component is
marked dirty by `c`. -/
noncomputable def decodeInfoState {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : InfoState G B K → SearchState V K := by
  classical
  exact fun z ↦
    match z with
    | .init => .init
    | .placed x c =>
      .placed x fun v ↦
        if hv : v ∈ (visibleSet B x)ᶜ then
          c ((G.induce (visibleSet B x)ᶜ).connectedComponentMk ⟨v, hv⟩)
        else
          false

@[simp]
theorem decodeInfoState_init {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    decodeInfoState G B K .init = .init := by
  classical
  simp [decodeInfoState]

theorem decodeInfoState_placed_dirty_eq_true_iff {V : Type u} (G : SimpleGraph V)
    (B : Matrix V V Bool) (K : ℕ) (x : PositionVec V K) (c : InvisibleComp G B x → Bool)
    (v : V) :
    (decodeInfoState G B K (.placed x c)).dirtyVec v = true ↔
      ∃ hv : v ∈ (visibleSet B x)ᶜ,
        c ((G.induce (visibleSet B x)ᶜ).connectedComponentMk ⟨v, hv⟩) = true := by
  classical
  simp only [decodeInfoState, SearchState.dirtyVec_placed]
  split_ifs with hv
  · exact ⟨fun h ↦ ⟨hv, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hv]

/-- The decoding map `\widehat{Z} → Z` is injective. -/
theorem decodeInfoState_injective {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : Function.Injective (decodeInfoState G B K) := by
  classical
  intro z₁ z₂ h
  cases z₁ with
  | init =>
    cases z₂ with
    | init => rfl
    | placed x c => simp [decodeInfoState] at h
  | placed x₁ c₁ =>
    cases z₂ with
    | init => simp [decodeInfoState] at h
    | placed x₂ c₂ =>
      simp only [decodeInfoState, SearchState.placed.injEq] at h
      rcases h with ⟨rfl, hd⟩
      congr 1
      funext C
      refine C.ind fun ⟨v, hv⟩ ↦ ?_
      have hval := congrFun hd v
      simpa [hv] using hval

/-- Clear states are preserved and reflected by `decodeInfoState`. -/
theorem isClear_decodeInfoState_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) (z : InfoState G B K) :
    (decodeInfoState G B K z).IsClear ↔ z.IsClear := by
  classical
  cases z with
  | init =>
    simp [decodeInfoState]
  | placed x c =>
    rw [InfoState.isClear_placed_iff]
    simp only [decodeInfoState, SearchState.isClear_placed_iff]
    constructor
    · intro h C
      refine C.ind fun ⟨v, hv⟩ ↦ ?_
      have hv' := h v
      simpa [hv] using hv'
    · intro h v
      split_ifs with hv
      · exact h _
      · rfl

/-- Legal moves correspond 1-to-1 across `decodeInfoState`. -/
theorem isLegalMove_decodeInfoState_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) (z : InfoState G B K) (u : ControlVec V K) :
    IsLegalMove G (decodeInfoState G B K z) u ↔ z.IsLegalMove u := by
  classical
  cases z with
  | init => simp [decodeInfoState]
  | placed x c =>
    simp only [decodeInfoState, isLegalMove_placed_iff, InfoState.isLegalMove_placed_iff]

/-- Component contamination update (`newInfoState` in the LVGS Algorithm, `main.tex:880–882, 925`):
an invisible component `C` of `G \ Vis(u)` is dirty iff it contains at least one vertex that was
dirty in `z`. -/
noncomputable def newInfoCompDirty {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : InfoState G B K) (u : ControlVec V K) :
    InvisibleComp G B u → Bool := by
  classical
  exact fun C ↦ decide (∃ v : ↥((visibleSet B u)ᶜ),
    (G.induce (visibleSet B u)ᶜ).connectedComponentMk v = C ∧
      (decodeInfoState G B K z).dirtyVec v.1 = true)

theorem newInfoCompDirty_eq_true_iff {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : InfoState G B K) (u : ControlVec V K)
    (C : InvisibleComp G B u) :
    newInfoCompDirty G B z u C = true ↔
      ∃ v : ↥((visibleSet B u)ᶜ),
        (G.induce (visibleSet B u)ᶜ).connectedComponentMk v = C ∧
          (decodeInfoState G B K z).dirtyVec v.1 = true := by
  classical
  simp [newInfoCompDirty]

/-- From `init`, every invisible component of `G \ Vis(u)` is dirty
(`main.tex:652–654, 868–870`). -/
theorem newInfoCompDirty_init {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : ControlVec V K) (C : InvisibleComp G B u) :
    newInfoCompDirty G B .init u C = true := by
  rw [newInfoCompDirty_eq_true_iff]
  refine C.ind fun v ↦ ?_
  exact ⟨v, rfl, by simp⟩

/-- State transition function `F : \widehat{Z} × V^K → \widehat{Z}`
(Equation ``, `main.tex:810–817`, correcting the domain/codomain typo
`\widehat{Z}_C` in `main.tex:811–812`). -/
noncomputable def infoStep {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) (u : ControlVec V K) : InfoState G B K :=
  .placed u (newInfoCompDirty G B z u)

theorem infoStep_eq {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) (u : ControlVec V K) :
    infoStep G B z u = .placed u (newInfoCompDirty G B z u) := by rfl

/-- **Exact Transition Commutation (Bisimulation)**:
Decoding commutes strictly with the information state transition function `F` and full state
evolution `evolveStateInf`. -/
theorem decodeInfoState_infoStep {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) (u : ControlVec V K) :
    decodeInfoState G B K (infoStep G B z u) =
      evolveStateInf G B (decodeInfoState G B K z) u := by
  classical
  have hdec : decodeInfoState G B K (infoStep G B z u) =
      .placed u (fun y ↦
        if hy : y ∈ (visibleSet B u)ᶜ then
          newInfoCompDirty G B z u
            ((G.induce (visibleSet B u)ᶜ).connectedComponentMk ⟨y, hy⟩)
        else false) := by
    rw [infoStep_eq]
    simp [decodeInfoState]
  rw [hdec, evolveStateInf_eq]
  congr 1
  funext y
  have hiff :
      (if hy : y ∈ (visibleSet B u)ᶜ then
          newInfoCompDirty G B z u
            ((G.induce (visibleSet B u)ᶜ).connectedComponentMk ⟨y, hy⟩)
        else false) = true ↔
        evolveDirtyInf G B (decodeInfoState G B K z).dirtyVec u y = true := by
    rw [evolveDirtyInf_eq_true_iff]
    split_ifs with hy
    · rw [newInfoCompDirty_eq_true_iff]
      constructor
      · rintro ⟨⟨x, hx⟩, hcomp, hdx⟩
        have hreach : (G.induce (visibleSet B u)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
          SimpleGraph.ConnectedComponent.exact hcomp
        exact ⟨hy, x, hx, hdx, hreach⟩
      · rintro ⟨_, x, hx, hdx, hreach⟩
        exact ⟨⟨x, hx⟩, SimpleGraph.ConnectedComponent.sound hreach, hdx⟩
    · simp [hy]
  cases h1 : (if hy : y ∈ (visibleSet B u)ᶜ then
      newInfoCompDirty G B z u ((G.induce (visibleSet B u)ᶜ).connectedComponentMk ⟨y, hy⟩)
    else false) <;>
    cases h2 : evolveDirtyInf G B (decodeInfoState G B K z).dirtyVec u y <;> simp_all

/-! ### Information Digraph `G_I` and Main LVGS Problem (`main.tex:820–822, 859–874`) -/

/-- The information digraph `G_I = (V_I, E_I)` whose vertices are `InfoState G B K` and whose
directed edges represent legal transitions via `infoStep` (`main.tex:820–822`). -/
noncomputable def infoDigraph {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) :
    Digraph (InfoState G B K) where
  Adj z₁ z₂ := ∃ u : ControlVec V K, z₁.IsLegalMove u ∧ z₂ = infoStep G B z₁ u

theorem infoDigraph_adj_iff {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ)
    (z₁ z₂ : InfoState G B K) :
    (infoDigraph G B K).Adj z₁ z₂ ↔
      ∃ u : ControlVec V K, z₁.IsLegalMove u ∧ z₂ = infoStep G B z₁ u := by rfl

/-- Executing a control sequence `u` in the information state space `\widehat{Z}`. -/
noncomputable def runInfoSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) (u : List (ControlVec V K)) : InfoState G B K :=
  u.foldl (infoStep G B) z

@[simp]
theorem runInfoSchedule_nil {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) : runInfoSchedule G B z [] = z := by rfl

@[simp]
theorem runInfoSchedule_cons {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) (u : ControlVec V K) (us : List (ControlVec V K)) :
    runInfoSchedule G B z (u :: us) = runInfoSchedule G B (infoStep G B z u) us := by rfl

theorem runInfoSchedule_append {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : InfoState G B K) (u₁ u₂ : List (ControlVec V K)) :
    runInfoSchedule G B z (u₁ ++ u₂) =
      runInfoSchedule G B (runInfoSchedule G B z u₁) u₂ := by
  simp [runInfoSchedule, List.foldl_append]

/-- Decoding commutes with arbitrary multi-step schedule execution. -/
theorem decodeInfoState_runInfoSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (z : InfoState G B K) (u : List (ControlVec V K)) :
    decodeInfoState G B K (runInfoSchedule G B z u) =
      runScheduleInf G B (decodeInfoState G B K z) u := by
  induction u generalizing z with
  | nil => simp
  | cons a us ih =>
    rw [runInfoSchedule_cons, runScheduleInf_cons, ih, decodeInfoState_infoStep]

/-- A control sequence clears `(G, B)` in the Main LVGS Problem (`main.tex:859–863`). -/
def IsInfoClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : List (ControlVec V K)) : Prop :=
  IsLegalSchedule G u ∧ (runInfoSchedule G B .init u).IsClear

theorem isInfoClearingSchedule_iff {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (u : List (ControlVec V K)) :
    IsInfoClearingSchedule G B u ↔
      IsLegalSchedule G u ∧ (runInfoSchedule G B .init u).IsClear := by rfl

/-- **Exact Equivalence of Preliminary and Main LVGS Clearing Schedules**:
A control sequence clears `(G, B)` in the Main LVGS Problem (`G_I`) iff it clears `(G, B)` in the
Preliminary LVGS Problem (`G'`). -/
theorem isInfoClearingSchedule_iff_isClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (u : List (ControlVec V K)) :
    IsInfoClearingSchedule G B u ↔ IsClearingSchedule G B u := by
  rw [isInfoClearingSchedule_iff, isClearingSchedule_iff,
    ← isClear_decodeInfoState_iff G B K, decodeInfoState_runInfoSchedule, decodeInfoState_init]

/-- Minimum clearing length in the Main LVGS Problem (`main.tex:859–863`). -/
noncomputable def minInfoClearingSteps {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) : ℕ∞ :=
  ⨅ (u : List (ControlVec V K)) (_ : IsInfoClearingSchedule G B u), (u.length : ℕ∞)

/-- **Exact Optimality Equivalence (Preliminary LVGS Problem = Main LVGS Problem)**. -/
theorem minInfoClearingSteps_eq_minClearingSteps {V : Type u} (G : SimpleGraph V)
    (B : Matrix V V Bool) (K : ℕ) :
    minInfoClearingSteps G B K = minClearingSteps G B K := by
  refine le_antisymm ?_ ?_
  · rw [le_minClearingSteps_iff]
    intro u hu
    exact iInf₂_le u ((isInfoClearingSchedule_iff_isClearingSchedule G B u).2 hu)
  · refine le_iInf₂ fun u hu ↦ ?_
    exact minClearingSteps_le_of_isClearingSchedule
      ((isInfoClearingSchedule_iff_isClearingSchedule G B u).1 hu)

/-! ### Exact Correspondence Between Clearing Schedules and Directed Walks in `G_I` -/

private theorem arrowWalk_of_legalSchedule_aux {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) :
    ∀ (u : List (ControlVec V K)) (z : InfoState G B K),
      (match u with | [] => True | a :: _ => z.IsLegalMove a) →
      IsLegalSchedule G u →
      ∃ p : ArrowWalk (infoDigraph G B K).AdjHom z (runInfoSchedule G B z u),
        p.length = u.length
  | [], z, _, _ => ⟨.nil _, rfl⟩
  | [a], z, hhead, _ => by
    have hadj : (infoDigraph G B K).Adj z (infoStep G B z a) := ⟨a, hhead, rfl⟩
    exact ⟨ArrowWalk.cons (.nil z) ⟨hadj⟩, rfl⟩
  | a :: b :: l, z, hhead, hsched => by
    rw [isLegalSchedule_cons_cons_iff] at hsched
    have hadj : (infoDigraph G B K).Adj z (infoStep G B z a) := ⟨a, hhead, rfl⟩
    have hhead' : (infoStep G B z a).IsLegalMove b := by
      rw [infoStep_eq, InfoState.isLegalMove_placed_iff]
      exact hsched.1
    obtain ⟨p, hp⟩ := arrowWalk_of_legalSchedule_aux G B (b :: l) (infoStep G B z a) hhead' hsched.2
    let hstep : ArrowWalk (infoDigraph G B K).AdjHom z (infoStep G B z a) :=
      ArrowWalk.cons (.nil z) ⟨hadj⟩
    rw [runInfoSchedule_cons]
    refine ⟨hstep.comp p, ?_⟩
    simp only [Quiver.Path.length_comp, hp, hstep, Quiver.Path.length_cons, Quiver.Path.length_nil]
    simp only [List.length_cons]
    omega

private theorem legalSchedule_of_arrowWalk_aux {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) {z₁ z₂ : InfoState G B K}
    (p : ArrowWalk (infoDigraph G B K).AdjHom z₁ z₂) :
    ∃ u : List (ControlVec V K),
      u.length = p.length ∧
      (match u with | [] => True | a :: _ => z₁.IsLegalMove a) ∧
      IsLegalSchedule G u ∧
      runInfoSchedule G B z₁ u = z₂ := by
  induction p with
  | nil => exact ⟨[], rfl, trivial, isLegalSchedule_nil G, rfl⟩
  | @cons y w q e ih =>
    obtain ⟨u, hlen, hhead, hleg, hrun⟩ := ih
    obtain ⟨a, ha_leg, rfl⟩ := e.down
    refine ⟨u ++ [a], by simp [hlen], ?_, ?_, ?_⟩
    · cases u with
      | nil =>
        have hzy : y = z₁ := hrun.symm
        simpa [hzy] using ha_leg
      | cons b bs => simpa using hhead
    · cases u with
      | nil => exact isLegalSchedule_singleton G a
      | cons b bs =>
        have hchain := (isLegalSchedule_iff G (b :: bs)).1 hleg
        rw [isLegalSchedule_iff]
        have hpos : ∀ (l : List (ControlVec V K)) (z₀ : InfoState G B K) (h : l ≠ []),
            ∃ c, runInfoSchedule G B z₀ l = .placed (l.getLast h) c := by
          intro l
          induction l with
          | nil => intro _ h; exact absurd rfl h
          | cons x xs ihx =>
            intro z₀ _
            cases xs with
            | nil =>
              exact ⟨newInfoCompDirty G B z₀ x, by
                simp [runInfoSchedule_cons, runInfoSchedule_nil, infoStep_eq]⟩
            | cons x' xs' =>
              rw [runInfoSchedule_cons]
              simpa using ihx (infoStep G B z₀ x) (List.cons_ne_nil x' xs')
        obtain ⟨c, hc⟩ := hpos (b :: bs) z₁ (List.cons_ne_nil b bs)
        rw [hrun] at hc
        rw [hc, InfoState.isLegalMove_placed_iff] at ha_leg
        exact List.isChain_append.2 ⟨hchain, List.isChain_singleton a, by
          intro x hx y hy
          simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs), Option.mem_def,
            Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy
          exact ha_leg⟩
    · simp only [runInfoSchedule, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact congrArg (fun s ↦ infoStep G B s a) hrun

/-- **Exact Walk-to-Schedule Reduction in `G_I` (`main.tex:867–871`)**:
There exists a directed walk of length `T` in the information digraph `G_I` from the initial state
`(λ, [1])` to some clear information state `z ∈ \widehat{Z}_C` if and only if there exists a
clearing search schedule of length `T` in the Preliminary (and Main) LVGS Problem. -/
theorem exists_infoWalk_iff_exists_isClearingSchedule {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (T : ℕ) :
    (∃ (z : InfoState G B K), z.IsClear ∧
        ∃ p : ArrowWalk (infoDigraph G B K).AdjHom .init z, p.length = T) ↔
      ∃ u : List (ControlVec V K), IsClearingSchedule G B u ∧ u.length = T := by
  constructor
  · rintro ⟨z, hz, p, hp⟩
    obtain ⟨u, hlen, _, hleg, hrun⟩ := legalSchedule_of_arrowWalk_aux G B p
    refine ⟨u, (isInfoClearingSchedule_iff_isClearingSchedule G B u).1 ?_, hlen.trans hp⟩
    rw [isInfoClearingSchedule_iff]
    exact ⟨hleg, hrun.symm ▸ hz⟩
  · rintro ⟨u, hu, rfl⟩
    rw [← isInfoClearingSchedule_iff_isClearingSchedule, isInfoClearingSchedule_iff] at hu
    have hhead : ∀ v : List (ControlVec V K),
        match v with
        | [] => True
        | a :: _ => (InfoState.init : InfoState G B K).IsLegalMove a := by
      rintro (_ | ⟨a, _⟩)
      · trivial
      · exact InfoState.isLegalMove_init a
    obtain ⟨p, hp⟩ := arrowWalk_of_legalSchedule_aux G B u .init (hhead u) hu.1
    exact ⟨runInfoSchedule G B .init u, hu.2, p, hp⟩

/-- **Shortest-Path Reduction Theorem (`main.tex:867–871`)**:
The optimal clearing length `minClearingSteps G B K` equals the infimum of directed walk lengths
in `G_I` from `init = (λ, [1])` to clear information states `z ∈ \widehat{Z}_C`. -/
theorem minClearingSteps_eq_iInf_infoWalk {V : Type u} (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) :
    minClearingSteps G B K =
      ⨅ (z : InfoState G B K) (_ : z.IsClear)
        (p : ArrowWalk (infoDigraph G B K).AdjHom .init z), (p.length : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun p ↦ ?_
    obtain ⟨u, hu, hlen⟩ :=
      (exists_infoWalk_iff_exists_isClearingSchedule G B p.length).1 ⟨z, hz, p, rfl⟩
    exact hlen ▸ minClearingSteps_le_of_isClearingSchedule hu
  · rw [le_minClearingSteps_iff]
    intro u hu
    obtain ⟨z, hz, p, hp⟩ :=
      (exists_infoWalk_iff_exists_isClearingSchedule G B u.length).2 ⟨u, hu, rfl⟩
    exact hp ▸ iInf_le_of_le z (iInf_le_of_le hz (iInf_le _ p))

/-! ### Information State Space Cardinality and Compression Bounds -/

/-- Exact number of placed information states (`|V_I \ {init}|`, `main.tex:827–840, 917–921`):
`|V_I \ {init}| = ∑_{x ∈ V^K} 2^{|InvisibleComp G B x|}`. -/
theorem card_placed_infoState {V : Type u} [Fintype V] (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) [Fintype {z : InfoState G B K // z ≠ .init}]
    (hF : ∀ x : PositionVec V K, Fintype (InvisibleComp G B x)) :
    Fintype.card {z : InfoState G B K // z ≠ .init} =
      ∑ x : PositionVec V K, 2 ^ @Fintype.card (InvisibleComp G B x) (hF x) := by
  classical
  let _ := hF
  rw [Fintype.card_congr (InfoState.placedEquivSigma G B K), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_bool]

/-- Exact cardinality of the full information state space `|V_I| = (∑_x 2^{|Comp(x)|}) + 1`. -/
theorem card_infoState {V : Type u} [Fintype V] (G : SimpleGraph V) (B : Matrix V V Bool)
    (K : ℕ) [Fintype (InfoState G B K)]
    (hF : ∀ x : PositionVec V K, Fintype (InvisibleComp G B x)) :
    Fintype.card (InfoState G B K) =
      (∑ x : PositionVec V K, 2 ^ @Fintype.card (InvisibleComp G B x) (hF x)) + 1 := by
  classical
  let _ := hF
  rw [Fintype.card_congr (InfoState.equivSum G B K), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma]
  have hsum : ∑ x : PositionVec V K, Fintype.card (InvisibleComp G B x → Bool) =
      ∑ x : PositionVec V K, 2 ^ @Fintype.card (InvisibleComp G B x) (hF x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_bool]
  omega

/-- The number of invisible components at configuration `x` is at most the number of invisible
vertices `|V \ Vis(x)|`. -/
theorem card_invisibleComp_le_card_compl {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (x : PositionVec V K)
    [Fintype (InvisibleComp G B x)] [Fintype ↥((visibleSet B x)ᶜ)] :
    Fintype.card (InvisibleComp G B x) ≤ Fintype.card ↥((visibleSet B x)ᶜ) :=
  Fintype.card_le_of_surjective _ fun C ↦ C.ind fun v ↦ ⟨v, rfl⟩

/-- **Information State Space Compression (`|V_I| ≤ |Z|`, `main.tex:552–557`)**:
The information state space never exceeds the full state space in size. -/
theorem card_infoState_le_card_searchState {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) [Fintype (InfoState G B K)] :
    Fintype.card (InfoState G B K) ≤ Fintype.card (SearchState V K) :=
  Fintype.card_le_of_injective (decodeInfoState G B K) (decodeInfoState_injective G B K)

/-- **Strict Compression Under Nonempty Visibility**:
Whenever at least one configuration `x` sees at least one vertex (`(visibleSet B x).Nonempty`),
`|V_I| < |Z|` strictly. -/
theorem card_infoState_lt_card_searchState {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Matrix V V Bool) (K : ℕ) [Fintype (InfoState G B K)]
    (hvis : ∃ x : PositionVec V K, (visibleSet B x).Nonempty) :
    Fintype.card (InfoState G B K) < Fintype.card (SearchState V K) := by
  classical
  obtain ⟨x, v, hv⟩ := hvis
  refine Fintype.card_lt_of_injective_not_surjective
    (decodeInfoState G B K) (decodeInfoState_injective G B K) ?_
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj (.placed x (allDirty V))
  cases z with
  | init => simp [decodeInfoState] at hz
  | placed x' c =>
    simp only [decodeInfoState, SearchState.placed.injEq] at hz
    rcases hz with ⟨hx, hd⟩
    subst hx
    have hval := congrFun hd v
    have hnot : ¬ v ∈ (visibleSet B x')ᶜ := fun h ↦ h hv
    simp [hnot] at hval

end Papers.arxiv_2105_06150
