/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtěch Dvořák, "Waiter–Client
   triangle-factor game on the edges of the complete graph", arXiv:2103.00066,
   https://arxiv.org/abs/2103.00066, DOI: https://doi.org/10.1016/j.ejc.2021.103356. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00066.GoodComponents

/-!
# Crucial Components, Crucial Vertices, and the Essential Lower Bound

This module formalizes the play-log state tracking for the unbiased Waiter–Client
triangle-factor game on `K_n`, crucial connected components in a round, difficult rounds, the
fresh crucial-vertex sets $B_i = A_i \setminus \bigcup_{j < i} A_j$, Lemma 3.7,
and Corollary 3.12 of `finalversion.tex`.

## Main declarations

* `Papers.«arxiv-2103.00066».GameRound`, `Papers.«arxiv-2103.00066».claimed`,
  `Papers.«arxiv-2103.00066».discarded`, `Papers.«arxiv-2103.00066».goodState`,
  `Papers.«arxiv-2103.00066».IsValidPlayLog`, with `_def`/`_nil`/`_cons`/`_iff` APIs,
  `disjoint_claimed_discarded`, `isGoodComponentTracking_goodState`, `card_claimed_le_length`,
  `card_claimed_eq_length`, and suffix-monotonicity lemmas.
* `Papers.«arxiv-2103.00066».IsCrucialComponent`, `Papers.«arxiv-2103.00066».roundCrucialVerts`,
  `Papers.«arxiv-2103.00066».prevCrucialVerts`, `Papers.«arxiv-2103.00066».freshCrucialVerts`,
  `Papers.«arxiv-2103.00066».IsDifficultRound`, and
  `Papers.«arxiv-2103.00066».card_prevCrucialVerts_cons`.
* `Papers.«arxiv-2103.00066».three_le_card_componentVerts_inter_freshCrucialVerts`: Lemma 3.7
  (stated without the unneeded offer-cardinality hypothesis `Q.card = 2`).
* `Papers.«arxiv-2103.00066».six_le_card_freshCrucialVerts_of_isDifficultRound`: Corollary 3.12.

## Source correspondence

Corresponds to Section 3 (lines 208–365) of `finalversion.tex`:

* Definition 3.2 (lines 208–210): `Papers.«arxiv-2103.00066».IsCrucialComponent`.
* Line 223: `Papers.«arxiv-2103.00066».IsDifficultRound`.
* Definition 3.6 (lines 263–265): `Papers.«arxiv-2103.00066».roundCrucialVerts`,
  `Papers.«arxiv-2103.00066».prevCrucialVerts`, `Papers.«arxiv-2103.00066».freshCrucialVerts`.
* Lemma 3.7 (lines 271–348):
  `Papers.«arxiv-2103.00066».three_le_card_componentVerts_inter_freshCrucialVerts`.
* Corollary 3.12 (lines 359–365):
  `Papers.«arxiv-2103.00066».six_le_card_freshCrucialVerts_of_isDifficultRound`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-! ### 1. Play Log Representation and Invariants -/

section PlayLog

/-- A single round of the unbiased Waiter–Client triangle-factor game on `K_n`, consisting of
Waiter's offered subset of edges and Client's chosen edge. -/
@[ext] structure GameRound (n : ℕ) where
  /-- The edges of `K_n` offered by Waiter in this round. -/
  offer : Finset (completeGraph (Fin n)).edgeSet
  /-- The edge chosen by Client for Client's graph in this round. -/
  choice : (completeGraph (Fin n)).edgeSet

variable {n : ℕ}

/-- The finset of edges claimed by Client across a reverse-chronological play log
(`[]` is round `0`; `rnd :: prev` appends round `rnd` after `prev`). -/
def claimed : List (GameRound n) → Finset (completeGraph (Fin n)).edgeSet
  | [] => ∅
  | rnd :: prev => insert rnd.choice (claimed prev)

/-- Definitional expansion of `Papers.«arxiv-2103.00066».claimed`. -/
theorem claimed_def (log : List (GameRound n)) :
    claimed log = match log with
      | [] => ∅
      | rnd :: prev => insert rnd.choice (claimed prev) := by cases log <;> rfl

/-- On an empty play log, Client has claimed no edges. -/
@[simp, grind =] theorem claimed_nil : claimed ([] : List (GameRound n)) = ∅ := rfl

/-- Appending a round inserts `rnd.choice` into Client's claimed edges. -/
@[simp, grind =] theorem claimed_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    claimed (rnd :: prev) = insert rnd.choice (claimed prev) := rfl

/-- The finset of edges discarded to Waiter across a reverse-chronological play log. -/
def discarded : List (GameRound n) → Finset (completeGraph (Fin n)).edgeSet
  | [] => ∅
  | rnd :: prev => rnd.offer.erase rnd.choice ∪ discarded prev

/-- Definitional expansion of `Papers.«arxiv-2103.00066».discarded`. -/
theorem discarded_def (log : List (GameRound n)) :
    discarded log = match log with
      | [] => ∅
      | rnd :: prev => rnd.offer.erase rnd.choice ∪ discarded prev := by cases log <;> rfl

/-- On an empty play log, Waiter has accumulated no discarded edges. -/
@[simp, grind =] theorem discarded_nil : discarded ([] : List (GameRound n)) = ∅ := rfl

/-- Appending a round adds `rnd.offer.erase rnd.choice` to the discarded edges. -/
@[simp, grind =] theorem discarded_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    discarded (rnd :: prev) = rnd.offer.erase rnd.choice ∪ discarded prev := rfl

/-- The good-component tracking state after playing a reverse-chronological play log. -/
noncomputable def goodState : List (GameRound n) → GoodComponentState n
  | [] => GoodComponentState.initial n
  | rnd :: prev =>
    stepGoodComponentState (clientGraph (claimed prev)) (goodState prev) rnd.choice.1

/-- Definitional expansion of `Papers.«arxiv-2103.00066».goodState`. -/
theorem goodState_def (log : List (GameRound n)) :
    goodState log = match log with
      | [] => GoodComponentState.initial n
      | rnd :: prev =>
        stepGoodComponentState (clientGraph (claimed prev)) (goodState prev) rnd.choice.1 := by
  cases log <;> rfl

/-- The good-component state on an empty play log is `GoodComponentState.initial n`. -/
@[simp, grind =] theorem goodState_nil :
    goodState ([] : List (GameRound n)) = GoodComponentState.initial n := rfl

/-- Updating the good-component state upon appending a round. -/
@[simp, grind =] theorem goodState_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    goodState (rnd :: prev) =
      stepGoodComponentState (clientGraph (claimed prev)) (goodState prev) rnd.choice.1 := rfl

/-- Validity predicate for a reverse-chronological play log: every round offers two previously
unclaimed, undiscarded edges and Client chooses one of them. -/
def IsValidPlayLog : List (GameRound n) → Prop
  | [] => True
  | rnd :: prev => IsValidPlayLog prev ∧
      rnd.offer ⊆ Finset.univ \ (claimed prev ∪ discarded prev) ∧
      rnd.offer.card = 2 ∧ rnd.choice ∈ rnd.offer

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsValidPlayLog`. -/
theorem isValidPlayLog_def (log : List (GameRound n)) :
    IsValidPlayLog log = match log with
      | [] => True
      | rnd :: prev => IsValidPlayLog prev ∧
          rnd.offer ⊆ Finset.univ \ (claimed prev ∪ discarded prev) ∧
          rnd.offer.card = 2 ∧ rnd.choice ∈ rnd.offer := by cases log <;> rfl

/-- An empty play log is valid. -/
@[simp] theorem isValidPlayLog_nil : IsValidPlayLog ([] : List (GameRound n)) ↔ True := Iff.rfl

/-- Characterization of validity for a cons play log `rnd :: prev`. -/
@[simp, grind =] theorem isValidPlayLog_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    IsValidPlayLog (rnd :: prev) ↔ IsValidPlayLog prev ∧
      rnd.offer ⊆ Finset.univ \ (claimed prev ∪ discarded prev) ∧
      rnd.offer.card = 2 ∧ rnd.choice ∈ rnd.offer := Iff.rfl

/-- In a valid play log, Client's claimed edges and Waiter's discarded edges are disjoint. -/
theorem disjoint_claimed_discarded {log : List (GameRound n)} (hValid : IsValidPlayLog log) :
    Disjoint (claimed log) (discarded log) := by
  induction log with
  | nil => simp
  | cons rnd prev ih =>
    rcases (isValidPlayLog_cons rnd prev).mp hValid with ⟨hPrev, hOffer, _, hChoice⟩
    rw [claimed_cons, discarded_cons, Finset.disjoint_insert_left, Finset.disjoint_union_right]
    have hFresh := Finset.mem_sdiff.mp (hOffer hChoice)
    refine ⟨?_, ?_, ih hPrev⟩
    · rw [Finset.mem_union]
      exact (Or.elim · (Finset.notMem_erase _ _) (fun h ↦ hFresh.2 (Finset.mem_union_right _ h)))
    · rw [Finset.disjoint_left]
      intro e he_cl he_er
      exact (Finset.mem_sdiff.mp (hOffer (Finset.erase_subset _ _ he_er))).2
        (Finset.mem_union_left _ he_cl)

/-- In a valid play log, `(clientGraph (claimed log), goodState log)` satisfies
`IsGoodComponentTracking`. -/
theorem isGoodComponentTracking_goodState {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) :
    IsGoodComponentTracking (clientGraph (claimed log)) (goodState log) := by
  induction log with
  | nil =>
    rw [claimed_nil, clientGraph_empty, goodState_nil]
    exact isGoodComponentTracking_initial n
  | cons rnd prev ih =>
    have hPrev := ((isValidPlayLog_cons rnd prev).mp hValid).1
    rw [claimed_cons, clientGraph_insert_eq_addEdge, goodState_cons]
    exact isGoodComponentTracking_step (ih hPrev) rnd.choice

/-- The number of claimed edges never exceeds the number of rounds in the play log. -/
theorem card_claimed_le_length (log : List (GameRound n)) : (claimed log).card ≤ log.length := by
  induction log with
  | nil => simp
  | cons rnd prev ih =>
    rw [claimed_cons, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

/-- In a valid play log, Client has claimed exactly one edge per round. -/
theorem card_claimed_eq_length {log : List (GameRound n)} (hValid : IsValidPlayLog log) :
    (claimed log).card = log.length := by
  induction log with
  | nil => simp
  | cons rnd prev ih =>
    rcases (isValidPlayLog_cons rnd prev).mp hValid with ⟨hPrev, hOffer, _, hChoice⟩
    have hnot : rnd.choice ∉ claimed prev := fun hm ↦
      (Finset.mem_sdiff.mp (hOffer hChoice)).2 (Finset.mem_union_left _ hm)
    rw [claimed_cons, Finset.card_insert_of_notMem hnot, List.length_cons, ih hPrev]

/-- Validity of a play log is preserved by taking any suffix. -/
theorem isValidPlayLog_of_suffix {pref prev : List (GameRound n)} (hSuf : pref <:+ prev)
    (hValid : IsValidPlayLog prev) : IsValidPlayLog pref := by
  induction prev with
  | nil => rwa [List.suffix_nil.mp hSuf]
  | cons rnd tail ih =>
    rcases List.suffix_cons_iff.mp hSuf with rfl | hSuf'
    exacts [hValid, ih hSuf' ((isValidPlayLog_cons rnd tail).mp hValid).1]

private lemma finset_mono_of_suffix {α : Type*} (f : List (GameRound n) → Finset α)
    (hstep : ∀ rnd tail, f tail ⊆ f (rnd :: tail))
    {pref prev : List (GameRound n)} (hSuf : pref <:+ prev) : f pref ⊆ f prev := by
  induction prev with
  | nil => rw [List.suffix_nil.mp hSuf]
  | cons rnd tail ih =>
    rcases List.suffix_cons_iff.mp hSuf with rfl | hSuf'
    exacts [Finset.Subset.rfl, (ih hSuf').trans (hstep rnd tail)]

/-- Claimed edges grow monotonically along suffixes of a play log. -/
theorem claimed_subset_of_suffix {pref prev : List (GameRound n)} (hSuf : pref <:+ prev) :
    claimed pref ⊆ claimed prev :=
  finset_mono_of_suffix claimed (fun _ _ ↦ Finset.subset_insert _ _) hSuf

/-- Discarded edges grow monotonically along suffixes of a play log. -/
theorem discarded_subset_of_suffix {pref prev : List (GameRound n)} (hSuf : pref <:+ prev) :
    discarded pref ⊆ discarded prev :=
  finset_mono_of_suffix discarded (fun _ _ ↦ Finset.subset_union_right) hSuf

/-- Good component vertices grow monotonically along suffixes of a play log. -/
theorem goodVerts_subset_of_suffix {pref prev : List (GameRound n)} (hSuf : pref <:+ prev) :
    (goodState pref).goodVerts ⊆ (goodState prev).goodVerts :=
  finset_mono_of_suffix (fun l ↦ (goodState l).goodVerts)
    (fun _ _ ↦ subset_goodVerts_stepGoodComponentState _ _ _) hSuf

/-- Client's graph grows monotonically as a spanning subgraph along suffixes of a play log. -/
theorem clientGraph_le_of_suffix {pref prev : List (GameRound n)} (hSuf : pref <:+ prev) :
    clientGraph (claimed pref) ≤ clientGraph (claimed prev) :=
  clientGraph_mono (claimed_subset_of_suffix hSuf)

private lemma isSuffix_of_isSuffix_of_length_le {α : Type*} {a b l : List α}
    (ha : a <:+ l) (hb : b <:+ l) (hlen : a.length ≤ b.length) : a <:+ b := by
  induction l generalizing a b with
  | nil => rw [List.suffix_nil.mp ha, List.suffix_nil.mp hb]
  | cons _ t ih =>
    rcases List.suffix_cons_iff.mp hb with rfl | hb'
    · exact ha
    · rcases List.suffix_cons_iff.mp ha with rfl | ha'
      · have := hb'.length_le; rw [List.length_cons] at hlen; omega
      · exact ih ha' hb' hlen

private lemma suffix_trichotomy {α : Type*} {r₁ r₂ : α} {p₁ p₂ l : List α}
    (h₁ : (r₁ :: p₁) <:+ l) (h₂ : (r₂ :: p₂) <:+ l) :
    (r₁ :: p₁ = r₂ :: p₂) ∨ (r₁ :: p₁) <:+ p₂ ∨ (r₂ :: p₂) <:+ p₁ := by
  rcases lt_trichotomy (r₁ :: p₁).length (r₂ :: p₂).length with hlt | heq | hgt
  · right; left
    rcases List.suffix_cons_iff.mp (isSuffix_of_isSuffix_of_length_le h₁ h₂ hlt.le) with h | h
    exacts [absurd (h ▸ hlt) (lt_irrefl _), h]
  · exact Or.inl ((isSuffix_of_isSuffix_of_length_le h₁ h₂ heq.le).eq_of_length heq)
  · right; right
    rcases List.suffix_cons_iff.mp (isSuffix_of_isSuffix_of_length_le h₂ h₁ hgt.le) with h | h
    exacts [absurd (h ▸ hgt) (lt_irrefl _), h]

end PlayLog

/-! ### 2. Crucial Components, Crucial Vertices (`A_i`, `B_i`), and Difficult Rounds -/

section CrucialDefinitions

variable {n : ℕ}

/-- A connected component `c` of `G` is *crucial* in a round offering `Q` if `Q` contains some
crucial edge whose endpoints lie in `c` (lines 208–210 of `finalversion.tex`). -/
def IsCrucialComponent (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) (c : G.ConnectedComponent) : Prop :=
  ∃ e ∈ Q, IsCrucialEdge G st e ∧ ∀ v ∈ e.1, v ∈ c

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsCrucialComponent`. -/
theorem isCrucialComponent_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) (c : G.ConnectedComponent) :
    IsCrucialComponent G st Q c =
      (∃ e ∈ Q, IsCrucialEdge G st e ∧ ∀ v ∈ e.1, v ∈ c) := rfl

/-- Characterization of `Papers.«arxiv-2103.00066».IsCrucialComponent`. -/
@[simp, grind =] theorem isCrucialComponent_iff (G : SimpleGraph (Fin n))
    (st : GoodComponentState n) (Q : Finset (completeGraph (Fin n)).edgeSet)
    (c : G.ConnectedComponent) :
    IsCrucialComponent G st Q c ↔
      ∃ e ∈ Q, IsCrucialEdge G st e ∧ ∀ v ∈ e.1, v ∈ c := Iff.rfl

/-- The union `A_i` of vertex sets of all connected components of `G` that are crucial in a round
offering `Q` (lines 263–265 of `finalversion.tex`). -/
noncomputable def roundCrucialVerts (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ e ∈ Q, IsCrucialEdge G st e ∧ ∃ u ∈ e.1, G.Reachable v u

/-- Definitional expansion of `Papers.«arxiv-2103.00066».roundCrucialVerts`. -/
theorem roundCrucialVerts_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) :
    roundCrucialVerts G st Q = (by
      classical
      exact Finset.univ.filter fun v ↦
        ∃ e ∈ Q, IsCrucialEdge G st e ∧ ∃ u ∈ e.1, G.Reachable v u) := by
  classical
  ext v; simp [roundCrucialVerts]

/-- Membership characterization for `Papers.«arxiv-2103.00066».roundCrucialVerts`. -/
@[simp, grind =] theorem mem_roundCrucialVerts_iff (G : SimpleGraph (Fin n))
    (st : GoodComponentState n) (Q : Finset (completeGraph (Fin n)).edgeSet) (v : Fin n) :
    v ∈ roundCrucialVerts G st Q ↔
      ∃ e ∈ Q, IsCrucialEdge G st e ∧ ∃ u ∈ e.1, G.Reachable v u := by
  classical
  simp [roundCrucialVerts]

/-- Under `IsGoodComponentTracking G st`, `v ∈ roundCrucialVerts G st Q` holds if and only if
`G.connectedComponentMk v` is a crucial connected component for `(G, st, Q)`. -/
theorem mem_roundCrucialVerts_iff_isCrucialComponent {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st)
    (Q : Finset (completeGraph (Fin n)).edgeSet) (v : Fin n) :
    v ∈ roundCrucialVerts G st Q ↔ IsCrucialComponent G st Q (G.connectedComponentMk v) := by
  rw [mem_roundCrucialVerts_iff, isCrucialComponent_iff]
  constructor
  · rintro ⟨e, heQ, hCru, u, hu, hvu⟩
    refine ⟨e, heQ, hCru, fun w hw ↦ ?_⟩
    rcases e with ⟨ev, _⟩; induction ev using Sym2.ind with | _ a b =>
    have hab := (reachable_of_isCrucialEdge hTrack hCru rfl).1
    have huw : G.Reachable u w := by
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
      exacts [Reachable.rfl, hab, hab.symm, Reachable.rfl]
    change w ∈ (G.connectedComponentMk v).supp
    exact (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.sound (hvu.trans huw).symm)
  · rintro ⟨e, heQ, hCru, hall⟩
    rcases e with ⟨ev, hev⟩; induction ev using Sym2.ind with | _ a b =>
    have ha : a ∈ (G.connectedComponentMk v).supp := hall a (Sym2.mem_mk_left a b)
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at ha
    exact ⟨⟨s(a, b), hev⟩, heQ, hCru, a, Sym2.mem_mk_left a b, ha.symm⟩

/-- The cumulative union `⋃_{j ≤ i} A_j` of crucial component vertices over all rounds in `log`. -/
noncomputable def prevCrucialVerts : List (GameRound n) → Finset (Fin n)
  | [] => ∅
  | rnd :: prev =>
    roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) rnd.offer ∪
      prevCrucialVerts prev

/-- Definitional expansion of `Papers.«arxiv-2103.00066».prevCrucialVerts`. -/
theorem prevCrucialVerts_def (log : List (GameRound n)) :
    prevCrucialVerts log = match log with
      | [] => ∅
      | rnd :: prev =>
        roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) rnd.offer ∪
          prevCrucialVerts prev := by cases log <;> rfl

/-- On an empty play log, no vertices have belonged to a crucial component. -/
@[simp, grind =] theorem prevCrucialVerts_nil :
    prevCrucialVerts ([] : List (GameRound n)) = ∅ := rfl

/-- Appending a round updates `prevCrucialVerts` by taking the union with that round's
`roundCrucialVerts`. -/
@[simp, grind =] theorem prevCrucialVerts_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    prevCrucialVerts (rnd :: prev) =
      roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) rnd.offer ∪
        prevCrucialVerts prev := rfl

/-- The fresh crucial vertices `B_i = A_i \ ⋃_{j < i} A_j` introduced when offering `rnd` after
`prev` (lines 263–265 of `finalversion.tex`). -/
noncomputable def freshCrucialVerts (prev : List (GameRound n)) (rnd : GameRound n) :
    Finset (Fin n) :=
  roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) rnd.offer \
    prevCrucialVerts prev

/-- Definitional expansion of `Papers.«arxiv-2103.00066».freshCrucialVerts`. -/
theorem freshCrucialVerts_def (prev : List (GameRound n)) (rnd : GameRound n) :
    freshCrucialVerts prev rnd =
      roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) rnd.offer \
        prevCrucialVerts prev := rfl

/-- A round offering `Q` at `(G, st)` is *difficult* if `Q` consists of two crucial edges (line 223
of `finalversion.tex`). -/
def IsDifficultRound (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) : Prop :=
  Q.card = 2 ∧ ∀ e ∈ Q, IsCrucialEdge G st e

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsDifficultRound`. -/
theorem isDifficultRound_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) :
    IsDifficultRound G st Q = (Q.card = 2 ∧ ∀ e ∈ Q, IsCrucialEdge G st e) := rfl

/-- Characterization of `Papers.«arxiv-2103.00066».IsDifficultRound`. -/
@[simp, grind =] theorem isDifficultRound_iff (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) :
    IsDifficultRound G st Q ↔ Q.card = 2 ∧ ∀ e ∈ Q, IsCrucialEdge G st e := Iff.rfl

/-- Cardinality decomposition of `prevCrucialVerts (rnd :: prev)` into `prevCrucialVerts prev` and
`freshCrucialVerts prev rnd`. -/
theorem card_prevCrucialVerts_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    (prevCrucialVerts (rnd :: prev)).card =
      (prevCrucialVerts prev).card + (freshCrucialVerts prev rnd).card := by
  rw [prevCrucialVerts_cons, freshCrucialVerts_def, Finset.union_comm,
    ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]

end CrucialDefinitions

/-! ### 3. Graph Pruning, Minimum-Degree Cycles, and Component Lifting Helpers -/

section GraphHelpers

variable {n : ℕ}

private lemma not_isAcyclic_of_two_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {I : SimpleGraph V} [DecidableRel I.Adj] (hdeg : ∀ v : V, 2 ≤ I.degree v) :
    ¬I.IsAcyclic := by
  classical
  intro hAcyc
  have hhand := I.sum_degrees_eq_twice_card_edges
  have hsum_le : 2 * Fintype.card V ≤ ∑ v : V, I.degree v :=
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, I.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
  have hcyc0 : I.cyclomaticNumber = 0 := I.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hAcyc
  have hadd := I.cyclomaticNumber_add_card_verts
  have hcomp : 1 ≤ Nat.card I.ConnectedComponent := Nat.card_pos
  omega

private noncomputable def pruneEdges {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) :
    Finset (Sym2 V) := by
  classical
  exact if h : ∃ e ∈ S, ∀ v ∈ e, 2 ≤ (S.filter fun f ↦ v ∈ f).card then
    pruneEdges (S.erase h.choose)
  else S
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem h.choose_spec.1

private lemma pruneEdges_subset {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) :
    pruneEdges S ⊆ S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rw [pruneEdges]; split_ifs with h
    · exact (ih _ (hcard ▸ Finset.card_erase_lt_of_mem h.choose_spec.1) _ rfl).trans
        (Finset.erase_subset _ _)
    · exact Finset.Subset.rfl

private lemma pruneEdges_nonempty_incident {V : Type*} [DecidableEq V] (S : Finset (Sym2 V))
    {v : V} (hv : (S.filter fun f ↦ v ∈ f).Nonempty) :
    ((pruneEdges S).filter fun f ↦ v ∈ f).Nonempty := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rw [pruneEdges]; split_ifs with h
    · have hspec := h.choose_spec
      refine ih _ (hcard ▸ Finset.card_erase_lt_of_mem hspec.1) (S.erase h.choose) ?_ rfl
      by_cases hve : v ∈ h.choose
      · have h2 := hspec.2 v hve
        have hfilt : (S.erase h.choose).filter (fun f ↦ v ∈ f) =
            (S.filter fun f ↦ v ∈ f).erase h.choose := by
          ext f; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [← Finset.card_pos, hfilt,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hspec.1, hve⟩)]
        omega
      · obtain ⟨f, hf⟩ := hv; rw [Finset.mem_filter] at hf
        exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun hEq ↦ hve (hEq ▸ hf.2), hf.1⟩, hf.2⟩⟩
    · exact hv

private lemma pruneEdges_not_both_deg_ge_two {V : Type*} [DecidableEq V] (S : Finset (Sym2 V))
    {e : Sym2 V} (he : e ∈ pruneEdges S) :
    ∃ v ∈ e, ((pruneEdges S).filter fun f ↦ v ∈ f).card ≤ 1 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rw [pruneEdges] at he ⊢; split_ifs at he ⊢ with h
    · exact ih _ (hcard ▸ Finset.card_erase_lt_of_mem h.choose_spec.1) _ he rfl
    · push Not at h; obtain ⟨v, hv, hlt2⟩ := h e he; exact ⟨v, hv, by omega⟩

private lemma not_triangle_subset_pruneEdges {V : Type*} [DecidableEq V] (S₀ : Finset (Sym2 V))
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (h1 : s(x, y) ∈ pruneEdges S₀) (h2 : s(y, z) ∈ pruneEdges S₀)
    (h3 : s(z, x) ∈ pruneEdges S₀) : False := by
  classical
  obtain ⟨v, hv_mem, hv_le⟩ := pruneEdges_not_both_deg_ge_two S₀ h1
  rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
  · have hsub : ({s(v, y), s(z, v)} : Finset (Sym2 V)) ⊆ (pruneEdges S₀).filter (v ∈ ·) := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      exacts [Finset.mem_filter.mpr ⟨h1, Sym2.mem_mk_left _ _⟩,
        Finset.mem_filter.mpr ⟨h3, Sym2.mem_mk_right _ _⟩]
    have hne : s(v, y) ≠ s(z, v) := fun hEq ↦ by
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hvz, _⟩ | ⟨_, hyz'⟩; exacts [hzx hvz.symm, hyz hyz']
    have := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub); omega
  · have hsub : ({s(x, v), s(v, z)} : Finset (Sym2 V)) ⊆ (pruneEdges S₀).filter (v ∈ ·) := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      exacts [Finset.mem_filter.mpr ⟨h1, Sym2.mem_mk_right _ _⟩,
        Finset.mem_filter.mpr ⟨h2, Sym2.mem_mk_left _ _⟩]
    have hne : s(x, v) ≠ s(v, z) := fun hEq ↦ by
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hxv, _⟩ | ⟨hxz, _⟩; exacts [hxy hxv, hzx hxz.symm]
    have := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub); omega

private def walkToConnectedComponent {V : Type*} {G : SimpleGraph V} {a : V} :
    ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ (G.connectedComponentMk a).supp),
      (G.connectedComponentMk a).toSimpleGraph.Walk ⟨x, hx⟩
        ⟨y, (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.sound p.reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hx))⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hx =>
    let hy := (G.connectedComponentMk a).mem_supp_of_adj_mem_supp hx hadj
    Walk.cons (((G.connectedComponentMk a).toSimpleGraph_adj hx hy).mpr hadj)
      (walkToConnectedComponent q hy)

private lemma walkToConnectedComponent_length {V : Type*} {G : SimpleGraph V} {a : V} :
    ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ (G.connectedComponentMk a).supp),
      (walkToConnectedComponent p hx).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hx => by simp [walkToConnectedComponent, walkToConnectedComponent_length q]

private lemma walkToConnectedComponent_support_map {V : Type*} {G : SimpleGraph V} {a : V} :
    ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ (G.connectedComponentMk a).supp),
      (walkToConnectedComponent p hx).support.map Subtype.val = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hx => by
    simp [walkToConnectedComponent, walkToConnectedComponent_support_map q]

private lemma walkToConnectedComponent_edges_map {V : Type*} {G : SimpleGraph V} {a : V} :
    ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ (G.connectedComponentMk a).supp),
      (walkToConnectedComponent p hx).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hx => by
    simp [walkToConnectedComponent, walkToConnectedComponent_edges_map q]

private lemma addEdgeComponent_hasTriangleFactor_and_eq {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge G st e) (he : e.1 = s(a, b))
    [Fintype ((addEdge G e.1).connectedComponentMk a)]
    [Fintype ((addEdge G e.1).connectedComponentMk a).toSimpleGraph.edgeSet] :
    ((addEdge G e.1).connectedComponentMk a).toSimpleGraph.HasTriangleFactor ∧
      3 * ((addEdge G e.1).connectedComponentMk a).toSimpleGraph.edgeFinset.card + 3 =
        4 * Fintype.card ((addEdge G e.1).connectedComponentMk a) := by
  have hdecl := (isDeclaredGoodEdge_iff G st.goodVerts e.1).mp
    ((isCrucialEdge_iff G st e).mp hCru).2
  rw [← connectedComponentMk_addEdge_eq_addEdgeComponent G (he ▸ Sym2.mem_mk_left a b)] at hdecl
  refine ⟨hdecl.2.1, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← ((addEdge G e.1).connectedComponentMk a).ncard_supp,
    edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hdecl.2.2

private lemma not_four_le_isCycle_of_isCrucialEdge {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge G st e) (he : e.1 = s(a, b))
    {u : Fin n} (hu : u ∈ componentVerts G a)
    {c : (addEdge G e.1).Walk u u} (hc : c.IsCycle) : ¬4 ≤ c.length := by
  classical
  let G' := addEdge G e.1; let C' := G'.connectedComponentMk a
  have hu_supp : u ∈ C'.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    (ConnectedComponent.sound (((mem_componentVerts_iff G a u).mp hu).symm.mono (le_addEdge G e.1)))
  obtain ⟨hFac, hEq⟩ := addEdgeComponent_hasTriangleFactor_and_eq hCru he
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ v _ hadj q =>
    rcases (Walk.cons_isCycle_iff q hadj).mp hc with ⟨hq_path, hnot_mem⟩
    let hv_supp : v ∈ C'.supp := C'.mem_supp_of_adj_mem_supp hu_supp hadj
    let q' := walkToConnectedComponent q hv_supp
    have hq'_path : q'.IsPath := by
      rw [Walk.isPath_def]
      exact (by rw [walkToConnectedComponent_support_map]; exact hq_path.support_nodup :
        (q'.support.map Subtype.val).Nodup).of_map Subtype.val
    have hadj' : C'.toSimpleGraph.Adj ⟨u, hu_supp⟩ ⟨v, hv_supp⟩ :=
      (C'.toSimpleGraph_adj hu_supp hv_supp).mpr hadj
    have hnot_mem' : s(⟨u, hu_supp⟩, ⟨v, hv_supp⟩) ∉ q'.edges := fun hmem ↦ hnot_mem <| by
      have hmap : s(u, v) ∈ q'.edges.map (Sym2.map Subtype.val) :=
        List.mem_map.mpr ⟨s(⟨u, hu_supp⟩, ⟨v, hv_supp⟩), hmem, rfl⟩
      rwa [walkToConnectedComponent_edges_map] at hmap
    let γ : SimpleCycle C'.toSimpleGraph := SimpleCycle.ofWalk (Walk.cons hadj' q')
      ((Walk.cons_isCycle_iff q' hadj').mpr ⟨hq'_path, hnot_mem'⟩)
    rw [show (Walk.cons hadj q).length = γ.length from by
      rw [SimpleCycle.length_ofWalk, Walk.length_cons, Walk.length_cons,
        walkToConnectedComponent_length]]
    exact C'.connected_toSimpleGraph.not_four_le_simpleCycle_length_of_card_edgeFinset_eq hFac hEq γ

private lemma existsUnique_threeClique_addEdge_of_mem_componentVerts
    {G : SimpleGraph (Fin n)} {st : GoodComponentState n} {e : (completeGraph (Fin n)).edgeSet}
    {a b : Fin n} (hCru : IsCrucialEdge G st e) (he : e.1 = s(a, b))
    {v : Fin n} (hv : v ∈ componentVerts G a) :
    ∃! t : Finset (Fin n), (addEdge G e.1).IsNClique 3 t ∧ v ∈ t := by
  classical
  let G' := addEdge G e.1; let C' := G'.connectedComponentMk a
  have hv_supp : v ∈ C'.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    (ConnectedComponent.sound (((mem_componentVerts_iff G a v).mp hv).symm.mono (le_addEdge G e.1)))
  obtain ⟨hFac, hEq⟩ := addEdgeComponent_hasTriangleFactor_and_eq hCru he
  obtain ⟨tC, htC, htC_uniq⟩ :=
    C'.connected_toSimpleGraph.existsUnique_threeClique_of_card_edgeFinset_eq hFac hEq ⟨v, hv_supp⟩
  let valEmb : C' ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨tC.map valEmb, ⟨⟨fun x hx y hy hxy ↦ ?_, by simp [htC.1.card_eq]⟩,
      Finset.mem_map.mpr ⟨⟨v, hv_supp⟩, htC.2, rfl⟩⟩, fun t ⟨ht, hvt⟩ ↦ ?_⟩
  · rw [Finset.coe_map] at hx hy; obtain ⟨xc, hxc, rfl⟩ := hx; obtain ⟨yc, hyc, rfl⟩ := hy
    exact (C'.toSimpleGraph_adj xc.2 yc.2).mp
      (htC.1.isClique hxc hyc fun h ↦ hxy (congrArg (Subtype.val : C' → Fin n) h))
  · have hsub : ∀ w ∈ t, w ∈ C'.supp := fun w hw ↦ if hwv : w = v then hwv ▸ hv_supp
      else C'.mem_supp_of_adj_mem_supp hv_supp (ht.isClique hvt hw (Ne.symm hwv))
    let tC' : Finset C' := t.subtype (· ∈ C'.supp)
    have hftC' : tC'.map valEmb = t := by
      ext w
      simp only [valEmb, tC', Function.Embedding.coeFn_mk, Finset.mem_map, Finset.mem_subtype]
      exact ⟨fun ⟨_, hx, hxw⟩ ↦ hxw ▸ hx, fun hw ↦ ⟨⟨w, hsub w hw⟩, hw, rfl⟩⟩
    rw [← hftC', htC_uniq tC' ⟨⟨fun x hx y hy hxy ↦ (C'.toSimpleGraph_adj x.2 y.2).mpr
      (ht.isClique (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
        (Subtype.coe_ne_coe.mpr hxy)), by
      have hc : (tC'.map valEmb).card = tC'.card := Finset.card_map _
      rw [hftC'] at hc; exact hc.symm.trans ht.card_eq⟩, Finset.mem_subtype.mpr hvt⟩]

private lemma exists_isPath_subset_componentVerts {G G' : SimpleGraph (Fin n)} (hle : G ≤ G')
    {p u v : Fin n} (hu : u ∈ componentVerts G p) (hv : v ∈ componentVerts G p) :
    ∃ w : G'.Walk u v, w.IsPath ∧ ∀ z ∈ w.support, z ∈ componentVerts G p := by
  rw [mem_componentVerts_iff] at hu hv
  obtain ⟨P, hP⟩ := (hu.symm.trans hv).exists_isPath
  refine ⟨P.map (Hom.ofLE hle), hP.map Function.injective_id, fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz; obtain ⟨z₀, hz₀, rfl⟩ := hz
  rw [mem_componentVerts_iff]; exact hu.trans (P.takeUntil z₀ hz₀).reachable

end GraphHelpers

/-! ### 4. Earlier Crucial Component Families, Claims 1–4, and Main Results -/

section EssentialLemma

variable {n : ℕ}

private lemma card_componentEdges_of_isCrucialEdge {G : SimpleGraph (Fin n)} [Fintype G.edgeSet]
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st)
    {e : (completeGraph (Fin n)).edgeSet} (hCru : IsCrucialEdge G st e)
    {a b : Fin n} (he : e.1 = s(a, b)) :
    3 * (componentEdges G a).card + 6 = 4 * (componentVerts G a).card ∧
      3 ∣ (componentVerts G a).card := by
  classical
  have hab_reach := (reachable_of_isCrucialEdge hTrack hCru he).1
  have hab_ne : a ≠ b := by
    have hnd := (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet e.2
    rwa [he, Sym2.mk_isDiag_iff] at hnd
  have hnot_adj : ¬G.Adj a b := fun hadj ↦
    ((isCrucialEdge_iff G st e).mp hCru).1 (he ▸ G.mem_edgeSet.mpr hadj)
  have hdecl := (isDeclaredGoodEdge_iff G st.goodVerts e.1).mp
    ((isCrucialEdge_iff G st e).mp hCru).2
  have hV : (addEdgeComponent G e.1).supp.ncard = (componentVerts G a).card := by
    rw [← card_componentVerts_addEdgeComponent G e.1 (he ▸ Sym2.mem_mk_left a b), he,
      componentVerts_addEdge_of_reachable hab_reach]
  have hE : (addEdgeComponent G e.1).toSimpleGraph.edgeSet.ncard =
      (componentEdges G a).card + 1 := by
    rcases e with ⟨ev, hev⟩; dsimp only at he; subst he
    let _ : Fintype (addEdge G s(a, b)).edgeSet := Fintype.ofFinite _
    rw [← card_componentEdges_addEdgeComponent G s(a, b) (Sym2.mem_mk_left a b),
      componentEdges_addEdge_of_reachable hab_ne hab_reach, Finset.card_insert_of_notMem fun hm ↦
        hnot_adj ((mem_componentEdges_mk_iff G a a b).mp hm).1]
  have hEq := hdecl.2.2; rw [hV, hE] at hEq
  exact ⟨by omega, ⟨(componentEdges G a).card + 2 - (componentVerts G a).card, by omega⟩⟩

private lemma exists_suffix_of_mem_prevCrucialVerts {prev : List (GameRound n)} {v : Fin n}
    (hv : v ∈ prevCrucialVerts prev) :
    ∃ (rnd₀ : GameRound n) (pref : List (GameRound n))
      (e₀ : (completeGraph (Fin n)).edgeSet) (p q : Fin n),
      (rnd₀ :: pref) <:+ prev ∧ e₀ ∈ rnd₀.offer ∧ e₀.1 = s(p, q) ∧
        IsCrucialEdge (clientGraph (claimed pref)) (goodState pref) e₀ ∧
        v ∈ componentVerts (clientGraph (claimed pref)) p := by
  induction prev with
  | nil => simp at hv
  | cons rnd tail ih =>
    rw [prevCrucialVerts_cons, Finset.mem_union] at hv
    rcases hv with hnow | hprev
    · obtain ⟨e₀, he₀, hCru₀, u, hu, hvu⟩ := (mem_roundCrucialVerts_iff _ _ _ _).mp hnow
      obtain ⟨q, hsq⟩ := Sym2.mem_iff_exists.mp hu
      exact ⟨rnd, tail, e₀, u, q, List.suffix_refl _, he₀, hsq, hCru₀,
        (mem_componentVerts_iff _ _ _).mpr hvu.symm⟩
    · obtain ⟨rnd₀, pref, e₀, p, q, hSuf, he₀, hsq, hCru₀, hv₀⟩ := ih hprev
      exact ⟨rnd₀, pref, e₀, p, q, hSuf.trans (List.suffix_cons rnd tail), he₀, hsq, hCru₀, hv₀⟩

private noncomputable def earlierCrucialFamily (prev : List (GameRound n)) (a : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun D : Finset (Fin n) ↦
    D ⊆ componentVerts (clientGraph (claimed prev)) a ∧
      ∃ (rnd₀ : GameRound n) (pref : List (GameRound n))
        (e₀ : (completeGraph (Fin n)).edgeSet) (p q : Fin n),
        (rnd₀ :: pref) <:+ prev ∧ e₀ ∈ rnd₀.offer ∧ e₀.1 = s(p, q) ∧
          IsCrucialEdge (clientGraph (claimed pref)) (goodState pref) e₀ ∧
          D = componentVerts (clientGraph (claimed pref)) p

private lemma mem_earlierCrucialFamily_iff (prev : List (GameRound n)) (a : Fin n)
    (D : Finset (Fin n)) :
    D ∈ earlierCrucialFamily prev a ↔
      D ⊆ componentVerts (clientGraph (claimed prev)) a ∧
        ∃ (rnd₀ : GameRound n) (pref : List (GameRound n))
          (e₀ : (completeGraph (Fin n)).edgeSet) (p q : Fin n),
          (rnd₀ :: pref) <:+ prev ∧ e₀ ∈ rnd₀.offer ∧ e₀.1 = s(p, q) ∧
            IsCrucialEdge (clientGraph (claimed pref)) (goodState pref) e₀ ∧
            D = componentVerts (clientGraph (claimed pref)) p := by
  classical
  simp [earlierCrucialFamily]

private noncomputable def maximalCrucialFamily (prev : List (GameRound n)) (a : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact (earlierCrucialFamily prev a).filter fun D ↦
    ∀ D' ∈ earlierCrucialFamily prev a, D ⊆ D' → D' = D

private lemma mem_maximalCrucialFamily_iff (prev : List (GameRound n)) (a : Fin n)
    (D : Finset (Fin n)) :
    D ∈ maximalCrucialFamily prev a ↔
      D ∈ earlierCrucialFamily prev a ∧ ∀ D' ∈ earlierCrucialFamily prev a, D ⊆ D' → D' = D := by
  classical
  simp [maximalCrucialFamily]

private lemma subset_biUnion_maximalCrucialFamily (prev : List (GameRound n)) (a : Fin n) :
    componentVerts (clientGraph (claimed prev)) a ∩ prevCrucialVerts prev ⊆
      (maximalCrucialFamily prev a).biUnion id := by
  classical
  intro v hv; rw [Finset.mem_inter] at hv
  obtain ⟨rnd₀, pref, e₀, p, q, hSuf, he₀, hsq, hCru₀, hv₀⟩ :=
    exists_suffix_of_mem_prevCrucialVerts hv.2
  let D₀ := componentVerts (clientGraph (claimed pref)) p
  have hle := clientGraph_le_of_suffix ((List.suffix_cons rnd₀ pref).trans hSuf)
  have hD₀_sub : D₀ ⊆ componentVerts (clientGraph (claimed prev)) a := fun w hw ↦ by
    rw [mem_componentVerts_iff] at hv₀ hw ⊢
    exact ((mem_componentVerts_iff _ _ _).mp hv.1).trans ((hv₀.symm.trans hw).mono hle)
  have hD₀_mem : D₀ ∈ earlierCrucialFamily prev a := (mem_earlierCrucialFamily_iff prev a D₀).mpr
    ⟨hD₀_sub, rnd₀, pref, e₀, p, q, hSuf, he₀, hsq, hCru₀, rfl⟩
  let supFam := (earlierCrucialFamily prev a).filter fun D ↦ D₀ ⊆ D
  obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image supFam Finset.card
    ⟨D₀, Finset.mem_filter.mpr ⟨hD₀_mem, Finset.Subset.rfl⟩⟩
  rw [Finset.mem_filter] at hD_mem
  have hD_fin : D ∈ maximalCrucialFamily prev a :=
    (mem_maximalCrucialFamily_iff prev a D).mpr ⟨hD_mem.1, fun D' hD' hDD' ↦
      (Finset.eq_of_subset_of_card_le hDD'
        (hD_max D' (Finset.mem_filter.mpr ⟨hD', hD_mem.2.trans hDD'⟩))).symm⟩
  exact Finset.mem_biUnion.mpr ⟨D, hD_fin, hD_mem.2 hv₀⟩

/-- **Claim 3.8**: the maximal earlier crucial component vertex sets in
`maximalCrucialFamily prev a` are pairwise disjoint. -/
private lemma pairwiseDisjoint_maximalCrucialFamily (prev : List (GameRound n)) (a : Fin n) :
    ((maximalCrucialFamily prev a : Set (Finset (Fin n)))).PairwiseDisjoint id := by
  intro D₁ hD₁ D₂ hD₂ hne
  rw [Finset.mem_coe, mem_maximalCrucialFamily_iff] at hD₁ hD₂
  rw [mem_earlierCrucialFamily_iff] at hD₁ hD₂
  obtain ⟨⟨hSub₁, r₁, p₁, e₁, u₁, v₁, hSuf₁, ho₁, hs₁, hc₁, rfl⟩, hMax₁⟩ := hD₁
  obtain ⟨⟨hSub₂, r₂, p₂, e₂, u₂, v₂, hSuf₂, ho₂, hs₂, hc₂, rfl⟩, hMax₂⟩ := hD₂
  dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
  rw [mem_componentVerts_iff] at hw₁ hw₂
  rcases suffix_trichotomy hSuf₁ hSuf₂ with hEq | h12 | h21
  · have hp : p₁ = p₂ := List.cons.inj hEq |>.2; subst hp
    exact hne (componentVerts_eq_of_reachable (hw₁.trans hw₂.symm))
  · have hsub : componentVerts (clientGraph (claimed p₁)) u₁ ⊆
        componentVerts (clientGraph (claimed p₂)) u₂ := fun z hz ↦ by
      rw [mem_componentVerts_iff] at hz ⊢
      exact hw₂.trans ((hw₁.symm.trans hz).mono
        (clientGraph_le_of_suffix ((List.suffix_cons r₁ p₁).trans h12)))
    exact hne (hMax₁ _ ((mem_earlierCrucialFamily_iff prev a _).mpr
      ⟨hSub₂, r₂, p₂, e₂, u₂, v₂, hSuf₂, ho₂, hs₂, hc₂, rfl⟩) hsub).symm
  · have hsub : componentVerts (clientGraph (claimed p₂)) u₂ ⊆
        componentVerts (clientGraph (claimed p₁)) u₁ := fun z hz ↦ by
      rw [mem_componentVerts_iff] at hz ⊢
      exact hw₁.trans ((hw₂.symm.trans hz).mono
        (clientGraph_le_of_suffix ((List.suffix_cons r₂ p₂).trans h21)))
    exact hne (hMax₂ _ ((mem_earlierCrucialFamily_iff prev a _).mpr
      ⟨hSub₁, r₁, p₁, e₁, u₁, v₁, hSuf₁, ho₁, hs₁, hc₁, rfl⟩) hsub)

private lemma crucial_witness_props {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) (he : e.1 = s(a, b))
    (he_not_disc : e ∉ discarded prev) {D : Finset (Fin n)}
    (hD_sub : D ⊆ componentVerts (clientGraph (claimed prev)) a)
    {rnd₀ : GameRound n} {pref : List (GameRound n)}
    {e₀ : (completeGraph (Fin n)).edgeSet} {p q : Fin n}
    (hSuf : (rnd₀ :: pref) <:+ prev) (he₀_off : e₀ ∈ rnd₀.offer) (he₀_eq : e₀.1 = s(p, q))
    (hCru₀ : IsCrucialEdge (clientGraph (claimed pref)) (goodState pref) e₀)
    (hD_eq : D = componentVerts (clientGraph (claimed pref)) p) :
    ∃ r : Fin n, e₀ ≠ e ∧ ¬(addEdge (clientGraph (claimed prev)) e.1).Adj p q ∧
      p ∈ D ∧ q ∈ D ∧ r ∈ D ∧ p ≠ q ∧ r ≠ p ∧ r ≠ q ∧
      (addEdge (clientGraph (claimed prev)) e.1).Adj p r ∧
      (addEdge (clientGraph (claimed prev)) e.1).Adj q r ∧
      crucialMissingVertices (clientGraph (claimed pref)) p = {p, q, r} ∧
      (∀ w ∈ D, w ∉ ({p, q, r} : Finset (Fin n)) →
        ∃ t : Finset (Fin n), (clientGraph (claimed pref)).IsNClique 3 t ∧ w ∈ t) := by
  classical
  have hTrack := isGoodComponentTracking_goodState hValid
  have ha_not := (reachable_of_isCrucialEdge hTrack hCru he).2.1
  have hValid_pref := (isValidPlayLog_cons rnd₀ pref).mp (isValidPlayLog_of_suffix hSuf hValid) |>.1
  have hTrack₀ := isGoodComponentTracking_goodState hValid_pref
  have hpq_reach := (reachable_of_isCrucialEdge hTrack₀ hCru₀ he₀_eq).1
  have hp_mem : p ∈ D := hD_eq ▸ mem_componentVerts_self _ p
  have hpq_ne : p ≠ q := by
    have hnd := (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet e₀.2
    rwa [he₀_eq, Sym2.mk_isDiag_iff] at hnd
  have he₀_ne_choice : e₀ ≠ rnd₀.choice := fun hEq ↦ by
    have hdecl₀ := ((isCrucialEdge_iff _ _ _).mp hCru₀).2
    have hstep := stepGoodComponentState_of_isDeclaredGoodEdge
      (clientGraph (claimed pref)) (goodState pref) e₀.1 hdecl₀
    have hp_good_cons : p ∈ (goodState (rnd₀ :: pref)).goodVerts := by
      rw [goodState_cons, ← hEq, hstep, Finset.mem_union]
      refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [he₀_eq, addEdgeComponent_mk]
    exact ha_not (hTrack.goodVerts_closed (goodVerts_subset_of_suffix hSuf hp_good_cons)
      ((mem_componentVerts_iff _ _ _).mp (hD_sub hp_mem)).symm)
  have he₀_disc : e₀ ∈ discarded prev := discarded_subset_of_suffix hSuf (by
    rw [discarded_cons, Finset.mem_union]
    exact Or.inl (Finset.mem_erase.mpr ⟨he₀_ne_choice, he₀_off⟩))
  have he₀_not_cl : e₀ ∉ claimed prev :=
    Finset.disjoint_right.mp (disjoint_claimed_discarded hValid) he₀_disc
  have he₀_ne_e : e₀ ≠ e := fun hEq ↦ he_not_disc (hEq ▸ he₀_disc)
  have hnot_adj' : ¬(addEdge (clientGraph (claimed prev)) e.1).Adj p q := by
    rw [addEdge_adj]; rintro (hadj | ⟨_, hpe⟩)
    · obtain ⟨e', he', heq⟩ := (clientGraph_adj (claimed prev) p q).mp hadj
      exact he₀_not_cl ((Subtype.ext (heq.trans he₀_eq.symm) : e' = e₀) ▸ he')
    · exact he₀_ne_e (Subtype.ext (he₀_eq.trans hpe))
  obtain ⟨r, hr_comp, hrp, hrq, hadj_pr, hadj_qr, hmiss, hother⟩ :=
    exists_unique_missing_triangle_of_isCrucialEdge hTrack₀ hCru₀ he₀_eq
  have hle' : clientGraph (claimed pref) ≤ addEdge (clientGraph (claimed prev)) e.1 :=
    (clientGraph_le_of_suffix ((List.suffix_cons rnd₀ pref).trans hSuf)).trans (le_addEdge _ _)
  exact ⟨r, he₀_ne_e, hnot_adj', hp_mem, hD_eq ▸ (mem_componentVerts_iff _ _ _).mpr hpq_reach,
    hD_eq ▸ hr_comp, hpq_ne, hrp, hrq, hle' hadj_pr, hle' hadj_qr, hmiss,
    fun w hw hw_not ↦ hother w (hD_eq ▸ hw) hw_not⟩

private lemma three_dvd_card_of_mem_earlierCrucialFamily {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {a : Fin n} {D : Finset (Fin n)}
    (hD : D ∈ earlierCrucialFamily prev a) : 3 ∣ D.card := by
  classical
  obtain ⟨_, rnd₀, pref, e₀, p, q, hSuf, _, he₀_eq, hCru₀, rfl⟩ :=
    (mem_earlierCrucialFamily_iff prev a D).mp hD
  have hValid_pref := (isValidPlayLog_cons rnd₀ pref).mp (isValidPlayLog_of_suffix hSuf hValid) |>.1
  let _ : Fintype (clientGraph (claimed pref)).edgeSet := Fintype.ofFinite _
  exact (card_componentEdges_of_isCrucialEdge (isGoodComponentTracking_goodState hValid_pref)
    hCru₀ he₀_eq).2

/-- **Claim 3.9**: if the maximal earlier crucial components cover `C`, there must be at
least `2` of them (`2 ≤ (maximalCrucialFamily prev a).card`). -/
private lemma two_le_card_maximalCrucialFamily {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) (he : e.1 = s(a, b))
    (he_not_disc : e ∉ discarded prev)
    (hcov : componentVerts (clientGraph (claimed prev)) a ⊆
      (maximalCrucialFamily prev a).biUnion id) :
    2 ≤ (maximalCrucialFamily prev a).card := by
  classical
  have hTrack := isGoodComponentTracking_goodState hValid
  by_contra hlt
  obtain ⟨D₁, hD₁_mem, _⟩ := Finset.mem_biUnion.mp (hcov (mem_componentVerts_self _ a))
  have hcard1 : (maximalCrucialFamily prev a).card = 1 :=
    by have := Finset.card_pos.mpr ⟨D₁, hD₁_mem⟩; omega
  obtain ⟨D, hD_eq⟩ := Finset.card_eq_one.mp hcard1
  have hD_mem := (mem_maximalCrucialFamily_iff prev a D).mp
    (hD_eq ▸ Finset.mem_singleton_self D) |>.1
  have hD_sub := ((mem_earlierCrucialFamily_iff prev a D).mp hD_mem).1
  have hDC : D = componentVerts (clientGraph (claimed prev)) a := by
    refine Finset.Subset.antisymm hD_sub fun v hv ↦ ?_
    obtain ⟨D', hD', hvD'⟩ := Finset.mem_biUnion.mp (hcov hv)
    rw [hD_eq, Finset.mem_singleton] at hD'; exact hD' ▸ hvD'
  obtain ⟨_, rnd₁, pref₁, e₁, p₁, q₁, hSuf₁, he₁_off, he₁_eq, hCru₁, hD₁_eq⟩ :=
    (mem_earlierCrucialFamily_iff prev a D).mp hD_mem
  obtain ⟨_, he₁_ne_e, _⟩ :=
    crucial_witness_props hValid hCru he he_not_disc hD_sub hSuf₁ he₁_off he₁_eq hCru₁ hD₁_eq
  let G := clientGraph (claimed prev); let st := goodState prev
  let G₁ := clientGraph (claimed pref₁); let st₁ := goodState pref₁
  let _ : Fintype G.edgeSet := Fintype.ofFinite _; let _ : Fintype G₁.edgeSet := Fintype.ofFinite _
  have hValid₁ := (isValidPlayLog_cons rnd₁ pref₁).mp (isValidPlayLog_of_suffix hSuf₁ hValid) |>.1
  have hTrack₁ := isGoodComponentTracking_goodState hValid₁
  have hEqC : 3 * (componentEdges G a).card + 6 = 4 * (componentVerts G a).card :=
    (card_componentEdges_of_isCrucialEdge hTrack hCru he).1
  have hEqD : 3 * (componentEdges G₁ p₁).card + 6 = 4 * (componentVerts G₁ p₁).card :=
    (card_componentEdges_of_isCrucialEdge hTrack₁ hCru₁ he₁_eq).1
  change D = componentVerts G₁ p₁ at hD₁_eq
  have hSuf_pref₁ : pref₁ <:+ prev := (List.suffix_cons rnd₁ pref₁).trans hSuf₁
  have hle : G₁ ≤ G := clientGraph_le_of_suffix hSuf_pref₁
  have hReach_p₁a : G₁.Reachable p₁ a :=
    (mem_componentVerts_iff G₁ p₁ a).mp (by rw [← hD₁_eq, hDC]; exact mem_componentVerts_self G a)
  have hReach_ab : G.Reachable a b := (reachable_of_isCrucialEdge hTrack hCru he).1
  have hReach_ab₁ : G₁.Reachable a b := hReach_p₁a.symm.trans ((mem_componentVerts_iff G₁ p₁ b).mp
    (by rw [← hD₁_eq, hDC, mem_componentVerts_iff]; exact hReach_ab))
  have hEdge_eq : componentEdges G₁ a = componentEdges G a := by
    have hcardV : (componentVerts G₁ p₁).card = (componentVerts G a).card := by
      dsimp only [G, G₁] at *; rw [← hD₁_eq, hDC]
    have hcardE : (componentEdges G₁ p₁).card = (componentEdges G a).card := by omega
    exact Finset.eq_of_subset_of_card_le (componentEdges_mono hle a)
      (by rw [componentEdges_eq_of_reachable G₁ hReach_p₁a.symm]; exact hcardE.ge)
  have hAdj_eq : ∀ x ∈ componentVerts G a, ∀ y ∈ componentVerts G a, G₁.Adj x y ↔ G.Adj x y := by
    intro x hx y _
    have hx₁ : x ∈ componentVerts G₁ a := by
      rw [componentVerts_eq_of_reachable hReach_p₁a.symm, ← hD₁_eq, hDC]; exact hx
    have h1 := mem_componentEdges_mk_iff G₁ a x y; have h2 := mem_componentEdges_mk_iff G a x y
    rw [hEdge_eq] at h1; simp only [hx₁, hx, and_true] at h1 h2; exact h1.symm.trans h2
  have hsupp_eq : ((addEdge G₁ e.1).connectedComponentMk a).supp =
      ((addEdge G e.1).connectedComponentMk a).supp := by
    rw [← coe_componentVerts_eq_supp, ← coe_componentVerts_eq_supp, he,
      componentVerts_addEdge_of_reachable hReach_ab₁, componentVerts_addEdge_of_reachable hReach_ab,
      componentVerts_eq_of_reachable hReach_p₁a.symm, ← hD₁_eq, hDC]
  have hiso := connectedComponentIsoOfEq hsupp_eq fun x hx y hy ↦ by
    rw [hsupp_eq, ← coe_componentVerts_eq_supp, he, componentVerts_addEdge_of_reachable hReach_ab]
      at hx hy
    rw [addEdge_adj, addEdge_adj, hAdj_eq x hx y hy]
  have hcomp₁ : addEdgeComponent G₁ e.1 = (addEdge G₁ e.1).connectedComponentMk a :=
    (connectedComponentMk_addEdge_eq_addEdgeComponent G₁ (he ▸ Sym2.mem_mk_left a b)).symm
  have hcomp : addEdgeComponent G e.1 = (addEdge G e.1).connectedComponentMk a :=
    (connectedComponentMk_addEdge_eq_addEdgeComponent G (he ▸ Sym2.mem_mk_left a b)).symm
  have hdecl := (isDeclaredGoodEdge_iff G st.goodVerts e.1).mp
    ((isCrucialEdge_iff G st e).mp hCru).2
  have hE_eq : (addEdgeComponent G₁ e.1).toSimpleGraph.edgeSet.ncard =
      (addEdgeComponent G e.1).toSimpleGraph.edgeSet.ncard := by
    let _ : Fintype ((addEdge G₁ e.1).connectedComponentMk a).toSimpleGraph.edgeSet :=
      Fintype.ofFinite _
    let _ : Fintype ((addEdge G e.1).connectedComponentMk a).toSimpleGraph.edgeSet :=
      Fintype.ofFinite _
    rw [hcomp₁, hcomp, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
    exact hiso.card_edgeFinset_eq
  have hV_eq : (addEdgeComponent G₁ e.1).supp.ncard = (addEdgeComponent G e.1).supp.ncard := by
    rw [hcomp₁, hcomp, ((addEdge G₁ e.1).connectedComponentMk a).ncard_supp,
      Nat.card_congr hiso.toEquiv, ← ((addEdge G e.1).connectedComponentMk a).ncard_supp]
  have hCru₁_e : IsCrucialEdge G₁ st₁ e := by
    rw [isCrucialEdge_iff, isDeclaredGoodEdge_iff]
    refine ⟨fun hm ↦ ((isCrucialEdge_iff G st e).mp hCru).1 (SimpleGraph.edgeSet_mono hle hm),
      fun v hv hgv ↦ hdecl.1 v hv (goodVerts_subset_of_suffix hSuf_pref₁ hgv), ?_, ?_⟩
    · rw [hcomp₁]; exact (Iso.hasTriangleFactor_iff hiso).mpr (hcomp ▸ hdecl.2.1)
    · rw [hE_eq, hV_eq]; exact hdecl.2.2
  exact he₁_ne_e (eq_of_isCrucialEdge_reachable hTrack₁ hCru₁ hCru₁_e
    (he₁_eq ▸ Sym2.mem_mk_left p₁ q₁) (he ▸ Sym2.mem_mk_left a b) hReach_p₁a)

private noncomputable def adjBlocks (prev : List (GameRound n)) (a : Fin n)
    (e : (completeGraph (Fin n)).edgeSet) (v : Fin n) (D₀ : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (maximalCrucialFamily prev a).filter fun D' ↦
    D' ≠ D₀ ∧ ∃ w ∈ D', (addEdge (clientGraph (claimed prev)) e.1).Adj v w

private lemma mem_adjBlocks_iff (prev : List (GameRound n)) (a : Fin n)
    (e : (completeGraph (Fin n)).edgeSet) (v : Fin n) (D₀ D' : Finset (Fin n)) :
    D' ∈ adjBlocks prev a e v D₀ ↔ D' ∈ maximalCrucialFamily prev a ∧ D' ≠ D₀ ∧
      ∃ w ∈ D', (addEdge (clientGraph (claimed prev)) e.1).Adj v w := by
  classical
  simp [adjBlocks]

private lemma adjBlocks_nonempty_of_witness {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) (he : e.1 = s(a, b))
    (he_not_disc : e ∉ discarded prev)
    (hcov : componentVerts (clientGraph (claimed prev)) a ⊆
      (maximalCrucialFamily prev a).biUnion id)
    {D₀ : Finset (Fin n)} (hD₀_max : D₀ ∈ maximalCrucialFamily prev a)
    {rnd₀ : GameRound n} {pref : List (GameRound n)}
    {e₀ : (completeGraph (Fin n)).edgeSet} {p q : Fin n}
    (hSuf : (rnd₀ :: pref) <:+ prev) (he₀_off : e₀ ∈ rnd₀.offer) (he₀_eq : e₀.1 = s(p, q))
    (hCru₀ : IsCrucialEdge (clientGraph (claimed pref)) (goodState pref) e₀)
    (hD₀_eq : D₀ = componentVerts (clientGraph (claimed pref)) p) :
    (adjBlocks prev a e p D₀).Nonempty := by
  classical
  have hD₀_sub := ((mem_earlierCrucialFamily_iff prev a D₀).mp
    ((mem_maximalCrucialFamily_iff prev a D₀).mp hD₀_max).1).1
  obtain ⟨r, _, hnot_adj', hp_D₀, _, _, _, _, _, _, _, hmiss, hother⟩ :=
    crucial_witness_props hValid hCru he he_not_disc hD₀_sub hSuf he₀_off he₀_eq hCru₀ hD₀_eq
  let G := clientGraph (claimed prev); let G' := addEdge G e.1
  have hab_reach :=
    (reachable_of_isCrucialEdge (isGoodComponentTracking_goodState hValid) hCru he).1
  obtain ⟨t, ⟨ht_cl, hp_t⟩, _⟩ :=
    existsUnique_threeClique_addEdge_of_mem_componentVerts hCru he (hD₀_sub hp_D₀)
  obtain ⟨v₁, v₂, hv₁₂, hter⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hp_t, ht_cl.card_eq])
  have hv₁_t : v₁ ∈ t := Finset.mem_of_mem_erase (hter ▸ Finset.mem_insert_self _ _)
  have hv₂_t : v₂ ∈ t := Finset.mem_of_mem_erase
    (hter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hadj₁ : G'.Adj p v₁ := ht_cl.isClique hp_t hv₁_t
    (Finset.mem_erase.mp (hter ▸ Finset.mem_insert_self _ _)).1.symm
  have hadj₂ : G'.Adj p v₂ := ht_cl.isClique hp_t hv₂_t
    (Finset.mem_erase.mp (hter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1.symm
  have hD₀_only_r : ∀ v ∈ t, v ∈ D₀ → G'.Adj p v → v = r := fun v hv_t hv_D₀ hadj_pv ↦ by
    have hv_pqr : v ∈ ({p, q, r} : Finset (Fin n)) := by
      by_contra hv_not
      obtain ⟨tw, htw_cl, hvw⟩ := hother v hv_D₀ hv_not
      have hle' := (clientGraph_le_of_suffix ((List.suffix_cons rnd₀ pref).trans hSuf)).trans
        (le_addEdge G e.1)
      obtain ⟨_, _, htv_uniq⟩ :=
        existsUnique_threeClique_addEdge_of_mem_componentVerts hCru he (hD₀_sub hv_D₀)
      have hp_tw : p ∈ tw :=
        ((htv_uniq t ⟨ht_cl, hv_t⟩).trans (htv_uniq tw ⟨htw_cl.mono hle', hvw⟩).symm) ▸ hp_t
      exact (mem_crucialMissingVertices_iff _ _ _).mp
        (hmiss ▸ Finset.mem_insert_self p _) |>.2 tw htw_cl hp_tw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_pqr
    rcases hv_pqr with rfl | rfl | rfl
    exacts [absurd rfl hadj_pv.ne, absurd hadj_pv hnot_adj', rfl]
  have hex_out : ∃ w, w ∉ D₀ ∧ G'.Adj p w := by
    by_cases hv₁ : v₁ ∈ D₀
    · by_cases hv₂ : v₂ ∈ D₀
      · exact absurd ((hD₀_only_r v₁ hv₁_t hv₁ hadj₁).trans
          (hD₀_only_r v₂ hv₂_t hv₂ hadj₂).symm) hv₁₂
      · exact ⟨v₂, hv₂, hadj₂⟩
    · exact ⟨v₁, hv₁, hadj₁⟩
  obtain ⟨w, hw_not_D₀, hadj_pw⟩ := hex_out
  have hw_C : w ∈ componentVerts G a := by
    have hp_C' : p ∈ componentVerts G' a := by
      dsimp only [G']; rw [he, componentVerts_addEdge_of_reachable hab_reach]; exact hD₀_sub hp_D₀
    rw [← componentVerts_addEdge_of_reachable hab_reach, ← he, mem_componentVerts_iff]
    exact ((mem_componentVerts_iff G' a p).mp hp_C').trans hadj_pw.reachable
  obtain ⟨D', hD'_max, hw_D'⟩ := Finset.mem_biUnion.mp (hcov hw_C)
  exact ⟨D', (mem_adjBlocks_iff prev a e p D₀ D').mpr
    ⟨hD'_max, fun hEq ↦ hw_not_D₀ (hEq ▸ hw_D'), w, hw_D', hadj_pw⟩⟩

private lemma adjBlocks_disjoint {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) (he : e.1 = s(a, b))
    (he_not_disc : e ∉ discarded prev)
    {D₀ : Finset (Fin n)} (hD₀_max : D₀ ∈ maximalCrucialFamily prev a)
    {rnd₀ : GameRound n} {pref : List (GameRound n)}
    {e₀ : (completeGraph (Fin n)).edgeSet} {p q : Fin n}
    (hSuf : (rnd₀ :: pref) <:+ prev) (he₀_off : e₀ ∈ rnd₀.offer) (he₀_eq : e₀.1 = s(p, q))
    (hCru₀ : IsCrucialEdge (clientGraph (claimed pref)) (goodState pref) e₀)
    (hD₀_eq : D₀ = componentVerts (clientGraph (claimed pref)) p) :
    Disjoint (adjBlocks prev a e p D₀) (adjBlocks prev a e q D₀) := by
  classical
  have hD₀_sub := ((mem_earlierCrucialFamily_iff prev a D₀).mp
    ((mem_maximalCrucialFamily_iff prev a D₀).mp hD₀_max).1).1
  obtain ⟨r, _, _, hp_D₀, _, hr_D₀, hpq_ne, hrp, hrq, hadj_pr, hadj_qr, _, _⟩ :=
    crucial_witness_props hValid hCru he he_not_disc hD₀_sub hSuf he₀_off he₀_eq hCru₀ hD₀_eq
  let G' := addEdge (clientGraph (claimed prev)) e.1
  change G'.Adj p r at hadj_pr; change G'.Adj q r at hadj_qr
  rw [Finset.disjoint_left]; intro D' hDp hDq
  obtain ⟨hD'_max, hne_D', w₁, hw₁_D', hpw₁⟩ := (mem_adjBlocks_iff prev a e p D₀ D').mp hDp
  obtain ⟨_, _, w₂, hw₂_D', hqw₂⟩ := (mem_adjBlocks_iff prev a e q D₀ D').mp hDq
  change G'.Adj p w₁ at hpw₁; change G'.Adj q w₂ at hqw₂
  obtain ⟨_, rnd', pref', _, p', _, hSuf', _, _, _, hD'_eq⟩ :=
    (mem_earlierCrucialFamily_iff prev a D').mp
      ((mem_maximalCrucialFamily_iff prev a D').mp hD'_max).1
  have hle' : clientGraph (claimed pref') ≤ G' :=
    (clientGraph_le_of_suffix ((List.suffix_cons rnd' pref').trans hSuf')).trans (le_addEdge _ _)
  obtain ⟨P, hP_path, hP_supp⟩ :=
    exists_isPath_subset_componentVerts hle' (hD'_eq ▸ hw₁_D') (hD'_eq ▸ hw₂_D')
  have hP_D' : ∀ z ∈ P.support, z ∈ D' := fun z hz ↦ hD'_eq ▸ hP_supp z hz
  have hDisj := pairwiseDisjoint_maximalCrucialFamily prev a hD₀_max hD'_max hne_D'.symm
  let q_end : G'.Walk w₂ p :=
    Walk.cons hqw₂.symm (Walk.cons hadj_qr (Walk.cons hadj_pr.symm Walk.nil))
  let tailWalk : G'.Walk w₁ p := P.append q_end
  have htail_path : tailWalk.IsPath := by
    rw [Walk.isPath_def, show tailWalk.support = P.support ++ [q, r, p] by
        simp [tailWalk, q_end, Walk.support_append], List.nodup_append]
    refine ⟨hP_path.support_nodup, ?_, fun z hz_P z' hz_end hEq ↦ ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_self, and_true]
      exact ⟨⟨hrq.symm, hpq_ne.symm⟩, hrp⟩
    · subst hEq
      have hz_D₀ : z ∈ D₀ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_end
        rcases hz_end with rfl | rfl | rfl <;> assumption
      exact Finset.disjoint_left.mp hDisj hz_D₀ (hP_D' z hz_P)
  have hnot_edge : s(p, w₁) ∉ tailWalk.edges := by
    rw [show tailWalk.edges = P.edges ++ [s(w₂, q), s(q, r), s(r, p)] by simp [tailWalk, q_end],
      List.mem_append]
    rintro (hP_e | hq_e)
    · exact Finset.disjoint_left.mp hDisj hp_D₀ (hP_D' p (P.fst_mem_support_of_mem_edges hP_e))
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hq_e
      rcases hq_e with (⟨hpw, _⟩ | ⟨hpq, _⟩) | (⟨hpq, _⟩ | ⟨hpr, _⟩) | (⟨hpr, _⟩ | ⟨_, hw₁r⟩)
      exacts [Finset.disjoint_left.mp hDisj hp_D₀ (hpw ▸ hw₂_D'), hpq_ne hpq, hpq_ne hpq,
        hrp hpr.symm, hrp hpr.symm, Finset.disjoint_left.mp hDisj hr_D₀ (hw₁r ▸ hw₁_D')]
  let W : G'.Walk p p := Walk.cons hpw₁ tailWalk
  have hW_len : 4 ≤ W.length := by
    have hq_len : q_end.length = 3 := rfl
    simp only [W, tailWalk, Walk.length_cons, Walk.length_append, hq_len]; omega
  exact not_four_le_isCycle_of_isCrucialEdge hCru he (hD₀_sub hp_D₀)
    ((Walk.cons_isCycle_iff tailWalk hpw₁).mpr ⟨htail_path, hnot_edge⟩) hW_len

private noncomputable def interBlockEdges (prev : List (GameRound n)) (a : Fin n)
    (e : (completeGraph (Fin n)).edgeSet) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun f ↦
    f ∈ (addEdge (clientGraph (claimed prev)) e.1).edgeSet ∧
      ∃ D₁ ∈ maximalCrucialFamily prev a, ∃ D₂ ∈ maximalCrucialFamily prev a,
        D₁ ≠ D₂ ∧ ∃ u ∈ D₁, ∃ v ∈ D₂, f = s(u, v)

private lemma mem_interBlockEdges_iff (prev : List (GameRound n)) (a : Fin n)
    (e : (completeGraph (Fin n)).edgeSet) (f : Sym2 (Fin n)) :
    f ∈ interBlockEdges prev a e ↔
      f ∈ (addEdge (clientGraph (claimed prev)) e.1).edgeSet ∧
        ∃ D₁ ∈ maximalCrucialFamily prev a, ∃ D₂ ∈ maximalCrucialFamily prev a,
          D₁ ≠ D₂ ∧ ∃ u ∈ D₁, ∃ v ∈ D₂, f = s(u, v) := by
  classical
  simp [interBlockEdges]

/-- **Claim 3.11**: every vertex of the auxiliary graph `I` on `maximalCrucialFamily`
has degree at least `2`. -/
private lemma two_le_degree_interBlockGraph {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) (he : e.1 = s(a, b))
    (he_not_disc : e ∉ discarded prev)
    (hcov : componentVerts (clientGraph (claimed prev)) a ⊆
      (maximalCrucialFamily prev a).biUnion id)
    {I : SimpleGraph (maximalCrucialFamily prev a)} [DecidableRel I.Adj]
    (hI_adj : ∀ D₁ D₂ : maximalCrucialFamily prev a, I.Adj D₁ D₂ ↔
      D₁ ≠ D₂ ∧ ∃ u ∈ D₁.1, ∃ v ∈ D₂.1, s(u, v) ∈ pruneEdges (interBlockEdges prev a e))
    (D : maximalCrucialFamily prev a) : 2 ≤ I.degree D := by
  classical
  let 𝒟 := maximalCrucialFamily prev a; let S₀ := interBlockEdges prev a e
  obtain ⟨_, rnd₀, pref, e₀, p, q, hSuf, he₀_off, he₀_eq, hCru₀, hD_eq⟩ :=
    (mem_earlierCrucialFamily_iff prev a D.1).mp
      ((mem_maximalCrucialFamily_iff prev a D.1).mp D.2).1
  have hValid_pref := (isValidPlayLog_cons rnd₀ pref).mp (isValidPlayLog_of_suffix hSuf hValid) |>.1
  have hpq_reach :=
    (reachable_of_isCrucialEdge (isGoodComponentTracking_goodState hValid_pref) hCru₀ he₀_eq).1
  have hStep : ∀ {v : Fin n}, v ∈ D.1 → (adjBlocks prev a e v D.1).Nonempty →
      ∃ N : 𝒟, I.Adj D N ∧ N.1 ∈ adjBlocks prev a e v D.1 := by
    intro v hv_D ⟨D₁, hD₁_mem⟩
    obtain ⟨hD₁_max, hD₁_ne, w₁, hw₁_D₁, hadj_vw₁⟩ :=
      (mem_adjBlocks_iff prev a e v D.1 D₁).mp hD₁_mem
    have hs_mem : s(v, w₁) ∈ S₀ := (mem_interBlockEdges_iff prev a e _).mpr
      ⟨hadj_vw₁, D.1, D.2, D₁, hD₁_max, hD₁_ne.symm, v, hv_D, w₁, hw₁_D₁, rfl⟩
    obtain ⟨f, hf_mem⟩ := pruneEdges_nonempty_incident S₀
      ⟨s(v, w₁), Finset.mem_filter.mpr ⟨hs_mem, Sym2.mem_mk_left v w₁⟩⟩
    rcases Finset.mem_filter.mp hf_mem with ⟨hf_S, hv_f⟩
    obtain ⟨hf_edge, A₁, hA₁_max, B₁, hB₁_max, hAB_ne, u₁, hu₁_A₁, v₁, hv₁_B₁, rfl⟩ :=
      (mem_interBlockEdges_iff prev a e _).mp (pruneEdges_subset S₀ hf_S)
    rcases Sym2.mem_iff.mp hv_f with rfl | rfl
    · have hAD : A₁ = D.1 := by_contra fun hne ↦ Finset.disjoint_left.mp
        (pairwiseDisjoint_maximalCrucialFamily prev a hA₁_max D.2 hne) hu₁_A₁ hv_D
      subst hAD
      exact ⟨⟨B₁, hB₁_max⟩, (hI_adj D ⟨B₁, hB₁_max⟩).mpr
        ⟨fun h ↦ hAB_ne (congrArg Subtype.val h), v, hv_D, v₁, hv₁_B₁, hf_S⟩,
        (mem_adjBlocks_iff prev a e v D.1 B₁).mpr ⟨hB₁_max, hAB_ne.symm, v₁, hv₁_B₁, hf_edge⟩⟩
    · have hBD : B₁ = D.1 := by_contra fun hne ↦ Finset.disjoint_left.mp
        (pairwiseDisjoint_maximalCrucialFamily prev a hB₁_max D.2 hne) hv₁_B₁ hv_D
      subst hBD
      exact ⟨⟨A₁, hA₁_max⟩, (hI_adj D ⟨A₁, hA₁_max⟩).mpr
        ⟨fun h ↦ hAB_ne (congrArg Subtype.val h).symm, v, hv_D, u₁, hu₁_A₁,
          Sym2.eq_swap ▸ hf_S⟩,
        (mem_adjBlocks_iff prev a e v D.1 A₁).mpr ⟨hA₁_max, hAB_ne, u₁, hu₁_A₁, hf_edge.symm⟩⟩
  obtain ⟨N₁, hN₁_adj, hN₁_blk⟩ := hStep (hD_eq ▸ mem_componentVerts_self _ p)
    (adjBlocks_nonempty_of_witness hValid hCru he he_not_disc hcov D.2 hSuf he₀_off he₀_eq hCru₀
      hD_eq)
  obtain ⟨N₂, hN₂_adj, hN₂_blk⟩ := hStep (hD_eq ▸ (mem_componentVerts_iff _ _ _).mpr hpq_reach)
    (adjBlocks_nonempty_of_witness hValid hCru he he_not_disc hcov D.2 hSuf he₀_off
      (he₀_eq.trans Sym2.eq_swap) hCru₀ (hD_eq.trans (componentVerts_eq_of_reachable hpq_reach)))
  have hDisj := adjBlocks_disjoint hValid hCru he he_not_disc D.2 hSuf he₀_off he₀_eq hCru₀ hD_eq
  have hN₁₂ : N₁ ≠ N₂ := fun hEq ↦ Finset.disjoint_left.mp hDisj hN₁_blk (hEq ▸ hN₂_blk)
  have hsub : ({N₁, N₂} : Finset 𝒟) ⊆ I.neighborFinset D := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]; rcases hx with rfl | rfl; exacts [hN₁_adj, hN₂_adj]
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_pair hN₁₂).symm.trans_le (Finset.card_le_card hsub)

private lemma lift_interBlockPath {G' : SimpleGraph (Fin n)} {𝒟 : Finset (Finset (Fin n))}
    {S : Finset (Sym2 (Fin n))} (hS_edge : ∀ f ∈ S, f ∈ G'.edgeSet)
    (hDisj : (𝒟 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hConn : ∀ D ∈ 𝒟, ∀ u ∈ D, ∀ v ∈ D,
      ∃ w : G'.Walk u v, w.IsPath ∧ ∀ z ∈ w.support, z ∈ D)
    {I : SimpleGraph 𝒟}
    (hI_adj : ∀ {A B : 𝒟}, I.Adj A B → ∃ u ∈ A.1, ∃ v ∈ B.1, s(u, v) ∈ S)
    {A B : 𝒟} (q : I.Walk A B) (hq : q.IsPath) (x : Fin n) (hx : x ∈ A.1) :
    ∃ (y : Fin n) (w : G'.Walk x y), y ∈ B.1 ∧ w.IsPath ∧
      (∀ z ∈ w.support, ∃ D ∈ q.support, z ∈ D.1) ∧
      (∀ z ∈ w.support, z ∈ B.1 → z = y) ∧
      (∃ E : Finset (Sym2 (Fin n)), E ⊆ w.edges.toFinset ∧ E ⊆ S ∧ E.card = q.length) := by
  classical
  have hDisjSub : ∀ {X Y : 𝒟}, X ≠ Y → Disjoint X.1 Y.1 :=
    fun {X Y} h ↦ hDisj X.2 Y.2 (Subtype.coe_ne_coe.mpr h)
  induction q generalizing x with
  | nil =>
    refine ⟨x, Walk.nil, hx, Walk.IsPath.nil, fun z hz ↦ ?_, fun z hz _ ↦ ?_, ∅,
      Finset.empty_subset _, Finset.empty_subset _, rfl⟩
    · rw [Walk.support_nil, List.mem_singleton] at hz; exact ⟨_, Walk.start_mem_support _, hz ▸ hx⟩
    · rwa [Walk.support_nil, List.mem_singleton] at hz
  | @cons A M B h q' ih =>
    obtain ⟨u, hu, v, hv, huv_S⟩ := hI_adj h
    have hadj : G'.Adj u v := (G'.mem_edgeSet).mp (hS_edge _ huv_S)
    obtain ⟨p₀, hp₀_path, hp₀_supp⟩ := hConn A.1 A.2 x hx u hu
    obtain ⟨y, w', hy, hw'_path, hw'_supp, hw'_last, E', hE'_sub, hE'_S, hE'_card⟩ :=
      ih hq.of_cons v hv
    let w : G'.Walk x y := p₀.append (Walk.cons hadj w')
    have hA_not : A ∉ q'.support := ((Walk.cons_isPath_iff h q').mp hq).2
    have hAB : A ≠ B := fun hEq ↦ hA_not (hEq ▸ q'.end_mem_support)
    have hp₀_disj_w' : ∀ z ∈ p₀.support, z ∉ w'.support := fun z hz_p hz_w ↦ by
      obtain ⟨D, hD_supp, hz_D⟩ := hw'_supp z hz_w
      exact Finset.disjoint_left.mp (hDisjSub (X := A) (Y := D) fun hEq ↦ hA_not (hEq ▸ hD_supp))
        (hp₀_supp z hz_p) hz_D
    have hw_supp : w.support = p₀.support ++ w'.support := by simp [w, Walk.support_append]
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, hw_supp, List.nodup_append]
      exact ⟨hp₀_path.support_nodup, hw'_path.support_nodup,
        fun z hz_p w hzw hEq ↦ hp₀_disj_w' z hz_p (hEq ▸ hzw)⟩
    have hsu_not_E' : s(u, v) ∉ E' := fun hm ↦ hp₀_disj_w' u p₀.end_mem_support
      (w'.fst_mem_support_of_mem_edges (List.mem_toFinset.mp (hE'_sub hm)))
    refine ⟨y, w, hy, hw_path, fun z hz ↦ ?_, fun z hz hz_B ↦ ?_, insert s(u, v) E', ?_, ?_, ?_⟩
    · rw [hw_supp, List.mem_append] at hz
      rcases hz with hz_p | hz_w'
      · exact ⟨A, Walk.start_mem_support _, hp₀_supp z hz_p⟩
      · obtain ⟨D, hD_supp, hz_D⟩ := hw'_supp z hz_w'
        exact ⟨D, List.mem_cons_of_mem _ hD_supp, hz_D⟩
    · rw [hw_supp, List.mem_append] at hz
      rcases hz with hz_p | hz_w'
      · exact absurd hz_B (Finset.disjoint_left.mp (hDisjSub hAB) (hp₀_supp z hz_p))
      · exact hw'_last z hz_w' hz_B
    · intro f hf
      rw [List.mem_toFinset, show w.edges = p₀.edges ++ s(u, v) :: w'.edges by simp [w],
        List.mem_append, List.mem_cons]
      rcases Finset.mem_insert.mp hf with rfl | hf'
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (List.mem_toFinset.mp (hE'_sub hf')))]
    · exact Finset.insert_subset_iff.mpr ⟨huv_S, hE'_S⟩
    · rw [Finset.card_insert_of_notMem hsu_not_E', hE'_card, Walk.length_cons]

private lemma lift_interBlockCycle {G' : SimpleGraph (Fin n)} {𝒟 : Finset (Finset (Fin n))}
    {S₀ : Finset (Sym2 (Fin n))} (hS_edge : ∀ f ∈ pruneEdges S₀, f ∈ G'.edgeSet)
    (hDisj : (𝒟 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hConn : ∀ D ∈ 𝒟, ∀ u ∈ D, ∀ v ∈ D,
      ∃ w : G'.Walk u v, w.IsPath ∧ ∀ z ∈ w.support, z ∈ D)
    {I : SimpleGraph 𝒟}
    (hI_adj : ∀ {A B : 𝒟}, I.Adj A B → ∃ u ∈ A.1, ∃ v ∈ B.1, s(u, v) ∈ pruneEdges S₀)
    {D₀ : 𝒟} (c : I.Walk D₀ D₀) (hc : c.IsCycle) :
    ∃ u₀ ∈ D₀.1, ∃ W : G'.Walk u₀ u₀, W.IsCycle ∧ 4 ≤ W.length := by
  classical
  let S := pruneEdges S₀
  have hDisjSub : ∀ {X Y : 𝒟}, X ≠ Y → Disjoint X.1 Y.1 :=
    fun {X Y} h ↦ hDisj X.2 Y.2 (Subtype.coe_ne_coe.mpr h)
  have hlen3 := hc.three_le_length
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ D₁ _ h₀ q_rest =>
    rcases (Walk.cons_isCycle_iff q_rest h₀).mp hc with ⟨hq_rest_path, _⟩
    cases q_rest with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen3; omega
    | @cons _ D₂ _ h₁ q₂ =>
      have hq₂_len : 1 ≤ q₂.length := by
        cases q₂ with
        | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen3; omega
        | cons _ _ => simp
      obtain ⟨u₀, hu₀, v₀, hv₀, huv₀_S⟩ := hI_adj h₀
      obtain ⟨u₁, hu₁, v₁, hv₁, huv₁_S⟩ := hI_adj h₁
      have hadj₀ : G'.Adj u₀ v₀ := (G'.mem_edgeSet).mp (hS_edge _ huv₀_S)
      have hadj₁ : G'.Adj u₁ v₁ := (G'.mem_edgeSet).mp (hS_edge _ huv₁_S)
      obtain ⟨p₁, hp₁_path, hp₁_supp⟩ := hConn D₁.1 D₁.2 v₀ hv₀ u₁ hu₁
      obtain ⟨y, w₂, hy, hw₂_path, hw₂_supp, hw₂_last, E₂, hE₂_sub, hE₂_S, hE₂_card⟩ :=
        lift_interBlockPath hS_edge hDisj hConn hI_adj q₂ hq_rest_path.of_cons v₁ hv₁
      obtain ⟨p₀, hp₀_path, hp₀_supp⟩ := hConn D₀.1 D₀.2 y hy u₀ hu₀
      let w_tail : G'.Walk v₀ u₀ := p₁.append (Walk.cons hadj₁ (w₂.append p₀))
      have hD₁_not_q₂ : D₁ ∉ q₂.support := ((Walk.cons_isPath_iff h₁ q₂).mp hq_rest_path).2
      have hD₀_ne_D₁ : D₀ ≠ D₁ := h₀.ne
      have hD₂_ne_D₀ : D₂ ≠ D₀ := fun hEq ↦ by
        subst hEq; cases hq₂_eq : q₂ with
        | nil => simp [hq₂_eq] at hq₂_len
        | cons h₂ q₃ =>
          exact ((Walk.cons_isPath_iff h₂ q₃).mp (hq₂_eq ▸ hq_rest_path.of_cons)).2
            q₃.end_mem_support
      have hp₁_disj_w₂ : ∀ z ∈ p₁.support, z ∉ w₂.support := fun z hz₁ hz₂ ↦ by
        obtain ⟨D, hDs, hzD⟩ := hw₂_supp z hz₂
        exact Finset.disjoint_left.mp
          (hDisjSub (X := D₁) (Y := D) fun hEq ↦ hD₁_not_q₂ (hEq ▸ hDs)) (hp₁_supp z hz₁) hzD
      have hs₀_ne_s₁ : s(u₀, v₀) ≠ s(u₁, v₁) := fun hs_eq ↦ by
        rw [Sym2.eq_iff] at hs_eq; rcases hs_eq with ⟨hu₀₁, _⟩ | ⟨hu₀₁, _⟩
        exacts [Finset.disjoint_left.mp (hDisjSub hD₀_ne_D₁) hu₀ (hu₀₁ ▸ hu₁),
          Finset.disjoint_left.mp (hDisjSub hD₂_ne_D₀.symm) hu₀ (hu₀₁ ▸ hv₁)]
      have hw_tail_path : w_tail.IsPath := by
        rw [Walk.isPath_def, show w_tail.support = p₁.support ++ w₂.support ++ p₀.support.tail by
            simp [w_tail, Walk.support_append, List.append_assoc],
          List.nodup_append, List.nodup_append]
        refine ⟨⟨hp₁_path.support_nodup, hw₂_path.support_nodup,
            fun z hz₁ w hzw hEq ↦ hp₁_disj_w₂ z hz₁ (hEq ▸ hzw)⟩,
          hp₀_path.support_nodup.tail, fun z hz w₀ hw₀ hEq ↦ ?_⟩
        subst hEq; rcases List.mem_append.mp hz with hz₁ | hz₂
        · exact Finset.disjoint_left.mp (hDisjSub hD₀_ne_D₁.symm)
            (hp₁_supp z hz₁) (hp₀_supp z (List.mem_of_mem_tail hw₀))
        · have hy_tail : y ∈ p₀.support.tail :=
            (hw₂_last z hz₂ (hp₀_supp z (List.mem_of_mem_tail hw₀))) ▸ hw₀
          have hnd := hp₀_path.support_nodup
          cases hp₀_eq : p₀ with
          | nil =>
            rw [hp₀_eq, Walk.support_nil, List.tail_cons] at hy_tail
            exact List.not_mem_nil hy_tail
          | cons _ _ =>
            rw [hp₀_eq] at hy_tail; rw [hp₀_eq, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hy_tail
      have hs₀_not_tail : s(u₀, v₀) ∉ w_tail.edges := by
        rw [show w_tail.edges = p₁.edges ++ s(u₁, v₁) :: (w₂.edges ++ p₀.edges) by simp [w_tail],
          List.mem_append, List.mem_cons, List.mem_append]
        rintro (hp₁_e | hs_eq | hw₂_e | hp₀_e)
        · exact Finset.disjoint_left.mp (hDisjSub hD₀_ne_D₁)
            hu₀ (hp₁_supp u₀ (p₁.fst_mem_support_of_mem_edges hp₁_e))
        · exact hs₀_ne_s₁ hs_eq
        · exact hp₁_disj_w₂ v₀ p₁.start_mem_support
            (w₂.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hw₂_e))
        · exact Finset.disjoint_left.mp (hDisjSub hD₀_ne_D₁.symm)
            hv₀ (hp₀_supp v₀ (p₀.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hp₀_e)))
      let W : G'.Walk u₀ u₀ := Walk.cons hadj₀ w_tail
      have hW_cyc : W.IsCycle :=
        (Walk.cons_isCycle_iff w_tail hadj₀).mpr ⟨hw_tail_path, hs₀_not_tail⟩
      have hsu₁_not_E₂ : s(u₁, v₁) ∉ E₂ := fun hm ↦ hp₁_disj_w₂ u₁ p₁.end_mem_support
        (w₂.fst_mem_support_of_mem_edges (List.mem_toFinset.mp (hE₂_sub hm)))
      have hs₀_not_ins : s(u₀, v₀) ∉ insert s(u₁, v₁) E₂ := by
        rw [Finset.mem_insert]; rintro (hs_eq | hm)
        · exact hs₀_ne_s₁ hs_eq
        · exact hp₁_disj_w₂ v₀ p₁.start_mem_support
            (w₂.fst_mem_support_of_mem_edges
              (Sym2.eq_swap ▸ List.mem_toFinset.mp (hE₂_sub hm)))
      let E : Finset (Sym2 (Fin n)) := insert s(u₀, v₀) (insert s(u₁, v₁) E₂)
      have hE_sub : E ⊆ W.edges.toFinset := fun f hf ↦ by
        rw [List.mem_toFinset, show W.edges = s(u₀, v₀) :: (p₁.edges ++ s(u₁, v₁) ::
            (w₂.edges ++ p₀.edges)) by simp [W, w_tail], List.mem_cons, List.mem_append,
          List.mem_cons, List.mem_append]
        simp only [E, Finset.mem_insert] at hf
        rcases hf with rfl | rfl | hf₂
        exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp (hE₂_sub hf₂)))))]
      have hE_S : E ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨huv₀_S, Finset.insert_subset_iff.mpr ⟨huv₁_S, hE₂_S⟩⟩
      have hE_card : 3 ≤ E.card := by
        rw [Finset.card_insert_of_notMem hs₀_not_ins,
          Finset.card_insert_of_notMem hsu₁_not_E₂, hE₂_card]; omega
      refine ⟨u₀, hu₀, W, hW_cyc, ?_⟩
      by_contra hlt4
      have hlenW : W.length = 3 := by have := hW_cyc.three_le_length; omega
      have hW_card_le : W.edges.toFinset.card ≤ 3 :=
        (List.toFinset_card_le W.edges).trans (by rw [Walk.length_edges, hlenW])
      have hS_sub_W : W.edges.toFinset ⊆ S :=
        (Finset.eq_of_subset_of_card_le hE_sub (by omega)) ▸ hE_S
      cases hW_eq : W with
      | nil => simp [hW_eq] at hlenW
      | @cons _ x₁ _ hadj_1 q₁ => cases q₁ with
        | nil => simp [hW_eq] at hlenW
        | @cons _ x₂ _ hadj_2 q₂' => cases q₂' with
          | nil => simp [hW_eq] at hlenW
          | @cons _ x₃ _ hadj_3 q₃ => cases q₃ with
            | nil =>
              exact not_triangle_subset_pruneEdges S₀ hadj_1.ne hadj_2.ne hadj_3.ne
                (hS_sub_W (by simp [hW_eq])) (hS_sub_W (by simp [hW_eq]))
                (hS_sub_W (by simp [hW_eq]))
            | cons _ _ => simp [hW_eq] at hlenW

private lemma contradiction_of_biUnion_eq_componentVerts {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) (he : e.1 = s(a, b))
    (he_not_disc : e ∉ discarded prev)
    (hcov : componentVerts (clientGraph (claimed prev)) a ⊆
      (maximalCrucialFamily prev a).biUnion id) : False := by
  classical
  let G := clientGraph (claimed prev); let G' := addEdge G e.1; let 𝒟 := maximalCrucialFamily prev a
  have h2 := two_le_card_maximalCrucialFamily hValid hCru he he_not_disc hcov
  have hNonempty : Nonempty 𝒟 :=
    let ⟨D, hD⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h2); ⟨⟨D, hD⟩⟩
  let S₀ := interBlockEdges prev a e; let S := pruneEdges S₀
  let I : SimpleGraph 𝒟 :=
    { Adj := fun D₁ D₂ ↦ D₁ ≠ D₂ ∧ ∃ u ∈ D₁.1, ∃ v ∈ D₂.1, s(u, v) ∈ S
      symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hsv⟩ ↦ ⟨hne.symm, v, hv, u, hu, Sym2.eq_swap ▸ hsv⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hI_adj_iff : ∀ D₁ D₂ : 𝒟,
      I.Adj D₁ D₂ ↔ D₁ ≠ D₂ ∧ ∃ u ∈ D₁.1, ∃ v ∈ D₂.1, s(u, v) ∈ S := fun _ _ ↦ Iff.rfl
  have hnot_acyc : ¬I.IsAcyclic := not_isAcyclic_of_two_le_degree
    (two_le_degree_interBlockGraph hValid hCru he he_not_disc hcov hI_adj_iff)
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨D₀, c, hc⟩ := hnot_acyc
  have hS_edge : ∀ f ∈ S, f ∈ G'.edgeSet := fun f hf ↦
    ((mem_interBlockEdges_iff prev a e f).mp (pruneEdges_subset S₀ hf)).1
  have hConn : ∀ D ∈ 𝒟, ∀ u ∈ D, ∀ v ∈ D,
      ∃ w : G'.Walk u v, w.IsPath ∧ ∀ z ∈ w.support, z ∈ D := fun D hD u hu v hv ↦ by
    obtain ⟨_, rnd', pref', _, p', _, hSuf', _, _, _, hD_eq⟩ :=
      (mem_earlierCrucialFamily_iff prev a D).mp ((mem_maximalCrucialFamily_iff prev a D).mp hD).1
    have hle' : clientGraph (claimed pref') ≤ G' :=
      (clientGraph_le_of_suffix ((List.suffix_cons rnd' pref').trans hSuf')).trans
        (le_addEdge G e.1)
    obtain ⟨w, hwp, hws⟩ := exists_isPath_subset_componentVerts hle' (hD_eq ▸ hu) (hD_eq ▸ hv)
    exact ⟨w, hwp, fun z hz ↦ hD_eq ▸ hws z hz⟩
  obtain ⟨u₀, hu₀, W, hW_cyc, hW_len⟩ := lift_interBlockCycle hS_edge
    (pairwiseDisjoint_maximalCrucialFamily prev a) hConn (fun h ↦ (hI_adj_iff _ _).mp h |>.2) c hc
  have hu₀_C : u₀ ∈ componentVerts G a :=
    ((mem_earlierCrucialFamily_iff prev a D₀.1).mp
      ((mem_maximalCrucialFamily_iff prev a D₀.1).mp D₀.2).1).1 hu₀
  exact not_four_le_isCycle_of_isCrucialEdge hCru he hu₀_C hW_cyc hW_len

/-- **Lemma 3.7** (`finalversion.tex` lines 271–348): if Waiter offers a valid
set `Q` containing a crucial edge `e` with endpoints `a, b` at round `(prev)`, then at least `3`
vertices of the crucial connected component of `a` belong to `B_i = A_i \ ⋃_{j < i} A_j`. -/
theorem three_le_card_componentVerts_inter_freshCrucialVerts {prev : List (GameRound n)}
    {Q : Finset (completeGraph (Fin n)).edgeSet} {e : (completeGraph (Fin n)).edgeSet}
    {a b : Fin n} (hValid : IsValidPlayLog prev)
    (hOffer : Q ⊆ Finset.univ \ (claimed prev ∪ discarded prev))
    (heQ : e ∈ Q) (hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e)
    (he : e.1 = s(a, b)) :
    3 ≤ (componentVerts (clientGraph (claimed prev)) a ∩
      (roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) Q \
        prevCrucialVerts prev)).card := by
  classical
  let G := clientGraph (claimed prev); let st := goodState prev
  let C := componentVerts G a; let 𝒟 := maximalCrucialFamily prev a; let X := C \ 𝒟.biUnion id
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hTrack := isGoodComponentTracking_goodState hValid
  have he_not_disc : e ∉ discarded prev := fun hm ↦
    (Finset.mem_sdiff.mp (hOffer heQ)).2 (Finset.mem_union_right _ hm)
  have hX_sub : X ⊆ C ∩ (roundCrucialVerts G st Q \ prevCrucialVerts prev) := fun v hv ↦ by
    rw [Finset.mem_sdiff] at hv; rw [Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨hv.1, (mem_roundCrucialVerts_iff _ _ _ _).mpr
      ⟨e, heQ, hCru, a, he ▸ Sym2.mem_mk_left a b, ((mem_componentVerts_iff G a v).mp hv.1).symm⟩,
      fun hv_prev ↦ hv.2 (subset_biUnion_maximalCrucialFamily prev a
        (Finset.mem_inter.mpr ⟨hv.1, hv_prev⟩))⟩
  have h𝒟_sub_C : 𝒟.biUnion id ⊆ C := Finset.biUnion_subset.mpr fun D hD ↦
    ((mem_earlierCrucialFamily_iff prev a D).mp ((mem_maximalCrucialFamily_iff prev a D).mp hD).1).1
  obtain ⟨kC, hkC⟩ := (card_componentEdges_of_isCrucialEdge hTrack hCru he).2
  have hkC' : C.card = 3 * kC := hkC
  obtain ⟨kD, hkD⟩ : 3 ∣ (𝒟.biUnion id).card := by
    rw [Finset.card_biUnion (pairwiseDisjoint_maximalCrucialFamily prev a)]
    exact Finset.dvd_sum fun D hD ↦ three_dvd_card_of_mem_earlierCrucialFamily hValid
      ((mem_maximalCrucialFamily_iff prev a D).mp hD).1
  have hX_add : X.card + (𝒟.biUnion id).card = C.card :=
    Finset.card_sdiff_add_card_eq_card h𝒟_sub_C
  rw [hkD, hkC'] at hX_add
  have hX_ne : X.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact contradiction_of_biUnion_eq_componentVerts hValid hCru he he_not_disc hemp
  have hX_pos := Finset.card_pos.mpr hX_ne
  exact (show 3 ≤ X.card by omega).trans (Finset.card_le_card hX_sub)

/-- **Corollary 3.12** (`finalversion.tex` lines 359–365): in any difficult round,
at least `6` fresh crucial vertices belong to `B_i = A_i \ ⋃_{j < i} A_j`. -/
theorem six_le_card_freshCrucialVerts_of_isDifficultRound {prev : List (GameRound n)}
    {Q : Finset (completeGraph (Fin n)).edgeSet} (hValid : IsValidPlayLog prev)
    (hOffer : Q ⊆ Finset.univ \ (claimed prev ∪ discarded prev))
    (hDiff : IsDifficultRound (clientGraph (claimed prev)) (goodState prev) Q) :
    6 ≤ (roundCrucialVerts (clientGraph (claimed prev)) (goodState prev) Q \
      prevCrucialVerts prev).card := by
  classical
  rw [isDifficultRound_iff] at hDiff
  obtain ⟨e₁, e₂, he₁₂, rfl⟩ := Finset.card_eq_two.mp hDiff.1
  have hCru₁ := hDiff.2 e₁ (Finset.mem_insert_self _ _)
  have hCru₂ := hDiff.2 e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases e₁ with ⟨ev₁, hev₁⟩; rcases e₂ with ⟨ev₂, hev₂⟩
  induction ev₁ using Sym2.ind with | _ a₁ b₁ =>
  induction ev₂ using Sym2.ind with | _ a₂ b₂ =>
  let G := clientGraph (claimed prev)
  let B := roundCrucialVerts G (goodState prev) {⟨s(a₁, b₁), hev₁⟩, ⟨s(a₂, b₂), hev₂⟩} \
    prevCrucialVerts prev
  have hnot_reach : ¬G.Reachable a₁ a₂ := fun hreach ↦
    he₁₂ (eq_of_isCrucialEdge_reachable (isGoodComponentTracking_goodState hValid) hCru₁ hCru₂
      (Sym2.mem_mk_left a₁ b₁) (Sym2.mem_mk_left a₂ b₂) hreach)
  have hDisj : Disjoint (componentVerts G a₁ ∩ B) (componentVerts G a₂ ∩ B) :=
    (componentVerts_disjoint_of_not_reachable hnot_reach).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (componentVerts G a₁ ∩ B) ∪ (componentVerts G a₂ ∩ B) ⊆ B :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have h1 : 3 ≤ (componentVerts G a₁ ∩ B).card :=
    three_le_card_componentVerts_inter_freshCrucialVerts hValid hOffer
      (Finset.mem_insert_self _ _) hCru₁ (e := ⟨s(a₁, b₁), hev₁⟩) rfl
  have h2 : 3 ≤ (componentVerts G a₂ ∩ B).card :=
    three_le_card_componentVerts_inter_freshCrucialVerts hValid hOffer
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hCru₂ (e := ⟨s(a₂, b₂), hev₂⟩) rfl
  calc 6 ≤ (componentVerts G a₁ ∩ B).card + (componentVerts G a₂ ∩ B).card := by omega
    _ = ((componentVerts G a₁ ∩ B) ∪ (componentVerts G a₂ ∩ B)).card :=
      (Finset.card_union_of_disjoint hDisj).symm
    _ ≤ B.card := Finset.card_le_card hsub

end EssentialLemma

end Papers.arxiv_2103_00066
