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

public import Papers.arxiv_2103_00066.EssentialLemma

/-!
# Client's Delay Strategy and the $\frac{7}{6} n$ Lower Bound

This module formalizes Client's delay strategy for the unbiased Waiter–Client triangle-factor
game on the edges of $K_n$, counts difficult rounds, bounds the number of declared good
connected components by $n / 6$, and deduces the $\frac{7}{6} n$ lower bound on
`Combinatorics.waiterClientMinRounds 1 (Papers.«arxiv-2103.00066».triangleFactorFamily n)` as well
as the Clemens et al. $\frac{13}{12} n$ lower bound.

## Main declarations

* `Papers.«arxiv-2103.00066».clientStrategyChoice`, `clientStrategyChoice_def`,
  `clientStrategyChoice_mem`,
  `Papers.«arxiv-2103.00066».forall_isCrucialEdge_of_isCrucialEdge_clientStrategyChoice`:
  Strategy 3.3 selecting a non-crucial edge whenever one is available in Waiter's offer.
* `Papers.«arxiv-2103.00066».IsClientStrategyLog`, `isClientStrategyLog_def`,
  `isClientStrategyLog_nil`, `isClientStrategyLog_cons`,
  `Papers.«arxiv-2103.00066».isClientStrategyLog_cons_clientStrategyChoice`: play-log predicate
  capturing adherence to Client's strategy.
* `Papers.«arxiv-2103.00066».difficultRoundCount`, `difficultRoundCount_def`,
  `difficultRoundCount_nil`, `difficultRoundCount_cons`,
  `Papers.«arxiv-2103.00066».declaredGood_le_difficultRoundCount`,
  `Papers.«arxiv-2103.00066».six_mul_difficultRoundCount_le_card_prevCrucialVerts`:
  difficult-round count and its relation to declared good components and crucial vertices.
* `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_card_of_isValidPlayLog`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_card_of_isValidPlayLog_div`,
  `Papers.«arxiv-2103.00066».eq_of_isCrucialEdge_reachable_of_isValidPlayLog`: play-log forms of
  Observation 2.3 and Lemma 3.5 discharging
  `IsGoodComponentTracking` internally from `IsValidPlayLog`.
* `Papers.«arxiv-2103.00066».six_mul_declaredGood_le_of_isClientStrategyLog`,
  `Papers.«arxiv-2103.00066».declaredGood_le_div_six_of_isClientStrategyLog`,
  `Papers.«arxiv-2103.00066».card_goodComponents_le_div_six_of_isClientStrategyLog`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_length_of_declaredGood_le`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_length_of_declaredGood_le_div`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_length_of_isClientStrategyLog`: Proposition 3.4
  and the resulting $7 n \le 6 |log|$ winning-length bound.
* `Papers.«arxiv-2103.00066».waiterClientMinRounds_triangleFactorFamily_ge`,
  `Papers.«arxiv-2103.00066».rat_le_waiterClientMinRounds_triangleFactorFamily`,
  `Papers.«arxiv-2103.00066».real_le_waiterClientMinRounds_triangleFactorFamily`,
  `Papers.«arxiv-2103.00066».chooserDelays_triangleFactorFamily`: Theorem 1.2 and its
  rational, real, and `ChooserDelays` forms.
* Lower bound of Theorem 1.1:
  `Papers.«arxiv-2103.00066».thirteen_mul_le_twelve_mul_waiterClientMinRounds_triangleFactorFamily`.

## Source correspondence

Corresponds to Section 1 (Theorem 1.1, Theorem 1.2), Section 2
(Observation 2.3), and Section 3 (Strategy 3.3, Lemma 3.5,
Proposition 3.4) of `finalversion.tex`:

* Observation 2.3 (lines 182–190):
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_card_of_isValidPlayLog`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_card_of_isValidPlayLog_div`.
* Strategy 3.3 (lines 214–220): `Papers.«arxiv-2103.00066».clientStrategyChoice`,
  `Papers.«arxiv-2103.00066».IsClientStrategyLog`,
  `Papers.«arxiv-2103.00066».isClientStrategyLog_cons_clientStrategyChoice`.
* Lemma 3.5 (lines 235–244):
  `Papers.«arxiv-2103.00066».eq_of_isCrucialEdge_reachable_of_isValidPlayLog`.
* Proposition 3.4 and lines 227–229, 370–375:
  `Papers.«arxiv-2103.00066».difficultRoundCount`,
  `Papers.«arxiv-2103.00066».declaredGood_le_difficultRoundCount`,
  `Papers.«arxiv-2103.00066».six_mul_difficultRoundCount_le_card_prevCrucialVerts`,
  `Papers.«arxiv-2103.00066».six_mul_declaredGood_le_of_isClientStrategyLog`,
  `Papers.«arxiv-2103.00066».declaredGood_le_div_six_of_isClientStrategyLog`,
  `Papers.«arxiv-2103.00066».card_goodComponents_le_div_six_of_isClientStrategyLog`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_length_of_declaredGood_le`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_length_of_declaredGood_le_div`,
  `Papers.«arxiv-2103.00066».seven_mul_le_six_mul_length_of_isClientStrategyLog`.
* Theorem 1.2 (lines 107–109):
  `Papers.«arxiv-2103.00066».waiterClientMinRounds_triangleFactorFamily_ge`,
  `Papers.«arxiv-2103.00066».rat_le_waiterClientMinRounds_triangleFactorFamily`,
  `Papers.«arxiv-2103.00066».real_le_waiterClientMinRounds_triangleFactorFamily`,
  `Papers.«arxiv-2103.00066».chooserDelays_triangleFactorFamily`.
* Theorem 1.1 lower bound (lines 100–102):
  `Papers.«arxiv-2103.00066».thirteen_mul_le_twelve_mul_waiterClientMinRounds_triangleFactorFamily`.

Note that `Papers.«arxiv-2103.00066».waiterClientMinRounds_triangleFactorFamily_ge` and its
corollaries generalize Theorem 1.2 by omitting the explicit `3 ∣ n` hypothesis, which already
follows from `Combinatorics.PickerWins 2 (Papers.«arxiv-2103.00066».triangleFactorFamily n)` via
`Papers.«arxiv-2103.00066».pickerWins_triangleFactorFamily_three_dvd`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-! ### 1. Client's Delay Strategy (Strategy 3.3) -/

section ClientStrategyChoice

variable {n : ℕ}

/-- **Strategy 3.3**: given Client's current graph `G`, good-component tracking state
`st`, and Waiter's nonempty offer `Q`, Client selects a non-crucial edge in `Q` whenever one exists,
and otherwise selects an arbitrary edge of `Q`. -/
noncomputable def clientStrategyChoice (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) (hQ : Q.Nonempty) :
    (completeGraph (Fin n)).edgeSet := by
  classical
  exact if h : ∃ e ∈ Q, ¬IsCrucialEdge G st e then h.choose else hQ.choose

/-- Definitional expansion of `Papers.«arxiv-2103.00066».clientStrategyChoice`. -/
theorem clientStrategyChoice_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) (hQ : Q.Nonempty) :
    clientStrategyChoice G st Q hQ = (by
      classical
      exact if h : ∃ e ∈ Q, ¬IsCrucialEdge G st e then h.choose else hQ.choose) := rfl

/-- Client's chosen edge via `Papers.«arxiv-2103.00066».clientStrategyChoice` always belongs to the
offered edge set `Q`. -/
@[simp]
theorem clientStrategyChoice_mem (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (Q : Finset (completeGraph (Fin n)).edgeSet) (hQ : Q.Nonempty) :
    clientStrategyChoice G st Q hQ ∈ Q := by
  classical
  rw [clientStrategyChoice_def]
  split_ifs with h
  · exact h.choose_spec.1
  · exact hQ.choose_spec

/-- If Client's choice under `Papers.«arxiv-2103.00066».clientStrategyChoice` is crucial, then
every edge in Waiter's offer `Q` must be crucial. -/
theorem forall_isCrucialEdge_of_isCrucialEdge_clientStrategyChoice
    {G : SimpleGraph (Fin n)} {st : GoodComponentState n}
    {Q : Finset (completeGraph (Fin n)).edgeSet} {hQ : Q.Nonempty}
    (hCru : IsCrucialEdge G st (clientStrategyChoice G st Q hQ)) :
    ∀ e ∈ Q, IsCrucialEdge G st e := by
  intro e he
  by_contra hNot
  rw [clientStrategyChoice_def] at hCru
  split_ifs at hCru with h
  · exact h.choose_spec.2 hCru
  · exact h ⟨e, he, hNot⟩

/-- Play-log predicate recording that Client follows Strategy 3.3 in every round:
whenever Client claims a crucial edge, every edge in that round's offer must be crucial. -/
def IsClientStrategyLog : List (GameRound n) → Prop
  | [] => True
  | rnd :: prev => IsClientStrategyLog prev ∧
      (IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) rnd.choice →
        ∀ e ∈ rnd.offer, IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e)

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsClientStrategyLog`. -/
theorem isClientStrategyLog_def (log : List (GameRound n)) :
    IsClientStrategyLog log = match log with
      | [] => True
      | rnd :: prev => IsClientStrategyLog prev ∧
          (IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) rnd.choice →
            ∀ e ∈ rnd.offer, IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) := by
  cases log <;> rfl

/-- On an empty play log, Client's strategy invariant holds vacuously. -/
@[simp]
theorem isClientStrategyLog_nil : IsClientStrategyLog ([] : List (GameRound n)) ↔ True := Iff.rfl

/-- Characterization of `Papers.«arxiv-2103.00066».IsClientStrategyLog` for `rnd :: prev`. -/
@[simp, grind =]
theorem isClientStrategyLog_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    IsClientStrategyLog (rnd :: prev) ↔ IsClientStrategyLog prev ∧
      (IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) rnd.choice →
        ∀ e ∈ rnd.offer, IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e) :=
  Iff.rfl

/-- Extending a Client-strategy play log by `Papers.«arxiv-2103.00066».clientStrategyChoice`
preserves `Papers.«arxiv-2103.00066».IsClientStrategyLog`. -/
theorem isClientStrategyLog_cons_clientStrategyChoice {prev : List (GameRound n)}
    (hPrev : IsClientStrategyLog prev) (Q : Finset (completeGraph (Fin n)).edgeSet)
    (hQ : Q.Nonempty) :
    IsClientStrategyLog
      (⟨Q, clientStrategyChoice (clientGraph (claimed prev)) (goodState prev) Q hQ⟩ :: prev) :=
  (isClientStrategyLog_cons _ prev).mpr
    ⟨hPrev, fun hCru ↦ forall_isCrucialEdge_of_isCrucialEdge_clientStrategyChoice hCru⟩

end ClientStrategyChoice

/-! ### 2. Difficult-Round Count and Good-Component Bound (Proposition 3.4) -/

section WhatWeInFactShow

variable {n : ℕ}

/-- The number of difficult rounds (rounds offering two crucial edges) in a reverse-chronological
play log. -/
noncomputable def difficultRoundCount : List (GameRound n) → ℕ
  | [] => 0
  | rnd :: prev => by
    classical
    exact difficultRoundCount prev +
      if IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer then 1 else 0

/-- Definitional expansion of `Papers.«arxiv-2103.00066».difficultRoundCount`. -/
theorem difficultRoundCount_def (log : List (GameRound n)) :
    difficultRoundCount log = match log with
      | [] => 0
      | rnd :: prev => by
        classical
        exact difficultRoundCount prev +
          if IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer
          then 1 else 0 := by
  cases log <;> rfl

/-- An empty play log contains `0` difficult rounds. -/
@[simp, grind =]
theorem difficultRoundCount_nil : difficultRoundCount ([] : List (GameRound n)) = 0 := rfl

/-- Updating `Papers.«arxiv-2103.00066».difficultRoundCount` upon appending `rnd` to `prev`. -/
@[simp, grind =]
theorem difficultRoundCount_cons (rnd : GameRound n) (prev : List (GameRound n)) :
    difficultRoundCount (rnd :: prev) =
      difficultRoundCount prev + by
        classical
        exact if IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer
          then 1 else 0 := rfl

/-- On a difficult round `rnd`, `difficultRoundCount (rnd :: prev)` increments by `1`. -/
theorem difficultRoundCount_cons_of_isDifficultRound {rnd : GameRound n}
    {prev : List (GameRound n)}
    (hDiff : IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer) :
    difficultRoundCount (rnd :: prev) = difficultRoundCount prev + 1 := by
  classical
  rw [difficultRoundCount_cons]
  split_ifs
  rfl

/-- On a non-difficult round `rnd`, `difficultRoundCount (rnd :: prev)` is unchanged. -/
theorem difficultRoundCount_cons_of_not_isDifficultRound {rnd : GameRound n}
    {prev : List (GameRound n)}
    (hNotDiff : ¬IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer) :
    difficultRoundCount (rnd :: prev) = difficultRoundCount prev := by
  classical
  rw [difficultRoundCount_cons]
  split_ifs
  simp

/-- In any valid play log following Client's strategy, the number of declared good components never
exceeds the number of difficult rounds. -/
theorem declaredGood_le_difficultRoundCount {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hStrat : IsClientStrategyLog log) :
    (goodState log).declaredGood ≤ difficultRoundCount log := by
  induction log with
  | nil => simp [goodState_nil]
  | cons rnd prev ih =>
    rcases (isValidPlayLog_cons rnd prev).mp hValid with ⟨hValidPrev, hOffer, hCard, hChoice⟩
    rcases (isClientStrategyLog_cons rnd prev).mp hStrat with ⟨hStratPrev, hStratRound⟩
    have hIH := ih hValidPrev hStratPrev
    rw [goodState_cons]
    by_cases hDecl :
        IsDeclaredGoodEdge (clientGraph (claimed prev)) (goodState prev).goodVerts rnd.choice.1
    · have hNotEdge : rnd.choice.1 ∉ (clientGraph (claimed prev)).edgeSet := by
        intro hMem
        obtain ⟨e', he', heq⟩ :=
          (mem_edgeFinset_clientGraph_iff _ _).mp (mem_edgeFinset.mpr hMem)
        exact (Finset.mem_sdiff.mp (hOffer hChoice)).2
          (Finset.mem_union_left _ (Subtype.ext heq ▸ he'))
      have hCru : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) rnd.choice :=
        (isCrucialEdge_iff _ _ _).mpr ⟨hNotEdge, hDecl⟩
      have hDiff : IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer :=
        (isDifficultRound_iff _ _ _).mpr ⟨hCard, hStratRound hCru⟩
      rw [difficultRoundCount_cons_of_isDifficultRound hDiff]
      exact (declaredGood_stepGoodComponentState_le _ _ _).trans (Nat.add_le_add_right hIH 1)
    · rw [declaredGood_stepGoodComponentState_of_not_isDeclaredGoodEdge _ _ _ hDecl]
      by_cases hDiff : IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer
      · rw [difficultRoundCount_cons_of_isDifficultRound hDiff]
        exact hIH.trans (Nat.le_add_right _ 1)
      · rw [difficultRoundCount_cons_of_not_isDifficultRound hDiff]
        exact hIH

/-- In any valid play log, each difficult round contributes at least `6` fresh crucial vertices,
so `6 * difficultRoundCount log ≤ (prevCrucialVerts log).card`. -/
theorem six_mul_difficultRoundCount_le_card_prevCrucialVerts {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) :
    6 * difficultRoundCount log ≤ (prevCrucialVerts log).card := by
  induction log with
  | nil => simp
  | cons rnd prev ih =>
    rcases (isValidPlayLog_cons rnd prev).mp hValid with ⟨hValidPrev, hOffer, _, _⟩
    have hIH := ih hValidPrev
    rw [card_prevCrucialVerts_cons]
    by_cases hDiff : IsDifficultRound (clientGraph (claimed prev)) (goodState prev) rnd.offer
    · have hSix : 6 ≤ (freshCrucialVerts prev rnd).card := by
        rw [freshCrucialVerts_def]
        exact six_le_card_freshCrucialVerts_of_isDifficultRound hValidPrev hOffer hDiff
      rw [difficultRoundCount_cons_of_isDifficultRound hDiff]
      omega
    · rw [difficultRoundCount_cons_of_not_isDifficultRound hDiff]
      omega

/-- **Proposition 3.4**: in any valid play log adhering to Client's delay
strategy, `6 * (goodState log).declaredGood ≤ n`. -/
theorem six_mul_declaredGood_le_of_isClientStrategyLog {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hStrat : IsClientStrategyLog log) :
    6 * (goodState log).declaredGood ≤ n := by
  calc
    6 * (goodState log).declaredGood
        ≤ 6 * difficultRoundCount log :=
      Nat.mul_le_mul_left 6 (declaredGood_le_difficultRoundCount hValid hStrat)
    _ ≤ (prevCrucialVerts log).card :=
      six_mul_difficultRoundCount_le_card_prevCrucialVerts hValid
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- **Proposition 3.4**: in any valid play log adhering to Client's delay
strategy, at most `n / 6` connected components have been declared good. -/
theorem declaredGood_le_div_six_of_isClientStrategyLog {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hStrat : IsClientStrategyLog log) :
    (goodState log).declaredGood ≤ n / 6 := by
  have h := six_mul_declaredGood_le_of_isClientStrategyLog hValid hStrat
  omega

/-- **Proposition 3.4 (component-count form)**: in any valid play log
adhering to Client's delay strategy, Client's current graph has at most `n / 6` good connected
components. -/
theorem card_goodComponents_le_div_six_of_isClientStrategyLog {log : List (GameRound n)}
    [Fintype (clientGraph (claimed log)).ConnectedComponent]
    (hValid : IsValidPlayLog log) (hStrat : IsClientStrategyLog log) :
    (@Finset.filter (clientGraph (claimed log)).ConnectedComponent
      (fun c ↦ c.out ∈ (goodState log).goodVerts) (Classical.decPred _) Finset.univ).card ≤
      n / 6 :=
  (isGoodComponentTracking_goodState hValid).declaredGood_bound.trans
    (declaredGood_le_div_six_of_isClientStrategyLog hValid hStrat)

/-- **Observation 2.3 (play-log form)**: in any valid play log where
Client's graph wins (`claimed log ∈ triangleFactorFamily n`) and at most `n / 6` good components
were declared (`6 * (goodState log).declaredGood ≤ n`), Client's final graph has at least
`7 * n / 6` edges (`7 * n ≤ 6 * (claimed log).card`). -/
theorem seven_mul_le_six_mul_card_of_isValidPlayLog {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hWin : claimed log ∈ triangleFactorFamily n)
    (hle : 6 * (goodState log).declaredGood ≤ n) :
    7 * n ≤ 6 * (claimed log).card :=
  seven_mul_le_six_mul_card_of_goodComponentTracking
    (isGoodComponentTracking_goodState hValid) ((mem_triangleFactorFamily_iff n _).mp hWin) hle

/-- Variant of `seven_mul_le_six_mul_card_of_isValidPlayLog` with `(goodState log).declaredGood ≤
n / 6`. -/
theorem seven_mul_le_six_mul_card_of_isValidPlayLog_div {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hWin : claimed log ∈ triangleFactorFamily n)
    (hle : (goodState log).declaredGood ≤ n / 6) :
    7 * n ≤ 6 * (claimed log).card :=
  seven_mul_le_six_mul_card_of_isValidPlayLog hValid hWin (by omega)

/-- **Lemma 3.5 (play-log form)**: in any valid play log `prev`, there is at most
one crucial edge with endpoints in any given connected component of `clientGraph (claimed prev)`. -/
theorem eq_of_isCrucialEdge_reachable_of_isValidPlayLog {prev : List (GameRound n)}
    (hValid : IsValidPlayLog prev) {e₁ e₂ : (completeGraph (Fin n)).edgeSet}
    (h₁ : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e₁)
    (h₂ : IsCrucialEdge (clientGraph (claimed prev)) (goodState prev) e₂)
    {u₁ u₂ : Fin n} (hu₁ : u₁ ∈ e₁.1) (hu₂ : u₂ ∈ e₂.1)
    (hreach : (clientGraph (claimed prev)).Reachable u₁ u₂) :
    e₁ = e₂ :=
  eq_of_isCrucialEdge_reachable (isGoodComponentTracking_goodState hValid) h₁ h₂ hu₁ hu₂ hreach

/-- Combining Observation 2.3 with `card_claimed_le_length`: if a valid play
log reaches a triangle factor in Client's graph with `6 * (goodState log).declaredGood ≤ n`, then
`7 * n ≤ 6 * log.length`. -/
theorem seven_mul_le_six_mul_length_of_declaredGood_le {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hWin : claimed log ∈ triangleFactorFamily n)
    (hle : 6 * (goodState log).declaredGood ≤ n) :
    7 * n ≤ 6 * log.length := by
  have hCard := seven_mul_le_six_mul_card_of_isValidPlayLog hValid hWin hle
  have hLen := card_claimed_le_length log
  omega

/-- Variant of `seven_mul_le_six_mul_length_of_declaredGood_le` with `(goodState log).declaredGood ≤
n / 6`. -/
theorem seven_mul_le_six_mul_length_of_declaredGood_le_div {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hWin : claimed log ∈ triangleFactorFamily n)
    (hle : (goodState log).declaredGood ≤ n / 6) :
    7 * n ≤ 6 * log.length :=
  seven_mul_le_six_mul_length_of_declaredGood_le hValid hWin (by omega)

/-- If a valid play log adhering to Client's delay strategy reaches a triangle factor in Client's
graph, then the game lasted at least `(7 * n) / 6` rounds (`7 * n ≤ 6 * log.length`). -/
theorem seven_mul_le_six_mul_length_of_isClientStrategyLog {log : List (GameRound n)}
    (hValid : IsValidPlayLog log) (hStrat : IsClientStrategyLog log)
    (hWin : claimed log ∈ triangleFactorFamily n) :
    7 * n ≤ 6 * log.length :=
  seven_mul_le_six_mul_length_of_declaredGood_le hValid hWin
    (six_mul_declaredGood_le_of_isClientStrategyLog hValid hStrat)

end WhatWeInFactShow

/-! ### 3. Main Duration Lower Bounds (Theorem 1.2 and Theorem 1.1) -/

section MainLowerBounds

/-- **Theorem 1.2**: whenever Waiter has a winning strategy in the unbiased
triangle-factor game on `K_n`, Waiter requires at least `⌈7 * n / 6⌉` rounds, i.e.,
`7 * n ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily n)`. This generalizes the source
statement by omitting the explicit `3 ∣ n` assumption, which follows from `hWin` via
`Papers.«arxiv-2103.00066».pickerWins_triangleFactorFamily_three_dvd`. -/
theorem waiterClientMinRounds_triangleFactorFamily_ge {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    7 * n ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily n) := by
  have hBound :
      (7 * n + 5) / 6 ≤ waiterClientMinRounds 1 (triangleFactorFamily n) := by
    refine le_waiterClientMinRounds_of_stateful_invariant_of_pickerWins
      (σ := List (GameRound n)) (b := 1) (N := (7 * n + 5) / 6)
      (ℱ := triangleFactorFamily n)
      (Inv := fun log r S D ↦
        IsValidPlayLog log ∧ IsClientStrategyLog log ∧ log.length = r ∧
          claimed log = S ∧ discarded log = D)
      (st₀ := [])
      ⟨(isValidPlayLog_nil).mpr trivial, (isClientStrategyLog_nil).mpr trivial,
        rfl, claimed_nil, discarded_nil⟩
      ?_ ?_ hWin
    · intro log r S D ⟨hValid, hStrat, hLen, hCl, _⟩ _hDisj hMem
      have hSeven := seven_mul_le_six_mul_length_of_isClientStrategyLog
        hValid hStrat (hCl.symm ▸ hMem)
      omega
    · intro log r S D ⟨hValid, hStrat, hLen, hCl, hDi⟩ _hDisj _hNotMem Q hQSub hQCard
      have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨clientStrategyChoice (clientGraph (claimed log)) (goodState log) Q hQ,
        clientStrategyChoice_mem _ _ Q hQ,
        ⟨Q, clientStrategyChoice (clientGraph (claimed log)) (goodState log) Q hQ⟩ :: log, ?_⟩
      refine ⟨?_, isClientStrategyLog_cons_clientStrategyChoice hStrat Q hQ,
        by rw [List.length_cons, hLen], by rw [claimed_cons, hCl],
        by rw [discarded_cons, hDi, Finset.union_comm]⟩
      exact (isValidPlayLog_cons _ log).mpr
        ⟨hValid, hCl ▸ hDi ▸ hQSub, hQCard, clientStrategyChoice_mem _ _ Q hQ⟩
  omega

/-- Rational form of Theorem 1.2:
`(7 : ℚ) / 6 * n ≤ waiterClientMinRounds 1 (triangleFactorFamily n)`. -/
theorem rat_le_waiterClientMinRounds_triangleFactorFamily {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    (7 : ℚ) / 6 * (n : ℚ) ≤ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℚ) := by
  have hNat := waiterClientMinRounds_triangleFactorFamily_ge hWin
  have hCast : (7 : ℚ) * (n : ℚ) ≤
      6 * (waiterClientMinRounds 1 (triangleFactorFamily n) : ℚ) := by
    exact_mod_cast hNat
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith

/-- Real form of Theorem 1.2:
`(7 : ℝ) / 6 * n ≤ waiterClientMinRounds 1 (triangleFactorFamily n)`. -/
theorem real_le_waiterClientMinRounds_triangleFactorFamily {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    (7 : ℝ) / 6 * (n : ℝ) ≤ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) := by
  have hNat := waiterClientMinRounds_triangleFactorFamily_ge hWin
  have hCast : (7 : ℝ) * (n : ℝ) ≤
      6 * (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) := by
    exact_mod_cast hNat
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  linarith

/-- Explicit delay witness for Theorem 1.2: for `n > 0` where Waiter wins, Client can
delay Waiter for `(7 * n + 5) / 6 - 1` rounds (`⌈7 * n / 6⌉ - 1`). -/
theorem chooserDelays_triangleFactorFamily {n : ℕ} (hn : 0 < n)
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    ChooserDelays 2 (triangleFactorFamily n) ((7 * n + 5) / 6 - 1) := by
  have hGe := waiterClientMinRounds_triangleFactorFamily_ge hWin
  rw [waiterClientMinRounds_eq_pickerMinRounds] at hGe
  change 7 * n ≤ 6 * pickerMinRounds 2 (triangleFactorFamily n) at hGe
  exact chooserDelays_of_lt_pickerMinRounds (by omega)

/-- **Lower bound of Theorem 1.1**: whenever Waiter wins the unbiased
triangle-factor game on `K_n`, `13 * n ≤ 12 * waiterClientMinRounds 1 (triangleFactorFamily n)`. -/
theorem thirteen_mul_le_twelve_mul_waiterClientMinRounds_triangleFactorFamily {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    13 * n ≤ 12 * waiterClientMinRounds 1 (triangleFactorFamily n) := by
  have hGe := waiterClientMinRounds_triangleFactorFamily_ge hWin
  omega

end MainLowerBounds

end Papers.arxiv_2103_00066
