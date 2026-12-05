module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Luisa Montanari, "A Game
   Characterization for Contrasimilarity", arXiv:2108.10492, https://arxiv.org/abs/2108.10492,
   DOI: https://doi.org/10.4204/EPTCS.339.5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Simple Reachability Games, Plays, Strategies, and Determinacy

This module formalizes Section 3.1, Definitions 5–7, and the
determinacy of simple reachability games from Bisping & Montanari,
*A Game Characterization for Contrasimilarity* (`arXiv:2108.10492`).

Infinite plays are represented using `Cslib.ωSequence`.

## Main definitions

- `SimpleGame`: arena `(G, G_d, ↣)` (Definition 5).
- `PlaySeq`: finite or infinite position sequences `G^∞` (Definition 6).
- `SimpleGame.IsPlay`, `SimpleGame.IsStuck`, `SimpleGame.IsMaximalPlay`,
  `SimpleGame.DefenderWinsPlay`, `SimpleGame.AttackerWinsPlay` (Definition 6).
- `SimpleGame.IsDefenderStrategy`, `SimpleGame.IsConsistentWith`,
  `SimpleGame.IsDefenderWinningStrategy`, `SimpleGame.DefenderWins`, and dual attacker notions
  (Definition 7).
- `SimpleGame.AttackerAttractor`: inductive characterization of the attacker winning region.

## Main results

- `SimpleGame.defenderWinsPlay_iff_not_defender_stuck`: the defender wins a maximal play iff the
  defender is not stuck (Definition 6).
- `SimpleGame.simpleGame_determined` and `SimpleGame.not_defenderWins_and_attackerWins`:
  determinacy and disjointness of simple reachability games (Section 3.1).
-/

public section

namespace Papers.arxiv_2108_10492

open Cslib

universe u

/-- A simple reachability game arena `(G, G_d, ↣)` (Definition 5):
defender positions are characterized by `isDefender` (`G_d`), attacker positions by
`¬isDefender` (`G_a = G \ G_d`), and legal moves by `move`. -/
@[ext]
structure SimpleGame (G : Type u) where
  /-- Predicate identifying defender positions (`G_d`). -/
  isDefender : G → Prop
  /-- Directed graph of legal game moves (`↣`). -/
  move : G → G → Prop

/-- A finite or infinite sequence of game positions `g ∈ G^∞`
(Definition 6). -/
inductive PlaySeq (G : Type u) where
  /-- A finite play fragment `g₀ g₁ ... gₙ`. -/
  | finite (path : List G)
  /-- An infinite play `g₀ g₁ ... ∈ G^ω`. -/
  | infinite (seq : ωSequence G)

namespace SimpleGame

variable {G : Type u}

/-- A position `g` is stuck (`g ⧸↣`) if it has no outgoing game moves
(Definition 6). -/
def IsStuck (game : SimpleGame G) (g : G) : Prop :=
  ∀ g', ¬game.move g g'

/-- A finite play of `game[g₀]` is a nonempty list `[g₀, ..., gₙ]` with consecutive legal moves
`gᵢ ↣ gᵢ₊₁` (Definition 6). -/
def IsFinitePlay (game : SimpleGame G) (g₀ : G) (path : List G) : Prop :=
  ∃ hne : path ≠ [], path.head hne = g₀ ∧
    ∀ i (hi : i + 1 < path.length), game.move path[i] path[i + 1]

/-- An infinite play of `game[g₀]` is an `ω`-sequence starting at `g₀` with `gᵢ ↣ gᵢ₊₁` for all
`i : ℕ` (Definition 6). -/
def IsInfinitePlay (game : SimpleGame G) (g₀ : G) (seq : ωSequence G) : Prop :=
  seq 0 = g₀ ∧ ∀ i, game.move (seq i) (seq (i + 1))

/-- A play (finite or infinite) of `game[g₀]` (Definition 6). -/
def IsPlay (game : SimpleGame G) (g₀ : G) : PlaySeq G → Prop
  | .finite path => game.IsFinitePlay g₀ path
  | .infinite seq => game.IsInfinitePlay g₀ seq

/-- A play is maximal (stuck or infinite), as quantified in winning-strategy definitions
(Definition 7). -/
def IsMaximalPlay (game : SimpleGame G) : PlaySeq G → Prop
  | .finite path => ∃ hne : path ≠ [], game.IsStuck (path.getLast hne)
  | .infinite _ => True

/-- The defender wins a play if it is infinite, or finite and does not end stuck in a defender
position (Definition 6). -/
def DefenderWinsPlay (game : SimpleGame G) : PlaySeq G → Prop
  | .finite path =>
      ∀ (hne : path ≠ []), ¬(game.isDefender (path.getLast hne) ∧ game.IsStuck (path.getLast hne))
  | .infinite _ => True

/-- The attacker wins a play if it is finite and ends stuck in a defender position
(Definition 6). -/
def AttackerWinsPlay (game : SimpleGame G) : PlaySeq G → Prop
  | .finite path =>
      ∃ (hne : path ≠ []), game.isDefender (path.getLast hne) ∧ game.IsStuck (path.getLast hne)
  | .infinite _ => False

/-- Equivalently, the defender wins precisely those plays in which the attacker does not win
(Definition 6). -/
theorem defenderWinsPlay_iff_not_attackerWinsPlay (game : SimpleGame G) (p : PlaySeq G) :
    game.DefenderWinsPlay p ↔ ¬game.AttackerWinsPlay p := by
  cases p with
  | finite path =>
    simp only [DefenderWinsPlay, AttackerWinsPlay, not_exists]
  | infinite seq =>
    simp only [DefenderWinsPlay, AttackerWinsPlay, not_false_eq_true]

/-- A partial map `f : List G → Option G` is a defender strategy if whenever `f` is defined on a
play fragment `g₀ ... gₙ`, then `gₙ ∈ G_d` and `gₙ ↣ f(g₀ ... gₙ)`
(Definition 7). -/
def IsDefenderStrategy (game : SimpleGame G) (f : List G → Option G) : Prop :=
  ∀ pref next, f pref = some next →
    ∃ hne : pref ≠ [], game.isDefender (pref.getLast hne) ∧ game.move (pref.getLast hne) next

/-- A finite play fragment `g₀ ... gₙ` is consistent with a defender strategy `f` if every
defender move `gᵢ ↣ gᵢ₊₁` where `f(g₀ ... gᵢ)` is defined obeys `gᵢ₊₁ = f(g₀ ... gᵢ)`
(Definition 7). -/
def IsFiniteConsistent (game : SimpleGame G) (f : List G → Option G) (path : List G) : Prop :=
  ∀ i (hi : i + 1 < path.length), game.isDefender path[i] →
    ∀ next, f (path.take (i + 1)) = some next → path[i + 1] = next

/-- An infinite play is consistent with a defender strategy `f` if every defender move
`gᵢ ↣ gᵢ₊₁` where `f(g₀ ... gᵢ)` is defined obeys `gᵢ₊₁ = f(g₀ ... gᵢ)`
(Definition 7). -/
def IsInfiniteConsistent (game : SimpleGame G) (f : List G → Option G) (seq : ωSequence G) :
    Prop :=
  ∀ i, game.isDefender (seq i) → ∀ next, f (seq.take (i + 1)) = some next → seq (i + 1) = next

/-- Consistency of a (finite or infinite) play with a defender strategy `f`, corresponding to
membership in `G^∞_f[g₀]` (Definition 7). -/
def IsConsistentWith (game : SimpleGame G) (f : List G → Option G) : PlaySeq G → Prop
  | .finite path => game.IsFiniteConsistent f path
  | .infinite seq => game.IsInfiniteConsistent f seq

/-- `f` is a winning strategy for the defender on `game[g₀]` if `f` is a defender strategy and
every stuck or infinite play consistent with `f` is won by the defender
(Definition 7). -/
def IsDefenderWinningStrategy (game : SimpleGame G) (g₀ : G) (f : List G → Option G) : Prop :=
  game.IsDefenderStrategy f ∧
    ∀ p : PlaySeq G, game.IsPlay g₀ p → game.IsConsistentWith f p →
      game.IsMaximalPlay p → game.DefenderWinsPlay p

/-- The defender wins `game[g₀]` if there exists a defender winning strategy on `game[g₀]`
(Definition 7). -/
def DefenderWins (game : SimpleGame G) (g₀ : G) : Prop :=
  ∃ f, game.IsDefenderWinningStrategy g₀ f

/-- Dual attacker strategy: a partial mapping from play fragments ending in attacker positions to
legal next moves (Definition 7). -/
def IsAttackerStrategy (game : SimpleGame G) (f : List G → Option G) : Prop :=
  ∀ pref next, f pref = some next →
    ∃ hne : pref ≠ [], ¬game.isDefender (pref.getLast hne) ∧ game.move (pref.getLast hne) next

/-- Consistency of a finite play with an attacker strategy. -/
def IsFiniteAttackerConsistent (game : SimpleGame G) (f : List G → Option G) (path : List G) :
    Prop :=
  ∀ i (hi : i + 1 < path.length), ¬game.isDefender path[i] →
    ∀ next, f (path.take (i + 1)) = some next → path[i + 1] = next

/-- Consistency of an infinite play with an attacker strategy. -/
def IsInfiniteAttackerConsistent (game : SimpleGame G) (f : List G → Option G)
    (seq : ωSequence G) : Prop :=
  ∀ i, ¬game.isDefender (seq i) → ∀ next, f (seq.take (i + 1)) = some next → seq (i + 1) = next

/-- Consistency of a play with an attacker strategy. -/
def IsAttackerConsistentWith (game : SimpleGame G) (f : List G → Option G) : PlaySeq G → Prop
  | .finite path => game.IsFiniteAttackerConsistent f path
  | .infinite seq => game.IsInfiniteAttackerConsistent f seq

/-- `f` is a winning strategy for the attacker on `game[g₀]` if every stuck or infinite play
consistent with `f` is won by the attacker (Definition 7). -/
def IsAttackerWinningStrategy (game : SimpleGame G) (g₀ : G) (f : List G → Option G) : Prop :=
  game.IsAttackerStrategy f ∧
    ∀ p : PlaySeq G, game.IsPlay g₀ p → game.IsAttackerConsistentWith f p →
      game.IsMaximalPlay p → game.AttackerWinsPlay p

/-- The attacker wins `game[g₀]` if there exists an attacker winning strategy on `game[g₀]`
(Definition 7). -/
def AttackerWins (game : SimpleGame G) (g₀ : G) : Prop :=
  ∃ f, game.IsAttackerWinningStrategy g₀ f

/-! ### Play Construction, Extension, and Prefix Helpers -/

/-- A position `g` occurs in a play `p`. -/
def OccursInPlay (g : G) : PlaySeq G → Prop
  | .finite path => g ∈ path
  | .infinite seq => ∃ k, seq k = g

/-- A position `g` is reachable in a play of `game[g₀]` consistent with defender strategy `f`
(used in Lemma `\label{succs in play}`). -/
def ReachableConsistent (game : SimpleGame G) (f : List G → Option G) (g₀ g : G) : Prop :=
  ∃ path : List G, game.IsFinitePlay g₀ path ∧ game.IsFiniteConsistent f path ∧
    ∃ hne : path ≠ [], path.getLast hne = g

/-! ### Semantic API for Plays, Strategies, and Reachability -/

/-- Eliminator for `IsStuck`. -/
theorem IsStuck.not_move {game : SimpleGame G} {g g' : G}
    (h : game.IsStuck g) : ¬game.move g g' := h g'

/-- Characterization of `IsStuck`. -/
theorem isStuck_iff {game : SimpleGame G} {g : G} :
    game.IsStuck g ↔ ∀ g', ¬game.move g g' := Iff.rfl

/-- Nonemptiness of a finite play. -/
theorem IsFinitePlay.ne_nil {game : SimpleGame G} {g₀ : G} {path : List G}
    (hp : game.IsFinitePlay g₀ path) : path ≠ [] := hp.1

/-- Legal move step along a finite play. -/
theorem IsFinitePlay.step {game : SimpleGame G} {g₀ : G} {path : List G}
    (hp : game.IsFinitePlay g₀ path) (i : ℕ) (hi : i + 1 < path.length) :
    game.move path[i] path[i + 1] := hp.2.2 i hi

/-- Eliminator for `IsFiniteConsistent`. -/
theorem IsFiniteConsistent.step {game : SimpleGame G} {f : List G → Option G} {path : List G}
    (hc : game.IsFiniteConsistent f path) (i : ℕ) (hi : i + 1 < path.length)
    (hdef : game.isDefender path[i]) (next : G) (hf : f (path.take (i + 1)) = some next) :
    path[i + 1] = next :=
  hc i hi hdef next hf

/-- Characterization of `IsPlay` on finite plays. -/
@[simp]
theorem isPlay_finite_iff {game : SimpleGame G} {g₀ : G} {path : List G} :
    game.IsPlay g₀ (.finite path) ↔ game.IsFinitePlay g₀ path := Iff.rfl

/-- Characterization of `IsConsistentWith` on finite plays. -/
@[simp]
theorem isConsistentWith_finite_iff {game : SimpleGame G} {f : List G → Option G} {path : List G} :
    game.IsConsistentWith f (.finite path) ↔ game.IsFiniteConsistent f path := Iff.rfl

/-- Constructor for `IsDefenderStrategy`. -/
theorem isDefenderStrategy_iff {game : SimpleGame G} {f : List G → Option G} :
    game.IsDefenderStrategy f ↔
      ∀ pref next, f pref = some next →
        ∃ hne : pref ≠ [], game.isDefender (pref.getLast hne) ∧ game.move (pref.getLast hne) next :=
  Iff.rfl

/-- Eliminator for `IsDefenderStrategy`. -/
theorem IsDefenderStrategy.valid {game : SimpleGame G} {f : List G → Option G}
    (hf : game.IsDefenderStrategy f) {pref : List G} {next : G} (h : f pref = some next) :
    ∃ hne : pref ≠ [], game.isDefender (pref.getLast hne) ∧ game.move (pref.getLast hne) next :=
  hf pref next h

/-- Constructor for `IsDefenderWinningStrategy`. -/
theorem IsDefenderWinningStrategy.mk {game : SimpleGame G} {g₀ : G} {f : List G → Option G}
    (hstrat : game.IsDefenderStrategy f)
    (hwins : ∀ path : List G, game.IsFinitePlay g₀ path → game.IsFiniteConsistent f path →
      ∀ (hne : path ≠ []), ¬(game.isDefender (path.getLast hne) ∧
        game.IsStuck (path.getLast hne))) :
    game.IsDefenderWinningStrategy g₀ f := by
  refine ⟨hstrat, fun p hp hc _ ↦ ?_⟩
  cases p with
  | infinite _ => trivial
  | finite path => exact hwins path hp hc

/-- Strategy validity projection of `IsDefenderWinningStrategy`. -/
theorem IsDefenderWinningStrategy.isStrategy {game : SimpleGame G} {g₀ : G}
    {f : List G → Option G} (h : game.IsDefenderWinningStrategy g₀ f) :
    game.IsDefenderStrategy f := h.1

/-- Characterization of `DefenderWins`. -/
theorem defenderWins_iff {game : SimpleGame G} {g₀ : G} :
    game.DefenderWins g₀ ↔ ∃ f, game.IsDefenderWinningStrategy g₀ f := Iff.rfl

/-- Constructor for `DefenderWins`. -/
theorem DefenderWins.mk {game : SimpleGame G} {g₀ : G} {f : List G → Option G}
    (h : game.IsDefenderWinningStrategy g₀ f) : game.DefenderWins g₀ :=
  ⟨f, h⟩

/-- Characterization of `ReachableConsistent`. -/
theorem reachableConsistent_iff {game : SimpleGame G} {f : List G → Option G} {g₀ g : G} :
    game.ReachableConsistent f g₀ g ↔
      ∃ path : List G, game.IsFinitePlay g₀ path ∧ game.IsFiniteConsistent f path ∧
        ∃ hne : path ≠ [], path.getLast hne = g :=
  Iff.rfl

/-- Constructor for `ReachableConsistent`. -/
theorem ReachableConsistent.mk {game : SimpleGame G} {f : List G → Option G} {g₀ g : G}
    (path : List G) (hp : game.IsFinitePlay g₀ path) (hc : game.IsFiniteConsistent f path)
    (hne : path ≠ []) (hlast : path.getLast hne = g) :
    game.ReachableConsistent f g₀ g :=
  ⟨path, hp, hc, hne, hlast⟩

/-- The singleton path `[g₀]` is a finite play of `game[g₀]`. -/
theorem isFinitePlay_singleton (game : SimpleGame G) (g₀ : G) :
    game.IsFinitePlay g₀ [g₀] :=
  ⟨List.cons_ne_nil _ _, rfl, fun _ hi ↦ by simp only [List.length_singleton] at hi; omega⟩

/-- The singleton path `[g₀]` is consistent with any defender strategy `f`. -/
theorem isFiniteConsistent_singleton (game : SimpleGame G) (f : List G → Option G) (g₀ : G) :
    game.IsFiniteConsistent f [g₀] :=
  fun _ hi ↦ by simp only [List.length_singleton] at hi; omega

/-- The initial position `g₀` is reachable in a play consistent with any strategy `f`. -/
theorem reachableConsistent_refl (game : SimpleGame G) (f : List G → Option G) (g₀ : G) :
    game.ReachableConsistent f g₀ g₀ :=
  ⟨[g₀], game.isFinitePlay_singleton g₀, game.isFiniteConsistent_singleton f g₀,
    List.cons_ne_nil _ _, rfl⟩

/-- Helper lemma: index `0` of a finite play is `g₀`. -/
theorem IsFinitePlay.getElem_zero {game : SimpleGame G} {g₀ : G} {path : List G}
    (hp : game.IsFinitePlay g₀ path) :
    path[0]'(by rcases hp with ⟨hne, _, _⟩; exact List.length_pos_of_ne_nil hne) = g₀ := by
  obtain ⟨hne, hhead, _⟩ := hp
  rw [← List.head_eq_getElem_zero]
  exact hhead

/-- Extending a finite play by one legal move produces a finite play. -/
theorem IsFinitePlay.concat {game : SimpleGame G} {g₀ next : G} {path : List G}
    (hp : game.IsFinitePlay g₀ path) (hne : path ≠ [])
    (hmove : game.move (path.getLast hne) next) :
    game.IsFinitePlay g₀ (path ++ [next]) := by
  obtain ⟨_, hhead, hchain⟩ := hp
  refine ⟨List.append_ne_nil_of_left_ne_nil hne [next], ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hne]
    exact hhead
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < path.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hchain i hlt
    · have hi_eq : i = path.length - 1 := by omega
      have := List.length_pos_of_ne_nil hne
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - path.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      have hlast : path[i]'(by omega) = path.getLast hne := by
        simp only [hi_eq, List.getLast_eq_getElem]
      rw [hlast]
      exact hmove

/-- Extending a consistent finite play by a move from an attacker position preserves consistency. -/
theorem IsFiniteConsistent.concat_attacker {game : SimpleGame G} {f : List G → Option G}
    {path : List G} {next : G} (hc : game.IsFiniteConsistent f path)
    (hne : path ≠ []) (hatt : ¬game.isDefender (path.getLast hne)) :
    game.IsFiniteConsistent f (path ++ [next]) := by
  intro i hi hdef nxt hfnxt
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < path.length
  · rw [List.take_append_of_le_length (by omega)] at hfnxt
    rw [List.getElem_append_left (by omega)] at hdef
    rw [List.getElem_append_left hlt]
    exact hc i hlt hdef nxt hfnxt
  · have hi_eq : i = path.length - 1 := by omega
    rw [List.getElem_append_left (by omega)] at hdef
    have hlast : path[i]'(by omega) = path.getLast hne := by
      simp only [hi_eq, List.getLast_eq_getElem]
    rw [hlast] at hdef
    exact absurd hdef hatt

/-- Extending a consistent finite play by a move that agrees with `f` (when `f` is defined)
preserves consistency. -/
theorem IsFiniteConsistent.concat_defender {game : SimpleGame G} {f : List G → Option G}
    {path : List G} {next : G} (hc : game.IsFiniteConsistent f path)
    (hagree : ∀ nxt, f path = some nxt → next = nxt) :
    game.IsFiniteConsistent f (path ++ [next]) := by
  intro i hi hdef nxt hfnxt
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < path.length
  · rw [List.take_append_of_le_length (by omega)] at hfnxt
    rw [List.getElem_append_left (by omega)] at hdef
    rw [List.getElem_append_left hlt]
    exact hc i hlt hdef nxt hfnxt
  · have hi_eq : i + 1 = path.length := by omega
    rw [hi_eq, List.take_left] at hfnxt
    rw [List.getElem_append_right (by omega)]
    have hidx : i + 1 - path.length = 0 := by omega
    simp only [hidx, List.getElem_singleton]
    exact hagree nxt hfnxt

/-- Taking a nonempty prefix of a finite play produces a finite play. -/
theorem IsFinitePlay.take {game : SimpleGame G} {g₀ : G} {path : List G}
    (hp : game.IsFinitePlay g₀ path) {k : ℕ} (hk : k < path.length) :
    game.IsFinitePlay g₀ (path.take (k + 1)) := by
  obtain ⟨hne, hhead, hchain⟩ := hp
  have hne' : path.take (k + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨hne', ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero]
    exact hhead
  · intro i hi
    rw [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take]
    exact hchain i (by omega)

/-- Taking a nonempty prefix of a consistent finite play preserves consistency. -/
theorem IsFiniteConsistent.take {game : SimpleGame G} {f : List G → Option G} {path : List G}
    (hc : game.IsFiniteConsistent f path) {k : ℕ} (hk : k < path.length) :
    game.IsFiniteConsistent f (path.take (k + 1)) := by
  intro i hi hdef nxt hfnxt
  rw [List.length_take] at hi
  rw [List.take_take, Nat.min_eq_left (by omega)] at hfnxt
  rw [List.getElem_take] at hdef ⊢
  exact hc i (by omega) hdef nxt hfnxt

/-- Taking a nonempty prefix of an infinite play produces a finite play. -/
theorem IsInfinitePlay.take {game : SimpleGame G} {g₀ : G} {seq : ωSequence G}
    (hp : game.IsInfinitePlay g₀ seq) (k : ℕ) :
    game.IsFinitePlay g₀ (seq.take (k + 1)) := by
  have hlen := ωSequence.length_take (k + 1) seq
  have hne : seq.take (k + 1) ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  refine ⟨hne, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, ωSequence.take_get]
    exact hp.1
  · intro i hi
    rw [ωSequence.take_get, ωSequence.take_get]
    exact hp.2 i

/-- Taking a nonempty prefix of a consistent infinite play produces a consistent finite play. -/
theorem IsInfiniteConsistent.take {game : SimpleGame G} {f : List G → Option G}
    {seq : ωSequence G} (hc : game.IsInfiniteConsistent f seq) (k : ℕ) :
    game.IsFiniteConsistent f (seq.take (k + 1)) := by
  intro i hi hdef nxt hfnxt
  have hlen := ωSequence.length_take (k + 1) seq
  rw [ωSequence.take_get] at hdef ⊢
  rw [ωSequence.take_take, Nat.min_eq_right (by omega)] at hfnxt
  exact hc i hdef nxt hfnxt

/-- A position occurs in some play of `game[g₀]` consistent with `f` iff it is the last position
of some finite play of `game[g₀]` consistent with `f`. -/
theorem reachableConsistent_iff_exists_play {game : SimpleGame G} {f : List G → Option G}
    {g₀ g : G} :
    game.ReachableConsistent f g₀ g ↔
      ∃ p : PlaySeq G, game.IsPlay g₀ p ∧ game.IsConsistentWith f p ∧ OccursInPlay g p := by
  constructor
  · rintro ⟨path, hp, hc, hne, hlast⟩
    exact ⟨.finite path, hp, hc, hlast ▸ List.getLast_mem hne⟩
  · rintro ⟨p, hp, hc, hocc⟩
    cases p with
    | finite path =>
      obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hocc
      have hne' : path.take (k + 1) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
      refine ⟨path.take (k + 1), hp.take hk, hc.take hk, hne', ?_⟩
      rw [List.getLast_eq_getElem, List.getElem_take]
      have hlen : (path.take (k + 1)).length - 1 = k := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
        omega
      simp only [hlen, hgk]
    | infinite seq =>
      obtain ⟨k, hgk⟩ := hocc
      have hne' : seq.take (k + 1) ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [ωSequence.length_take] at this
        simp at this
      refine ⟨seq.take (k + 1), hp.take k, hc.take k, hne', ?_⟩
      rw [List.getLast_eq_getElem, ωSequence.take_get]
      have hlen : (seq.take (k + 1)).length - 1 = k := by
        rw [ωSequence.length_take]
        omega
      simp only [hlen, hgk]

/-- Under a defender winning strategy `f`, no reachable defender position is stuck. -/
theorem IsDefenderWinningStrategy.not_stuck_of_reachable {game : SimpleGame G}
    {g₀ g : G} {f : List G → Option G}
    (hwin : game.IsDefenderWinningStrategy g₀ f)
    (hreach : game.ReachableConsistent f g₀ g) (hdef : game.isDefender g) :
    ¬game.IsStuck g := by
  intro hstuck
  obtain ⟨path, hp, hc, hne, hlast⟩ := hreach
  have hmax : game.IsMaximalPlay (.finite path) := ⟨hne, hlast ▸ hstuck⟩
  have hdw := hwin.2 (.finite path) hp hc hmax hne
  exact hdw ⟨hlast ▸ hdef, hlast ▸ hstuck⟩

/-! ### Determinacy of Simple Reachability Games (Section 3.1) -/

/-- The attacker attractor (inductive winning region): positions from which the attacker can force
the play into a stuck defender position in finitely many moves. -/
inductive AttackerAttractor (game : SimpleGame G) : G → Prop where
  /-- A defender position whose every legal successor lies in the attacker attractor
  (including all stuck defender positions as base cases). -/
  | defender (g : G) (hd : game.isDefender g)
      (h : ∀ g', game.move g g' → AttackerAttractor game g') :
      AttackerAttractor game g
  /-- An attacker position admitting at least one legal move into the attacker attractor. -/
  | attacker (g : G) (ha : ¬game.isDefender g) (g' : G)
      (hm : game.move g g') (hw : AttackerAttractor game g') :
      AttackerAttractor game g

/-- From any position in `AttackerAttractor`, the attacker has a winning strategy. -/
private theorem attackerWins_of_attackerAttractor {game : SimpleGame G} {g : G}
    (h : game.AttackerAttractor g) : game.AttackerWins g := by
  classical
  induction h with
  | defender g hd _ ih =>
    choose strat hstrat using ih
    let f : List G → Option G := fun pref =>
      match pref with
      | g₁ :: g' :: rest =>
        if hmv : g₁ = g ∧ game.move g g' then strat g' hmv.2 (g' :: rest) else none
      | _ => none
    refine ⟨f, ?_, ?_⟩
    · intro pref next hfn
      cases pref with
      | nil => simp [f] at hfn
      | cons g₁ tl =>
        cases tl with
        | nil => simp [f] at hfn
        | cons g' rest =>
          simp only [f] at hfn
          split_ifs at hfn with hmv
          · obtain ⟨hne', hatt, hmove⟩ := (hstrat g' hmv.2).1 (g' :: rest) next hfn
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · simpa only [List.getLast_cons hne'] using hatt
            · simpa only [List.getLast_cons hne'] using hmove
    · intro p hp hc hmax
      cases p with
      | finite path =>
        obtain ⟨hne, hhead, hchain⟩ := hp
        cases path with
        | nil => exact absurd rfl hne
        | cons g₁ tl =>
          simp only [List.head_cons] at hhead
          subst g₁
          cases tl with
          | nil =>
            obtain ⟨_, hstuck⟩ := hmax
            exact ⟨List.cons_ne_nil _ _, hd, hstuck⟩
          | cons g' rest =>
            have hmv : game.move g g' := hchain 0 (by simp)
            have hp' : game.IsFinitePlay g' (g' :: rest) :=
              ⟨List.cons_ne_nil _ _, rfl, fun i hi ↦ hchain (i + 1) (by simpa using hi)⟩
            have hc' : game.IsFiniteAttackerConsistent (strat g' hmv) (g' :: rest) := by
              intro i hi hatt nxt hfnxt
              have htake : (g :: g' :: rest).take (i + 2) = g :: (g' :: rest).take (i + 1) := rfl
              have hf' : f ((g :: g' :: rest).take (i + 2)) = some nxt := by
                rw [htake, List.take_succ_cons]
                dsimp only [f]
                split_ifs with hcond
                · simpa only [List.take_succ_cons] using hfnxt
                · exact absurd ⟨rfl, hmv⟩ hcond
              exact hc (i + 1) (by simpa using hi) hatt nxt hf'
            have hmax' : game.IsMaximalPlay (.finite (g' :: rest)) := by
              obtain ⟨_, hstuck⟩ := hmax
              rw [List.getLast_cons (List.cons_ne_nil g' rest)] at hstuck
              exact ⟨List.cons_ne_nil _ _, hstuck⟩
            obtain ⟨hne', hdef', hst'⟩ := (hstrat g' hmv).2 (.finite (g' :: rest)) hp' hc' hmax'
            exact ⟨List.cons_ne_nil _ _, by simpa only [List.getLast_cons hne'] using hdef',
              by simpa only [List.getLast_cons hne'] using hst'⟩
      | infinite seq =>
        have hg0 : seq 0 = g := hp.1
        have hmv : game.move g (seq 1) := hg0 ▸ hp.2 0
        have hp' : game.IsInfinitePlay (seq 1) seq.tail := ⟨rfl, fun i ↦ hp.2 (i + 1)⟩
        have hc' : game.IsInfiniteAttackerConsistent (strat (seq 1) hmv) seq.tail := by
          intro i hatt nxt hfnxt
          have htake : seq.take (i + 2) = g :: seq 1 :: seq.tail.tail.take i := by
            rw [ωSequence.take_succ, ωSequence.take_succ]
            exact congrArg₂ List.cons hg0 (congrArg (· :: _) rfl)
          have hf' : f (seq.take (i + 2)) = some nxt := by
            rw [htake]
            dsimp only [f]
            split_ifs with hcond
            · exact hfnxt
            · exact absurd ⟨rfl, hmv⟩ hcond
          exact hc (i + 1) hatt nxt hf'
        exact False.elim ((hstrat (seq 1) hmv).2 (.infinite seq.tail) hp' hc' trivial)
  | attacker g ha g' hm _ ih =>
    obtain ⟨f', hf'⟩ := ih
    let f : List G → Option G := fun pref =>
      match pref with
      | [g₁] => if g₁ = g then some g' else none
      | g₁ :: g₂ :: rest => if g₁ = g ∧ g₂ = g' then f' (g₂ :: rest) else none
      | [] => none
    refine ⟨f, ?_, ?_⟩
    · intro pref next hfn
      cases pref with
      | nil => simp [f] at hfn
      | cons g₁ tl =>
        cases tl with
        | nil =>
          simp only [f] at hfn
          split_ifs at hfn with hg₁
          subst g₁
          simp only [Option.some.injEq] at hfn
          subst next
          exact ⟨List.cons_ne_nil _ _, ha, hm⟩
        | cons g₂ rest =>
          simp only [f] at hfn
          split_ifs at hfn with hcond
          obtain ⟨hne', hatt, hmove⟩ := hf'.1 (g₂ :: rest) next hfn
          refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
          · simpa only [List.getLast_cons hne'] using hatt
          · simpa only [List.getLast_cons hne'] using hmove
    · intro p hp hc hmax
      cases p with
      | finite path =>
        obtain ⟨hne, hhead, hchain⟩ := hp
        cases path with
        | nil => exact absurd rfl hne
        | cons g₁ tl =>
          simp only [List.head_cons] at hhead
          subst g₁
          cases tl with
          | nil =>
            obtain ⟨_, hstuck⟩ := hmax
            exact absurd hm (hstuck g')
          | cons g₂ rest =>
            have hg₂ : g₂ = g' := hc 0 (by simp) ha g' (by simp [f])
            subst g₂
            have hp' : game.IsFinitePlay g' (g' :: rest) :=
              ⟨List.cons_ne_nil _ _, rfl, fun i hi ↦ hchain (i + 1) (by simpa using hi)⟩
            have hc' : game.IsFiniteAttackerConsistent f' (g' :: rest) := by
              intro i hi hatt nxt hfnxt
              have htake : (g :: g' :: rest).take (i + 2) = g :: (g' :: rest).take (i + 1) := rfl
              have hf2 : f ((g :: g' :: rest).take (i + 2)) = some nxt := by
                rw [htake, List.take_succ_cons]
                dsimp only [f]
                split_ifs with hcond
                · simpa only [List.take_succ_cons] using hfnxt
                · exact absurd ⟨rfl, rfl⟩ hcond
              exact hc (i + 1) (by simpa using hi) hatt nxt hf2
            have hmax' : game.IsMaximalPlay (.finite (g' :: rest)) := by
              obtain ⟨_, hstuck⟩ := hmax
              rw [List.getLast_cons (List.cons_ne_nil g' rest)] at hstuck
              exact ⟨List.cons_ne_nil _ _, hstuck⟩
            obtain ⟨hne', hdef', hst'⟩ := hf'.2 (.finite (g' :: rest)) hp' hc' hmax'
            exact ⟨List.cons_ne_nil _ _, by simpa only [List.getLast_cons hne'] using hdef',
              by simpa only [List.getLast_cons hne'] using hst'⟩
      | infinite seq =>
        have hg0 : seq 0 = g := hp.1
        have hg1 : seq 1 = g' := by
          have htake : seq.take 1 = [g] := by rw [ωSequence.take_one, hg0]
          exact hc 0 (hg0 ▸ ha) g' (by rw [htake]; simp [f])
        have hp' : game.IsInfinitePlay g' seq.tail := ⟨hg1, fun i ↦ hp.2 (i + 1)⟩
        have hc' : game.IsInfiniteAttackerConsistent f' seq.tail := by
          intro i hatt nxt hfnxt
          have htail_take : seq.tail.take (i + 1) = g' :: seq.tail.tail.take i := by
            rw [ωSequence.take_succ]
            exact congrArg (· :: _) hg1
          have htake : seq.take (i + 2) = g :: g' :: seq.tail.tail.take i := by
            rw [ωSequence.take_succ, htail_take]
            exact congrArg (· :: _) hg0
          have hf2 : f (seq.take (i + 2)) = some nxt := by
            rw [htake]
            dsimp only [f]
            split_ifs with hcond
            · rw [← htail_take]
              exact hfnxt
            · exact absurd ⟨rfl, rfl⟩ hcond
          exact hc (i + 1) hatt nxt hf2
        exact False.elim (hf'.2 (.infinite seq.tail) hp' hc' trivial)

/-- From any position outside `AttackerAttractor`, the defender has a positional winning
strategy. -/
private theorem defenderWins_of_not_attackerAttractor {game : SimpleGame G} {g₀ : G}
    (h : ¬game.AttackerAttractor g₀) : game.DefenderWins g₀ := by
  classical
  let f : List G → Option G := fun pref =>
    match pref.getLast? with
    | some g =>
      if hcond : game.isDefender g ∧ ∃ g', game.move g g' ∧ ¬game.AttackerAttractor g' then
        some (Classical.choose hcond.2)
      else none
    | none => none
  refine ⟨f, ?_, ?_⟩
  · intro pref next hfn
    cases hlast : pref.getLast? with
    | none => simp [f, hlast] at hfn
    | some g =>
      have hne : pref ≠ [] := by
        intro hemp; simp [hemp] at hlast
      have hgl : pref.getLast hne = g := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      simp only [f, hlast] at hfn
      split_ifs at hfn with hcond
      simp only [Option.some.injEq] at hfn
      subst hfn
      exact ⟨hne, hgl ▸ hcond.1, hgl ▸ (Classical.choose_spec hcond.2).1⟩
  · intro p hp hc hmax
    cases p with
    | infinite _ => trivial
    | finite path =>
      intro hne ⟨hdef, hstuck⟩
      have hinv : ∀ i (hi : i < path.length), ¬game.AttackerAttractor path[i] := by
        intro i
        induction i with
        | zero =>
          intro hi
          rw [hp.getElem_zero]
          exact h
        | succ i ih =>
          intro hi
          have hprev : ¬game.AttackerAttractor path[i] := ih (by omega)
          have hmv : game.move path[i] path[i + 1] := hp.2.2 i hi
          by_cases hdi : game.isDefender path[i]
          · have hex : ∃ g', game.move path[i] g' ∧ ¬game.AttackerAttractor g' := by
              by_contra hall
              push Not at hall
              exact hprev (.defender path[i] hdi hall)
            have hcond : game.isDefender path[i] ∧
                ∃ g', game.move path[i] g' ∧ ¬game.AttackerAttractor g' := ⟨hdi, hex⟩
            have hlast_take : (path.take (i + 1)).getLast? = some path[i] := by
              have hne_t : path.take (i + 1) ≠ [] := by
                intro hemp
                have := congrArg List.length hemp
                simp only [List.length_take, List.length_nil] at this
                omega
              rw [List.getLast?_eq_some_getLast hne_t, List.getLast_eq_getElem, List.getElem_take]
              congr 1
              have hlen : (path.take (i + 1)).length - 1 = i := by
                rw [List.length_take, Nat.min_eq_left (by omega)]
                omega
              simp only [hlen]
            have hf_eq : f (path.take (i + 1)) = some (Classical.choose hcond.2) := by
              dsimp only [f]
              rw [hlast_take]
              dsimp only
              split_ifs
              rfl
            have hstep := hc i hi hdi (Classical.choose hcond.2) hf_eq
            rw [hstep]
            exact (Classical.choose_spec hcond.2).2
          · intro hattr
            exact hprev (.attacker path[i] hdi path[i + 1] hmv hattr)
      have hnot : ¬game.AttackerAttractor (path.getLast hne) := by
        rw [List.getLast_eq_getElem]
        exact hinv (path.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)
      exact hnot (.defender _ hdef (fun g' hmv ↦ absurd hmv (hstuck g')))

/-- Every simple reachability game is determined: either the defender or the attacker has a
winning strategy (Section 3.1). -/
theorem simpleGame_determined (game : SimpleGame G) (g₀ : G) :
    game.DefenderWins g₀ ∨ game.AttackerWins g₀ := by
  by_cases h : game.AttackerAttractor g₀
  · exact Or.inr (attackerWins_of_attackerAttractor h)
  · exact Or.inl (defenderWins_of_not_attackerAttractor h)

/-- Helper: given a defender strategy `fd` and an attacker strategy `fa`, there exists a maximal
play of `game[g₀]` consistent with both `fd` and `fa`. -/
theorem exists_maximalPlay_consistent_both (game : SimpleGame G) (g₀ : G)
    {fd fa : List G → Option G}
    (hfd : game.IsDefenderStrategy fd) (hfa : game.IsAttackerStrategy fa) :
    ∃ p : PlaySeq G, game.IsPlay g₀ p ∧ game.IsConsistentWith fd p ∧
      game.IsAttackerConsistentWith fa p ∧ game.IsMaximalPlay p := by
  classical
  -- Build the step function on finite consistent prefixes: returns `some next` if the last
  -- position is not stuck, honoring `fd` on defender positions and `fa` on attacker positions.
  let nextOf (pref : List G) : Option G :=
    match pref.getLast? with
    | none => none
    | some g =>
      if game.isDefender g then
        match fd pref with
        | some nxt => some nxt
        | none =>
          if h : ∃ g', game.move g g' then some (Classical.choose h) else none
      else
        match fa pref with
        | some nxt => some nxt
        | none =>
          if h : ∃ g', game.move g g' then some (Classical.choose h) else none
  let step : List G → List G := fun pref =>
    match nextOf pref with
    | some nxt => pref ++ [nxt]
    | none => pref
  have hnext_spec : ∀ (pref : List G) (hne : pref ≠ []) (nxt : G),
      nextOf pref = some nxt →
      game.move (pref.getLast hne) nxt ∧
        (game.isDefender (pref.getLast hne) → ∀ x, fd pref = some x → nxt = x) ∧
        (¬game.isDefender (pref.getLast hne) → ∀ x, fa pref = some x → nxt = x) := by
    intro pref hne nxt hnxt
    have hlast_eq : pref.getLast? = some (pref.getLast hne) := List.getLast?_eq_some_getLast hne
    dsimp only [nextOf] at hnxt
    rw [hlast_eq] at hnxt
    dsimp only at hnxt
    by_cases hdef : game.isDefender (pref.getLast hne)
    · simp only [hdef, ↓reduceIte] at hnxt
      cases hfd_eq : fd pref with
      | some nxt' =>
        rw [hfd_eq] at hnxt
        obtain rfl : nxt' = nxt := Option.some.inj hnxt
        obtain ⟨_, _, hmv⟩ := hfd pref nxt' hfd_eq
        exact ⟨hmv, fun _ _ hx ↦ Option.some.inj hx,
          fun hnd ↦ absurd hdef hnd⟩
      | none =>
        rw [hfd_eq] at hnxt
        by_cases hex : ∃ g', game.move (pref.getLast hne) g'
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at hnxt
          rw [← hnxt]
          exact ⟨Classical.choose_spec hex, (fun _ _ hx ↦ nomatch hx),
            fun hnd ↦ absurd hdef hnd⟩
        · simp only [hex, ↓reduceDIte] at hnxt
          cases hnxt
    · simp only [hdef, ↓reduceIte] at hnxt
      cases hfa_eq : fa pref with
      | some nxt' =>
        rw [hfa_eq] at hnxt
        obtain rfl : nxt' = nxt := Option.some.inj hnxt
        obtain ⟨_, _, hmv⟩ := hfa pref nxt' hfa_eq
        exact ⟨hmv, fun hd ↦ absurd hd hdef,
          fun _ _ hx ↦ Option.some.inj hx⟩
      | none =>
        rw [hfa_eq] at hnxt
        by_cases hex : ∃ g', game.move (pref.getLast hne) g'
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at hnxt
          rw [← hnxt]
          exact ⟨Classical.choose_spec hex, fun hd ↦ absurd hd hdef,
            (fun _ _ hx ↦ nomatch hx)⟩
        · simp only [hex, ↓reduceDIte] at hnxt
          cases hnxt
  have hnext_none : ∀ (pref : List G) (hne : pref ≠ []),
      nextOf pref = none → game.IsStuck (pref.getLast hne) := by
    intro pref hne hnone g' hmv
    have hex : ∃ g', game.move (pref.getLast hne) g' := ⟨g', hmv⟩
    have hlast_eq : pref.getLast? = some (pref.getLast hne) := List.getLast?_eq_some_getLast hne
    dsimp only [nextOf] at hnone
    rw [hlast_eq] at hnone
    dsimp only at hnone
    by_cases hdef : game.isDefender (pref.getLast hne)
    · simp only [hdef, ↓reduceIte] at hnone
      cases hfd_eq : fd pref with
      | some _ => rw [hfd_eq] at hnone; cases hnone
      | none =>
        rw [hfd_eq] at hnone
        simp only [hex, ↓reduceDIte] at hnone
        cases hnone
    · simp only [hdef, ↓reduceIte] at hnone
      cases hfa_eq : fa pref with
      | some _ => rw [hfa_eq] at hnone; cases hnone
      | none =>
        rw [hfa_eq] at hnone
        simp only [hex, ↓reduceDIte] at hnone
        cases hnone
  let seqPref : ℕ → List G := Nat.rec [g₀] (fun _ acc ↦ step acc)
  have hseq_zero : seqPref 0 = [g₀] := rfl
  have hseq_succ : ∀ n, seqPref (n + 1) = step (seqPref n) := fun _ ↦ rfl
  have hpref_inv : ∀ n, game.IsFinitePlay g₀ (seqPref n) ∧
      game.IsFiniteConsistent fd (seqPref n) ∧
      game.IsFiniteAttackerConsistent fa (seqPref n) := by
    intro n
    induction n with
    | zero =>
      rw [hseq_zero]
      refine ⟨game.isFinitePlay_singleton g₀, game.isFiniteConsistent_singleton fd g₀, ?_⟩
      intro _ hi
      simp only [List.length_singleton] at hi
      omega
    | succ n ih =>
      obtain ⟨hp, hcd, hca⟩ := ih
      have hne : seqPref n ≠ [] := hp.1
      rw [hseq_succ n]
      dsimp only [step]
      cases hnxt : nextOf (seqPref n) with
      | none => exact ⟨hp, hcd, hca⟩
      | some nxt =>
        obtain ⟨hmv, hfd_ag, hfa_ag⟩ := hnext_spec (seqPref n) hne nxt hnxt
        refine ⟨hp.concat hne hmv, ?_, ?_⟩
        · by_cases hdef : game.isDefender ((seqPref n).getLast hne)
          · exact hcd.concat_defender (hfd_ag hdef)
          · exact hcd.concat_attacker hne hdef
        · intro i hi hatt x hfx
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < (seqPref n).length
          · rw [List.take_append_of_le_length (by omega)] at hfx
            rw [List.getElem_append_left (by omega)] at hatt
            rw [List.getElem_append_left hlt]
            exact hca i hlt hatt x hfx
          · have hi_eq : i = (seqPref n).length - 1 := by omega
            have hpos := List.length_pos_of_ne_nil hne
            rw [List.getElem_append_left (by omega)] at hatt
            have hgl : (seqPref n)[i]'(by omega) = (seqPref n).getLast hne := by
              simp only [hi_eq, List.getLast_eq_getElem]
            rw [hgl] at hatt
            have htake_eq : (seqPref n ++ [nxt]).take (i + 1) = seqPref n := by
              have : i + 1 = (seqPref n).length := by omega
              rw [this, List.take_left]
            rw [htake_eq] at hfx
            rw [List.getElem_append_right (by omega)]
            have hidx : i + 1 - (seqPref n).length = 0 := by omega
            simp only [hidx, List.getElem_singleton]
            exact hfa_ag hatt x hfx
  by_cases hstop : ∃ n, nextOf (seqPref n) = none
  · obtain ⟨n, hn⟩ := hstop
    obtain ⟨hp, hcd, hca⟩ := hpref_inv n
    have hne : seqPref n ≠ [] := hp.1
    exact ⟨.finite (seqPref n), hp, hcd, hca, ⟨hne, hnext_none (seqPref n) hne hn⟩⟩
  · push Not at hstop
    have hlen : ∀ n, (seqPref n).length = n + 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        obtain ⟨nxt, hnxt⟩ := Option.ne_none_iff_exists'.mp (hstop n)
        rw [hseq_succ n]
        simp only [step, hnxt, List.length_append, List.length_singleton, ih]
    have hprefix : ∀ n k, k ≤ n →
        (seqPref n).take (k + 1) = seqPref k := by
      intro n
      induction n with
      | zero =>
        intro k hk
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rw [hseq_zero]
        rfl
      | succ n ih =>
        intro k hk
        by_cases hkn : k ≤ n
        · obtain ⟨nxt, hnxt⟩ := Option.ne_none_iff_exists'.mp (hstop n)
          rw [hseq_succ n]
          simp only [step, hnxt]
          rw [List.take_append_of_le_length (by rw [hlen n]; omega)]
          exact ih k hkn
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          rw [List.take_of_length_le (by rw [hlen (n + 1)])]
    let seq : ωSequence G := ⟨fun i ↦ (seqPref i)[i]'(by rw [hlen i]; omega)⟩
    have hseq_eq : ∀ n i (hi : i ≤ n), seq i = (seqPref n)[i]'(by rw [hlen n]; omega) := by
      intro n i hi
      change (seqPref i)[i]'(by rw [hlen i]; omega) = _
      have htk := hprefix n i hi
      have hget : ((seqPref n).take (i + 1))[i]'(by
          rw [List.length_take, hlen n]; omega) = (seqPref i)[i]'(by rw [hlen i]; omega) := by
        simp only [htk]
      rw [← hget, List.getElem_take]
    have htake_eq : ∀ n, seq.take (n + 1) = seqPref n := by
      intro n
      apply List.ext_getElem
      · rw [ωSequence.length_take, hlen n]
      · intro i hi₁ hi₂
        rw [ωSequence.take_get]
        exact hseq_eq n i (by rw [ωSequence.length_take] at hi₁; omega)
    refine ⟨.infinite seq, ?_, ?_, ?_, trivial⟩
    · refine ⟨?_, fun i ↦ ?_⟩
      · exact (hpref_inv 0).1.getElem_zero
      · rw [hseq_eq (i + 1) i (by omega), hseq_eq (i + 1) (i + 1) le_rfl]
        exact (hpref_inv (i + 1)).1.2.2 i (by have := hlen (i + 1); omega)
    · intro i hdef nxt hfnxt
      rw [htake_eq i] at hfnxt
      rw [hseq_eq (i + 1) i (by omega)] at hdef
      rw [hseq_eq (i + 1) (i + 1) le_rfl]
      exact (hpref_inv (i + 1)).2.1 i (by have := hlen (i + 1); omega) hdef nxt (by
        rw [hprefix (i + 1) i (by omega)]
        exact hfnxt)
    · intro i hatt nxt hfnxt
      rw [htake_eq i] at hfnxt
      rw [hseq_eq (i + 1) i (by omega)] at hatt
      rw [hseq_eq (i + 1) (i + 1) le_rfl]
      exact (hpref_inv (i + 1)).2.2 i (by have := hlen (i + 1); omega) hatt nxt (by
        rw [hprefix (i + 1) i (by omega)]
        exact hfnxt)

/-- Defender and attacker cannot both win the same simple reachability game (Section 3.1). -/
theorem not_defenderWins_and_attackerWins (game : SimpleGame G) (g₀ : G) :
    ¬(game.DefenderWins g₀ ∧ game.AttackerWins g₀) := by
  rintro ⟨⟨fd, hfd⟩, ⟨fa, hfa⟩⟩
  obtain ⟨p, hp, hcd, hca, hmax⟩ :=
    game.exists_maximalPlay_consistent_both g₀ hfd.1 hfa.1
  have hdw := hfd.2 p hp hcd hmax
  have haw := hfa.2 p hp hca hmax
  exact (game.defenderWinsPlay_iff_not_attackerWinsPlay p).mp hdw haw

end SimpleGame

end Papers.arxiv_2108_10492
