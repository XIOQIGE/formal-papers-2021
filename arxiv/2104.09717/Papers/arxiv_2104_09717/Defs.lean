module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karoliina Lehtinen, Paweł Parys, Sven
   Schewe, Dominik Wojtczak, "A Recursive Approach to Solving Parity Games in Quasipolynomial
   Time", arXiv:2104.09717, https://arxiv.org/abs/2104.09717, DOI:
   https://doi.org/10.46298/lmcs-18(1:8)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Iterate

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity Games: Core Definitions

Core definitions for Section 2 (Preliminaries, `main.tex:134-179`) of
Lehtinen, Parys, Schewe, and Wojtczak, *A Recursive Approach to Solving Parity Games
in Quasipolynomial Time* (`arXiv:2104.09717`).

## Main definitions

* `Papers.arxiv_2104_09717.Player`: the two players Even and Odd, with opponent involution
  and priority-parity predicate `Player.hasParity`.
* `Papers.arxiv_2104_09717.ParityGame`: finite loopless total directed graph (`Digraph V`)
  equipped with vertex ownership and positive integer priorities.
* `Papers.arxiv_2104_09717.ParityGame.IsSubgame`, `IsPlay`, `IsFinitePath`,
  `IsStrategy`, `AgreesWithPlay`, `AgreesWithPath`, `PlayWinsFor`, `IsWinningStrategy`,
  `winningRegion`, `IsDominion`: game-theoretic notions on induced subgames.
* `Papers.arxiv_2104_09717.ParityGame.attractor`, `IsClosed`: computable fixed-point
  attractor and player-closed subgames.
-/

public section

namespace Papers.arxiv_2104_09717

/-- The two players in a parity game: Even (`E`) and Odd (`O`). -/
inductive Player : Type
  /-- Player Even, aiming for an even maximal infinitely occurring priority. -/
  | even
  /-- Player Odd, aiming for an odd maximal infinitely occurring priority. -/
  | odd
  deriving DecidableEq, Repr

namespace Player

/-- The opponent `p̄` of a player `p`. -/
@[expose]
def opponent : Player → Player
  | even => odd
  | odd => even

/-- `Player` has two elements. -/
instance instFintype : Fintype Player where
  elems := {even, odd}
  complete p := by cases p <;> simp

/-- `p.hasParity k` holds when priority `k` has the parity of player `p`. -/
@[expose]
def hasParity : Player → ℕ → Prop
  | even, k => Even k
  | odd, k => Odd k

instance instDecidableHasParity (p : Player) (k : ℕ) : Decidable (p.hasParity k) := by
  cases p
  · exact inferInstanceAs (Decidable (Even k))
  · exact inferInstanceAs (Decidable (Odd k))

/-- The opponent of `even` is `odd`. -/
@[simp]
theorem opponent_even : Player.even.opponent = Player.odd := rfl

/-- The opponent of `odd` is `even`. -/
@[simp]
theorem opponent_odd : Player.odd.opponent = Player.even := rfl

/-- `even.hasParity k` holds iff `k` is even. -/
@[simp]
theorem hasParity_even (k : ℕ) : Player.even.hasParity k ↔ Even k := Iff.rfl

/-- `odd.hasParity k` holds iff `k` is odd. -/
@[simp]
theorem hasParity_odd (k : ℕ) : Player.odd.hasParity k ↔ Odd k := Iff.rfl

/-- Applying `opponent` twice returns the same player. -/
@[simp]
theorem opponent_opponent (p : Player) : p.opponent.opponent = p := by
  cases p <;> rfl

/-- A player is distinct from their opponent. -/
@[simp]
theorem opponent_ne (p : Player) : p.opponent ≠ p := by
  cases p <;> decide

/-- A player is distinct from their opponent (symmetric form). -/
@[simp]
theorem ne_opponent (p : Player) : p ≠ p.opponent := by
  cases p <;> decide

/-- `opponent` is injective. -/
theorem opponent_injective : Function.Injective opponent := by
  intro p q h
  have := congrArg opponent h
  simpa using this

/-- Every player is either `p` or `p.opponent`. -/
theorem eq_or_eq_opponent (p q : Player) : q = p ∨ q = p.opponent := by
  cases p <;> cases q <;> simp [opponent]

/-- A priority belongs to the opponent's parity iff it does not belong to `p`'s parity. -/
theorem hasParity_opponent_iff (p : Player) (k : ℕ) :
    p.opponent.hasParity k ↔ ¬ p.hasParity k := by
  cases p with
  | even => exact Nat.not_even_iff_odd.symm
  | odd =>
    change Even k ↔ ¬ Odd k
    rw [← Nat.not_even_iff_odd, not_not]

/-- Decrementing a positive priority flips its parity to the opponent. -/
theorem hasParity_sub_one {p : Player} {d : ℕ} (hd : 1 ≤ d) (hp : p.hasParity d) :
    p.opponent.hasParity (d - 1) := by
  rw [hasParity_opponent_iff]
  cases p with
  | even =>
    obtain ⟨k, hk⟩ := hp
    rintro ⟨m, hm⟩
    omega
  | odd =>
    obtain ⟨k, hk⟩ := hp
    rintro ⟨m, hm⟩
    omega

end Player

/-- A parity game graph `𝒢 = (V, V_E, E, π)` (`main.tex:137-141`): a directed graph `Digraph V`
without self-loops in which every vertex has at least one successor, together with vertex ownership
and positive integer priorities. -/
@[ext]
structure ParityGame (V : Type*) where
  /-- The underlying directed graph `(V, E)`. -/
  graph : Digraph V
  /-- Partition of vertices between Even (`even`) and Odd (`odd`). -/
  owner : V → Player
  /-- Priority assignment `π : V → ℕ`. -/
  priority : V → ℕ
  /-- Self-loops are forbidden (`main.tex:141`). -/
  loopless : ∀ v, ¬ graph.Adj v v
  /-- Every vertex has at least one outgoing edge (`main.tex:138`). -/
  total : ∀ v, ∃ w, graph.Adj v w
  /-- Priorities are positive integers (`main.tex:139`). -/
  priority_pos : ∀ v, 1 ≤ priority v

namespace ParityGame

section Core

variable {V : Type*} (game : ParityGame V)

/-- A finite vertex set `G` induces a valid subgame when every vertex in `G` has a successor
in `G` (`main.tex:161-163`). -/
def IsSubgame (G : Finset V) : Prop :=
  ∀ v ∈ G, ∃ w ∈ G, game.graph.Adj v w

/-- Unfolding characterization of `IsSubgame`. -/
theorem isSubgame_iff {G : Finset V} :
    game.IsSubgame G ↔ ∀ v ∈ G, ∃ w ∈ G, game.graph.Adj v w :=
  Iff.rfl

/-- Every vertex in a valid subgame has an outgoing neighbor inside the subgame. -/
theorem IsSubgame.exists_succ {game : ParityGame V} {G : Finset V}
    (hG : game.IsSubgame G) {v : V} (hv : v ∈ G) :
    ∃ w ∈ G, game.graph.Adj v w :=
  hG v hv

/-- The empty vertex set induces a valid subgame. -/
theorem isSubgame_empty : game.IsSubgame ∅ := by
  intro v hv
  exact (Finset.notMem_empty v hv).elim

/-- The full vertex set `Finset.univ` induces a valid subgame. -/
theorem isSubgame_univ [Fintype V] : game.IsSubgame Finset.univ := by
  intro v _
  obtain ⟨w, hw⟩ := game.total v
  exact ⟨w, Finset.mem_univ w, hw⟩

/-- Because self-loops are forbidden, no valid subgame has cardinality `1` (`main.tex:580`). -/
theorem card_ne_one_of_isSubgame {G : Finset V} (hG : game.IsSubgame G) : G.card ≠ 1 := by
  intro hcard
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  rw [hv] at hG
  obtain ⟨w, hw, hadj⟩ := hG v (Finset.mem_singleton_self v)
  rw [Finset.mem_singleton] at hw
  rw [hw] at hadj
  exact game.loopless v hadj

/-- Every nonempty valid subgame has at least two vertices. -/
theorem two_le_card_of_isSubgame_nonempty {G : Finset V} (hG : game.IsSubgame G)
    (hne : G.Nonempty) : 2 ≤ G.card := by
  have hpos : 0 < G.card := Finset.card_pos.mpr hne
  have hne1 : G.card ≠ 1 := game.card_ne_one_of_isSubgame hG
  omega

/-- If all priorities in `G` are at most `0`, then `G` is empty (`main.tex:380, 572`). -/
theorem eq_empty_of_priority_le_zero {G : Finset V} (h : ∀ v ∈ G, game.priority v ≤ 0) :
    G = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have h1 := game.priority_pos v
  have h0 := h v hv
  omega

/-- An infinite play in a subgame `G` (`main.tex:144`). -/
structure IsPlay (G : Finset V) (ρ : ℕ → V) : Prop where
  /-- Every vertex of the play lies in `G`. -/
  mem : ∀ i, ρ i ∈ G
  /-- Consecutive vertices are joined by a directed edge. -/
  adj : ∀ i, game.graph.Adj (ρ i) (ρ (i + 1))

/-- The finite prefix `ρ[0, j]` of length `j + 1` of an infinite play `ρ` (`main.tex:146`). -/
@[expose]
def playPrefix (ρ : ℕ → V) (j : ℕ) : List V :=
  List.ofFn (fun i : Fin (j + 1) ↦ ρ i)

/-- The length of `playPrefix ρ j` is `j + 1`. -/
@[simp]
theorem playPrefix_length (ρ : ℕ → V) (j : ℕ) : (playPrefix ρ j).length = j + 1 := by
  simp [playPrefix]

/-- `playPrefix ρ j` is never empty. -/
@[simp]
theorem playPrefix_ne_nil (ρ : ℕ → V) (j : ℕ) : playPrefix ρ j ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

/-- The head of `playPrefix ρ j` is `ρ 0`. -/
@[simp]
theorem playPrefix_head? (ρ : ℕ → V) (j : ℕ) : (playPrefix ρ j).head? = some (ρ 0) := by
  simp [playPrefix]

/-- The last element of `playPrefix ρ j` is `ρ j`. -/
@[simp]
theorem playPrefix_getLast (ρ : ℕ → V) (j : ℕ) :
    (playPrefix ρ j).getLast (playPrefix_ne_nil ρ j) = ρ j := by
  rw [List.getLast_eq_getElem]
  simp only [playPrefix, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]

/-- Recursion equation for `playPrefix` at `j + 1`. -/
theorem playPrefix_succ (ρ : ℕ → V) (j : ℕ) :
    playPrefix ρ (j + 1) = playPrefix ρ j ++ [ρ (j + 1)] := by
  apply List.ext_getElem
  · simp [playPrefix]
  · intro i hi₁ hi₂
    simp only [playPrefix, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.getElem_singleton]
    split_ifs with h
    · rfl
    · have : i = j + 1 := by
        simp only [playPrefix_length] at hi₁
        omega
      subst this
      rfl

/-- `playPrefix ρ 0 = [ρ 0]`. -/
@[simp]
theorem playPrefix_zero (ρ : ℕ → V) : playPrefix ρ 0 = [ρ 0] := by
  simp [playPrefix]

/-- Element lookup in `playPrefix ρ j` returns `ρ i`. -/
@[simp]
theorem playPrefix_getElem (ρ : ℕ → V) (j i : ℕ) (hi : i < (playPrefix ρ j).length) :
    (playPrefix ρ j)[i] = ρ i := by
  simp only [playPrefix, List.getElem_ofFn]

/-- Safe element lookup `playPrefix ρ j` at `i ≤ j` returns `some (ρ i)`. -/
theorem playPrefix_getElem?_eq_some {ρ : ℕ → V} {j i : ℕ} (hi : i ≤ j) :
    (playPrefix ρ j)[i]? = some (ρ i) := by
  have hlt : i < (playPrefix ρ j).length := by
    rw [playPrefix_length]
    omega
  rw [List.getElem?_eq_getElem hlt, playPrefix_getElem]

/-- Membership characterization for `playPrefix ρ j`. -/
theorem mem_playPrefix_iff {ρ : ℕ → V} {j : ℕ} {v : V} :
    v ∈ playPrefix ρ j ↔ ∃ i ≤ j, ρ i = v := by
  rw [playPrefix, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, Nat.lt_succ_iff.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩

/-- Taking the first `k + 1` elements of `playPrefix ρ j` yields `playPrefix ρ k` for `k ≤ j`. -/
theorem playPrefix_take {ρ : ℕ → V} {j k : ℕ} (hk : k ≤ j) :
    (playPrefix ρ j).take (k + 1) = playPrefix ρ k := by
  apply List.ext_getElem
  · simp only [List.length_take, playPrefix_length]
    omega
  · intro i hi₁ hi₂
    simp only [List.getElem_take, playPrefix_getElem]

/-- Dropping the first `t` elements of `playPrefix ρ (k + t)` shifts the play by `t`. -/
theorem playPrefix_drop (ρ : ℕ → V) (t k : ℕ) :
    (playPrefix ρ (k + t)).drop t = playPrefix (fun i ↦ ρ (i + t)) k := by
  apply List.ext_getElem
  · simp only [List.length_drop, playPrefix_length]
    omega
  · intro i hi₁ hi₂
    simp only [List.getElem_drop, playPrefix_getElem]
    congr 1
    omega

/-- A finite nonempty path in subgame `G` starting at vertex `v₀` (`main.tex:150`). -/
structure IsFinitePath (G : Finset V) (v₀ : V) (hist : List V) : Prop where
  /-- The path is nonempty. -/
  ne_nil : hist ≠ []
  /-- The path starts at `v₀`. -/
  head_eq : hist.head? = some v₀
  /-- Every vertex on the path belongs to `G`. -/
  mem : ∀ v ∈ hist, v ∈ G
  /-- Consecutive vertices on the path are connected by directed edges. -/
  isChain : hist.IsChain game.graph.Adj

/-- Every prefix of a play in `G` starting at `v₀` is a finite path in `G` starting at `v₀`. -/
theorem isFinitePath_playPrefix {G : Finset V} {ρ : ℕ → V} (hρ : game.IsPlay G ρ) (j : ℕ) :
    game.IsFinitePath G (ρ 0) (playPrefix ρ j) := by
  refine ⟨playPrefix_ne_nil ρ j, playPrefix_head? ρ j, ?_, ?_⟩
  · intro v hv
    rw [playPrefix, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    exact hρ.mem i
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [playPrefix, List.getElem_ofFn]
    exact hρ.adj i

/-- Appending a valid successor to a finite path produces a finite path. -/
theorem IsFinitePath.append_singleton {game : ParityGame V} {G : Finset V} {v₀ w : V}
    {hist : List V} (hpath : game.IsFinitePath G v₀ hist) (hwG : w ∈ G)
    (hadj : game.graph.Adj (hist.getLast hpath.ne_nil) w) :
    game.IsFinitePath G v₀ (hist ++ [w]) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · cases hist with
    | nil => exact (hpath.ne_nil rfl).elim
    | cons a l => simpa using hpath.head_eq
  · intro v hv
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hpath.mem v hv
    · exact hwG
  · rw [List.isChain_append]
    refine ⟨hpath.isChain, List.isChain_singleton w, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hpath.ne_nil] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hadj

/-- A valid history-dependent strategy from `v₀` for player `p` in subgame `G`
(`main.tex:148-152`). -/
def IsStrategy (p : Player) (G : Finset V) (v₀ : V) (σ : List V → V) : Prop :=
  ∀ hist, (hpath : game.IsFinitePath G v₀ hist) →
    game.owner (hist.getLast hpath.ne_nil) = p →
      σ hist ∈ G ∧ game.graph.Adj (hist.getLast hpath.ne_nil) (σ hist)

/-- Unfolding characterization of `IsStrategy`. -/
theorem isStrategy_iff {p : Player} {G : Finset V} {v₀ : V} {σ : List V → V} :
    game.IsStrategy p G v₀ σ ↔
      ∀ hist, (hpath : game.IsFinitePath G v₀ hist) →
        game.owner (hist.getLast hpath.ne_nil) = p →
          σ hist ∈ G ∧ game.graph.Adj (hist.getLast hpath.ne_nil) (σ hist) :=
  Iff.rfl

/-- Applying a valid strategy at a finite path ending at a vertex owned by `p`. -/
theorem IsStrategy.step {game : ParityGame V} {p : Player} {G : Finset V} {v₀ : V}
    {σ : List V → V} (hσ : game.IsStrategy p G v₀ σ) {hist : List V}
    (hpath : game.IsFinitePath G v₀ hist) (ho : game.owner (hist.getLast hpath.ne_nil) = p) :
    σ hist ∈ G ∧ game.graph.Adj (hist.getLast hpath.ne_nil) (σ hist) :=
  hσ hist hpath ho

/-- A play `ρ` in `G` agrees with strategy `σ` for player `p` from `v₀` (`main.tex:153`). -/
structure AgreesWithPlay (p : Player) (G : Finset V) (v₀ : V) (σ : List V → V)
    (ρ : ℕ → V) : Prop where
  /-- `ρ` is a valid play in `G`. -/
  isPlay : game.IsPlay G ρ
  /-- `ρ` starts at `v₀`. -/
  start : ρ 0 = v₀
  /-- Whenever `ρ i` belongs to `p`, the next vertex follows `σ`. -/
  step : ∀ i, game.owner (ρ i) = p → ρ (i + 1) = σ (playPrefix ρ i)

/-- A finite path agrees with strategy `σ` when it is a prefix of some infinite play agreeing
with `σ` (`main.tex:154`). -/
def AgreesWithPath (p : Player) (G : Finset V) (v₀ : V) (σ : List V → V) (hist : List V) : Prop :=
  ∃ ρ, game.AgreesWithPlay p G v₀ σ ρ ∧ ∃ j, playPrefix ρ j = hist

/-- Unfolding characterization of `AgreesWithPath`. -/
theorem agreesWithPath_iff_exists {p : Player} {G : Finset V} {v₀ : V} {σ : List V → V}
    {hist : List V} :
    game.AgreesWithPath p G v₀ σ hist ↔
      ∃ ρ, game.AgreesWithPlay p G v₀ σ ρ ∧ ∃ j, playPrefix ρ j = hist :=
  Iff.rfl

/-- The set of priorities occurring infinitely often along an infinite play `ρ` (`main.tex:145`). -/
def infOftenPriorities (ρ : ℕ → V) : Set ℕ :=
  {k | ∀ N, ∃ i ≥ N, game.priority (ρ i) = k}

/-- Membership characterization for `infOftenPriorities`. -/
theorem mem_infOftenPriorities_iff {ρ : ℕ → V} {k : ℕ} :
    k ∈ game.infOftenPriorities ρ ↔ ∀ N, ∃ i ≥ N, game.priority (ρ i) = k :=
  Iff.rfl

/-- A play `ρ` is winning for player `p` when the highest priority occurring infinitely often on `ρ`
has `p`'s parity (`main.tex:145`). -/
def PlayWinsFor (p : Player) (ρ : ℕ → V) : Prop :=
  ∃ k, k ∈ game.infOftenPriorities ρ ∧
    (∀ k' ∈ game.infOftenPriorities ρ, k' ≤ k) ∧ p.hasParity k

/-- Unfolding characterization of `PlayWinsFor`. -/
theorem playWinsFor_iff {p : Player} {ρ : ℕ → V} :
    game.PlayWinsFor p ρ ↔
      ∃ k, k ∈ game.infOftenPriorities ρ ∧
        (∀ k' ∈ game.infOftenPriorities ρ, k' ≤ k) ∧ p.hasParity k :=
  Iff.rfl

/-- Every play inside a finite subgame visits some priority infinitely often. -/
theorem infOftenPriorities_nonempty {G : Finset V} {ρ : ℕ → V} (hρ : ∀ i, ρ i ∈ G) :
    (game.infOftenPriorities ρ).Nonempty := by
  classical
  obtain ⟨⟨v, hvG⟩, hinf⟩ := Finite.exists_infinite_fiber (fun i : ℕ ↦ (⟨ρ i, hρ i⟩ : G))
  refine ⟨game.priority v, fun N ↦ ?_⟩
  have hset : Set.Infinite ((fun i : ℕ ↦ (⟨ρ i, hρ i⟩ : G)) ⁻¹' {⟨v, hvG⟩}) :=
    Set.infinite_coe_iff.mp hinf
  have hnsub : ¬ (((fun i : ℕ ↦ (⟨ρ i, hρ i⟩ : G)) ⁻¹' {⟨v, hvG⟩}) ⊆ ↑(Finset.range N)) :=
    fun h ↦ hset ((Finset.finite_toSet (Finset.range N)).subset h)
  obtain ⟨i, hi, hnot⟩ := Set.not_subset.mp hnsub
  rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
  refine ⟨i, hnot, ?_⟩
  have hEq : (⟨ρ i, hρ i⟩ : G) = ⟨v, hvG⟩ := hi
  exact congrArg game.priority (congrArg Subtype.val hEq)

/-- Every priority occurring infinitely often along a play in `G` lies in
`G.image game.priority`. -/
theorem infOftenPriorities_subset_image {G : Finset V} {ρ : ℕ → V} (hρ : ∀ i, ρ i ∈ G) :
    game.infOftenPriorities ρ ⊆ ↑(G.image game.priority) := by
  intro k hk
  obtain ⟨i, _, hi⟩ := hk 0
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨ρ i, hρ i, hi⟩

/-- Every play in a finite subgame has a maximum infinitely occurring priority. -/
theorem exists_max_infOftenPriority {G : Finset V} {ρ : ℕ → V} (hρ : ∀ i, ρ i ∈ G) :
    ∃ k, k ∈ game.infOftenPriorities ρ ∧ ∀ k' ∈ game.infOftenPriorities ρ, k' ≤ k := by
  classical
  let S : Finset ℕ := (G.image game.priority).filter (fun k ↦ k ∈ game.infOftenPriorities ρ)
  obtain ⟨k₀, hk₀⟩ := game.infOftenPriorities_nonempty hρ
  have hne : S.Nonempty := by
    refine ⟨k₀, Finset.mem_filter.mpr ⟨?_, hk₀⟩⟩
    exact Finset.mem_coe.mp (game.infOftenPriorities_subset_image hρ hk₀)
  refine ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  intro k' hk'
  apply Finset.le_max'
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_coe.mp (game.infOftenPriorities_subset_image hρ hk'), hk'⟩

/-- In a finite subgame, a play wins for the opponent iff it does not win for `p`. -/
theorem playWinsFor_opponent_iff {G : Finset V} {ρ : ℕ → V} (hρ : ∀ i, ρ i ∈ G) (p : Player) :
    game.PlayWinsFor p.opponent ρ ↔ ¬ game.PlayWinsFor p ρ := by
  constructor
  · rintro ⟨k₁, hk₁, hmax₁, hpar₁⟩ ⟨k₂, hk₂, hmax₂, hpar₂⟩
    have heq : k₁ = k₂ := le_antisymm (hmax₂ k₁ hk₁) (hmax₁ k₂ hk₂)
    subst heq
    exact (Player.hasParity_opponent_iff p k₁).mp hpar₁ hpar₂
  · intro hnot
    obtain ⟨k, hk, hmax⟩ := game.exists_max_infOftenPriority hρ
    refine ⟨k, hk, hmax, (Player.hasParity_opponent_iff p k).mpr ?_⟩
    intro hp
    exact hnot ⟨k, hk, hmax, hp⟩

/-- Shifting a play by a finite offset does not change its infinitely occurring priorities. -/
theorem infOftenPriorities_shift (ρ : ℕ → V) (m : ℕ) :
    game.infOftenPriorities (fun i ↦ ρ (i + m)) = game.infOftenPriorities ρ := by
  ext k
  constructor
  · intro hk N
    obtain ⟨i, hi, hpi⟩ := hk N
    exact ⟨i + m, by omega, hpi⟩
  · intro hk N
    obtain ⟨i, hi, hpi⟩ := hk (N + m)
    refine ⟨i - m, by omega, ?_⟩
    have : i - m + m = i := by omega
    simpa [this] using hpi

/-- Winning a play is invariant under shifting by a finite prefix. -/
theorem playWinsFor_shift (p : Player) (ρ : ℕ → V) (m : ℕ) :
    game.PlayWinsFor p (fun i ↦ ρ (i + m)) ↔ game.PlayWinsFor p ρ := by
  simp only [PlayWinsFor, infOftenPriorities_shift]

/-- A winning strategy from `v₀` for player `p` in subgame `G` (`main.tex:155`). -/
structure IsWinningStrategy (p : Player) (G : Finset V) (v₀ : V) (σ : List V → V) : Prop where
  /-- `σ` is a valid strategy in `G`. -/
  isStrategy : game.IsStrategy p G v₀ σ
  /-- Every play agreeing with `σ` wins for `p`. -/
  wins : ∀ ρ, game.AgreesWithPlay p G v₀ σ ρ → game.PlayWinsFor p ρ

/-- The winning region of player `p` in subgame `G` (`main.tex:158`). -/
noncomputable def winningRegion (p : Player) (G : Finset V) : Finset V :=
  let _ := Classical.decPred (fun v ↦ ∃ σ, game.IsWinningStrategy p G v σ)
  G.filter (fun v ↦ ∃ σ, game.IsWinningStrategy p G v σ)

/-- Membership characterization for `winningRegion`. -/
theorem mem_winningRegion_iff (p : Player) (G : Finset V) (v : V) :
    v ∈ game.winningRegion p G ↔ v ∈ G ∧ ∃ σ, game.IsWinningStrategy p G v σ := by
  classical
  simp [winningRegion]

/-- The winning region is a subset of the subgame. -/
theorem winningRegion_subset (p : Player) (G : Finset V) : game.winningRegion p G ⊆ G := by
  intro v hv
  exact (game.mem_winningRegion_iff p G v).mp hv |>.1

/-- A dominion `D` of player `p` in subgame `G` (`main.tex:167-168`): `D ⊆ G` and from every
`v ∈ D`, player `p` has a winning strategy in `G` whose agreeing plays all stay forever in `D`. -/
structure IsDominion (p : Player) (G D : Finset V) : Prop where
  /-- The dominion is a subset of `G`. -/
  subset : D ⊆ G
  /-- From every vertex in `D`, player `p` has a winning strategy staying inside `D`. -/
  exists_strategy : ∀ v ∈ D, ∃ σ, game.IsWinningStrategy p G v σ ∧
    ∀ ρ, game.AgreesWithPlay p G v σ ρ → ∀ i, ρ i ∈ D

/-- The empty set is a dominion of any player in any subgame. -/
theorem isDominion_empty (p : Player) (G : Finset V) : game.IsDominion p G ∅ :=
  ⟨Finset.empty_subset G, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩

/-- One step of the `p`-attractor operator in subgame `G`. -/
def attrStep [DecidableEq V] [DecidableRel game.graph.Adj]
    (p : Player) (G A : Finset V) : Finset V :=
  A ∪ G.filter (fun v ↦
    (game.owner v = p ∧ ∃ w ∈ A, game.graph.Adj v w) ∨
    (game.owner v = p.opponent ∧ ∀ w ∈ G, game.graph.Adj v w → w ∈ A))

/-- Membership characterization for `attrStep`. -/
theorem mem_attrStep_iff [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G A : Finset V} {v : V} :
    v ∈ game.attrStep p G A ↔
      v ∈ A ∨ (v ∈ G ∧
        ((game.owner v = p ∧ ∃ w ∈ A, game.graph.Adj v w) ∨
         (game.owner v = p.opponent ∧ ∀ w ∈ G, game.graph.Adj v w → w ∈ A))) := by
  simp [attrStep]

/-- The `p`-attractor `Attr_p(S, G)` of `S` in subgame `G` (`main.tex:170-171`), computed as the
least fixed point of `attrStep p G` starting from `S ∩ G`. -/
def attractor [DecidableEq V] [DecidableRel game.graph.Adj]
    (p : Player) (S G : Finset V) : Finset V :=
  (game.attrStep p G)^[G.card] (S ∩ G)

/-- Characterization of `attractor` as the `G.card`-fold iterate of `attrStep`. -/
theorem attractor_eq_iterate [DecidableEq V] [DecidableRel game.graph.Adj]
    (p : Player) (S G : Finset V) :
    game.attractor p S G = (game.attrStep p G)^[G.card] (S ∩ G) := by
  rfl

/-- A subset `S ⊆ G` is `p`-closed in subgame `G` when `Attr_{p̄}(G \ S, G) = G \ S`
(`main.tex:172`). -/
structure IsClosed [DecidableEq V] [DecidableRel game.graph.Adj]
    (p : Player) (G S : Finset V) : Prop where
  /-- `S` is a subset of `G`. -/
  subset : S ⊆ G
  /-- The complement `G \ S` is invariant under the opponent's attractor. -/
  attractor_sdiff : game.attractor p.opponent (G \ S) G = G \ S

/-- Total number of directed edges in the parity game (`m` in Theorems 1 and 2). -/
def edgeCount [Fintype V] [DecidableRel game.graph.Adj] : ℕ :=
  ∑ v : V, (Finset.univ.filter (fun w ↦ game.graph.Adj v w)).card

/-- Expansion of `edgeCount` as the sum of out-degrees. -/
theorem edgeCount_eq_sum [Fintype V] [DecidableRel game.graph.Adj] :
    game.edgeCount = ∑ v : V, (Finset.univ.filter (fun w ↦ game.graph.Adj v w)).card := by
  rfl

/-- Because every vertex has at least one successor, `|V| ≤ m`. -/
theorem card_le_edgeCount [Fintype V] [DecidableRel game.graph.Adj] :
    Fintype.card V ≤ game.edgeCount := by
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, (Finset.univ.filter (fun w ↦ game.graph.Adj v w)).card := by
      apply Finset.sum_le_sum
      intro v _
      obtain ⟨w, hw⟩ := game.total v
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

/-- In a simple directed graph on `n` vertices, `m ≤ n²`. -/
theorem edgeCount_le_card_sq [Fintype V] [DecidableRel game.graph.Adj] :
    game.edgeCount ≤ Fintype.card V ^ 2 := by
  calc
    game.edgeCount = ∑ v : V, (Finset.univ.filter (fun w ↦ game.graph.Adj v w)).card := rfl
    _ ≤ ∑ _v : V, Fintype.card V := by
      apply Finset.sum_le_sum
      intro v _
      exact (Finset.card_filter_le _ _).trans (by simp)
    _ = Fintype.card V ^ 2 := by simp [sq]

end Core

end ParityGame

end Papers.arxiv_2104_09717
