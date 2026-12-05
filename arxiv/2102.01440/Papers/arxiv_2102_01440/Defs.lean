module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Lapauw, Maurice Bruynooghe, Marc
   Denecker, "Justifications and a Reconstruction of Parity Game Solving Algorithms",
   arXiv:2102.01440v1, https://arxiv.org/abs/2102.01440v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Parity Games and Parametrized Parity Games

This module formalizes Section 3 (`sec:ppg`) of Ruben Lapauw, Maurice Bruynooghe, and Marc
Denecker, *Justifications and a Reconstruction of Parity Game Solving Algorithms*
(`arXiv:2102.01440v1`).

## Main definitions

- `Papers.arxiv_2102_01440.Player`: the two players Even (`0`) and Odd (`1`), with opponent
  involution and priority-winner map `n ↦ n mod 2`.
- `Papers.arxiv_2102_01440.ParityGame`: a parity game `PG = (V, E, O, Pr)` over a `Digraph V`
  without dead ends.
- `Papers.arxiv_2102_01440.ParityGame.playWinner`: the winner of an infinite play in a finite
  parity game, defined as the winner of the highest priority occurring infinitely often.
- `Papers.arxiv_2102_01440.Strategy`: a memoryless strategy (partial function on nodes owned
  by `α` selecting valid moves).
- `Papers.arxiv_2102_01440.ParamParityGame` (Definition `def:ppg`): a parametrized parity game
  `PG_P = (PG, P)` together with finite/infinite plays (`PPGPlay`), winning strategies, and
  solutions.
- `Papers.arxiv_2102_01440.ParamParityGame.toParityGame`: the reduction of a parametrized
  parity game to an equivalent standard parity game.

## Main results

- `Papers.arxiv_2102_01440.ParityGame.maxInfPriority_eq_iff`: characterization of the highest
  priority occurring infinitely often on a play, and equivalence to the tail-maximum limit.
- `Papers.arxiv_2102_01440.ParamParityGame.isWinningStrategy_iff_liftStrategy` and
  `hasWinningStrategy_iff_toParityGame`: a strategy wins from `v` in `PG_P` if and only if its
  extension wins from `v` in the reduced standard parity game `PG_P.toParityGame`.
- `Papers.arxiv_2102_01440.ParamParityGame.ofTotalParams_isSolution`: total parameter
  assignments give trivial PPGs whose winning function is the parameter assignment itself.
-/

public section

namespace Papers.arxiv_2102_01440

universe u

/-- The two players in a parity game: `even` (player 0) and `odd` (player 1). -/
inductive Player : Type
  | even : Player
  | odd : Player
  deriving DecidableEq, Repr

namespace Player

instance : Inhabited Player := ⟨.even⟩

instance : Fintype Player where
  elems := {.even, .odd}
  complete x := by cases x <;> simp

/-- The opponent `ᾱ` of player `α`. -/
@[expose] def opponent : Player → Player
  | .even => .odd
  | .odd => .even

/-- The winner `(n mod 2)` of priority `n : ℕ`. -/
@[expose] def ofPriority (n : ℕ) : Player :=
  if n % 2 = 0 then .even else .odd

/-- Numeric encoding `0` for Even and `1` for Odd. -/
@[expose] def toNat : Player → ℕ
  | .even => 0
  | .odd => 1

@[simp] theorem opponent_even : opponent .even = .odd := rfl

@[simp] theorem opponent_odd : opponent .odd = .even := rfl

@[simp] theorem opponent_opponent (α : Player) : α.opponent.opponent = α := by
  cases α <;> rfl

theorem opponent_ne (α : Player) : α.opponent ≠ α := by
  cases α <;> decide

theorem ne_opponent (α : Player) : α ≠ α.opponent :=
  (opponent_ne α).symm

theorem eq_or_eq_opponent (α β : Player) : β = α ∨ β = α.opponent := by
  cases α <;> cases β <;> simp

theorem eq_opponent_of_ne {α β : Player} (h : β ≠ α) : β = α.opponent := by
  cases α <;> cases β <;> simp_all

theorem ne_of_eq_opponent {α β : Player} (h : β = α.opponent) : β ≠ α := by
  rw [h]
  exact opponent_ne α

@[simp] theorem ofPriority_zero : ofPriority 0 = .even := rfl

@[simp] theorem ofPriority_one : ofPriority 1 = .odd := rfl

@[simp] theorem ofPriority_toNat (α : Player) : ofPriority α.toNat = α := by
  cases α <;> rfl

theorem ofPriority_eq_even_iff (n : ℕ) : ofPriority n = .even ↔ n % 2 = 0 := by
  unfold ofPriority
  split_ifs with h <;> simp [h]

theorem ofPriority_eq_odd_iff (n : ℕ) : ofPriority n = .odd ↔ n % 2 = 1 := by
  unfold ofPriority
  split_ifs with h
  · simp [h]
  · simp only [true_iff]
    omega

theorem ofPriority_succ (n : ℕ) : ofPriority (n + 1) = (ofPriority n).opponent := by
  unfold ofPriority
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · omega

end Player

/-- A parity game `PG = (V, E, O, Pr)` on a directed graph `(V, E)` without dead ends. -/
@[ext] structure ParityGame (V : Type u) where
  /-- The underlying directed game graph `(V, E)`. -/
  graph : Digraph V
  /-- The owner function `O : V → {0, 1}`. -/
  owner : V → Player
  /-- The priority function `Pr : V → ℕ`. -/
  priority : V → ℕ
  /-- Every node has at least one outgoing move. -/
  hasMove : ∀ v : V, ∃ w : V, graph.Adj v w

namespace ParityGame

variable {V : Type u} (PG : ParityGame V)

/-- The set `O_α` of nodes owned by player `α`. -/
def ownedBy (α : Player) : Set V :=
  { v | PG.owner v = α }

/-- An infinite sequence of nodes `π` is a play in `PG` if consecutive nodes are connected by
edges of `PG.graph`. -/
def IsPlay (π : Cslib.ωSequence V) : Prop :=
  ∀ i : ℕ, PG.graph.Adj (π i) (π (i + 1))

theorem isPlay_iff (π : Cslib.ωSequence V) :
    PG.IsPlay π ↔ ∀ i : ℕ, PG.graph.Adj (π i) (π (i + 1)) :=
  Iff.rfl

/-- An infinite sequence `π` is a play starting at node `v`. -/
def IsPlayFrom (v : V) (π : Cslib.ωSequence V) : Prop :=
  π 0 = v ∧ PG.IsPlay π

theorem isPlayFrom_iff (v : V) (π : Cslib.ωSequence V) :
    PG.IsPlayFrom v π ↔ π 0 = v ∧ PG.IsPlay π :=
  Iff.rfl

/-- The set of priorities occurring infinitely often along an infinite sequence `π`. -/
def infPriorities (π : Cslib.ωSequence V) : Set ℕ :=
  (π.map PG.priority).infOcc

theorem mem_infPriorities_iff (π : Cslib.ωSequence V) (p : ℕ) :
    p ∈ PG.infPriorities π ↔ ∃ᶠ i in Filter.atTop, PG.priority (π i) = p :=
  Iff.rfl

theorem infPriorities_nonempty [Finite V] (π : Cslib.ωSequence V) :
    (PG.infPriorities π).Nonempty := by
  have hfreq : ∃ᶠ k in Filter.atTop, π k ∈ (Set.univ : Set V) :=
    Filter.Frequently.of_forall fun _ ↦ Set.mem_univ _
  obtain ⟨v, -, hv⟩ := Cslib.ωSequence.frequently_in_finite_type.mp hfreq
  refine ⟨PG.priority v, ?_⟩
  exact hv.mono fun k hk ↦ by
    change PG.priority (π k) = PG.priority v
    rw [hk]

theorem infPriorities_subset_range (π : Cslib.ωSequence V) :
    PG.infPriorities π ⊆ Set.range PG.priority := by
  intro p hp
  obtain ⟨i, hi⟩ := hp.exists
  exact ⟨π i, hi⟩

theorem infPriorities_bddAbove [Finite V] (π : Cslib.ωSequence V) :
    BddAbove (PG.infPriorities π) :=
  ((Set.finite_range PG.priority).subset (PG.infPriorities_subset_range π)).bddAbove

/-- The highest priority occurring infinitely often along `π` (returns `0` if empty or unbounded,
and equals the exact maximum when `V` is finite). -/
noncomputable def maxInfPriority (π : Cslib.ωSequence V) : ℕ :=
  sSup (PG.infPriorities π)

/-- The winner of an infinite play `π`: the winner of the highest priority occurring infinitely
often along `π`. -/
noncomputable def playWinner (π : Cslib.ωSequence V) : Player :=
  Player.ofPriority (PG.maxInfPriority π)

theorem playWinner_eq (π : Cslib.ωSequence V) :
    PG.playWinner π = Player.ofPriority (PG.maxInfPriority π) := by
  unfold playWinner; rfl

theorem maxInfPriority_mem [Finite V] (π : Cslib.ωSequence V) :
    PG.maxInfPriority π ∈ PG.infPriorities π :=
  Nat.sSup_mem (PG.infPriorities_nonempty π) (PG.infPriorities_bddAbove π)

theorem le_maxInfPriority [Finite V] (π : Cslib.ωSequence V) {p : ℕ}
    (hp : p ∈ PG.infPriorities π) : p ≤ PG.maxInfPriority π :=
  le_csSup (PG.infPriorities_bddAbove π) hp

theorem eventually_priority_le_maxInfPriority [Finite V] (π : Cslib.ωSequence V) :
    ∀ᶠ i in Filter.atTop, PG.priority (π i) ≤ PG.maxInfPriority π := by
  set M := PG.maxInfPriority π
  set high := { v : V | M < PG.priority v }
  by_contra hnot
  have hfreq : ∃ᶠ i in Filter.atTop, π i ∈ high := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun i hi ↦ by simpa [high] using hi
  obtain ⟨v, hv_high, hv_freq⟩ := Cslib.ωSequence.frequently_in_finite_type.mp hfreq
  have hp : PG.priority v ∈ PG.infPriorities π :=
    hv_freq.mono fun i hi ↦ by
      change PG.priority (π i) = PG.priority v
      rw [hi]
  have hle : PG.priority v ≤ M := PG.le_maxInfPriority π hp
  exact absurd hv_high (not_lt_of_ge hle)

/-- `PG.maxInfPriority π = p` if and only if priority `p` occurs infinitely often on `π` and
every sufficiently late node on `π` has priority at most `p`. -/
theorem maxInfPriority_eq_iff [Finite V] (π : Cslib.ωSequence V) (p : ℕ) :
    PG.maxInfPriority π = p ↔
      (∃ᶠ i in Filter.atTop, PG.priority (π i) = p) ∧
      (∀ᶠ i in Filter.atTop, PG.priority (π i) ≤ p) := by
  constructor
  · rintro rfl
    exact ⟨PG.maxInfPriority_mem π, PG.eventually_priority_le_maxInfPriority π⟩
  · rintro ⟨hfreq, hev⟩
    apply le_antisymm
    · refine csSup_le (PG.infPriorities_nonempty π) ?_
      intro q hq
      obtain ⟨i, hi_le, hi_eq⟩ := (hev.and_frequently hq).exists
      change PG.priority (π i) = q at hi_eq
      omega
    · exact PG.le_maxInfPriority π hfreq

/-- The tail-maximum `max { Pr(π(j)) | j ≥ i }` eventually equals `PG.maxInfPriority π`,
matching the limit formula in Section 3 of the paper. -/
theorem eventually_tailSup_eq_maxInfPriority [Finite V] (π : Cslib.ωSequence V) :
    ∀ᶠ i in Filter.atTop,
      sSup { p : ℕ | ∃ j ≥ i, PG.priority (π j) = p } = PG.maxInfPriority π := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (PG.eventually_priority_le_maxInfPriority π)
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  have hmem : PG.maxInfPriority π ∈ { p : ℕ | ∃ j ≥ i, PG.priority (π j) = p } := by
    have hfreq : ∃ᶠ j in Filter.atTop, PG.priority (π j) = PG.maxInfPriority π :=
      PG.maxInfPriority_mem π
    obtain ⟨j, hj, hjp⟩ := Filter.frequently_atTop.mp hfreq i
    exact ⟨j, hj, hjp⟩
  have hle_all : ∀ p ∈ { p : ℕ | ∃ j ≥ i, PG.priority (π j) = p }, p ≤ PG.maxInfPriority π := by
    rintro p ⟨j, hj, rfl⟩
    exact hN j (le_trans hi hj)
  apply le_antisymm
  · exact csSup_le ⟨PG.maxInfPriority π, hmem⟩ hle_all
  · exact le_csSup ⟨PG.maxInfPriority π, hle_all⟩ hmem

theorem maxInfPriority_drop [Finite V] (π : Cslib.ωSequence V) (k : ℕ) :
    PG.maxInfPriority (π.drop k) = PG.maxInfPriority π := by
  rw [PG.maxInfPriority_eq_iff]
  have h1 : ∃ᶠ i in Filter.atTop, PG.priority (π i) = PG.maxInfPriority π :=
    PG.maxInfPriority_mem π
  have h2 := PG.eventually_priority_le_maxInfPriority π
  constructor
  · rw [Filter.frequently_atTop] at h1 ⊢
    intro n
    obtain ⟨m, hm, hmp⟩ := h1 (n + k)
    refine ⟨m - k, by omega, ?_⟩
    change PG.priority (π ((m - k) + k)) = PG.maxInfPriority π
    have : m - k + k = m := by omega
    rw [this]
    exact hmp
  · rw [Filter.eventually_atTop] at h2 ⊢
    obtain ⟨N, hN⟩ := h2
    refine ⟨N, fun m hm ↦ ?_⟩
    change PG.priority (π (m + k)) ≤ PG.maxInfPriority π
    exact hN (m + k) (by omega)

theorem playWinner_drop [Finite V] (π : Cslib.ωSequence V) (k : ℕ) :
    PG.playWinner (π.drop k) = PG.playWinner π := by
  unfold playWinner
  rw [PG.maxInfPriority_drop]

theorem maxInfPriority_const [Finite V] (v : V) :
    PG.maxInfPriority (Cslib.ωSequence.const v) = PG.priority v := by
  rw [PG.maxInfPriority_eq_iff]
  exact ⟨Filter.Frequently.of_forall fun _ ↦ rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

theorem playWinner_const [Finite V] (v : V) :
    PG.playWinner (Cslib.ωSequence.const v) = Player.ofPriority (PG.priority v) := by
  unfold playWinner
  rw [PG.maxInfPriority_const]

theorem isPlay_drop {π : Cslib.ωSequence V} (h : PG.IsPlay π) (k : ℕ) :
    PG.IsPlay (π.drop k) := by
  intro i
  change PG.graph.Adj (π (i + k)) (π (i + 1 + k))
  have : i + 1 + k = i + k + 1 := by omega
  rw [this]
  exact h (i + k)

/-- Existence of a play starting from any node `v` (by totality of `PG.graph`). -/
theorem exists_isPlayFrom (v : V) : ∃ π : Cslib.ωSequence V, PG.IsPlayFrom v π := by
  classical
  let step : V → V := fun u ↦ (PG.hasMove u).choose
  refine ⟨Cslib.ωSequence.iterate step v, rfl, ?_⟩
  intro i
  change PG.graph.Adj (step^[i] v) (step^[i + 1] v)
  rw [Function.iterate_succ_apply']
  exact (PG.hasMove (step^[i] v)).choose_spec

end ParityGame

/-- A memoryless strategy for player `α` in `PG`: a partial function from a subset of nodes
owned by `α` to successor nodes along valid edges of `PG.graph`. -/
@[ext] structure Strategy {V : Type u} (PG : ParityGame V) (α : Player) where
  /-- The partial move selection function `σ_α : V ⇀ V`. -/
  choose : V → Option V
  /-- Every node in the domain is owned by `α`. -/
  owner_eq : ∀ v w, choose v = some w → PG.owner v = α
  /-- Every selected move is an edge of `PG.graph`. -/
  adj_of_eq : ∀ v w, choose v = some w → PG.graph.Adj v w

namespace Strategy

variable {V : Type u} {PG : ParityGame V} {α : Player}

/-- The domain of a memoryless strategy `σ`. -/
def domain (σ : Strategy PG α) : Set V :=
  { v | (σ.choose v).isSome }

theorem mem_domain_iff (σ : Strategy PG α) (v : V) :
    v ∈ σ.domain ↔ ∃ w, σ.choose v = some w := by
  simp [domain, Option.isSome_iff_exists]

/-- The empty strategy with empty domain. -/
def empty (PG : ParityGame V) (α : Player) : Strategy PG α where
  choose _ := none
  owner_eq _ _ h := by cases h
  adj_of_eq _ _ h := by cases h

instance : Inhabited (Strategy PG α) := ⟨empty PG α⟩

/-- An infinite play `π` is consistent with strategy `σ` if whenever `π(i)` lies in the domain
of `σ`, the next node `π(i + 1)` equals `σ(π(i))`. -/
def PlayConsistent (σ : Strategy PG α) (π : Cslib.ωSequence V) : Prop :=
  ∀ i : ℕ, ∀ w : V, σ.choose (π i) = some w → π (i + 1) = w

theorem playConsistent_iff (σ : Strategy PG α) (π : Cslib.ωSequence V) :
    σ.PlayConsistent π ↔ ∀ i : ℕ, ∀ w : V, σ.choose (π i) = some w → π (i + 1) = w :=
  Iff.rfl

/-- Strategy `σ` is a winning strategy for player `α` from node `v` in `PG` if every play
starting at `v` consistent with `σ` is won by `α`. -/
def IsWinningFrom (σ : Strategy PG α) (v : V) : Prop :=
  ∀ π : Cslib.ωSequence V, PG.IsPlayFrom v π → σ.PlayConsistent π → PG.playWinner π = α

theorem isWinningFrom_iff (σ : Strategy PG α) (v : V) :
    σ.IsWinningFrom v ↔
      ∀ π : Cslib.ωSequence V, PG.IsPlayFrom v π → σ.PlayConsistent π → PG.playWinner π = α :=
  Iff.rfl

/-- Given strategies for both players, there exists a play from any node `v` consistent with
both strategies simultaneously. -/
theorem exists_play_consistent_both (σ₀ : Strategy PG .even) (σ₁ : Strategy PG .odd) (v : V) :
    ∃ π : Cslib.ωSequence V,
      PG.IsPlayFrom v π ∧ σ₀.PlayConsistent π ∧ σ₁.PlayConsistent π := by
  classical
  let next : V → V := fun u ↦
    match σ₀.choose u with
    | some w => w
    | none =>
      match σ₁.choose u with
      | some w => w
      | none => (PG.hasMove u).choose
  have hnext_adj : ∀ u, PG.graph.Adj u (next u) := by
    intro u
    dsimp only [next]
    cases h0 : σ₀.choose u with
    | some w => exact σ₀.adj_of_eq u w h0
    | none =>
      cases h1 : σ₁.choose u with
      | some w => exact σ₁.adj_of_eq u w h1
      | none => exact (PG.hasMove u).choose_spec
  have hnext_c0 : ∀ u w, σ₀.choose u = some w → next u = w := by
    intro u w hw
    dsimp only [next]
    rw [hw]
  have hnext_c1 : ∀ u w, σ₁.choose u = some w → next u = w := by
    intro u w hw
    have h0 : σ₀.choose u = none := by
      cases h0' : σ₀.choose u with
      | none => rfl
      | some w' =>
        have ho0 := σ₀.owner_eq _ _ h0'
        have ho1 := σ₁.owner_eq _ _ hw
        rw [ho0] at ho1
        cases ho1
    dsimp only [next]
    rw [h0, hw]
  refine ⟨Cslib.ωSequence.iterate next v, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro i
    change PG.graph.Adj (next^[i] v) (next^[i + 1] v)
    rw [Function.iterate_succ_apply']
    exact hnext_adj (next^[i] v)
  · intro i w hw
    change next^[i + 1] v = w
    rw [Function.iterate_succ_apply']
    exact hnext_c0 _ _ hw
  · intro i w hw
    change next^[i + 1] v = w
    rw [Function.iterate_succ_apply']
    exact hnext_c1 _ _ hw

/-- Both players cannot simultaneously have winning strategies from the same node `v`. -/
theorem not_both_winning {σ₀ : Strategy PG .even} {σ₁ : Strategy PG .odd} {v : V}
    (h0 : σ₀.IsWinningFrom v) (h1 : σ₁.IsWinningFrom v) : False := by
  obtain ⟨π, hplay, hc0, hc1⟩ := exists_play_consistent_both σ₀ σ₁ v
  have w0 := h0 π hplay hc0
  have w1 := h1 π hplay hc1
  rw [w0] at w1
  cases w1

end Strategy

namespace ParityGame

variable {V : Type u} (PG : ParityGame V)

/-- A solution of `PG` consists of a winning function `W : V → Player` and winning strategies
`σ₀, σ₁` with `dom(σ_α) = W_α ∩ O_α` winning from every node in `W_α`. -/
structure IsSolution (W : V → Player)
    (σ₀ : Strategy PG .even) (σ₁ : Strategy PG .odd) : Prop where
  /-- Domain of `σ₀` is `{ v | W v = .even ∧ PG.owner v = .even }`. -/
  dom_even : σ₀.domain = { v | W v = .even ∧ PG.owner v = .even }
  /-- Domain of `σ₁` is `{ v | W v = .odd ∧ PG.owner v = .odd }`. -/
  dom_odd : σ₁.domain = { v | W v = .odd ∧ PG.owner v = .odd }
  /-- `σ₀` wins from every node in `W_0`. -/
  win_even : ∀ v, W v = .even → σ₀.IsWinningFrom v
  /-- `σ₁` wins from every node in `W_1`. -/
  win_odd : ∀ v, W v = .odd → σ₁.IsWinningFrom v

/-- Any two solutions of `PG` agree on the winning function `W`. -/
theorem IsSolution.winningFunction_unique
    {W₁ W₂ : V → Player}
    {σ₀ σ₀' : Strategy PG .even} {σ₁ σ₁' : Strategy PG .odd}
    (h₁ : PG.IsSolution W₁ σ₀ σ₁) (h₂ : PG.IsSolution W₂ σ₀' σ₁') :
    W₁ = W₂ := by
  funext v
  cases hw1 : W₁ v <;> cases hw2 : W₂ v
  · rfl
  · exact False.elim (Strategy.not_both_winning (h₁.win_even v hw1) (h₂.win_odd v hw2))
  · exact False.elim (Strategy.not_both_winning (h₂.win_even v hw2) (h₁.win_odd v hw1))
  · rfl

end ParityGame

/-- Definition 1 (`def:ppg`): A parametrized parity game `PG_P = (PG, P)` consists of a parity
game `PG` and a partial parameter assignment `P : V ⇀ Player`. -/
@[ext] structure ParamParityGame (V : Type u) where
  /-- The underlying parity game `PG`. -/
  game : ParityGame V
  /-- The partial parameter function `P : V ⇀ {0, 1}`. -/
  param : V → Option Player

namespace ParamParityGame

variable {V : Type u} (PPG : ParamParityGame V)

/-- The set of parameters `dom(P)`. -/
def paramDomain : Set V :=
  { v | (PPG.param v).isSome }

/-- The set `P_α` of parameter nodes with assigned winner `α`. -/
def paramWinner (α : Player) : Set V :=
  { v | PPG.param v = some α }

theorem mem_paramDomain_iff (v : V) : v ∈ PPG.paramDomain ↔ ∃ α, PPG.param v = some α := by
  simp [paramDomain, Option.isSome_iff_exists]

/-- The unparametrized parity game `PG_∅` (`dom(P) = ∅`). -/
abbrev ofNoParams (PG : ParityGame V) : ParamParityGame V :=
  ⟨PG, fun _ ↦ none⟩

/-- The trivial parametrized parity game induced by a total function `P : V → Player`. -/
abbrev ofTotalParams (PG : ParityGame V) (P : V → Player) : ParamParityGame V :=
  ⟨PG, fun v ↦ some (P v)⟩

/-- A play of a parametrized parity game `PG_P` (Definition `def:ppg`):
either a finite sequence halting at its first parameter node, or an infinite sequence avoiding
all parameters. -/
inductive PPGPlay (PPG : ParamParityGame V) : Type u
  | finite (n : ℕ) (seq : Fin (n + 1) → V)
      (hstep : ∀ i : Fin n, PPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
      (hnonparam : ∀ i : Fin n, PPG.param (seq i.castSucc) = none)
      (hparam : (PPG.param (seq (Fin.last n))).isSome) : PPGPlay PPG
  | infinite (seq : Cslib.ωSequence V)
      (hstep : PPG.game.IsPlay seq)
      (hnonparam : ∀ i : ℕ, PPG.param (seq i) = none) : PPGPlay PPG

namespace PPGPlay

variable {PPG}

/-- The starting node `v_0` of a PPG play. -/
def start : PPGPlay PPG → V
  | .finite _ seq _ _ _ => seq 0
  | .infinite seq _ _ => seq 0

/-- The winner of a PPG play: for a finite play halting at parameter `v_n`, the assigned winner
`P(v_n)`; for an infinite play, the winner in the underlying parity game `PG`. -/
noncomputable def winner : PPGPlay PPG → Player
  | .finite n seq _ _ hparam => (PPG.param (seq (Fin.last n))).get hparam
  | .infinite seq _ _ => PPG.game.playWinner seq

/-- A PPG play is consistent with a memoryless strategy `σ` if every non-halting step from a
node in `dom(σ)` follows `σ`. -/
def Consistent {α : Player} (σ : Strategy PPG.game α) : PPGPlay PPG → Prop
  | .finite _ seq _ _ _ =>
      ∀ i : Fin _, ∀ w : V, σ.choose (seq i.castSucc) = some w → seq i.succ = w
  | .infinite seq _ _ => σ.PlayConsistent seq

/-- A PPG play stays inside a subgraph `D` of `PG.graph`. -/
def InSubgraph (D : Digraph V) : PPGPlay PPG → Prop
  | .finite _ seq _ _ _ => ∀ i : Fin _, D.Adj (seq i.castSucc) (seq i.succ)
  | .infinite seq _ _ => ∀ i : ℕ, D.Adj (seq i) (seq (i + 1))

@[simp] theorem start_finite (n : ℕ) (seq : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, PPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
    (hnonparam : ∀ i : Fin n, PPG.param (seq i.castSucc) = none)
    (hparam : (PPG.param (seq (Fin.last n))).isSome) :
    (PPGPlay.finite n seq hstep hnonparam hparam).start = seq 0 := by
  unfold start; rfl

@[simp] theorem start_infinite (seq : Cslib.ωSequence V)
    (hstep : PPG.game.IsPlay seq) (hnonparam : ∀ i : ℕ, PPG.param (seq i) = none) :
    (PPGPlay.infinite seq hstep hnonparam).start = seq 0 := by
  unfold start; rfl

@[simp] theorem winner_finite (n : ℕ) (seq : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, PPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
    (hnonparam : ∀ i : Fin n, PPG.param (seq i.castSucc) = none)
    (hparam : (PPG.param (seq (Fin.last n))).isSome) :
    (PPGPlay.finite n seq hstep hnonparam hparam).winner =
      (PPG.param (seq (Fin.last n))).get hparam := by
  unfold winner; rfl

@[simp] theorem winner_infinite (seq : Cslib.ωSequence V)
    (hstep : PPG.game.IsPlay seq) (hnonparam : ∀ i : ℕ, PPG.param (seq i) = none) :
    (PPGPlay.infinite seq hstep hnonparam).winner = PPG.game.playWinner seq := by
  unfold winner; rfl

theorem consistent_finite_iff {α : Player} (σ : Strategy PPG.game α)
    (n : ℕ) (seq : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, PPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
    (hnonparam : ∀ i : Fin n, PPG.param (seq i.castSucc) = none)
    (hparam : (PPG.param (seq (Fin.last n))).isSome) :
    (PPGPlay.finite n seq hstep hnonparam hparam).Consistent σ ↔
      ∀ i : Fin n, ∀ w : V, σ.choose (seq i.castSucc) = some w → seq i.succ = w :=
  Iff.rfl

theorem consistent_infinite_iff {α : Player} (σ : Strategy PPG.game α)
    (seq : Cslib.ωSequence V)
    (hstep : PPG.game.IsPlay seq) (hnonparam : ∀ i : ℕ, PPG.param (seq i) = none) :
    (PPGPlay.infinite seq hstep hnonparam).Consistent σ ↔ σ.PlayConsistent seq :=
  Iff.rfl

theorem inSubgraph_finite_iff (D : Digraph V) (n : ℕ) (seq : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, PPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
    (hnonparam : ∀ i : Fin n, PPG.param (seq i.castSucc) = none)
    (hparam : (PPG.param (seq (Fin.last n))).isSome) :
    (PPGPlay.finite n seq hstep hnonparam hparam).InSubgraph D ↔
      ∀ i : Fin n, D.Adj (seq i.castSucc) (seq i.succ) :=
  Iff.rfl

theorem inSubgraph_infinite_iff (D : Digraph V) (seq : Cslib.ωSequence V)
    (hstep : PPG.game.IsPlay seq) (hnonparam : ∀ i : ℕ, PPG.param (seq i) = none) :
    (PPGPlay.infinite seq hstep hnonparam).InSubgraph D ↔
      ∀ i : ℕ, D.Adj (seq i) (seq (i + 1)) :=
  Iff.rfl

end PPGPlay

/-- Strategy `σ` is a winning strategy for player `α` from node `v` in `PG_P`. -/
def IsWinningStrategy {α : Player} (σ : Strategy PPG.game α) (v : V) : Prop :=
  ∀ π : PPGPlay PPG, π.start = v → π.Consistent σ → π.winner = α

theorem isWinningStrategy_iff {α : Player} (σ : Strategy PPG.game α) (v : V) :
    PPG.IsWinningStrategy σ v ↔
      ∀ π : PPGPlay PPG, π.start = v → π.Consistent σ → π.winner = α :=
  Iff.rfl

/-- Player `α` has a memoryless winning strategy from `v` in `PG_P`. -/
def HasWinningStrategy (α : Player) (v : V) : Prop :=
  ∃ σ : Strategy PPG.game α, PPG.IsWinningStrategy σ v

/-- A solution of `PG_P` consists of a winning function `W : V → Player` and winning strategies
`σ₀, σ₁` with `dom(σ_α) = (W_α \ P_α) ∩ O_α`. -/
structure IsSolution (W : V → Player)
    (σ₀ : Strategy PPG.game .even) (σ₁ : Strategy PPG.game .odd) : Prop where
  /-- Domain of `σ₀` is `{ v | W v = .even ∧ PPG.param v = none ∧ PG.owner v = .even }`. -/
  dom_even : σ₀.domain = { v | W v = .even ∧ PPG.param v = none ∧ PPG.game.owner v = .even }
  /-- Domain of `σ₁` is `{ v | W v = .odd ∧ PPG.param v = none ∧ PG.owner v = .odd }`. -/
  dom_odd : σ₁.domain = { v | W v = .odd ∧ PPG.param v = none ∧ PPG.game.owner v = .odd }
  /-- `σ₀` wins from every node in `W_0`. -/
  win_even : ∀ v, W v = .even → PPG.IsWinningStrategy σ₀ v
  /-- `σ₁` wins from every node in `W_1`. -/
  win_odd : ∀ v, W v = .odd → PPG.IsWinningStrategy σ₁ v

/-- Given strategies for both players in `PG_P`, there exists a PPG play starting at `v`
consistent with both strategies. -/
theorem exists_play_consistent_both
    (σ₀ : Strategy PPG.game .even) (σ₁ : Strategy PPG.game .odd) (v : V) :
    ∃ π : PPGPlay PPG, π.start = v ∧ π.Consistent σ₀ ∧ π.Consistent σ₁ := by
  classical
  let next : V → V := fun u ↦
    match σ₀.choose u with
    | some w => w
    | none =>
      match σ₁.choose u with
      | some w => w
      | none => (PPG.game.hasMove u).choose
  have hnext_adj : ∀ u, PPG.game.graph.Adj u (next u) := by
    intro u
    dsimp only [next]
    cases h0 : σ₀.choose u with
    | some w => exact σ₀.adj_of_eq u w h0
    | none =>
      cases h1 : σ₁.choose u with
      | some w => exact σ₁.adj_of_eq u w h1
      | none => exact (PPG.game.hasMove u).choose_spec
  have hnext_c0 : ∀ u w, σ₀.choose u = some w → next u = w := by
    intro u w hw
    dsimp only [next]
    rw [hw]
  have hnext_c1 : ∀ u w, σ₁.choose u = some w → next u = w := by
    intro u w hw
    have h0 : σ₀.choose u = none := by
      cases h0' : σ₀.choose u with
      | none => rfl
      | some w' =>
        have ho0 := σ₀.owner_eq _ _ h0'
        have ho1 := σ₁.owner_eq _ _ hw
        rw [ho0] at ho1
        cases ho1
    dsimp only [next]
    rw [h0, hw]
  let seq := Cslib.ωSequence.iterate next v
  by_cases hhit : ∃ k : ℕ, (PPG.param (seq k)).isSome
  · let n := Nat.find hhit
    have hn : (PPG.param (seq n)).isSome := Nat.find_spec hhit
    have hlt : ∀ k < n, PPG.param (seq k) = none := by
      intro k hk
      have hnot : ¬ (PPG.param (seq k)).isSome := Nat.find_min hhit hk
      cases h : PPG.param (seq k) with
      | none => rfl
      | some _ => simp [h] at hnot
    refine ⟨.finite n (fun i ↦ seq i.val) ?_ ?_ ?_, rfl, ?_, ?_⟩
    · intro i
      change PPG.game.graph.Adj (next^[i.val] v) (next^[i.val + 1] v)
      rw [Function.iterate_succ_apply']
      exact hnext_adj _
    · intro i
      exact hlt i.val i.isLt
    · simpa using hn
    · intro i w hw
      change next^[i.val + 1] v = w
      rw [Function.iterate_succ_apply']
      exact hnext_c0 _ _ hw
    · intro i w hw
      change next^[i.val + 1] v = w
      rw [Function.iterate_succ_apply']
      exact hnext_c1 _ _ hw
  · push Not at hhit
    have hnone : ∀ k : ℕ, PPG.param (seq k) = none := by
      intro k
      cases h : PPG.param (seq k) with
      | none => rfl
      | some _ =>
        have := hhit k
        simp [h] at this
    refine ⟨.infinite seq ?_ hnone, rfl, ?_, ?_⟩
    · intro i
      change PPG.game.graph.Adj (next^[i] v) (next^[i + 1] v)
      rw [Function.iterate_succ_apply']
      exact hnext_adj _
    · intro i w hw
      change next^[i + 1] v = w
      rw [Function.iterate_succ_apply']
      exact hnext_c0 _ _ hw
    · intro i w hw
      change next^[i + 1] v = w
      rw [Function.iterate_succ_apply']
      exact hnext_c1 _ _ hw

/-- Both players cannot simultaneously have winning strategies from the same node in `PG_P`. -/
theorem not_both_winning {σ₀ : Strategy PPG.game .even} {σ₁ : Strategy PPG.game .odd}
    {v : V} (h0 : PPG.IsWinningStrategy σ₀ v) (h1 : PPG.IsWinningStrategy σ₁ v) : False := by
  obtain ⟨π, hstart, hc0, hc1⟩ := PPG.exists_play_consistent_both σ₀ σ₁ v
  have w0 := h0 π hstart hc0
  have w1 := h1 π hstart hc1
  rw [w0] at w1
  cases w1

/-- Any two solutions of `PG_P` determine the same winning function `W`. -/
theorem IsSolution.winningFunction_unique
    {W₁ W₂ : V → Player}
    {σ₀ σ₀' : Strategy PPG.game .even} {σ₁ σ₁' : Strategy PPG.game .odd}
    (h₁ : PPG.IsSolution W₁ σ₀ σ₁) (h₂ : PPG.IsSolution W₂ σ₀' σ₁') :
    W₁ = W₂ := by
  funext v
  cases hw1 : W₁ v <;> cases hw2 : W₂ v
  · rfl
  · exact False.elim (PPG.not_both_winning (h₁.win_even v hw1) (h₂.win_odd v hw2))
  · exact False.elim (PPG.not_both_winning (h₂.win_even v hw2) (h₁.win_odd v hw1))
  · rfl

/-- When `dom(P) = ∅`, a solution of `PG_∅` is identical to a solution of `PG`. -/
theorem ofNoParams_isSolution_iff (PG : ParityGame V)
    (W : V → Player) (σ₀ : Strategy PG .even) (σ₁ : Strategy PG .odd) :
    (ofNoParams PG).IsSolution W σ₀ σ₁ ↔ PG.IsSolution W σ₀ σ₁ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ofNoParams] using h.dom_even
    · simpa [ofNoParams] using h.dom_odd
    · intro v hv π hplay hc
      exact h.win_even v hv (.infinite π hplay.2 fun _ ↦ rfl) hplay.1 hc
    · intro v hv π hplay hc
      exact h.win_odd v hv (.infinite π hplay.2 fun _ ↦ rfl) hplay.1 hc
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ofNoParams] using h.dom_even
    · simpa [ofNoParams] using h.dom_odd
    · intro v hv π hstart hc
      cases π with
      | finite n seq _ _ hparam => simp at hparam
      | infinite seq hstep _ => exact h.win_even v hv seq ⟨hstart, hstep⟩ hc
    · intro v hv π hstart hc
      cases π with
      | finite n seq _ _ hparam => simp at hparam
      | infinite seq hstep _ => exact h.win_odd v hv seq ⟨hstart, hstep⟩ hc

/-- Every total parameter function `P : V → Player` defines a trivial PPG with empty winning
strategies and winning function `W = P` (Section 3, line 242). -/
theorem ofTotalParams_isSolution (PG : ParityGame V) (P : V → Player) :
    (ofTotalParams PG P).IsSolution P (Strategy.empty PG .even) (Strategy.empty PG .odd) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    simp [Strategy.empty, Strategy.domain, ofTotalParams]
  · ext v
    simp [Strategy.empty, Strategy.domain, ofTotalParams]
  · intro v hv π hstart _
    cases π with
    | finite n seq _ hnonparam hparam =>
      cases n with
      | zero =>
        change (some (P (seq 0))).get hparam = .even
        change seq 0 = v at hstart
        simpa [hstart] using hv
      | succ k =>
        have := hnonparam ⟨0, Nat.zero_lt_succ k⟩
        simp at this
    | infinite seq _ hnonparam =>
      have := hnonparam 0
      simp at this
  · intro v hv π hstart _
    cases π with
    | finite n seq _ hnonparam hparam =>
      cases n with
      | zero =>
        change (some (P (seq 0))).get hparam = .odd
        change seq 0 = v at hstart
        simpa [hstart] using hv
      | succ k =>
        have := hnonparam ⟨0, Nat.zero_lt_succ k⟩
        simp at this
    | infinite seq _ hnonparam =>
      have := hnonparam 0
      simp at this

/-! ### Reduction of a PPG to an Equivalent Standard Parity Game (Section 3, lines 244–249) -/

/-- The standard parity game `G` obtained from `PG_P` by replacing the outgoing edges of each
parameter `v ∈ dom(P)` with a self-loop `(v, v)` and its priority with `P(v)`. -/
def toParityGame : ParityGame V where
  graph := ⟨fun v w ↦
    match PPG.param v with
    | some _ => w = v
    | none => PPG.game.graph.Adj v w⟩
  owner := PPG.game.owner
  priority v :=
    match PPG.param v with
    | some α => α.toNat
    | none => PPG.game.priority v
  hasMove v := by
    cases h : PPG.param v with
    | some α => exact ⟨v, by simp [h]⟩
    | none =>
      obtain ⟨w, hw⟩ := PPG.game.hasMove v
      exact ⟨w, by simp [h, hw]⟩

/-- Lift a strategy `σ` of `PG_P` to the reduced parity game `PG_P.toParityGame` by dropping
choices on parameter nodes (which only have self-loops). -/
def liftStrategy {α : Player} (σ : Strategy PPG.game α) : Strategy PPG.toParityGame α where
  choose v :=
    match PPG.param v with
    | some _ => none
    | none => σ.choose v
  owner_eq v w h := by
    cases hp : PPG.param v with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp] at h
      exact σ.owner_eq v w h
  adj_of_eq v w h := by
    cases hp : PPG.param v with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp] at h
      change (match PPG.param v with | some _ => w = v | none => PPG.game.graph.Adj v w)
      rw [hp]
      exact σ.adj_of_eq v w h

/-- Restrict a strategy `τ` of `PG_P.toParityGame` to non-parameter nodes of `PG`. -/
def restrictStrategy {α : Player} (τ : Strategy PPG.toParityGame α) : Strategy PPG.game α where
  choose v :=
    match PPG.param v with
    | some _ => none
    | none => τ.choose v
  owner_eq v w h := by
    cases hp : PPG.param v with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp] at h
      exact τ.owner_eq v w h
  adj_of_eq v w h := by
    cases hp : PPG.param v with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp] at h
      have hadj := τ.adj_of_eq v w h
      simpa [toParityGame, hp] using hadj

theorem toParityGame_owner (v : V) : PPG.toParityGame.owner v = PPG.game.owner v := by
  unfold toParityGame; rfl

theorem toParityGame_adj_of_some {v w : V} {α : Player} (hp : PPG.param v = some α) :
    PPG.toParityGame.graph.Adj v w ↔ w = v := by
  simp [toParityGame, hp]

theorem toParityGame_adj_of_none {v w : V} (hp : PPG.param v = none) :
    PPG.toParityGame.graph.Adj v w ↔ PPG.game.graph.Adj v w := by
  simp [toParityGame, hp]

theorem restrictStrategy_choose_of_some {α : Player} (τ : Strategy PPG.toParityGame α)
    {v : V} {β : Player} (hp : PPG.param v = some β) :
    (PPG.restrictStrategy τ).choose v = none := by
  simp [restrictStrategy, hp]

theorem restrictStrategy_choose_of_none {α : Player} (τ : Strategy PPG.toParityGame α)
    {v : V} (hp : PPG.param v = none) :
    (PPG.restrictStrategy τ).choose v = τ.choose v := by
  simp [restrictStrategy, hp]

theorem liftStrategy_choose_of_none {α : Player} (σ : Strategy PPG.game α)
    {v : V} (hp : PPG.param v = none) :
    (PPG.liftStrategy σ).choose v = σ.choose v := by
  simp [liftStrategy, hp]

/-- Embed a play of `PG_P` as an infinite play of `PG_P.toParityGame` (looping forever on the
halting parameter for finite plays). -/
def embedPlay (π : PPGPlay PPG) : Cslib.ωSequence V :=
  match π with
  | .finite n seq _ _ _ =>
      ⟨fun i ↦ if h : i ≤ n then seq ⟨i, Nat.lt_succ_of_le h⟩ else seq (Fin.last n)⟩
  | .infinite seq _ _ => seq

private theorem embedPlay_finite_apply (n : ℕ) (seq : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, PPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
    (hnonparam : ∀ i : Fin n, PPG.param (seq i.castSucc) = none)
    (hparam : (PPG.param (seq (Fin.last n))).isSome) (i : ℕ) :
    PPG.embedPlay (.finite n seq hstep hnonparam hparam) i =
      if h : i ≤ n then seq ⟨i, Nat.lt_succ_of_le h⟩ else seq (Fin.last n) :=
  rfl

private theorem embedPlay_infinite_apply (seq : Cslib.ωSequence V)
    (hstep : PPG.game.IsPlay seq) (hnonparam : ∀ i : ℕ, PPG.param (seq i) = none) (i : ℕ) :
    PPG.embedPlay (.infinite seq hstep hnonparam) i = seq i :=
  rfl

theorem embedPlay_isPlay (π : PPGPlay PPG) :
    PPG.toParityGame.IsPlayFrom π.start (PPG.embedPlay π) := by
  cases π with
  | finite n seq hstep hnonparam hparam =>
    refine ⟨?_, ?_⟩
    · rw [embedPlay_finite_apply]
      simp [PPGPlay.start]
    · intro i
      change (match PPG.param (PPG.embedPlay _ i) with
        | some _ => PPG.embedPlay _ (i + 1) = PPG.embedPlay _ i
        | none => PPG.game.graph.Adj (PPG.embedPlay _ i) (PPG.embedPlay _ (i + 1)))
      rw [embedPlay_finite_apply, embedPlay_finite_apply]
      by_cases hi : i < n
      · have hle : i ≤ n := Nat.le_of_lt hi
        have hle1 : i + 1 ≤ n := hi
        have hnp := hnonparam ⟨i, hi⟩
        simp only [hle, hle1, ↓reduceDIte]
        have h1 : seq ⟨i, Nat.lt_succ_of_le hle⟩ = seq (Fin.castSucc ⟨i, hi⟩) := rfl
        have h2 : seq ⟨i + 1, Nat.lt_succ_of_le hle1⟩ = seq (Fin.succ ⟨i, hi⟩) := rfl
        rw [h1, h2, hnp]
        exact hstep ⟨i, hi⟩
      · have hnot1 : ¬ (i + 1 ≤ n) := by omega
        obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp hparam
        by_cases heq : i = n
        · subst heq
          simp only [le_rfl, ↓reduceDIte, hnot1]
          have hlast : seq ⟨i, Nat.lt_succ_of_le le_rfl⟩ = seq (Fin.last i) := rfl
          rw [hlast, hα]
        · have hnot0 : ¬ (i ≤ n) := by omega
          simp only [hnot0, hnot1, ↓reduceDIte, hα]
  | infinite seq hstep hnonparam =>
    refine ⟨rfl, ?_⟩
    intro i
    change (match PPG.param (seq i) with
      | some _ => seq (i + 1) = seq i
      | none => PPG.game.graph.Adj (seq i) (seq (i + 1)))
    rw [hnonparam i]
    exact hstep i

theorem embedPlay_winner [Finite V] (π : PPGPlay PPG) :
    PPG.toParityGame.playWinner (PPG.embedPlay π) = π.winner := by
  cases π with
  | finite n seq hstep hnonparam hparam =>
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp hparam
    have hdrop : (PPG.embedPlay (.finite n seq hstep hnonparam hparam)).drop (n + 1) =
        Cslib.ωSequence.const (seq (Fin.last n)) := by
      ext i
      change PPG.embedPlay (.finite n seq hstep hnonparam hparam) (i + (n + 1)) = seq (Fin.last n)
      rw [embedPlay_finite_apply]
      have hnot : ¬ (i + (n + 1) ≤ n) := by omega
      simp [hnot]
    rw [← PPG.toParityGame.playWinner_drop _ (n + 1), hdrop,
      PPG.toParityGame.playWinner_const]
    simp [toParityGame, PPGPlay.winner, hα]
  | infinite seq hstep hnonparam =>
    have hemb : PPG.embedPlay (.infinite seq hstep hnonparam) = seq := rfl
    rw [hemb]
    simp only [PPGPlay.winner, ParityGame.playWinner, ParityGame.maxInfPriority]
    congr 2
    ext p
    simp only [ParityGame.mem_infPriorities_iff, toParityGame, hnonparam]

/-- Project an infinite play of `PG_P.toParityGame` back to a play of `PG_P`. -/
noncomputable def projectPlay (seq : Cslib.ωSequence V) (hplay : PPG.toParityGame.IsPlay seq) :
    PPGPlay PPG := by
  classical
  by_cases hhit : ∃ k : ℕ, (PPG.param (seq k)).isSome
  · let n := Nat.find hhit
    have hn : (PPG.param (seq n)).isSome := Nat.find_spec hhit
    have hlt : ∀ k < n, PPG.param (seq k) = none := by
      intro k hk
      have hnot : ¬ (PPG.param (seq k)).isSome := Nat.find_min hhit hk
      cases h : PPG.param (seq k) with
      | none => rfl
      | some _ => simp [h] at hnot
    refine .finite n (fun i ↦ seq i.val) ?_ ?_ ?_
    · intro i
      have hadj := hplay i.val
      have hnp := hlt i.val i.isLt
      simpa [toParityGame, hnp] using hadj
    · intro i
      exact hlt i.val i.isLt
    · simpa using hn
  · push Not at hhit
    have hnone : ∀ k : ℕ, PPG.param (seq k) = none := by
      intro k
      cases h : PPG.param (seq k) with
      | none => rfl
      | some _ =>
        have := hhit k
        simp [h] at this
    refine .infinite seq ?_ hnone
    intro i
    have hadj := hplay i
    simpa [toParityGame, hnone i] using hadj

theorem projectPlay_start (seq : Cslib.ωSequence V) (hplay : PPG.toParityGame.IsPlay seq) :
    (PPG.projectPlay seq hplay).start = seq 0 := by
  classical
  unfold projectPlay
  split_ifs <;> rfl

theorem projectPlay_winner [Finite V] (seq : Cslib.ωSequence V)
    (hplay : PPG.toParityGame.IsPlay seq) :
    (PPG.projectPlay seq hplay).winner = PPG.toParityGame.playWinner seq := by
  classical
  unfold projectPlay
  split_ifs with hhit
  · set n := Nat.find hhit
    have hn : (PPG.param (seq n)).isSome := Nat.find_spec hhit
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.mp hn
    have hconst : ∀ k : ℕ, seq (k + n) = seq n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hadj := hplay (k + n)
        have hstep : seq (k + n + 1) = seq (k + n) := by
          simpa [toParityGame, ih, hα] using hadj
        have : k + 1 + n = k + n + 1 := by omega
        rw [this, hstep, ih]
    have hdrop : seq.drop n = Cslib.ωSequence.const (seq n) := by
      ext k
      exact hconst k
    rw [← PPG.toParityGame.playWinner_drop seq n, hdrop, PPG.toParityGame.playWinner_const]
    have hlast : (PPG.param (seq n)).get hn = α := by simp [hα]
    simp only [PPGPlay.winner, toParityGame, hα, Player.ofPriority_toNat]
    exact hlast
  · push Not at hhit
    have hnone : ∀ k : ℕ, PPG.param (seq k) = none := by
      intro k
      cases h : PPG.param (seq k) with
      | none => rfl
      | some _ =>
        have := hhit k
        simp [h] at this
    simp only [PPGPlay.winner, ParityGame.playWinner, ParityGame.maxInfPriority]
    congr 2
    ext p
    simp only [ParityGame.mem_infPriorities_iff, toParityGame, hnone]

/-- Equivalence of winning strategies between `PG_P` and its reduced standard parity game
`PG_P.toParityGame` (Section 3, lines 244–249). -/
theorem isWinningStrategy_iff_liftStrategy [Finite V] {α : Player}
    (σ : Strategy PPG.game α) (v : V) :
    PPG.IsWinningStrategy σ v ↔ (PPG.liftStrategy σ).IsWinningFrom v := by
  constructor
  · intro hwin seq ⟨hstart, hplay⟩ hcons
    have hproj_cons : (PPG.projectPlay seq hplay).Consistent σ := by
      classical
      unfold projectPlay
      split_ifs with hhit
      · intro i w hw
        have hnp : PPG.param (seq i.val) = none := by
          have hnot := Nat.find_min hhit i.isLt
          cases h : PPG.param (seq i.val) with
          | none => rfl
          | some _ => simp [h] at hnot
        have hlift : (PPG.liftStrategy σ).choose (seq i.val) = some w := by
          simp only [liftStrategy, hnp]
          exact hw
        exact hcons i.val w hlift
      · intro i w hw
        push Not at hhit
        have hnp : PPG.param (seq i) = none := by
          cases h : PPG.param (seq i) with
          | none => rfl
          | some _ =>
            have := hhit i
            simp [h] at this
        have hlift : (PPG.liftStrategy σ).choose (seq i) = some w := by
          simp only [liftStrategy, hnp]
          exact hw
        exact hcons i w hlift
    rw [← PPG.projectPlay_winner seq hplay]
    exact hwin (PPG.projectPlay seq hplay) (by rw [PPG.projectPlay_start, hstart]) hproj_cons
  · intro hwin π hstart hcons
    rw [← PPG.embedPlay_winner π]
    refine hwin (PPG.embedPlay π) ?_ ?_
    · rw [← hstart]
      exact PPG.embedPlay_isPlay π
    · cases π with
      | finite n seq hstep hnonparam hparam =>
        intro i w hw
        rw [embedPlay_finite_apply]
        rw [embedPlay_finite_apply] at hw
        by_cases hi : i < n
        · have hle : i ≤ n := Nat.le_of_lt hi
          have hle1 : i + 1 ≤ n := hi
          have hnp := hnonparam ⟨i, hi⟩
          simp only [hle, hle1, ↓reduceDIte] at hw ⊢
          have h1 : seq ⟨i, Nat.lt_succ_of_le hle⟩ = seq (Fin.castSucc ⟨i, hi⟩) := rfl
          have h2 : seq ⟨i + 1, Nat.lt_succ_of_le hle1⟩ = seq (Fin.succ ⟨i, hi⟩) := rfl
          rw [h1] at hw
          rw [h2]
          dsimp only [liftStrategy] at hw
          rw [hnp] at hw
          exact hcons ⟨i, hi⟩ w hw
        · obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hparam
          by_cases heq : i = n
          · subst heq
            simp only [le_rfl, ↓reduceDIte] at hw
            have hlast : seq ⟨i, Nat.lt_succ_of_le le_rfl⟩ = seq (Fin.last i) := rfl
            rw [hlast] at hw
            simp [liftStrategy, hβ] at hw
          · have hnot0 : ¬ (i ≤ n) := by omega
            simp only [hnot0, ↓reduceDIte] at hw
            simp [liftStrategy, hβ] at hw
      | infinite seq hstep hnonparam =>
        intro i w hw
        rw [embedPlay_infinite_apply]
        rw [embedPlay_infinite_apply] at hw
        have hσ : σ.choose (seq i) = some w := by
          simpa [liftStrategy, hnonparam i] using hw
        exact hcons i w hσ

/-- Player `α` has a memoryless winning strategy from `v` in `PG_P` if and only if `α` has a
memoryless winning strategy from `v` in the reduced standard parity game `PG_P.toParityGame`. -/
theorem hasWinningStrategy_iff_toParityGame [Finite V] (α : Player) (v : V) :
    PPG.HasWinningStrategy α v ↔
      ∃ τ : Strategy PPG.toParityGame α, τ.IsWinningFrom v := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨PPG.liftStrategy σ, (PPG.isWinningStrategy_iff_liftStrategy σ v).mp hσ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨PPG.restrictStrategy τ, ?_⟩
    rw [PPG.isWinningStrategy_iff_liftStrategy]
    intro seq hplay hcons
    refine hτ seq hplay ?_
    intro i w hw
    cases hp : PPG.param (seq i) with
    | some _ =>
      have hadj := τ.adj_of_eq (seq i) w hw
      have hplay_adj := hplay.2 i
      have h1 : w = seq i := by simpa [toParityGame, hp] using hadj
      have h2 : seq (i + 1) = seq i := by simpa [toParityGame, hp] using hplay_adj
      exact h2.trans h1.symm
    | none =>
      exact hcons i w (by simp [liftStrategy, restrictStrategy, hp, hw])

end ParamParityGame

end Papers.arxiv_2102_01440
