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

public import Papers.arxiv_2102_01440.Defs
public import Mathlib.Logic.Relation

/-!
# Justifications, Weakly Winning / Winning Justifications, and Update Operations

This module formalizes Section 4 (lines 308–410) of Ruben Lapauw, Maurice Bruynooghe, and Marc
Denecker, *Justifications and a Reconstruction of Parity Game Solving Algorithms*
(`arXiv:2102.01440v1`).

## Main definitions

- `Papers.arxiv_2102_01440.ParityGame.IsDirectJustification` and `ParityGame.WinsBy`
  (Definition `def:just_win`): a direct justification `dj : Set V` (representing edges
  `{(v, w) | w ∈ dj}`) for player `α` at node `v`, and winning `v` for `α` under hypothesis `H`.
- `Papers.arxiv_2102_01440.Justification`: a justification `J = (V, D, H)` with `(V, D)` a
  subgraph of `(V, E)`.
- `Papers.arxiv_2102_01440.Justification.WeaklyWinning`, `inducedPPG`, `inducedStrategy`:
  weakly winning justifications and their induced PPG `PG_{P_J}` and strategies `σ_{J, α}`.
- `Papers.arxiv_2102_01440.Justification.Winning`: winning justifications.
- `Papers.arxiv_2102_01440.Justification.update` (`J[v : dj, α]`) and `resetSet`
  (`J[v : ∅, H_f(v) | v ∈ S]`): justification update operations.

## Main results

- `Papers.arxiv_2102_01440.Justification.prop_weaklyWinning` (Proposition `prop:weaklywinning`):
  all four properties (i)–(iv) of weakly winning justifications.
- `Papers.arxiv_2102_01440.Justification.Winning.solves_inducedPPG` and `Winning.solves_game`
  (Theorem 1, lines 360–363): every winning justification `J` defines a solution
  `(H, σ_{J, 0}, σ_{J, 1})` of `PG_{P_J}` (and of `PG` when all nodes are justified).
- `Papers.arxiv_2102_01440.Justification.prop_operations_i`, `prop_operations_ii`,
  `prop_operations_iii` (Proposition `prop:operations`), together with
  `prop_operations_ii_literal_counterexample` witnessing that the literal copy-paste clause in
  Proposition 2(ii) fails when the outer node `v ∉ S`, while the intended "no new cycles" (and
  no cycle through `dj` when `v ∈ S`) holds.
-/

public section

namespace Papers.arxiv_2102_01440

universe u

namespace ParityGame

variable {V : Type u}

/-- Definition (`def:just_win`, part 1): `dj : Set V` represents the set of edges
`{(v, w) | w ∈ dj}` forming a direct justification for player `α` to win node `v`:
one outgoing edge of `v` if `O(v) = α`, and all outgoing edges of `v` if `O(v) = ᾱ`. -/
def IsDirectJustification (PG : ParityGame V) (α : Player) (v : V) (dj : Set V) : Prop :=
  if PG.owner v = α then
    ∃ w : V, PG.graph.Adj v w ∧ dj = {w}
  else
    dj = { w : V | PG.graph.Adj v w }

/-- Definition (`def:just_win`, part 2): `dj` wins `v` for `α` under hypothesis `H`. -/
structure WinsBy (PG : ParityGame V) (H : V → Player) (α : Player) (v : V) (dj : Set V) : Prop
    where
  /-- `dj` is a direct justification for player `α` at node `v`. -/
  isDJ : PG.IsDirectJustification α v dj
  /-- Every target `w ∈ dj` has hypothetical winner `H w = α`. -/
  hyp_eq : ∀ w ∈ dj, H w = α

theorem IsDirectJustification.adj {PG : ParityGame V} {α : Player} {v : V} {dj : Set V}
    (hdj : PG.IsDirectJustification α v dj) {w : V} (hw : w ∈ dj) : PG.graph.Adj v w := by
  unfold IsDirectJustification at hdj
  split_ifs at hdj with hown
  · rcases hdj with ⟨u, hu, rfl⟩
    exact (Set.mem_singleton_iff.mp hw) ▸ hu
  · rw [hdj] at hw
    exact hw

theorem IsDirectJustification.nonempty {PG : ParityGame V} {α : Player} {v : V} {dj : Set V}
    (hdj : PG.IsDirectJustification α v dj) : dj.Nonempty := by
  unfold IsDirectJustification at hdj
  split_ifs at hdj with hown
  · rcases hdj with ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩
  · rw [hdj]
    exact PG.hasMove v

theorem IsDirectJustification.eq_singleton_of_owner_eq {PG : ParityGame V}
    {α : Player} {v : V} {dj : Set V}
    (hdj : PG.IsDirectJustification α v dj) (hown : PG.owner v = α) :
    ∃ w : V, PG.graph.Adj v w ∧ dj = {w} := by
  simpa [IsDirectJustification, hown] using hdj

theorem IsDirectJustification.eq_out_of_owner_ne {PG : ParityGame V}
    {α : Player} {v : V} {dj : Set V}
    (hdj : PG.IsDirectJustification α v dj) (hown : PG.owner v ≠ α) :
    dj = { w : V | PG.graph.Adj v w } := by
  simpa [IsDirectJustification, hown] using hdj

theorem isDirectJustification_of_owner_eq {PG : ParityGame V}
    {α : Player} {v w : V} (hown : PG.owner v = α) (hadj : PG.graph.Adj v w) :
    PG.IsDirectJustification α v {w} := by
  simp only [IsDirectJustification, hown, ↓reduceIte]
  exact ⟨w, hadj, rfl⟩

theorem isDirectJustification_of_owner_ne {PG : ParityGame V}
    {α : Player} {v : V} (hown : PG.owner v ≠ α) :
    PG.IsDirectJustification α v { w : V | PG.graph.Adj v w } := by
  simp only [IsDirectJustification, hown, ↓reduceIte]

/-- A node cannot have winning direct justifications for both players under the same hypothesis
`H` (used in Lemma `theo:size`, lines 607–608). -/
theorem WinsBy.unique_player {PG : ParityGame V} {H : V → Player}
    {α β : Player} {v : V} {dj₁ dj₂ : Set V}
    (h₁ : PG.WinsBy H α v dj₁) (h₂ : PG.WinsBy H β v dj₂) : α = β := by
  by_contra hne
  by_cases hown : PG.owner v = α
  · obtain ⟨w, hadj, rfl⟩ := h₁.isDJ.eq_singleton_of_owner_eq hown
    have hown2 : PG.owner v ≠ β := by rw [hown]; exact hne
    have hdj2 := h₂.isDJ.eq_out_of_owner_ne hown2
    have hw1 : H w = α := h₁.hyp_eq w rfl
    have hw2 : H w = β := h₂.hyp_eq w (by rw [hdj2]; exact hadj)
    exact hne (hw1.symm.trans hw2)
  · have hown2 : PG.owner v = β := by
      rcases Player.eq_or_eq_opponent α (PG.owner v) with h | h
      · exact absurd h hown
      · rcases Player.eq_or_eq_opponent α β with hβ | hβ
        · exact absurd hβ.symm hne
        · exact h.trans hβ.symm
    obtain ⟨w, hadj, rfl⟩ := h₂.isDJ.eq_singleton_of_owner_eq hown2
    have hdj1 := h₁.isDJ.eq_out_of_owner_ne hown
    have hw1 : H w = α := h₁.hyp_eq w (by rw [hdj1]; exact hadj)
    have hw2 : H w = β := h₂.hyp_eq w rfl
    exact hne (hw1.symm.trans hw2)

/-- Every node `v` has a winning direct justification for either its owner or its owner's
opponent under any hypothesis `H` (used in Lemma `theo:monotonic`, lines 537–541). -/
theorem exists_winsBy (PG : ParityGame V) (H : V → Player) (v : V) :
    ∃ (α : Player) (dj : Set V), PG.WinsBy H α v dj := by
  by_cases hex : ∃ w : V, PG.graph.Adj v w ∧ H w = PG.owner v
  · obtain ⟨w, hadj, hw⟩ := hex
    refine ⟨PG.owner v, {w}, ?_, ?_⟩
    · simp only [IsDirectJustification, ↓reduceIte]
      exact ⟨w, hadj, rfl⟩
    · intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact hw
  · push Not at hex
    refine ⟨(PG.owner v).opponent, { w : V | PG.graph.Adj v w }, ?_, ?_⟩
    · simp only [IsDirectJustification, Player.ne_opponent, ↓reduceIte]
    · intro w hw
      exact Player.eq_opponent_of_ne (hex w hw)

end ParityGame

/-- Definition (Justification, lines 330–333): a justification `J = (V, D, H)` for a parity game
`PG` consists of a subgraph `(V, D)` of `(V, E)` and a hypothesis `H : V → {0, 1}`. -/
@[ext] structure Justification {V : Type u} (PG : ParityGame V) where
  /-- The justification subgraph `(V, D)` of `(V, E)`. -/
  graph : Digraph V
  /-- `(V, D)` is a subgraph of `(V, E)`. -/
  le_game : graph ≤ PG.graph
  /-- The hypothesis `H : V → {0, 1}` of who wins each node. -/
  hyp : V → Player

namespace Justification

variable {V : Type u} {PG : ParityGame V}

/-- The set `Out_v` of outgoing neighbors of `v` in `J.graph`. -/
def outSet (J : Justification PG) (v : V) : Set V :=
  { w : V | J.graph.Adj v w }

theorem mem_outSet_iff (J : Justification PG) (v w : V) :
    w ∈ J.outSet v ↔ J.graph.Adj v w :=
  Iff.rfl

/-- A node `v` is justified in `J` if it has at least one outgoing edge in `J.graph`. -/
def IsJustified (J : Justification PG) (v : V) : Prop :=
  ∃ w : V, J.graph.Adj v w

/-- A node `v` is unjustified in `J` if it has no outgoing edges in `J.graph`. -/
def IsUnjustified (J : Justification PG) (v : V) : Prop :=
  ¬ J.IsJustified v

theorem isJustified_iff (J : Justification PG) (v : V) :
    J.IsJustified v ↔ ∃ w : V, J.graph.Adj v w :=
  Iff.rfl

theorem isUnjustified_iff (J : Justification PG) (v : V) :
    J.IsUnjustified v ↔ ¬ J.IsJustified v :=
  Iff.rfl

theorem isJustified_iff_outSet_nonempty (J : Justification PG) (v : V) :
    J.IsJustified v ↔ (J.outSet v).Nonempty :=
  Iff.rfl

theorem not_adj_of_isUnjustified {J : Justification PG} {v : V}
    (hu : J.IsUnjustified v) (w : V) : ¬ J.graph.Adj v w :=
  fun h ↦ hu ⟨w, h⟩

/-- Definition (Weakly winning, lines 335–337): `J = (V, D, H)` is weakly winning if for every
justified node `v`, its outgoing edges `Out_v` form a direct justification winning `v` for
`H(v)` under `H`. -/
def WeaklyWinning (J : Justification PG) : Prop :=
  ∀ v : V, J.IsJustified v → PG.WinsBy J.hyp (J.hyp v) v (J.outSet v)

theorem weaklyWinning_iff (J : Justification PG) :
    J.WeaklyWinning ↔ ∀ v : V, J.IsJustified v → PG.WinsBy J.hyp (J.hyp v) v (J.outSet v) :=
  Iff.rfl

/-- The parameter function `P_J : V ⇀ {0, 1}` restricting `H` to unjustified nodes (line 339). -/
noncomputable def inducedParam (J : Justification PG) (v : V) : Option Player := by
  classical
  exact if J.IsJustified v then none else some (J.hyp v)

/-- The parametrized parity game `PG_{P_J}` determined by `J` (line 339). -/
noncomputable abbrev inducedPPG (J : Justification PG) : ParamParityGame V :=
  ⟨PG, J.inducedParam⟩

theorem inducedPPG_param_eq_none_iff (J : Justification PG) (v : V) :
    J.inducedPPG.param v = none ↔ J.IsJustified v := by
  classical
  simp [inducedParam]

theorem inducedPPG_param_of_unjustified {J : Justification PG} {v : V}
    (hu : J.IsUnjustified v) : J.inducedPPG.param v = some (J.hyp v) := by
  classical
  have h : ¬ J.IsJustified v := hu
  simp [inducedParam, h]

/-- If `J` is weakly winning and `v` is justified with `O(v) = H(v)`, then `v` has a unique
outgoing neighbor in `J.graph`. -/
theorem WeaklyWinning.unique_out_of_owner_eq {J : Justification PG} (hww : J.WeaklyWinning)
    {v : V} (hj : J.IsJustified v) (hown : PG.owner v = J.hyp v) :
    ∃! w : V, J.graph.Adj v w := by
  obtain ⟨w, -, hout⟩ := (hww v hj).isDJ.eq_singleton_of_owner_eq hown
  refine ⟨w, ?_, ?_⟩
  · have : w ∈ J.outSet v := by rw [hout]; rfl
    exact this
  · intro u hu
    have : u ∈ J.outSet v := hu
    rw [hout] at this
    exact Set.mem_singleton_iff.mp this

/-- The partial strategy `σ_{J, α}` induced by a weakly winning justification `J`
(lines 341–343): `{(v, w) ∈ D | O(v) = H(v) = α}`. -/
noncomputable def inducedStrategy {J : Justification PG} (hww : J.WeaklyWinning)
    (α : Player) : Strategy PG α where
  choose v := by
    classical
    exact if h : J.IsJustified v ∧ PG.owner v = α ∧ J.hyp v = α then
      some (hww.unique_out_of_owner_eq h.1 (h.2.1.trans h.2.2.symm)).choose
    else
      none
  owner_eq v w hw := by
    classical
    split_ifs at hw with h
    · exact h.2.1
  adj_of_eq v w hw := by
    classical
    split_ifs at hw with h
    · injection hw with heq
      rw [← heq]
      exact J.le_game (hww.unique_out_of_owner_eq h.1 (h.2.1.trans h.2.2.symm)).choose_spec.1

theorem inducedStrategy_choose_eq_some_iff {J : Justification PG} (hww : J.WeaklyWinning)
    (α : Player) (v w : V) :
    (J.inducedStrategy hww α).choose v = some w ↔
      J.IsJustified v ∧ PG.owner v = α ∧ J.hyp v = α ∧ J.graph.Adj v w := by
  classical
  unfold inducedStrategy
  dsimp only
  split_ifs with h
  · constructor
    · intro hw
      injection hw with heq
      rw [← heq]
      exact ⟨h.1, h.2.1, h.2.2,
        (hww.unique_out_of_owner_eq h.1 (h.2.1.trans h.2.2.symm)).choose_spec.1⟩
    · rintro ⟨_, _, _, hadj⟩
      congr 1
      exact ((hww.unique_out_of_owner_eq h.1 (h.2.1.trans h.2.2.symm)).choose_spec.2 w hadj).symm
  · constructor
    · intro hw
      cases hw
    · rintro ⟨hj, hown, hhyp, _⟩
      exact absurd ⟨hj, hown, hhyp⟩ h

theorem inducedStrategy_domain {J : Justification PG} (hww : J.WeaklyWinning) (α : Player) :
    (J.inducedStrategy hww α).domain =
      { v | J.hyp v = α ∧ J.inducedPPG.param v = none ∧ PG.owner v = α } := by
  ext v
  rw [Strategy.mem_domain_iff, Set.mem_ofPred_eq, J.inducedPPG_param_eq_none_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hj, hown, hhyp, _⟩ := (inducedStrategy_choose_eq_some_iff hww α v w).mp hw
    exact ⟨hhyp, hj, hown⟩
  · rintro ⟨hhyp, hj, hown⟩
    obtain ⟨w, hadj⟩ := hj
    refine ⟨w, (inducedStrategy_choose_eq_some_iff hww α v w).mpr ⟨⟨w, hadj⟩, hown, hhyp, hadj⟩⟩

/-- A finite path of length `n` in `J.graph`. -/
def IsFinPath (J : Justification PG) (n : ℕ) (seq : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, J.graph.Adj (seq i.castSucc) (seq i.succ)

/-- An infinite path in `J.graph`. -/
def IsInfPath (J : Justification PG) (π : Cslib.ωSequence V) : Prop :=
  ∀ i : ℕ, J.graph.Adj (π i) (π (i + 1))

theorem isInfPath_iff (J : Justification PG) (π : Cslib.ωSequence V) :
    J.IsInfPath π ↔ ∀ i : ℕ, J.graph.Adj (π i) (π (i + 1)) :=
  Iff.rfl

/-- A cycle in `J` (line 380): a nonempty finite path of `n + 1 ≥ 1` edges ending at its
starting node. -/
def IsCycle (J : Justification PG) (n : ℕ) (seq : Fin (n + 2) → V) : Prop :=
  seq 0 = seq (Fin.last (n + 1)) ∧ ∀ i : Fin (n + 1), J.graph.Adj (seq i.castSucc) (seq i.succ)

/-- Reachability relation in `J.graph`: `J.Reaches u v` means `v` is reachable from `u` in `J`
(`u ∈ J↓_v`, equivalently `v ∈ J↑_u`). -/
def Reaches (J : Justification PG) (u v : V) : Prop :=
  Relation.ReflTransGen J.graph.Adj u v

theorem reaches_iff (J : Justification PG) (u v : V) :
    J.Reaches u v ↔ Relation.ReflTransGen J.graph.Adj u v :=
  Iff.rfl

theorem reaches_refl (J : Justification PG) (v : V) : J.Reaches v v :=
  Relation.ReflTransGen.refl

theorem reaches_trans {J : Justification PG} {u v w : V}
    (h1 : J.Reaches u v) (h2 : J.Reaches v w) : J.Reaches u w :=
  h1.trans h2

theorem reaches_single {J : Justification PG} {u v : V} (h : J.graph.Adj u v) : J.Reaches u v :=
  Relation.ReflTransGen.single h

/-! ### Proposition 1 (`prop:weaklywinning`, lines 345–350) -/

theorem WeaklyWinning.hyp_eq_of_adj {J : Justification PG} (hww : J.WeaklyWinning)
    {u v : V} (hadj : J.graph.Adj u v) : J.hyp u = J.hyp v :=
  ((hww u ⟨v, hadj⟩).hyp_eq v hadj).symm

theorem WeaklyWinning.hyp_eq_of_reaches {J : Justification PG} (hww : J.WeaklyWinning)
    {u v : V} (h : J.Reaches u v) : J.hyp u = J.hyp v := by
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (hww.hyp_eq_of_adj hadj)

/-- Proposition 1(i) (`prop:weaklywinning`): every finite path in `D` has constant hypothetical
winner `H`. -/
theorem WeaklyWinning.hyp_eq_along_finPath {J : Justification PG} (hww : J.WeaklyWinning)
    {n : ℕ} {seq : Fin (n + 1) → V} (hpath : J.IsFinPath n seq) (i : Fin (n + 1)) :
    J.hyp (seq i) = J.hyp (seq 0) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_lt_succ hk
    have hadj : J.graph.Adj (seq ⟨m, Nat.lt_succ_of_lt hm⟩) (seq ⟨m + 1, hk⟩) :=
      hpath ⟨m, hm⟩
    exact (hww.hyp_eq_of_adj hadj).symm.trans (ih (Nat.lt_succ_of_lt hm))

/-- Proposition 1(i) (`prop:weaklywinning`, infinite paths): every infinite path in `D` has
constant hypothetical winner `H`. -/
theorem WeaklyWinning.hyp_eq_along_infPath {J : Justification PG} (hww : J.WeaklyWinning)
    {π : Cslib.ωSequence V} (hpath : J.IsInfPath π) (i : ℕ) :
    J.hyp (π i) = J.hyp (π 0) := by
  induction i with
  | zero => rfl
  | succ m ih => exact (hww.hyp_eq_of_adj (hpath m)).symm.trans ih

/-- Proposition 1(ii) (`prop:weaklywinning`): every finite play of `PG_{P_J}` starting at `v`
that stays in `D` is won by `H(v)`. -/
theorem WeaklyWinning.finitePlay_winner {J : Justification PG} (hww : J.WeaklyWinning)
    {n : ℕ} {seq : Fin (n + 1) → V}
    {hstep : ∀ i : Fin n, J.inducedPPG.game.graph.Adj (seq i.castSucc) (seq i.succ)}
    {hnonparam : ∀ i : Fin n, J.inducedPPG.param (seq i.castSucc) = none}
    {hparam : (J.inducedPPG.param (seq (Fin.last n))).isSome}
    (hD : (ParamParityGame.PPGPlay.finite n seq hstep hnonparam hparam).InSubgraph J.graph) :
    (ParamParityGame.PPGPlay.finite n seq hstep hnonparam hparam).winner = J.hyp (seq 0) := by
  rw [ParamParityGame.PPGPlay.inSubgraph_finite_iff] at hD
  rw [ParamParityGame.PPGPlay.winner_finite]
  have hunj : J.IsUnjustified (seq (Fin.last n)) := by
    intro hj
    have hnone := (J.inducedPPG_param_eq_none_iff (seq (Fin.last n))).mpr hj
    rw [hnone] at hparam
    simp at hparam
  have hp : J.inducedParam (seq (Fin.last n)) = some (J.hyp (seq (Fin.last n))) :=
    J.inducedPPG_param_of_unjustified hunj
  have heq : J.hyp (seq (Fin.last n)) = J.hyp (seq 0) :=
    hww.hyp_eq_along_finPath hD (Fin.last n)
  have hget : (J.inducedParam (seq (Fin.last n))).get hparam = J.hyp (seq (Fin.last n)) := by
    simp [hp]
  exact hget.trans heq

/-- Proposition 1(iii) (`prop:weaklywinning`): every play in `D` starting at a node with
`H(v) = α` is consistent with `σ_{J, α}`. -/
theorem WeaklyWinning.inSubgraph_consistent {J : Justification PG} (hww : J.WeaklyWinning)
    {α : Player} {π : ParamParityGame.PPGPlay J.inducedPPG}
    (hD : π.InSubgraph J.graph) :
    π.Consistent (J.inducedStrategy hww α) := by
  cases π with
  | finite n seq hstep hnonparam hparam =>
    rw [ParamParityGame.PPGPlay.inSubgraph_finite_iff] at hD
    rw [ParamParityGame.PPGPlay.consistent_finite_iff]
    intro i w hw
    obtain ⟨hj, hown, hhyp, hadj_w⟩ := (inducedStrategy_choose_eq_some_iff hww α _ w).mp hw
    have hadj_next : J.graph.Adj (seq i.castSucc) (seq i.succ) := hD i
    have huniq := hww.unique_out_of_owner_eq hj (hown.trans hhyp.symm)
    have h1 := huniq.choose_spec.2 w hadj_w
    have h2 := huniq.choose_spec.2 (seq i.succ) hadj_next
    exact h2.trans h1.symm
  | infinite seq hstep hnonparam =>
    rw [ParamParityGame.PPGPlay.inSubgraph_infinite_iff] at hD
    rw [ParamParityGame.PPGPlay.consistent_infinite_iff, Strategy.playConsistent_iff]
    intro i w hw
    obtain ⟨hj, hown, hhyp, hadj_w⟩ := (inducedStrategy_choose_eq_some_iff hww α _ w).mp hw
    have hadj_next : J.graph.Adj (seq i) (seq (i + 1)) := hD i
    have huniq := hww.unique_out_of_owner_eq hj (hown.trans hhyp.symm)
    have h1 := huniq.choose_spec.2 w hadj_w
    have h2 := huniq.choose_spec.2 (seq (i + 1)) hadj_next
    exact h2.trans h1.symm

/-- Proposition 1(iv) (`prop:weaklywinning`): every play of `PG_{P_J}` starting in `v`
consistent with `σ_{J, H(v)}` is a path in `D`. -/
theorem WeaklyWinning.consistent_inSubgraph {J : Justification PG} (hww : J.WeaklyWinning)
    {π : ParamParityGame.PPGPlay J.inducedPPG}
    (hcons : π.Consistent (J.inducedStrategy hww (J.hyp π.start))) :
    π.InSubgraph J.graph := by
  cases π with
  | finite n seq hstep hnonparam hparam =>
    rw [ParamParityGame.PPGPlay.start_finite] at hcons
    rw [ParamParityGame.PPGPlay.consistent_finite_iff] at hcons
    rw [ParamParityGame.PPGPlay.inSubgraph_finite_iff]
    set α := J.hyp (seq 0)
    have hinv : ∀ k (hk : k ≤ n),
        J.hyp (seq ⟨k, Nat.lt_succ_of_le hk⟩) = α ∧
        ∀ j (hj : j < k),
          J.graph.Adj (seq ⟨j, by omega⟩) (seq ⟨j + 1, by omega⟩) := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨hhyp_m, hprev⟩ := ih (Nat.le_of_succ_le hk)
        have hm : m < n := Nat.lt_of_succ_le hk
        have hjm : J.IsJustified (seq ⟨m, Nat.lt_succ_of_lt hm⟩) :=
          (J.inducedPPG_param_eq_none_iff _).mp (hnonparam ⟨m, hm⟩)
        have hadj_m :
            J.graph.Adj (seq ⟨m, Nat.lt_succ_of_lt hm⟩) (seq ⟨m + 1, Nat.lt_succ_of_le hk⟩) := by
          by_cases hown : PG.owner (seq ⟨m, Nat.lt_succ_of_lt hm⟩) = α
          · obtain ⟨w, hw_adj⟩ := hjm
            have hchoose :
                (J.inducedStrategy hww α).choose (seq ⟨m, Nat.lt_succ_of_lt hm⟩) = some w :=
              (inducedStrategy_choose_eq_some_iff hww α _ w).mpr
                ⟨⟨w, hw_adj⟩, hown, hhyp_m, hw_adj⟩
            have hnext : seq ⟨m + 1, Nat.lt_succ_of_le hk⟩ = w := hcons ⟨m, hm⟩ w hchoose
            rw [hnext]
            exact hw_adj
          · have hown' :
                PG.owner (seq ⟨m, Nat.lt_succ_of_lt hm⟩) ≠
                  J.hyp (seq ⟨m, Nat.lt_succ_of_lt hm⟩) := by
              rw [hhyp_m]; exact hown
            have hout := (hww _ hjm).isDJ.eq_out_of_owner_ne hown'
            have hmem :
                seq ⟨m + 1, Nat.lt_succ_of_le hk⟩ ∈ J.outSet (seq ⟨m, Nat.lt_succ_of_lt hm⟩) := by
              rw [hout]
              exact hstep ⟨m, hm⟩
            exact hmem
        refine ⟨(hww.hyp_eq_of_adj hadj_m).symm.trans hhyp_m, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hprev j hlt
        · exact hadj_m
    intro i
    exact (hinv n le_rfl).2 i.val i.isLt
  | infinite seq hstep hnonparam =>
    rw [ParamParityGame.PPGPlay.start_infinite] at hcons
    rw [ParamParityGame.PPGPlay.consistent_infinite_iff, Strategy.playConsistent_iff] at hcons
    rw [ParityGame.isPlay_iff] at hstep
    rw [ParamParityGame.PPGPlay.inSubgraph_infinite_iff]
    set α := J.hyp (seq 0)
    have hinv : ∀ k : ℕ, J.hyp (seq k) = α ∧ ∀ j < k, J.graph.Adj (seq j) (seq (j + 1)) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨hhyp_m, hprev⟩ := ih
        have hjm : J.IsJustified (seq m) :=
          (J.inducedPPG_param_eq_none_iff (seq m)).mp (hnonparam m)
        have hadj_m : J.graph.Adj (seq m) (seq (m + 1)) := by
          by_cases hown : PG.owner (seq m) = α
          · obtain ⟨w, hw_adj⟩ := hjm
            have hchoose : (J.inducedStrategy hww α).choose (seq m) = some w :=
              (inducedStrategy_choose_eq_some_iff hww α _ w).mpr
                ⟨⟨w, hw_adj⟩, hown, hhyp_m, hw_adj⟩
            have hnext : seq (m + 1) = w := hcons m w hchoose
            rw [hnext]
            exact hw_adj
          · have hown' : PG.owner (seq m) ≠ J.hyp (seq m) := by rw [hhyp_m]; exact hown
            have hout := (hww _ hjm).isDJ.eq_out_of_owner_ne hown'
            have hmem : seq (m + 1) ∈ J.outSet (seq m) := by
              rw [hout]
              exact hstep m
            exact hmem
        refine ⟨(hww.hyp_eq_of_adj hadj_m).symm.trans hhyp_m, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hprev j hlt
        · exact hadj_m
    intro i
    exact (hinv (i + 1)).2 i (Nat.lt_succ_self i)

/-- Combined statement of Proposition 1 (`prop:weaklywinning`, lines 345–350). -/
theorem prop_weaklyWinning {J : Justification PG} (hww : J.WeaklyWinning) :
    (∀ (n : ℕ) (seq : Fin (n + 1) → V), J.IsFinPath n seq →
      ∀ i, J.hyp (seq i) = J.hyp (seq 0)) ∧
    (∀ (π : Cslib.ωSequence V), J.IsInfPath π → ∀ i, J.hyp (π i) = J.hyp (π 0)) ∧
    (∀ (n : ℕ) (seq : Fin (n + 1) → V)
      (hstep : ∀ i : Fin n, J.inducedPPG.game.graph.Adj (seq i.castSucc) (seq i.succ))
      (hnonparam : ∀ i : Fin n, J.inducedPPG.param (seq i.castSucc) = none)
      (hparam : (J.inducedPPG.param (seq (Fin.last n))).isSome),
      (ParamParityGame.PPGPlay.finite n seq hstep hnonparam hparam).InSubgraph J.graph →
      (ParamParityGame.PPGPlay.finite n seq hstep hnonparam hparam).winner = J.hyp (seq 0)) ∧
    (∀ (α : Player) (π : ParamParityGame.PPGPlay J.inducedPPG),
      π.InSubgraph J.graph → π.Consistent (J.inducedStrategy hww α)) ∧
    (∀ (π : ParamParityGame.PPGPlay J.inducedPPG),
      π.Consistent (J.inducedStrategy hww (J.hyp π.start)) → π.InSubgraph J.graph) :=
  ⟨fun _ _ hpath i ↦ hww.hyp_eq_along_finPath hpath i,
   fun _ hpath i ↦ hww.hyp_eq_along_infPath hpath i,
   fun _ _ _ _ _ hD ↦ hww.finitePlay_winner hD,
   fun _ _ hD ↦ hww.inSubgraph_consistent hD,
   fun _ hcons ↦ hww.consistent_inSubgraph hcons⟩

/-! ### Winning Justifications and Theorem 1 (lines 352–363) -/

/-- Definition (Winning, lines 352–356): `J = (V, D, H)` is winning if it is weakly winning and
every infinite path `⟨v_1, v_2, ...⟩` in `D` is won in `PG` by `H(v_1)`. -/
structure Winning (J : Justification PG) : Prop where
  /-- `J` is weakly winning. -/
  weaklyWinning : J.WeaklyWinning
  /-- Every infinite path in `D` is won by the hypothetical winner of its starting node. -/
  infPath_winner : ∀ π : Cslib.ωSequence V, J.IsInfPath π → PG.playWinner π = J.hyp (π 0)

/-- Theorem 1 (lines 360–363): If `J = (V, D, H)` is a winning justification, then `H` is the
winning function `W_{PG_{P_J}}` of `PG_{P_J}`, with winning strategies `σ_{J, 0}` and
`σ_{J, 1}`. -/
theorem Winning.solves_inducedPPG {J : Justification PG} (hwin : J.Winning) :
    J.inducedPPG.IsSolution J.hyp
      (J.inducedStrategy hwin.weaklyWinning .even) (J.inducedStrategy hwin.weaklyWinning .odd) := by
  refine ⟨J.inducedStrategy_domain hwin.weaklyWinning .even,
    J.inducedStrategy_domain hwin.weaklyWinning .odd, ?_, ?_⟩
  · intro v hv
    rw [ParamParityGame.isWinningStrategy_iff]
    intro π hstart hcons
    have hcons' : π.Consistent (J.inducedStrategy hwin.weaklyWinning (J.hyp π.start)) := by
      rwa [hstart, hv]
    have hD := hwin.weaklyWinning.consistent_inSubgraph hcons'
    cases π with
    | finite n seq hstep hnonparam hparam =>
      rw [ParamParityGame.PPGPlay.start_finite] at hstart
      exact (hwin.weaklyWinning.finitePlay_winner hD).trans (by rw [hstart, hv])
    | infinite seq hstep hnonparam =>
      rw [ParamParityGame.PPGPlay.start_infinite] at hstart
      rw [ParamParityGame.PPGPlay.inSubgraph_infinite_iff] at hD
      rw [ParamParityGame.PPGPlay.winner_infinite]
      exact (hwin.infPath_winner seq hD).trans (by rw [hstart, hv])
  · intro v hv
    rw [ParamParityGame.isWinningStrategy_iff]
    intro π hstart hcons
    have hcons' : π.Consistent (J.inducedStrategy hwin.weaklyWinning (J.hyp π.start)) := by
      rwa [hstart, hv]
    have hD := hwin.weaklyWinning.consistent_inSubgraph hcons'
    cases π with
    | finite n seq hstep hnonparam hparam =>
      rw [ParamParityGame.PPGPlay.start_finite] at hstart
      exact (hwin.weaklyWinning.finitePlay_winner hD).trans (by rw [hstart, hv])
    | infinite seq hstep hnonparam =>
      rw [ParamParityGame.PPGPlay.start_infinite] at hstart
      rw [ParamParityGame.PPGPlay.inSubgraph_infinite_iff] at hD
      rw [ParamParityGame.PPGPlay.winner_infinite]
      exact (hwin.infPath_winner seq hD).trans (by rw [hstart, hv])

/-- Corollary of Theorem 1: when a winning justification `J` has no unjustified nodes, it solves
the original parity game `PG`. -/
theorem Winning.solves_game {J : Justification PG} (hwin : J.Winning)
    (hall : ∀ v : V, J.IsJustified v) :
    PG.IsSolution J.hyp
      (J.inducedStrategy hwin.weaklyWinning .even) (J.inducedStrategy hwin.weaklyWinning .odd) := by
  have hsol := hwin.solves_inducedPPG
  have hnone : ∀ v : V, J.inducedParam v = none :=
    fun v ↦ (J.inducedPPG_param_eq_none_iff v).mpr (hall v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hnone] using hsol.dom_even
  · simpa [hnone] using hsol.dom_odd
  · intro v hv
    rw [Strategy.isWinningFrom_iff]
    intro π hplay hcons
    rw [ParityGame.isPlayFrom_iff] at hplay
    have hwin_ev := hsol.win_even v hv
    rw [ParamParityGame.isWinningStrategy_iff] at hwin_ev
    have hw := hwin_ev (.infinite π hplay.2 fun i ↦ hnone (π i))
      ((ParamParityGame.PPGPlay.start_infinite _ _ _).trans hplay.1)
      ((ParamParityGame.PPGPlay.consistent_infinite_iff _ _ _ _).mpr hcons)
    simpa [ParamParityGame.PPGPlay.winner_infinite] using hw
  · intro v hv
    rw [Strategy.isWinningFrom_iff]
    intro π hplay hcons
    rw [ParityGame.isPlayFrom_iff] at hplay
    have hwin_od := hsol.win_odd v hv
    rw [ParamParityGame.isWinningStrategy_iff] at hwin_od
    have hw := hwin_od (.infinite π hplay.2 fun i ↦ hnone (π i))
      ((ParamParityGame.PPGPlay.start_infinite _ _ _).trans hplay.1)
      ((ParamParityGame.PPGPlay.consistent_infinite_iff _ _ _ _).mpr hcons)
    simpa [ParamParityGame.PPGPlay.winner_infinite] using hw

/-! ### Section 4.1: Operations on Weakly Winning Justifications and Proposition 2 -/

/-- Single-node justification update `J[v : dj, α]` (lines 370–373): replaces the outgoing
edges of `v` with `dj` and sets `H'(v) := α`. -/
noncomputable def update (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) : Justification PG where
  graph := ⟨fun u w ↦ (u = v ∧ w ∈ dj) ∨ (u ≠ v ∧ J.graph.Adj u w)⟩
  le_game := by
    rintro u w (⟨rfl, hw⟩ | ⟨_, hw⟩)
    · exact hdj w hw
    · exact J.le_game hw
  hyp u := by
    classical
    exact if u = v then α else J.hyp u

theorem update_adj_iff (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) (u w : V) :
    (J.update v dj hdj α).graph.Adj u w ↔ (u = v ∧ w ∈ dj) ∨ (u ≠ v ∧ J.graph.Adj u w) :=
  Iff.rfl

theorem update_adj_eq_iff (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) (w : V) :
    (J.update v dj hdj α).graph.Adj v w ↔ w ∈ dj := by
  simp [update_adj_iff]

theorem update_adj_ne_iff (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) {u : V} (hne : u ≠ v) (w : V) :
    (J.update v dj hdj α).graph.Adj u w ↔ J.graph.Adj u w := by
  simp [update_adj_iff, hne]

theorem update_hyp_eq (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) :
    (J.update v dj hdj α).hyp v = α := by
  classical
  simp [update]

theorem update_hyp_ne (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) {u : V} (hne : u ≠ v) :
    (J.update v dj hdj α).hyp u = J.hyp u := by
  classical
  simp [update, hne]

theorem update_outSet_eq (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) :
    (J.update v dj hdj α).outSet v = dj := by
  ext w
  exact update_adj_eq_iff J v dj hdj α w

theorem update_outSet_ne (J : Justification PG) (v : V) (dj : Set V)
    (hdj : ∀ w ∈ dj, PG.graph.Adj v w) (α : Player) {u : V} (hne : u ≠ v) :
    (J.update v dj hdj α).outSet u = J.outSet u := by
  ext w
  exact update_adj_ne_iff J v dj hdj α hne w

/-- Batch reset operation `J[v : ∅, H_f(v) | v ∈ S]` (lines 374–376): removes all outgoing edges
from nodes in `S` and sets `H'(v) := H_f(v)` for `v ∈ S`. -/
noncomputable def resetSet (J : Justification PG) (S : Set V) (Hf : V → Player) :
    Justification PG where
  graph := ⟨fun u w ↦ u ∉ S ∧ J.graph.Adj u w⟩
  le_game := fun _ _ h ↦ J.le_game h.2
  hyp u := by
    classical
    exact if u ∈ S then Hf u else J.hyp u

theorem resetSet_adj_iff (J : Justification PG) (S : Set V) (Hf : V → Player) (u w : V) :
    (J.resetSet S Hf).graph.Adj u w ↔ u ∉ S ∧ J.graph.Adj u w :=
  Iff.rfl

theorem resetSet_hyp_mem (J : Justification PG) (S : Set V) (Hf : V → Player)
    {u : V} (hu : u ∈ S) : (J.resetSet S Hf).hyp u = Hf u := by
  classical
  simp [resetSet, hu]

theorem resetSet_hyp_not_mem (J : Justification PG) (S : Set V) (Hf : V → Player)
    {u : V} (hu : u ∉ S) : (J.resetSet S Hf).hyp u = J.hyp u := by
  classical
  simp [resetSet, hu]

theorem resetSet_isUnjustified_of_mem (J : Justification PG) (S : Set V) (Hf : V → Player)
    {u : V} (hu : u ∈ S) : (J.resetSet S Hf).IsUnjustified u := by
  rintro ⟨w, h⟩
  exact h.1 hu

/-- `S` is closed under incoming edges in `J` (`v ∈ S ∧ (w, v) ∈ D → w ∈ S`). -/
def ClosedUnderIncoming (J : Justification PG) (S : Set V) : Prop :=
  ∀ ⦃w v : V⦄, v ∈ S → J.graph.Adj w v → w ∈ S

theorem closedUnderIncoming_iff (J : Justification PG) (S : Set V) :
    J.ClosedUnderIncoming S ↔ ∀ ⦃w v : V⦄, v ∈ S → J.graph.Adj w v → w ∈ S :=
  Iff.rfl

/-- Proposition 2(i) (`prop:operations`, line 385): if `J` is weakly winning, `H(v) = ᾱ`, `v`
has no incoming edges in `J`, and `dj` wins `v` for `α` under `H`, then `J' = J[v : dj, α]` is
weakly winning and has no cycles containing an edge from `dj`. -/
theorem prop_operations_i {J : Justification PG} (hww : J.WeaklyWinning)
    {v : V} {α : Player} {dj : Set V}
    (hHv : J.hyp v = α.opponent)
    (hnoin : ∀ u : V, ¬ J.graph.Adj u v)
    (hwins : PG.WinsBy J.hyp α v dj) :
    let J' := J.update v dj (fun _ hw ↦ hwins.isDJ.adj hw) α
    J'.WeaklyWinning ∧
      ∀ (n : ℕ) (seq : Fin (n + 2) → V), J'.IsCycle n seq →
        ¬ ∃ i : Fin (n + 1), seq i.castSucc = v ∧ seq i.succ ∈ dj := by
  intro J'
  have hv_not_mem : v ∉ dj := by
    intro hmem
    have h1 := hwins.hyp_eq v hmem
    rw [hHv] at h1
    exact Player.opponent_ne α h1
  have hnoin' : ∀ u : V, ¬ J'.graph.Adj u v := by
    intro u hadj
    rcases (update_adj_iff J v dj _ α u v).mp hadj with ⟨_, hmem⟩ | ⟨_, hold⟩
    · exact hv_not_mem hmem
    · exact hnoin u hold
  constructor
  · intro u hju
    by_cases huv : u = v
    · subst huv
      rw [update_outSet_eq, update_hyp_eq]
      refine ⟨hwins.isDJ, fun w hw ↦ ?_⟩
      have hne : w ≠ u := fun heq ↦ hv_not_mem (heq ▸ hw)
      rw [update_hyp_ne _ _ _ _ _ hne]
      exact hwins.hyp_eq w hw
    · rw [update_outSet_ne _ _ _ _ _ huv, update_hyp_ne _ _ _ _ _ huv]
      have hju_old : J.IsJustified u := by
        obtain ⟨w, hw⟩ := hju
        exact ⟨w, (update_adj_ne_iff J v dj _ α huv w).mp hw⟩
      refine ⟨(hww u hju_old).isDJ, fun w hw ↦ ?_⟩
      have hne : w ≠ v := fun heq ↦ hnoin u (heq ▸ hw)
      rw [update_hyp_ne _ _ _ _ _ hne]
      exact (hww u hju_old).hyp_eq w hw
  · intro n seq hcyc ⟨i, hi_v, _⟩
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      have hlast : seq (Fin.last (n + 1)) = v := hcyc.1.symm.trans hi_v
      have hadj := hcyc.2 (Fin.last n)
      have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [hsucc, hlast] at hadj
      exact hnoin' _ hadj
    | succ m =>
      have hm : m < n + 1 := Nat.lt_of_succ_lt hk
      have hadj := hcyc.2 ⟨m, hm⟩
      have hsucc : (⟨m, hm⟩ : Fin (n + 1)).succ = (⟨m + 1, hk⟩ : Fin (n + 1)).castSucc := by
        ext; simp
      rw [hsucc, hi_v] at hadj
      exact hnoin' _ hadj

/-- Proposition 2(ii) (`prop:operations`, line 387, faithful repaired form): if `J` is weakly
winning and `S` is closed under incoming edges in `J`, then `J' = J[v : ∅, H_f(v) | v ∈ S]` is
weakly winning, every cycle in `J'` is already a cycle in `J` (no new cycles, matching the
proof on lines 400–403), and moreover if `v ∈ S` then `J'` has no cycle containing any edge
from `v` (in particular no edge of `dj`). -/
theorem prop_operations_ii {J : Justification PG} (hww : J.WeaklyWinning)
    {S : Set V} (hclosed : J.ClosedUnderIncoming S) (Hf : V → Player) :
    let J' := J.resetSet S Hf
    J'.WeaklyWinning ∧
      (∀ (n : ℕ) (seq : Fin (n + 2) → V), J'.IsCycle n seq → J.IsCycle n seq) ∧
      (∀ v ∈ S, ∀ (dj : Set V) (n : ℕ) (seq : Fin (n + 2) → V), J'.IsCycle n seq →
        ¬ ∃ i : Fin (n + 1), seq i.castSucc = v ∧ seq i.succ ∈ dj) := by
  intro J'
  refine ⟨?_, ?_, ?_⟩
  · intro u hju
    obtain ⟨w₀, hw₀⟩ := hju
    have hu_not : u ∉ S := hw₀.1
    have hout : J'.outSet u = J.outSet u := by
      ext w
      simp [outSet, J', resetSet, hu_not]
    rw [hout, resetSet_hyp_not_mem _ _ _ hu_not]
    refine ⟨(hww u ⟨w₀, hw₀.2⟩).isDJ, fun w hw ↦ ?_⟩
    have hw_not : w ∉ S := fun hwS ↦ hu_not (hclosed hwS hw)
    rw [resetSet_hyp_not_mem _ _ _ hw_not]
    exact (hww u ⟨w₀, hw₀.2⟩).hyp_eq w hw
  · intro n seq hcyc
    exact ⟨hcyc.1, fun i ↦ (hcyc.2 i).2⟩
  · intro v hvS dj n seq hcyc ⟨i, hi_v, _⟩
    have hadj := hcyc.2 i
    rw [hi_v] at hadj
    exact hadj.1 hvS

/-- Counterexample to the literal copy-paste sentence in Proposition 2(ii) (`main.tex:387`):
when the outer node `v` with direct justification `dj` lies outside the reset set `S`,
`J' = J[u : ∅, H_f(u) | u ∈ S]` can still retain a pre-existing cycle using edges of `dj`. -/
theorem prop_operations_ii_literal_counterexample :
    ∃ (PG : ParityGame Bool) (J : Justification PG) (v : Bool) (dj : Set Bool)
      (S : Set Bool) (Hf : Bool → Player),
      J.WeaklyWinning ∧
      PG.WinsBy J.hyp .even v dj ∧
      J.ClosedUnderIncoming S ∧
      ∃ (n : ℕ) (seq : Fin (n + 2) → Bool),
        (J.resetSet S Hf).IsCycle n seq ∧
        ∃ i : Fin (n + 1), seq i.castSucc = v ∧ seq i.succ ∈ dj := by
  let PG : ParityGame Bool :=
    { graph := ⟨fun u w ↦ u = w⟩
      owner := fun _ ↦ .even
      priority := fun _ ↦ 0
      hasMove := fun u ↦ ⟨u, rfl⟩ }
  let J : Justification PG :=
    { graph := PG.graph
      le_game := le_rfl
      hyp := fun _ ↦ .even }
  refine ⟨PG, J, false, {false}, {true}, fun _ ↦ .odd, ?_, ?_, ?_, 0, fun _ ↦ false, ?_, ?_⟩
  · intro u _
    refine ⟨?_, fun w _ ↦ rfl⟩
    simp only [ParityGame.IsDirectJustification, PG, J, ↓reduceIte]
    refine ⟨u, rfl, ?_⟩
    ext w
    simp [outSet, eq_comm]
  · refine ⟨?_, fun w _ ↦ rfl⟩
    simp only [ParityGame.IsDirectJustification, PG, ↓reduceIte]
    exact ⟨false, rfl, rfl⟩
  · intro w u hu hadj
    have hwu : w = u := hadj
    rw [hwu]
    exact hu
  · refine ⟨rfl, fun i ↦ ?_⟩
    exact ⟨by simp, rfl⟩
  · exact ⟨0, rfl, rfl⟩

/-- Helper: in any cycle of `J[v : dj, α]` traversing an edge out of `v`, the target
`w = seq i₀.succ` lies in `dj`, and either `w = v` or `w` reaches `v` in `J`. -/
private theorem reaches_of_cycle_through_update {J : Justification PG} {v : V} {dj : Set V}
    {hdj : ∀ w ∈ dj, PG.graph.Adj v w} {α : Player}
    {n : ℕ} {seq : Fin (n + 2) → V}
    (hcyc : (J.update v dj hdj α).IsCycle n seq)
    {i₀ : Fin (n + 1)} (hi₀ : seq i₀.castSucc = v) :
    seq i₀.succ ∈ dj ∧ (seq i₀.succ = v ∨ J.Reaches (seq i₀.succ) v) := by
  have hadj0 := hcyc.2 i₀
  rw [hi₀, update_adj_eq_iff] at hadj0
  refine ⟨hadj0, ?_⟩
  let L := n + 1
  have hL : 0 < L := Nat.succ_pos n
  let walk : ℕ → V := fun k ↦ seq ⟨(i₀.val + 1 + k) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩
  have hwalk0 : walk 0 = seq i₀.succ := by
    dsimp only [walk]
    by_cases hlt : i₀.val + 1 < L
    · congr 1
      ext
      simp [Nat.mod_eq_of_lt hlt]
    · have heq : i₀.val + 1 = L := by omega
      have hlast : seq i₀.succ = seq (Fin.last L) := by
        congr 1; ext; simpa [L] using heq
      rw [hlast, ← hcyc.1]
      congr 1
      ext
      simp [heq]
  have hwalk_step : ∀ k : ℕ, (J.update v dj hdj α).graph.Adj (walk k) (walk (k + 1)) := by
    intro k
    set r := (i₀.val + 1 + k) % L
    have hr : r < L := Nat.mod_lt _ hL
    have hadj := hcyc.2 ⟨r, hr⟩
    have h1 : walk k = seq (⟨r, hr⟩ : Fin L).castSucc := rfl
    have h2 : walk (k + 1) = seq (⟨r, hr⟩ : Fin L).succ := by
      dsimp only [walk]
      have hmod : (i₀.val + 1 + (k + 1)) % L = (r + 1) % L := by
        rw [show i₀.val + 1 + (k + 1) = (i₀.val + 1 + k) + 1 by omega]
        exact (Nat.mod_add_mod _ _ _).symm
      by_cases hr1 : r + 1 < L
      · congr 1
        ext
        simp [hmod, Nat.mod_eq_of_lt hr1]
      · have heq : r + 1 = L := by omega
        have hlast : seq (⟨r, hr⟩ : Fin L).succ = seq (Fin.last L) := by
          congr 1; ext; simpa [L] using heq
        rw [hlast, ← hcyc.1]
        congr 1
        ext
        simp [hmod, heq]
    rw [h1, h2]
    exact hadj
  have hhit : ∃ k : ℕ, walk k = v := by
    refine ⟨n, ?_⟩
    dsimp only [walk]
    have hmod : (i₀.val + 1 + n) % L = i₀.val := by
      have : i₀.val + 1 + n = i₀.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
    have hfin : (⟨(i₀.val + 1 + n) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩ : Fin (n + 2)) =
        i₀.castSucc := by
      ext; exact hmod
    rw [hfin]
    exact hi₀
  classical
  set m := Nat.find hhit with hm_def
  have hm_eq : walk m = v := Nat.find_spec hhit
  cases hm : m with
  | zero =>
    left
    rw [← hwalk0, ← hm]
    exact hm_eq
  | succ k =>
    right
    have hreach : ∀ t ≤ k + 1, J.Reaches (walk 0) (walk t) := by
      intro t ht
      induction t with
      | zero => exact Relation.ReflTransGen.refl
      | succ s ih =>
        have hs_lt : s < m := by omega
        have hne : walk s ≠ v := Nat.find_min hhit hs_lt
        have hadj := (update_adj_ne_iff J v dj hdj α hne (walk (s + 1))).mp (hwalk_step s)
        exact (ih (by omega)).tail hadj
    rw [← hwalk0, ← hm_eq, hm]
    exact hreach (k + 1) le_rfl

/-- Proposition 2(iii) (`prop:operations`, lines 389–393): if `J` is weakly winning, `H(v) = α`,
and `dj` wins `v` for `α` under `H`, then `J' = J[v : dj, α]` is weakly winning; every new cycle
in `J'` passes through `v` and contains an edge `(v, w)` with `w ∈ dj`; and when `v ∉ dj` and
no `w ∈ dj` reaches `v` in `J`, there are no new cycles in `J'`. -/
theorem prop_operations_iii {J : Justification PG} (hww : J.WeaklyWinning)
    {v : V} {α : Player} {dj : Set V}
    (hHv : J.hyp v = α)
    (hwins : PG.WinsBy J.hyp α v dj) :
    let J' := J.update v dj (fun _ hw ↦ hwins.isDJ.adj hw) α
    J'.WeaklyWinning ∧
      (∀ (n : ℕ) (seq : Fin (n + 2) → V), J'.IsCycle n seq → ¬ J.IsCycle n seq →
        ∃ i : Fin (n + 1), seq i.castSucc = v ∧ seq i.succ ∈ dj) ∧
      (v ∉ dj → (∀ w ∈ dj, ¬ J.Reaches w v) →
        ∀ (n : ℕ) (seq : Fin (n + 2) → V), J'.IsCycle n seq → J.IsCycle n seq) := by
  intro J'
  have hhyp_eq : J'.hyp = J.hyp := by
    funext u
    by_cases huv : u = v
    · subst huv
      rw [update_hyp_eq, hHv]
    · exact update_hyp_ne _ _ _ _ _ huv
  have hnew_uses_dj :
      ∀ (n : ℕ) (seq : Fin (n + 2) → V), J'.IsCycle n seq → ¬ J.IsCycle n seq →
        ∃ i : Fin (n + 1), seq i.castSucc = v ∧ seq i.succ ∈ dj := by
    intro n seq hcyc hnot
    by_contra hnone
    push Not at hnone
    apply hnot
    refine ⟨hcyc.1, fun i ↦ ?_⟩
    rcases (update_adj_iff J v dj _ α _ _).mp (hcyc.2 i) with ⟨hv, hmem⟩ | ⟨_, hold⟩
    · exact absurd hmem (hnone i hv)
    · exact hold
  refine ⟨?_, hnew_uses_dj, ?_⟩
  · intro u hju
    rw [hhyp_eq]
    by_cases huv : u = v
    · subst huv
      rw [update_outSet_eq, hHv]
      exact hwins
    · rw [update_outSet_ne _ _ _ _ _ huv]
      have hju_old : J.IsJustified u := by
        obtain ⟨w, hw⟩ := hju
        exact ⟨w, (update_adj_ne_iff J v dj _ α huv w).mp hw⟩
      exact hww u hju_old
  · intro hv_not hno_reach n seq hcyc
    by_contra hnot
    obtain ⟨i, hi_v, _⟩ := hnew_uses_dj n seq hcyc hnot
    obtain ⟨hw_dj, hself | hreach⟩ := reaches_of_cycle_through_update hcyc hi_v
    · exact hv_not (hself ▸ hw_dj)
    · exact hno_reach _ hw_dj hreach

end Justification

end Papers.arxiv_2102_01440
