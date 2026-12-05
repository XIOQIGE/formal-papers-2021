module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Li, "Graph Based Answer Set
   Programming Solver Systems", arXiv:2109.08681, https://arxiv.org/abs/2109.08681, DOI:
   https://doi.org/10.4204/EPTCS.345.44. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2109_08681.ProgramDependencyGraph

/-!
# Bottom-Up Graph-Based Answer Set Solving (grASP): Signed Cycles, Condensation, and Splitting

This module formalizes the signed-cycle classification, virtual-node condensation, and splitting
foundations of the bottom-up `grASP` algorithm under standard Lean axioms, corresponding to
Fang Li, *Graph Based Answer Set Programming Solver Systems* (`arXiv:2109.08681v1`):

1. **Signed directed walks, cycle trichotomy, and isolated signed cycle semantics**:
   `EdgeSign`, `SignedWalk`, `SignedWalk.toArrowWalk`, `SignedWalk.IsCycle`,
   `SignedWalk.IsPositiveCycle`, `SignedWalk.IsEvenNegCycle`, `SignedWalk.IsOddNegCycle`,
   `SignedWalk.cycle_trichotomy`, `isolatedSignedCycleProgram`, and the complete answer-set
   characterization of positive, odd-negative, and positive-even-negative cycles together with
   `evenTwoCycleProgram` and `oddThreeCycleProgram`.
2. **Root nodes, SCC virtual-node condensation, and the Lifschitz–Turner Splitting Theorem**:
   `IsRootNode`, `eq_fact_of_isRootNode_depGraph`, `mem_iff_fact_mem_of_isRootNode`,
   `not_mem_of_isRootNode_of_forall_head_ne`, virtual-node condensation via `Digraph.SCC` and
   `Digraph.condensation` (`exists_root_virtualNode`), `IsSplittingSet`,
   `isSplittingSet_of_isRootNode`, `isSplittingSet_of_isSource_condensation`, `bottomProgram`,
   `partialEvalTop`, `splitting_theorem`, disjoint-program world multiplication
   (`isAnswerSet_disjointSumProgram_iff`, `disjoint_programs_answerSets_equiv`), and the 4-world
   root-merging benchmark (`regularAndTwoEvenCyclesProgram`,
   `four_worlds_regular_and_two_even_cycles`).

## Main declarations

- `Papers.arxiv_2109_08681.EdgeSign`, `Papers.arxiv_2109_08681.SignedWalk`,
  `Papers.arxiv_2109_08681.SignedWalk.IsCycle`,
  `Papers.arxiv_2109_08681.SignedWalk.IsPositiveCycle`,
  `Papers.arxiv_2109_08681.SignedWalk.IsEvenNegCycle`,
  `Papers.arxiv_2109_08681.SignedWalk.IsOddNegCycle`,
  `Papers.arxiv_2109_08681.SignedWalk.cycle_trichotomy`
- `Papers.arxiv_2109_08681.isolatedSignedCycleProgram`,
  `Papers.arxiv_2109_08681.not_isSupportedModel_isolatedSignedCycle_of_odd`,
  `Papers.arxiv_2109_08681.not_isAnswerSet_isolatedSignedCycle_of_odd`,
  `Papers.arxiv_2109_08681.answerSets_isolatedSignedCycle_of_even_pos`,
  `Papers.arxiv_2109_08681.isAnswerSet_isolatedSignedCycle_of_zero_iff`
- `Papers.arxiv_2109_08681.evenTwoCycleProgram`,
  `Papers.arxiv_2109_08681.isAnswerSet_evenTwoCycleProgram_iff`,
  `Papers.arxiv_2109_08681.oddThreeCycleProgram`,
  `Papers.arxiv_2109_08681.not_isAnswerSet_oddThreeCycleProgram`
- `Papers.arxiv_2109_08681.IsRootNode`,
  `Papers.arxiv_2109_08681.mem_iff_fact_mem_of_isRootNode`,
  `Papers.arxiv_2109_08681.exists_root_virtualNode`,
  `Papers.arxiv_2109_08681.IsSplittingSet`,
  `Papers.arxiv_2109_08681.isSplittingSet_of_isSource_condensation`,
  `Papers.arxiv_2109_08681.bottomProgram`, `Papers.arxiv_2109_08681.partialEvalTop`,
  `Papers.arxiv_2109_08681.splitting_theorem`,
  `Papers.arxiv_2109_08681.disjointSumProgram`,
  `Papers.arxiv_2109_08681.isAnswerSet_disjointSumProgram_iff`,
  `Papers.arxiv_2109_08681.disjoint_programs_answerSets_equiv`,
  `Papers.arxiv_2109_08681.four_worlds_regular_and_two_even_cycles`

## Source correspondence

- `example.tex` (`arXiv:2109.08681v1`):
  - `` (lines 183–186): `EdgeSign`, `SignedWalk`, `SignedWalk.IsCycle`,
    `SignedWalk.cycle_trichotomy`, `isolatedSignedCycleProgram`,
    `not_isAnswerSet_isolatedSignedCycle_of_odd`, `answerSets_isolatedSignedCycle_of_even_pos`,
    `isAnswerSet_isolatedSignedCycle_of_zero_iff`, `evenTwoCycleProgram`, `oddThreeCycleProgram`.
  - `` (lines 188–207): `IsRootNode`,
    `eq_fact_of_isRootNode_depGraph`, `mem_iff_fact_mem_of_isRootNode`,
    `not_mem_of_isRootNode_of_forall_head_ne`, `exists_root_virtualNode`, `IsSplittingSet`,
    `isSplittingSet_iff_no_incoming_depGraph`, `isSplittingSet_of_isRootNode`,
    `isSplittingSet_of_isSource_condensation`, `bottomProgram`, `partialEvalTop`,
    `splitting_theorem`, `disjointSumProgram`, `isAnswerSet_disjointSumProgram_iff`,
    `disjoint_programs_answerSets_equiv`, `regularAndTwoEvenCyclesProgram`,
    `four_worlds_regular_and_two_even_cycles`.

## Formalization Notes

- None.
-/

@[expose] public section
namespace Papers.arxiv_2109_08681

/-! ### Section 1: Signed Walks, Cycle Trichotomy, and Complete Signed Cycle Semantics -/
section SignedWalksAndCycles

/-- Polarity of a directed edge in a signed dependency graph. -/
inductive EdgeSign : Type
  /-- Positive dependency arc `u ->+ v`. -/
  | pos
  /-- Negative dependency arc `u ->- v`. -/
  | neg
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `EdgeSign`. -/
instance instFintypeEdgeSign : Fintype EdgeSign where
  elems := {.pos, .neg}
  complete := by rintro (_ | _) <;> simp

/-- Unary normal rule `v :- u.` or `v :- not u.` determined by `s : EdgeSign`. -/
def EdgeSign.toUnaryRule {Atom : Type*} (s : EdgeSign) (u v : Atom) : NormalRule Atom :=
  match s with
  | .pos => NormalRule.posUnary u v
  | .neg => NormalRule.negUnary u v

/-- Definitional unfolding of `EdgeSign.toUnaryRule`. -/
lemma EdgeSign.toUnaryRule_def {Atom : Type*} (s : EdgeSign) (u v : Atom) :
    s.toUnaryRule u v =
      match s with | .pos => NormalRule.posUnary u v | .neg => NormalRule.negUnary u v := rfl

/-- Evaluation of `EdgeSign.toUnaryRule` at `EdgeSign.pos`. -/
@[simp, grind =] lemma EdgeSign.toUnaryRule_pos {Atom : Type*} (u v : Atom) :
    EdgeSign.pos.toUnaryRule u v = NormalRule.posUnary u v := rfl

/-- Evaluation of `EdgeSign.toUnaryRule` at `EdgeSign.neg`. -/
@[simp, grind =] lemma EdgeSign.toUnaryRule_neg {Atom : Type*} (u v : Atom) :
    EdgeSign.neg.toUnaryRule u v = NormalRule.negUnary u v := rfl

/-- Head projection of `EdgeSign.toUnaryRule`. -/
@[simp, grind =] lemma EdgeSign.toUnaryRule_head {Atom : Type*} (s : EdgeSign) (u v : Atom) :
    (s.toUnaryRule u v).head = v := by cases s <;> simp

/-- Signed directed walk in `G : SignedDigraph V` starting at `v`, recording each traversed arc's
polarity. -/
inductive SignedWalk {V : Type*} (G : SignedDigraph V) (v : V) : V → Type _
  /-- Zero-step signed walk at `v`. -/
  | nil : SignedWalk G v v
  /-- Append a positive step `G.pos.Adj u w` to a walk from `v` to `u`. -/
  | consPos {u w : V} (p : SignedWalk G v u) (h : G.pos.Adj u w) : SignedWalk G v w
  /-- Append a negative step `G.neg.Adj u w` to a walk from `v` to `u`. -/
  | consNeg {u w : V} (p : SignedWalk G v u) (h : G.neg.Adj u w) : SignedWalk G v w

/-- Underlying unsigned `TauCeti.ArrowWalk` in `G.unionDigraph` of a signed walk `w`. -/
def SignedWalk.toArrowWalk {V : Type*} {G : SignedDigraph V} {u : V} :
    ∀ {v : V}, SignedWalk G u v → TauCeti.ArrowWalk G.unionDigraph.AdjHom u v
  | _, .nil => .nil u
  | _, .consPos p h => p.toArrowWalk.cons ⟨(G.unionDigraph_adj _ _).mpr (.inl h)⟩
  | _, .consNeg p h => p.toArrowWalk.cons ⟨(G.unionDigraph_adj _ _).mpr (.inr h)⟩

/-- Number of arcs traversed by a signed walk `w`. -/
def SignedWalk.length {V : Type*} {G : SignedDigraph V} {u : V} :
    ∀ {v : V}, SignedWalk G u v → ℕ
  | _, .nil => 0
  | _, .consPos p _ => p.length + 1
  | _, .consNeg p _ => p.length + 1

/-- Number of negative arcs traversed by a signed walk `w`. -/
def SignedWalk.negCount {V : Type*} {G : SignedDigraph V} {u : V} :
    ∀ {v : V}, SignedWalk G u v → ℕ
  | _, .nil => 0
  | _, .consPos p _ => p.negCount
  | _, .consNeg p _ => p.negCount + 1

/-- Ordered list of vertices visited by a signed walk `w`, matching `w.toArrowWalk.vertices`. -/
def SignedWalk.vertices {V : Type*} {G : SignedDigraph V} {u v : V} (w : SignedWalk G u v) :
    List V :=
  w.toArrowWalk.vertices

/-- Definitional unfolding of `SignedWalk.vertices`. -/
lemma SignedWalk.vertices_def {V : Type*} {G : SignedDigraph V} {u v : V} (w : SignedWalk G u v) :
    w.vertices = w.toArrowWalk.vertices := rfl

/-- Length of the empty signed walk `SignedWalk.nil`. -/
@[simp, grind =] lemma SignedWalk.length_nil {V : Type*} {G : SignedDigraph V} (v : V) :
    (SignedWalk.nil : SignedWalk G v v).length = 0 := rfl

/-- Length of `SignedWalk.consPos`. -/
@[simp, grind =] lemma SignedWalk.length_consPos {V : Type*} {G : SignedDigraph V} {v u x : V}
    (p : SignedWalk G v u) (h : G.pos.Adj u x) : (p.consPos h).length = p.length + 1 := rfl

/-- Length of `SignedWalk.consNeg`. -/
@[simp, grind =] lemma SignedWalk.length_consNeg {V : Type*} {G : SignedDigraph V} {v u x : V}
    (p : SignedWalk G v u) (h : G.neg.Adj u x) : (p.consNeg h).length = p.length + 1 := rfl

/-- Negative-edge count of `SignedWalk.nil`. -/
@[simp, grind =] lemma SignedWalk.negCount_nil {V : Type*} {G : SignedDigraph V} (v : V) :
    (SignedWalk.nil : SignedWalk G v v).negCount = 0 := rfl

/-- Appending a positive step preserves `SignedWalk.negCount`. -/
@[simp, grind =] lemma SignedWalk.negCount_consPos {V : Type*} {G : SignedDigraph V} {v u x : V}
    (p : SignedWalk G v u) (h : G.pos.Adj u x) : (p.consPos h).negCount = p.negCount := rfl

/-- Appending a negative step increments `SignedWalk.negCount`. -/
@[simp, grind =] lemma SignedWalk.negCount_consNeg {V : Type*} {G : SignedDigraph V} {v u x : V}
    (p : SignedWalk G v u) (h : G.neg.Adj u x) : (p.consNeg h).negCount = p.negCount + 1 := rfl

/-- `SignedWalk.toArrowWalk` preserves walk length. -/
@[simp] theorem SignedWalk.length_toArrowWalk {V : Type*} {G : SignedDigraph V} {u v : V}
    (w : SignedWalk G u v) : w.toArrowWalk.length = w.length := by
  induction w with
  | nil => rfl
  | consPos _ _ ih => exact congrArg Nat.succ ih
  | consNeg _ _ ih => exact congrArg Nat.succ ih

/-- Vertex list of `SignedWalk.nil`. -/
@[simp] theorem SignedWalk.vertices_nil {V : Type*} {G : SignedDigraph V} (v : V) :
    (SignedWalk.nil : SignedWalk G v v).vertices = [v] := rfl

/-- Vertex list of `SignedWalk.consPos`. -/
theorem SignedWalk.vertices_consPos {V : Type*} {G : SignedDigraph V} {v u x : V}
    (p : SignedWalk G v u) (h : G.pos.Adj u x) :
    (p.consPos h).vertices = p.vertices ++ [x] := by
  simp [SignedWalk.vertices, SignedWalk.toArrowWalk, List.concat_eq_append]

/-- Vertex list of `SignedWalk.consNeg`. -/
theorem SignedWalk.vertices_consNeg {V : Type*} {G : SignedDigraph V} {v u x : V}
    (p : SignedWalk G v u) (h : G.neg.Adj u x) :
    (p.consNeg h).vertices = p.vertices ++ [x] := by
  simp [SignedWalk.vertices, SignedWalk.toArrowWalk, List.concat_eq_append]

/-- The number of negative steps in a signed walk is at most its total length. -/
theorem SignedWalk.negCount_le_length {V : Type*} {G : SignedDigraph V} {u v : V}
    (w : SignedWalk G u v) : w.negCount ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | consPos _ _ ih => exact Nat.le_succ_of_le ih
  | consNeg _ _ ih => exact Nat.succ_le_succ ih

/-- A closed signed walk `w : SignedWalk G v v` is a simple directed cycle if it has positive
length and repeats no vertex after its initial vertex. -/
def SignedWalk.IsCycle {V : Type*} {G : SignedDigraph V} {v : V} (w : SignedWalk G v v) : Prop :=
  0 < w.length ∧ w.vertices.tail.Nodup

/-- Definitional unfolding of `SignedWalk.IsCycle`. -/
lemma SignedWalk.isCycle_def {V : Type*} {G : SignedDigraph V} {v : V} (w : SignedWalk G v v) :
    w.IsCycle = (0 < w.length ∧ w.vertices.tail.Nodup) := rfl

/-- Unfolding equivalence for `SignedWalk.IsCycle`. -/
@[grind =] theorem SignedWalk.isCycle_iff {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : w.IsCycle ↔ 0 < w.length ∧ w.vertices.tail.Nodup := .rfl

/-- `w : SignedWalk G v v` is a signed cycle iff `w.toArrowWalk` is a `TauCeti.ArrowWalk.IsCycle`
in `G.unionDigraph`. -/
theorem SignedWalk.isCycle_iff_toArrowWalk {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : w.IsCycle ↔ w.toArrowWalk.IsCycle := by
  rw [SignedWalk.isCycle_iff, TauCeti.ArrowWalk.isCycle_def, SignedWalk.length_toArrowWalk,
    SignedWalk.vertices_def]

/-- A simple signed cycle with zero negative edges (`w.negCount = 0`). -/
def SignedWalk.IsPositiveCycle {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : Prop :=
  w.IsCycle ∧ w.negCount = 0

/-- Definitional unfolding of `SignedWalk.IsPositiveCycle`. -/
lemma SignedWalk.isPositiveCycle_def {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : w.IsPositiveCycle = (w.IsCycle ∧ w.negCount = 0) := rfl

/-- Unfolding equivalence for `SignedWalk.IsPositiveCycle`. -/
@[simp, grind =] theorem SignedWalk.isPositiveCycle_iff {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : w.IsPositiveCycle ↔ w.IsCycle ∧ w.negCount = 0 := .rfl

/-- A simple signed cycle with a positive even number of negative edges. -/
def SignedWalk.IsEvenNegCycle {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : Prop :=
  w.IsCycle ∧ 0 < w.negCount ∧ Even w.negCount

/-- Definitional unfolding of `SignedWalk.IsEvenNegCycle`. -/
lemma SignedWalk.isEvenNegCycle_def {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) :
    w.IsEvenNegCycle = (w.IsCycle ∧ 0 < w.negCount ∧ Even w.negCount) := rfl

/-- Unfolding equivalence for `SignedWalk.IsEvenNegCycle`. -/
@[simp, grind =] theorem SignedWalk.isEvenNegCycle_iff {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) :
    w.IsEvenNegCycle ↔ w.IsCycle ∧ 0 < w.negCount ∧ Even w.negCount := .rfl

/-- A simple signed cycle with an odd number of negative edges. -/
def SignedWalk.IsOddNegCycle {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : Prop :=
  w.IsCycle ∧ Odd w.negCount

/-- Definitional unfolding of `SignedWalk.IsOddNegCycle`. -/
lemma SignedWalk.isOddNegCycle_def {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : w.IsOddNegCycle = (w.IsCycle ∧ Odd w.negCount) := rfl

/-- Unfolding equivalence for `SignedWalk.IsOddNegCycle`. -/
@[simp, grind =] theorem SignedWalk.isOddNegCycle_iff {V : Type*} {G : SignedDigraph V} {v : V}
    (w : SignedWalk G v v) : w.IsOddNegCycle ↔ w.IsCycle ∧ Odd w.negCount := .rfl

/-- **Signed Cycle Trichotomy**: every simple signed cycle is exclusively a positive cycle, a
positive-even-negative cycle, or an odd-negative cycle. -/
theorem SignedWalk.cycle_trichotomy {V : Type*} {G : SignedDigraph V} {v : V}
    {w : SignedWalk G v v} (hc : w.IsCycle) :
    (w.IsPositiveCycle ∧ ¬ w.IsEvenNegCycle ∧ ¬ w.IsOddNegCycle) ∨
      (¬ w.IsPositiveCycle ∧ w.IsEvenNegCycle ∧ ¬ w.IsOddNegCycle) ∨
      (¬ w.IsPositiveCycle ∧ ¬ w.IsEvenNegCycle ∧ w.IsOddNegCycle) := by
  rcases Nat.even_or_odd w.negCount with hev | hodd
  · rcases Nat.eq_zero_or_pos w.negCount with h0 | hpos
    · exact .inl ⟨⟨hc, h0⟩, fun h ↦ (h0 ▸ h.2.1).false, fun h ↦ by
        have hodd0 : Odd 0 := h0 ▸ h.2; exact (Nat.not_odd_zero hodd0).elim⟩
    · exact .inr (.inl ⟨fun h ↦ (h.2 ▸ hpos).false, ⟨hc, hpos, hev⟩,
        fun h ↦ Nat.not_odd_iff_even.mpr hev h.2⟩)
  · exact .inr (.inr ⟨fun h ↦ Nat.not_odd_zero (h.2 ▸ hodd),
      fun h ↦ Nat.not_odd_iff_even.mpr h.2.2 hodd, ⟨hc, hodd⟩⟩)

/-- Canonical isolated signed `n`-cycle normal program on `Fin n`, where each `i + 1` has the
single unary rule from `i` of sign `signs i`. -/
def isolatedSignedCycleProgram (n : ℕ) [NeZero n] (signs : Fin n → EdgeSign) :
    Set (NormalRule (Fin n)) :=
  Set.range fun i : Fin n ↦ (signs i).toUnaryRule i (i + 1)

/-- Definitional unfolding of `isolatedSignedCycleProgram`. -/
lemma isolatedSignedCycleProgram_def (n : ℕ) [NeZero n] (signs : Fin n → EdgeSign) :
    isolatedSignedCycleProgram n signs =
      Set.range fun i : Fin n ↦ (signs i).toUnaryRule i (i + 1) := rfl

private def prefixNegCount {n : ℕ} (signs : Fin n → EdgeSign) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.val < k ∧ signs i = .neg).card

private lemma prefixNegCount_zero {n : ℕ} (signs : Fin n → EdgeSign) :
    prefixNegCount signs 0 = 0 := by
  simp [prefixNegCount]

private lemma prefixNegCount_succ {n : ℕ} (signs : Fin n → EdgeSign) (j : Fin n) :
    prefixNegCount signs (j.val + 1) =
      prefixNegCount signs j.val + if signs j = .neg then 1 else 0 := by
  classical
  have hsplit :
      ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.val < j.val + 1 ∧ signs i = .neg) =
        ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.val < j.val ∧ signs i = .neg) ∪
          if signs j = .neg then {j} else ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs with hj
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨hlt, hs⟩ ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
        · exact .inl ⟨h, hs⟩
        · exact .inr (Fin.ext heq)
      · rintro (⟨h, hs⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt h, hs⟩
        · exact ⟨Nat.lt_succ_self _, hj⟩
    · simp only [Finset.notMem_empty, or_false]
      refine ⟨fun ⟨hlt, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨h, hs⟩ ↦ ⟨Nat.lt_succ_of_lt h, hs⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
      · exact h
      · exact (hj (Fin.ext heq ▸ hs)).elim
  unfold prefixNegCount
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨-, hlt, -⟩; exact Nat.lt_irrefl _ hlt
    · exact Finset.disjoint_empty_right _

private lemma prefixNegCount_full {n : ℕ} (signs : Fin n → EdgeSign) :
    prefixNegCount signs n = (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card := by
  unfold prefixNegCount
  congr 1; ext i; simp

private lemma mem_immediateConsequence_isolatedSignedCycle_iff (n : ℕ) [NeZero n]
    (signs : Fin n → EdgeSign) (M : Set (Fin n)) (v : Fin n) :
    v ∈ immediateConsequence (isolatedSignedCycleProgram n signs) M ↔
      ((signs (v - 1) = .pos ∧ v - 1 ∈ M) ∨ (signs (v - 1) = .neg ∧ v - 1 ∉ M)) := by
  rw [mem_immediateConsequence_iff, isolatedSignedCycleProgram_def]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hhead, hbody⟩
    dsimp only at hhead hbody
    rw [EdgeSign.toUnaryRule_head] at hhead
    have hi : i = v - 1 := by subst hhead; exact (add_sub_cancel_right i 1).symm
    subst hi
    cases hs : signs (v - 1)
    · rw [hs, EdgeSign.toUnaryRule_pos, NormalRule.satisfiesBody_posUnary] at hbody
      exact .inl ⟨rfl, hbody⟩
    · rw [hs, EdgeSign.toUnaryRule_neg, NormalRule.satisfiesBody_negUnary] at hbody
      exact .inr ⟨rfl, hbody⟩
  · rintro (⟨hs, hm⟩ | ⟨hs, hnm⟩)
    · refine ⟨(signs (v - 1)).toUnaryRule (v - 1) (v - 1 + 1), ⟨v - 1, rfl⟩, ?_, ?_⟩
      · simp [sub_add_cancel]
      · rw [hs, EdgeSign.toUnaryRule_pos, NormalRule.satisfiesBody_posUnary]; exact hm
    · refine ⟨(signs (v - 1)).toUnaryRule (v - 1) (v - 1 + 1), ⟨v - 1, rfl⟩, ?_, ?_⟩
      · simp [sub_add_cancel]
      · rw [hs, EdgeSign.toUnaryRule_neg, NormalRule.satisfiesBody_negUnary]; exact hnm

private lemma val_add_one_of_lt {n : ℕ} [NeZero n] {i : Fin n} (h : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  have h1n : 1 < n := by omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h]

private lemma last_add_one_eq_zero (n : ℕ) [NeZero n] :
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) + 1 = 0 := by
  ext
  rw [Fin.val_add, Fin.val_one', Fin.val_zero]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with h1 | h2
  · subst h1; simp
  · rw [Nat.mod_eq_of_lt h2, Nat.sub_add_cancel (NeZero.pos n), Nat.mod_self]

private lemma supportedModel_parity_step {n : ℕ} [NeZero n] {signs : Fin n → EdgeSign}
    {M : Set (Fin n)} (hsupp : IsSupportedModel (isolatedSignedCycleProgram n signs) M) :
    ∀ (m : ℕ) (hm : m < n),
      ((⟨m, hm⟩ : Fin n) ∈ M ↔ (0 : Fin n) ∈ M) ↔ Even (prefixNegCount signs m) := by
  intro m hm
  induction m with
  | zero =>
    have hz : (⟨0, hm⟩ : Fin n) = 0 := Fin.ext rfl
    rw [hz, prefixNegCount_zero]; simp
  | succ k ih =>
    let j : Fin n := ⟨k, Nat.lt_of_succ_lt hm⟩
    have hj_succ : j + 1 = ⟨k + 1, hm⟩ := Fin.ext (val_add_one_of_lt hm)
    have hstep : (⟨k + 1, hm⟩ : Fin n) ∈ M ↔
        ((signs j = .pos ∧ j ∈ M) ∨ (signs j = .neg ∧ j ∉ M)) := by
      have hmem := (Set.ext_iff.mp hsupp (j + 1)).symm
      rw [mem_immediateConsequence_isolatedSignedCycle_iff, add_sub_cancel_right, hj_succ] at hmem
      exact hmem
    have ihk := ih (Nat.lt_of_succ_lt hm)
    change ((⟨k + 1, hm⟩ : Fin n) ∈ M ↔ (0 : Fin n) ∈ M) ↔ Even (prefixNegCount signs (j.val + 1))
    rw [prefixNegCount_succ]
    cases hs : signs j
    · simp only [hs, reduceCtorEq, false_and, or_false, true_and, ite_false, add_zero] at hstep ⊢
      exact (iff_congr hstep Iff.rfl).trans ihk
    · simp only [hs, reduceCtorEq, false_and, false_or, true_and, ite_true,
        Nat.even_add_one] at hstep ⊢
      rw [← ihk]; grind

private lemma supportedModel_wrap_even {n : ℕ} [NeZero n] {signs : Fin n → EdgeSign}
    {M : Set (Fin n)} (hsupp : IsSupportedModel (isolatedSignedCycleProgram n signs) M) :
    Even (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast := supportedModel_parity_step hsupp (n - 1) last.isLt
  have hzero_sub : (0 : Fin n) - 1 = last := by
    rw [← last_add_one_eq_zero n, add_sub_cancel_right]
  have h0 : (0 : Fin n) ∈ M ↔
      ((signs last = .pos ∧ last ∈ M) ∨ (signs last = .neg ∧ last ∉ M)) := by
    have hmem := (Set.ext_iff.mp hsupp 0).symm
    rwa [mem_immediateConsequence_isolatedSignedCycle_iff, hzero_sub] at hmem
  have hfull : prefixNegCount signs (last.val + 1) =
      (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card := by
    have hn : last.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
    rw [hn, prefixNegCount_full]
  rw [← hfull, prefixNegCount_succ]
  cases hs : signs last
  · simp only [hs, reduceCtorEq, false_and, or_false, true_and, ite_false, add_zero] at h0 ⊢
    exact hlast.mp h0.symm
  · simp only [hs, reduceCtorEq, false_and, false_or, true_and, ite_true,
      Nat.even_add_one] at h0 ⊢
    intro hev
    have hiff := hlast.mpr hev
    grind

/-- **Odd Signed Cycle Unsatisfiability (Supported Models)**: an isolated signed `n`-cycle with an
odd number of negative edges admits no supported model. -/
theorem not_isSupportedModel_isolatedSignedCycle_of_odd (n : ℕ) [NeZero n]
    (signs : Fin n → EdgeSign)
    (hOdd : Odd (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card)
    (M : Set (Fin n)) :
    ¬ IsSupportedModel (isolatedSignedCycleProgram n signs) M :=
  fun hsupp ↦ Nat.not_even_iff_odd.mpr hOdd (supportedModel_wrap_even hsupp)

/-- **Odd Signed Cycle Unsatisfiability (Answer Sets)**: an isolated signed `n`-cycle with an odd
number of negative edges admits no answer set. -/
theorem not_isAnswerSet_isolatedSignedCycle_of_odd (n : ℕ) [NeZero n]
    (signs : Fin n → EdgeSign)
    (hOdd : Odd (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card)
    (M : Set (Fin n)) :
    ¬ IsAnswerSet (isolatedSignedCycleProgram n signs) M :=
  fun hAns ↦ not_isSupportedModel_isolatedSignedCycle_of_odd n signs hOdd M hAns.isSupportedModel

private lemma isTight_isolatedSignedCycle_of_neg_pos {n : ℕ} [NeZero n] {signs : Fin n → EdgeSign}
    (hPos : 0 < (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card) :
    IsTight (isolatedSignedCycleProgram n signs) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hPos
  have hs₀ : signs i₀ = .neg := (Finset.mem_filter.mp hi₀).2
  let rank (x : Fin n) : ℕ := (x.val + n - (i₀.val + 1)) % n
  rw [isTight_def]
  refine Subrelation.wf (r := InvImage (· < ·) rank) (fun {u v} hadj ↦ ?_)
    (InvImage.wf rank Nat.lt_wfRel.wf)
  rw [depGraph_pos_adj, isolatedSignedCycleProgram_def] at hadj
  rcases hadj with ⟨_, ⟨i, rfl⟩, rfl, hu⟩
  dsimp only at hu ⊢
  cases hsi : signs i
  · rw [hsi, EdgeSign.toUnaryRule_pos, NormalRule.posUnary_posBody,
      Set.mem_singleton_iff] at hu
    subst hu
    rw [EdgeSign.toUnaryRule_head]
    have hne : u ≠ i₀ := fun heq ↦ by rw [heq, hs₀] at hsi; cases hsi
    have hval_ne : u.val ≠ i₀.val := fun heq ↦ hne (Fin.ext heq)
    change (u.val + n - (i₀.val + 1)) % n < ((u + 1).val + n - (i₀.val + 1)) % n
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hu1 : (u + 1).val = u.val + 1 := val_add_one_of_lt (Nat.lt_of_le_of_lt hlt i₀.isLt)
      have h1 : u.val + n - (i₀.val + 1) < n := by omega
      have h2 : u.val + 1 + n - (i₀.val + 1) < n := by omega
      rw [hu1, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt u.isLt) with htop | hlt_n
      · have hu_val : u.val = n - 1 := by omega
        have hu_last : u = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := Fin.ext hu_val
        have hu1 : (u + 1).val = 0 := by rw [hu_last, last_add_one_eq_zero]; rfl
        have h1 : (u.val + n - (i₀.val + 1)) % n = n - 1 - (i₀.val + 1) := by
          have heq : u.val + n - (i₀.val + 1) = (n - 1 - (i₀.val + 1)) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (0 + n - (i₀.val + 1)) % n = n - (i₀.val + 1) := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hu1, h1, h2]; omega
      · have hu1 : (u + 1).val = u.val + 1 := val_add_one_of_lt hlt_n
        have h1 : (u.val + n - (i₀.val + 1)) % n = u.val - (i₀.val + 1) := by
          have heq : u.val + n - (i₀.val + 1) = (u.val - (i₀.val + 1)) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u.val + 1 + n - (i₀.val + 1)) % n = u.val + 1 - (i₀.val + 1) := by
          have heq : u.val + 1 + n - (i₀.val + 1) = (u.val + 1 - (i₀.val + 1)) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hu1, h1, h2]; omega
  · rw [hsi, EdgeSign.toUnaryRule_neg, NormalRule.negUnary_posBody] at hu
    exact hu.elim

private def evenCyclePrimaryWorld (n : ℕ) (signs : Fin n → EdgeSign) : Set (Fin n) :=
  { j : Fin n | Even (prefixNegCount signs j.val) }

private lemma isSupportedModel_evenCyclePrimaryWorld {n : ℕ} [NeZero n]
    {signs : Fin n → EdgeSign}
    (hEven : Even (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card) :
    IsSupportedModel (isolatedSignedCycleProgram n signs) (evenCyclePrimaryWorld n signs) := by
  ext v
  rw [mem_immediateConsequence_isolatedSignedCycle_iff]
  by_cases hv : v.val = 0
  · obtain rfl : v = 0 := Fin.ext hv
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hzero_sub : (0 : Fin n) - 1 = last := by
      rw [← last_add_one_eq_zero n, add_sub_cancel_right]
    have h0_mem : (0 : Fin n) ∈ evenCyclePrimaryWorld n signs := by
      change Even (prefixNegCount signs 0); rw [prefixNegCount_zero]; exact Even.zero
    have hfull : prefixNegCount signs (last.val + 1) =
        (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card := by
      have hn : last.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
      rw [hn, prefixNegCount_full]
    have hstep := prefixNegCount_succ signs last
    rw [hfull] at hstep
    rw [hzero_sub, iff_true_right h0_mem]
    simp only [evenCyclePrimaryWorld, Set.mem_ofPred_eq]
    cases hs : signs last
    · rw [hs] at hstep; simp only [reduceCtorEq, ite_false, add_zero] at hstep
      exact .inl ⟨rfl, hstep ▸ hEven⟩
    · rw [hs] at hstep; simp only [ite_true] at hstep
      refine .inr ⟨rfl, fun hev_last ↦ ?_⟩
      have hodd_tot : Odd (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card := by
        rw [hstep]; exact hev_last.add_one
      exact Nat.not_even_iff_odd.mpr hodd_tot hEven
  · let j : Fin n := ⟨v.val - 1, by omega⟩
    have hj_add : j + 1 = v := by
      ext; rw [val_add_one_of_lt (by dsimp [j]; omega)]; dsimp [j]; omega
    have hv_val : v.val = j.val + 1 := by dsimp [j]; omega
    rw [← hj_add, add_sub_cancel_right]
    simp only [evenCyclePrimaryWorld, Set.mem_ofPred_eq]
    rw [hj_add, hv_val, prefixNegCount_succ signs j]
    cases hs : signs j
    · simp
    · simp [Nat.even_add_one]

private lemma isSupportedModel_compl_evenCyclePrimaryWorld {n : ℕ} [NeZero n]
    {signs : Fin n → EdgeSign}
    (hEven : Even (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card) :
    IsSupportedModel (isolatedSignedCycleProgram n signs) (evenCyclePrimaryWorld n signs)ᶜ := by
  ext v
  rw [mem_immediateConsequence_isolatedSignedCycle_iff]
  have hprim := Set.ext_iff.mp (isSupportedModel_evenCyclePrimaryWorld hEven) v
  rw [mem_immediateConsequence_isolatedSignedCycle_iff] at hprim
  cases hs : signs (v - 1) <;> simp only [hs, reduceCtorEq, false_and, true_and, or_false,
    false_or, Set.mem_compl_iff] at hprim ⊢ <;> grind

/-- **Even Signed Cycle Two-World Theorem**: an isolated signed `n`-cycle with a positive even
number of negative edges has **exactly two** answer sets, which are distinct and complementary. -/
theorem answerSets_isolatedSignedCycle_of_even_pos (n : ℕ) [NeZero n]
    (signs : Fin n → EdgeSign)
    (hPos : 0 < (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card)
    (hEven : Even (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card) :
    ∃ M₁ : Set (Fin n), M₁ ≠ M₁ᶜ ∧
      ∀ M : Set (Fin n),
        IsAnswerSet (isolatedSignedCycleProgram n signs) M ↔ M = M₁ ∨ M = M₁ᶜ := by
  have hTight := isTight_isolatedSignedCycle_of_neg_pos hPos
  refine ⟨evenCyclePrimaryWorld n signs, ?_, fun M ↦ ?_⟩
  · intro heq
    have h0 : (0 : Fin n) ∈ evenCyclePrimaryWorld n signs := by
      change Even (prefixNegCount signs 0); rw [prefixNegCount_zero]; exact Even.zero
    have h0c : (0 : Fin n) ∈ (evenCyclePrimaryWorld n signs)ᶜ := heq ▸ h0
    exact h0c h0
  · rw [isAnswerSet_iff_isSupportedModel_of_isTight hTight]
    refine ⟨fun hsupp ↦ ?_, ?_⟩
    · by_cases h0 : (0 : Fin n) ∈ M
      · left; ext j
        have hj := supportedModel_parity_step hsupp j.val j.isLt
        simp only [Fin.eta, h0, iff_true] at hj
        exact hj
      · right; ext j
        have hj := supportedModel_parity_step hsupp j.val j.isLt
        simp only [Fin.eta, h0, iff_false] at hj
        change j ∈ M ↔ ¬ Even (prefixNegCount signs j.val)
        grind
    · rintro (rfl | rfl)
      · exact isSupportedModel_evenCyclePrimaryWorld hEven
      · exact isSupportedModel_compl_evenCyclePrimaryWorld hEven

/-- **Positive Signed Cycle Unique Empty Answer Set**: an isolated signed `n`-cycle with zero
negative edges (`k = 0`) has `∅` as its unique answer set. -/
theorem isAnswerSet_isolatedSignedCycle_of_zero_iff (n : ℕ) [NeZero n]
    (signs : Fin n → EdgeSign)
    (hZero : (Finset.univ.filter fun i : Fin n ↦ signs i = .neg).card = 0)
    (M : Set (Fin n)) :
    IsAnswerSet (isolatedSignedCycleProgram n signs) M ↔ M = ∅ := by
  have hall_pos : ∀ i : Fin n, signs i = .pos := by
    intro i
    cases hs : signs i
    · rfl
    · have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ signs j = .neg) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩
      exact absurd (Finset.card_eq_zero.mp hZero ▸ hmem) (Finset.notMem_empty i)
  have hlfp : leastReductModel (isolatedSignedCycleProgram n signs) M = ∅ := by
    refine Set.Subset.antisymm (leastReductModel_le ?_) (Set.empty_subset _)
    rintro a ⟨_, ⟨i, rfl⟩, rfl, hpos, -⟩
    dsimp only at hpos
    rw [hall_pos i, EdgeSign.toUnaryRule_pos, NormalRule.posUnary_posBody] at hpos
    exact (hpos (Set.mem_singleton i)).elim
  rw [isAnswerSet_iff, hlfp, eq_comm]

/-- Concrete 2-atom negative even-cycle program `p :- not q. q :- not p.` over `TwoAtom`. -/
def evenTwoCycleProgram : Set (NormalRule TwoAtom) :=
  {NormalRule.negUnary .q .p, NormalRule.negUnary .p .q}

/-- Definitional unfolding of `evenTwoCycleProgram`. -/
lemma evenTwoCycleProgram_def :
    evenTwoCycleProgram = {NormalRule.negUnary .q .p, NormalRule.negUnary .p .q} := rfl

/-- `evenTwoCycleProgram` (`p :- not q. q :- not p.`) has exactly the two mutually exclusive answer
sets `{.p}` and `{.q}`. -/
theorem isAnswerSet_evenTwoCycleProgram_iff (M : Set TwoAtom) :
    IsAnswerSet evenTwoCycleProgram M ↔ M = {.p} ∨ M = {.q} := by
  have hTight : IsTight evenTwoCycleProgram := by
    rw [isTight_iff_isAcyclic_pos]
    intro v hv
    obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp hv
    rw [depGraph_pos_adj] at hadj
    rcases hadj with ⟨r, (rfl | rfl), -, hpos⟩ <;> simp at hpos
  rw [isAnswerSet_iff_isSupportedModel_of_isTight hTight, isSupportedModel_iff]
  constructor
  · intro h
    by_cases hp : TwoAtom.p ∈ M
    · left; ext a
      cases a
      · simp [hp]
      · simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
        intro hq
        rcases (h .p).mpr hp with ⟨r, (rfl | rfl), heq, hbody⟩
        · exact (NormalRule.satisfiesBody_negUnary .q .p M).mp hbody hq
        · cases heq
    · right; ext a
      cases a
      · simp [hp]
      · simp only [Set.mem_singleton_iff, iff_true]
        exact (h .q).mp ⟨NormalRule.negUnary .p .q, .inr rfl, rfl,
          (NormalRule.satisfiesBody_negUnary .p .q M).mpr hp⟩
  · rintro (rfl | rfl) <;> intro a <;> cases a <;> simp [evenTwoCycleProgram_def]

/-- Concrete 3-atom negative odd-cycle program `p :- not q. q :- not r. r :- not p.` on
`ThreeAtom`. -/
def oddThreeCycleProgram : Set (NormalRule ThreeAtom) :=
  {NormalRule.negUnary .q .p, NormalRule.negUnary .r .q, NormalRule.negUnary .p .r}

/-- Definitional unfolding of `oddThreeCycleProgram`. -/
lemma oddThreeCycleProgram_def :
    oddThreeCycleProgram =
      {NormalRule.negUnary .q .p, NormalRule.negUnary .r .q, NormalRule.negUnary .p .r} := rfl

/-- `oddThreeCycleProgram` (`p :- not q. q :- not r. r :- not p.`) is unsatisfiable. -/
theorem not_isAnswerSet_oddThreeCycleProgram (M : Set ThreeAtom) :
    ¬ IsAnswerSet oddThreeCycleProgram M := by
  intro hAns
  have hsupp := (isSupportedModel_iff oddThreeCycleProgram M).mp hAns.isSupportedModel
  have hp : ThreeAtom.p ∈ M ↔ ThreeAtom.q ∉ M := by
    rw [← hsupp .p]; simp [oddThreeCycleProgram_def]
  have hq : ThreeAtom.q ∈ M ↔ ThreeAtom.r ∉ M := by
    rw [← hsupp .q]; simp [oddThreeCycleProgram_def]
  have hr : ThreeAtom.r ∈ M ↔ ThreeAtom.p ∉ M := by
    rw [← hsupp .r]; simp [oddThreeCycleProgram_def]
  grind

end SignedWalksAndCycles

/-! ### Section 2: Root Nodes, Virtual-Node Condensation, and Lifschitz–Turner Splitting -/
section SplittingAndRootNodes

/-- A node `v` is a root node of `G : SignedDigraph V` if it has no incoming positive or negative
edges (`G.unionDigraph.IsSource v`). -/
def IsRootNode {V : Type*} (G : SignedDigraph V) (v : V) : Prop :=
  G.unionDigraph.IsSource v

/-- Definitional unfolding of `IsRootNode`. -/
lemma isRootNode_def {V : Type*} (G : SignedDigraph V) (v : V) :
    IsRootNode G v = G.unionDigraph.IsSource v := rfl

/-- Characterization of `IsRootNode` by absence of incoming positive and negative arcs. -/
@[grind =] theorem isRootNode_iff {V : Type*} (G : SignedDigraph V) (v : V) :
    IsRootNode G v ↔ (∀ u : V, ¬ G.pos.Adj u v) ∧ ∀ u : V, ¬ G.neg.Adj u v := by
  rw [isRootNode_def, Digraph.isSource_iff]
  simp only [SignedDigraph.unionDigraph_adj, not_or, forall_and]

/-- In any normal program `P`, every rule whose head is a root node `v` of `depGraph P` must be the
empty-body fact `NormalRule.fact v`. -/
theorem eq_fact_of_isRootNode_depGraph {Atom : Type*} {P : Set (NormalRule Atom)} {v : Atom}
    (hRoot : IsRootNode (depGraph P) v) {r : NormalRule Atom} (hrP : r ∈ P) (hhead : r.head = v) :
    r = NormalRule.fact v := by
  rcases (isRootNode_iff (depGraph P) v).mp hRoot with ⟨hpos, hneg⟩
  ext a
  · exact hhead
  · simp only [NormalRule.fact_posBody, Set.mem_empty_iff_false, iff_false]
    exact fun ha ↦ hpos a ((depGraph_pos_adj P a v).mpr ⟨r, hrP, hhead, ha⟩)
  · simp only [NormalRule.fact_negBody, Set.mem_empty_iff_false, iff_false]
    exact fun ha ↦ hneg a ((depGraph_neg_adj P a v).mpr ⟨r, hrP, hhead, ha⟩)

/-- A root node `v` of `depGraph P` belongs to an answer set `M` iff `NormalRule.fact v ∈ P`; in
particular, an unfixed root node (`NormalRule.fact v ∉ P`) is assigned `False` (`v ∉ M`). -/
theorem mem_iff_fact_mem_of_isRootNode {Atom : Type*} {P : Set (NormalRule Atom)} {v : Atom}
    (hRoot : IsRootNode (depGraph P) v) {M : Set Atom} (hM : IsAnswerSet P M) :
    v ∈ M ↔ NormalRule.fact v ∈ P := by
  refine ⟨fun hvM ↦ ?_, fun hf ↦ mem_of_fact_mem_of_isAnswerSet hf hM⟩
  rcases ((isSupportedModel_iff P M).mp hM.isSupportedModel v).mpr hvM with ⟨r, hrP, hhead, -⟩
  exact eq_fact_of_isRootNode_depGraph hRoot hrP hhead ▸ hrP

/-- Any atom `v` that is not the head of any rule in `P` (in particular an unfixed root node with
no defining rule) is `False` (`v ∉ M`) in every answer set `M` of `P`. -/
theorem not_mem_of_isRootNode_of_forall_head_ne {Atom : Type*} {P : Set (NormalRule Atom)}
    {v : Atom} (hNoHead : ∀ r ∈ P, r.head ≠ v) {M : Set Atom} (hM : IsAnswerSet P M) :
    v ∉ M := by
  intro hvM
  rcases ((isSupportedModel_iff P M).mp hM.isSupportedModel v).mpr hvM with ⟨r, hrP, hhead, -⟩
  exact hNoHead r hrP hhead

/-- Wrapping strongly connected components into virtual nodes (`G.unionDigraph.SCC`) produces an
acyclic condensation graph that, on every finite nonempty vertex type, admits at least one root
virtual node (`condensation.IsSource`). -/
theorem exists_root_virtualNode {V : Type*} [Finite V] [Nonempty V] (G : SignedDigraph V) :
    ∃ C : G.unionDigraph.SCC, G.unionDigraph.condensation.IsSource C := by
  have : Finite G.unionDigraph.SCC :=
    Finite.of_surjective G.unionDigraph.toSCC G.unionDigraph.toSCC_surjective
  have : Nonempty G.unionDigraph.SCC := Nonempty.map G.unionDigraph.toSCC inferInstance
  exact (Digraph.isAcyclic_condensation G.unionDigraph).exists_isSource

/-- Lifschitz–Turner splitting-set condition: every rule in `P` whose head lies in `U` has all of
its positive and negative body literals inside `U`. -/
def IsSplittingSet {Atom : Type*} (P : Set (NormalRule Atom)) (U : Set Atom) : Prop :=
  ∀ r ∈ P, r.head ∈ U → r.posBody ⊆ U ∧ r.negBody ⊆ U

/-- Definitional unfolding of `IsSplittingSet`. -/
lemma isSplittingSet_def {Atom : Type*} (P : Set (NormalRule Atom)) (U : Set Atom) :
    IsSplittingSet P U = ∀ r ∈ P, r.head ∈ U → r.posBody ⊆ U ∧ r.negBody ⊆ U := rfl

/-- Unfolding equivalence for `IsSplittingSet`. -/
@[grind =] theorem isSplittingSet_iff {Atom : Type*} (P : Set (NormalRule Atom)) (U : Set Atom) :
    IsSplittingSet P U ↔ ∀ r ∈ P, r.head ∈ U → r.posBody ⊆ U ∧ r.negBody ⊆ U := .rfl

/-- `U` is a splitting set of `P` if and only if no directed dependency arc in
`(depGraph P).unionDigraph` enters `U` from outside `U`. -/
theorem isSplittingSet_iff_no_incoming_depGraph {Atom : Type*} (P : Set (NormalRule Atom))
    (U : Set Atom) :
    IsSplittingSet P U ↔ ∀ u v : Atom, (depGraph P).unionDigraph.Adj u v → v ∈ U → u ∈ U := by
  rw [isSplittingSet_iff]
  constructor
  · rintro h u v hadj hvU
    rcases (depGraph_unionDigraph_adj P u v).mp hadj with ⟨r, hrP, rfl, hu⟩ | ⟨r, hrP, rfl, hu⟩
    · exact (h r hrP hvU).1 hu
    · exact (h r hrP hvU).2 hu
  · intro h r hrP hhead
    refine ⟨fun u hu ↦ h u r.head ?_ hhead, fun u hu ↦ h u r.head ?_ hhead⟩
    · exact (depGraph_unionDigraph_adj P u r.head).mpr (.inl ⟨r, hrP, rfl, hu⟩)
    · exact (depGraph_unionDigraph_adj P u r.head).mpr (.inr ⟨r, hrP, rfl, hu⟩)

/-- Every regular root node `v` forms a singleton splitting set `{v}`. -/
theorem isSplittingSet_of_isRootNode {Atom : Type*} {P : Set (NormalRule Atom)} {v : Atom}
    (hRoot : IsRootNode (depGraph P) v) : IsSplittingSet P {v} := by
  rw [isSplittingSet_iff_no_incoming_depGraph]
  rintro u w hadj rfl
  exact (hRoot u hadj).elim

/-- The vertex carrier `C.carrier` of any root virtual node `C` (`condensation.IsSource C`) is a
splitting set of `P`. -/
theorem isSplittingSet_of_isSource_condensation {Atom : Type*} {P : Set (NormalRule Atom)}
    {C : (depGraph P).unionDigraph.SCC}
    (hSource : (depGraph P).unionDigraph.condensation.IsSource C) :
    IsSplittingSet P C.carrier := by
  rw [isSplittingSet_iff_no_incoming_depGraph]
  intro u v hadj hvC
  by_contra huC
  exact hSource ((depGraph P).unionDigraph.toSCC u) ⟨huC, u, v, rfl, hvC, hadj⟩

/-- Bottom subprogram $b_U(P)$ consisting of all rules in `P` whose head belongs to `U`. -/
def bottomProgram {Atom : Type*} (P : Set (NormalRule Atom)) (U : Set Atom) :
    Set (NormalRule Atom) :=
  { r ∈ P | r.head ∈ U }

/-- Definitional unfolding of `bottomProgram`. -/
lemma bottomProgram_def {Atom : Type*} (P : Set (NormalRule Atom)) (U : Set Atom) :
    bottomProgram P U = { r ∈ P | r.head ∈ U } := rfl

/-- Membership characterization for `bottomProgram`. -/
@[simp, grind =] theorem mem_bottomProgram_iff {Atom : Type*} (P : Set (NormalRule Atom))
    (U : Set Atom) (r : NormalRule Atom) :
    r ∈ bottomProgram P U ↔ r ∈ P ∧ r.head ∈ U := .rfl

/-- Lifschitz–Turner partial evaluation $e_U(P \setminus b_U(P), X)$ of the top strata with respect
to a bottom interpretation `X`. -/
def partialEvalTop {Atom : Type*} (P : Set (NormalRule Atom)) (U X : Set Atom) :
    Set (NormalRule Atom) :=
  { r' | ∃ r ∈ P, r.head ∉ U ∧ r.posBody ∩ U ⊆ X ∧ Disjoint (r.negBody ∩ U) X ∧
      r' = ⟨r.head, r.posBody \ U, r.negBody \ U⟩ }

/-- Definitional unfolding of `partialEvalTop`. -/
lemma partialEvalTop_def {Atom : Type*} (P : Set (NormalRule Atom)) (U X : Set Atom) :
    partialEvalTop P U X =
      { r' | ∃ r ∈ P, r.head ∉ U ∧ r.posBody ∩ U ⊆ X ∧ Disjoint (r.negBody ∩ U) X ∧
          r' = ⟨r.head, r.posBody \ U, r.negBody \ U⟩ } := rfl

private lemma mem_reductConsequence_bottom_iff {Atom : Type*} {P : Set (NormalRule Atom)}
    {U : Set Atom} (hSplit : IsSplittingSet P U) (M Y : Set Atom) {u : Atom} (hu : u ∈ U) :
    u ∈ reductConsequence (bottomProgram P U) (M ∩ U) (Y ∩ U) ↔
      u ∈ reductConsequence P M Y := by
  simp only [mem_reductConsequence_iff, mem_bottomProgram_iff]
  constructor
  · rintro ⟨r, ⟨hrP, hrU⟩, rfl, hpos, hneg⟩
    rcases hSplit r hrP hrU with ⟨hpU, hnU⟩
    refine ⟨r, hrP, rfl, hpos.trans Set.inter_subset_left, ?_⟩
    exact Set.disjoint_left.mpr fun x hx hxM ↦
      Set.disjoint_left.mp hneg hx ⟨hxM, hnU hx⟩
  · rintro ⟨r, hrP, rfl, hpos, hneg⟩
    rcases hSplit r hrP hu with ⟨hpU, -⟩
    exact ⟨r, ⟨hrP, hu⟩, rfl, Set.subset_inter hpos hpU,
      hneg.mono_right Set.inter_subset_left⟩

private lemma reductConsequence_bottom_subset {Atom : Type*} (P : Set (NormalRule Atom))
    (U N X : Set Atom) :
    reductConsequence (bottomProgram P U) N X ⊆ U := by
  rintro _ ⟨r, ⟨-, hrU⟩, rfl, -⟩; exact hrU

private lemma mem_reductConsequence_partialEvalTop_iff {Atom : Type*} (P : Set (NormalRule Atom))
    (U M Z : Set Atom) (hZ : Disjoint Z U) {v : Atom} (hv : v ∉ U) :
    v ∈ reductConsequence (partialEvalTop P U (M ∩ U)) (M \ U) Z ↔
      v ∈ reductConsequence P M ((M ∩ U) ∪ Z) := by
  simp only [mem_reductConsequence_iff, partialEvalTop_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨r, hrP, -, hpU, hnU, rfl⟩, rfl, hpZ, hnZ⟩
    refine ⟨r, hrP, rfl, fun x hx ↦ ?_, Set.disjoint_left.mpr fun x hx hxM ↦ ?_⟩
    · by_cases hxU : x ∈ U
      · exact .inl (hpU ⟨hx, hxU⟩)
      · exact .inr (hpZ ⟨hx, hxU⟩)
    · by_cases hxU : x ∈ U
      · exact Set.disjoint_left.mp hnU ⟨hx, hxU⟩ ⟨hxM, hxU⟩
      · exact Set.disjoint_left.mp hnZ ⟨hx, hxU⟩ ⟨hxM, hxU⟩
  · rintro ⟨r, hrP, rfl, hpos, hneg⟩
    refine ⟨⟨r.head, r.posBody \ U, r.negBody \ U⟩, ⟨r, hrP, hv, ?_, ?_, rfl⟩, rfl, ?_, ?_⟩
    · rintro x ⟨hx, hxU⟩
      rcases hpos hx with hxMU | hxZ
      · exact hxMU
      · exact (Set.disjoint_left.mp hZ hxZ hxU).elim
    · exact Set.disjoint_left.mpr fun x ⟨hx, _⟩ ⟨hxM, _⟩ ↦ Set.disjoint_left.mp hneg hx hxM
    · rintro x ⟨hx, hxU⟩
      rcases hpos hx with ⟨_, hxU'⟩ | hxZ
      · exact (hxU hxU').elim
      · exact hxZ
    · exact Set.disjoint_left.mpr fun x ⟨hx, _⟩ ⟨hxM, _⟩ ↦ Set.disjoint_left.mp hneg hx hxM

private lemma reductConsequence_partialEvalTop_disjoint {Atom : Type*} (P : Set (NormalRule Atom))
    (U X N Z : Set Atom) :
    Disjoint (reductConsequence (partialEvalTop P U X) N Z) U := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨r, _, hrU, _, _, rfl⟩, rfl, -⟩ haU
  exact hrU haU

/-- **Lifschitz–Turner Splitting Theorem**: for any splitting set `U` of a normal program `P`, an
interpretation `M` is an answer set of `P` if and only if `M ∩ U` is an answer set of
`bottomProgram P U` and `M \ U` is an answer set of `partialEvalTop P U (M ∩ U)`. -/
theorem splitting_theorem {Atom : Type*} {P : Set (NormalRule Atom)} {U : Set Atom}
    (hSplit : IsSplittingSet P U) (M : Set Atom) :
    IsAnswerSet P M ↔
      IsAnswerSet (bottomProgram P U) (M ∩ U) ∧
        IsAnswerSet (partialEvalTop P U (M ∩ U)) (M \ U) := by
  rw [isAnswerSet_iff_least, isAnswerSet_iff_least, isAnswerSet_iff_least]
  simp only [← immediateConsequence_subset_iff_isClassicalModel,
    ← reductConsequence_self_eq_immediateConsequence]
  have hpart : (M ∩ U) ∪ (M \ U) = M := Set.inter_union_sdiff M U
  constructor
  · rintro ⟨hpreP, hminP⟩
    refine ⟨⟨?_, fun X hX ↦ ?_⟩, ⟨?_, fun Z hZ ↦ ?_⟩⟩
    · intro u hu
      have huU : u ∈ U := reductConsequence_bottom_subset P U _ _ hu
      exact ⟨hpreP ((mem_reductConsequence_bottom_iff hSplit M M huU).mp hu), huU⟩
    · let W : Set Atom := (X ∩ U) ∪ Uᶜ
      have hWU : W ∩ U = X ∩ U := by
        ext a
        simp only [W, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        grind
      have hpreW : reductConsequence P M W ⊆ W := fun a ha ↦ by
        by_cases haU : a ∈ U
        · have haB := (mem_reductConsequence_bottom_iff hSplit M W haU).mpr ha
          rw [hWU] at haB
          exact .inl ⟨hX (((reductConsequence (bottomProgram P U) (M ∩ U)).mono
            Set.inter_subset_left) haB), haU⟩
        · exact .inr haU
      intro u ⟨huM, huU⟩
      rcases hminP W hpreW huM with ⟨huX, -⟩ | huUc
      · exact huX
      · exact (huUc huU).elim
    · intro v hv
      have hvU : v ∉ U := Set.disjoint_left.mp
        (reductConsequence_partialEvalTop_disjoint P U _ _ _) hv
      have hvP := (mem_reductConsequence_partialEvalTop_iff P U M (M \ U)
        Set.disjoint_sdiff_left hvU).mp hv
      rw [hpart] at hvP
      exact ⟨hpreP hvP, hvU⟩
    · let Z₀ : Set Atom := Z \ U
      have hZ₀ : reductConsequence (partialEvalTop P U (M ∩ U)) (M \ U) Z₀ ⊆ Z₀ := fun v hv ↦
        ⟨hZ (((reductConsequence (partialEvalTop P U (M ∩ U)) (M \ U)).mono Set.sdiff_subset) hv),
          Set.disjoint_left.mp (reductConsequence_partialEvalTop_disjoint P U _ _ _) hv⟩
      let W : Set Atom := (M ∩ U) ∪ Z₀
      have hWU : W ∩ U = M ∩ U := by
        ext a
        simp only [W, Z₀, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
        grind
      have hpreW : reductConsequence P M W ⊆ W := fun a ha ↦ by
        by_cases haU : a ∈ U
        · have haB := (mem_reductConsequence_bottom_iff hSplit M W haU).mpr ha
          rw [hWU] at haB
          have haP := (mem_reductConsequence_bottom_iff hSplit M M haU).mp haB
          exact .inl ⟨hpreP haP, haU⟩
        · exact .inr (hZ₀ ((mem_reductConsequence_partialEvalTop_iff P U M Z₀
            Set.disjoint_sdiff_left haU).mpr ha))
      intro v ⟨hvM, hvU⟩
      rcases hminP W hpreW hvM with ⟨-, hvU'⟩ | hvZ₀
      · exact (hvU hvU').elim
      · exact hvZ₀.1
  · rintro ⟨⟨hpreB, hminB⟩, ⟨hpreT, hminT⟩⟩
    refine ⟨fun a ha ↦ ?_, fun X hX ↦ ?_⟩
    · by_cases haU : a ∈ U
      · have haB := (mem_reductConsequence_bottom_iff hSplit M M haU).mpr ha
        exact (hpreB haB).1
      · have ha' : a ∈ reductConsequence P M ((M ∩ U) ∪ (M \ U)) := by rwa [hpart]
        exact (hpreT ((mem_reductConsequence_partialEvalTop_iff P U M (M \ U)
          Set.disjoint_sdiff_left haU).mpr ha')).1
    · have hBU : reductConsequence (bottomProgram P U) (M ∩ U) (X ∩ U) ⊆ X ∩ U := fun u hu ↦ by
        have huU : u ∈ U := reductConsequence_bottom_subset P U _ _ hu
        exact ⟨hX ((mem_reductConsequence_bottom_iff hSplit M X huU).mp hu), huU⟩
      have hMU_sub : M ∩ U ⊆ X := (hminB (X ∩ U) hBU).trans Set.inter_subset_left
      have hUX_sub : (M ∩ U) ∪ (X \ U) ⊆ X := Set.union_subset hMU_sub Set.sdiff_subset
      have hTU : reductConsequence (partialEvalTop P U (M ∩ U)) (M \ U) (X \ U) ⊆ X \ U :=
        fun v hv ↦ by
          have hvU : v ∉ U := Set.disjoint_left.mp
            (reductConsequence_partialEvalTop_disjoint P U _ _ _) hv
          have hvP := (mem_reductConsequence_partialEvalTop_iff P U M (X \ U)
            Set.disjoint_sdiff_left hvU).mp hv
          exact ⟨hX (((reductConsequence P M).mono hUX_sub) hvP), hvU⟩
      have hMdiff_sub : M \ U ⊆ X := (hminT (X \ U) hTU).trans Set.sdiff_subset
      rw [← hpart]
      exact Set.union_subset hMU_sub hMdiff_sub

/-- Disjoint union of two normal programs `P₁` and `P₂` over `Atom₁ ⊕ Atom₂`. -/
def disjointSumProgram {Atom₁ Atom₂ : Type*} (P₁ : Set (NormalRule Atom₁))
    (P₂ : Set (NormalRule Atom₂)) : Set (NormalRule (Atom₁ ⊕ Atom₂)) :=
  (NormalRule.map Sum.inl '' P₁) ∪ (NormalRule.map Sum.inr '' P₂)

/-- Definitional unfolding of `disjointSumProgram`. -/
lemma disjointSumProgram_def {Atom₁ Atom₂ : Type*} (P₁ : Set (NormalRule Atom₁))
    (P₂ : Set (NormalRule Atom₂)) :
    disjointSumProgram P₁ P₂ =
      (NormalRule.map Sum.inl '' P₁) ∪ (NormalRule.map Sum.inr '' P₂) := rfl

private lemma mem_reductConsequence_disjointSumProgram_inl {Atom₁ Atom₂ : Type*}
    (P₁ : Set (NormalRule Atom₁)) (P₂ : Set (NormalRule Atom₂))
    (M X : Set (Atom₁ ⊕ Atom₂)) (a : Atom₁) :
    Sum.inl a ∈ reductConsequence (disjointSumProgram P₁ P₂) M X ↔
      a ∈ reductConsequence P₁ (Sum.inl ⁻¹' M) (Sum.inl ⁻¹' X) := by
  simp only [mem_reductConsequence_iff, disjointSumProgram_def, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, (⟨r, hr, rfl⟩ | ⟨r, _, rfl⟩), hhead, hpos, hneg⟩
    · cases hhead
      exact ⟨r, hr, rfl, Set.image_subset_iff.mp hpos,
        Set.disjoint_left.mpr fun x hx hxM ↦ Set.disjoint_left.mp hneg ⟨x, hx, rfl⟩ hxM⟩
    · cases hhead
  · rintro ⟨r, hr, rfl, hpos, hneg⟩
    refine ⟨r.map Sum.inl, .inl ⟨r, hr, rfl⟩, rfl, Set.image_subset_iff.mpr hpos, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxM
    exact Set.disjoint_left.mp hneg hx hxM

private lemma mem_reductConsequence_disjointSumProgram_inr {Atom₁ Atom₂ : Type*}
    (P₁ : Set (NormalRule Atom₁)) (P₂ : Set (NormalRule Atom₂))
    (M X : Set (Atom₁ ⊕ Atom₂)) (b : Atom₂) :
    Sum.inr b ∈ reductConsequence (disjointSumProgram P₁ P₂) M X ↔
      b ∈ reductConsequence P₂ (Sum.inr ⁻¹' M) (Sum.inr ⁻¹' X) := by
  simp only [mem_reductConsequence_iff, disjointSumProgram_def, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, (⟨r, _, rfl⟩ | ⟨r, hr, rfl⟩), hhead, hpos, hneg⟩
    · cases hhead
    · cases hhead
      exact ⟨r, hr, rfl, Set.image_subset_iff.mp hpos,
        Set.disjoint_left.mpr fun x hx hxM ↦ Set.disjoint_left.mp hneg ⟨x, hx, rfl⟩ hxM⟩
  · rintro ⟨r, hr, rfl, hpos, hneg⟩
    refine ⟨r.map Sum.inr, .inr ⟨r, hr, rfl⟩, rfl, Set.image_subset_iff.mpr hpos, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxM
    exact Set.disjoint_left.mp hneg hx hxM

/-- An interpretation `M` on `Atom₁ ⊕ Atom₂` is an answer set of `disjointSumProgram P₁ P₂` if and
only if its left and right preimages are answer sets of `P₁` and `P₂`, respectively. -/
theorem isAnswerSet_disjointSumProgram_iff {Atom₁ Atom₂ : Type*}
    (P₁ : Set (NormalRule Atom₁)) (P₂ : Set (NormalRule Atom₂)) (M : Set (Atom₁ ⊕ Atom₂)) :
    IsAnswerSet (disjointSumProgram P₁ P₂) M ↔
      IsAnswerSet P₁ (Sum.inl ⁻¹' M) ∧ IsAnswerSet P₂ (Sum.inr ⁻¹' M) := by
  rw [isAnswerSet_iff_least, isAnswerSet_iff_least, isAnswerSet_iff_least]
  simp only [← immediateConsequence_subset_iff_isClassicalModel,
    ← reductConsequence_self_eq_immediateConsequence]
  constructor
  · rintro ⟨hpre, hmin⟩
    refine ⟨⟨fun a ha ↦ hpre ((mem_reductConsequence_disjointSumProgram_inl P₁ P₂ M M a).mpr ha),
      fun X₁ hX₁ ↦ ?_⟩,
      ⟨fun b hb ↦ hpre ((mem_reductConsequence_disjointSumProgram_inr P₁ P₂ M M b).mpr hb),
      fun X₂ hX₂ ↦ ?_⟩⟩
    · let W : Set (Atom₁ ⊕ Atom₂) := (Sum.inl '' X₁) ∪ Set.range Sum.inr
      have hpreW : reductConsequence (disjointSumProgram P₁ P₂) M W ⊆ W := by
        rintro (a | b) h
        · rw [mem_reductConsequence_disjointSumProgram_inl] at h
          have hsub : Sum.inl ⁻¹' W = X₁ := by ext x; simp [W]
          rw [hsub] at h
          exact .inl ⟨a, hX₁ h, rfl⟩
        · exact .inr ⟨b, rfl⟩
      intro a haM
      rcases hmin W hpreW haM with ⟨_, hx, hEq⟩ | ⟨_, hEq⟩
      · cases hEq; exact hx
      · cases hEq
    · let W : Set (Atom₁ ⊕ Atom₂) := Set.range Sum.inl ∪ (Sum.inr '' X₂)
      have hpreW : reductConsequence (disjointSumProgram P₁ P₂) M W ⊆ W := by
        rintro (a | b) h
        · exact .inl ⟨a, rfl⟩
        · rw [mem_reductConsequence_disjointSumProgram_inr] at h
          have hsub : Sum.inr ⁻¹' W = X₂ := by ext x; simp [W]
          rw [hsub] at h
          exact .inr ⟨b, hX₂ h, rfl⟩
      intro b hbM
      rcases hmin W hpreW hbM with ⟨_, hEq⟩ | ⟨_, hx, hEq⟩
      · cases hEq
      · cases hEq; exact hx
  · rintro ⟨⟨hpre₁, hmin₁⟩, ⟨hpre₂, hmin₂⟩⟩
    refine ⟨?_, fun X hX ↦ ?_⟩
    · rintro (a | b) h
      · exact hpre₁ ((mem_reductConsequence_disjointSumProgram_inl P₁ P₂ M M a).mp h)
      · exact hpre₂ ((mem_reductConsequence_disjointSumProgram_inr P₁ P₂ M M b).mp h)
    · have h1 : Sum.inl ⁻¹' M ⊆ Sum.inl ⁻¹' X := hmin₁ _ fun a ha ↦
        hX ((mem_reductConsequence_disjointSumProgram_inl P₁ P₂ M X a).mpr ha)
      have h2 : Sum.inr ⁻¹' M ⊆ Sum.inr ⁻¹' X := hmin₂ _ fun b hb ↦
        hX ((mem_reductConsequence_disjointSumProgram_inr P₁ P₂ M X b).mpr hb)
      rintro (a | b) hm
      · exact h1 hm
      · exact h2 hm

/-- **Disjoint-Component World Multiplication**: answer sets of `disjointSumProgram P₁ P₂`
biject canonically with pairs of answer sets of `P₁` and `P₂`. -/
def disjoint_programs_answerSets_equiv {Atom₁ Atom₂ : Type*}
    (P₁ : Set (NormalRule Atom₁)) (P₂ : Set (NormalRule Atom₂)) :
    { M : Set (Atom₁ ⊕ Atom₂) // IsAnswerSet (disjointSumProgram P₁ P₂) M } ≃
      { M₁ : Set Atom₁ // IsAnswerSet P₁ M₁ } × { M₂ : Set Atom₂ // IsAnswerSet P₂ M₂ } where
  toFun M :=
    ⟨⟨Sum.inl ⁻¹' M.1, by exact ((isAnswerSet_disjointSumProgram_iff P₁ P₂ M.1).mp M.2).1⟩,
     ⟨Sum.inr ⁻¹' M.1, by exact ((isAnswerSet_disjointSumProgram_iff P₁ P₂ M.1).mp M.2).2⟩⟩
  invFun p :=
    ⟨(Sum.inl '' p.1.1) ∪ (Sum.inr '' p.2.1), by
      rw [isAnswerSet_disjointSumProgram_iff]
      have h1 : Sum.inl ⁻¹' ((Sum.inl '' p.1.1 : Set (Atom₁ ⊕ Atom₂)) ∪ Sum.inr '' p.2.1) =
          p.1.1 := by ext x; simp
      have h2 : Sum.inr ⁻¹' ((Sum.inl '' p.1.1 : Set (Atom₁ ⊕ Atom₂)) ∪ Sum.inr '' p.2.1) =
          p.2.1 := by ext x; simp
      rw [h1, h2]; exact ⟨p.1.2, p.2.2⟩⟩
  left_inv M := by ext (a | b) <;> simp
  right_inv p := by ext <;> simp

/-- Benchmark program combining 1 unfixed regular root node (`Unit`) and 2 independent negative
even-cycle root virtual nodes (`TwoAtom` and `TwoAtom`). -/
def regularAndTwoEvenCyclesProgram : Set (NormalRule (Unit ⊕ (TwoAtom ⊕ TwoAtom))) :=
  disjointSumProgram (∅ : Set (NormalRule Unit))
    (disjointSumProgram evenTwoCycleProgram evenTwoCycleProgram)

/-- Definitional unfolding of `regularAndTwoEvenCyclesProgram`. -/
lemma regularAndTwoEvenCyclesProgram_def :
    regularAndTwoEvenCyclesProgram =
      disjointSumProgram (∅ : Set (NormalRule Unit))
        (disjointSumProgram evenTwoCycleProgram evenTwoCycleProgram) := rfl

/-- **Four-World Root Merging Benchmark**: merging 1 regular root node with 2 independent
even-cycle virtual root nodes produces `1 * 2 * 2 = 4` distinct answer sets. -/
theorem four_worlds_regular_and_two_even_cycles :
    IsRootNode (depGraph regularAndTwoEvenCyclesProgram) (.inl ()) ∧
      Nat.card { M // IsAnswerSet regularAndTwoEvenCyclesProgram M } = 4 := by
  refine ⟨?_, ?_⟩
  · rw [isRootNode_iff]
    refine ⟨fun u hadj ↦ ?_, fun u hadj ↦ ?_⟩
    · rw [depGraph_pos_adj] at hadj
      rcases hadj with ⟨_, (⟨r, hr, rfl⟩ | ⟨r, _, rfl⟩), hhead, -⟩
      · exact hr
      · cases hhead
    · rw [depGraph_neg_adj] at hadj
      rcases hadj with ⟨_, (⟨r, hr, rfl⟩ | ⟨r, _, rfl⟩), hhead, -⟩
      · exact hr
      · cases hhead
  · have e1 := disjoint_programs_answerSets_equiv (∅ : Set (NormalRule Unit))
      (disjointSumProgram evenTwoCycleProgram evenTwoCycleProgram)
    have e2 := disjoint_programs_answerSets_equiv evenTwoCycleProgram evenTwoCycleProgram
    rw [regularAndTwoEvenCyclesProgram_def,
      Nat.card_congr (e1.trans (Equiv.prodCongr (.refl _) e2)), Nat.card_prod, Nat.card_prod]
    have hUnit : Nat.card { M : Set Unit // IsAnswerSet (∅ : Set (NormalRule Unit)) M } = 1 := by
      have huniq : Unique { M : Set Unit // IsAnswerSet (∅ : Set (NormalRule Unit)) M } :=
        { default := ⟨∅, by
            rw [isAnswerSet_iff_least]
            exact ⟨fun _ hr ↦ hr.elim, fun _ _ ↦ Set.empty_subset _⟩⟩
          uniq := fun ⟨M, hM⟩ ↦ Subtype.ext <| Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
            rcases ((isSupportedModel_iff _ M).mp hM.isSupportedModel a).mpr ha with ⟨_, hr, -⟩
            exact hr }
      exact Nat.card_unique
    have hTwo : Nat.card { M : Set TwoAtom // IsAnswerSet evenTwoCycleProgram M } = 2 := by
      classical
      let eqv : Bool ≃ { M : Set TwoAtom // IsAnswerSet evenTwoCycleProgram M } :=
        { toFun := fun b ↦
            if b then
              ⟨{TwoAtom.p}, (isAnswerSet_evenTwoCycleProgram_iff {TwoAtom.p}).mpr (.inl rfl)⟩
            else
              ⟨{TwoAtom.q}, (isAnswerSet_evenTwoCycleProgram_iff {TwoAtom.q}).mpr (.inr rfl)⟩
          invFun := fun M ↦ decide (TwoAtom.p ∈ M.1)
          left_inv := by rintro (_ | _) <;> simp
          right_inv := by
            rintro ⟨M, hM⟩
            rcases (isAnswerSet_evenTwoCycleProgram_iff M).mp hM with rfl | rfl <;> simp }
      rw [Nat.card_congr eqv.symm]; simp
    rw [hUnit, hTwo]

end SplittingAndRootNodes

end Papers.arxiv_2109_08681
