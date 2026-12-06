module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.ConstraintGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Unique Games and Linear Equations on Graphs (`arXiv:2110.11851`)

This module defines the combinatorial objects, objective functions, and voting / pivot
algorithms studied in Méot, de Mesmay, Mühlenthaler, and Newman,
*Voting algorithms for unique games on complete graphs* (`arXiv:2110.11851`, Sections 1–3):

- **Problem 1** (`\label{UG}`, `main.tex:223–229`): `Min-Unique-Games(q)-Full` and general
  `Min-Unique-Games(q)` via `UniqueGamesInstance`.
- **Problem 2** (`\label{linEqModq}`, `main.tex:240–246`): `Min-Lin-Eq(q)-Full` and general
  `Min-Lin-Eq(q)` via `LinearEqInstance`, with embedding `LinearEqInstance.toUG`.
- Equivalence between minimizing unsatisfied edges over assignments (`optVal`) and minimizing
  the cardinality of an edge deletion set making the remaining constraints satisfiable.
- Bridge `UniqueGamesInstance.toConstraintGraph` to `Cslib.PCP.ConstraintGraph`.
- Definitions of the Pivot Algorithm (`pivotAssign`), plurality tie-breakers (`IsPluralityRule`),
  the Voting Algorithm on complete graphs (`votingFin`, `votingBestVal`, `linEqVotingBestVal`),
  and the Voting Algorithm on everywhere-dense graphs (`denseVotingFin`, `denseVotingBestVal`).
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph

/-! ### Unique Games and Linear Equations mod `q` Instances -/

/-- An instance of `Min-Unique-Games` on a simple graph `G` over vertex type `V` and label
alphabet `Q`. Each ordered pair `(u, v)` carries a bijection `π u v : Equiv.Perm Q` satisfying
`π v u = (π u v).symm` and `π u u = Equiv.refl Q`. An assignment `x : V → Q` satisfies the
constraint on edge `u v` when `x v = π u v (x u)`. -/
@[ext]
structure UniqueGamesInstance (V : Type*) (G : SimpleGraph V) (Q : Type*) where
  /-- Constraint permutation along the oriented pair `(u, v)`. -/
  π : V → V → Equiv.Perm Q
  /-- Orientation consistency: reversing an arc inverts its permutation. -/
  π_symm : ∀ u v, π v u = (π u v).symm
  /-- Identity convention on the diagonal (unused on edges of the simple graph `G`). -/
  π_diag : ∀ u, π u u = Equiv.refl Q

/-- An instance of `Min-Lin-Eq(q)` on a simple graph `G` over vertex type `V` and alphabet
`ZMod q`. Each ordered pair `(u, v)` carries `c u v : ZMod q` with `c v u = -c u v` and
`c u u = 0`. An assignment `x : V → ZMod q` satisfies edge `u v` when `x u - x v = c u v`. -/
@[ext]
structure LinearEqInstance (V : Type*) (G : SimpleGraph V) (q : ℕ) where
  /-- Target difference `c u v` for the constraint `x u - x v = c u v`. -/
  c : V → V → ZMod q
  /-- Antisymmetry: `c v u = -c u v`. -/
  c_skew : ∀ u v, c v u = -c u v
  /-- Zero on the diagonal. -/
  c_diag : ∀ u, c u u = 0

namespace LinearEqInstance

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

/-- Embeds a `Min-Lin-Eq(q)` instance as a `Min-Unique-Games` instance on `ZMod q` with cyclic
permutations `a ↦ a - c u v`. -/
def toUG (I : LinearEqInstance V G q) : UniqueGamesInstance V G (ZMod q) where
  π u v := Equiv.subRight (I.c u v)
  π_symm u v := by
    ext a
    simp [I.c_skew u v, sub_eq_add_neg]
  π_diag u := by
    ext a
    simp [I.c_diag u]

@[simp]
theorem toUG_π_apply (I : LinearEqInstance V G q) (u v : V) (a : ZMod q) :
    I.toUG.π u v a = a - I.c u v := by
  rfl

end LinearEqInstance

namespace UniqueGamesInstance

variable {V : Type*} {G : SimpleGraph V} {Q : Type*}

/-- Whether an assignment `x : V → Q` satisfies the constraint between `u` and `v`. -/
def SatisfiesEdge (I : UniqueGamesInstance V G Q) (x : V → Q) (u v : V) : Prop :=
  x v = I.π u v (x u)

theorem satisfiesEdge_iff (I : UniqueGamesInstance V G Q) (x : V → Q) (u v : V) :
    I.SatisfiesEdge x u v ↔ x v = I.π u v (x u) := by
  rfl

instance instDecidableSatisfiesEdge [DecidableEq Q] (I : UniqueGamesInstance V G Q)
    (x : V → Q) (u v : V) : Decidable (I.SatisfiesEdge x u v) :=
  decidable_of_iff (x v = I.π u v (x u)) (I.satisfiesEdge_iff x u v).symm

theorem satisfiesEdge_comm (I : UniqueGamesInstance V G Q) (x : V → Q) (u v : V) :
    I.SatisfiesEdge x u v ↔ I.SatisfiesEdge x v u := by
  simp only [SatisfiesEdge, I.π_symm u v]
  constructor <;> intro h
  · rw [h, Equiv.symm_apply_apply]
  · rw [h, Equiv.apply_symm_apply]

@[simp]
theorem satisfiesEdge_self (I : UniqueGamesInstance V G Q) (x : V → Q) (u : V) :
    I.SatisfiesEdge x u u := by
  simp [SatisfiesEdge, I.π_diag]

/-- Satisfaction of an unordered edge `e : Sym2 V` by an assignment `x : V → Q`. -/
def SatisfiesSym2 (I : UniqueGamesInstance V G Q) (x : V → Q) : Sym2 V → Prop :=
  Sym2.lift ⟨I.SatisfiesEdge x, fun u v => propext (I.satisfiesEdge_comm x u v)⟩

@[simp]
theorem satisfiesSym2_mk (I : UniqueGamesInstance V G Q) (x : V → Q) (u v : V) :
    I.SatisfiesSym2 x s(u, v) ↔ x v = I.π u v (x u) := by
  rfl

instance instDecidableSatisfiesSym2 [DecidableEq Q] (I : UniqueGamesInstance V G Q)
    (x : V → Q) (e : Sym2 V) : Decidable (I.SatisfiesSym2 x e) :=
  Quot.recOnSubsingleton e fun p =>
    decidable_of_iff (x p.2 = I.π p.1 p.2 (x p.1)) (I.satisfiesSym2_mk x p.1 p.2).symm

/-- Relabeling the alphabet via an equivalence `e : Q ≃ Q'`. -/
def reindexLabels {Q' : Type*} (I : UniqueGamesInstance V G Q) (e : Q ≃ Q') :
    UniqueGamesInstance V G Q' where
  π u v := (e.symm.trans (I.π u v)).trans e
  π_symm u v := by
    ext a
    simp [I.π_symm u v]
  π_diag u := by
    ext a
    simp [I.π_diag u]

@[simp]
theorem satisfiesSym2_reindexLabels {Q' : Type*} (I : UniqueGamesInstance V G Q) (e : Q ≃ Q')
    (x : V → Q) (s : Sym2 V) :
    (I.reindexLabels e).SatisfiesSym2 (e ∘ x) s ↔ I.SatisfiesSym2 x s := by
  induction s using Sym2.ind with
  | _ u v =>
    simp [reindexLabels, Function.comp_apply]

/-- A subset of edges `S` is satisfiable if some assignment satisfies every edge in `S`. -/
def IsSatisfiableOn (I : UniqueGamesInstance V G Q) (S : Finset (Sym2 V)) : Prop :=
  ∃ x : V → Q, ∀ e ∈ S, I.SatisfiesSym2 x e

theorem isSatisfiableOn_iff (I : UniqueGamesInstance V G Q) (S : Finset (Sym2 V)) :
    I.IsSatisfiableOn S ↔ ∃ x : V → Q, ∀ e ∈ S, I.SatisfiesSym2 x e := by
  rfl

/-- Whether the entire instance is satisfiable. -/
def IsSatisfiable (I : UniqueGamesInstance V G Q) : Prop :=
  ∃ x : V → Q, ∀ u v, G.Adj u v → I.SatisfiesEdge x u v

theorem isSatisfiable_iff (I : UniqueGamesInstance V G Q) :
    I.IsSatisfiable ↔ ∃ x : V → Q, ∀ u v, G.Adj u v → I.SatisfiesEdge x u v := by
  rfl

theorem isSatisfiable_iff_on [Fintype V] [DecidableRel G.Adj]
    (I : UniqueGamesInstance V G Q) :
    I.IsSatisfiable ↔ I.IsSatisfiableOn G.edgeFinset := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he
      exact hx u v he
  · rintro ⟨x, hx⟩
    refine ⟨x, fun u v huv => ?_⟩
    exact hx s(u, v) (mem_edgeFinset.mpr huv)

/-- Bridge to `Cslib.PCP.ConstraintGraph`: views a `UniqueGamesInstance` as a `ConstraintGraph`
indexed by oriented adjacent vertex pairs. -/
def toConstraintGraph (I : UniqueGamesInstance V G Q) :
    Cslib.PCP.ConstraintGraph V { p : V × V // G.Adj p.1 p.2 } Q where
  src e := e.1.1
  dst e := e.1.2
  rel e a b := b = I.π e.1.1 e.1.2 a

theorem toConstraintGraph_satisfiable_iff (I : UniqueGamesInstance V G Q) :
    I.toConstraintGraph.Satisfiable ↔ I.IsSatisfiable := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun u v huv => hx ⟨(u, v), huv⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun e => hx e.1.1 e.1.2 e.2⟩

section FiniteObjective

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq Q]

/-- The finset of edges of `G` left unsatisfied by assignment `x`. -/
def unsatEdges (I : UniqueGamesInstance V G Q) (x : V → Q) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ¬ I.SatisfiesSym2 x e)

/-- The finset of edges of `G` satisfied by assignment `x`. -/
def satEdges (I : UniqueGamesInstance V G Q) (x : V → Q) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => I.SatisfiesSym2 x e)

/-- Number of unsatisfied edges under assignment `x`. -/
def unsatCount (I : UniqueGamesInstance V G Q) (x : V → Q) : ℕ :=
  (I.unsatEdges x).card

/-- Number of satisfied edges under assignment `x`. -/
def satCount (I : UniqueGamesInstance V G Q) (x : V → Q) : ℕ :=
  (I.satEdges x).card

theorem unsatCount_eq_card_unsatEdges (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.unsatCount x = (I.unsatEdges x).card := by
  rfl

theorem satCount_eq_card_satEdges (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.satCount x = (I.satEdges x).card := by
  rfl

@[simp]
theorem mem_unsatEdges (I : UniqueGamesInstance V G Q) (x : V → Q) (e : Sym2 V) :
    e ∈ I.unsatEdges x ↔ e ∈ G.edgeFinset ∧ ¬ I.SatisfiesSym2 x e := by
  simp [unsatEdges]

@[simp]
theorem mem_satEdges (I : UniqueGamesInstance V G Q) (x : V → Q) (e : Sym2 V) :
    e ∈ I.satEdges x ↔ e ∈ G.edgeFinset ∧ I.SatisfiesSym2 x e := by
  simp [satEdges]

theorem unsatEdges_subset (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.unsatEdges x ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

theorem satEdges_subset (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.satEdges x ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

theorem satCount_add_unsatCount (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.satCount x + I.unsatCount x = G.edgeFinset.card := by
  classical
  have hdisj : Disjoint (I.satEdges x) (I.unsatEdges x) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (I.mem_unsatEdges x e |>.mp h2).2 (I.mem_satEdges x e |>.mp h1).2
  have hunion : I.satEdges x ∪ I.unsatEdges x = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, I.mem_satEdges, I.mem_unsatEdges]
    tauto
  rw [satCount, unsatCount, ← Finset.card_union_of_disjoint hdisj, hunion]

theorem unsatCount_le_card_edges (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.unsatCount x ≤ G.edgeFinset.card := by
  have := I.satCount_add_unsatCount x
  omega

theorem unsatCount_eq_zero_iff (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.unsatCount x = 0 ↔ ∀ u v, G.Adj u v → I.SatisfiesEdge x u v := by
  simp only [unsatCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    I.mem_unsatEdges, not_and, not_not]
  constructor
  · intro h u v huv
    exact h s(u, v) (mem_edgeFinset.mpr huv)
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he
      exact h u v he

/-- The optimal value `OPT_val`: minimum number of unsatisfied edges over all assignments
`x : V → Q`. -/
noncomputable def optVal (I : UniqueGamesInstance V G Q) : ℕ :=
  sInf (Set.range I.unsatCount)

theorem optVal_le (I : UniqueGamesInstance V G Q) (x : V → Q) :
    I.optVal ≤ I.unsatCount x :=
  Nat.sInf_le ⟨x, rfl⟩

theorem exists_optimal [Nonempty Q] (I : UniqueGamesInstance V G Q) :
    ∃ x : V → Q, I.unsatCount x = I.optVal := by
  have hne : (Set.range I.unsatCount).Nonempty :=
    ⟨I.unsatCount (fun _ => Classical.arbitrary Q), fun _ => Classical.arbitrary Q, rfl⟩
  exact Nat.sInf_mem hne

theorem le_optVal_iff [Nonempty Q] (I : UniqueGamesInstance V G Q) {k : ℕ} :
    k ≤ I.optVal ↔ ∀ x : V → Q, k ≤ I.unsatCount x := by
  constructor
  · intro h x
    exact h.trans (I.optVal_le x)
  · intro h
    obtain ⟨x, hx⟩ := I.exists_optimal
    rw [← hx]
    exact h x

theorem optVal_le_iff [Nonempty Q] (I : UniqueGamesInstance V G Q) {k : ℕ} :
    I.optVal ≤ k ↔ ∃ x : V → Q, I.unsatCount x ≤ k := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := I.exists_optimal
    exact ⟨x, hx.le.trans h⟩
  · rintro ⟨x, hx⟩
    exact (I.optVal_le x).trans hx

theorem optVal_le_card_edges [Nonempty Q] (I : UniqueGamesInstance V G Q) :
    I.optVal ≤ G.edgeFinset.card := by
  obtain ⟨x, hx⟩ := I.exists_optimal
  rw [← hx]
  exact I.unsatCount_le_card_edges x

theorem optVal_eq_zero_iff [Nonempty Q] (I : UniqueGamesInstance V G Q) :
    I.optVal = 0 ↔ I.IsSatisfiable := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := I.exists_optimal
    rw [h, I.unsatCount_eq_zero_iff] at hx
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact Nat.eq_zero_of_le_zero ((I.optVal_le x).trans_eq ((I.unsatCount_eq_zero_iff x).mpr hx))

/-- Equivalence with the edge-deletion formulation in Problems 1 & 2 (`main.tex:223–246`):
`optVal` equals the minimum cardinality of a subset `F ⊆ G.edgeFinset` whose deletion leaves
a satisfiable set of constraints. -/
theorem optVal_eq_min_deletion [Nonempty Q] [DecidableEq V] (I : UniqueGamesInstance V G Q) :
    I.optVal = sInf { k : ℕ | ∃ F : Finset (Sym2 V),
      F ⊆ G.edgeFinset ∧ F.card = k ∧ I.IsSatisfiableOn (G.edgeFinset \ F) } := by
  set S := { k : ℕ | ∃ F : Finset (Sym2 V),
      F ⊆ G.edgeFinset ∧ F.card = k ∧ I.IsSatisfiableOn (G.edgeFinset \ F) }
  have hmem : I.optVal ∈ S := by
    obtain ⟨x, hx⟩ := I.exists_optimal
    refine ⟨I.unsatEdges x, I.unsatEdges_subset x, hx, x, fun e he => ?_⟩
    rw [Finset.mem_sdiff, I.mem_unsatEdges] at he
    by_contra hns
    exact he.2 ⟨he.1, hns⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  obtain ⟨F, hFsub, hFcard, x, hx⟩ := Nat.sInf_mem (⟨I.optVal, hmem⟩ : S.Nonempty)
  rw [← hFcard]
  have hsub : I.unsatEdges x ⊆ F := by
    intro e he
    rw [I.mem_unsatEdges] at he
    by_contra hnotF
    exact he.2 (hx e (Finset.mem_sdiff.mpr ⟨he.1, hnotF⟩))
  exact (I.optVal_le x).trans (Finset.card_le_card hsub)

/-- An instance is `(1 - ε)`-satisfiable if `optVal ≤ ε * m` where `m = G.edgeFinset.card`. -/
def IsEpsSatisfiable (I : UniqueGamesInstance V G Q) (ε : ℝ) : Prop :=
  (I.optVal : ℝ) ≤ ε * (G.edgeFinset.card : ℝ)

theorem isEpsSatisfiable_iff (I : UniqueGamesInstance V G Q) (ε : ℝ) :
    I.IsEpsSatisfiable ε ↔ (I.optVal : ℝ) ≤ ε * (G.edgeFinset.card : ℝ) := by
  rfl

/-- Number of edges incident to `v` that are unsatisfied by `x` (the "red degree" of `v`
with respect to `x`). -/
def unsatDeg (I : UniqueGamesInstance V G Q) (x : V → Q) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u => ¬ I.SatisfiesEdge x v u).card

theorem unsatDeg_eq_card (I : UniqueGamesInstance V G Q) (x : V → Q) (v : V) :
    I.unsatDeg x v = ((G.neighborFinset v).filter fun u => ¬ I.SatisfiesEdge x v u).card := by
  rfl

/-- Double counting: the sum of unsatisfied degrees equals twice the number of unsatisfied edges. -/
theorem sum_unsatDeg (I : UniqueGamesInstance V G Q) (x : V → Q) :
    ∑ v : V, I.unsatDeg x v = 2 * I.unsatCount x := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ I.SatisfiesEdge x u v
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [← I.satisfiesEdge_comm]⟩⟩
      loopless := ⟨fun v ⟨h1, _⟩ => G.loopless.irrefl v h1⟩ }
  have hdeg : ∀ v : V, H.degree v = I.unsatDeg x v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, unsatDeg]
    congr 1
    ext u
    simp [H]
  have hedge : H.edgeFinset = I.unsatEdges x := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_unsatEdges, mem_edgeFinset, satisfiesSym2_mk]
      rfl
  have hhs := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hhs
  rw [hedge] at hhs
  exact hhs

/-- Every instance on a nonempty graph has a vertex whose red degree is at most the average
red degree `2 * unsatCount x / n` (expressed without division). -/
theorem exists_vertex_unsatDeg_le [Nonempty V] (I : UniqueGamesInstance V G Q) (x : V → Q) :
    ∃ p : V, Fintype.card V * I.unsatDeg x p ≤ 2 * I.unsatCount x := by
  by_contra h
  push Not at h
  have hlt : ∑ _v : V, 2 * I.unsatCount x < ∑ v : V, Fintype.card V * I.unsatDeg x v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => h v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, I.sum_unsatDeg] at hlt
  omega

/-- Weighted averaging for general graphs: some vertex `p` has
`unsatDeg x p / d(p) ≤ unsatCount x / m`, written integrally as
`m * unsatDeg x p ≤ unsatCount x * d(p)`. -/
theorem exists_vertex_unsatDeg_mul_edges_le [Nonempty V] (I : UniqueGamesInstance V G Q)
    (x : V → Q) :
    ∃ p : V, G.edgeFinset.card * I.unsatDeg x p ≤ I.unsatCount x * G.degree p := by
  by_contra h
  push Not at h
  have hlt : ∑ v : V, I.unsatCount x * G.degree v <
      ∑ v : V, G.edgeFinset.card * I.unsatDeg x v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => h v)
  rw [← Finset.mul_sum, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, I.sum_unsatDeg] at hlt
  linarith

/-- Twice the number of edges in the complete graph on `V` equals `|V| * (|V| - 1)`. -/
theorem twice_card_edgeFinset_top [DecidableEq V] :
    2 * (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext u
      simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  simp [hdeg]

end FiniteObjective

end UniqueGamesInstance

namespace LinearEqInstance

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

/-- Shifting all labels by a constant `a : ZMod q` preserves edge satisfaction in
`LinearEqInstance`. -/
theorem satisfiesEdge_add_const (I : LinearEqInstance V G q) (x : V → ZMod q)
    (a : ZMod q) (u v : V) :
    I.toUG.SatisfiesEdge (fun w => x w + a) u v ↔ I.toUG.SatisfiesEdge x u v := by
  simp only [UniqueGamesInstance.satisfiesEdge_iff, toUG_π_apply]
  constructor <;> intro h
  · have : x v + a = x u - I.c u v + a := by rw [h]; ring
    exact add_right_cancel this
  · rw [h]; ring

theorem unsatCount_add_const [Fintype V] [DecidableRel G.Adj] (I : LinearEqInstance V G q)
    (x : V → ZMod q) (a : ZMod q) :
    I.toUG.unsatCount (fun w => x w + a) = I.toUG.unsatCount x := by
  simp only [UniqueGamesInstance.unsatCount, UniqueGamesInstance.unsatEdges]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, UniqueGamesInstance.satisfiesSym2_mk]
    have h := I.satisfiesEdge_add_const x a u v
    simp only [UniqueGamesInstance.satisfiesEdge_iff, toUG_π_apply] at h
    simp [h]

/-- In any `LinearEqInstance`, there is an optimal assignment assigning `0` to a fixed
vertex `p`. -/
theorem exists_optimal_at_zero [Fintype V] [DecidableRel G.Adj] (I : LinearEqInstance V G q)
    (p : V) :
    ∃ x : V → ZMod q, x p = 0 ∧ I.toUG.unsatCount x = I.toUG.optVal := by
  obtain ⟨x, hx⟩ := I.toUG.exists_optimal
  refine ⟨fun v => x v + (-x p), by simp, ?_⟩
  rw [I.unsatCount_add_const, hx]

end LinearEqInstance

/-! ### Pivot and Voting Algorithms -/

namespace UniqueGamesInstance

variable {V : Type*} {G : SimpleGraph V} {Q : Type*}

/-- A plurality tie-breaking rule `tie : (Q → ℕ) → Q` always selects a label with maximum
vote count. Quantifying over all `IsPluralityRule tie` captures arbitrary tie-breaking. -/
def IsPluralityRule (tie : (Q → ℕ) → Q) : Prop :=
  ∀ (votes : Q → ℕ) (b : Q), votes b ≤ votes (tie votes)

theorem isPluralityRule_iff {tie : (Q → ℕ) → Q} :
    IsPluralityRule tie ↔ ∀ (votes : Q → ℕ) (b : Q), votes b ≤ votes (tie votes) :=
  Iff.rfl

theorem IsPluralityRule.le {tie : (Q → ℕ) → Q} (htie : IsPluralityRule tie)
    (votes : Q → ℕ) (b : Q) : votes b ≤ votes (tie votes) :=
  htie votes b

theorem exists_pluralityRule [Finite Q] [Nonempty Q] :
    ∃ tie : (Q → ℕ) → Q, IsPluralityRule tie := by
  classical
  let _ := Fintype.ofFinite Q
  refine ⟨fun votes => (Finset.exists_max_image Finset.univ votes Finset.univ_nonempty).choose,
    fun votes b => ?_⟩
  exact (Finset.exists_max_image Finset.univ votes Finset.univ_nonempty).choose_spec.2
    b (Finset.mem_univ b)

/-- Step 1 of Pivot / Voting: assign pivot `p` label `ℓ`, and assign every `v` the temporary label
`TMP(v) = π p v ℓ`. By `π_diag`, `pivotAssign I p ℓ p = ℓ`. -/
def pivotAssign (I : UniqueGamesInstance V G Q) (p : V) (ℓ : Q) : V → Q :=
  fun v => I.π p v ℓ

theorem pivotAssign_apply (I : UniqueGamesInstance V G Q) (p : V) (ℓ : Q) (v : V) :
    I.pivotAssign p ℓ v = I.π p v ℓ := by
  rfl

@[simp]
theorem pivotAssign_self (I : UniqueGamesInstance V G Q) (p : V) (ℓ : Q) :
    I.pivotAssign p ℓ p = ℓ := by
  simp [pivotAssign, I.π_diag]

/-- For `LinearEqInstance`, `pivotAssign I.toUG p 0 v = c v p` (matching `main.tex:443,521`). -/
theorem pivotAssign_linearEq_zero {q : ℕ} (I : LinearEqInstance V G q) (p v : V) :
    I.toUG.pivotAssign p 0 v = I.c v p := by
  simp [pivotAssign, I.c_skew p v]

/-- Vote cast by neighbor `u` for vertex `v` given temporary labeling `tmp`: `π u v (tmp u)`. -/
def castVote (I : UniqueGamesInstance V G Q) (tmp : V → Q) (u v : V) : Q :=
  I.π u v (tmp u)

theorem castVote_apply (I : UniqueGamesInstance V G Q) (tmp : V → Q) (u v : V) :
    I.castVote tmp u v = I.π u v (tmp u) := by
  rfl

/-- For `LinearEqInstance`, `castVote I.toUG tmp u v = c v u + tmp u` (matching `main.tex:525`). -/
theorem castVote_linearEq {q : ℕ} (I : LinearEqInstance V G q) (tmp : V → ZMod q) (u v : V) :
    I.toUG.castVote tmp u v = I.c v u + tmp u := by
  simp [castVote, I.c_skew u v, sub_eq_add_neg, add_comm]

/-- Tally of votes for label `a` at vertex `v` cast by the voter set `voters`. -/
def voteCount [DecidableEq Q] (I : UniqueGamesInstance V G Q) (voters : Finset V) (tmp : V → Q)
    (v : V) (a : Q) : ℕ :=
  (voters.filter fun u => I.castVote tmp u v = a).card

theorem voteCount_eq_card [DecidableEq Q] (I : UniqueGamesInstance V G Q) (voters : Finset V)
    (tmp : V → Q) (v : V) (a : Q) :
    I.voteCount voters tmp v a = (voters.filter fun u => I.castVote tmp u v = a).card := by
  rfl

theorem voteCount_le_card [DecidableEq Q] (I : UniqueGamesInstance V G Q) (voters : Finset V)
    (tmp : V → Q) (v : V) (a : Q) :
    I.voteCount voters tmp v a ≤ voters.card :=
  Finset.card_filter_le _ _

theorem voteCount_add_le_card [DecidableEq Q] (I : UniqueGamesInstance V G Q) (voters : Finset V)
    (tmp : V → Q) (v : V) {a b : Q} (hab : a ≠ b) :
    I.voteCount voters tmp v a + I.voteCount voters tmp v b ≤ voters.card := by
  classical
  rw [voteCount, voteCount, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_filter]
    intro u _ h1 h2
    exact hab (h1.symm.trans h2)

/-- Strict majority wins under any plurality tie-breaking rule. -/
theorem plurality_eq_of_strict_majority [DecidableEq Q] {tie : (Q → ℕ) → Q}
    (htie : IsPluralityRule tie) (I : UniqueGamesInstance V G Q) (voters : Finset V)
    (tmp : V → Q) (v : V) (a : Q)
    (hmaj : voters.card < 2 * I.voteCount voters tmp v a) :
    tie (I.voteCount voters tmp v) = a := by
  by_contra hne
  have hwin : I.voteCount voters tmp v a ≤
      I.voteCount voters tmp v (tie (I.voteCount voters tmp v)) :=
    htie _ a
  have hsum := I.voteCount_add_le_card voters tmp v (Ne.symm hne)
  omega

/-- Voters for vertex `v` in the Complete-Graph Voting Algorithm (`main.tex:522`): all vertices
other than `v` and the pivot `p` (`p` does not vote). -/
def completeVoters [Fintype V] [DecidableEq V] (p v : V) : Finset V :=
  (Finset.univ.erase p).erase v

@[simp]
theorem mem_completeVoters [Fintype V] [DecidableEq V] {p v u : V} :
    u ∈ completeVoters p v ↔ u ≠ v ∧ u ≠ p := by
  simp [completeVoters]

theorem card_completeVoters_self [Fintype V] [DecidableEq V] (p : V) :
    (completeVoters p p).card = Fintype.card V - 1 := by
  simp [completeVoters, Finset.card_erase_of_mem]

theorem card_completeVoters_ne [Fintype V] [DecidableEq V] {p v : V} (hvp : v ≠ p) :
    (completeVoters p v).card = Fintype.card V - 2 := by
  have hvmem : v ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hvp, Finset.mem_univ v⟩
  rw [completeVoters, Finset.card_erase_of_mem hvmem,
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
  omega

/-- Final labeling `FINAL` of the Voting Algorithm (`main.tex:518–528`) for pivot `p` and
pivot label `ℓ`, using plurality rule `tie`. -/
def votingFin [Fintype V] [DecidableEq V] [DecidableEq Q] (I : UniqueGamesInstance V G Q)
    (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) : V → Q :=
  fun v => tie (I.voteCount (completeVoters p v) (I.pivotAssign p ℓ) v)

theorem votingFin_apply [Fintype V] [DecidableEq V] [DecidableEq Q] (I : UniqueGamesInstance V G Q)
    (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) (v : V) :
    I.votingFin tie p ℓ v = tie (I.voteCount (completeVoters p v) (I.pivotAssign p ℓ) v) := by
  rfl

/-- Optimal value achieved by the Voting Algorithm over all pivots `p` and pivot labels `ℓ`
(`main.tex:797–801`, Step 4 for `\UGC`). -/
noncomputable def votingBestVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) : ℕ :=
  sInf { k : ℕ | ∃ (p : V) (ℓ : Q), I.unsatCount (I.votingFin tie p ℓ) = k }

theorem votingBestVal_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) :
    I.votingBestVal tie ≤ I.unsatCount (I.votingFin tie p ℓ) :=
  Nat.sInf_le ⟨p, ℓ, rfl⟩

theorem exists_votingBestVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    [Nonempty V] [Nonempty Q] (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) :
    ∃ (p : V) (ℓ : Q), I.unsatCount (I.votingFin tie p ℓ) = I.votingBestVal tie := by
  have hne : { k : ℕ | ∃ (p : V) (ℓ : Q), I.unsatCount (I.votingFin tie p ℓ) = k }.Nonempty :=
    ⟨I.unsatCount (I.votingFin tie (Classical.arbitrary V) (Classical.arbitrary Q)),
      Classical.arbitrary V, Classical.arbitrary Q, rfl⟩
  exact Nat.sInf_mem hne

/-- Optimal value achieved by the Voting Algorithm for `\minLinEqQcomp` (`main.tex:529`),
which fixes pivot label `0` and minimizes over all pivots `p : V`. -/
noncomputable def linEqVotingBestVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {q : ℕ}
    (I : LinearEqInstance V G q) (tie : (ZMod q → ℕ) → ZMod q) : ℕ :=
  sInf { k : ℕ | ∃ p : V, I.toUG.unsatCount (I.toUG.votingFin tie p 0) = k }

theorem linEqVotingBestVal_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {q : ℕ}
    (I : LinearEqInstance V G q) (tie : (ZMod q → ℕ) → ZMod q) (p : V) :
    linEqVotingBestVal I tie ≤ I.toUG.unsatCount (I.toUG.votingFin tie p 0) :=
  Nat.sInf_le ⟨p, rfl⟩

theorem exists_linEqVotingBestVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]
    {q : ℕ} (I : LinearEqInstance V G q) (tie : (ZMod q → ℕ) → ZMod q) :
    ∃ p : V, I.toUG.unsatCount (I.toUG.votingFin tie p 0) = linEqVotingBestVal I tie := by
  have hne : { k : ℕ | ∃ p : V, I.toUG.unsatCount (I.toUG.votingFin tie p 0) = k }.Nonempty :=
    ⟨I.toUG.unsatCount (I.toUG.votingFin tie (Classical.arbitrary V) 0), Classical.arbitrary V, rfl⟩
  exact Nat.sInf_mem hne

/-- Non-abstaining vertices in the Everywhere-Dense Voting Algorithm (`main.tex:829–836`):
`p` together with all neighbors of `p`. -/
def denseNonAbstaining [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V) : Finset V :=
  insert p (G.neighborFinset p)

@[simp]
theorem mem_denseNonAbstaining [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p u : V} :
    u ∈ denseNonAbstaining G p ↔ u = p ∨ G.Adj p u := by
  simp [denseNonAbstaining]

/-- Voters for vertex `v` in the Everywhere-Dense Voting Algorithm (`main.tex:833–836`):
neighbors of `v` that are non-abstaining (note `p` votes if `G.Adj p v`). -/
def denseVoters [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p v : V) : Finset V :=
  G.neighborFinset v ∩ denseNonAbstaining G p

@[simp]
theorem mem_denseVoters [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p v u : V} :
    u ∈ denseVoters G p v ↔ G.Adj v u ∧ (u = p ∨ G.Adj p u) := by
  simp [denseVoters]

/-- Final labeling `FINAL` of the Everywhere-Dense Voting Algorithm (`main.tex:829–840`)
for pivot `p` and pivot label `ℓ`. -/
def denseVotingFin [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) : V → Q :=
  fun v => tie (I.voteCount (denseVoters G p v) (I.pivotAssign p ℓ) v)

theorem denseVotingFin_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) (v : V) :
    I.denseVotingFin tie p ℓ v = tie (I.voteCount (denseVoters G p v) (I.pivotAssign p ℓ) v) := by
  rfl

/-- Optimal value achieved by the Everywhere-Dense Voting Algorithm over all `(p, ℓ)`
(`main.tex:842,1100–1102`). -/
noncomputable def denseVotingBestVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq Q] (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) : ℕ :=
  sInf { k : ℕ | ∃ (p : V) (ℓ : Q), I.unsatCount (I.denseVotingFin tie p ℓ) = k }

theorem denseVotingBestVal_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) :
    I.denseVotingBestVal tie ≤ I.unsatCount (I.denseVotingFin tie p ℓ) :=
  Nat.sInf_le ⟨p, ℓ, rfl⟩

theorem exists_denseVotingBestVal [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    [Nonempty V] [Nonempty Q] (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) :
    ∃ (p : V) (ℓ : Q), I.unsatCount (I.denseVotingFin tie p ℓ) = I.denseVotingBestVal tie := by
  have hne : { k : ℕ | ∃ (p : V) (ℓ : Q), I.unsatCount (I.denseVotingFin tie p ℓ) = k }.Nonempty :=
    ⟨I.unsatCount (I.denseVotingFin tie (Classical.arbitrary V) (Classical.arbitrary Q)),
      Classical.arbitrary V, Classical.arbitrary Q, rfl⟩
  exact Nat.sInf_mem hne

/-- Variant of the Everywhere-Dense Voting Algorithm where `p` does not vote
(`main.tex:850–851`). -/
def denseVotingFinNoPivot [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq Q]
    (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) : V → Q :=
  fun v => tie (I.voteCount (G.neighborFinset v ∩ G.neighborFinset p) (I.pivotAssign p ℓ) v)

theorem denseVotingFinNoPivot_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq Q] (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) (p : V) (ℓ : Q) (v : V) :
    I.denseVotingFinNoPivot tie p ℓ v =
      tie (I.voteCount (G.neighborFinset v ∩ G.neighborFinset p) (I.pivotAssign p ℓ) v) := by
  rfl

/-- Optimal value of the non-pivot-voting Everywhere-Dense Voting Algorithm over all `(p, ℓ)`. -/
noncomputable def denseVotingBestValNoPivot [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq Q] (I : UniqueGamesInstance V G Q) (tie : (Q → ℕ) → Q) : ℕ :=
  sInf { k : ℕ | ∃ (p : V) (ℓ : Q), I.unsatCount (I.denseVotingFinNoPivot tie p ℓ) = k }

theorem exists_denseVotingBestValNoPivot [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq Q] [Nonempty V] [Nonempty Q] (I : UniqueGamesInstance V G Q)
    (tie : (Q → ℕ) → Q) :
    ∃ (p : V) (ℓ : Q),
      I.unsatCount (I.denseVotingFinNoPivot tie p ℓ) = I.denseVotingBestValNoPivot tie := by
  have hne : { k : ℕ | ∃ (p : V) (ℓ : Q),
      I.unsatCount (I.denseVotingFinNoPivot tie p ℓ) = k }.Nonempty :=
    ⟨I.unsatCount (I.denseVotingFinNoPivot tie (Classical.arbitrary V) (Classical.arbitrary Q)),
      Classical.arbitrary V, Classical.arbitrary Q, rfl⟩
  exact Nat.sInf_mem hne

end UniqueGamesInstance

end Papers.arxiv_2110_11851
