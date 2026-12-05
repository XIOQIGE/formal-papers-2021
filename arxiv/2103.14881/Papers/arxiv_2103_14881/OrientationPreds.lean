module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# Orientation Degree Predicates and Finite-Graph Degree Bridge

This module formalizes the infinite-cardinality (`Set.encard`) orientation degree predicates and
finite-graph bridges to `Graph.Orientation.indegree` used in Section 7 (*An application:
Degree-constrained orientations of infinite graphs*) of Attila Joó's paper *"On the
Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`,
`main.tex` lines 1067–1151).

All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ingoingEdges`, `nonIngoingEdges`: edges oriented into or not oriented into a vertex, with
  finite-graph bridge lemmas (`ncard_ingoingEdges_eq_indegree`, `encard_ingoingEdges_eq_indegree`,
  `ncard_nonIngoingEdges_add_indegree`, `ncard_nonIngoingEdges_reverse_add_card_internalEdges`,
  `indegree_add_indegree_reverse`).
- `IsAboveAt`, `IsStrictlyAboveAt`, `IsAbove`, `IsBelowAt`, `IsStrictlyBelowAt`, `IsBelow`,
  `IsStrictlyBelow`, `IsConsistentBounds`: infinite-cardinality degree-constraint predicates.
- `isStrictlyBelowAt_of_not_isAboveAt`, `isStrictlyBelowAt_iff_not_isAboveAt`,
  `isAboveAt_iff_le_indegree`, `isBelowAt_iff_indegree_le`: monotonicity and finite-graph
  indegree characterizations.
-/

public section

open Set

namespace Papers.arxiv_2103_14881

universe u v

/-! ### 1. Orientation Degree Sets, Bounds, and Finite-Graph Degree Bridge -/

section OrientationPredicates

variable {V : Type u} {E : Type v} {G : Graph V E}

/-- The set of actual edges oriented into `v` by `D`. -/
def ingoingEdges (D : G.Orientation) (v : G.vertexSet) : Set G.edgeSet :=
  {e : G.edgeSet | D.head e = v}

/-- Definitional expansion of `ingoingEdges`. -/
theorem ingoingEdges_def (D : G.Orientation) (v : G.vertexSet) :
    ingoingEdges D v = {e : G.edgeSet | D.head e = v} := by
  rw [ingoingEdges]

/-- Membership characterization for `ingoingEdges`. -/
@[simp, grind =]
theorem mem_ingoingEdges_iff {D : G.Orientation} {v : G.vertexSet} {e : G.edgeSet} :
    e ∈ ingoingEdges D v ↔ D.head e = v := Iff.rfl

/-- The set of actual edges incident with `v` that are not oriented into `v` by `D`. -/
def nonIngoingEdges (D : G.Orientation) (v : G.vertexSet) : Set G.edgeSet :=
  {e : G.edgeSet | G.Inc e.1 v.1 ∧ D.head e ≠ v}

/-- Definitional expansion of `nonIngoingEdges`. -/
theorem nonIngoingEdges_def (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D v = {e : G.edgeSet | G.Inc e.1 v.1 ∧ D.head e ≠ v} := by
  rw [nonIngoingEdges]

/-- Membership characterization for `nonIngoingEdges`. -/
@[simp, grind =]
theorem mem_nonIngoingEdges_iff {D : G.Orientation} {v : G.vertexSet} {e : G.edgeSet} :
    e ∈ nonIngoingEdges D v ↔ G.Inc e.1 v.1 ∧ D.head e ≠ v := Iff.rfl

/-- Every edge in `ingoingEdges D v` is incident with `v`. -/
theorem ingoingEdges_subset_inc (D : G.Orientation) (v : G.vertexSet) :
    ingoingEdges D v ⊆ {e : G.edgeSet | G.Inc e.1 v.1} := by
  intro e he
  rw [mem_ingoingEdges_iff] at he
  exact he ▸ D.head_inc e

/-- Every edge in `nonIngoingEdges D v` is incident with `v`. -/
theorem nonIngoingEdges_subset_inc (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D v ⊆ {e : G.edgeSet | G.Inc e.1 v.1} :=
  fun _ he ↦ he.1

/-- `ingoingEdges D v` and `nonIngoingEdges D v` are disjoint. -/
theorem disjoint_ingoingEdges_nonIngoingEdges (D : G.Orientation) (v : G.vertexSet) :
    Disjoint (ingoingEdges D v) (nonIngoingEdges D v) :=
  disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1

/-- `ingoingEdges D v` and `nonIngoingEdges D v` partition the edges incident with `v`. -/
theorem ingoingEdges_union_nonIngoingEdges (D : G.Orientation) (v : G.vertexSet) :
    ingoingEdges D v ∪ nonIngoingEdges D v = {e : G.edgeSet | G.Inc e.1 v.1} := by
  ext e
  refine ⟨fun h ↦ h.elim (fun he ↦ ingoingEdges_subset_inc D v he) And.left, fun hinc ↦ ?_⟩
  by_cases hhead : D.head e = v
  · exact Or.inl hhead
  · exact Or.inr ⟨hinc, hhead⟩

/-- Any loop edge at `v` has both head and tail equal to `v` in any orientation `D`. -/
theorem loop_implies_head_eq (D : G.Orientation) {e : G.edgeSet} {v : G.vertexSet}
    (hloop : G.IsLoopAt e.1 v.1) : D.head e = v ∧ D.tail e = v := by
  rcases (D.isLink e).eq_and_eq_or_eq_and_eq hloop with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Subtype.ext h2, Subtype.ext h1⟩
  · exact ⟨Subtype.ext h2, Subtype.ext h1⟩

/-- `nonIngoingEdges D.reverse v` equals `ingoingEdges D v` minus loops at `v`. -/
theorem nonIngoingEdges_reverse_eq_sdiff (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D.reverse v =
      ingoingEdges D v \ {e : G.edgeSet | G.IsLoopAt e.1 v.1} := by
  ext e
  simp only [mem_nonIngoingEdges_iff, D.reverse_head, mem_sdiff, mem_ingoingEdges_iff,
    mem_ofPred_eq]
  refine ⟨fun ⟨hinc, htail⟩ ↦ ⟨?_, fun hloop ↦ htail (loop_implies_head_eq D hloop).2⟩,
    fun ⟨hhead, hnloop⟩ ↦ ⟨hhead ▸ D.head_inc e, fun htail ↦ hnloop ?_⟩⟩
  · exact Subtype.ext ((hinc.eq_or_eq_of_isLink (D.isLink e)).resolve_left
      (fun h ↦ htail (Subtype.ext h.symm))).symm
  · simpa [htail] using (D.tail_eq_head_iff_isLoopAt e).mp (htail.trans hhead.symm)

/-- `nonIngoingEdges D v` equals `ingoingEdges D.reverse v` minus loops at `v`. -/
theorem nonIngoingEdges_eq_sdiff (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D v =
      ingoingEdges D.reverse v \ {e : G.edgeSet | G.IsLoopAt e.1 v.1} := by
  simpa using nonIngoingEdges_reverse_eq_sdiff D.reverse v

/-- `nonIngoingEdges D.reverse v` is always contained in `ingoingEdges D v`. -/
theorem nonIngoingEdges_reverse_subset_ingoingEdges (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D.reverse v ⊆ ingoingEdges D v := by
  rw [nonIngoingEdges_reverse_eq_sdiff]
  exact sdiff_subset

/-- `nonIngoingEdges D v` is always contained in `ingoingEdges D.reverse v`. -/
theorem nonIngoingEdges_subset_ingoingEdges_reverse (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D v ⊆ ingoingEdges D.reverse v := by
  rw [nonIngoingEdges_eq_sdiff]
  exact sdiff_subset

/-- On a loopless graph, `nonIngoingEdges D.reverse v = ingoingEdges D v`. -/
@[simp]
theorem nonIngoingEdges_reverse_eq [G.Loopless] (D : G.Orientation) (v : G.vertexSet) :
    nonIngoingEdges D.reverse v = ingoingEdges D v := by
  rw [nonIngoingEdges_reverse_eq_sdiff]
  simp

/-- On a loopless graph, `ingoingEdges D.reverse v = nonIngoingEdges D v`. -/
@[simp]
theorem ingoingEdges_reverse_eq [G.Loopless] (D : G.Orientation) (v : G.vertexSet) :
    ingoingEdges D.reverse v = nonIngoingEdges D v := by
  rw [nonIngoingEdges_eq_sdiff]
  simp

section FiniteBridge

/-- On a graph with finitely many edges, `(ingoingEdges D v).ncard = D.indegree v`. -/
theorem ncard_ingoingEdges_eq_indegree (D : G.Orientation) [Fintype G.edgeSet]
    (v : G.vertexSet) :
    (ingoingEdges D v).ncard = D.indegree v := by
  classical
  rw [D.indegree_def v, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

/-- On a graph with finitely many edges, `(ingoingEdges D v).encard = D.indegree v`. -/
theorem encard_ingoingEdges_eq_indegree (D : G.Orientation) [Fintype G.edgeSet]
    (v : G.vertexSet) :
    (ingoingEdges D v).encard = (D.indegree v : ℕ∞) := by
  rw [← ncard_ingoingEdges_eq_indegree, (toFinite _).cast_ncard_eq]

/-- On a graph with finitely many edges, `(nonIngoingEdges D v).ncard + D.indegree v` equals
the total number of incident edges at `v`. -/
theorem ncard_nonIngoingEdges_add_indegree (D : G.Orientation) [Fintype G.edgeSet]
    (v : G.vertexSet) :
    (nonIngoingEdges D v).ncard + D.indegree v = (G.incidentEdges {v}).card := by
  rw [← ncard_ingoingEdges_eq_indegree, add_comm,
    ← Set.ncard_union_eq (disjoint_ingoingEdges_nonIngoingEdges D v) (toFinite _) (toFinite _),
    ingoingEdges_union_nonIngoingEdges, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

/-- On a graph with finitely many edges, `(nonIngoingEdges D.reverse v).ncard + ℓ(v)` equals
`D.indegree v`, where `ℓ(v) = (G.internalEdges {v}).card` is the number of loops at `v`. -/
theorem ncard_nonIngoingEdges_reverse_add_card_internalEdges (D : G.Orientation)
    [Fintype G.edgeSet] (v : G.vertexSet) :
    (nonIngoingEdges D.reverse v).ncard + (G.internalEdges {v}).card = D.indegree v := by
  have hsub : {e : G.edgeSet | G.IsLoopAt e.1 v.1} ⊆ ingoingEdges D v :=
    fun _ he ↦ (loop_implies_head_eq D he).1
  rw [← ncard_ingoingEdges_eq_indegree, nonIngoingEdges_reverse_eq_sdiff, ← Set.ncard_coe_finset]
  have heq : (↑(G.internalEdges {v}) : Set G.edgeSet) = {e : G.edgeSet | G.IsLoopAt e.1 v.1} := by
    ext e
    simp only [Finset.mem_coe, Graph.mem_internalEdges, Finset.mem_singleton, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by subst hx hy; exact hxy, fun hloop ↦ ⟨v, rfl, v, rfl, hloop⟩⟩
  rw [heq]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub (toFinite _)

/-- On a graph with finitely many edges, `D.indegree v + D.reverse.indegree v` equals the sum of
the incident edge count and the loop count at `v`. -/
theorem indegree_add_indegree_reverse (D : G.Orientation) [Fintype G.edgeSet]
    (v : G.vertexSet) :
    D.indegree v + D.reverse.indegree v =
      (G.incidentEdges {v}).card + (G.internalEdges {v}).card := by
  have h1 := ncard_nonIngoingEdges_add_indegree D v
  have h2 := ncard_nonIngoingEdges_reverse_add_card_internalEdges D.reverse v
  rw [D.reverse_reverse] at h2
  omega

/-- On a finite loopless graph, `(nonIngoingEdges D.reverse v).ncard = D.indegree v`. -/
theorem ncard_nonIngoingEdges_reverse_eq_indegree (D : G.Orientation) [Fintype G.edgeSet]
    [G.Loopless] (v : G.vertexSet) :
    (nonIngoingEdges D.reverse v).ncard = D.indegree v := by
  rw [nonIngoingEdges_reverse_eq, ncard_ingoingEdges_eq_indegree]

/-- On a finite loopless graph, `(nonIngoingEdges D v).ncard = D.reverse.indegree v`. -/
theorem ncard_nonIngoingEdges_eq_indegree_reverse (D : G.Orientation) [Fintype G.edgeSet]
    [G.Loopless] (v : G.vertexSet) :
    (nonIngoingEdges D v).ncard = D.reverse.indegree v := by
  simpa using ncard_nonIngoingEdges_reverse_eq_indegree D.reverse v

end FiniteBridge

/-- An orientation `D` is *above* `o` at `v` if `o v ≥ 0` implies at least `o v` ingoing edges at
`v`, and `o v < 0` implies at most `-o v` edges in `δ(v)` are not oriented towards `v`. -/
def IsAboveAt (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) : Prop :=
  (0 ≤ o v → ((o v).toNat : ℕ∞) ≤ (ingoingEdges D v).encard) ∧
    (o v < 0 → (nonIngoingEdges D v).encard ≤ ((-o v).toNat : ℕ∞))

/-- Definitional unfolding of `IsAboveAt`. -/
theorem isAboveAt_def (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) :
    IsAboveAt o D v ↔
      (0 ≤ o v → ((o v).toNat : ℕ∞) ≤ (ingoingEdges D v).encard) ∧
        (o v < 0 → (nonIngoingEdges D v).encard ≤ ((-o v).toNat : ℕ∞)) := Iff.rfl

/-- An orientation `D` is *strictly above* `o` at `v` if strict inequality holds in `IsAboveAt`. -/
def IsStrictlyAboveAt (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) : Prop :=
  (0 ≤ o v → ((o v).toNat : ℕ∞) < (ingoingEdges D v).encard) ∧
    (o v < 0 → (nonIngoingEdges D v).encard < ((-o v).toNat : ℕ∞))

/-- Definitional unfolding of `IsStrictlyAboveAt`. -/
theorem isStrictlyAboveAt_def (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) :
    IsStrictlyAboveAt o D v ↔
      (0 ≤ o v → ((o v).toNat : ℕ∞) < (ingoingEdges D v).encard) ∧
        (o v < 0 → (nonIngoingEdges D v).encard < ((-o v).toNat : ℕ∞)) := Iff.rfl

/-- `D` is *above* `o` if `D` is above `o` at every vertex. -/
def IsAbove (o : G.vertexSet → ℤ) (D : G.Orientation) : Prop :=
  ∀ v, IsAboveAt o D v

/-- Definitional unfolding of `IsAbove`. -/
theorem isAbove_def (o : G.vertexSet → ℤ) (D : G.Orientation) :
    IsAbove o D ↔ ∀ v, IsAboveAt o D v := Iff.rfl

/-- `D` is *below* `o` at `v` if `D.reverse` is above `-o` at `v`. -/
def IsBelowAt (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) : Prop :=
  IsAboveAt (-o) D.reverse v

/-- Definitional unfolding of `IsBelowAt`. -/
theorem isBelowAt_def (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) :
    IsBelowAt o D v ↔ IsAboveAt (-o) D.reverse v := Iff.rfl

/-- `D` is *strictly below* `o` at `v` if `D.reverse` is strictly above `-o` at `v`. -/
def IsStrictlyBelowAt (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) : Prop :=
  IsStrictlyAboveAt (-o) D.reverse v

/-- Definitional unfolding of `IsStrictlyBelowAt`. -/
theorem isStrictlyBelowAt_def (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet) :
    IsStrictlyBelowAt o D v ↔ IsStrictlyAboveAt (-o) D.reverse v := Iff.rfl

/-- `D` is *below* `o` if `D` is below `o` at every vertex. -/
def IsBelow (o : G.vertexSet → ℤ) (D : G.Orientation) : Prop :=
  ∀ v, IsBelowAt o D v

/-- Definitional unfolding of `IsBelow`. -/
theorem isBelow_def (o : G.vertexSet → ℤ) (D : G.Orientation) :
    IsBelow o D ↔ ∀ v, IsBelowAt o D v := Iff.rfl

/-- `D` is *strictly below* `o` if `D` is strictly below `o` at every vertex. -/
def IsStrictlyBelow (o : G.vertexSet → ℤ) (D : G.Orientation) : Prop :=
  ∀ v, IsStrictlyBelowAt o D v

/-- Definitional unfolding of `IsStrictlyBelow`. -/
theorem isStrictlyBelow_def (o : G.vertexSet → ℤ) (D : G.Orientation) :
    IsStrictlyBelow o D ↔ ∀ v, IsStrictlyBelowAt o D v := Iff.rfl

/-- A pair `(o, p)` of bounding functions is *consistent* if every vertex admits a local
orientation `D_v` simultaneously above `o` at `v` and below `p` at `v`. -/
def IsConsistentBounds (o p : G.vertexSet → ℤ) : Prop :=
  ∀ v, ∃ D : G.Orientation, IsAboveAt o D v ∧ IsBelowAt p D v

/-- Definitional unfolding of `IsConsistentBounds`. -/
theorem isConsistentBounds_def (o p : G.vertexSet → ℤ) :
    IsConsistentBounds o p ↔ ∀ v, ∃ D : G.Orientation, IsAboveAt o D v ∧ IsBelowAt p D v :=
  Iff.rfl

/-- Strictly above implies above at `v`. -/
theorem IsStrictlyAboveAt.isAboveAt {o : G.vertexSet → ℤ} {D : G.Orientation} {v : G.vertexSet}
    (h : IsStrictlyAboveAt o D v) : IsAboveAt o D v :=
  ⟨fun h0 ↦ (h.1 h0).le, fun hlt ↦ (h.2 hlt).le⟩

/-- Strictly below implies below at `v`. -/
theorem IsStrictlyBelowAt.isBelowAt {o : G.vertexSet → ℤ} {D : G.Orientation} {v : G.vertexSet}
    (h : IsStrictlyBelowAt o D v) : IsBelowAt o D v :=
  IsStrictlyAboveAt.isAboveAt h

/-- Failure to be above `o` at `v` always implies strictly below `o` at `v` (valid even with
loops). -/
theorem isStrictlyBelowAt_of_not_isAboveAt {o : G.vertexSet → ℤ} {D : G.Orientation}
    {v : G.vertexSet} (h : ¬ IsAboveAt o D v) : IsStrictlyBelowAt o D v := by
  rw [isAboveAt_def] at h
  rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def]
  rcases lt_trichotomy (o v) 0 with hneg | hzero | hpos
  · have hlt : ((-o v).toNat : ℕ∞) < (nonIngoingEdges D v).encard := by
      by_contra! hle
      exact h ⟨fun h0 ↦ absurd h0 (not_le_of_gt hneg), fun _ ↦ hle⟩
    refine ⟨fun _ ↦ hlt.trans_le (encard_mono (nonIngoingEdges_subset_ingoingEdges_reverse D v)),
      fun hneg' ↦ ?_⟩
    simp only [Pi.neg_apply] at hneg'
    omega
  · exfalso
    apply h
    refine ⟨fun _ ↦ ?_, fun hlt ↦ absurd hlt (by omega)⟩
    simp [hzero]
  · have hlt : (ingoingEdges D v).encard < ((o v).toNat : ℕ∞) := by
      by_contra! hle
      exact h ⟨fun _ ↦ hle, fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
    refine ⟨fun hpos' ↦ ?_, fun _ ↦ ?_⟩
    · simp only [Pi.neg_apply] at hpos'
      omega
    · simp only [Pi.neg_apply, neg_neg]
      exact (encard_mono (nonIngoingEdges_reverse_subset_ingoingEdges D v)).trans_lt hlt

/-- On a loopless graph, when `o v ≠ 0`, `IsStrictlyBelowAt o D v ↔ ¬ IsAboveAt o D v`. -/
theorem isStrictlyBelowAt_iff_not_isAboveAt [G.Loopless] {o : G.vertexSet → ℤ}
    {D : G.Orientation} {v : G.vertexSet} (ho : o v ≠ 0) :
    IsStrictlyBelowAt o D v ↔ ¬ IsAboveAt o D v := by
  refine ⟨fun hs ha ↦ ?_, isStrictlyBelowAt_of_not_isAboveAt⟩
  rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def] at hs
  rw [isAboveAt_def] at ha
  rcases lt_or_gt_of_ne ho with hneg | hpos
  · have h1 := hs.1 (by simp; omega)
    have h2 := ha.2 hneg
    rw [ingoingEdges_reverse_eq] at h1
    simp only [Pi.neg_apply] at h1
    exact h1.not_ge h2
  · have h1 := hs.2 (by simp; omega)
    have h2 := ha.1 hpos.le
    rw [nonIngoingEdges_reverse_eq] at h1
    simp only [Pi.neg_apply, neg_neg] at h1
    exact h1.not_ge h2

/-- Finite-graph characterization of `IsAboveAt` as a lower bound on `D.indegree v`. -/
theorem isAboveAt_iff_le_indegree (o : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet)
    [Fintype G.edgeSet] :
    IsAboveAt o D v ↔
      (if 0 ≤ o v then (o v).toNat else (G.incidentEdges {v}).card - (-o v).toNat) ≤
        D.indegree v := by
  rw [isAboveAt_def]
  split_ifs with h0
  · rw [encard_ingoingEdges_eq_indegree, Nat.cast_le]
    exact ⟨fun h ↦ h.1 h0, fun h ↦ ⟨fun _ ↦ h, fun hlt ↦ absurd hlt (not_lt_of_ge h0)⟩⟩
  · have hlt : o v < 0 := not_le.mp h0
    rw [← (toFinite (nonIngoingEdges D v)).cast_ncard_eq, Nat.cast_le]
    have hsum := ncard_nonIngoingEdges_add_indegree D v
    constructor
    · intro h
      have := h.2 hlt
      omega
    · intro h
      refine ⟨fun hge ↦ absurd hge h0, fun _ ↦ by omega⟩

/-- Finite-graph characterization of `IsBelowAt` as an upper bound on `D.indegree v`, valid for
all finite multigraphs (loops included) provided `-p v` is realizable when `p v ≤ 0`. -/
theorem isBelowAt_iff_indegree_le (p : G.vertexSet → ℤ) (D : G.Orientation) (v : G.vertexSet)
    [Fintype G.edgeSet]
    (hcap : p v ≤ 0 → (-p v).toNat ≤ (G.incidentEdges {v}).card + (G.internalEdges {v}).card) :
    IsBelowAt p D v ↔
      D.indegree v ≤
        (if p v ≤ 0 then (G.incidentEdges {v}).card + (G.internalEdges {v}).card - (-p v).toNat
          else (G.internalEdges {v}).card + (p v).toNat) := by
  rw [isBelowAt_def, isAboveAt_def]
  have hsum := indegree_add_indegree_reverse D v
  have hrev := ncard_nonIngoingEdges_reverse_add_card_internalEdges D v
  split_ifs with hp
  · have hneg0 : 0 ≤ (-p) v := by simp [hp]
    rw [encard_ingoingEdges_eq_indegree, Nat.cast_le]
    constructor
    · intro h
      have := h.1 hneg0
      simp only [Pi.neg_apply] at this
      omega
    · intro h
      have hcap' := hcap hp
      refine ⟨fun _ ↦ ?_, fun hlt ↦ absurd hlt (not_lt_of_ge hneg0)⟩
      simp only [Pi.neg_apply]
      omega
  · have hppos : 0 < p v := not_le.mp hp
    have hneglt : (-p) v < 0 := by simp [hppos]
    rw [← (toFinite (nonIngoingEdges D.reverse v)).cast_ncard_eq, Nat.cast_le]
    constructor
    · intro h
      have := h.2 hneglt
      simp only [Pi.neg_apply, neg_neg] at this
      omega
    · intro h
      refine ⟨fun hge ↦ absurd hge (not_le_of_gt hneglt), fun _ ↦ ?_⟩
      simp only [Pi.neg_apply, neg_neg]
      omega

end OrientationPredicates

end Papers.arxiv_2103_14881
