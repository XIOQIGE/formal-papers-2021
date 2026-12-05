module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Cycle Surgery and Spanning-Tree Component Cycling

Deterministic graph-theoretic engines for building, orienting, splicing, and merging
simple cycles represented as vertex lists, together with spanning-tree leaf-peeling
constructions for connected-component cycles, tree-of-cycles merging, and batch
absorber path splicing.

## Main declarations

- `Papers.arxiv_2102_02321.IsCycleList`: predicate asserting that a
  vertex list of length at least `3` has no duplicates and forms a cyclic `G`-walk.
- `Papers.arxiv_2102_02321.HasCycleEdge`,
  `Papers.arxiv_2102_02321.cycleListEdges`: cyclic consecutive edges of a
  vertex list, as a predicate and as a `Finset`.
- `Papers.arxiv_2102_02321.isHamiltonian_of_isCycleList`: converts a
  spanning `IsCycleList` into `SimpleGraph.IsHamiltonian` via an explicit
  `Walk.IsHamiltonianCycle`.
- `Papers.arxiv_2102_02321.IsCycleList.rotate`,
  `Papers.arxiv_2102_02321.IsCycleList.reverse`,
  `Papers.arxiv_2102_02321.IsCycleList.exists_orient_head_last`: cyclic
  symmetries and reorientation placing a chosen cycle edge across `getLast?` and `head?`.
- `Papers.arxiv_2102_02321.IsCycleList.splicePath`,
  `Papers.arxiv_2102_02321.IsCycleList.mergeCycles`: local surgery
  operations splicing a vertex-disjoint path into an edge or merging two vertex-disjoint
  cycles across a bridge pair.
- `Papers.arxiv_2102_02321.exists_component_cycleList`: constructs a
  component-spanning cycle list covering disjoint clique-like buckets linked along a
  connected auxiliary graph while preserving at most one prescribed edge per bucket.
- `Papers.arxiv_2102_02321.exists_cycleList_of_tree_of_cycles`: merges a
  tree of vertex-disjoint cycle lists along pairwise-distinct bridge edges while
  preserving reserved cycle edges.
- `Papers.arxiv_2102_02321.exists_cycleList_of_absorbers`: splices a
  finite family of pairwise-disjoint absorber paths into distinct cycle edges.

## Source correspondence

* `main.tex`, Section 3 (``, ``):
  deterministic cycle-building and surgery steps for combining component cycles and
  absorbing vertices from sparse cells.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02321

open SimpleGraph

/-! ### Cycle lists and cyclic edges -/

section CycleList

variable {V : Type*} {G : SimpleGraph V} {L : List V}

/-- A list `L` of vertices represents a simple cycle in `G` when `3 ≤ L.length`, `L.Nodup`,
and every consecutive cyclic pair `(L[i], L[(i + 1) % L.length])` is adjacent in `G`. -/
def IsCycleList (G : SimpleGraph V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
    ∀ i : Fin L.length,
      G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩)

/-- Equivalence unfolding the definition of `IsCycleList G L`. -/
theorem isCycleList_def (G : SimpleGraph V) (L : List V) :
    IsCycleList G L ↔ 3 ≤ L.length ∧ L.Nodup ∧
      ∀ i : Fin L.length,
        G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩) :=
  Iff.rfl

/-- `HasCycleEdge L e` holds if `e` is the unordered pair of some consecutive cyclic pair
of vertices in `L`. -/
def HasCycleEdge (L : List V) (e : Sym2 V) : Prop :=
  ∃ i : Fin L.length,
    s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩) = e

/-- Equivalence unfolding the definition of `HasCycleEdge L e`. -/
theorem hasCycleEdge_def (L : List V) (e : Sym2 V) :
    HasCycleEdge L e ↔
      ∃ i : Fin L.length,
        s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩) = e :=
  Iff.rfl

/-- The finite set of cyclic consecutive edges of `L`. -/
def cycleListEdges [DecidableEq V] (L : List V) : Finset (Sym2 V) :=
  Finset.univ.image fun i : Fin L.length ↦
    s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩)

/-- Explicit `Finset.image` formula for `cycleListEdges L`. -/
theorem cycleListEdges_def [DecidableEq V] (L : List V) :
    cycleListEdges L = Finset.univ.image fun i : Fin L.length ↦
      s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩) := by
  rfl

@[simp, grind =]
theorem mem_cycleListEdges [DecidableEq V] (L : List V) (e : Sym2 V) :
    e ∈ cycleListEdges L ↔ HasCycleEdge L e := by
  simp [cycleListEdges, HasCycleEdge]

@[simp]
theorem hasCycleEdge_nil (e : Sym2 V) : ¬HasCycleEdge ([] : List V) e := by
  rintro ⟨i, -⟩; exact i.elim0

@[simp]
theorem cycleListEdges_nil [DecidableEq V] : cycleListEdges ([] : List V) = ∅ := by ext e; simp

/-- Any vertex belonging to a cycle edge `e` of `L` is an element of `L`. -/
theorem HasCycleEdge.mem_of_mem {e : Sym2 V} {v : V} (he : HasCycleEdge L e) (hv : v ∈ e) :
    v ∈ L := by
  rcases he with ⟨i, rfl⟩; simp only [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> exact List.get_mem _ _

/-- If `s(u, v)` is a cycle edge of `L`, then `u ∈ L`. -/
theorem HasCycleEdge.mem_left {u v : V} (he : HasCycleEdge L s(u, v)) : u ∈ L :=
  he.mem_of_mem (Sym2.mem_mk_left u v)

/-- If `s(u, v)` is a cycle edge of `L`, then `v ∈ L`. -/
theorem HasCycleEdge.mem_right {u v : V} (he : HasCycleEdge L s(u, v)) : v ∈ L :=
  he.mem_of_mem (Sym2.mem_mk_right u v)

/-- Any consecutive pair `s(L[i], L[i + 1])` with `i + 1 < L.length` is a cycle edge of `L`. -/
theorem HasCycleEdge.of_consecutive {i : ℕ} (hi : i + 1 < L.length) :
    HasCycleEdge L s(L[i], L[i + 1]) := ⟨⟨i, by omega⟩, by simp [Nat.mod_eq_of_lt hi]⟩

/-- For any nonempty list `L`, `s(L.getLast hne, L.head hne)` is a cycle edge of `L`. -/
theorem HasCycleEdge.of_last_head (hne : L ≠ []) :
    HasCycleEdge L s(L.getLast hne, L.head hne) := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨⟨L.length - 1, by omega⟩, ?_⟩
  simp [show (L.length - 1 + 1) % L.length = 0 by rw [Nat.sub_add_cancel hpos, Nat.mod_self],
    List.getLast_eq_getElem, List.head_eq_getElem_zero]

/-- A `G`-cycle list has length at least `3`. -/
theorem IsCycleList.length_ge_three (hL : IsCycleList G L) : 3 ≤ L.length := hL.1

/-- A `G`-cycle list has positive length. -/
theorem IsCycleList.pos_length (hL : IsCycleList G L) : 0 < L.length := by have := hL.1; omega

/-- A `G`-cycle list is nonempty. -/
theorem IsCycleList.ne_nil (hL : IsCycleList G L) : L ≠ [] :=
  List.ne_nil_of_length_pos hL.pos_length

/-- A `G`-cycle list has no duplicate vertices. -/
theorem IsCycleList.nodup (hL : IsCycleList G L) : L.Nodup := hL.2.1

/-- Every cyclic consecutive pair of vertices in a `G`-cycle list `L` is adjacent in `G`. -/
theorem IsCycleList.adj (hL : IsCycleList G L) (i : Fin L.length) :
    G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩) := hL.2.2 i

/-- Consecutive vertices `L[i]` and `L[i + 1]` of a `G`-cycle list `L` are adjacent in `G`. -/
theorem IsCycleList.adj_consecutive (hL : IsCycleList G L) {i : ℕ} (hi : i + 1 < L.length) :
    G.Adj L[i] L[i + 1] := by simpa [Nat.mod_eq_of_lt hi] using hL.adj ⟨i, by omega⟩

/-- The last and head vertices of a `G`-cycle list `L` are adjacent in `G`. -/
theorem IsCycleList.adj_last_head (hL : IsCycleList G L) :
    G.Adj (L.getLast hL.ne_nil) (L.head hL.ne_nil) := by
  have hpos := hL.pos_length
  simpa [show (L.length - 1 + 1) % L.length = 0 by rw [Nat.sub_add_cancel hpos, Nat.mod_self],
    List.getLast_eq_getElem, List.head_eq_getElem_zero] using hL.adj ⟨L.length - 1, by omega⟩

/-- Endpoints of a cycle edge `s(u, v)` of a `G`-cycle list `L` are adjacent in `G`. -/
theorem IsCycleList.adj_of_hasCycleEdge (hL : IsCycleList G L) {u v : V}
    (he : HasCycleEdge L s(u, v)) : G.Adj u v := by
  rcases he with ⟨i, hi⟩; rw [Sym2.eq_iff] at hi
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hL.adj i
  · exact (hL.adj i).symm

/-- A `G`-cycle list remains a cycle list in any supergraph `H` with `G ≤ H`. -/
theorem IsCycleList.mono {H : SimpleGraph V} (hGH : G ≤ H) (hL : IsCycleList G L) :
    IsCycleList H L := ⟨hL.length_ge_three, hL.nodup, fun i ↦ hGH (hL.adj i)⟩

/-- A `G`-cycle list `L` forms a chain for `G.Adj`. -/
theorem IsCycleList.isChain_adj (hL : IsCycleList G L) : L.IsChain G.Adj :=
  List.isChain_iff_getElem.mpr fun _ hi ↦ hL.adj_consecutive hi

private lemma cycleEdge_injective {L : List V} (hlen : 3 ≤ L.length) (hnodup : L.Nodup) :
    Function.Injective fun i : Fin L.length ↦
      s(L.get i, L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by simpa using h1))
  · have hi1 : i.val = (j.val + 1) % L.length :=
      (List.Nodup.getElem_inj_iff hnodup).mp (by simpa using h1)
    have hi2 : (i.val + 1) % L.length = j.val :=
      (List.Nodup.getElem_inj_iff hnodup).mp (by simpa using h2)
    exfalso
    by_cases hj : j.val + 1 < L.length <;> by_cases hi : i.val + 1 < L.length
    · rw [Nat.mod_eq_of_lt hj] at hi1; rw [Nat.mod_eq_of_lt hi] at hi2; omega
    · rw [show i.val + 1 = L.length by omega, Nat.mod_self] at hi2
      rw [Nat.mod_eq_of_lt hj] at hi1; omega
    · rw [show j.val + 1 = L.length by omega, Nat.mod_self] at hi1
      rw [Nat.mod_eq_of_lt hi] at hi2; omega
    · rw [show i.val + 1 = L.length by omega, Nat.mod_self] at hi2
      rw [show j.val + 1 = L.length by omega, Nat.mod_self] at hi1; omega

/-- A `G`-cycle list `L` has exactly `L.length` distinct cycle edges. -/
theorem IsCycleList.card_cycleListEdges [DecidableEq V] (hL : IsCycleList G L) :
    (cycleListEdges L).card = L.length := by
  rw [cycleListEdges_def, Finset.card_image_of_injective _ (cycleEdge_injective hL.1 hL.2.1),
    Finset.card_fin]

/-! ### Conversion from `IsCycleList` to `Walk.IsHamiltonianCycle` and `IsHamiltonian` -/

/-- Explicit closed walk in `G` traced around the cycle list `L`, starting and ending at
`L.get ⟨0, hL.pos_length⟩`. -/
def IsCycleList.toCycleWalk (hL : IsCycleList G L) :
    G.Walk (L.get ⟨0, hL.pos_length⟩) (L.get ⟨0, hL.pos_length⟩) :=
  ((Walk.ofSupport L hL.ne_nil hL.isChain_adj).concat hL.adj_last_head).copy
    (List.head_eq_getElem_zero hL.ne_nil) (List.head_eq_getElem_zero hL.ne_nil)

@[simp]
theorem IsCycleList.length_toCycleWalk (hL : IsCycleList G L) :
    hL.toCycleWalk.length = L.length := by
  have hpos := hL.pos_length
  simp only [IsCycleList.toCycleWalk, Walk.length_copy, Walk.length_concat, Walk.length_ofSupport]
  omega

@[simp]
theorem IsCycleList.mem_support_toCycleWalk (hL : IsCycleList G L) {v : V} :
    v ∈ hL.toCycleWalk.support ↔ v ∈ L := by
  simp only [IsCycleList.toCycleWalk, Walk.support_copy, Walk.support_concat,
    Walk.support_ofSupport, List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ h.elim id (fun hv ↦ hv ▸ List.head_mem hL.ne_nil), Or.inl⟩

/-- The closed walk `hL.toCycleWalk` is a simple graph cycle. -/
theorem IsCycleList.isCycle_toCycleWalk (hL : IsCycleList G L) : hL.toCycleWalk.IsCycle := by
  rw [IsCycleList.toCycleWalk, Walk.isCycle_copy, Walk.isCycle_iff_isPath_dropLast_and_le_length]
  refine ⟨?_, ?_⟩
  · rw [Walk.dropLast_concat, Walk.isPath_copy, Walk.isPath_def, Walk.support_ofSupport]
    exact hL.nodup
  · have hlen := hL.length_ge_three
    simp only [Walk.length_concat, Walk.length_ofSupport]
    omega

/-- A spanning cycle list yields a Hamiltonian cycle walk on `G`. -/
theorem IsCycleList.isHamiltonianCycle_toCycleWalk [DecidableEq V] (hL : IsCycleList G L)
    (hcov : ∀ v : V, v ∈ L) : hL.toCycleWalk.IsHamiltonianCycle :=
  Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hL.isCycle_toCycleWalk, fun v ↦ hL.mem_support_toCycleWalk.mpr (hcov v)⟩

/-- A spanning cycle list witnesses that `G` is Hamiltonian. -/
theorem isHamiltonian_of_isCycleList [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (hcov : ∀ v : V, v ∈ L) : G.IsHamiltonian :=
  (hL.isHamiltonianCycle_toCycleWalk hcov).isHamiltonian

/-! ### Cyclic symmetries: rotation, reversal, and orientation -/

private lemma hasCycleEdge_rotate_imp (L : List V) (k : ℕ) (e : Sym2 V) :
    HasCycleEdge (L.rotate k) e → HasCycleEdge L e := by
  rintro ⟨i, hi⟩
  have hLpos : 0 < L.length := by simpa [List.length_rotate] using i.pos
  refine ⟨⟨(i.val + k) % L.length, Nat.mod_lt _ hLpos⟩, ?_⟩
  have h1 : (L.rotate k).get i = L.get ⟨(i.val + k) % L.length, Nat.mod_lt _ hLpos⟩ := by simp
  have h2 : (L.rotate k).get ⟨(i.val + 1) % (L.rotate k).length, Nat.mod_lt _ i.pos⟩ =
      L.get ⟨((i.val + k) % L.length + 1) % L.length, Nat.mod_lt _ hLpos⟩ := by
    simp only [List.get_eq_getElem, List.getElem_rotate, List.length_rotate]
    congr 1
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  rw [← h1, ← h2]
  exact hi

@[simp]
theorem hasCycleEdge_rotate (L : List V) (k : ℕ) (e : Sym2 V) :
    HasCycleEdge (L.rotate k) e ↔ HasCycleEdge L e := by
  refine ⟨hasCycleEdge_rotate_imp L k e, fun h ↦ ?_⟩
  by_cases hL : L = []
  · subst hL; simp at h
  · have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
    refine hasCycleEdge_rotate_imp (L.rotate k) (L.length - k % L.length) e ?_
    have hrot : (L.rotate k).rotate (L.length - k % L.length) = L := by
      have hkm : k % L.length < L.length := Nat.mod_lt k hLpos
      have hdiv : L.length * (k / L.length) + k % L.length = k := Nat.div_add_mod k L.length
      have hmul : L.length * (k / L.length + 1) = L.length * (k / L.length) + L.length :=
        Nat.mul_succ L.length (k / L.length)
      rw [List.rotate_rotate, show k + (L.length - k % L.length) = L.length * (k / L.length + 1)
        by omega, List.rotate_length_mul]
    rwa [hrot]

/-- Rotating a cycle list by `k` preserves `IsCycleList`. -/
theorem IsCycleList.rotate (hL : IsCycleList G L) (k : ℕ) : IsCycleList G (L.rotate k) := by
  refine ⟨by simpa using hL.length_ge_three, List.nodup_rotate.mpr hL.nodup, fun i ↦ ?_⟩
  have hlen : (L.rotate k).length = L.length := List.length_rotate L k
  have h1 : (L.rotate k).get i = L.get ⟨(i.val + k) % L.length, Nat.mod_lt _ hL.pos_length⟩ := by
    simp
  have h2 : (L.rotate k).get ⟨(i.val + 1) % (L.rotate k).length, Nat.mod_lt _ i.pos⟩ =
      L.get ⟨((i.val + k) % L.length + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩ := by
    simp only [List.get_eq_getElem, List.getElem_rotate, hlen]
    congr 1
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  rw [h1, h2]
  exact hL.adj ⟨(i.val + k) % L.length, Nat.mod_lt _ hL.pos_length⟩

private lemma reverse_pair_eq {L : List V} (i : Fin L.reverse.length) :
    have hpos : 0 < L.length := by simpa [List.length_reverse] using i.pos
    let j : Fin L.length := ⟨L.length - 1 - (i.val + 1) % L.length, by
      have hm := Nat.mod_lt (i.val + 1) hpos; omega⟩
    L.reverse.get i = L.get ⟨(j.val + 1) % L.length, Nat.mod_lt _ hpos⟩ ∧
    L.reverse.get ⟨(i.val + 1) % L.reverse.length, Nat.mod_lt _ i.pos⟩ = L.get j := by
  have hi_lt : i.val < L.length := by simpa [List.length_reverse] using i.isLt
  have hpos : 0 < L.length := by omega
  let m := (i.val + 1) % L.length
  have hm_lt : m < L.length := Nat.mod_lt _ hpos
  let jval := L.length - 1 - m
  have hmod : (jval + 1) % L.length = L.length - 1 - i.val := by
    by_cases hi1 : i.val + 1 < L.length
    · have hm_eq : m = i.val + 1 := Nat.mod_eq_of_lt hi1
      rw [show jval + 1 = L.length - 1 - i.val by dsimp [jval]; omega, Nat.mod_eq_of_lt (by omega)]
    · have hi_eq : i.val + 1 = L.length := by omega
      have hm_eq : m = 0 := by dsimp [m]; rw [hi_eq, Nat.mod_self]
      rw [show jval + 1 = L.length by dsimp [jval]; omega, Nat.mod_self]; omega
  refine ⟨?_, ?_⟩
  · simp only [List.get_eq_getElem, List.getElem_reverse]
    congr 1; exact hmod.symm
  · simp only [List.get_eq_getElem, List.length_reverse, List.getElem_reverse]

private lemma hasCycleEdge_reverse_imp (L : List V) (e : Sym2 V) :
    HasCycleEdge L.reverse e → HasCycleEdge L e := by
  rintro ⟨i, hi⟩
  have hpair := reverse_pair_eq i
  have hlen : 0 < L.length := by simpa [List.length_reverse] using i.pos
  refine ⟨⟨L.length - 1 - (i.val + 1) % L.length, by
    have hm := Nat.mod_lt (i.val + 1) hlen; omega⟩, ?_⟩
  rw [← hi, hpair.1, hpair.2, Sym2.eq_swap]

@[simp]
theorem hasCycleEdge_reverse (L : List V) (e : Sym2 V) :
    HasCycleEdge L.reverse e ↔ HasCycleEdge L e :=
  ⟨hasCycleEdge_reverse_imp L e, fun h ↦ hasCycleEdge_reverse_imp L.reverse e (by simpa using h)⟩

/-- Reversing a cycle list preserves `IsCycleList`. -/
theorem IsCycleList.reverse (hL : IsCycleList G L) : IsCycleList G L.reverse := by
  refine ⟨by simpa using hL.length_ge_three, List.nodup_reverse.mpr hL.nodup, fun i ↦ ?_⟩
  have hpair := reverse_pair_eq i
  rw [hpair.1, hpair.2]
  exact (hL.adj _).symm

/-- Given any cycle edge `s(u, v)` of `L`, `L` can be reoriented (by rotation and, if needed,
reversal) so that `v` is the head and `u` is the last element. -/
theorem IsCycleList.exists_orient_head_last (hL : IsCycleList G L) {u v : V}
    (he : HasCycleEdge L s(u, v)) :
    ∃ L' : List V, IsCycleList G L' ∧ (∀ w : V, w ∈ L' ↔ w ∈ L) ∧
      (∀ e : Sym2 V, HasCycleEdge L' e ↔ HasCycleEdge L e) ∧
      L'.head? = some v ∧ L'.getLast? = some u := by
  have orient_forward : ∀ {M : List V} (hM : IsCycleList G M) {i : Fin M.length},
      M.get i = u → M.get ⟨(i.val + 1) % M.length, Nat.mod_lt _ i.pos⟩ = v →
      ∃ L' : List V, IsCycleList G L' ∧ (∀ w : V, w ∈ L' ↔ w ∈ M) ∧
        (∀ e : Sym2 V, HasCycleEdge L' e ↔ HasCycleEdge M e) ∧
        L'.head? = some v ∧ L'.getLast? = some u := by
    intro M hM i hiu hiv
    let k := (i.val + 1) % M.length
    have hk : k < M.length := Nat.mod_lt _ i.pos
    refine ⟨M.rotate k, hM.rotate k, fun _ ↦ List.mem_rotate, fun e ↦ hasCycleEdge_rotate M k e,
      ?_, ?_⟩
    · rw [List.head?_rotate hk, List.getElem?_eq_getElem hk, ← hiv]; rfl
    · have hne : M.rotate k ≠ [] := (hM.rotate k).ne_nil
      have hidx : (M.length - 1 + k) % M.length = i.val := by
        dsimp [k]
        rw [Nat.add_mod_mod, show M.length - 1 + (i.val + 1) = M.length + i.val by
          have := hM.pos_length; omega, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      simp only [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, List.length_rotate,
        List.getElem_rotate, hidx]
      simpa using congrArg some hiu
  rcases he with ⟨i, hi⟩
  rw [Sym2.eq_iff] at hi
  rcases hi with ⟨hiu, hiv⟩ | ⟨hiv, hiu⟩
  · exact orient_forward hL hiu hiv
  · have hpos := hL.pos_length
    let m := (i.val + 1) % L.length
    have hm : m < L.length := Nat.mod_lt _ hpos
    let j : Fin L.reverse.length := ⟨L.length - 1 - m, by rw [List.length_reverse]; omega⟩
    have hj_fst : L.reverse.get j = u := by
      simp only [j, List.get_eq_getElem, List.getElem_reverse]
      simpa [show L.length - 1 - (L.length - 1 - m) = m by omega] using hiu
    have hj_snd : L.reverse.get ⟨(j.val + 1) % L.reverse.length, Nat.mod_lt _ j.pos⟩ = v := by
      have hmod : (j.val + 1) % L.reverse.length = L.length - 1 - i.val := by
        simp only [List.length_reverse]
        by_cases hi1 : i.val + 1 < L.length
        · have hm_eq : m = i.val + 1 := Nat.mod_eq_of_lt hi1
          rw [show j.val + 1 = L.length - 1 - i.val by dsimp [j]; omega,
            Nat.mod_eq_of_lt (by omega)]
        · have hm_eq : m = 0 := by dsimp [m]; rw [show i.val + 1 = L.length by omega, Nat.mod_self]
          rw [show j.val + 1 = L.length by dsimp [j]; omega, Nat.mod_self]; omega
      simp only [List.get_eq_getElem, List.getElem_reverse, hmod]
      simpa [show L.length - 1 - (L.length - 1 - i.val) = i.val by omega] using hiv
    obtain ⟨L', hL', hmem, hedge, hhead, hlast⟩ := orient_forward hL.reverse hj_fst hj_snd
    exact ⟨L', hL', fun w ↦ (hmem w).trans List.mem_reverse,
      fun e ↦ (hedge e).trans (hasCycleEdge_reverse L e), hhead, hlast⟩

/-! ### Cycle surgery: path splicing and two-cycle merging -/

private lemma isCycleList_append {A B : List V} (hAne : A ≠ []) (hBne : B ≠ [])
    (hlen : 3 ≤ A.length + B.length) (hAnodup : A.Nodup) (hBnodup : B.Nodup)
    (hdisj : ∀ w ∈ A, w ∉ B)
    (hAadj : ∀ i : Fin (A.length - 1),
      G.Adj (A.get ⟨i.val, by omega⟩) (A.get ⟨i.val + 1, by omega⟩))
    (hBadj : ∀ j : Fin (B.length - 1),
      G.Adj (B.get ⟨j.val, by omega⟩) (B.get ⟨j.val + 1, by omega⟩))
    (hAB : G.Adj (A.getLast hAne) (B.head hBne))
    (hBA : G.Adj (B.getLast hBne) (A.head hAne)) :
    IsCycleList G (A ++ B) := by
  have ha : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hb : 0 < B.length := List.length_pos_of_ne_nil hBne
  refine ⟨by rw [List.length_append]; exact hlen,
    List.nodup_append.mpr ⟨hAnodup, hBnodup, fun a ha' b hb' heq ↦ hdisj a ha' (heq ▸ hb')⟩,
    fun i ↦ ?_⟩
  have hi : i.val < A.length + B.length := by simpa [List.length_append] using i.isLt
  by_cases h1 : i.val + 1 < A.length
  · have hmod : (i.val + 1) % (A.length + B.length) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [List.get_eq_getElem, List.length_append, hmod,
      List.getElem_append_left (show i.val < A.length by omega),
      List.getElem_append_left h1] using hAadj ⟨i.val, by omega⟩
  · by_cases h2 : i.val + 1 = A.length
    · have hmod : (i.val + 1) % (A.length + B.length) = A.length :=
        (Nat.mod_eq_of_lt (by omega)).trans h2
      have hfst : (A ++ B).get i = A.getLast hAne := by
        simp only [List.get_eq_getElem, List.getElem_append_left (show i.val < A.length by omega),
          List.getLast_eq_getElem]; congr 1; omega
      have hsnd : (A ++ B).get ⟨(i.val + 1) % (A ++ B).length, Nat.mod_lt _ i.pos⟩ =
          B.head hBne := by
        simp [List.get_eq_getElem, List.length_append, hmod, List.head_eq_getElem_zero]
      rw [hfst, hsnd]; exact hAB
    · by_cases h3 : i.val + 1 < A.length + B.length
      · have hmod : (i.val + 1) % (A.length + B.length) = i.val + 1 := Nat.mod_eq_of_lt h3
        have hfst : (A ++ B).get i = B[i.val - A.length]'(by omega) := by
          simp only [List.get_eq_getElem, List.getElem_append_right (by omega : A.length ≤ i.val)]
        have hsnd : (A ++ B).get ⟨(i.val + 1) % (A ++ B).length, Nat.mod_lt _ i.pos⟩ =
            B[i.val - A.length + 1]'(by omega) := by
          simp only [List.get_eq_getElem, List.length_append, hmod,
            List.getElem_append_right (by omega : A.length ≤ i.val + 1)]; congr 1; omega
        rw [hfst, hsnd]; simpa using hBadj ⟨i.val - A.length, by omega⟩
      · have hmod : (i.val + 1) % (A.length + B.length) = 0 := by
          rw [show i.val + 1 = A.length + B.length by omega, Nat.mod_self]
        have hfst : (A ++ B).get i = B.getLast hBne := by
          simp only [List.get_eq_getElem, List.getElem_append_right (by omega : A.length ≤ i.val),
            List.getLast_eq_getElem]; congr 1; omega
        have hsnd : (A ++ B).get ⟨(i.val + 1) % (A ++ B).length, Nat.mod_lt _ i.pos⟩ =
            A.head hAne := by
          simp [List.get_eq_getElem, List.length_append, hmod, List.head_eq_getElem_zero,
            List.getElem_append_left ha]
        rw [hfst, hsnd]; exact hBA

private lemma hasCycleEdge_append_left_of_ne {A B : List V} (hAne : A ≠ []) (hBne : B ≠ [])
    {e : Sym2 V} (he : HasCycleEdge A e) (hne : e ≠ s(A.getLast hAne, A.head hAne)) :
    HasCycleEdge (A ++ B) e := by
  have ha : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hb : 0 < B.length := List.length_pos_of_ne_nil hBne
  rcases he with ⟨i, hi⟩
  have hlt : i.val + 1 < A.length := by
    by_contra hge
    have hmod : (i.val + 1) % A.length = 0 := by
      rw [show i.val + 1 = A.length by omega, Nat.mod_self]
    apply hne; rw [← hi]
    simp only [List.get_eq_getElem, hmod, List.getLast_eq_getElem, List.head_eq_getElem_zero]
    congr 2; omega
  refine ⟨⟨i.val, by rw [List.length_append]; omega⟩, ?_⟩
  have hmodA : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt hlt
  have hmodAB : (i.val + 1) % (A.length + B.length) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  have h1 : (A ++ B).get ⟨i.val, by rw [List.length_append]; omega⟩ = A.get i := by
    simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
  have h2 : (A ++ B).get ⟨(i.val + 1) % (A ++ B).length, Nat.mod_lt _ (by
      rw [List.length_append]; omega)⟩ = A.get ⟨(i.val + 1) % A.length, Nat.mod_lt _ i.pos⟩ := by
    simp only [List.get_eq_getElem, List.length_append, hmodA, hmodAB]
    exact List.getElem_append_left hlt
  rw [h1, h2, hi]

private lemma hasCycleEdge_append_right_internal {A B : List V} (hAne : A ≠ [])
    (j : Fin (B.length - 1)) :
    HasCycleEdge (A ++ B) s(B.get ⟨j.val, by omega⟩, B.get ⟨j.val + 1, by omega⟩) := by
  have ha : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hj := j.isLt
  refine ⟨⟨A.length + j.val, by rw [List.length_append]; omega⟩, ?_⟩
  have hmodAB : (A.length + j.val + 1) % (A.length + B.length) = A.length + (j.val + 1) :=
    Nat.mod_eq_of_lt (by omega)
  have h1 : (A ++ B).get ⟨A.length + j.val, by rw [List.length_append]; omega⟩ =
      B.get ⟨j.val, by omega⟩ := by
    simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right A.length j.val)]
  have h2 : (A ++ B).get ⟨(A.length + j.val + 1) % (A ++ B).length, Nat.mod_lt _ (by
      rw [List.length_append]; omega)⟩ = B.get ⟨j.val + 1, by omega⟩ := by
    simp [List.get_eq_getElem, List.length_append, hmodAB]
  rw [h1, h2]

private lemma hasCycleEdge_append_right_of_ne {A B : List V} (hAne : A ≠ []) (hBne : B ≠ [])
    {e : Sym2 V} (he : HasCycleEdge B e) (hne : e ≠ s(B.getLast hBne, B.head hBne)) :
    HasCycleEdge (A ++ B) e := by
  have hb : 0 < B.length := List.length_pos_of_ne_nil hBne
  rcases he with ⟨j, hj⟩
  have hlt : j.val + 1 < B.length := by
    by_contra hge
    have hmod : (j.val + 1) % B.length = 0 := by
      rw [show j.val + 1 = B.length by omega, Nat.mod_self]
    apply hne; rw [← hj]
    simp only [List.get_eq_getElem, hmod, List.getLast_eq_getElem, List.head_eq_getElem_zero]
    congr 2; omega
  rw [← hj]
  have he_int := hasCycleEdge_append_right_internal (B := B) hAne ⟨j.val, by omega⟩
  simpa [Nat.mod_eq_of_lt hlt] using he_int

/-- Splices a nonempty vertex-disjoint `G`-path `P` into a cycle edge `s(x, y)` of `L`,
producing a new cycle list covering `L ∪ P`, preserving all cycle edges of `L` other than
`s(x, y)`, and containing all internal edges of `P`. -/
theorem IsCycleList.splicePath (hL : IsCycleList G L) {x y : V} (he : HasCycleEdge L s(x, y))
    (P : List V) (hP_ne : P ≠ []) (hP_nodup : P.Nodup) (hP_disj : ∀ w ∈ P, w ∉ L)
    (hP_adj : ∀ i : Fin (P.length - 1),
      G.Adj (P.get ⟨i.val, by omega⟩) (P.get ⟨i.val + 1, by omega⟩))
    (hxP : G.Adj x (P.head hP_ne)) (hPy : G.Adj (P.getLast hP_ne) y) :
    ∃ L_new : List V, IsCycleList G L_new ∧ (∀ w : V, w ∈ L_new ↔ w ∈ L ∨ w ∈ P) ∧
      (∀ e : Sym2 V, e ≠ s(x, y) → HasCycleEdge L e → HasCycleEdge L_new e) ∧
      (∀ i : Fin (P.length - 1),
        HasCycleEdge L_new s(P.get ⟨i.val, by omega⟩, P.get ⟨i.val + 1, by omega⟩)) := by
  obtain ⟨L', hL', hmem', hedge', hhead', hlast'⟩ := hL.exists_orient_head_last he
  have hhead_eq : L'.head hL'.ne_nil = y :=
    Option.some.inj ((List.head?_eq_some_head hL'.ne_nil).symm.trans hhead')
  have hlast_eq : L'.getLast hL'.ne_nil = x :=
    Option.some.inj ((List.getLast?_eq_some_getLast hL'.ne_nil).symm.trans hlast')
  refine ⟨L' ++ P, ?_, fun w ↦ by rw [List.mem_append, hmem'], ?_,
    fun i ↦ hasCycleEdge_append_right_internal hL'.ne_nil i⟩
  · refine isCycleList_append hL'.ne_nil hP_ne (by have := hL'.length_ge_three; omega)
      hL'.nodup hP_nodup (fun w hwL hwP ↦ hP_disj w hwP ((hmem' w).mp hwL))
      (fun i ↦ hL'.adj_consecutive (by omega)) hP_adj (hlast_eq ▸ hxP) (hhead_eq ▸ hPy)
  · intro e hne heL
    exact hasCycleEdge_append_left_of_ne hL'.ne_nil hP_ne ((hedge' e).mpr heL)
      (by rwa [hlast_eq, hhead_eq])

/-- Merges two vertex-disjoint cycle lists `L₁` and `L₂` along cycle edges `s(u, v)` and
`s(x, y)` connected by `G`-edges `u ~ x` and `v ~ y`, preserving all other cycle edges of
`L₁` and `L₂`. -/
theorem IsCycleList.mergeCycles {L₁ L₂ : List V} (hL₁ : IsCycleList G L₁)
    (hL₂ : IsCycleList G L₂) (hdisj : ∀ w : V, w ∈ L₁ → w ∉ L₂) {u v x y : V}
    (he₁ : HasCycleEdge L₁ s(u, v)) (he₂ : HasCycleEdge L₂ s(x, y))
    (hux : G.Adj u x) (hvy : G.Adj v y) :
    ∃ L_new : List V, IsCycleList G L_new ∧ (∀ w : V, w ∈ L_new ↔ w ∈ L₁ ∨ w ∈ L₂) ∧
      (∀ e : Sym2 V, e ≠ s(u, v) → HasCycleEdge L₁ e → HasCycleEdge L_new e) ∧
      (∀ e : Sym2 V, e ≠ s(x, y) → HasCycleEdge L₂ e → HasCycleEdge L_new e) := by
  obtain ⟨L₁', hL₁', hmem₁', hedge₁', hhead₁', hlast₁'⟩ := hL₁.exists_orient_head_last he₁
  obtain ⟨L₂', hL₂', hmem₂', hedge₂', hhead₂', hlast₂'⟩ :=
    hL₂.exists_orient_head_last (u := y) (v := x) (by simpa [Sym2.eq_swap] using he₂)
  have hhead₁_eq : L₁'.head hL₁'.ne_nil = v :=
    Option.some.inj ((List.head?_eq_some_head hL₁'.ne_nil).symm.trans hhead₁')
  have hlast₁_eq : L₁'.getLast hL₁'.ne_nil = u :=
    Option.some.inj ((List.getLast?_eq_some_getLast hL₁'.ne_nil).symm.trans hlast₁')
  have hhead₂_eq : L₂'.head hL₂'.ne_nil = x :=
    Option.some.inj ((List.head?_eq_some_head hL₂'.ne_nil).symm.trans hhead₂')
  have hlast₂_eq : L₂'.getLast hL₂'.ne_nil = y :=
    Option.some.inj ((List.getLast?_eq_some_getLast hL₂'.ne_nil).symm.trans hlast₂')
  refine ⟨L₁' ++ L₂', ?_, fun w ↦ by rw [List.mem_append, hmem₁', hmem₂'], ?_, ?_⟩
  · refine isCycleList_append hL₁'.ne_nil hL₂'.ne_nil
      (by have := hL₁'.length_ge_three; have := hL₂'.length_ge_three; omega)
      hL₁'.nodup hL₂'.nodup
      (fun w hw₁ hw₂ ↦ hdisj w ((hmem₁' w).mp hw₁) ((hmem₂' w).mp hw₂))
      (fun i ↦ hL₁'.adj_consecutive (by omega)) (fun j ↦ hL₂'.adj_consecutive (by omega))
      (hlast₁_eq ▸ hhead₂_eq ▸ hux) (hlast₂_eq ▸ hhead₁_eq ▸ hvy.symm)
  · intro e hne heL₁
    exact hasCycleEdge_append_left_of_ne hL₁'.ne_nil hL₂'.ne_nil ((hedge₁' e).mpr heL₁)
      (by rwa [hlast₁_eq, hhead₁_eq])
  · intro e hne heL₂
    exact hasCycleEdge_append_right_of_ne hL₁'.ne_nil hL₂'.ne_nil ((hedge₂' e).mpr heL₂)
      (by rw [hlast₂_eq, hhead₂_eq, Sym2.eq_swap]; exact hne)

end CycleList

/-! ### Component cycle via spanning-tree leaf peeling -/

section ComponentCycle

private noncomputable def bucketPath {V : Type*} [DecidableEq V] (B : Finset V)
    (p : Option (V × V)) : List V :=
  match p with
  | none => B.toList
  | some (a, b) => a :: b :: (B \ {a, b}).toList

private lemma bucketPath_nodup {V : Type*} [DecidableEq V] {B : Finset V} {p : Option (V × V)}
    (hp : ∀ a b, p = some (a, b) → a ∈ B ∧ b ∈ B ∧ a ≠ b) : (bucketPath B p).Nodup := by
  cases p with
  | none => exact Finset.nodup_toList B
  | some ab =>
    obtain ⟨_, _, hab⟩ := hp ab.1 ab.2 rfl
    simp [bucketPath, hab, Finset.nodup_toList]

private lemma mem_bucketPath {V : Type*} [DecidableEq V] {B : Finset V} {p : Option (V × V)}
    (hp : ∀ a b, p = some (a, b) → a ∈ B ∧ b ∈ B ∧ a ≠ b) (v : V) :
    v ∈ bucketPath B p ↔ v ∈ B := by
  cases p with
  | none => simp [bucketPath]
  | some ab =>
    obtain ⟨ha, hb, _⟩ := hp ab.1 ab.2 rfl
    simp only [bucketPath, List.mem_cons, Finset.mem_toList, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]; grind

private lemma bucketPath_length {V : Type*} [DecidableEq V] {B : Finset V} {p : Option (V × V)}
    (hp : ∀ a b, p = some (a, b) → a ∈ B ∧ b ∈ B ∧ a ≠ b) : (bucketPath B p).length = B.card := by
  rw [← List.toFinset_card_of_nodup (bucketPath_nodup hp)]
  congr 1; ext v; simp [mem_bucketPath hp v]

private lemma bucketPath_presc_head {V : Type*} [DecidableEq V] {B : Finset V}
    {p : Option (V × V)} {a b : V} (hp : p = some (a, b)) (hlen : 3 ≤ (bucketPath B p).length) :
    (bucketPath B p).get ⟨0, by omega⟩ = a ∧ (bucketPath B p).get ⟨1, by omega⟩ = b := by
  subst hp; simp [bucketPath]

private lemma internalEdge_injective {V : Type*} {P : List V} (hnodup : P.Nodup) :
    Function.Injective fun i : Fin (P.length - 1) ↦
      s(P.get ⟨i.val, by omega⟩, P.get ⟨i.val + 1, by omega⟩) := by
  intro i j hij; rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by simpa using h1))
  · have hi1 := (List.Nodup.getElem_inj_iff hnodup).mp (by simpa using h1)
    have hi2 := (List.Nodup.getElem_inj_iff hnodup).mp (by simpa using h2)
    omega

private def freeEdgesIn {C V : Type*} [DecidableEq V] (B : C → Finset V)
    (presc : C → Option (V × V)) (L : List V) (c : C) : Finset (Sym2 V) :=
  let base := (cycleListEdges L).filter (· ∈ (B c).sym2)
  match presc c with
  | none => base
  | some (a, b) => base \ {s(a, b)}

private lemma mem_freeEdgesIn {C V : Type*} [DecidableEq V] {B : C → Finset V}
    {presc : C → Option (V × V)} {L : List V} {c : C} {e : Sym2 V} :
    e ∈ freeEdgesIn B presc L c ↔
      HasCycleEdge L e ∧ (∀ v ∈ e, v ∈ B c) ∧ ∀ a b, presc c = some (a, b) → e ≠ s(a, b) := by
  cases hpc : presc c with
  | none => simp [freeEdgesIn, hpc, Finset.mem_sym2_iff]
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [freeEdgesIn, hpc, Finset.mem_sdiff, Finset.mem_filter, mem_cycleListEdges,
      Finset.mem_sym2_iff, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun a' b' ⟨ha, hb⟩ ↦ ha ▸ hb ▸ h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3 a b ⟨rfl, rfl⟩⟩⟩

private lemma card_sdiff_presc_le_freeEdgesIn {C V : Type*} [DecidableEq V]
    {B : C → Finset V} {presc : C → Option (V × V)} {L : List V} {c : C}
    {S : Finset (Sym2 V)} (hS : S ⊆ (cycleListEdges L).filter (· ∈ (B c).sym2)) :
    S.card - 1 ≤ (freeEdgesIn B presc L c).card := by
  cases hpc : presc c with
  | none =>
    exact (Nat.sub_le S.card 1).trans (Finset.card_le_card (by simpa [freeEdgesIn, hpc] using hS))
  | some ab =>
    have hsub : S \ {s(ab.1, ab.2)} ⊆ freeEdgesIn B presc L c := by
      simpa [freeEdgesIn, hpc] using
        Finset.sdiff_subset_sdiff hS (Finset.Subset.refl {s(ab.1, ab.2)})
    have := Finset.card_le_card_sdiff_add_card (s := S) (t := {s(ab.1, ab.2)})
    rw [Finset.card_singleton] at this
    exact (by omega : S.card - 1 ≤ (S \ {s(ab.1, ab.2)}).card).trans (Finset.card_le_card hsub)

private lemma card_compl_singleton_subtype {C : Type*} [Fintype C] [DecidableEq C] (ℓ : C) :
    Fintype.card ↥({ℓ}ᶜ : Set C) = Fintype.card C - 1 := by
  rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
    Finset.card_singleton]

private lemma degree_induce_compl_singleton_eq_of_degree_one {C : Type*} [Fintype C] [DecidableEq C]
    {T : SimpleGraph C} [DecidableRel T.Adj] {ℓ p : C}
    (hp_uniq : ∀ q : C, T.Adj ℓ q → q = p) (hp_adj : T.Adj ℓ p) (c : ↥({ℓ}ᶜ : Set C)) :
    (T.induce ({ℓ}ᶜ : Set C)).degree c = if c.1 = p then T.degree c.1 - 1 else T.degree c.1 := by
  have hmap := map_neighborFinset_induce (G := T) (s := ({ℓ}ᶜ : Set C)) c
  have hcard : (T.induce ({ℓ}ᶜ : Set C)).degree c =
      (T.neighborFinset c.1 ∩ ({ℓ}ᶜ : Set C).toFinset).card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map (.subtype (· ∈ ({ℓ}ᶜ : Set C))), hmap]
  have hinter :
      T.neighborFinset c.1 ∩ ({ℓ}ᶜ : Set C).toFinset = (T.neighborFinset c.1).erase ℓ := by
    ext x; simp [Finset.mem_erase, and_comm]
  rw [hcard, hinter]
  split_ifs with hcp
  · subst hcp; rw [Finset.card_erase_of_mem (by simp [hp_adj.symm]), card_neighborFinset_eq_degree]
  · have hnot : ℓ ∉ T.neighborFinset c.1 := by
      simp only [mem_neighborFinset]; exact fun hadj ↦ hcp (hp_uniq c.1 hadj.symm)
    rw [Finset.erase_eq_of_notMem hnot, card_neighborFinset_eq_degree]

private lemma exists_bucket_path_with_presc {V : Type*} {G : SimpleGraph V}
    (B : Finset V) (hclique : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    (p : Option (V × V)) (hp : ∀ a b, p = some (a, b) → a ∈ B ∧ b ∈ B ∧ a ≠ b)
    (hcard3 : 3 ≤ B.card) :
    ∃ P : List V, IsCycleList G P ∧ P.length = B.card ∧ (∀ v : V, v ∈ P ↔ v ∈ B) ∧
      (∀ a b, p = some (a, b) → ∀ (h0 : 0 < P.length) (h1 : 1 < P.length),
        P.get ⟨0, h0⟩ = a ∧ P.get ⟨1, h1⟩ = b) := by
  classical
  let P := bucketPath B p
  have hnodup : P.Nodup := bucketPath_nodup hp
  have hlen : P.length = B.card := bucketPath_length hp
  have hP : IsCycleList G P := by
    refine ⟨by rw [hlen]; exact hcard3, hnodup, fun i ↦ ?_⟩
    have hi1 : (i.val + 1) % P.length ≠ i.val := by
      have := i.isLt
      by_cases h : i.val + 1 < P.length
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show i.val + 1 = P.length by omega, Nat.mod_self]; omega
    exact hclique _ ((mem_bucketPath hp _).mp (List.get_mem P i))
      _ ((mem_bucketPath hp _).mp (List.get_mem P _)) fun heq ↦
        hi1 ((List.Nodup.getElem_inj_iff hnodup).mp (by simpa using heq)).symm
  refine ⟨P, hP, hlen, mem_bucketPath hp, fun a b hpc _ _ ↦ ?_⟩
  exact bucketPath_presc_head hpc (by rw [hlen]; exact hcard3)

private lemma freeEdgesIn_after_leaf_splice {C V : Type*} [Fintype C] [DecidableEq C]
    [DecidableEq V] {T : SimpleGraph C} [DecidableRel T.Adj] {ℓ p : C}
    (hdeg_ℓ : T.degree ℓ = 1) (hadj_ℓp : T.Adj ℓ p)
    {B : C → Finset V} (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (B c₁) (B c₂))
    {presc : C → Option (V × V)} {L' L_new P : List V} {w₁ w₂ : V} (hw₁ : w₁ ∈ B p)
    (hP_nodup : P.Nodup) (hP_len : P.length = (B ℓ).card) (hP_mem : ∀ v, v ∈ P ↔ v ∈ B ℓ)
    (hedge_old : ∀ e : Sym2 V, e ≠ s(w₁, w₂) → HasCycleEdge L' e → HasCycleEdge L_new e)
    (hedge_P : ∀ i : Fin (P.length - 1),
      HasCycleEdge L_new s(P.get ⟨i.val, by omega⟩, P.get ⟨i.val + 1, by omega⟩))
    (hdeg_T' : ∀ c' : ↥({ℓ}ᶜ : Set C), (T.induce ({ℓ}ᶜ : Set C)).degree c' =
      if c'.1 = p then T.degree c'.1 - 1 else T.degree c'.1)
    (hL'_free : ∀ c' : ↥({ℓ}ᶜ : Set C),
      (B c'.1).card - 1 - (T.induce ({ℓ}ᶜ : Set C)).degree c' ≤
        (freeEdgesIn (fun x : ↥({ℓ}ᶜ : Set C) ↦ B x.1) (fun x ↦ presc x.1) L' c').card)
    (c : C) : (B c).card - 1 - T.degree c ≤ (freeEdgesIn B presc L_new c).card := by
  by_cases hcl : c = ℓ
  · subst c
    let f : Fin (P.length - 1) → Sym2 V := fun i ↦
      s(P.get ⟨i.val, by omega⟩, P.get ⟨i.val + 1, by omega⟩)
    let S_ℓ := Finset.univ.image f
    have hsub : S_ℓ ⊆ (cycleListEdges L_new).filter (· ∈ (B ℓ).sym2) := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [Finset.mem_filter, mem_cycleListEdges, Finset.mem_sym2_iff]
      refine ⟨hedge_P i, fun v hv ↦ ?_⟩; simp only [f, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact (hP_mem _).mp (List.get_mem P _)
    have hcard_S : S_ℓ.card = (B ℓ).card - 1 := by
      rw [Finset.card_image_of_injective _ (internalEdge_injective hP_nodup),
        Finset.card_fin, hP_len]
    rw [hdeg_ℓ, ← hcard_S]; exact card_sdiff_presc_le_freeEdgesIn hsub
  · let C' := ↥({ℓ}ᶜ : Set C)
    let c' : C' := ⟨c, hcl⟩
    let F' := freeEdgesIn (fun x : C' ↦ B x.1) (fun x ↦ presc x.1) L' c'
    have hsub : F' \ {s(w₁, w₂)} ⊆ freeEdgesIn B presc L_new c := by
      intro e he; rw [Finset.mem_sdiff, Finset.mem_singleton] at he
      have he1 := he.1; rw [mem_freeEdgesIn] at he1 ⊢
      exact ⟨hedge_old e he.2 he1.1, he1.2.1, he1.2.2⟩
    have hc'_card := hL'_free c'; have hc'_deg := hdeg_T' c'
    change (B c).card - 1 - (T.induce ({ℓ}ᶜ : Set C)).degree c' ≤ F'.card at hc'_card
    rw [hc'_deg] at hc'_card
    by_cases hcp : c = p
    · subst c; dsimp only [c'] at hc'_card; simp only [↓reduceIte] at hc'_card
      have hcard_sdiff : F'.card - 1 ≤ (F' \ {s(w₁, w₂)}).card := by
        have := Finset.card_le_card_sdiff_add_card (s := F') (t := {s(w₁, w₂)})
        rw [Finset.card_singleton] at this; omega
      have hdeg_pos : 1 ≤ T.degree p := hadj_ℓp.symm.degree_pos_left
      exact (by omega : (B p).card - 1 - T.degree p ≤ F'.card - 1).trans
        (hcard_sdiff.trans (Finset.card_le_card hsub))
    · have hc'_val : c'.1 = c := rfl; simp only [hc'_val, hcp, ↓reduceIte] at hc'_card
      have hnot_mem : s(w₁, w₂) ∉ F' := by
        intro hmem; rw [mem_freeEdgesIn] at hmem
        exact Finset.disjoint_left.mp (hdisj hcp)
          (hmem.2.1 w₁ (Sym2.mem_mk_left w₁ w₂)) hw₁
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot_mem] at hsub
      exact hc'_card.trans (Finset.card_le_card hsub)

private lemma exists_component_cycleList_aux (n : ℕ) :
    ∀ (C V : Type*) [Fintype C] [DecidableEq V], Fintype.card C = n →
      ∀ (T : SimpleGraph C) [DecidableRel T.Adj], T.IsTree → ∀ (G : SimpleGraph V)
      (B : C → Finset V), (Pairwise fun c₁ c₂ ↦ Disjoint (B c₁) (B c₂)) →
      (∀ c₁ c₂ : C, (c₁ = c₂ ∨ T.Adj c₁ c₂) →
        ∀ u ∈ B c₁, ∀ v ∈ B c₂, u ≠ v → G.Adj u v) →
      ∀ (presc : C → Option (V × V)),
      (∀ c a b, presc c = some (a, b) → a ∈ B c ∧ b ∈ B c ∧ a ≠ b) →
      (∀ c : C, 3 ≤ (B c).card) → (∀ c : C, T.degree c + 2 ≤ (B c).card) →
    ∃ L : List V, IsCycleList G L ∧ (∀ v : V, v ∈ L ↔ ∃ c : C, v ∈ B c) ∧
      (∀ c a b, presc c = some (a, b) → HasCycleEdge L s(a, b)) ∧
      (∀ c : C, (B c).card - 1 - T.degree c ≤ (freeEdgesIn B presc L c).card) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro C V _ _ hn T _ hT G B hdisj hclique presc hpresc hcard3 hdeg
  rcases n with _ | _ | m
  · exfalso; have := @Fintype.card_pos C _ hT.connected.nonempty; omega
  · have hsub : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let c₀ : C := hT.connected.nonempty.some
    obtain ⟨L, hL, hlen, hL_mem, hL_presc⟩ := exists_bucket_path_with_presc
      (B c₀) (hclique c₀ c₀ (Or.inl rfl)) (presc c₀) (hpresc c₀) (hcard3 c₀)
    refine ⟨L, hL, fun v ↦ ⟨fun hv ↦ ⟨c₀, (hL_mem v).mp hv⟩,
      fun ⟨c, hc⟩ ↦ (hL_mem v).mpr (Subsingleton.elim c c₀ ▸ hc)⟩, ?_, ?_⟩
    · intro c a b hpc; rw [Subsingleton.elim c c₀] at hpc
      have hlen3 := hL.length_ge_three
      obtain ⟨ha0, hb1⟩ := hL_presc a b hpc (by omega) (by omega)
      refine ⟨⟨0, by omega⟩, ?_⟩
      simpa [Nat.mod_eq_of_lt (by omega : 1 < L.length)] using congrArg₂ (s(·, ·)) ha0 hb1
    · intro c; rw [Subsingleton.elim c c₀, degree_eq_zero_of_subsingleton c₀, Nat.sub_zero]
      have hsub_S : cycleListEdges L ⊆ (cycleListEdges L).filter (· ∈ (B c₀).sym2) := fun e he ↦
        Finset.mem_filter.mpr ⟨he, Finset.mem_sym2_iff.mpr fun v hv ↦
          (hL_mem v).mp ((mem_cycleListEdges L e).mp he |>.mem_of_mem hv)⟩
      rw [← show (cycleListEdges L).card = (B c₀).card by rw [hL.card_cycleListEdges, hlen]]
      exact card_sdiff_presc_le_freeEdgesIn hsub_S
  · have decC : DecidableEq C := Classical.decEq C
    have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ, hdeg_ℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hadj_ℓp, hp_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_ℓ
    have hp_ne : p ≠ ℓ := hadj_ℓp.ne.symm
    let C' := ↥({ℓ}ᶜ : Set C)
    let T' := T.induce ({ℓ}ᶜ : Set C)
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_ℓ, hT.isAcyclic.induce _⟩
    have hn' : Fintype.card C' = m + 1 := by rw [card_compl_singleton_subtype ℓ, hn]; omega
    have hdeg_T' : ∀ c' : C',
        T'.degree c' = if c'.1 = p then T.degree c'.1 - 1 else T.degree c'.1 :=
      degree_induce_compl_singleton_eq_of_degree_one hp_uniq hadj_ℓp
    have hdeg' : ∀ c' : C', T'.degree c' + 2 ≤ (B c'.1).card := fun c' ↦ by
      rw [hdeg_T' c']; have := hdeg c'.1; split_ifs <;> omega
    obtain ⟨L', hL', hL'_mem, hL'_presc, hL'_free⟩ :=
      ih (m + 1) (by omega) C' V hn' T' hT' G (fun c' ↦ B c'.1)
        (fun _ _ hne ↦ hdisj (Subtype.coe_injective.ne hne))
        (fun c₁ c₂ hrel u hu v hv huv ↦
          hclique c₁.1 c₂.1 (hrel.imp (congrArg Subtype.val) id) u hu v hv huv)
        (fun c' ↦ presc c'.1) (fun c' ↦ hpresc c'.1) (fun c' ↦ hcard3 c'.1) hdeg'
    let p' : C' := ⟨p, hp_ne⟩
    have hp'_free : 1 ≤ (freeEdgesIn (fun c' : C' ↦ B c'.1) (fun c' ↦ presc c'.1) L' p').card := by
      have hbp := hL'_free p'; have hdp := hdeg p; have hdp' := hdeg_T' p'
      have hp'_val : p'.1 = p := rfl
      simp only [hp'_val, ↓reduceIte] at hdp'; rw [hdp'] at hbp
      have := hadj_ℓp.symm.degree_pos_left
      exact (by omega : 1 ≤ (B p).card - 1 - (T.degree p - 1)).trans hbp
    obtain ⟨⟨w₁, w₂⟩, he_p⟩ := Finset.card_pos.mp hp'_free
    rw [mem_freeEdgesIn] at he_p
    obtain ⟨he_p_cyc, he_p_B, he_p_presc⟩ := he_p
    have hw₁ : w₁ ∈ B p := he_p_B w₁ (Sym2.mem_mk_left w₁ w₂)
    have hw₂ : w₂ ∈ B p := he_p_B w₂ (Sym2.mem_mk_right w₁ w₂)
    obtain ⟨P, hP, hP_len, hP_mem, hP_presc⟩ := exists_bucket_path_with_presc
      (B ℓ) (hclique ℓ ℓ (Or.inl rfl)) (presc ℓ) (hpresc ℓ) (hcard3 ℓ)
    have hP_disj : ∀ w ∈ P, w ∉ L' := by
      intro w hwP hwL'; rw [hL'_mem] at hwL'; rcases hwL' with ⟨c', hc'⟩
      exact Finset.disjoint_left.mp (hdisj c'.2) hc' ((hP_mem w).mp hwP)
    have hw₁P : G.Adj w₁ (P.head hP.ne_nil) := by
      have hhead : P.head hP.ne_nil ∈ B ℓ := (hP_mem _).mp (List.head_mem hP.ne_nil)
      exact hclique p ℓ (Or.inr hadj_ℓp.symm) w₁ hw₁ _ hhead
        (fun heq ↦ Finset.disjoint_left.mp (hdisj hp_ne) hw₁ (heq ▸ hhead))
    have hPw₂ : G.Adj (P.getLast hP.ne_nil) w₂ := by
      have hlast : P.getLast hP.ne_nil ∈ B ℓ := (hP_mem _).mp (List.getLast_mem hP.ne_nil)
      exact hclique ℓ p (Or.inr hadj_ℓp) _ hlast w₂ hw₂
        (fun heq ↦ Finset.disjoint_left.mp (hdisj hp_ne.symm) hlast (heq ▸ hw₂))
    obtain ⟨L_new, hL_new, hmem_new, hedge_old, hedge_P⟩ := hL'.splicePath he_p_cyc P hP.ne_nil
      hP.nodup hP_disj (fun i ↦ hP.adj_consecutive (by omega)) hw₁P hPw₂
    refine ⟨L_new, hL_new, ?_, ?_, freeEdgesIn_after_leaf_splice hdeg_ℓ hadj_ℓp hdisj hw₁
      hP.nodup hP_len hP_mem hedge_old hedge_P hdeg_T' hL'_free⟩
    · intro v; rw [hmem_new, hL'_mem, hP_mem]
      refine ⟨fun h ↦ h.elim (fun ⟨c', hc'⟩ ↦ ⟨c'.1, hc'⟩) (fun hvℓ ↦ ⟨ℓ, hvℓ⟩), ?_⟩
      rintro ⟨c, hc⟩; by_cases hcl : c = ℓ
      · subst c; exact Or.inr hc
      · exact Or.inl ⟨⟨c, hcl⟩, hc⟩
    · intro c a b hpc; by_cases hcl : c = ℓ
      · subst c; have hlen3 := hP.length_ge_three
        obtain ⟨ha0, hb1⟩ := hP_presc a b hpc (by omega) (by omega)
        have hedge0 := hedge_P ⟨0, by omega⟩
        change HasCycleEdge L_new s(P.get ⟨0, by omega⟩, P.get ⟨1, by omega⟩) at hedge0
        rwa [ha0, hb1] at hedge0
      · refine hedge_old s(a, b) ?_ (hL'_presc ⟨c, hcl⟩ a b hpc)
        by_cases hcp : c = p
        · subst c; exact (he_p_presc a b hpc).symm
        · intro heq; have ha_c := (hpresc c a b hpc).1
          have ha_in : a ∈ s(w₁, w₂) := heq ▸ Sym2.mem_mk_left a b
          simp only [Sym2.mem_iff] at ha_in
          rcases ha_in with rfl | rfl
          · exact Finset.disjoint_left.mp (hdisj hcp) ha_c hw₁
          · exact Finset.disjoint_left.mp (hdisj hcp) ha_c hw₂

/-- Constructs a single simple cycle list in `G` covering the disjoint union of clique-like
vertex buckets `B c` along a connected auxiliary graph `γ`, while ensuring that every
prescribed intra-bucket pair `presc c = some (a, b)` appears as a cycle edge. -/
theorem exists_component_cycleList {C V : Type*} [Finite C] {γ : SimpleGraph C} [LocallyFinite γ]
    (hconn : γ.Connected) {G : SimpleGraph V} (B : C → Finset V)
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (B c₁) (B c₂))
    (hclique : ∀ c₁ c₂ : C, (c₁ = c₂ ∨ γ.Adj c₁ c₂) →
      ∀ u ∈ B c₁, ∀ v ∈ B c₂, u ≠ v → G.Adj u v)
    (presc : C → Option (V × V))
    (hpresc : ∀ c a b, presc c = some (a, b) → a ∈ B c ∧ b ∈ B c ∧ a ≠ b)
    (hcard3 : ∀ c : C, 3 ≤ (B c).card)
    (hdeg : ∀ c : C, γ.degree c + 2 ≤ (B c).card) :
    ∃ L : List V, IsCycleList G L ∧ (∀ v : V, v ∈ L ↔ ∃ c : C, v ∈ B c) ∧
      (∀ c a b, presc c = some (a, b) → HasCycleEdge L s(a, b)) := by
  have := Fintype.ofFinite C
  classical
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  obtain ⟨L, hL, hmem, hpresc_L, _⟩ :=
    exists_component_cycleList_aux (Fintype.card C) C V rfl T hT G B hdisj
      (fun c₁ c₂ hrel ↦ hclique c₁ c₂ (hrel.imp id (fun h ↦ hTle h))) presc hpresc hcard3
      (fun c ↦ (Nat.add_le_add_right (degree_le_of_le hTle) 2).trans (hdeg c))
  exact ⟨L, hL, hmem, hpresc_L⟩

end ComponentCycle

/-! ### Tree-of-cycles merger and batch absorber splicing -/

section TreeMergeAndAbsorbers

private lemma exists_cycleList_of_tree_of_cycles_aux (n : ℕ) :
    ∀ (K V : Type*) [Fintype K], Fintype.card K = n →
      ∀ (T : SimpleGraph K), T.IsTree → ∀ (G : SimpleGraph V) (L : K → List V),
      (∀ k : K, IsCycleList G (L k)) →
      (Pairwise fun k₁ k₂ ↦ ∀ w : V, w ∈ L k₁ → w ∉ L k₂) →
      ∀ (u v : K → K → V),
      (∀ {k₁ k₂ : K}, T.Adj k₁ k₂ → HasCycleEdge (L k₁) s(u k₁ k₂, v k₁ k₂)) →
      (∀ {k₁ k₂ : K}, T.Adj k₁ k₂ → G.Adj (u k₁ k₂) (u k₂ k₁) ∧ G.Adj (v k₁ k₂) (v k₂ k₁)) →
      (∀ k k₁ k₂ : K, T.Adj k k₁ → T.Adj k k₂ → k₁ ≠ k₂ →
        s(u k k₁, v k k₁) ≠ s(u k k₂, v k k₂)) →
    ∃ L_all : List V, IsCycleList G L_all ∧ (∀ w : V, w ∈ L_all ↔ ∃ k : K, w ∈ L k) ∧
      (∀ k : K, ∀ e : Sym2 V, HasCycleEdge (L k) e →
        (∀ k' : K, T.Adj k k' → e ≠ s(u k k', v k k')) → HasCycleEdge L_all e) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro K V _ hn T hT G L hL hdisj u v hedge hadj hinj
  rcases n with _ | _ | m
  · exfalso; have := @Fintype.card_pos K _ hT.connected.nonempty; omega
  · have hsub : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let k₀ : K := hT.connected.nonempty.some
    refine ⟨L k₀, hL k₀, fun w ↦ ⟨fun hw ↦ ⟨k₀, hw⟩, fun ⟨k, hk⟩ ↦ Subsingleton.elim k k₀ ▸ hk⟩,
      fun k e he _ ↦ by rwa [Subsingleton.elim k k₀] at he⟩
  · classical
    have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ, hdeg_ℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hadj_ℓp, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_ℓ
    have hp_ne : p ≠ ℓ := hadj_ℓp.ne.symm
    let K' := ↥({ℓ}ᶜ : Set K); let T' := T.induce ({ℓ}ᶜ : Set K)
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_ℓ, hT.isAcyclic.induce _⟩
    have hn' : Fintype.card K' = m + 1 := by rw [card_compl_singleton_subtype ℓ, hn]; omega
    obtain ⟨L_sub, hL_sub, hL_sub_mem, hL_sub_pres⟩ :=
      ih (m + 1) (by omega) K' V hn' T' hT' G (fun k' ↦ L k'.1)
        (fun k' ↦ hL k'.1) (fun _ _ hne ↦ hdisj (Subtype.coe_injective.ne hne))
        (fun k₁ k₂ ↦ u k₁.1 k₂.1) (fun k₁ k₂ ↦ v k₁.1 k₂.1) (fun h ↦ hedge h) (fun h ↦ hadj h)
        (fun k k₁ k₂ hk₁ hk₂ hne ↦ hinj k.1 k₁.1 k₂.1 hk₁ hk₂ (Subtype.coe_injective.ne hne))
    have he_p : HasCycleEdge L_sub s(u p ℓ, v p ℓ) :=
      hL_sub_pres ⟨p, hp_ne⟩ s(u p ℓ, v p ℓ) (hedge hadj_ℓp.symm) fun q' hq' ↦
        hinj p ℓ q'.1 hadj_ℓp.symm hq' (Ne.symm q'.2)
    have hdisj_sub : ∀ w : V, w ∈ L_sub → w ∉ L ℓ := by
      intro w hw_sub hw_ℓ; rw [hL_sub_mem] at hw_sub; rcases hw_sub with ⟨k', hk'⟩
      exact hdisj k'.2 w hk' hw_ℓ
    obtain ⟨L_all, hL_all, hmem_all, hedge_sub, hedge_ℓ⟩ :=
      hL_sub.mergeCycles (hL ℓ) hdisj_sub he_p (hedge hadj_ℓp)
        (hadj hadj_ℓp.symm).1 (hadj hadj_ℓp.symm).2
    refine ⟨L_all, hL_all, ?_, ?_⟩
    · intro w; rw [hmem_all, hL_sub_mem]
      refine ⟨fun h ↦ h.elim (fun ⟨k', hk'⟩ ↦ ⟨k'.1, hk'⟩) (fun hwℓ ↦ ⟨ℓ, hwℓ⟩), ?_⟩
      rintro ⟨k, hk⟩; by_cases hkl : k = ℓ
      · subst k; exact Or.inr hk
      · exact Or.inl ⟨⟨k, hkl⟩, hk⟩
    · intro k e he hnot_bridge; by_cases hkl : k = ℓ
      · subst k; exact hedge_ℓ e (hnot_bridge p hadj_ℓp) he
      · refine hedge_sub e ?_ (hL_sub_pres ⟨k, hkl⟩ e he fun q' hq' ↦ hnot_bridge q'.1 hq')
        by_cases hkp : k = p
        · subst k; exact hnot_bridge ℓ hadj_ℓp.symm
        · intro heq; exact hdisj hkp (u p ℓ) (he.mem_of_mem (heq ▸ Sym2.mem_mk_left _ _))
            (hedge hadj_ℓp.symm).mem_left

/-- Merges a finite nonempty tree `T` of vertex-disjoint cycle lists `L k` along designated
bridge cycle edges `(u k₁ k₂, v k₁ k₂)` in `L k₁` and `(u k₂ k₁, v k₂ k₁)` in `L k₂` that are
pairwise distinct at each `k`, preserving every reserved cycle edge `e ∈ R`. -/
theorem exists_cycleList_of_tree_of_cycles {K V : Type*} [Finite K] {T : SimpleGraph K}
    (hT : T.IsTree) {G : SimpleGraph V} (L : K → List V)
    (hL : ∀ k : K, IsCycleList G (L k))
    (hdisj : Pairwise fun k₁ k₂ ↦ ∀ w : V, w ∈ L k₁ → w ∉ L k₂)
    (u v : K → K → V)
    (hedge : ∀ {k₁ k₂ : K}, T.Adj k₁ k₂ → HasCycleEdge (L k₁) s(u k₁ k₂, v k₁ k₂))
    (hadj : ∀ {k₁ k₂ : K}, T.Adj k₁ k₂ →
      G.Adj (u k₁ k₂) (u k₂ k₁) ∧ G.Adj (v k₁ k₂) (v k₂ k₁))
    (hinj : ∀ k k₁ k₂ : K, T.Adj k k₁ → T.Adj k k₂ → k₁ ≠ k₂ →
      s(u k k₁, v k k₁) ≠ s(u k k₂, v k k₂))
    (R : Finset (Sym2 V))
    (hR : ∀ e ∈ R, ∀ k₁ k₂ : K, T.Adj k₁ k₂ → e ≠ s(u k₁ k₂, v k₁ k₂)) :
    ∃ L_all : List V, IsCycleList G L_all ∧ (∀ w : V, w ∈ L_all ↔ ∃ k : K, w ∈ L k) ∧
      (∀ e ∈ R, (∃ k : K, HasCycleEdge (L k) e) → HasCycleEdge L_all e) := by
  have := Fintype.ofFinite K
  obtain ⟨L_all, hL_all, hmem, hpres⟩ :=
    exists_cycleList_of_tree_of_cycles_aux (Fintype.card K) K V rfl T hT G L hL hdisj u v
      hedge hadj hinj
  exact ⟨L_all, hL_all, hmem, fun e heR ⟨k, hek⟩ ↦ hpres k e hek (fun k' hk' ↦ hR e heR k k' hk')⟩

private lemma exists_cycleList_of_absorbers_aux {ι V : Type*}
    {G : SimpleGraph V} {L₀ : List V} (hL₀ : IsCycleList G L₀) :
    ∀ (S : Finset ι) (x y : ι → V) (P : ι → List V)
      (_ : ∀ i ∈ S, HasCycleEdge L₀ s(x i, y i))
      (_ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s(x i, y i) ≠ s(x j, y j))
      (hP_ne : ∀ i ∈ S, P i ≠ []) (_ : ∀ i ∈ S, (P i).Nodup)
      (_ : ∀ i ∈ S, ∀ w ∈ P i, w ∉ L₀) (_ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ w ∈ P i, w ∉ P j)
      (_ : ∀ i ∈ S, ∀ k : Fin ((P i).length - 1),
        G.Adj ((P i).get ⟨k.val, by omega⟩) ((P i).get ⟨k.val + 1, by omega⟩))
      (_ : ∀ (i : ι) (hi : i ∈ S), G.Adj (x i) ((P i).head (hP_ne i hi)))
      (_ : ∀ (i : ι) (hi : i ∈ S), G.Adj ((P i).getLast (hP_ne i hi)) (y i)),
      ∃ L_fin : List V, IsCycleList G L_fin ∧
        (∀ w : V, w ∈ L_fin ↔ w ∈ L₀ ∨ ∃ i ∈ S, w ∈ P i) ∧
        (∀ e : Sym2 V, HasCycleEdge L₀ e → (∀ i ∈ S, e ≠ s(x i, y i)) → HasCycleEdge L_fin e) := by
  intro S; classical
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨L₀, hL₀, fun _ ↦ by simp, fun _ he _ ↦ he⟩
  | @insert a S ha ih =>
    intro x y P hedge hinj hP_ne hP_nodup hP_disj₀ hP_disj hP_adj hxP hPy
    have ha_mem : a ∈ insert a S := Finset.mem_insert_self a S
    have hsub : ∀ i ∈ S, i ∈ insert a S := fun _ hi ↦ Finset.mem_insert_of_mem hi
    obtain ⟨L_S, hL_S, hmem_S, hedge_S⟩ := ih x y P (fun i hi ↦ hedge i (hsub i hi))
      (fun i hi j hj hij ↦ hinj i (hsub i hi) j (hsub j hj) hij) (fun i hi ↦ hP_ne i (hsub i hi))
      (fun i hi ↦ hP_nodup i (hsub i hi)) (fun i hi ↦ hP_disj₀ i (hsub i hi))
      (fun i hi j hj hij ↦ hP_disj i (hsub i hi) j (hsub j hj) hij)
      (fun i hi ↦ hP_adj i (hsub i hi)) (fun i hi ↦ hxP i (hsub i hi))
      (fun i hi ↦ hPy i (hsub i hi))
    have ha_edge : HasCycleEdge L_S s(x a, y a) := hedge_S s(x a, y a) (hedge a ha_mem)
      fun i hi ↦ hinj a ha_mem i (hsub i hi) (fun h ↦ ha (h ▸ hi))
    have hPa_disj : ∀ w ∈ P a, w ∉ L_S := by
      intro w hwP hwS; rw [hmem_S] at hwS; rcases hwS with hw0 | ⟨i, hi, hwi⟩
      · exact hP_disj₀ a ha_mem w hwP hw0
      · exact hP_disj a ha_mem i (hsub i hi) (fun h ↦ ha (h ▸ hi)) w hwP hwi
    obtain ⟨L_new, hL_new, hmem_new, hedge_new, _⟩ :=
      hL_S.splicePath ha_edge (P a) (hP_ne a ha_mem) (hP_nodup a ha_mem) hPa_disj
        (hP_adj a ha_mem) (hxP a ha_mem) (hPy a ha_mem)
    refine ⟨L_new, hL_new, ?_, fun e heL₀ hne ↦
      hedge_new e (hne a ha_mem) (hedge_S e heL₀ fun i hi ↦ hne i (hsub i hi))⟩
    intro w; rw [hmem_new, hmem_S]; simp only [Finset.mem_insert, exists_eq_or_imp]; grind

/-- Splices a finite family of pairwise vertex-disjoint absorber `G`-paths `P i` (disjoint from
`L₀`) into pairwise distinct cycle edges `s(x i, y i)` of `L₀`. -/
theorem exists_cycleList_of_absorbers {ι V : Type*} {G : SimpleGraph V} {L₀ : List V}
    (hL₀ : IsCycleList G L₀) (I : Finset ι) (x y : ι → V) (P : ι → List V)
    (hedge : ∀ i ∈ I, HasCycleEdge L₀ s(x i, y i))
    (hinj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → s(x i, y i) ≠ s(x j, y j))
    (hP_ne : ∀ i ∈ I, P i ≠ [])
    (hP_nodup : ∀ i ∈ I, (P i).Nodup)
    (hP_disj₀ : ∀ i ∈ I, ∀ w ∈ P i, w ∉ L₀)
    (hP_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ w ∈ P i, w ∉ P j)
    (hP_adj : ∀ i ∈ I, ∀ k : Fin ((P i).length - 1),
      G.Adj ((P i).get ⟨k.val, by omega⟩) ((P i).get ⟨k.val + 1, by omega⟩))
    (hxP : ∀ (i : ι) (hi : i ∈ I), G.Adj (x i) ((P i).head (hP_ne i hi)))
    (hPy : ∀ (i : ι) (hi : i ∈ I), G.Adj ((P i).getLast (hP_ne i hi)) (y i)) :
    ∃ L_fin : List V, IsCycleList G L_fin ∧
      (∀ w : V, w ∈ L_fin ↔ w ∈ L₀ ∨ ∃ i ∈ I, w ∈ P i) := by
  obtain ⟨L_fin, hL_fin, hmem, _⟩ :=
    exists_cycleList_of_absorbers_aux hL₀ I x y P hedge hinj hP_ne hP_nodup hP_disj₀ hP_disj
      hP_adj hxP hPy
  exact ⟨L_fin, hL_fin, hmem⟩

end TreeMergeAndAbsorbers

end Papers.arxiv_2102_02321
