module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05344.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributed Layered Trees (DLT), Lemma 6.1, Broadcast, and Convergecast

Formalizes the Distributed Layered Tree (DLT) model, **Lemma 6.1** (`arXiv:2112.05344`,
`main.tex:291–298`), and the `O(1)`-awake, `O(n)`-clock DLT broadcast and convergecast sleeping
primitives underlying Section 6:

1. **`DLTForest G` and `DistributedLayeredTree G`**: rooted forests / spanning trees in a graph `G`
   equipped with exact layer labels (`layer v = 0` at roots, `layer v = layer p + 1` along parent
   edges), automatically guaranteeing acyclicity and `layer v < Fintype.card V`.
2. **Lemma 6.1 (`lemma6_1_dlt_partition_bound`)**: models all four dynamic change operations
   (`addEdge`, `delEdge`, `addVertex`, `delVertex`) on a graph of maximum degree `≤ Δ` via
   `cutForest`, proving that after `t` dynamic changes a single DLT is partitioned into at most
   `1 + t * max 1 Δ` sub-DLTs (and at most `active.card`, hence at most `2 * b ^ 2 + 1` where
   `b = min (max t Δ) active.card`).
3. **DLT Broadcast (`dltBroadcastProtocol`)**: propagates each sub-DLT root's payload to all
   vertices in its sub-DLT in `L` clock rounds and at most `2` awake rounds per vertex.
4. **DLT Convergecast (`dltConvergecastProtocol`)**: evaluates any bottom-up subtree aggregation
   `evalSubtree F combine localVal` across every sub-DLT in `L + 1` clock rounds and at most `2`
   awake rounds per vertex, with specialization `dltGatherProtocol` gathering the exact `Finset` of
   all vertex records in each sub-DLT to its root.

## Main definitions

* `Papers.arxiv_2112_05344.DLTForest`, `Papers.arxiv_2112_05344.DistributedLayeredTree`:
  layered rooted forest / tree structures on `SimpleGraph V`.
* `Papers.arxiv_2112_05344.DynamicDLTState`, `Papers.arxiv_2112_05344.DynamicDLTStep`,
  `Papers.arxiv_2112_05344.DynamicDLTTrace`: dynamic graph + DLT forest states and `t`-step
  change sequences covering edge/vertex insertions and deletions.
* `Papers.arxiv_2112_05344.dltBroadcastProtocol`,
  `Papers.arxiv_2112_05344.dltConvergecastProtocol`,
  `Papers.arxiv_2112_05344.dltGatherProtocol`: `≤ 2`-awake sleeping communication primitives.

## Main results

* `Papers.arxiv_2112_05344.DLTForest.layer_lt_card`: every vertex's layer is strictly less than
  `Fintype.card V`.
* `Papers.arxiv_2112_05344.lemma6_1_dlt_partition_bound`: **Lemma 6.1** (`main.tex:293–298`).
* `Papers.arxiv_2112_05344.dltBroadcastProtocol_spec`: exact correctness and `≤ 2` awake rounds.
* `Papers.arxiv_2112_05344.dltConvergecastProtocol_spec`,
  `Papers.arxiv_2112_05344.dltGatherProtocol_spec`: exact subtree convergecast / gathering and
  `≤ 2` awake rounds.
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Distributed Layered Forests and Trees -/

/-- A **Distributed Layered Tree (DLT) forest** on a graph `G` (`arXiv:2112.05344`, §6, after
[BM21]): a vertex-disjoint collection of rooted trees in `G` where every root has layer `0` and
every child has layer `layer p + 1`. Strictly increasing layers along parent edges automatically
enforce acyclicity and `layer v < Fintype.card V`. -/
structure DLTForest {V : Type*} (G : SimpleGraph V) where
  /-- Parent pointer (`none` iff `v` is the root of its sub-DLT). -/
  parent : V → Option V
  /-- Exact layer (depth from the sub-DLT root). -/
  layer : V → ℕ
  /-- Every parent pointer follows an edge of `G`. -/
  parent_adj : ∀ v p, parent v = some p → G.Adj v p
  /-- Every non-root vertex has layer equal to its parent's layer plus `1`. -/
  layer_parent : ∀ v p, parent v = some p → layer v = layer p + 1
  /-- Every root has layer `0`. -/
  layer_root : ∀ v, parent v = none → layer v = 0

/-- A single spanning **Distributed Layered Tree (DLT)** on `G`: a `DLTForest` with at most one
root. -/
structure DistributedLayeredTree {V : Type*} (G : SimpleGraph V) extends DLTForest G where
  /-- All roots coincide. -/
  unique_root : ∀ r₁ r₂, parent r₁ = none → parent r₂ = none → r₁ = r₂

namespace DLTForest

variable {V : Type*} {G : SimpleGraph V}

/-- The finite set of sub-DLT roots (`parent v = none`). -/
def roots [Fintype V] (F : DLTForest G) : Finset V :=
  Finset.univ.filter fun v ↦ (F.parent v).isNone

/-- Membership characterization of `DLTForest.roots`. -/
theorem mem_roots [Fintype V] (F : DLTForest G) (v : V) :
    v ∈ F.roots ↔ F.parent v = none := by
  simp [roots, Option.isNone_iff_eq_none]

/-- Number of distinct sub-DLTs in `F`. -/
def numTrees [Fintype V] (F : DLTForest G) : ℕ :=
  F.roots.card

/-- The number of sub-DLTs equals the cardinality of the root set. -/
theorem numTrees_eq_card [Fintype V] (F : DLTForest G) : F.numTrees = F.roots.card := by rfl

/-- The number of sub-DLTs never exceeds the number of vertices. -/
theorem numTrees_le_card [Fintype V] (F : DLTForest G) :
    F.numTrees ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Every vertex of layer `0` is a root. -/
theorem parent_eq_none_of_layer_zero (F : DLTForest G) {v : V} (h : F.layer v = 0) :
    F.parent v = none := by
  cases hp : F.parent v with
  | none => rfl
  | some p =>
    have := F.layer_parent v p hp
    omega

/-- A vertex is a root iff its layer is `0`. -/
theorem parent_eq_none_iff_layer_zero (F : DLTForest G) (v : V) :
    F.parent v = none ↔ F.layer v = 0 :=
  ⟨F.layer_root v, F.parent_eq_none_of_layer_zero⟩

/-- Walk up `parent` pointers for `k` steps (stopping at any root). -/
def anc (F : DLTForest G) : ℕ → V → V
  | 0, v => v
  | k + 1, v =>
    match F.parent v with
    | none => v
    | some p => F.anc k p

/-- Zero ancestor steps returns the vertex itself. -/
theorem anc_zero (F : DLTForest G) (v : V) : F.anc 0 v = v := by rfl

/-- Ancestor step from a root stays at the root. -/
theorem anc_succ_none (F : DLTForest G) {v : V} (hv : F.parent v = none) (k : ℕ) :
    F.anc (k + 1) v = v := by
  simp [anc, hv]

/-- Ancestor step from a non-root vertex steps to its parent. -/
theorem anc_succ_some (F : DLTForest G) {v p : V} (hp : F.parent v = some p) (k : ℕ) :
    F.anc (k + 1) v = F.anc k p := by
  simp [anc, hp]

/-- Layer of the `k`-th ancestor when `k ≤ F.layer v`. -/
theorem layer_anc (F : DLTForest G) : ∀ (k : ℕ) (v : V), k ≤ F.layer v →
    F.layer (F.anc k v) = F.layer v - k
  | 0, v, _ => by simp [anc]
  | k + 1, v, hk => by
    cases hp : F.parent v with
    | none =>
      have := F.layer_root v hp
      omega
    | some p =>
      have hlp := F.layer_parent v p hp
      simp only [anc, hp]
      have ih := F.layer_anc k p (by omega)
      omega

/-- The unique root of the sub-DLT containing vertex `v`. -/
def rootOf (F : DLTForest G) (v : V) : V :=
  F.anc (F.layer v) v

/-- Walking up `F.layer v` ancestor steps reaches `F.rootOf v`. -/
theorem anc_layer_eq_rootOf (F : DLTForest G) (v : V) : F.anc (F.layer v) v = F.rootOf v := by rfl

/-- `F.rootOf v` is always a root (`F.parent (F.rootOf v) = none`). -/
theorem parent_rootOf (F : DLTForest G) (v : V) : F.parent (F.rootOf v) = none := by
  apply F.parent_eq_none_of_layer_zero
  unfold rootOf
  have := F.layer_anc (F.layer v) v le_rfl
  omega

/-- Parent and child share the exact same sub-DLT root. -/
theorem rootOf_eq_of_parent (F : DLTForest G) {v p : V} (hp : F.parent v = some p) :
    F.rootOf v = F.rootOf p := by
  unfold rootOf
  rw [F.layer_parent v p hp]
  simp only [anc, hp]

/-- The root of a root is itself. -/
theorem rootOf_of_root (F : DLTForest G) {r : V} (hr : F.parent r = none) :
    F.rootOf r = r := by
  unfold rootOf
  rw [F.layer_root r hr]
  rfl

/-- Every ancestor of `v` shares the exact same sub-DLT root as `v`. -/
theorem rootOf_anc (F : DLTForest G) : ∀ (k : ℕ) (v : V), F.rootOf (F.anc k v) = F.rootOf v
  | 0, _ => rfl
  | k + 1, v => by
    cases hp : F.parent v with
    | none => simp [anc, hp]
    | some p =>
      simp only [anc, hp]
      exact (F.rootOf_anc k p).trans (F.rootOf_eq_of_parent hp).symm

/-- Every vertex's layer is strictly less than `Fintype.card V`. -/
theorem layer_lt_card [Fintype V] (F : DLTForest G) (v : V) :
    F.layer v < Fintype.card V := by
  have hinj : Function.Injective (fun k : Fin (F.layer v + 1) ↦ F.anc k.val v) := by
    intro i j hij
    have hij' : F.anc i.val v = F.anc j.val v := hij
    have hi := F.layer_anc i.val v (Nat.le_of_lt_succ i.isLt)
    have hj := F.layer_anc j.val v (Nat.le_of_lt_succ j.isLt)
    have hle : F.layer v - i.val = F.layer v - j.val := by rw [← hi, ← hj, hij']
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard
  omega

/-- `w` lies in the subtree rooted at `u` (`u` is an ancestor of `w`). -/
def isDescendant (F : DLTForest G) (u w : V) : Prop :=
  ∃ k, F.anc k w = u

/-- Every vertex is a descendant of itself. -/
theorem isDescendant_refl (F : DLTForest G) (u : V) : F.isDescendant u u :=
  ⟨0, rfl⟩

/-- If `F.parent w = some p` and `p` is a descendant of `u`, then `w` is a descendant of `u`. -/
theorem isDescendant_of_parent (F : DLTForest G) {u w p : V}
    (hp : F.parent w = some p) (hd : F.isDescendant u p) :
    F.isDescendant u w := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨k + 1, by simp only [anc, hp, hk]⟩

/-- Ancestor steps stabilize once a root is reached. -/
theorem anc_of_root (F : DLTForest G) {r : V} (hr : F.parent r = none) :
    ∀ k, F.anc k r = r
  | 0 => rfl
  | k + 1 => by simp only [anc, hr]

/-- Adding ancestor steps composes `F.anc`. -/
theorem anc_add (F : DLTForest G) : ∀ (a b : ℕ) (v : V), F.anc (a + b) v = F.anc a (F.anc b v)
  | a, 0, v => by simp [anc]
  | a, b + 1, v => by
    rw [Nat.add_succ]
    cases hp : F.parent v with
    | none => simp only [anc, hp, F.anc_of_root hp]
    | some p =>
      simp only [anc, hp]
      exact F.anc_add a b p

/-- For any root `r`, `F.isDescendant r w` iff `F.rootOf w = r`. -/
theorem isDescendant_root_iff (F : DLTForest G) {r : V} (hr : F.parent r = none) (w : V) :
    F.isDescendant r w ↔ F.rootOf w = r := by
  constructor
  · rintro ⟨k, hk⟩
    rcases le_total k (F.layer w) with hle | hge
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      unfold rootOf
      rw [hj, Nat.add_comm, F.anc_add, hk, F.anc_of_root hr]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
      rw [hj, Nat.add_comm, F.anc_add] at hk
      have hrt := F.parent_rootOf w
      unfold rootOf at hrt
      rw [F.anc_of_root hrt] at hk
      exact hk
  · intro h
    exact ⟨F.layer w, h⟩

/-- A `DLTForest` on a nonempty finite graph has at least one root. -/
theorem numTrees_pos [Fintype V] [Nonempty V] (F : DLTForest G) : 0 < F.numTrees := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.2 ⟨F.rootOf v, (F.mem_roots _).2 (F.parent_rootOf v)⟩

/-- A `DistributedLayeredTree` has at most `1` root (`numTrees ≤ 1`). -/
theorem numTrees_le_one [Fintype V] (T : DistributedLayeredTree G) :
    T.toDLTForest.numTrees ≤ 1 := by
  refine Finset.card_le_one.2 fun r₁ hr₁ r₂ hr₂ ↦ ?_
  exact T.unique_root r₁ r₂ ((T.toDLTForest.mem_roots r₁).1 hr₁)
    ((T.toDLTForest.mem_roots r₂).1 hr₂)

end DLTForest

/-! ### Section 6.1: Cut-Forest Construction and Lemma 6.1 (`main.tex:293–298`) -/

/-- Recompute layers after severing the parent edges of every vertex in `C`. -/
private def cutLayer {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (C : Set V) [DecidablePred (· ∈ C)] : V → ℕ :=
  WellFounded.fix (InvImage.wf F.layer Nat.lt_wfRel.wf) fun v rec ↦
    if v ∈ C then 0
    else
      match hp : F.parent v with
      | none => 0
      | some p =>
        rec p (show F.layer p < F.layer v by have := F.layer_parent v p hp; omega) + 1

private theorem cutLayer_eq {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (C : Set V) [DecidablePred (· ∈ C)] (v : V) :
    cutLayer F C v =
      if v ∈ C then 0
      else
        match F.parent v with
        | none => 0
        | some p => cutLayer F C p + 1 := by
  conv_lhs => unfold cutLayer; rw [WellFounded.fix_eq]
  split_ifs with h
  · rfl
  · split <;> rename_i heq
    · conv_rhs => rw [heq]
    · conv_rhs => rw [heq]
      rfl

/-- Constructive `cutForest`: sever the parent edges of every vertex in `C` to produce a valid
`DLTForest G'` whenever all surviving parent edges remain present in `G'`. -/
def cutForest {V : Type*} {G G' : SimpleGraph V} (F : DLTForest G)
    (C : Set V) [DecidablePred (· ∈ C)]
    (hsurv : ∀ v p, v ∉ C → F.parent v = some p → G'.Adj v p) :
    DLTForest G' where
  parent v := if v ∈ C then none else F.parent v
  layer := cutLayer F C
  parent_adj v p hp := by
    by_cases hv : v ∈ C
    · simp [hv] at hp
    · simp only [hv, ↓reduceIte] at hp
      exact hsurv v p hv hp
  layer_parent v p hp := by
    by_cases hv : v ∈ C
    · simp [hv] at hp
    · simp only [hv, ↓reduceIte] at hp
      rw [cutLayer_eq]
      simp only [hv, ↓reduceIte, hp]
  layer_root v hv := by
    rw [cutLayer_eq]
    by_cases hC : v ∈ C
    · simp [hC]
    · simp only [hC, ↓reduceIte] at hv ⊢
      rw [hv]

/-- Cutting the parent edges of `C` increases `numTrees` by at most `C.card`. -/
theorem cutForest_numTrees_le {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (F : DLTForest G) (C : Finset V)
    (hsurv : ∀ v p, v ∉ (C : Set V) → F.parent v = some p → G'.Adj v p) :
    (cutForest F (C : Set V) hsurv).numTrees ≤ F.numTrees + C.card := by
  have hsub : (cutForest F (C : Set V) hsurv).roots ⊆ F.roots ∪ C := by
    intro v hv
    rw [DLTForest.mem_roots] at hv
    simp only [cutForest, Finset.mem_union, DLTForest.mem_roots] at hv ⊢
    by_cases hC : v ∈ C
    · exact Or.inr hC
    · simp only [Finset.mem_coe, hC, ↓reduceIte] at hv
      exact Or.inl hv
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le F.roots C)

/-- State of a dynamic graph with an active vertex subset and a spanning `DLTForest`. -/
structure DynamicDLTState (V : Type*) where
  /-- Currently active vertices in the dynamic graph. -/
  active : Finset V
  /-- Underlying graph on `V` (only induced edges on `active` participate). -/
  graph : SimpleGraph V
  /-- Spanning DLT forest of the induced active graph. -/
  forest : DLTForest (graph.induce {v : V | v ∈ active})

/-- Updated `DynamicDLTState` after adding edge `{u, v}`: the existing DLT forest is unchanged. -/
def dynamicAddEdgeState {V : Type*} (s : DynamicDLTState V) (u v : V) : DynamicDLTState V where
  active := s.active
  graph := s.graph ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  forest :=
    { parent := s.forest.parent
      layer := s.forest.layer
      parent_adj := fun x p hp ↦ Or.inl (s.forest.parent_adj x p hp)
      layer_parent := s.forest.layer_parent
      layer_root := s.forest.layer_root }

/-- Updated `DynamicDLTState` after deleting edge `{u, v}`: at most one tree edge is severed. -/
noncomputable def dynamicDelEdgeState {V : Type*} [DecidableEq V] (s : DynamicDLTState V)
    (u v : V) : DynamicDLTState V := by
  classical
  let G' : SimpleGraph V := s.graph \ SimpleGraph.fromEdgeSet {s(u, v)}
  let C : Finset {w : V | w ∈ s.active} :=
    Finset.univ.filter fun x ↦
      ∃ p, s.forest.parent x = some p ∧ s(x.1, p.1) = s(u, v)
  have hsurv : ∀ x p, x ∉ (C : Set {w : V | w ∈ s.active}) →
      s.forest.parent x = some p → (G'.induce {w : V | w ∈ s.active}).Adj x p := by
    intro x p hxC hp
    refine ⟨s.forest.parent_adj x p hp, ?_⟩
    intro hadj_e
    apply hxC
    simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, hadj_e.1⟩
  exact ⟨s.active, G', cutForest s.forest (C : Set _) hsurv⟩

/-- Updated `DynamicDLTState` after inserting an isolated vertex `v ∉ s.active`. -/
def dynamicAddVertexState {V : Type*} [DecidableEq V] (s : DynamicDLTState V) (v : V) :
    DynamicDLTState V where
  active := insert v s.active
  graph := s.graph
  forest :=
    { parent := fun x ↦
        if hx : x.1 ∈ s.active then
          (s.forest.parent ⟨x.1, hx⟩).map fun p ↦ ⟨p.1, Finset.mem_insert_of_mem p.2⟩
        else none
      layer := fun x ↦ if hx : x.1 ∈ s.active then s.forest.layer ⟨x.1, hx⟩ else 0
      parent_adj := fun x p hp ↦ by
        by_cases hx : x.1 ∈ s.active
        · simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact s.forest.parent_adj ⟨x.1, hx⟩ p₀ hp₀
        · simp [hx] at hp
      layer_parent := fun x p hp ↦ by
        by_cases hx : x.1 ∈ s.active
        · simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          have hp₀_mem : p₀.1 ∈ s.active := p₀.2
          simp only [hx, hp₀_mem, ↓reduceDIte]
          exact s.forest.layer_parent ⟨x.1, hx⟩ p₀ hp₀
        · simp [hx] at hp
      layer_root := fun x hx0 ↦ by
        by_cases hx : x.1 ∈ s.active
        · simp only [hx, ↓reduceDIte, Option.map_eq_none_iff] at hx0 ⊢
          exact s.forest.layer_root ⟨x.1, hx⟩ hx0
        · simp [hx] }

/-- Updated `DynamicDLTState` after deleting vertex `v ∈ s.active`: every child of `v` in `s.forest`
becomes a new sub-DLT root. -/
noncomputable def dynamicDelVertexState {V : Type*} [DecidableEq V] (s : DynamicDLTState V)
    (v : V) (hv : v ∈ s.active) : DynamicDLTState V := by
  classical
  let act' := s.active.erase v
  let C : Finset {w : V | w ∈ s.active} :=
    Finset.univ.filter fun x ↦ s.forest.parent x = some ⟨v, hv⟩
  let Fcut := cutForest s.forest (C : Set _) (fun x p _ hp ↦ s.forest.parent_adj x p hp)
  let F' : DLTForest (s.graph.induce {w : V | w ∈ act'}) :=
    { parent := fun x ↦
        match Fcut.parent ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with
        | none => none
        | some p =>
          if hpn : p.1 = v then none
          else some ⟨p.1, Finset.mem_erase.2 ⟨hpn, p.2⟩⟩
      layer := fun x ↦ Fcut.layer ⟨x.1, Finset.mem_of_mem_erase x.2⟩
      parent_adj := fun x p hp ↦ by
        cases hcp : Fcut.parent ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with
        | none => simp [hcp] at hp
        | some q =>
          simp only [hcp] at hp
          by_cases hqv : q.1 = v
          · simp [hqv] at hp
          · simp only [hqv, ↓reduceDIte, Option.some.injEq] at hp
            subst hp
            exact Fcut.parent_adj _ q hcp
      layer_parent := fun x p hp ↦ by
        cases hcp : Fcut.parent ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with
        | none => simp [hcp] at hp
        | some q =>
          simp only [hcp] at hp
          by_cases hqv : q.1 = v
          · simp [hqv] at hp
          · simp only [hqv, ↓reduceDIte, Option.some.injEq] at hp
            subst hp
            exact Fcut.layer_parent _ q hcp
      layer_root := fun x hx0 ↦ by
        cases hcp : Fcut.parent ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with
        | none => exact Fcut.layer_root _ hcp
        | some q =>
          simp only [hcp] at hx0
          by_cases hqv : q.1 = v
          · exfalso
            have hq_eq : q = ⟨v, hv⟩ := Subtype.ext hqv
            subst hq_eq
            have hxC : (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : {w : V | w ∈ s.active}) ∈ C := by
              simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hmem :
                  (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : {w : V | w ∈ s.active}) ∈ C
              · exact (Finset.mem_filter.1 hmem).2
              · simp only [Fcut, cutForest, Finset.mem_coe, hmem, ↓reduceIte] at hcp
                exact hcp
            have hnone : Fcut.parent ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = none := by
              simp [Fcut, cutForest, hxC]
            rw [hnone] at hcp
            cases hcp
          · simp [hqv] at hx0 }
  exact ⟨act', s.graph, F'⟩

/-- One dynamic change operation on a `DynamicDLTState V` with degree bound `Δ`
(`arXiv:2112.05344`, §6, `main.tex:297`): edge addition, edge deletion, isolated vertex addition,
or vertex deletion (of a vertex of degree `≤ Δ`). -/
inductive DynamicDLTStep {V : Type*} [DecidableEq V] (Δ : ℕ) :
    DynamicDLTState V → DynamicDLTState V → Prop
  | addEdge (s : DynamicDLTState V) (u v : V) :
      DynamicDLTStep Δ s (dynamicAddEdgeState s u v)
  | delEdge (s : DynamicDLTState V) (u v : V) :
      DynamicDLTStep Δ s (dynamicDelEdgeState s u v)
  | addVertex (s : DynamicDLTState V) (v : V) (hv : v ∉ s.active) :
      DynamicDLTStep Δ s (dynamicAddVertexState s v)
  | delVertex (s : DynamicDLTState V) [DecidableRel s.graph.Adj]
      (v : V) (hv : v ∈ s.active)
      (hdeg : (s.graph.induce {w : V | w ∈ s.active}).degree ⟨v, hv⟩ ≤ Δ) :
      DynamicDLTStep Δ s (dynamicDelVertexState s v hv)

/-- Single-step tree-count bound for each of the four dynamic change operations
(`arXiv:2112.05344`, Lemma 6.1 proof, `main.tex:297`). -/
theorem dynamicDLTStep_numTrees_le {V : Type*} [DecidableEq V] {Δ : ℕ}
    {s₁ s₂ : DynamicDLTState V} (hstep : DynamicDLTStep Δ s₁ s₂) :
    s₂.forest.numTrees ≤ s₁.forest.numTrees + max 1 Δ := by
  classical
  cases hstep with
  | addEdge u v =>
    have hcard : (dynamicAddEdgeState s₁ u v).forest.numTrees = s₁.forest.numTrees := by
      rfl
    omega
  | delEdge u v =>
    unfold dynamicDelEdgeState
    dsimp only
    let C : Finset {w : V | w ∈ s₁.active} :=
      Finset.univ.filter fun x ↦
        ∃ p, s₁.forest.parent x = some p ∧ s(x.1, p.1) = s(u, v)
    have hC_card : C.card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
      obtain ⟨px, hpx, hex⟩ := (Finset.mem_filter.1 hx).2
      obtain ⟨py, hpy, hey⟩ := (Finset.mem_filter.1 hy).2
      have hsym : s(x.1, px.1) = s(y.1, py.1) := hex.trans hey.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hxy, _⟩ | ⟨hxpy, hpxy⟩
      · exact Subtype.ext hxy
      · exfalso
        have h1 : s₁.forest.layer x = s₁.forest.layer px + 1 := s₁.forest.layer_parent x px hpx
        have h2 : s₁.forest.layer y = s₁.forest.layer py + 1 := s₁.forest.layer_parent y py hpy
        have hxp : x = py := Subtype.ext hxpy
        have hpy' : px = y := Subtype.ext hpxy
        rw [hxp, hpy'] at h1
        omega
    have hcut := cutForest_numTrees_le s₁.forest C
      (G' := (s₁.graph \ SimpleGraph.fromEdgeSet {s(u, v)}).induce {w : V | w ∈ s₁.active})
      (fun x p hxC hp ↦ by
        refine ⟨s₁.forest.parent_adj x p hp, fun hadj_e ↦ hxC ?_⟩
        simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p, hp, hadj_e.1⟩)
    have h1 : 1 ≤ max 1 Δ := le_max_left 1 Δ
    exact hcut.trans (by omega)
  | addVertex v hv =>
    let emb : {w : V | w ∈ s₁.active} ↪ {w : V | w ∈ (dynamicAddVertexState s₁ v).active} :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun a b hab ↦
        Subtype.ext (congrArg (Subtype.val :
          {w : V | w ∈ (dynamicAddVertexState s₁ v).active} → V) hab)⟩
    let v' : {w : V | w ∈ (dynamicAddVertexState s₁ v).active} :=
      ⟨v, Finset.mem_insert_self v s₁.active⟩
    have hsub : (dynamicAddVertexState s₁ v).forest.roots ⊆
        insert v' (s₁.forest.roots.map emb) := by
      intro x hx
      rw [DLTForest.mem_roots] at hx
      simp only [Finset.mem_insert, Finset.mem_map, DLTForest.mem_roots]
      by_cases hxa : x.1 ∈ s₁.active
      · right
        refine ⟨⟨x.1, hxa⟩, ?_, Subtype.ext rfl⟩
        simp only [dynamicAddVertexState, hxa, ↓reduceDIte, Option.map_eq_none_iff] at hx
        exact hx
      · left
        have hxmem : x.1 = v ∨ x.1 ∈ s₁.active := Finset.mem_insert.1 x.2
        exact Subtype.ext (hxmem.resolve_right hxa)
    have hcard : (dynamicAddVertexState s₁ v).forest.numTrees ≤ s₁.forest.numTrees + 1 := by
      calc (dynamicAddVertexState s₁ v).forest.numTrees
          ≤ (insert v' (s₁.forest.roots.map emb)).card := Finset.card_le_card hsub
        _ ≤ (s₁.forest.roots.map emb).card + 1 := Finset.card_insert_le _ _
        _ = s₁.forest.numTrees + 1 := by rw [Finset.card_map]; rfl
    have h1 : 1 ≤ max 1 Δ := le_max_left 1 Δ
    exact hcard.trans (by omega)
  | @delVertex instAdj v hv hdeg =>
    let H := s₁.graph.induce {w : V | w ∈ s₁.active}
    let C : Finset {w : V | w ∈ s₁.active} :=
      Finset.univ.filter fun x ↦ s₁.forest.parent x = some ⟨v, hv⟩
    let Fcut := cutForest s₁.forest (C : Set _) (fun x p _ hp ↦ s₁.forest.parent_adj x p hp)
    have hC_card : C.card ≤ Δ := by
      have hsub : C ⊆ H.neighborFinset ⟨v, hv⟩ := by
        intro x hx
        have hp : s₁.forest.parent x = some ⟨v, hv⟩ := (Finset.mem_filter.1 hx).2
        exact (H.mem_neighborFinset ⟨v, hv⟩ x).2 (s₁.forest.parent_adj x ⟨v, hv⟩ hp).symm
      calc C.card ≤ (H.neighborFinset ⟨v, hv⟩).card := Finset.card_le_card hsub
        _ = H.degree ⟨v, hv⟩ := H.card_neighborFinset_eq_degree ⟨v, hv⟩
        _ ≤ Δ := hdeg
    let emb : {w : V | w ∈ (dynamicDelVertexState s₁ v hv).active} ↪ {w : V | w ∈ s₁.active} :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun a b hab ↦
        Subtype.ext (congrArg (Subtype.val : {w : V | w ∈ s₁.active} → V) hab)⟩
    have hsub : (dynamicDelVertexState s₁ v hv).forest.roots.map emb ⊆ Fcut.roots := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      rw [DLTForest.mem_roots] at hx ⊢
      have hpar_eq :
          (cutForest s₁.forest (C : Set _) (fun x p _ hp ↦ s₁.forest.parent_adj x p hp)).parent
            (emb x) =
          (cutForest s₁.forest (↑(Finset.univ.filter fun z : {w : V | w ∈ s₁.active} ↦
            s₁.forest.parent z = some ⟨v, hv⟩) : Set _)
              (fun x p _ hp ↦ s₁.forest.parent_adj x p hp)).parent
            ⟨x.1, Finset.mem_of_mem_erase x.2⟩ := by
        simp [cutForest, C, emb]
      dsimp only [dynamicDelVertexState] at hx
      rw [← hpar_eq] at hx
      change Fcut.parent (emb x) = none
      cases hcp : Fcut.parent (emb x) with
      | none => rfl
      | some q =>
        rw [hcp] at hx
        dsimp only at hx
        by_cases hqv : q.1 = v
        · exfalso
          have hq_eq : q = ⟨v, hv⟩ := Subtype.ext hqv
          subst hq_eq
          have hxC : emb x ∈ C := by
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hmem : emb x ∈ C
            · exact (Finset.mem_filter.1 hmem).2
            · simp only [Fcut, cutForest, Finset.mem_coe, hmem, ↓reduceIte] at hcp
              exact hcp
          have hnone : Fcut.parent (emb x) = none := by simp [Fcut, cutForest, hxC]
          rw [hnone] at hcp
          cases hcp
        · simp [hqv] at hx
    have hcut_le : Fcut.numTrees ≤ s₁.forest.numTrees + C.card :=
      cutForest_numTrees_le s₁.forest C _
    have hcard : (dynamicDelVertexState s₁ v hv).forest.numTrees ≤ Fcut.numTrees := by
      calc (dynamicDelVertexState s₁ v hv).forest.numTrees
          = ((dynamicDelVertexState s₁ v hv).forest.roots.map emb).card :=
            (Finset.card_map emb).symm
        _ ≤ Fcut.roots.card := Finset.card_le_card hsub
    have hΔ : Δ ≤ max 1 Δ := le_max_right 1 Δ
    omega

/-- `t`-step sequence of dynamic DLT changes (`arXiv:2112.05344`, Lemma 6.1). -/
inductive DynamicDLTTrace {V : Type*} [DecidableEq V] (Δ : ℕ) :
    ℕ → DynamicDLTState V → DynamicDLTState V → Prop
  | zero (s : DynamicDLTState V) : DynamicDLTTrace Δ 0 s s
  | succ {t : ℕ} {s₁ s₂ s₃ : DynamicDLTState V} :
      DynamicDLTTrace Δ t s₁ s₂ → DynamicDLTStep Δ s₂ s₃ → DynamicDLTTrace Δ (t + 1) s₁ s₃

/-- **Lemma 6.1 (`arXiv:2112.05344`, `main.tex:293–298`)**: starting from a single DLT
(`s₀.forest.numTrees ≤ 1`), after `t` dynamic changes (each graph having max degree `≤ Δ`), the
resulting `DLTForest` has at most `1 + t * max 1 Δ` sub-DLTs (`O(t Δ)`), at most `s_t.active.card`
sub-DLTs, and hence at most `2 * b ^ 2 + 1` sub-DLTs where `b = min (max t Δ) s_t.active.card`. -/
theorem lemma6_1_dlt_partition_bound {V : Type*} [DecidableEq V] {Δ t : ℕ}
    {s₀ s_t : DynamicDLTState V} (hinit : s₀.forest.numTrees ≤ 1)
    (htrace : DynamicDLTTrace Δ t s₀ s_t) :
    s_t.forest.numTrees ≤ 1 + t * max 1 Δ ∧
    s_t.forest.numTrees ≤ s_t.active.card ∧
    s_t.forest.numTrees ≤ 2 * (min (max t Δ) s_t.active.card) ^ 2 + 1 := by
  have hlin : s_t.forest.numTrees ≤ 1 + t * max 1 Δ := by
    induction htrace with
    | zero s => simpa using hinit
    | succ _ hstep ih =>
      have h1 := dynamicDLTStep_numTrees_le hstep
      rw [Nat.add_mul, one_mul]
      omega
  have hcard : s_t.forest.numTrees ≤ s_t.active.card := by
    have h := s_t.forest.numTrees_le_card
    have hceq : Fintype.card {v : V | v ∈ s_t.active} = s_t.active.card :=
      Fintype.card_coe s_t.active
    omega
  refine ⟨hlin, hcard, ?_⟩
  set n := s_t.active.card
  set b := min (max t Δ) n
  rcases le_total (max t Δ) n with hle | hle
  · have hb : b = max t Δ := min_eq_left hle
    rw [hb]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hlin; omega
    · have h1 : max 1 Δ ≤ max t Δ := max_le (le_trans ht (le_max_left t Δ)) (le_max_right t Δ)
      have h2 : t ≤ max t Δ := le_max_left t Δ
      have hmul : t * max 1 Δ ≤ (max t Δ) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h2 h1
      nlinarith
  · have hb : b = n := min_eq_right hle
    rw [hb]
    have hsq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    omega

/-! ### DLT Broadcast Protocol (`≤ 2` Awake Rounds, `L` Clock Rounds) -/

/-- Pick an element from a nonempty multiset (deterministically returning the unique value whenever
all elements of `ms` are equal). -/
noncomputable def pickFromMultiset {α : Type*} (default : α) (ms : Multiset α) : α :=
  @dite _ (∃ a, a ∈ ms) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ default)

/-- If every element of a nonempty multiset equals `x`, then `pickFromMultiset` returns `x`. -/
theorem pickFromMultiset_eq {α : Type*} (default x : α) {ms : Multiset α}
    (hmem : x ∈ ms) (hall : ∀ a ∈ ms, a = x) :
    pickFromMultiset default ms = x := by
  unfold pickFromMultiset
  have hex : ∃ a, a ∈ ms := ⟨x, hmem⟩
  simp only [hex, ↓reduceDIte]
  exact hall _ (Classical.choose_spec hex)

/-- On any nonempty multiset, `pickFromMultiset` returns an element of the multiset. -/
theorem pickFromMultiset_mem {α : Type*} (default : α) {ms : Multiset α}
    (h : ∃ a, a ∈ ms) : pickFromMultiset default ms ∈ ms := by
  unfold pickFromMultiset
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **DLT Broadcast Protocol (`arXiv:2112.05344`, §6, after [BM21])**:
input at vertex `v` is `(uid v, parentUID v, layer v, payload v)`.
Every vertex `v` wakes at most twice: at round `layer v - 1` (if `layer v > 0`) to receive the
root's payload from its parent, and at round `layer v` to forward it to its children. -/
noncomputable def dltBroadcastProtocol (α : Type*) :
    SleepingProtocol (ℕ × Option ℕ × ℕ × α) (ℕ × Option ℕ × ℕ × α) (ℕ × α) α where
  init p := p
  isAwake r s := decide (r = s.2.2.1 ∨ (0 < s.2.2.1 ∧ r + 1 = s.2.2.1))
  send _ s := (s.1, s.2.2.2)
  recv r s ms :=
    if 0 < s.2.2.1 ∧ r + 1 = s.2.2.1 then
      let parentMsgs := ms.filterMap fun m ↦ if s.2.1 = some m.1 then some m.2 else none
      (s.1, s.2.1, s.2.2.1, pickFromMultiset s.2.2.2 parentMsgs)
    else s
  output s := s.2.2.2

private theorem dltBroadcastProtocol_meta {V α : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (uid : V → ℕ) (par : V → Option ℕ) (lay : V → ℕ) (val : V → α) (r : ℕ) (v : V) :
    let st := (dltBroadcastProtocol α).state G (fun w ↦ (uid w, par w, lay w, val w)) r v
    st.1 = uid v ∧ st.2.1 = par v ∧ st.2.2.1 = lay v := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    rw [SleepingProtocol.state_succ]
    set st := (dltBroadcastProtocol α).state G (fun w ↦ (uid w, par w, lay w, val w)) r v
    cases haw : (dltBroadcastProtocol α).isAwake r st with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      simp only [↓reduceIte]
      have hrecv : ∀ ms,
          let st' := (dltBroadcastProtocol α).recv r st ms
          st'.1 = st.1 ∧ st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 := fun ms ↦ by
        dsimp only [dltBroadcastProtocol]
        split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨(hrecv _).1.trans ih.1, (hrecv _).2.1.trans ih.2.1, (hrecv _).2.2.trans ih.2.2⟩

/-- Every vertex spends at most `2` awake rounds during `dltBroadcastProtocol` over any horizon
`R`. -/
theorem dltBroadcastProtocol_awakeComplexity_le {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite]
    (uid : V → ℕ) (par : V → Option ℕ) (lay : V → ℕ) (val : V → α) (R : ℕ) :
    (dltBroadcastProtocol α).awakeComplexity G (fun w ↦ (uid w, par w, lay w, val w)) R ≤ 2 := by
  rw [SleepingProtocol.awakeComplexity_le_iff]
  intro v
  let T : Finset ℕ := {lay v, lay v - 1}
  have hle : (dltBroadcastProtocol α).awakeRounds G
      (fun w ↦ (uid w, par w, lay w, val w)) R v ≤ T.card := by
    refine SleepingProtocol.awakeRounds_le_card_of_subset (dltBroadcastProtocol α) G _ R v
      fun r _ haw ↦ ?_
    have hm := dltBroadcastProtocol_meta G uid par lay val r v
    change decide (r = _ ∨ (0 < _ ∧ r + 1 = _)) = true at haw
    rw [hm.2.2, decide_eq_true_eq] at haw
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact hle.trans Finset.card_le_two

private theorem dltBroadcastProtocol_val_eq_of_ge {V α : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    (payload : V → α) :
    ∀ (d : ℕ) (v : V), F.layer v = d → ∀ r ≥ d,
      ((dltBroadcastProtocol α).state G
        (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, payload w)) r v).2.2.2 =
        payload (F.rootOf v) := by
  let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, payload w)
  intro d
  induction d with
  | zero =>
    intro v hv r _
    have hroot : F.parent v = none := F.parent_eq_none_of_layer_zero hv
    rw [F.rootOf_of_root hroot]
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [SleepingProtocol.state_succ]
      set st := (dltBroadcastProtocol α).state G inp r v
      have hlay : st.2.2.1 = 0 :=
        ((dltBroadcastProtocol_meta G uid (fun w ↦ (F.parent w).map uid)
          F.layer payload r v).2.2).trans hv
      cases haw : (dltBroadcastProtocol α).isAwake r st with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ihr (Nat.zero_le r)
      | true =>
        simp only [↓reduceIte]
        have hnot : ¬ (0 < st.2.2.1 ∧ r + 1 = st.2.2.1) := by omega
        change (if 0 < st.2.2.1 ∧ r + 1 = st.2.2.1 then _ else st).2.2.2 = _
        simp only [hnot, ↓reduceIte]
        exact ihr (Nat.zero_le r)
  | succ d ih =>
    intro v hv r hr
    cases hp : F.parent v with
    | none =>
      have := F.layer_root v hp
      omega
    | some p =>
      have hlp : F.layer p = d := by have := F.layer_parent v p hp; omega
      have hroot_eq : F.rootOf v = F.rootOf p := F.rootOf_eq_of_parent hp
      have hstep : ((dltBroadcastProtocol α).state G inp (d + 1) v).2.2.2 =
          payload (F.rootOf v) := by
        rw [SleepingProtocol.state_succ]
        set st := (dltBroadcastProtocol α).state G inp d v
        have hmv := dltBroadcastProtocol_meta G uid (fun w ↦ (F.parent w).map uid) F.layer payload
          d v
        have hlay_st : st.2.2.1 = d + 1 := hmv.2.2.trans hv
        have haw_v : (dltBroadcastProtocol α).isAwake d st = true := by
          change decide (d = st.2.2.1 ∨ (0 < st.2.2.1 ∧ d + 1 = st.2.2.1)) = true
          rw [hlay_st, decide_eq_true_eq]
          omega
        simp only [haw_v, ↓reduceIte]
        have hcond : 0 < st.2.2.1 ∧ d + 1 = st.2.2.1 := by omega
        change (if 0 < st.2.2.1 ∧ d + 1 = st.2.2.1 then
            (st.1, st.2.1, st.2.2.1, pickFromMultiset st.2.2.2 _) else st).2.2.2 = _
        split_ifs
        dsimp only
        have hpar_st : st.2.1 = some (uid p) := by rw [hmv.2.1, hp]; rfl
        rw [hpar_st, hroot_eq]
        apply pickFromMultiset_eq
        · rw [Multiset.mem_filterMap]
          refine ⟨(uid p, payload (F.rootOf p)), ?_, by simp⟩
          rw [Multiset.mem_map]
          have hmp := dltBroadcastProtocol_meta G uid (fun w ↦ (F.parent w).map uid) F.layer
            payload d p
          have hval_p := ih p hlp d le_rfl
          have haw_p : (dltBroadcastProtocol α).isAwake d
              ((dltBroadcastProtocol α).state G inp d p) = true := by
            change decide (d = _ ∨ (0 < _ ∧ d + 1 = _)) = true
            rw [hmp.2.2, hlp, decide_eq_true_eq]
            exact Or.inl rfl
          refine ⟨p, ?_, ?_⟩
          · exact Finset.mem_filter.2
              ⟨(G.mem_neighborFinset v p).2 (F.parent_adj v p hp), haw_p⟩
          · exact Prod.ext hmp.1 hval_p
        · intro a ha
          rw [Multiset.mem_filterMap] at ha
          obtain ⟨m, hm_map, hma⟩ := ha
          obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hm_map
          have hmw := dltBroadcastProtocol_meta G uid (fun w ↦ (F.parent w).map uid) F.layer
            payload d w
          change (if some (uid p) = some (((dltBroadcastProtocol α).state G inp d w).1) then
              some (((dltBroadcastProtocol α).state G inp d w).2.2.2) else none) = some a at hma
          rw [hmw.1] at hma
          by_cases hwp : some (uid p) = some (uid w)
          · simp only [hwp, ↓reduceIte, Option.some.injEq] at hma
            have hpw : p = w := huid (Option.some.inj hwp)
            subst hpw
            rw [← hma]
            exact ih p hlp d le_rfl
          · simp [hwp] at hma
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      induction k with
      | zero => exact hstep
      | succ k ihk =>
        rw [← Nat.add_assoc, SleepingProtocol.state_succ]
        set st := (dltBroadcastProtocol α).state G inp (d + 1 + k) v
        have hlay : st.2.2.1 = d + 1 :=
          (dltBroadcastProtocol_meta G uid (fun w ↦ (F.parent w).map uid) F.layer payload
            (d + 1 + k) v).2.2.trans hv
        cases haw : (dltBroadcastProtocol α).isAwake (d + 1 + k) st with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ihk (by omega)
        | true =>
          simp only [↓reduceIte]
          have hnot : ¬ (0 < st.2.2.1 ∧ d + 1 + k + 1 = st.2.2.1) := by omega
          change (if 0 < st.2.2.1 ∧ d + 1 + k + 1 = st.2.2.1 then _ else st).2.2.2 = _
          simp only [hnot, ↓reduceIte]
          exact ihk (by omega)

/-- **DLT Broadcast Specification**: on any `DLTForest G` with all layers `< L` and injective
`uid`, after `L` clock rounds `dltBroadcastProtocol` delivers `payload (F.rootOf v)` to every
vertex `v`, incurring at most `2` awake rounds per vertex. -/
theorem dltBroadcastProtocol_spec {V α : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    (payload : V → α) {L : ℕ} (hL : ∀ v, F.layer v < L) :
    let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, payload w)
    (∀ v, (dltBroadcastProtocol α).run G inp L v = payload (F.rootOf v)) ∧
    (dltBroadcastProtocol α).awakeComplexity G inp L ≤ 2 :=
  ⟨fun v ↦ dltBroadcastProtocol_val_eq_of_ge G F huid payload (F.layer v) v rfl L
      (Nat.le_of_lt (hL v)),
    dltBroadcastProtocol_awakeComplexity_le G _ _ _ _ L⟩

/-! ### DLT Convergecast Protocol (`≤ 2` Awake Rounds, `L + 1` Clock Rounds) -/

/-- Exact bottom-up subtree aggregation on a finite `DLTForest G`: every vertex `v` combines its
`localVal v` with the multiset of aggregated values of its children. -/
noncomputable def evalSubtree {V β : Type*} [Fintype V] {G : SimpleGraph V}
    (F : DLTForest G) (combine : β → Multiset β → β) (localVal : V → β) : V → β := by
  classical
  exact WellFounded.fix (InvImage.wf (fun v ↦ Fintype.card V - F.layer v) Nat.lt_wfRel.wf)
    fun v rec ↦
      combine (localVal v)
        ((Finset.univ.filter fun c ↦ F.parent c = some v).attach.val.map fun c ↦
          rec c.1 (by
            change Fintype.card V - F.layer c.1 < Fintype.card V - F.layer v
            have hc_p : F.parent c.1 = some v := (Finset.mem_filter.1 c.2).2
            have hlc := F.layer_parent c.1 v hc_p
            have hlt := F.layer_lt_card c.1
            omega))

/-- Recursive evaluation equation for `evalSubtree`. -/
theorem evalSubtree_eq {V β : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : DLTForest G) (combine : β → Multiset β → β) (localVal : V → β) (v : V) :
    evalSubtree F combine localVal v =
      combine (localVal v)
        ((Finset.univ.filter fun c ↦ F.parent c = some v).val.map
          (evalSubtree F combine localVal)) := by
  conv_lhs => unfold evalSubtree; rw [WellFounded.fix_eq]
  congr 1
  have hattach : ∀ (s : Finset V),
      s.attach.val.map (fun c ↦ evalSubtree F combine localVal c.1) =
        s.val.map (evalSubtree F combine localVal) := fun s ↦ by
    conv_rhs => rw [← Finset.attach_map_val (s := s), Finset.map_val, Multiset.map_map]
    rfl
  refine (hattach _).trans ?_
  congr 2
  ext c
  simp

/-- **DLT Convergecast Protocol (`arXiv:2112.05344`, §6, after [BM21])**:
for horizon parameter `L` (with `∀ v, F.layer v < L`), vertex `v` wakes at round
`L - 1 - layer v` to receive aggregated values from all its children (all at layer `layer v + 1`)
and combine them with `localVal v`, then wakes at round `L - layer v` to send its aggregated value
to its parent. Total: `L + 1` clock rounds and at most `2` awake rounds per vertex. -/
def dltConvergecastProtocol (β : Type*) (L : ℕ) (combine : β → Multiset β → β) :
    SleepingProtocol (ℕ × Option ℕ × ℕ × β) (ℕ × Option ℕ × ℕ × β) (Option ℕ × β) β where
  init p := p
  isAwake r s := decide (s.2.2.1 < L ∧ (r = L - 1 - s.2.2.1 ∨ r = L - s.2.2.1))
  send _ s := (s.2.1, s.2.2.2)
  recv r s ms :=
    if s.2.2.1 < L ∧ r = L - 1 - s.2.2.1 then
      let childMsgs := ms.filterMap fun m ↦ if m.1 = some s.1 then some m.2 else none
      (s.1, s.2.1, s.2.2.1, combine s.2.2.2 childMsgs)
    else s
  output s := s.2.2.2

private theorem dltConvergecastProtocol_meta {V β : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (L : ℕ) (combine : β → Multiset β → β)
    (uid : V → ℕ) (par : V → Option ℕ) (lay : V → ℕ) (val : V → β) (r : ℕ) (v : V) :
    let st := (dltConvergecastProtocol β L combine).state G
      (fun w ↦ (uid w, par w, lay w, val w)) r v
    st.1 = uid v ∧ st.2.1 = par v ∧ st.2.2.1 = lay v := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    rw [SleepingProtocol.state_succ]
    set st := (dltConvergecastProtocol β L combine).state G
      (fun w ↦ (uid w, par w, lay w, val w)) r v
    cases haw : (dltConvergecastProtocol β L combine).isAwake r st with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      simp only [↓reduceIte]
      have hrecv : ∀ ms,
          let st' := (dltConvergecastProtocol β L combine).recv r st ms
          st'.1 = st.1 ∧ st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 := fun ms ↦ by
        dsimp only [dltConvergecastProtocol]
        split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨(hrecv _).1.trans ih.1, (hrecv _).2.1.trans ih.2.1, (hrecv _).2.2.trans ih.2.2⟩

/-- Every vertex spends at most `2` awake rounds during `dltConvergecastProtocol` over any horizon
`R`. -/
theorem dltConvergecastProtocol_awakeComplexity_le {V β : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (L : ℕ) (combine : β → Multiset β → β)
    (uid : V → ℕ) (par : V → Option ℕ) (lay : V → ℕ) (val : V → β) (R : ℕ) :
    (dltConvergecastProtocol β L combine).awakeComplexity G
      (fun w ↦ (uid w, par w, lay w, val w)) R ≤ 2 := by
  rw [SleepingProtocol.awakeComplexity_le_iff]
  intro v
  let T : Finset ℕ := {L - 1 - lay v, L - lay v}
  have hle : (dltConvergecastProtocol β L combine).awakeRounds G
      (fun w ↦ (uid w, par w, lay w, val w)) R v ≤ T.card := by
    refine SleepingProtocol.awakeRounds_le_card_of_subset (dltConvergecastProtocol β L combine) G
      _ R v fun r _ haw ↦ ?_
    have hm := dltConvergecastProtocol_meta G L combine uid par lay val r v
    change decide (_ < L ∧ (r = L - 1 - _ ∨ r = L - _)) = true at haw
    rw [hm.2.2, decide_eq_true_eq] at haw
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    exact haw.2
  exact hle.trans Finset.card_le_two

private theorem dltConvergecastProtocol_val_before {V β : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (L : ℕ) (combine : β → Multiset β → β)
    (uid : V → ℕ) (par : V → Option ℕ) (lay : V → ℕ) (val : V → β)
    (v : V) : ∀ r ≤ L - 1 - lay v,
      ((dltConvergecastProtocol β L combine).state G
        (fun w ↦ (uid w, par w, lay w, val w)) r v).2.2.2 = val v := by
  let inp := fun w ↦ (uid w, par w, lay w, val w)
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [SleepingProtocol.state_succ]
    set st := (dltConvergecastProtocol β L combine).state G inp r v
    have hlay : st.2.2.1 = lay v :=
      (dltConvergecastProtocol_meta G L combine uid par lay val r v).2.2
    cases haw : (dltConvergecastProtocol β L combine).isAwake r st with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)
    | true =>
      simp only [↓reduceIte]
      have hnot : ¬ (st.2.2.1 < L ∧ r = L - 1 - st.2.2.1) := by omega
      change (if st.2.2.1 < L ∧ r = L - 1 - st.2.2.1 then _ else st).2.2.2 = _
      simp only [hnot, ↓reduceIte]
      exact ih (by omega)

private theorem dltConvergecastProtocol_val_after {V β : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (F : DLTForest G)
    {uid : V → ℕ} (huid : Function.Injective uid)
    (combine : β → Multiset β → β) (localVal : V → β)
    {L : ℕ} (hL : ∀ v, F.layer v < L) :
    ∀ (m : ℕ) (v : V), L - 1 - F.layer v = m → ∀ r > m,
      ((dltConvergecastProtocol β L combine).state G
        (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, localVal w)) r v).2.2.2 =
        evalSubtree F combine localVal v := by
  classical
  let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, localVal w)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hmv r hr
    have hstep : ((dltConvergecastProtocol β L combine).state G inp (m + 1) v).2.2.2 =
        evalSubtree F combine localVal v := by
      rw [SleepingProtocol.state_succ]
      set st := (dltConvergecastProtocol β L combine).state G inp m v
      have hmv_meta := dltConvergecastProtocol_meta G L combine uid (fun w ↦ (F.parent w).map uid)
        F.layer localVal m v
      have haw_v : (dltConvergecastProtocol β L combine).isAwake m st = true := by
        change decide (st.2.2.1 < L ∧ (m = L - 1 - st.2.2.1 ∨ m = L - st.2.2.1)) = true
        rw [hmv_meta.2.2, decide_eq_true_eq]
        exact ⟨hL v, Or.inl hmv.symm⟩
      simp only [haw_v, ↓reduceIte]
      have hcond : st.2.2.1 < L ∧ m = L - 1 - st.2.2.1 := by
        rw [hmv_meta.2.2]; exact ⟨hL v, hmv.symm⟩
      change (if st.2.2.1 < L ∧ m = L - 1 - st.2.2.1 then
          (st.1, st.2.1, st.2.2.1, combine st.2.2.2 _) else st).2.2.2 = _
      split_ifs
      dsimp only
      have hval_before := dltConvergecastProtocol_val_before G L combine uid
        (fun w ↦ (F.parent w).map uid) F.layer localVal v m (by omega)
      have huid_st : st.1 = uid v := hmv_meta.1
      rw [hval_before, huid_st, evalSubtree_eq]
      congr 1
      rw [Multiset.filterMap_map]
      let awN := (G.neighborFinset v).filter fun w ↦
        (dltConvergecastProtocol β L combine).isAwake m
          ((dltConvergecastProtocol β L combine).state G inp m w)
      have hfilterMap_eq :
          (awN.val.filterMap fun w ↦
            if ((dltConvergecastProtocol β L combine).state G inp m w).2.1 = some (uid v) then
              some ((dltConvergecastProtocol β L combine).state G inp m w).2.2.2
            else none) =
          (awN.filter fun w ↦ F.parent w = some v).val.map
            fun w ↦ ((dltConvergecastProtocol β L combine).state G inp m w).2.2.2 := by
        have h1 : ∀ w,
            (if ((dltConvergecastProtocol β L combine).state G inp m w).2.1 = some (uid v) then
              some ((dltConvergecastProtocol β L combine).state G inp m w).2.2.2
            else none) =
            if F.parent w = some v then
              some ((dltConvergecastProtocol β L combine).state G inp m w).2.2.2
            else none := fun w ↦ by
          have hmw := dltConvergecastProtocol_meta G L combine uid (fun w ↦ (F.parent w).map uid)
            F.layer localVal m w
          rw [hmw.2.1]
          cases hpw : F.parent w with
          | none => simp
          | some p =>
            by_cases hpv : p = v
            · subst hpv; simp
            · have hne : uid p ≠ uid v := fun h ↦ hpv (huid h)
              simp [hpv, hne]
        have hfm : ∀ (s : Multiset V) (p : V → Prop) [DecidablePred p] (g : V → β),
            s.filterMap (fun w ↦ if p w then some (g w) else none) = (s.filter p).map g := by
          intro s p _ g
          induction s using Quotient.inductionOn with
          | _ l =>
            change Multiset.ofList (l.filterMap (fun w ↦ if p w then some (g w) else none)) =
              Multiset.ofList ((l.filter (fun w ↦ decide (p w))).map g)
            congr 1
            induction l with
            | nil => rfl
            | cons a t iht =>
              by_cases hpa : p a <;> simp [hpa, iht]
        simp_rw [h1]
        rw [hfm, ← Finset.filter_val]
      change Multiset.filterMap _ awN.val = _
      rw [show ((fun m_1 : Option ℕ × β ↦ if m_1.1 = some (uid v) then some m_1.2 else none) ∘
          fun w ↦ (dltConvergecastProtocol β L combine).send m
            ((dltConvergecastProtocol β L combine).state G inp m w)) =
          (fun w ↦
            if ((dltConvergecastProtocol β L combine).state G inp m w).2.1 = some (uid v) then
              some ((dltConvergecastProtocol β L combine).state G inp m w).2.2.2
            else none) from rfl]
      rw [hfilterMap_eq]
      have hchildren_eq : (awN.filter fun w ↦ F.parent w = some v) =
          (Finset.univ.filter fun c ↦ F.parent c = some v) := by
        ext c
        simp only [awN, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        constructor
        · exact fun h ↦ h.2
        · intro hpc
          refine ⟨⟨(F.parent_adj c v hpc).symm, ?_⟩, hpc⟩
          have hmc := dltConvergecastProtocol_meta G L combine uid (fun w ↦ (F.parent w).map uid)
            F.layer localVal m c
          have hlc := F.layer_parent c v hpc
          have hltc := hL c
          change decide (_ < L ∧ (m = L - 1 - _ ∨ m = L - _)) = true
          rw [hmc.2.2, decide_eq_true_eq]
          exact ⟨hltc, Or.inr (by omega)⟩
      rw [hchildren_eq]
      refine Multiset.map_congr rfl fun c hc ↦ ?_
      have hpc : F.parent c = some v := (Finset.mem_filter.1 hc).2
      have hlc := F.layer_parent c v hpc
      have hltc := hL c
      have hmc_lt : L - 1 - F.layer c < m := by omega
      exact ih (L - 1 - F.layer c) hmc_lt c rfl m hmc_lt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
    induction k with
    | zero => exact hstep
    | succ k ihk =>
      rw [← Nat.add_assoc, SleepingProtocol.state_succ]
      set st := (dltConvergecastProtocol β L combine).state G inp (m + 1 + k) v
      have hlay : st.2.2.1 = F.layer v :=
        (dltConvergecastProtocol_meta G L combine uid (fun w ↦ (F.parent w).map uid) F.layer
          localVal (m + 1 + k) v).2.2
      cases haw : (dltConvergecastProtocol β L combine).isAwake (m + 1 + k) st with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ihk (by omega)
      | true =>
        simp only [↓reduceIte]
        have hnot : ¬ (st.2.2.1 < L ∧ m + 1 + k = L - 1 - st.2.2.1) := by omega
        change (if st.2.2.1 < L ∧ m + 1 + k = L - 1 - st.2.2.1 then _ else st).2.2.2 = _
        simp only [hnot, ↓reduceIte]
        exact ihk (by omega)

/-- **DLT Convergecast Specification**: on any `DLTForest G` with all layers `< L` and injective
`uid`, after `L + 1` clock rounds `dltConvergecastProtocol` evaluates `evalSubtree F combine
localVal v` at every vertex `v`, incurring at most `2` awake rounds per vertex. -/
theorem dltConvergecastProtocol_spec {V β : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    (combine : β → Multiset β → β) (localVal : V → β)
    {L : ℕ} (hL : ∀ v, F.layer v < L) :
    let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, localVal w)
    (∀ v, (dltConvergecastProtocol β L combine).run G inp (L + 1) v =
      evalSubtree F combine localVal v) ∧
    (dltConvergecastProtocol β L combine).awakeComplexity G inp (L + 1) ≤ 2 :=
  ⟨fun v ↦ dltConvergecastProtocol_val_after G F huid combine localVal hL
      (L - 1 - F.layer v) v rfl (L + 1) (by have := hL v; omega),
    dltConvergecastProtocol_awakeComplexity_le G L combine _ _ _ _ (L + 1)⟩

/-! ### Exact Subtree Gathering via `Finset`-Union Convergecast -/

/-- `Finset`-union convergecast combiner: merges a vertex's own `Finset` with the union of its
children's `Finset`s. -/
def finsetUnionCombine (α : Type*) [DecidableEq α] (s : Finset α) (ms : Multiset (Finset α)) :
    Finset α :=
  s ∪ ms.toFinset.biUnion id

/-- `evalSubtree` with `finsetUnionCombine` gathers the exact `Finset` of `localSet w` across all
descendants `w` of `v`. -/
theorem evalSubtree_finsetUnionCombine_mem {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} (F : DLTForest G) (localSet : V → Finset α) (v : V) (a : α) :
    a ∈ evalSubtree F (finsetUnionCombine α) localSet v ↔
      ∃ w : V, F.isDescendant v w ∧ a ∈ localSet w := by
  classical
  have haux : ∀ (m : ℕ) (v : V), Fintype.card V - F.layer v = m →
      (a ∈ evalSubtree F (finsetUnionCombine α) localSet v ↔
        ∃ w : V, F.isDescendant v w ∧ a ∈ localSet w) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hmv
      rw [evalSubtree_eq]
      simp only [finsetUnionCombine, Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset,
        Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro (ha | ⟨t, ⟨c, hpc, rfl⟩, hat⟩)
        · exact ⟨v, F.isDescendant_refl v, ha⟩
        · have hlc := F.layer_parent c v hpc
          have hlt := F.layer_lt_card c
          have ⟨w, hcw, haw⟩ := (ih (Fintype.card V - F.layer c) (by omega) c rfl).1 hat
          exact ⟨w, by
            obtain ⟨k, hk⟩ := hcw
            exact ⟨k + 1, by
              rw [Nat.add_comm, F.anc_add, hk]
              simp [DLTForest.anc, hpc]⟩, haw⟩
      · rintro ⟨w, hvw, haw⟩
        by_cases hwv : w = v
        · subst hwv; exact Or.inl haw
        · right
          obtain ⟨k, hk⟩ := hvw
          have hchild : ∀ (k : ℕ) (w : V), F.anc k w = v → w ≠ v →
              ∃ c, F.parent c = some v ∧ F.isDescendant c w := by
            intro k
            induction k with
            | zero => intro w h0 hne; exact absurd h0 hne
            | succ k ihk =>
              intro w hsk hne
              cases hp : F.parent w with
              | none =>
                simp only [DLTForest.anc, hp] at hsk
                exact absurd hsk hne
              | some p =>
                simp only [DLTForest.anc, hp] at hsk
                by_cases hpv : p = v
                · subst hpv
                  exact ⟨w, hp, F.isDescendant_refl w⟩
                · obtain ⟨c, hpc, hcp⟩ := ihk p hsk hpv
                  exact ⟨c, hpc, F.isDescendant_of_parent hp hcp⟩
          obtain ⟨c, hpc, hcw⟩ := hchild k w hk hwv
          refine ⟨evalSubtree F (finsetUnionCombine α) localSet c, ⟨c, hpc, rfl⟩, ?_⟩
          have hlc := F.layer_parent c v hpc
          have hlt := F.layer_lt_card c
          exact (ih (Fintype.card V - F.layer c) (by omega) c rfl).2 ⟨w, hcw, haw⟩
  exact haux (Fintype.card V - F.layer v) v rfl

/-- **DLT Subtree Gathering Protocol**: runs `dltConvergecastProtocol` with `finsetUnionCombine` so
every root `r` receives the exact `Finset` `⋃_{w : F.rootOf w = r} localSet w` in `L + 1` clock
rounds and at most `2` awake rounds per vertex. -/
def dltGatherProtocol (α : Type*) [DecidableEq α] (L : ℕ) :
    SleepingProtocol (ℕ × Option ℕ × ℕ × Finset α) (ℕ × Option ℕ × ℕ × Finset α)
      (Option ℕ × Finset α) (Finset α) :=
  dltConvergecastProtocol (Finset α) L (finsetUnionCombine α)

/-- Exact specification of `dltGatherProtocol` at every sub-DLT root `r`. -/
theorem dltGatherProtocol_spec {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [G.LocallyFinite] (F : DLTForest G)
    {uid : V → ℕ} (huid : Function.Injective uid) (localSet : V → Finset α)
    {L : ℕ} (hL : ∀ v, F.layer v < L) :
    let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, localSet w)
    (∀ r, F.parent r = none → ∀ a : α,
      a ∈ (dltGatherProtocol α L).run G inp (L + 1) r ↔
        ∃ w : V, F.rootOf w = r ∧ a ∈ localSet w) ∧
    (dltGatherProtocol α L).awakeComplexity G inp (L + 1) ≤ 2 := by
  have hconv := dltConvergecastProtocol_spec G F huid (finsetUnionCombine α) localSet hL
  refine ⟨fun r hr a ↦ ?_, hconv.2⟩
  rw [dltGatherProtocol, hconv.1 r, evalSubtree_finsetUnionCombine_mem]
  constructor
  · rintro ⟨w, hdw, ha⟩
    exact ⟨w, (F.isDescendant_root_iff hr w).1 hdw, ha⟩
  · rintro ⟨w, hrt, ha⟩
    exact ⟨w, (F.isDescendant_root_iff hr w).2 hrt, ha⟩

end Papers.arxiv_2112_05344
