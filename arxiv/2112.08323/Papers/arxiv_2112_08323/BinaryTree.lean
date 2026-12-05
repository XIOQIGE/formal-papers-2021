module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08323.Defs

/-!
# Canonical Infinite Binary Tree Model

This module constructs the canonical infinite rooted binary tree `(binaryTreeGraph, [])` on the
vertex type `List Bool` and verifies all standing tree hypotheses of P. Muthukumar,
Ajay K. Sharma, and Vivek Kumar, *Weighted composition operators between weighted Hardy spaces on
rooted trees* (`arXiv:2112.08323v1`), under standard Lean axioms:

* `instLocallyFiniteBinaryTreeGraph`: local finiteness of `binaryTreeGraph`, alongside Mathlib's
  `Infinite (List Bool)` instance.
* `isTree_binaryTreeGraph`: connectivity and acyclicity (`SimpleGraph.IsTree`) of
  `binaryTreeGraph`.
* `binaryTreeGraph_dist_nil` and `mem_levelSphere_binaryTreeGraph`: the graph distance from the
  root `[]` to `u` equals `u.length`, so the $n$-th level sphere consists of all boolean words of
  length $n$.
* `levelCard_binaryTreeGraph` and `not_bddAbove_levelCard_binaryTreeGraph`: exact exponential
  sphere growth $c_n = 2^n$ and unboundedness $\sup_{n \in \mathbb{N}} c_n = \infty$.
* `binaryTreeRay`: the canonical geodesic ray $n \mapsto \mathrm{replicate}(n, \mathrm{false})$ at
  distance $n$ from the root.

## Source correspondence

* `main.tex`,  (lines 326–366),
   (lines 371–377), and  (lines 1323–1565).

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2112_08323

/-! ### Graph structure and local finiteness -/

/-- The infinite rooted binary tree graph on `List Bool`, where each vertex `u` is adjacent to its
two children `true :: u` and `false :: u`, as well as its parent when `u` is nonempty. -/
def binaryTreeGraph : SimpleGraph (List Bool) where
  Adj u v := (∃ b : Bool, v = b :: u) ∨ (∃ b : Bool, u = b :: v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    · have hlen := congrArg List.length hb
      simp at hlen⟩

@[simp]
theorem binaryTreeGraph_adj_iff (u v : List Bool) :
    binaryTreeGraph.Adj u v ↔ (∃ b : Bool, v = b :: u) ∨ (∃ b : Bool, u = b :: v) := by
  rfl

/-- Every vertex `u` is adjacent to its child `b :: u` in `binaryTreeGraph`. -/
theorem binaryTreeGraph_adj_cons (b : Bool) (u : List Bool) :
    binaryTreeGraph.Adj u (b :: u) :=
  Or.inl ⟨b, rfl⟩

private def binaryTreeNeighbors (u : List Bool) : Finset (List Bool) :=
  {true :: u, false :: u} ∪ match u with
    | [] => ∅
    | _ :: t => {t}

private theorem mem_binaryTreeNeighbors (u v : List Bool) :
    v ∈ binaryTreeNeighbors u ↔ binaryTreeGraph.Adj u v := by
  cases u with
  | nil =>
    simp only [binaryTreeNeighbors, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton,
      binaryTreeGraph_adj_iff, reduceCtorEq, exists_false, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp
  | cons b₀ t =>
    simp only [binaryTreeNeighbors, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      binaryTreeGraph_adj_iff, List.cons.injEq]
    constructor
    · rintro ((rfl | rfl) | rfl)
      · exact Or.inl ⟨true, rfl⟩
      · exact Or.inl ⟨false, rfl⟩
      · exact Or.inr ⟨b₀, rfl, rfl⟩
    · rintro (⟨b, rfl⟩ | ⟨b, rfl, rfl⟩)
      · cases b <;> simp
      · exact Or.inr rfl

/-- The infinite binary tree graph is locally finite. -/
instance instLocallyFiniteBinaryTreeGraph : binaryTreeGraph.LocallyFinite :=
  fun u ↦ Fintype.ofFinset
    ({true :: u, false :: u} ∪ match u with | [] => ∅ | _ :: t => {t})
    (by intro v; exact mem_binaryTreeNeighbors u v)

/-! ### Connectivity, acyclicity, and exact root distance -/

/-- The canonical walk from `u : List Bool` up to the root `[]` along parent edges. -/
def walkToNil : (u : List Bool) → binaryTreeGraph.Walk u []
  | [] => .nil
  | b :: u => .cons (binaryTreeGraph_adj_cons b u).symm (walkToNil u)

@[simp]
theorem walkToNil_nil : walkToNil [] = .nil := by rfl

@[simp]
theorem walkToNil_cons (b : Bool) (u : List Bool) :
    walkToNil (b :: u) = .cons (binaryTreeGraph_adj_cons b u).symm (walkToNil u) := by rfl

@[simp]
theorem walkToNil_length (u : List Bool) : (walkToNil u).length = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ih]

/-- The infinite binary tree graph is connected. -/
theorem connected_binaryTreeGraph : binaryTreeGraph.Connected where
  preconnected u v := ⟨(walkToNil u).append (walkToNil v).reverse⟩

private theorem eq_tail_of_adj_of_length_le {u v : List Bool} (hadj : binaryTreeGraph.Adj u v)
    (hlen : v.length ≤ u.length) : v = u.tail := by
  rcases hadj with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp at hlen
  · rfl

private theorem length_le_succ_of_adj {u v : List Bool} (hadj : binaryTreeGraph.Adj u v) :
    v.length ≤ u.length + 1 := by
  rcases hadj with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp
  · simp only [List.length_cons]
    omega

/-- The infinite binary tree graph is acyclic. -/
theorem isAcyclic_binaryTreeGraph : binaryTreeGraph.IsAcyclic := by
  intro v c hc
  obtain ⟨w, hw_mem, hw_max⟩ :=
    Finset.exists_max_image c.support.toFinset List.length
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let q : binaryTreeGraph.Walk w w := c.rotate w hw
  have hq : q.IsCycle := hc.rotate hw
  have hq_le : ∀ z ∈ q.support, z.length ≤ w.length := fun z hz ↦
    hw_max z (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c w hw).mp hz))
  have hlen : 3 ≤ q.length := hq.three_le_length
  cases hq_eq : q with
  | nil => simp [hq_eq] at hlen
  | @cons _ x _ hadj₁ p₁ =>
    have htr : (Walk.cons hadj₁ p₁).IsTrail := hq_eq ▸ hq.isTrail
    have hnot_mem : s(w, x) ∉ p₁.edges := (Walk.isTrail_cons hadj₁ p₁).mp htr |>.2
    have hx_mem : x ∈ q.support := by
      rw [hq_eq]
      exact List.mem_cons_of_mem w p₁.start_mem_support
    have hx_eq : x = w.tail := eq_tail_of_adj_of_length_le hadj₁ (hq_le x hx_mem)
    have hp₁_len : 2 ≤ p₁.length := by
      have hql : q.length = p₁.length + 1 := by simp [hq_eq]
      omega
    cases hrev : p₁.reverse with
    | nil =>
      have hrl : p₁.reverse.length = 0 := by simp [hrev]
      rw [Walk.length_reverse] at hrl
      omega
    | @cons _ y _ hadj₂ p₂ =>
      have hy_rev : y ∈ p₁.reverse.support := by
        rw [hrev]
        exact List.mem_cons_of_mem w p₂.start_mem_support
      have hy_mem : y ∈ q.support := by
        rw [hq_eq]
        exact List.mem_cons_of_mem w ((Walk.support_reverse p₁ ▸ List.mem_reverse).mp hy_rev)
      have hy_eq : y = w.tail := eq_tail_of_adj_of_length_le hadj₂ (hq_le y hy_mem)
      have hed : s(w, y) ∈ p₁.reverse.edges := by
        rw [hrev]
        simp
      rw [Walk.edges_reverse, List.mem_reverse, hy_eq, ← hx_eq] at hed
      exact hnot_mem hed

/-- The infinite binary tree graph is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_binaryTreeGraph : binaryTreeGraph.IsTree :=
  ⟨connected_binaryTreeGraph, isAcyclic_binaryTreeGraph⟩

private theorem walk_length_bound {u v : List Bool} (p : binaryTreeGraph.Walk u v) :
    v.length ≤ u.length + p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hw := length_le_succ_of_adj hadj
    simp only [Walk.length_cons]
    omega

/-- The graph distance in `binaryTreeGraph` from the root `[]` to `u` equals `u.length`. -/
@[simp]
theorem binaryTreeGraph_dist_nil (u : List Bool) :
    binaryTreeGraph.dist [] u = u.length := by
  refine le_antisymm ?_ ?_
  · calc
      binaryTreeGraph.dist [] u ≤ (walkToNil u).reverse.length :=
        SimpleGraph.dist_le (walkToNil u).reverse
      _ = u.length := by simp
  · obtain ⟨p, hp⟩ := connected_binaryTreeGraph.exists_walk_length_eq_dist [] u
    have hbound := walk_length_bound p
    simpa [hp] using hbound

/-! ### Level spheres, exponential sphere growth, and canonical geodesic ray -/

/-- Membership in the $n$-th level sphere of `(binaryTreeGraph, [])` is equivalent to having word
length $n$. -/
theorem mem_levelSphere_binaryTreeGraph (n : ℕ) (u : List Bool) :
    u ∈ levelSphere binaryTreeGraph [] n ↔ u.length = n := by
  rw [mem_levelSphere isTree_binaryTreeGraph [] n, binaryTreeGraph_dist_nil]

private def wordsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (wordsOfLength n).biUnion fun u ↦ {true :: u, false :: u}

private theorem mem_wordsOfLength (n : ℕ) (u : List Bool) :
    u ∈ wordsOfLength n ↔ u.length = n := by
  induction n generalizing u with
  | zero =>
    simp [wordsOfLength]
  | succ n ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, ih]
    cases u with
    | nil => simp
    | cons b t =>
      constructor
      · rintro ⟨v, hv, hbt | hbt⟩ <;> cases hbt <;> simp [hv]
      · intro hlen
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨t, hlen, ?_⟩
        cases b <;> simp

private theorem levelSphere_binaryTreeGraph_eq (n : ℕ) :
    levelSphere binaryTreeGraph [] n = wordsOfLength n := by
  ext u
  rw [mem_levelSphere_binaryTreeGraph, mem_wordsOfLength]

private theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordsOfLength, Finset.card_biUnion]
    · have hpair : ∀ u : List Bool, ({true :: u, false :: u} : Finset (List Bool)).card = 2 := by
        intro u
        rw [Finset.card_pair]
        simp
      simp [hpair, ih, Nat.pow_succ]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> cases h <;> exact hne rfl

/-- The $n$-th level sphere of `(binaryTreeGraph, [])` has cardinality $2^n$. -/
@[simp]
theorem levelCard_binaryTreeGraph (n : ℕ) :
    levelCard binaryTreeGraph [] n = 2 ^ n := by
  rw [levelCard_def, levelSphere_binaryTreeGraph_eq, card_wordsOfLength]

/-- The sequence of sphere cardinalities $(c_n)_{n \in \mathbb{N}}$ of `(binaryTreeGraph, [])` is
unbounded above. -/
theorem not_bddAbove_levelCard_binaryTreeGraph :
    ¬ BddAbove (Set.range (levelCard binaryTreeGraph [])) := by
  rintro ⟨M, hM⟩
  have hle : levelCard binaryTreeGraph [] M ≤ M := hM ⟨M, rfl⟩
  rw [levelCard_binaryTreeGraph] at hle
  exact Nat.not_lt.mpr hle M.lt_two_pow_self

/-- The canonical infinite geodesic ray $n \mapsto \mathrm{replicate}(n, \mathrm{false})$ in
`binaryTreeGraph` starting at the root `[]`. -/
def binaryTreeRay (n : ℕ) : List Bool :=
  List.replicate n false

theorem binaryTreeRay_def (n : ℕ) : binaryTreeRay n = List.replicate n false := by rfl

@[simp]
theorem length_binaryTreeRay (n : ℕ) : (binaryTreeRay n).length = n := by
  simp [binaryTreeRay]

/-- The $n$-th vertex along `binaryTreeRay` lies at graph distance $n$ from the root `[]`. -/
theorem binaryTreeGraph_dist_binaryTreeRay (n : ℕ) :
    binaryTreeGraph.dist [] (binaryTreeRay n) = n := by
  simp

/-- The $n$-th vertex along `binaryTreeRay` belongs to the $n$-th level sphere. -/
theorem mem_levelSphere_binaryTreeRay (n : ℕ) :
    binaryTreeRay n ∈ levelSphere binaryTreeGraph [] n := by
  rw [mem_levelSphere_binaryTreeGraph, length_binaryTreeRay]

/-- `binaryTreeRay` is injective. -/
theorem binaryTreeRay_injective : Function.Injective binaryTreeRay := fun m n h ↦ by
  simpa using congrArg List.length h

@[simp]
theorem binaryTreeRay_inj {m n : ℕ} : binaryTreeRay m = binaryTreeRay n ↔ m = n :=
  binaryTreeRay_injective.eq_iff

end Papers.arxiv_2112_08323
