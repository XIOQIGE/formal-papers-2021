module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2111_13238.CenterShift
public import Papers.arxiv_2111_13238.PartitionGraph

import Mathlib.Tactic.Linarith

/-!
# Outward-Contraction and Centers of Trees

This module formalizes the rooted-tree path decomposition, outward-contraction algorithm, and
zero center-shift theorem from Section 6 of Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz,
*Quasi-Isometric Graph Simplifications* (`arXiv:2111.13238`).

## Main definitions

- `treeLevel`: level function `lev(v) = d(r, v)` in a rooted tree (Definition 6.2).
- `IsMonotonePath`: strictly level-increasing or level-decreasing simple path (Definition 6.3).
- `IsTurningPoint`: turning point of a non-monotone path (Definition 6.5).
- `outwardChildren`, `outwardRep`, `outwardContractionPartition`: the outward-contraction tree
  partition pairing each even-level vertex `v` with `N_↓(v)` (Definition 6.6).

## Main results

- `tree_path_monotone_or_split` and `tree_turningPoint_unique`: every simple path in a rooted tree
  decomposes into at most two monotone paths and has at most one turning point (Proposition 6.4).
- `outwardContractionPartition_superVertex_eq`, `outwardContractionPartition_isSharp`, and
  `outwardContractionPartition_isCoarse`: outward-contraction super-vertices equal `{v} ∪ N_↓(v)`
  and form a `2`-sharp, `0`-coarse partition.
- `outwardContraction_dist_identity` and `centerShift_outwardContraction_eq_zero`: exact LCA
  distance identity on the outward-contraction tree and proof that outward-contraction always
  produces a partition-tree with center-shift zero (Theorem 6.9).
-/

public section

namespace Papers.arxiv_2111_13238

/-! ### Section 6.1: Levels, Monotone Paths, and Turning Points -/

section RootedTreePaths

variable {V : Type*} {T : SimpleGraph V}

/-- **Definition 6.2**: the level of a vertex `v` in a tree `T` rooted
at `r`, defined as `lev(v) = d(r, v)` (equivalently `d(v, r)`). -/
noncomputable def treeLevel (T : SimpleGraph V) (r v : V) : ℕ :=
  T.dist r v

/-- Unfolding equation for `treeLevel`. -/
theorem treeLevel_eq (T : SimpleGraph V) (r v : V) :
    treeLevel T r v = T.dist r v := by
  rfl

/-- **Definition 6.3**: a simple path `p` in a rooted tree `(T, r)`
is *monotone* if `treeLevel T r` is strictly increasing or strictly decreasing along `p`. -/
def IsMonotonePath (T : SimpleGraph V) (r : V) {u v : V} (p : T.Walk u v) : Prop :=
  p.IsPath ∧
    ((∀ i : ℕ, i < p.length → treeLevel T r (p.getVert i) < treeLevel T r (p.getVert (i + 1))) ∨
     (∀ i : ℕ, i < p.length → treeLevel T r (p.getVert (i + 1)) < treeLevel T r (p.getVert i)))

/-- **Definition 6.5**: an interior index `i` (`0 < i < p.length`) of a
walk `p` in a rooted tree `(T, r)` is a *turning-point* if
`lev(v_{i-1}) > lev(v_i)` and `lev(v_i) < lev(v_{i+1})`. -/
def IsTurningPoint (T : SimpleGraph V) (r : V) {u v : V} (p : T.Walk u v) (i : ℕ) : Prop :=
  0 < i ∧ i < p.length ∧
    treeLevel T r (p.getVert i) < treeLevel T r (p.getVert (i - 1)) ∧
    treeLevel T r (p.getVert i) < treeLevel T r (p.getVert (i + 1))

/-- Helper: distance along `hT.uniquePath a b` at index `i ≤ T.dist a b` equals `i`. -/
private theorem dist_getVert_uniquePath_eq (hT : T.IsTree) (a b : V) {i : ℕ}
    (hi : i ≤ T.dist a b) :
    T.dist a ((hT.uniquePath a b).getVert i) = i ∧
    T.dist ((hT.uniquePath a b).getVert i) b = T.dist a b - i := by
  let p := hT.uniquePath a b
  have hlen : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hi' : i ≤ p.length := hlen.symm ▸ hi
  have h1 : T.dist a (p.getVert i) ≤ i := by
    induction i with
    | zero => simp [p]
    | succ k ih =>
      have hprev := ih (by omega) (by omega)
      have hadj : T.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
      have hstep : T.dist (p.getVert k) (p.getVert (k + 1)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist a (p.getVert (k + 1)) ≤
          T.dist a (p.getVert k) + T.dist (p.getVert k) (p.getVert (k + 1)) :=
        hT.connected.dist_triangle
      omega
  have h2_aux : ∀ d ≤ p.length, T.dist (p.getVert (p.length - d)) b ≤ d := by
    intro d hd
    induction d with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hidx : p.length - (k + 1) + 1 = p.length - k := by omega
      have hadj : T.Adj (p.getVert (p.length - (k + 1))) (p.getVert (p.length - k)) := by
        rw [← hidx]
        exact p.adj_getVert_succ (by omega)
      have hstep : T.dist (p.getVert (p.length - (k + 1))) (p.getVert (p.length - k)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist (p.getVert (p.length - (k + 1))) b ≤
          T.dist (p.getVert (p.length - (k + 1))) (p.getVert (p.length - k)) +
            T.dist (p.getVert (p.length - k)) b :=
        hT.connected.dist_triangle
      omega
  have h2 : T.dist (p.getVert i) b ≤ p.length - i := by
    have := h2_aux (p.length - i) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hi'] at this
  have hsum : T.dist a (p.getVert i) + T.dist (p.getVert i) b = T.dist a b :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support i)
  dsimp only [p] at hlen h1 h2 hsum ⊢
  omega

/-- Helper: if `a` is an ancestor of `b` in `(T, r)`, then the level along `hT.uniquePath a b`
increases by `1` at every step: `lev(p.getVert i) = lev(a) + i`. -/
private theorem treeLevel_getVert_of_isAncestor (hT : T.IsTree) {r a b : V}
    (hab : hT.IsAncestor r a b) {i : ℕ} (hi : i ≤ (hT.uniquePath a b).length) :
    treeLevel T r ((hT.uniquePath a b).getVert i) = treeLevel T r a + i := by
  have hlen : (hT.uniquePath a b).length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hdi := (dist_getVert_uniquePath_eq hT a b (i := i) (by omega)).1
  have hmem : (hT.uniquePath a b).getVert i ∈ (hT.uniquePath a b).support :=
    (hT.uniquePath a b).getVert_mem_support i
  have hsplit := hT.uniquePath_append_of_mem_support hab
  have hmem_rb : (hT.uniquePath a b).getVert i ∈ (hT.uniquePath r b).support := by
    rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hmem
  have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hab
  have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
  have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem_rb
  rw [treeLevel_eq, treeLevel_eq]
  omega

/-- Helper: if `a` is an ancestor of `b` in `(T, r)`, then `hT.uniquePath a b` is strictly
increasing in `treeLevel T r`. -/
private theorem monotone_inc_of_isAncestor (hT : T.IsTree) {r a b : V}
    (hab : hT.IsAncestor r a b) :
    ∀ i : ℕ, i < (hT.uniquePath a b).length →
      treeLevel T r ((hT.uniquePath a b).getVert i) <
        treeLevel T r ((hT.uniquePath a b).getVert (i + 1)) := by
  intro i hi
  rw [treeLevel_getVert_of_isAncestor hT hab (by omega),
    treeLevel_getVert_of_isAncestor hT hab (by omega)]
  omega

/-- Helper: if `a` is an ancestor of `b` in `(T, r)`, then `hT.uniquePath b a` is strictly
decreasing in `treeLevel T r`. -/
private theorem monotone_dec_of_isAncestor (hT : T.IsTree) {r a b : V}
    (hab : hT.IsAncestor r a b) :
    ∀ i : ℕ, i < (hT.uniquePath b a).length →
      treeLevel T r ((hT.uniquePath b a).getVert (i + 1)) <
        treeLevel T r ((hT.uniquePath b a).getVert i) := by
  intro i hi
  have hrev : hT.uniquePath b a = (hT.uniquePath a b).reverse :=
    (hT.uniquePath_reverse a b).symm
  have hlen : (hT.uniquePath b a).length = (hT.uniquePath a b).length := by
    rw [hrev, SimpleGraph.Walk.length_reverse]
  rw [hrev, SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse]
  rw [treeLevel_getVert_of_isAncestor hT hab (by omega),
    treeLevel_getVert_of_isAncestor hT hab (by omega)]
  omega

/-- **Proposition 6.4**: in a rooted tree `(T, r)`, every simple
path is either monotone or decomposes as the concatenation of two monotone simple paths. -/
theorem tree_path_monotone_or_split (hT : T.IsTree) (r : V) {u v : V} (p : T.Walk u v)
    (hp : p.IsPath) :
    IsMonotonePath T r p ∨
      ∃ (w : V) (p₁ : T.Walk u w) (p₂ : T.Walk w v),
        p = p₁.append p₂ ∧ IsMonotonePath T r p₁ ∧ IsMonotonePath T r p₂ := by
  have hpeq : p = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hp
  obtain ⟨hwu, hwv, -⟩ := treeLCA_spec hT r u v
  refine Or.inr ⟨treeLCA hT r u v, hT.uniquePath u (treeLCA hT r u v),
    hT.uniquePath (treeLCA hT r u v) v, ?_, ?_, ?_⟩
  · rw [hpeq]
    exact uniquePath_eq_append_treeLCA hT r u v
  · exact ⟨hT.uniquePath_isPath _ _, Or.inr (monotone_dec_of_isAncestor hT hwu)⟩
  · exact ⟨hT.uniquePath_isPath _ _, Or.inl (monotone_inc_of_isAncestor hT hwv)⟩

/-- **Proposition 6.4** (`\label{prop:at-most-1-turnpt}`, turning-point form): every simple path in
a rooted tree has at most one turning-point (which, when present, occurs uniquely at the lowest
common ancestor `treeLCA hT r u v`). -/
theorem tree_turningPoint_unique (hT : T.IsTree) (r : V) {u v : V} {p : T.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : IsTurningPoint T r p i) (hj : IsTurningPoint T r p j) :
    i = j := by
  have hpeq : p = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hp
  subst hpeq
  obtain ⟨hwu, hwv, -⟩ := treeLCA_spec hT r u v
  set w := treeLCA hT r u v
  let p₁ := hT.uniquePath u w
  let p₂ := hT.uniquePath w v
  have hsplit : hT.uniquePath u v = p₁.append p₂ := uniquePath_eq_append_treeLCA hT r u v
  have hstep : ∀ t : ℕ, IsTurningPoint T r (p₁.append p₂) t → t = p₁.length := by
    intro t ⟨ht0, htlen, hprev, hnext⟩
    rw [SimpleGraph.Walk.length_append] at htlen
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `t < p₁.length`: `t` and `t + 1` both lie on `p₁`, where `treeLevel` strictly decreases.
      have hdec := monotone_dec_of_isAncestor hT hwu t hlt
      have hv1 : (p₁.append p₂).getVert t = p₁.getVert t := by
        rw [SimpleGraph.Walk.getVert_append]
        simp [hlt]
      have hv2 : (p₁.append p₂).getVert (t + 1) = p₁.getVert (t + 1) := by
        by_cases hlt1 : t + 1 < p₁.length
        · rw [SimpleGraph.Walk.getVert_append]
          simp [hlt1]
        · have heq1 : t + 1 = p₁.length := by omega
          rw [SimpleGraph.Walk.getVert_append, heq1]
          simp
      rw [hv1, hv2] at hnext
      dsimp only [p₁] at hnext
      omega
    · -- `t > p₁.length`: `t - 1` and `t` both lie on `p₂`, where `treeLevel` strictly increases.
      have ht_p2 : t - 1 - p₁.length < (hT.uniquePath w v).length := by
        change t - 1 - p₁.length < p₂.length
        omega
      have hinc := monotone_inc_of_isAncestor hT hwv (t - 1 - p₁.length) ht_p2
      have hv1 : (p₁.append p₂).getVert (t - 1) = p₂.getVert (t - 1 - p₁.length) := by
        rw [SimpleGraph.Walk.getVert_append]
        simp [show ¬ t - 1 < p₁.length by omega]
      have hv2 : (p₁.append p₂).getVert t = p₂.getVert (t - p₁.length) := by
        rw [SimpleGraph.Walk.getVert_append]
        simp [show ¬ t < p₁.length by omega]
      have hidx : t - 1 - p₁.length + 1 = t - p₁.length := by omega
      rw [hidx] at hinc
      rw [hv1, hv2] at hprev
      dsimp only [p₂] at hprev
      omega
  rw [hsplit] at hi hj
  exact (hstep i hi).trans (hstep j hj).symm

end RootedTreePaths

/-! ### Section 6.2: Outward-Contraction Partition and Quotient-Tree LCA Identity -/

section OutwardContractionDef

variable {V : Type*} {T : SimpleGraph V}

/-- The downward neighborhood `N_↓(v) = {u | T.Adj v u ∧ lev(v) < lev(u)}` of a vertex `v` in a
rooted tree `(T, r)` (Definition 6.6). -/
def outwardChildren (T : SimpleGraph V) (r v : V) : Set V :=
  {u : V | T.Adj v u ∧ treeLevel T r v < treeLevel T r u}

/-- In a rooted tree `(T, r)`, `outwardChildren T r v` coincides with `hT.children r v`. -/
theorem outwardChildren_eq_children (hT : T.IsTree) (r v : V) :
    outwardChildren T r v = hT.children r v := by
  ext u
  rw [outwardChildren, Set.mem_ofPred_eq, hT.mem_children_iff]
  constructor
  · rintro ⟨hadj, hlt⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hvu | huv
    · exact hvu
    · have hlen := (hT.isChild_iff_adj_and_dist_eq.mp huv).2
      rw [treeLevel_eq, treeLevel_eq] at hlt
      omega
  · intro hchild
    have ⟨hadj, hlen⟩ := hT.isChild_iff_adj_and_dist_eq.mp hchild
    exact ⟨hadj, by rw [treeLevel_eq, treeLevel_eq]; omega⟩

/-- The canonical even-level representative of a vertex `v` under outward-contraction of `(T, r)`:
`v` itself if `lev(v)` is even, or `hT.treeParent r v` if `lev(v)` is odd. -/
noncomputable def outwardRep (hT : T.IsTree) (r v : V) : V := by
  classical
  exact if Even (treeLevel T r v) then v else hT.treeParent r v

/-- `outwardRep hT r v` equals `v` when `lev(v)` is even. -/
theorem outwardRep_of_even (hT : T.IsTree) {r v : V} (hv : Even (treeLevel T r v)) :
    outwardRep hT r v = v := by
  classical
  simp [outwardRep, hv]

/-- `outwardRep hT r v` equals `hT.treeParent r v` when `lev(v)` is odd. -/
theorem outwardRep_of_not_even (hT : T.IsTree) {r v : V} (hv : ¬ Even (treeLevel T r v)) :
    outwardRep hT r v = hT.treeParent r v := by
  classical
  simp [outwardRep, hv]

/-- `outwardRep hT r v` always has level `2 * (T.dist r v / 2)` (hence even level). -/
theorem dist_root_outwardRep (hT : T.IsTree) (r v : V) :
    T.dist r (outwardRep hT r v) = 2 * (T.dist r v / 2) := by
  by_cases hev : Even (treeLevel T r v)
  · rw [outwardRep_of_even hT hev]
    rw [treeLevel_eq] at hev
    obtain ⟨m, hm⟩ := hev
    omega
  · rw [outwardRep_of_not_even hT hev]
    have hne : v ≠ r := by
      rintro rfl
      exact hev ⟨0, by simp [treeLevel_eq]⟩
    have hlen : T.dist r (hT.treeParent r v) + 1 = T.dist r v := by
      simpa [SimpleGraph.vertexLength_def] using hT.vertexLength_treeParent_add_one hne
    rw [treeLevel_eq] at hev
    have hmod : T.dist r v % 2 = 1 := by
      rcases Nat.even_or_odd (T.dist r v) with h | ⟨m, hm⟩
      · exact absurd h hev
      · omega
    omega

/-- `outwardRep hT r v` always has even level. -/
theorem even_treeLevel_outwardRep (hT : T.IsTree) (r v : V) :
    Even (treeLevel T r (outwardRep hT r v)) := by
  rw [treeLevel_eq, dist_root_outwardRep]
  exact ⟨T.dist r v / 2, by omega⟩

/-- `outwardRep` is idempotent. -/
theorem outwardRep_idem (hT : T.IsTree) (r v : V) :
    outwardRep hT r (outwardRep hT r v) = outwardRep hT r v :=
  outwardRep_of_even hT (even_treeLevel_outwardRep hT r v)

/-- Either `v = outwardRep hT r v` or `T.Adj (outwardRep hT r v) v`. -/
theorem eq_or_adj_outwardRep (hT : T.IsTree) (r v : V) :
    v = outwardRep hT r v ∨ T.Adj (outwardRep hT r v) v := by
  by_cases hev : Even (treeLevel T r v)
  · exact Or.inl (outwardRep_of_even hT hev).symm
  · have hne : v ≠ r := by
      rintro rfl
      exact hev ⟨0, by simp [treeLevel_eq]⟩
    rw [outwardRep_of_not_even hT hev]
    exact Or.inr (hT.adj_treeParent hne)

/-- **Definition 6.6**: the outward-contraction partition of a
tree `T` with designated root `r`. -/
noncomputable def outwardContractionPartition (hT : T.IsTree) (r : V) : GraphPartition T where
  toSetoid := Setoid.ker (outwardRep hT r)
  connected_classes := by
    intro v
    have hrep_in : outwardRep hT r v ∈ {x : V | (Setoid.ker (outwardRep hT r)).r x v} :=
      outwardRep_idem hT r v
    have : Nonempty {x : V // x ∈ {x : V | (Setoid.ker (outwardRep hT r)).r x v}} :=
      ⟨⟨outwardRep hT r v, hrep_in⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hreach : ∀ z : {x : V // x ∈ {x : V | (Setoid.ker (outwardRep hT r)).r x v}},
        (T.induce {x : V | (Setoid.ker (outwardRep hT r)).r x v}).Reachable
          ⟨outwardRep hT r v, hrep_in⟩ z := by
      intro ⟨z, hz⟩
      have hzeq : outwardRep hT r z = outwardRep hT r v := hz
      rcases eq_or_adj_outwardRep hT r z with h1 | h2
      · have hsub : (⟨outwardRep hT r v, hrep_in⟩ : {x : V // _}) = ⟨z, hz⟩ :=
          Subtype.ext (hzeq.symm.trans h1.symm)
        rw [hsub]
      · rw [hzeq] at h2
        exact SimpleGraph.Adj.reachable h2
    exact (hreach x).symm.trans (hreach y)

/-- Equality of outward-contraction projections is equality of `outwardRep`. -/
theorem outwardContraction_proj_eq_iff (hT : T.IsTree) (r x y : V) :
    (outwardContractionPartition hT r).proj x = (outwardContractionPartition hT r).proj y ↔
      outwardRep hT r x = outwardRep hT r y :=
  (outwardContractionPartition hT r).proj_eq_iff

/-- Every vertex projects to the same super-vertex as its even-level representative. -/
theorem outwardContraction_proj_outwardRep (hT : T.IsTree) (r v : V) :
    (outwardContractionPartition hT r).proj (outwardRep hT r v) =
      (outwardContractionPartition hT r).proj v :=
  (outwardContraction_proj_eq_iff hT r _ _).mpr (outwardRep_idem hT r v)

/-- **Definition 6.6** super-vertex characterization: for every even-level vertex `v`, the
outward-contraction super-vertex containing `v` is precisely `{v} ∪ N_↓(v)`. -/
theorem outwardContractionPartition_superVertex_eq (hT : T.IsTree) {r v : V}
    (hv : Even (treeLevel T r v)) :
    (outwardContractionPartition hT r).superVertex
      ((outwardContractionPartition hT r).proj v) = {v} ∪ outwardChildren T r v := by
  ext u
  rw [(outwardContractionPartition hT r).mem_superVertex_iff, outwardContraction_proj_eq_iff,
    outwardRep_of_even hT hv, outwardChildren_eq_children hT, Set.mem_union,
    Set.mem_singleton_iff, hT.mem_children_iff]
  constructor
  · intro hrep
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hodd : ¬ Even (treeLevel T r u) := by
        intro hev
        rw [outwardRep_of_even hT hev] at hrep
        exact huv hrep
      have hne : u ≠ r := by
        rintro rfl
        exact hodd ⟨0, by simp [treeLevel_eq]⟩
      rw [outwardRep_of_not_even hT hodd] at hrep
      exact hrep ▸ hT.isChild_treeParent hne
  · rintro (rfl | hchild)
    · exact outwardRep_of_even hT hv
    · have hlen := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
      have hodd : ¬ Even (treeLevel T r u) := by
        rw [treeLevel_eq] at hv ⊢
        obtain ⟨m, hm⟩ := hv
        rintro ⟨k, hk⟩
        omega
      rw [outwardRep_of_not_even hT hodd]
      exact hT.isAncestor_treeParent_of_isChild hchild

/-- Every outward-contraction partition is `2`-sharp (Section 6, line 760). -/
theorem outwardContractionPartition_isSharp (hT : T.IsTree) (r : V) :
    (outwardContractionPartition hT r).IsSharp 2 := by
  let P := outwardContractionPartition hT r
  rw [P.isSharp_iff]
  intro X
  have hconn := P.connected_induce_superVertex X
  have hedi : (T.induce (P.superVertex X)).ediam ≤ (2 : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro ⟨x, hx⟩ ⟨y, hy⟩
    rw [← (hconn ⟨x, hx⟩ ⟨y, hy⟩).coe_dist_eq_edist]
    have hxy : outwardRep hT r x = outwardRep hT r y :=
      (outwardContraction_proj_eq_iff hT r x y).mp
        ((P.mem_superVertex_iff.mp hx).trans (P.mem_superVertex_iff.mp hy).symm)
    set rep := outwardRep hT r x
    have hrep_mem : rep ∈ P.superVertex X := by
      rw [P.mem_superVertex_iff]
      exact (outwardContraction_proj_outwardRep hT r x).trans (P.mem_superVertex_iff.mp hx)
    have hdx : (T.induce (P.superVertex X)).dist ⟨x, hx⟩ ⟨rep, hrep_mem⟩ ≤ 1 := by
      rcases eq_or_adj_outwardRep hT r x with h1 | h2
      · have heq : (⟨x, hx⟩ : {z : V // _}) = ⟨rep, hrep_mem⟩ := Subtype.ext h1
        rw [heq, SimpleGraph.dist_self]
        omega
      · have hadj_ind : (T.induce (P.superVertex X)).Adj ⟨x, hx⟩ ⟨rep, hrep_mem⟩ := h2.symm
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ind).le
    have hdy : (T.induce (P.superVertex X)).dist ⟨rep, hrep_mem⟩ ⟨y, hy⟩ ≤ 1 := by
      rcases eq_or_adj_outwardRep hT r y with h1 | h2
      · have heq : (⟨rep, hrep_mem⟩ : {z : V // _}) = ⟨y, hy⟩ :=
          Subtype.ext (hxy.trans h1.symm)
        rw [heq, SimpleGraph.dist_self]
        omega
      · rw [← hxy] at h2
        have hadj_ind : (T.induce (P.superVertex X)).Adj ⟨rep, hrep_mem⟩ ⟨y, hy⟩ := h2
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ind).le
    have htri := hconn.dist_triangle (u := ⟨x, hx⟩) (v := ⟨rep, hrep_mem⟩) (w := ⟨y, hy⟩)
    exact_mod_cast (show (T.induce (P.superVertex X)).dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ 2 by omega)
  have hne : (T.induce (P.superVertex X)).ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hedi
  rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.diam, ENat.natCast_toNat hne]
  exact hedi

/-- Every outward-contraction partition is `0`-coarse (Section 6, line 760). -/
theorem outwardContractionPartition_isCoarse (hT : T.IsTree) (r : V) :
    (outwardContractionPartition hT r).IsCoarse 0 := by
  rw [GraphPartition.isCoarse_iff]
  intro X
  exact Nat.zero_le _

/-- Every edge of `Q = (outwardContractionPartition hT r).partitionGraph` connects two
super-vertices whose even-level representatives differ in `T`-level by exactly `2`. -/
theorem outwardContraction_adj_dist_diff (hT : T.IsTree) (r : V) {x y : V}
    (hadj : (outwardContractionPartition hT r).partitionGraph.Adj
      ((outwardContractionPartition hT r).proj x)
      ((outwardContractionPartition hT r).proj y)) :
    T.dist r (outwardRep hT r x) + 2 = T.dist r (outwardRep hT r y) ∨
    T.dist r (outwardRep hT r y) + 2 = T.dist r (outwardRep hT r x) := by
  obtain ⟨hne, a, ha, b, hb, hab⟩ :=
    (outwardContractionPartition hT r).partitionGraph_adj_iff.mp hadj
  have hax : outwardRep hT r a = outwardRep hT r x :=
    (outwardContraction_proj_eq_iff hT r a x).mp
      ((outwardContractionPartition hT r).mem_superVertex_iff.mp ha)
  have hby : outwardRep hT r b = outwardRep hT r y :=
    (outwardContraction_proj_eq_iff hT r b y).mp
      ((outwardContractionPartition hT r).mem_superVertex_iff.mp hb)
  rw [← hax, ← hby]
  have hne_rep : outwardRep hT r a ≠ outwardRep hT r b := by
    intro heq
    exact hne ((outwardContraction_proj_eq_iff hT r x y).mpr (hax.symm.trans (heq.trans hby)))
  have hda := dist_root_outwardRep hT r a
  have hdb := dist_root_outwardRep hT r b
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hab with hchild | hchild
  · have hlen := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    by_cases heva : Even (treeLevel T r a)
    · exfalso
      have hodd : ¬ Even (treeLevel T r b) := by
        rw [treeLevel_eq] at heva ⊢
        obtain ⟨m, hm⟩ := heva
        rintro ⟨k, hk⟩
        omega
      have hrep_b : outwardRep hT r b = a := by
        rw [outwardRep_of_not_even hT hodd]
        exact hT.isAncestor_treeParent_of_isChild hchild
      rw [outwardRep_of_even hT heva, hrep_b] at hne_rep
      exact hne_rep rfl
    · left
      rw [treeLevel_eq] at heva
      have hmod : T.dist r a % 2 = 1 := by
        rcases Nat.even_or_odd (T.dist r a) with h | ⟨m, hm⟩
        · exact absurd h heva
        · omega
      omega
  · have hlen := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    by_cases hevb : Even (treeLevel T r b)
    · exfalso
      have hodd : ¬ Even (treeLevel T r a) := by
        rw [treeLevel_eq] at hevb ⊢
        obtain ⟨m, hm⟩ := hevb
        rintro ⟨k, hk⟩
        omega
      have hrep_a : outwardRep hT r a = b := by
        rw [outwardRep_of_not_even hT hodd]
        exact hT.isAncestor_treeParent_of_isChild hchild
      rw [outwardRep_of_even hT hevb, hrep_a] at hne_rep
      exact hne_rep rfl
    · right
      rw [treeLevel_eq] at hevb
      have hmod : T.dist r b % 2 = 1 := by
        rcases Nat.even_or_odd (T.dist r b) with h | ⟨m, hm⟩
        · exact absurd h hevb
        · omega
      omega

/-- Root distance in the outward-contraction tree `Q` satisfies
`Q.dist (P.proj r) (P.proj v) = T.dist r v / 2`. -/
theorem outwardContraction_dist_root (hT : T.IsTree) (r v : V) :
    (outwardContractionPartition hT r).partitionGraph.dist
      ((outwardContractionPartition hT r).proj r)
      ((outwardContractionPartition hT r).proj v) = T.dist r v / 2 := by
  let P := outwardContractionPartition hT r
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  apply le_antisymm
  · -- Upper bound by induction on `m = T.dist r v / 2`.
    suffices h : ∀ (m : ℕ) (u : V), T.dist r u / 2 = m → Q.dist (P.proj r) (P.proj u) ≤ m by
      exact h (T.dist r v / 2) v rfl
    intro m
    induction m with
    | zero =>
      intro u hu
      have hrep_dist : T.dist r (outwardRep hT r u) = 0 := by
        rw [dist_root_outwardRep]
        omega
      have hrep_eq : outwardRep hT r u = r :=
        (hT.connected.dist_eq_zero_iff.mp hrep_dist).symm
      have hproj : P.proj u = P.proj r :=
        (outwardContraction_proj_eq_iff hT r u r).mpr
          (hrep_eq.trans (outwardRep_of_even hT ⟨0, by simp [treeLevel_eq]⟩).symm)
      rw [hproj, SimpleGraph.dist_self]
    | succ k ih =>
      intro u hu
      let w := outwardRep hT r u
      have hdw : T.dist r w = 2 * (k + 1) := by
        rw [dist_root_outwardRep]
        omega
      have hw_ne : w ≠ r := by
        intro hwr
        rw [hwr, SimpleGraph.dist_self] at hdw
        omega
      let p₁ := hT.treeParent r w
      have hp₁_dist : T.dist r p₁ = 2 * k + 1 := by
        have h : T.dist r p₁ + 1 = T.dist r w := by
          simpa [SimpleGraph.vertexLength_def] using hT.vertexLength_treeParent_add_one hw_ne
        omega
      have hp₁_ne : p₁ ≠ r := by
        intro hp1r
        rw [hp1r, SimpleGraph.dist_self] at hp₁_dist
        omega
      let p₂ := hT.treeParent r p₁
      have hp₂_dist : T.dist r p₂ = 2 * k := by
        have h : T.dist r p₂ + 1 = T.dist r p₁ := by
          simpa [SimpleGraph.vertexLength_def] using hT.vertexLength_treeParent_add_one hp₁_ne
        omega
      have hih : Q.dist (P.proj r) (P.proj p₂) ≤ k := ih p₂ (by omega)
      have hstep : Q.dist (P.proj p₂) (P.proj w) ≤ 1 := by
        have hp₁_proj : P.proj p₁ = P.proj p₂ := by
          rw [outwardContraction_proj_eq_iff]
          have hodd : ¬ Even (treeLevel T r p₁) := by
            rw [treeLevel_eq]
            rintro ⟨t, ht⟩
            omega
          have hev : Even (treeLevel T r p₂) := ⟨k, by rw [treeLevel_eq]; omega⟩
          rw [outwardRep_of_not_even hT hodd, outwardRep_of_even hT hev]
        rw [← hp₁_proj]
        have hle : Q.dist (P.proj p₁) (P.proj w) ≤ T.dist p₁ w :=
          P.dist_partitionGraph_le hT.connected p₁ w
        have h1 : T.dist p₁ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hT.adj_treeParent hw_ne)
        omega
      have hproj_w : P.proj w = P.proj u := outwardContraction_proj_outwardRep hT r u
      have htri : Q.dist (P.proj r) (P.proj w) ≤
          Q.dist (P.proj r) (P.proj p₂) + Q.dist (P.proj p₂) (P.proj w) :=
        hQ.connected.dist_triangle
      rw [← hproj_w]
      omega
  · -- Lower bound: every step in `Q` changes `T.dist r (outwardRep ·) / 2` by at most `1`.
    obtain ⟨w, hw⟩ := hQ.connected.exists_walk_length_eq_dist (P.proj r) (P.proj v)
    rw [← hw]
    suffices hwalk : ∀ {X Y : Quotient P.toSetoid} (q : Q.Walk X Y) (a b : V),
        P.proj a = X → P.proj b = Y → T.dist r b / 2 ≤ T.dist r a / 2 + q.length by
      have h := hwalk w r v rfl rfl
      simp only [SimpleGraph.dist_self, Nat.zero_div, zero_add] at h
      exact h
    intro X Y q
    induction q with
    | nil =>
      intro a b ha hb
      have hrep : outwardRep hT r a = outwardRep hT r b :=
        (outwardContraction_proj_eq_iff hT r a b).mp (ha.trans hb.symm)
      have hda := dist_root_outwardRep hT r a
      have hdb := dist_root_outwardRep hT r b
      rw [hrep] at hda
      omega
    | cons hadj rest ih =>
      rename_i A B C
      intro a b ha hb
      obtain ⟨c, hc⟩ := P.proj_surjective B
      have hadj' : Q.Adj (P.proj a) (P.proj c) := by rwa [ha, hc]
      have hdiff := outwardContraction_adj_dist_diff hT r hadj'
      have hda := dist_root_outwardRep hT r a
      have hdc := dist_root_outwardRep hT r c
      have hrest := ih c b hc hb
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Ancestor preservation: if `u` is an ancestor of `v` in `(T, r)`, then `P.proj u` is an
ancestor of `P.proj v` in `(Q, P.proj r)`. -/
theorem outwardContraction_isAncestor_proj (hT : T.IsTree) {r u v : V}
    (huv : hT.IsAncestor r u v) :
    ((outwardContractionPartition hT r).isTree_partitionGraph hT).IsAncestor
      ((outwardContractionPartition hT r).proj r)
      ((outwardContractionPartition hT r).proj u)
      ((outwardContractionPartition hT r).proj v) := by
  let P := outwardContractionPartition hT r
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  rw [hQ.isAncestor_iff_dist_add_dist_eq]
  have hdu : Q.dist (P.proj r) (P.proj u) = T.dist r u / 2 := outwardContraction_dist_root hT r u
  have hdv : Q.dist (P.proj r) (P.proj v) = T.dist r v / 2 := outwardContraction_dist_root hT r v
  have htri : Q.dist (P.proj r) (P.proj v) ≤
      Q.dist (P.proj r) (P.proj u) + Q.dist (P.proj u) (P.proj v) :=
    hQ.connected.dist_triangle
  have hle : Q.dist (P.proj u) (P.proj v) ≤ T.dist r v / 2 - T.dist r u / 2 := by
    suffices h : ∀ (d : ℕ) (w : V), hT.IsAncestor r u w → T.dist u w = d →
        Q.dist (P.proj u) (P.proj w) ≤ T.dist r w / 2 - T.dist r u / 2 by
      exact h (T.dist u v) v huv rfl
    intro d
    induction d with
    | zero =>
      intro w _ h0
      have heq : u = w := hT.connected.dist_eq_zero_iff.mp h0
      subst heq
      simp
    | succ k ih =>
      intro w huw hdw
      have hruw : T.dist r u + T.dist u w = T.dist r w :=
        hT.isAncestor_iff_dist_add_dist_eq.mp huw
      have hw_ne_r : w ≠ r := by
        intro hwr
        rw [hwr] at hruw hdw
        rw [SimpleGraph.dist_self] at hruw
        omega
      have hw_ne_u : w ≠ u := by
        intro hwu
        rw [hwu, SimpleGraph.dist_self] at hdw
        omega
      let p := hT.treeParent r w
      have hup : hT.IsAncestor r u p := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hw_ne_r).mp huw with heq | hanc
        · exact absurd heq.symm hw_ne_u
        · exact hanc
      have hrp : T.dist r p + 1 = T.dist r w := by
        simpa [SimpleGraph.vertexLength_def] using hT.vertexLength_treeParent_add_one hw_ne_r
      have hrup : T.dist r u + T.dist u p = T.dist r p :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hup
      have hih := ih p hup (by omega)
      by_cases hev : Even (treeLevel T r w)
      · have hstep : Q.dist (P.proj p) (P.proj w) ≤ 1 := by
          have h1 : Q.dist (P.proj p) (P.proj w) ≤ T.dist p w :=
            P.dist_partitionGraph_le hT.connected p w
          have h2 : T.dist p w = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr (hT.adj_treeParent hw_ne_r)
          omega
        have htri' : Q.dist (P.proj u) (P.proj w) ≤
            Q.dist (P.proj u) (P.proj p) + Q.dist (P.proj p) (P.proj w) :=
          hQ.connected.dist_triangle
        rw [treeLevel_eq] at hev
        obtain ⟨m, hm⟩ := hev
        omega
      · have hproj_eq : P.proj w = P.proj p := by
          rw [outwardContraction_proj_eq_iff, outwardRep_of_not_even hT hev]
          have hevp : Even (treeLevel T r p) := by
            rw [treeLevel_eq] at hev ⊢
            rcases Nat.even_or_odd (T.dist r w) with h | ⟨m, hm⟩
            · exact absurd h hev
            · exact ⟨m, by omega⟩
          exact (outwardRep_of_even hT hevp).symm
        rw [hproj_eq]
        rw [treeLevel_eq] at hev
        rcases Nat.even_or_odd (T.dist r w) with h | ⟨m, hm⟩
        · exact absurd h hev
        · omega
  have hle_dist : T.dist r u ≤ T.dist r v := by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp huv
    omega
  change Q.dist (P.proj r) (P.proj u) + Q.dist (P.proj u) (P.proj v) =
    Q.dist (P.proj r) (P.proj v)
  omega

/-- Reverse ancestor lifting: if `w` has even level and `P.proj w` is an ancestor of `P.proj x` in
`(Q, P.proj r)`, then `w` is an ancestor of `x` in `(T, r)`. -/
theorem isAncestor_of_outwardContraction_isAncestor (hT : T.IsTree) {r w x : V}
    (hw : Even (treeLevel T r w))
    (hanc : ((outwardContractionPartition hT r).isTree_partitionGraph hT).IsAncestor
      ((outwardContractionPartition hT r).proj r)
      ((outwardContractionPartition hT r).proj w)
      ((outwardContractionPartition hT r).proj x)) :
    hT.IsAncestor r w x := by
  let P := outwardContractionPartition hT r
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  have hdw_le_dx : T.dist r w ≤ T.dist r x := by
    have h1 : Q.dist (P.proj r) (P.proj w) + Q.dist (P.proj w) (P.proj x) =
        Q.dist (P.proj r) (P.proj x) := hQ.isAncestor_iff_dist_add_dist_eq.mp hanc
    have h2 : Q.dist (P.proj r) (P.proj w) = T.dist r w / 2 := outwardContraction_dist_root hT r w
    have h3 : Q.dist (P.proj r) (P.proj x) = T.dist r x / 2 := outwardContraction_dist_root hT r x
    rw [treeLevel_eq] at hw
    obtain ⟨m, hm⟩ := hw
    omega
  let a := (hT.uniquePath r x).getVert (T.dist r w)
  have hax : hT.IsAncestor r a x := (hT.uniquePath r x).getVert_mem_support (T.dist r w)
  have hda : T.dist r a = T.dist r w :=
    (dist_getVert_uniquePath_eq hT r x (i := T.dist r w) hdw_le_dx).1
  have ha_anc_Q : hQ.IsAncestor (P.proj r) (P.proj a) (P.proj x) :=
    outwardContraction_isAncestor_proj hT hax
  have hdist_Q : Q.dist (P.proj r) (P.proj a) = Q.dist (P.proj r) (P.proj w) := by
    rw [outwardContraction_dist_root hT r a, outwardContraction_dist_root hT r w, hda]
  have ha_anc_w : hQ.IsAncestor (P.proj r) (P.proj a) (P.proj w) :=
    isAncestor_of_isAncestor_of_dist_le hQ ha_anc_Q hanc hdist_Q.le
  have hproj_eq : P.proj a = P.proj w := by
    have h1 := hQ.isAncestor_iff_dist_add_dist_eq.mp ha_anc_w
    have h0 : Q.dist (P.proj a) (P.proj w) = 0 := by omega
    exact hQ.connected.dist_eq_zero_iff.mp h0
  have ha_ev : Even (treeLevel T r a) := by
    rw [treeLevel_eq, hda]
    exact hw
  have haw : a = w := by
    have h := (outwardContraction_proj_eq_iff hT r a w).mp hproj_eq
    rw [outwardRep_of_even hT ha_ev, outwardRep_of_even hT hw] at h
    exact h
  exact haw ▸ hax

/-- Exact LCA correspondence between `(T, r)` and its outward-contraction tree `(Q, P.proj r)`:
`treeLCA hQ (P.proj r) (P.proj x) (P.proj y) = P.proj (treeLCA hT r x y)`. -/
theorem outwardContraction_treeLCA (hT : T.IsTree) (r x y : V) :
    treeLCA ((outwardContractionPartition hT r).isTree_partitionGraph hT)
      ((outwardContractionPartition hT r).proj r)
      ((outwardContractionPartition hT r).proj x)
      ((outwardContractionPartition hT r).proj y) =
      (outwardContractionPartition hT r).proj (treeLCA hT r x y) := by
  let P := outwardContractionPartition hT r
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  set u := treeLCA hT r x y
  set W := treeLCA hQ (P.proj r) (P.proj x) (P.proj y)
  obtain ⟨hux, huy, humax⟩ := treeLCA_spec hT r x y
  obtain ⟨hWx, hWy, hWmax⟩ := treeLCA_spec hQ (P.proj r) (P.proj x) (P.proj y)
  have hu_anc_W : hQ.IsAncestor (P.proj r) (P.proj u) W :=
    isAncestor_treeLCA_of_isAncestor hQ
      (outwardContraction_isAncestor_proj hT hux)
      (outwardContraction_isAncestor_proj hT huy)
  obtain ⟨w₀, hw₀⟩ := P.proj_surjective W
  let w := outwardRep hT r w₀
  have hw_proj : P.proj w = W := (outwardContraction_proj_outwardRep hT r w₀).trans hw₀
  have hw_ev : Even (treeLevel T r w) := even_treeLevel_outwardRep hT r w₀
  have hwx : hT.IsAncestor r w x :=
    isAncestor_of_outwardContraction_isAncestor hT hw_ev (hw_proj.symm ▸ hWx)
  have hwy : hT.IsAncestor r w y :=
    isAncestor_of_outwardContraction_isAncestor hT hw_ev (hw_proj.symm ▸ hWy)
  have hdw_le : T.dist r w ≤ T.dist r u := humax w hwx hwy
  have hdist_le : Q.dist (P.proj r) W ≤ Q.dist (P.proj r) (P.proj u) := by
    rw [← hw_proj, outwardContraction_dist_root hT r w, outwardContraction_dist_root hT r u]
    omega
  have h1 := hQ.isAncestor_iff_dist_add_dist_eq.mp hu_anc_W
  have h0 : Q.dist (P.proj u) W = 0 := by omega
  exact (hQ.connected.dist_eq_zero_iff.mp h0).symm

/-- Exact algebraic distance identity for outward-contraction:
`2 * Q.dist (P.proj x) (P.proj y) + T.dist r x % 2 + T.dist r y % 2 =`
`  T.dist x y + 2 * (T.dist r (treeLCA hT r x y) % 2)`. -/
theorem outwardContraction_dist_identity (hT : T.IsTree) (r x y : V) :
    2 * (outwardContractionPartition hT r).partitionGraph.dist
      ((outwardContractionPartition hT r).proj x)
      ((outwardContractionPartition hT r).proj y) +
      T.dist r x % 2 + T.dist r y % 2 =
      T.dist x y + 2 * (T.dist r (treeLCA hT r x y) % 2) := by
  let P := outwardContractionPartition hT r
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  have hQ_lca := dist_add_two_mul_dist_treeLCA hQ (P.proj r) (P.proj x) (P.proj y)
  rw [outwardContraction_treeLCA hT r x y, outwardContraction_dist_root hT r x,
    outwardContraction_dist_root hT r y, outwardContraction_dist_root hT r (treeLCA hT r x y)]
    at hQ_lca
  have hT_lca := dist_add_two_mul_dist_treeLCA hT r x y
  change 2 * Q.dist (P.proj x) (P.proj y) + T.dist r x % 2 + T.dist r y % 2 = _
  omega

end OutwardContractionDef

/-! ### Section 6.3: Proof of Theorem 6.9 -/

section Theorem69

variable {V : Type*} {T : SimpleGraph V}

/-- Helper: in a rooted tree `(T, r)`, if `p` is the parent of `c`, then a vertex `z` lies in
`T.bridgeReachSet c p` iff `c` is an ancestor of `z` in `(T, r)`. -/
private theorem mem_bridgeReachSet_iff_isAncestor_of_isChild (hT : T.IsTree) {r p c : V}
    (hchild : hT.IsChild r p c) (z : V) :
    z ∈ T.bridgeReachSet c p ↔ hT.IsAncestor r c z := by
  have hbr : T.IsBridge s(p, c) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hchild.adj
  have hrc : T.dist r c = T.dist r p + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
  have hr_mem : r ∈ T.bridgeReachSet p c := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c r with h | h
    · exact h
    · have hd := hbr.dist_eq_add_one_add_of_adj hchild.adj (T.self_mem_bridgeReachSet p c) h
      have h1 : T.dist c r = T.dist r c := SimpleGraph.dist_comm
      have h2 : T.dist p r = T.dist r p := SimpleGraph.dist_comm
      simp only [SimpleGraph.dist_self, zero_add] at hd
      omega
  constructor
  · intro hz
    have hd := hbr.dist_eq_add_one_add_of_adj hchild.adj hr_mem hz
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  · intro hanc
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c z with h | h
    · have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
      have hd := hbr.dist_eq_add_one_add_of_adj hchild.adj h (T.self_mem_bridgeReachSet c p)
      simp only [SimpleGraph.dist_self, add_zero] at hd
      have htri : T.dist r z ≤ T.dist r p + T.dist p z := hT.connected.dist_triangle
      have hcomm1 : T.dist z c = T.dist c z := SimpleGraph.dist_comm
      have hcomm2 : T.dist z p = T.dist p z := SimpleGraph.dist_comm
      omega
    · exact h

/-- Helper: if `c` is an ancestor of `z` in `(T, r)` and `c` is NOT an ancestor of `y`, then
`treeLCA hT r z y = treeLCA hT r c y`. -/
private theorem treeLCA_eq_of_isAncestor_not_isAncestor (hT : T.IsTree) {r c z y : V}
    (hcz : hT.IsAncestor r c z) (hnot : ¬ hT.IsAncestor r c y) :
    treeLCA hT r z y = treeLCA hT r c y := by
  obtain ⟨h1z, h1y, h1max⟩ := treeLCA_spec hT r z y
  obtain ⟨h2c, h2y, h2max⟩ := treeLCA_spec hT r c y
  set u₁ := treeLCA hT r z y
  set u₂ := treeLCA hT r c y
  have h2z : hT.IsAncestor r u₂ z := hT.isAncestor_trans h2c hcz
  have hle1 : T.dist r u₂ ≤ T.dist r u₁ := h1max u₂ h2z h2y
  have h1c : hT.IsAncestor r u₁ c := by
    rcases le_total (T.dist r u₁) (T.dist r c) with hle | hge
    · exact isAncestor_of_isAncestor_of_dist_le hT h1z hcz hle
    · exfalso
      have hcu₁ : hT.IsAncestor r c u₁ := isAncestor_of_isAncestor_of_dist_le hT hcz h1z hge
      exact hnot (hT.isAncestor_trans hcu₁ h1y)
  have hle2 : T.dist r u₁ ≤ T.dist r u₂ := h2max u₁ h1c h1y
  have hanc := isAncestor_of_isAncestor_of_dist_le hT h2y h1y hle1
  have hd := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
  have h0 : T.dist u₂ u₁ = 0 := by omega
  exact (hT.connected.dist_eq_zero_iff.mp h0).symm

/-- **Theorem 6.9**: outward-contraction of any finite tree
from any root always produces a partition-tree with center-shift zero. -/
theorem centerShift_outwardContraction_eq_zero [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    centerShift T (outwardContractionPartition hT r).partitionGraph
      (outwardContractionPartition hT r).proj = 0 := by
  let P := outwardContractionPartition hT r
  let Q := P.partitionGraph
  have hQ : Q.IsTree := P.isTree_partitionGraph hT
  have : Nonempty V := hT.connected.nonempty
  have : Nonempty (Quotient P.toSetoid) := ⟨P.proj r⟩
  have hQdiam_ne : Q.ediam ≠ ⊤ := Q.connected_iff_ediam_ne_top.mp hQ.connected
  have hpre_ne : (P.proj ⁻¹' Q.center).Nonempty := by
    obtain ⟨W, hW⟩ := Q.center_nonempty
    obtain ⟨v, rfl⟩ := P.proj_surjective W
    exact ⟨v, hW⟩
  rw [centerShift_eq, setDist_eq_zero_iff_nonempty_inter hT.connected T.center_nonempty hpre_ne]
  have hq_id : ∀ x y : V,
      2 * Q.dist (P.proj x) (P.proj y) + T.dist r x % 2 + T.dist r y % 2 =
        T.dist x y + 2 * (T.dist r (treeLCA hT r x y) % 2) :=
    outwardContraction_dist_identity hT r
  -- To show `P.proj c ∈ Q.center`, it suffices to bound `4 * Q.dist (P.proj c) (P.proj y)`
  -- by `2 * Q.diam + 2` for every `y : V`.
  have hmem_center : ∀ c : V,
      (∀ y : V, 4 * Q.dist (P.proj c) (P.proj y) ≤ 2 * Q.diam + 2) →
      P.proj c ∈ Q.center := by
    intro c hbound
    rw [tree_mem_center_iff_two_mul_eccent_le hQ (P.proj c)]
    obtain ⟨W, hW⟩ := exists_isEccWit Q (P.proj c)
    obtain ⟨y, rfl⟩ := P.proj_surjective W
    have heq := (isEccWit_iff_dist_eq_toNat_eccent hQ.connected).mp hW
    have hb := hbound y
    omega
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Case 1: `T.diam = 2 * k`, unique center `T.center = {c}` on diametral path `a ↝ c ↝ b`.
    obtain ⟨a, b, c, hab, hac, hcb, hc_mem, -, hcenter, hecc⟩ :=
      tree_even_diam_center_spec hT (by omega : T.diam = 2 * k)
    refine ⟨c, by rw [hcenter]; simp, hmem_center c fun y ↦ ?_⟩
    have hdy_le : T.dist c y ≤ k := by
      have h1 := dist_le_toNat_eccent_of_connected hT.connected c y
      rw [hecc c, SimpleGraph.dist_self, add_zero] at h1
      exact h1
    have hq_ab := hq_id a b
    have hq_cy := hq_id c y
    have hdiam_ab : Q.dist (P.proj a) (P.proj b) ≤ Q.diam :=
      SimpleGraph.dist_le_diam hQdiam_ne
    by_cases hc_odd : T.dist r c % 2 = 1
    · -- Subcase 1a: `lev(c)` is odd.
      have hpar_a : (T.dist r a + T.dist r c) % 2 = k % 2 := by
        have h := dist_add_two_mul_dist_treeLCA hT r a c
        omega
      have hpar_b : (T.dist r b + T.dist r c) % 2 = k % 2 := by
        have h := dist_add_two_mul_dist_treeLCA hT r c b
        omega
      omega
    · -- Subcase 1b: `lev(c)` is even.
      have hc_ev : T.dist r c % 2 = 0 := by omega
      by_cases hu_ev : T.dist r (treeLCA hT r c y) % 2 = 0
      · omega
      · -- `lev(u')` is odd where `u' = treeLCA hT r c y`, so `¬ hT.IsAncestor r c y`.
        have hnot_anc_y : ¬ hT.IsAncestor r c y := by
          intro hcy
          obtain ⟨h1c, h1y, h1max⟩ := treeLCA_spec hT r c y
          have hle : T.dist r c ≤ T.dist r (treeLCA hT r c y) :=
            h1max c (hT.isAncestor_refl r c) hcy
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1c
          have h0 : T.dist (treeLCA hT r c y) c = 0 := by omega
          have heq : treeLCA hT r c y = c := hT.connected.dist_eq_zero_iff.mp h0
          rw [heq] at hu_ev
          omega
        have hc_ne_r : c ≠ r := by
          intro hcr
          rw [hcr] at hnot_anc_y
          exact hnot_anc_y (hT.isAncestor_root r y)
        let p := hT.treeParent r c
        have hchild : hT.IsChild r p c := hT.isChild_treeParent hc_ne_r
        have hbr : T.IsBridge s(p, c) :=
          SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hchild.adj
        have hy_p : y ∈ T.bridgeReachSet p c := by
          rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c y with h | h
          · exact h
          · exact absurd ((mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild y).mp h)
              hnot_anc_y
        have hex_z : ∃ z : V, hT.IsAncestor r c z ∧ T.dist c z = k := by
          by_contra hnone
          push Not at hnone
          have ha_p : a ∈ T.bridgeReachSet p c := by
            rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c a with h | h
            · exact h
            · exact absurd ((mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild a).mp h)
                (fun ha ↦ hnone a ha (by rw [SimpleGraph.dist_comm]; exact hac))
          have hb_p : b ∈ T.bridgeReachSet p c := by
            rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c b with h | h
            · exact h
            · exact absurd ((mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild b).mp h)
                (fun hb ↦ hnone b hb hcb)
          have hda := hbr.dist_eq_add_one_add_of_adj hchild.adj ha_p (T.self_mem_bridgeReachSet c p)
          have hdb := hbr.dist_eq_add_one_add_of_adj hchild.adj hb_p (T.self_mem_bridgeReachSet c p)
          simp only [SimpleGraph.dist_self, add_zero] at hda hdb
          have htri : T.dist a b ≤ T.dist a p + T.dist p b := hT.connected.dist_triangle
          have hc1 : T.dist b c = T.dist c b := SimpleGraph.dist_comm
          have hc2 : T.dist b p = T.dist p b := SimpleGraph.dist_comm
          omega
        obtain ⟨z, hcz, hdz⟩ := hex_z
        have hz_cp : z ∈ T.bridgeReachSet c p :=
          (mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild z).mpr hcz
        have hdist_zy : T.dist z y = k + T.dist c y := by
          have h1 := hbr.dist_eq_add_one_add_of_adj hchild.adj hy_p hz_cp
          have h2 := hbr.dist_eq_add_one_add_of_adj hchild.adj hy_p (T.self_mem_bridgeReachSet c p)
          simp only [SimpleGraph.dist_self, add_zero] at h2
          have hc1 : T.dist y z = T.dist z y := SimpleGraph.dist_comm
          have hc2 : T.dist y c = T.dist c y := SimpleGraph.dist_comm
          omega
        have hlca_zy : treeLCA hT r z y = treeLCA hT r c y :=
          treeLCA_eq_of_isAncestor_not_isAncestor hT hcz hnot_anc_y
        have hrz : T.dist r z = T.dist r c + k := by
          have := hT.isAncestor_iff_dist_add_dist_eq.mp hcz
          omega
        have hq_zy := hq_id z y
        rw [hlca_zy, hdist_zy, hrz] at hq_zy
        have hdiam_zy : Q.dist (P.proj z) (P.proj y) ≤ Q.diam :=
          SimpleGraph.dist_le_diam hQdiam_ne
        omega
  · -- Case 2: `T.diam = 2 * k + 1`, center `T.center = {c₁, c₂}` with `T.Adj c₁ c₂`.
    obtain ⟨a, b, c₁, c₂, hab, hadj, hac₁, hc₂b, -, -, -, hcenter, -,
      hbr1_le, hbr2_le, ha_br, hb_br⟩ := tree_odd_diam_center_spec hT hk
    suffices hdir : ∀ (u₁ u₂ a' b' : V),
        hT.IsChild r u₁ u₂ →
        T.dist a' b' = 2 * k + 1 →
        T.dist a' u₁ = k → T.dist u₂ b' = k →
        u₁ ∈ T.center → u₂ ∈ T.center →
        (∀ v ∈ T.bridgeReachSet u₁ u₂, T.dist v u₁ ≤ k) →
        (∀ v ∈ T.bridgeReachSet u₂ u₁, T.dist v u₂ ≤ k) →
        a' ∈ T.bridgeReachSet u₁ u₂ → b' ∈ T.bridgeReachSet u₂ u₁ →
        (T.center ∩ (P.proj ⁻¹' Q.center)).Nonempty by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h12 | h21
      · exact hdir c₁ c₂ a b h12 (by omega) hac₁ hc₂b
          (by rw [hcenter]; simp) (by rw [hcenter]; simp) hbr1_le hbr2_le ha_br hb_br
      · exact hdir c₂ c₁ b a h21
          (by rw [SimpleGraph.dist_comm]; omega)
          (by rw [SimpleGraph.dist_comm]; exact hc₂b)
          (by rw [SimpleGraph.dist_comm]; exact hac₁)
          (by rw [hcenter]; simp) (by rw [hcenter]; simp) hbr2_le hbr1_le hb_br ha_br
    intro u₁ u₂ a' b' hchild hab' hau₁ hu₂b hu₁_mem hu₂_mem hle1 hle2 ha'_br hb'_br
    have hbr : T.IsBridge s(u₁, u₂) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hchild.adj
    have hru₂ : T.dist r u₂ = T.dist r u₁ + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    have hb'_anc2 : hT.IsAncestor r u₂ b' :=
      (mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild b').mp hb'_br
    have hb'_anc1 : hT.IsAncestor r u₁ b' := hT.isAncestor_trans hchild.isAncestor hb'_anc2
    have hrb' : T.dist r b' = T.dist r u₂ + k := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hb'_anc2
      omega
    have hu₁b' : T.dist u₁ b' = k + 1 := by
      have h := hbr.dist_eq_add_one_add_of_adj hchild.adj (T.self_mem_bridgeReachSet u₁ u₂) hb'_br
      simp only [SimpleGraph.dist_self, zero_add] at h
      omega
    by_cases hu₁_ev : T.dist r u₁ % 2 = 0
    · -- Subcase 2a: `lev(u₁)` is even, `lev(u₂)` is odd (`P.proj u₁ = P.proj u₂`).
      refine ⟨u₁, hu₁_mem, hmem_center u₁ fun y ↦ ?_⟩
      have hq_ab := hq_id a' b'
      have hq_u₁y := hq_id u₁ y
      have hdiam_ab : Q.dist (P.proj a') (P.proj b') ≤ Q.diam :=
        SimpleGraph.dist_le_diam hQdiam_ne
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u₁ u₂ y with hy₁ | hy₂
      · -- `y ∈ B₁`: `T.dist u₁ y ≤ k`.
        have hdy : T.dist u₁ y ≤ k := by
          rw [SimpleGraph.dist_comm]
          exact hle1 y hy₁
        by_cases hu_ev : T.dist r (treeLCA hT r u₁ y) % 2 = 0
        · omega
        · have hnot_anc : ¬ hT.IsAncestor r u₁ y := by
            intro hanc
            obtain ⟨h1u, -, h1max⟩ := treeLCA_spec hT r u₁ y
            have hle := h1max u₁ (hT.isAncestor_refl r u₁) hanc
            have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1u
            have h0 : T.dist (treeLCA hT r u₁ y) u₁ = 0 := by omega
            have heq : treeLCA hT r u₁ y = u₁ := hT.connected.dist_eq_zero_iff.mp h0
            rw [heq] at hu_ev
            omega
          have hlca_by : treeLCA hT r b' y = treeLCA hT r u₁ y :=
            treeLCA_eq_of_isAncestor_not_isAncestor hT hb'_anc1 hnot_anc
          have hdist_by : T.dist b' y = k + 1 + T.dist u₁ y := by
            have h1 := hbr.dist_eq_add_one_add_of_adj hchild.adj hy₁ hb'_br
            have hc1 : T.dist y b' = T.dist b' y := SimpleGraph.dist_comm
            have hc2 : T.dist y u₁ = T.dist u₁ y := SimpleGraph.dist_comm
            omega
          have hq_by := hq_id b' y
          rw [hlca_by, hdist_by, hrb'] at hq_by
          have hdiam_by : Q.dist (P.proj b') (P.proj y) ≤ Q.diam :=
            SimpleGraph.dist_le_diam hQdiam_ne
          omega
      · -- `y ∈ B₂`: `hT.IsAncestor r u₁ y`, `treeLCA u₁ y = u₁`, `T.dist u₁ y ≤ k + 1`.
        have hy_anc2 : hT.IsAncestor r u₂ y :=
          (mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild y).mp hy₂
        have hy_anc1 : hT.IsAncestor r u₁ y := hT.isAncestor_trans hchild.isAncestor hy_anc2
        have hlca_y : treeLCA hT r u₁ y = u₁ := by
          obtain ⟨h1u, -, h1max⟩ := treeLCA_spec hT r u₁ y
          have hle := h1max u₁ (hT.isAncestor_refl r u₁) hy_anc1
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1u
          have h0 : T.dist (treeLCA hT r u₁ y) u₁ = 0 := by omega
          exact hT.connected.dist_eq_zero_iff.mp h0
        have hdy : T.dist u₁ y ≤ k + 1 := by
          have h1 := hbr.dist_eq_add_one_add_of_adj hchild.adj (T.self_mem_bridgeReachSet u₁ u₂) hy₂
          simp only [SimpleGraph.dist_self, zero_add] at h1
          have h2 := hle2 y hy₂
          have hc : T.dist y u₂ = T.dist u₂ y := SimpleGraph.dist_comm
          omega
        rw [hlca_y] at hq_u₁y
        omega
    · -- Subcase 2b: `lev(u₁)` is odd, `lev(u₂)` is even, so `P.proj u₁ ~ P.proj u₂` is a bridge.
      have hu₁_odd : T.dist r u₁ % 2 = 1 := by omega
      have hu₂_ev : T.dist r u₂ % 2 = 0 := by omega
      have hne_proj : P.proj u₁ ≠ P.proj u₂ := by
        intro heq
        have hrep := (outwardContraction_proj_eq_iff hT r u₁ u₂).mp heq
        have hd1 := dist_root_outwardRep hT r u₁
        have hd2 := dist_root_outwardRep hT r u₂
        rw [hrep] at hd1
        omega
      have hQadj : Q.Adj (P.proj u₁) (P.proj u₂) :=
        P.partitionGraph_adj_iff.mpr ⟨hne_proj, u₁, P.mem_superVertex_proj u₁, u₂,
          P.mem_superVertex_proj u₂, hchild.adj⟩
      have hQchild : hQ.IsChild (P.proj r) (P.proj u₁) (P.proj u₂) := by
        rw [hQ.isChild_iff_adj_and_dist_eq, outwardContraction_dist_root hT r u₁,
          outwardContraction_dist_root hT r u₂]
        exact ⟨hQadj, by omega⟩
      have hQbr : Q.IsBridge s(P.proj u₁, P.proj u₂) :=
        SimpleGraph.isAcyclic_iff_forall_isBridge.mp hQ.isAcyclic hQadj
      have hbr' : T.IsBridge s(u₂, u₁) :=
        SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hchild.adj.symm
      have hQbr' : Q.IsBridge s(P.proj u₂, P.proj u₁) :=
        SimpleGraph.isAcyclic_iff_forall_isBridge.mp hQ.isAcyclic hQadj.symm
      have hside2 : ∀ y : V,
          y ∈ T.bridgeReachSet u₂ u₁ ↔
            P.proj y ∈ Q.bridgeReachSet (P.proj u₂) (P.proj u₁) := by
        intro y
        rw [mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild y,
          mem_bridgeReachSet_iff_isAncestor_of_isChild hQ hQchild (P.proj y)]
        exact ⟨outwardContraction_isAncestor_proj hT,
          isAncestor_of_outwardContraction_isAncestor hT ⟨T.dist r u₂ / 2, by
            rw [treeLevel_eq]; omega⟩⟩
      have hside1 : ∀ y : V,
          y ∈ T.bridgeReachSet u₁ u₂ ↔
            P.proj y ∈ Q.bridgeReachSet (P.proj u₁) (P.proj u₂) := by
        intro y
        rw [hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' y,
          hQ.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hQbr' (P.proj y),
          hside2 y]
      have hB2_le : ∀ y ∈ T.bridgeReachSet u₂ u₁, Q.dist (P.proj u₂) (P.proj y) ≤ k / 2 := by
        intro y hy
        have hy_anc2 : hT.IsAncestor r u₂ y :=
          (mem_bridgeReachSet_iff_isAncestor_of_isChild hT hchild y).mp hy
        have hlca : treeLCA hT r u₂ y = u₂ := by
          obtain ⟨h1u, -, h1max⟩ := treeLCA_spec hT r u₂ y
          have hle := h1max u₂ (hT.isAncestor_refl r u₂) hy_anc2
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1u
          have h0 : T.dist (treeLCA hT r u₂ y) u₂ = 0 := by omega
          exact hT.connected.dist_eq_zero_iff.mp h0
        have hq := hq_id u₂ y
        rw [hlca] at hq
        have hdy : T.dist u₂ y ≤ k := by rw [SimpleGraph.dist_comm]; exact hle2 y hy
        omega
      have hB2_b' : Q.dist (P.proj u₂) (P.proj b') = k / 2 := by
        have hlca : treeLCA hT r u₂ b' = u₂ := by
          obtain ⟨h1u, -, h1max⟩ := treeLCA_spec hT r u₂ b'
          have hle := h1max u₂ (hT.isAncestor_refl r u₂) hb'_anc2
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1u
          have h0 : T.dist (treeLCA hT r u₂ b') u₂ = 0 := by omega
          exact hT.connected.dist_eq_zero_iff.mp h0
        have hq := hq_id u₂ b'
        rw [hlca, hrb', hu₂b] at hq
        omega
      have hB1_le : ∀ y ∈ T.bridgeReachSet u₁ u₂, 2 * Q.dist (P.proj u₁) (P.proj y) ≤ k + 1 := by
        intro y hy
        have hq := hq_id u₁ y
        have hdy : T.dist u₁ y ≤ k := by rw [SimpleGraph.dist_comm]; exact hle1 y hy
        omega
      have hB1_a' : k ≤ 2 * Q.dist (P.proj u₁) (P.proj a') + 2 := by
        have hq := hq_id u₁ a'
        have hc : T.dist u₁ a' = T.dist a' u₁ := SimpleGraph.dist_comm
        omega
      classical
      have : Fintype V := Fintype.ofFinite V
      let B1Fin : Finset V := Finset.univ.filter fun y ↦ y ∈ T.bridgeReachSet u₁ u₂
      have hB1_ne : B1Fin.Nonempty := ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'_br⟩⟩
      obtain ⟨y₁, hy₁_mem, hy₁_max⟩ :=
        Finset.exists_max_image B1Fin (fun y ↦ Q.dist (P.proj u₁) (P.proj y)) hB1_ne
      have hy₁_br : y₁ ∈ T.bridgeReachSet u₁ u₂ := (Finset.mem_filter.mp hy₁_mem).2
      set M₁ := Q.dist (P.proj u₁) (P.proj y₁)
      have hM1_ge_a' : Q.dist (P.proj u₁) (P.proj a') ≤ M₁ :=
        hy₁_max a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'_br⟩)
      have hM1_hi : 2 * M₁ ≤ k + 1 := hB1_le y₁ hy₁_br
      have hM1_lo : k ≤ 2 * M₁ + 2 := by omega
      have hdiam_y1_b' : M₁ + 1 + k / 2 ≤ Q.diam := by
        have hd := hQbr.dist_eq_add_one_add_of_adj hQadj
          ((hside1 y₁).mp hy₁_br) ((hside2 b').mp hb'_br)
        have hcomm : Q.dist (P.proj y₁) (P.proj u₁) = Q.dist (P.proj u₁) (P.proj y₁) :=
          SimpleGraph.dist_comm
        have hle := SimpleGraph.dist_le_diam hQdiam_ne (u := P.proj y₁) (v := P.proj b')
        rw [hd, hcomm, hB2_b'] at hle
        exact hle
      by_cases hcmp : k / 2 ≤ M₁
      · refine ⟨u₁, hu₁_mem, hmem_center u₁ fun y ↦ ?_⟩
        rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u₁ u₂ y with hy₁ | hy₂
        · have hle_M1 : Q.dist (P.proj u₁) (P.proj y) ≤ M₁ :=
            hy₁_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁⟩)
          omega
        · have hd := hQbr.dist_eq_add_one_add_of_adj hQadj
            (Q.self_mem_bridgeReachSet (P.proj u₁) (P.proj u₂)) ((hside2 y).mp hy₂)
          simp only [SimpleGraph.dist_self, zero_add] at hd
          have hle_M2 := hB2_le y hy₂
          omega
      · refine ⟨u₂, hu₂_mem, hmem_center u₂ fun y ↦ ?_⟩
        rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u₁ u₂ y with hy₁ | hy₂
        · have hd := hQbr'.dist_eq_add_one_add_of_adj hQadj.symm
            (Q.self_mem_bridgeReachSet (P.proj u₂) (P.proj u₁)) ((hside1 y).mp hy₁)
          simp only [SimpleGraph.dist_self, zero_add] at hd
          have hle_M1 : Q.dist (P.proj u₁) (P.proj y) ≤ M₁ :=
            hy₁_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁⟩)
          omega
        · have hle_M2 := hB2_le y hy₂
          omega

end Theorem69

end Papers.arxiv_2111_13238
