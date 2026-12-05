module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import Papers.arxiv_2106_07523.AlmostEncapsulated

/-!
# Algorithm 7.1: Geodesic District Hulls, Bridge Edges, Correctness, and Minimality

Formalizes tree-geodesic district hulls (`treePathVertices`, `disTowards`, `districtTowards`),
bridge edges (`IsBridgeEdge`, `canonicalBridge`), and Algorithm 7.1 (`algMini1`, `alg:mini1`)
with correctness and inclusion-minimality in both the bidirected-connected and disjoint-district
branches (`algMini1If_spec`, `algMini1_if_spec`, `algMini1_else_spec`), resolving the search
difficulty of Proposition 5.3 (`prop:complete`) illustrated in Example 5.4 (`exm:mini`) on
spanning-tree closures from Proposition 5.2 (`prop:trees`).
-/

public section

namespace Papers.arxiv_2106_07523

open Function ProbabilityTheory Relation Set SimpleGraph

/-! ### Algorithm 7.1: Geodesic District Hulls, Bridge Edges, Correctness, and Minimality -/

/-- Vertices on the unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePathVertices {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    (u v : U) : Set U := (hT.pathSubgraph u v).verts
theorem treePathVertices_def {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    treePathVertices hT u v = (hT.pathSubgraph u v).verts := by rfl
@[simp, grind =] theorem mem_treePathVertices_iff {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u v x : U} : x ∈ treePathVertices hT u v ↔ x ∈ (hT.uniquePath u v).support :=
  hT.mem_verts_pathSubgraph_iff
theorem left_mem_treePathVertices {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    u ∈ treePathVertices hT u v := hT.left_mem_verts_pathSubgraph u v
theorem right_mem_treePathVertices {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    v ∈ treePathVertices hT u v := hT.right_mem_verts_pathSubgraph u v
theorem treePathVertices_comm {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    treePathVertices hT u v = treePathVertices hT v u :=
  congrArg Subgraph.verts (hT.pathSubgraph_symm u v)
@[simp] theorem treePathVertices_self {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (u : U) :
    treePathVertices hT u u = {u} := by ext; simp [mem_treePathVertices_iff]
theorem treePathVertices_subset_right {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {u v w : U}
    (hw : w ∈ treePathVertices hT u v) : treePathVertices hT w v ⊆ treePathVertices hT u v :=
  (hT.pathSubgraph_le_right_of_mem_verts hw).1
theorem treePathVertices_subset_union {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    (u v w : U) : treePathVertices hT u w ⊆ treePathVertices hT u v ∪ treePathVertices hT v w :=
  hT.verts_pathSubgraph_subset_union u v w
theorem treePathVertices_of_adj {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {a b : U}
    (hab : T.Adj a b) : treePathVertices hT a b = {a, b} := hT.verts_pathSubgraph_of_adj hab

private lemma treePathVertices_subset_of_connected {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {S : Set U} (hconn : (T.induce S).Connected) {x y : U} (hx : x ∈ S) (hy : y ∈ S) :
    treePathVertices hT x y ⊆ S := by
  obtain ⟨q, hq⟩ := (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  let homS : T.induce S →g T := { toFun := Subtype.val, map_rel' := id }
  have hp_eq : q.map homS = hT.uniquePath x y :=
    hT.uniquePath_eq_of_isPath ((hq.map Subtype.val_injective) : (q.map homS).IsPath)
  intro z hz; rw [mem_treePathVertices_iff, ← hp_eq, SimpleGraph.Walk.support_map] at hz
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact w.2

/-- Directional tree-district hull `disTowards hT v A`, collecting vertices on the unique paths in
`T` from each `a ∈ A` to `v`. -/
noncomputable def disTowards {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (v : U)
    (A : Set U) : Set U := ⋃ a ∈ A, treePathVertices hT a v
theorem disTowards_def {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (v : U) (A : Set U) :
    disTowards hT v A = ⋃ a ∈ A, treePathVertices hT a v := by rfl
@[simp, grind =] theorem mem_disTowards_iff {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {v : U}
    {A : Set U} {x : U} : x ∈ disTowards hT v A ↔ ∃ a ∈ A, x ∈ treePathVertices hT a v := by
  simp [disTowards_def]
@[simp] theorem disTowards_empty {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (v : U) :
    disTowards hT v ∅ = ∅ := by ext; simp
@[simp] theorem disTowards_singleton {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (v a : U) :
    disTowards hT v {a} = treePathVertices hT a v := by ext; simp

/-- Vertices on the unique bidirected path from `a` to `v` inside `H.district v` (`∅` outside). -/
noncomputable def districtPathVertices {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (a : U) : Set U :=
  @dite _ (a ∈ H.district v) (Classical.dec _)
    (fun ha ↦ Subtype.val '' treePathVertices hTv ⟨a, ha⟩ ⟨v, H.self_mem_district v⟩) (fun _ ↦ ∅)
@[simp] theorem districtPathVertices_of_mem {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) {a : U} (ha : a ∈ H.district v) :
    districtPathVertices hTv a =
      Subtype.val '' treePathVertices hTv ⟨a, ha⟩ ⟨v, H.self_mem_district v⟩ := by
  unfold districtPathVertices; exact dite_eq_left_of_eq_true (eq_true ha)
@[simp] theorem districtPathVertices_of_notMem {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) {a : U} (ha : a ∉ H.district v) :
    districtPathVertices hTv a = ∅ := by
  unfold districtPathVertices; exact dite_eq_right_of_eq_false (eq_false ha)

/-- Unified directional district hull `districtTowards hTv A` over `H.district v`. -/
noncomputable def districtTowards {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (A : Set U) : Set U :=
  ⋃ a ∈ A, districtPathVertices hTv a
theorem districtTowards_def {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (A : Set U) :
    districtTowards hTv A = ⋃ a ∈ A, districtPathVertices hTv a := by rfl

theorem isTree_induce_district_of_isTree {U : Type*} {H : MixedGraph U} (hT : H.bidir.IsTree)
    (v : U) : (H.induce (H.district v)).bidir.IsTree := by
  rw [H.bidir_induce]
  let iso : H.bidir.induce (H.district v) ≃g H.bidir :=
    { toFun := Subtype.val, invFun := fun u ↦ ⟨u, H.mem_district_iff.mpr (hT.connected v u)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := .rfl }
  exact iso.isTree_iff.mpr hT

theorem districtTowards_eq_disTowards {U : Type*} {H : MixedGraph U} (hT : H.bidir.IsTree)
    (v : U) (A : Set U) :
    districtTowards (isTree_induce_district_of_isTree hT v) A = disTowards hT v A := by
  let hTv := isTree_induce_district_of_isTree hT v
  have hpath : ∀ a : U, districtPathVertices hTv a = treePathVertices hT a v := fun a ↦ by
    have ha : a ∈ H.district v := H.mem_district_iff.mpr (hT.connected v a)
    rw [districtPathVertices_of_mem hTv ha]
    let hom : (H.induce (H.district v)).bidir →g H.bidir :=
      { toFun := Subtype.val, map_rel' := fun h ↦ by rwa [H.bidir_induce] at h }
    have heq : (hTv.uniquePath ⟨a, ha⟩ ⟨v, H.self_mem_district v⟩).map hom = hT.uniquePath a v :=
      hT.uniquePath_eq_of_isPath
        (((hTv.uniquePath_isPath ⟨a, ha⟩ ⟨v, H.self_mem_district v⟩).map Subtype.val_injective) :
          ((hTv.uniquePath ⟨a, ha⟩ ⟨v, H.self_mem_district v⟩).map hom).IsPath)
    ext x; simp only [Set.mem_image, mem_treePathVertices_iff, ← heq, SimpleGraph.Walk.support_map,
      List.mem_map]; rfl
  ext x; simp [districtTowards_def, hpath]

/-- A pair `(a, b)` in `H.district v` is a *bridge edge* for `(v, w)` if `a ↔ b` in `H.bidir`,
`a ∈ H.ancestors {v}`, and `b ∈ H.ancestors {w}`. -/
def IsBridgeEdge {U : Type*} (H : MixedGraph U) (v w a b : U) : Prop :=
  H.bidir.Adj a b ∧ a ∈ H.ancestors {v} ∧ b ∈ H.ancestors {w} ∧ a ∈ H.district v
theorem isBridgeEdge_def {U : Type*} (H : MixedGraph U) (v w a b : U) : IsBridgeEdge H v w a b =
    (H.bidir.Adj a b ∧ a ∈ H.ancestors {v} ∧ b ∈ H.ancestors {w} ∧ a ∈ H.district v) := by rfl
@[simp, grind =] theorem isBridgeEdge_iff {U : Type*} {H : MixedGraph U} {v w a b : U} :
    IsBridgeEdge H v w a b ↔
      H.bidir.Adj a b ∧ a ∈ H.ancestors {v} ∧ b ∈ H.ancestors {w} ∧ a ∈ H.district v := by rfl
theorem isBridgeEdge_iff_of_isTree {U : Type*} {H : MixedGraph U} (hT : H.bidir.IsTree)
    {v w a b : U} :
    IsBridgeEdge H v w a b ↔ H.bidir.Adj a b ∧ a ∈ H.ancestors {v} ∧ b ∈ H.ancestors {w} :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2, H.mem_district_iff.mpr (hT.connected v a)⟩⟩

/-- Existence of a bridge edge `a ↔ b` when `v ≠ w`, `w ∈ H.district v`, and `H.dir` is a
converging forest onto `{v, w}`. -/
theorem exists_isBridgeEdge {U : Type*} {H : MixedGraph U} {v w : U} (hvw : v ≠ w)
    (hdist : w ∈ H.district v) (hF : IsConvergingForest H.dir {v, w}) :
    ∃ a b : U, IsBridgeEdge H v w a b := by
  have hF' := isConvergingForest_iff.mp hF
  obtain ⟨p⟩ := H.mem_district_iff.mp hdist
  have hcov : ∀ u : U, u ∈ H.ancestors {v} ∨ u ∈ H.ancestors {w} := fun u ↦ by
    obtain ⟨b, hb, hub⟩ := hF'.2.2.2 u
    exact (Set.mem_insert_iff.mp hb).elim (fun hbv ↦ .inl (H.mem_ancestors_iff.mpr ⟨v, rfl,
      hbv ▸ hub⟩)) fun hbw ↦ .inr (H.mem_ancestors_iff.mpr ⟨w, rfl,
        (Set.mem_singleton_iff.mp hbw) ▸ hub⟩)
  have aux : ∀ {x z : U}, H.bidir.Walk x z → z = w → x ∈ H.district v → x ∈ H.ancestors {v} →
      ∃ a b : U, IsBridgeEdge H v w a b := by
    intro x z q hzw; induction q with
    | nil =>
      intro _ hx; rw [hzw] at hx; obtain ⟨t, ht, hwt⟩ := H.mem_ancestors_iff.mp hx
      rw [Set.mem_singleton_iff.mp ht] at hwt
      have hsink : H.dir.IsSink w :=
        Digraph.isSink_iff_outNeighborSet_eq_empty.mpr (hF'.2.1 w (by simp))
      exact (hvw (hsink.eq_of_reflTransGen hwt)).elim
    | @cons x y _ hadj _ ih =>
      intro hxC hx
      have hyC : y ∈ H.district v := H.mem_district_iff.mpr
        ((H.mem_district_iff.mp hxC).trans hadj.reachable)
      exact (hcov y).elim (ih hzw hyC) fun hy ↦ ⟨x, y, hadj, hx, hy, hxC⟩
  exact aux p rfl (H.self_mem_district v) (H.subset_ancestors {v} rfl)

/-- Canonical bridge choice `(a, b)` for `(v, w)` in `H`. -/
noncomputable def canonicalBridge {U : Type*} (H : MixedGraph U) (v w : U) : U × U :=
  @dite _ (∃ p : U × U, IsBridgeEdge H v w p.1 p.2) (Classical.dec _)
    (fun h ↦ Classical.choose h) (fun _ ↦ (v, w))

theorem isBridgeEdge_canonicalBridge {U : Type*} {H : MixedGraph U} {v w : U} (hvw : v ≠ w)
    (hdist : w ∈ H.district v) (hF : IsConvergingForest H.dir {v, w}) :
    IsBridgeEdge H v w (canonicalBridge H v w).1 (canonicalBridge H v w).2 := by
  obtain ⟨a, b, hab⟩ := exists_isBridgeEdge hvw hdist hF
  have hex : ∃ p : U × U, IsBridgeEdge H v w p.1 p.2 := ⟨(a, b), hab⟩
  have hcb : canonicalBridge H v w = Classical.choose hex := by
    unfold canonicalBridge; exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hcb]; exact Classical.choose_spec hex

/-- Initial vertex set `W₀ = {a, b} ∪ dis^v({a}) ∪ dis^w({b})` in the `if` branch of Algorithm 7.1.
-/
noncomputable def algMiniInitIf {U : Type*} {H : MixedGraph U} (hT : H.bidir.IsTree)
    (v w a b : U) : Set U := {a, b} ∪ disTowards hT v {a} ∪ disTowards hT w {b}

/-- Single `while`-loop step of Algorithm 7.1. -/
noncomputable def algMiniStep {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (W : Set U) : Set U :=
  let A₁ := H.descendants W \ W
  W ∪ ((A₁ ∪ districtTowards hTv A₁) \ W)
theorem algMiniStep_def {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (W : Set U) : algMiniStep hTv W =
      let A₁ := H.descendants W \ W; W ∪ ((A₁ ∪ districtTowards hTv A₁) \ W) := by rfl

/-- Fixed-point loop of Algorithm 7.1, iterating `algMiniStep` `Fintype.card U` times. -/
noncomputable def algMiniLoop {U : Type*} [Fintype U] {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (W₀ : Set U) : Set U :=
  (algMiniStep hTv)^[Fintype.card U] W₀

/-- Explicit-bridge `if`-branch instantiation of Algorithm 7.1. -/
noncomputable def algMini1If {U : Type*} [Fintype U] {H : MixedGraph U} (hT : H.bidir.IsTree)
    (v w a b : U) : Set U :=
  algMiniLoop (isTree_induce_district_of_isTree hT v) (algMiniInitIf hT v w a b)

/-- Full Algorithm 7.1 (`alg:mini1`), handling both `w ∈ H.district v` and `w ∉ H.district v`. -/
noncomputable def algMini1 {U : Type*} [Fintype U] {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (w : U) : Set U :=
  @dite _ (w ∈ H.district v) (Classical.dec _)
    (fun hw ↦
      let p := canonicalBridge H v w
      let hTw : (H.induce (H.district w)).bidir.IsTree := (H.district_eq_of_mem hw).symm ▸ hTv
      algMiniLoop hTv ({p.1, p.2} ∪ districtTowards hTv {p.1} ∪ districtTowards hTw {p.2}))
    (fun _ ↦ algMiniLoop hTv {v, w})

theorem algMini1_eq_algMini1If {U : Type*} [Fintype U] {H : MixedGraph U} (hT : H.bidir.IsTree)
    (v w : U) : algMini1 (isTree_induce_district_of_isTree hT v) w =
      algMini1If hT v w (canonicalBridge H v w).1 (canonicalBridge H v w).2 := by
  have hw : w ∈ H.district v := H.mem_district_iff.mpr (hT.connected v w)
  let hTv := isTree_induce_district_of_isTree hT v
  have h1 : algMini1 hTv w = algMiniLoop hTv ({(canonicalBridge H v w).1,
      (canonicalBridge H v w).2} ∪ districtTowards hTv {(canonicalBridge H v w).1} ∪
      districtTowards ((H.district_eq_of_mem hw).symm ▸ hTv) {(canonicalBridge H v w).2}) := by
    unfold algMini1; exact dite_eq_left_of_eq_true (eq_true hw)
  have hTw_eq : ((H.district_eq_of_mem hw).symm ▸ hTv : (H.induce (H.district w)).bidir.IsTree) =
      isTree_induce_district_of_isTree hT w := Subsingleton.elim _ _
  rw [h1, hTw_eq, districtTowards_eq_disTowards hT v, districtTowards_eq_disTowards hT w]; rfl

theorem algMini1_of_mem_district {U : Type*} [Fintype U] {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) {w : U} (hw : w ∈ H.district v) :
    algMini1 hTv w =
      let p := canonicalBridge H v w
      let hTw : (H.induce (H.district w)).bidir.IsTree := (H.district_eq_of_mem hw).symm ▸ hTv
      algMiniLoop hTv ({p.1, p.2} ∪ districtTowards hTv {p.1} ∪ districtTowards hTw {p.2}) := by
  unfold algMini1; exact dite_eq_left_of_eq_true (eq_true hw)

theorem algMini1_of_notMem_district {U : Type*} [Fintype U] {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) {w : U} (hw : w ∉ H.district v) :
    algMini1 hTv w = algMiniLoop hTv {v, w} := by
  unfold algMini1; exact dite_eq_right_of_eq_false (eq_false hw)

private lemma iterate_fixed_of_inflationary {U : Type*} [Fintype U] {f : Set U → Set U}
    (hinf : ∀ S, S ⊆ f S) (S₀ : Set U) : f (f^[Fintype.card U] S₀) = f^[Fintype.card U] S₀ := by
  by_contra hne
  have hstep_ne : ∀ k ≤ Fintype.card U, f (f^[k] S₀) ≠ f^[k] S₀ := fun k hk heq ↦ by
    have hfix : ∀ m, f^[m] (f^[k] S₀) = f^[k] S₀ := fun m ↦ by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, heq]
    exact hne ((show f^[Fintype.card U] S₀ = f^[k] S₀ by
      rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, hfix]) ▸ heq)
  have hncard : ∀ k ≤ Fintype.card U + 1, k ≤ (f^[k] S₀).ncard := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have hlt := Set.ncard_lt_ncard
        (lt_of_le_of_ne (hinf _) (hstep_ne k (by omega)).symm) (Set.toFinite _)
      rw [Function.iterate_succ_apply']; have := ih (by omega); omega
  have hbound : (f^[Fintype.card U + 1] S₀).ncard ≤ Fintype.card U := by
    simpa using Set.ncard_le_ncard (Set.subset_univ (f^[Fintype.card U + 1] S₀)) (Set.toFinite _)
  have := hncard (Fintype.card U + 1) le_rfl; omega

private lemma algMiniStep_eq_union {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (W : Set U) :
    algMiniStep hTv W = H.descendants W ∪ districtTowards hTv (H.descendants W \ W) := by
  rw [algMiniStep_def, Set.union_sdiff_self, ← Set.union_assoc,
    Set.union_sdiff_cancel (H.subset_descendants W)]

private lemma districtPathVertices_subset_of_mem {U : Type*} {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) {a y : U}
    (hy : y ∈ districtPathVertices hTv a) :
    districtPathVertices hTv y ⊆ districtPathVertices hTv a := by
  by_cases ha : a ∈ H.district v
  · rw [districtPathVertices_of_mem hTv ha] at hy ⊢
    obtain ⟨⟨y', hy'C⟩, hy'_mem, rfl⟩ := hy; rw [districtPathVertices_of_mem hTv hy'C]
    exact Set.image_mono (treePathVertices_subset_right hTv hy'_mem)
  · simp [ha] at hy

private lemma image_treePathVertices_congr {U : Type*} {H : MixedGraph U} {S₁ S₂ : Set U}
    (hS : S₁ = S₂) (hT₁ : (H.induce S₁).bidir.IsTree) (hT₂ : (H.induce S₂).bidir.IsTree)
    {x y : U} (hx₁ : x ∈ S₁) (hy₁ : y ∈ S₁) (hx₂ : x ∈ S₂) (hy₂ : y ∈ S₂) :
    Subtype.val '' treePathVertices hT₁ ⟨x, hx₁⟩ ⟨y, hy₁⟩ =
      Subtype.val '' treePathVertices hT₂ ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
  subst hS; cases Subsingleton.elim hT₁ hT₂; rfl

lemma initIf_district_invariant {U : Type*} {H : MixedGraph U} {v w a b : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) (hw : w ∈ H.district v)
    (hbr : IsBridgeEdge H v w a b) :
    let hTw : (H.induce (H.district w)).bidir.IsTree := (H.district_eq_of_mem hw).symm ▸ hTv
    let W₀ := {a, b} ∪ districtTowards hTv {a} ∪ districtTowards hTw {b}
    v ∈ W₀ ∧ ∀ x ∈ W₀, districtPathVertices hTv x ⊆ W₀ := by
  intro hTw W₀; have haC : a ∈ H.district v := hbr.2.2.2
  have hbC : b ∈ H.district v := H.mem_district_iff.mpr
    ((H.mem_district_iff.mp haC).trans hbr.1.reachable)
  have hd_eq : H.district w = H.district v := H.district_eq_of_mem hw
  have hbCw : b ∈ H.district w := hd_eq.symm ▸ hbC
  have hbw_eq : districtPathVertices hTw b =
      Subtype.val '' treePathVertices hTv ⟨b, hbC⟩ ⟨w, hw⟩ := by
    rw [districtPathVertices_of_mem hTw hbCw]
    exact image_treePathVertices_congr hd_eq hTw hTv hbCw (H.self_mem_district w) hbC hw
  have hv_in : v ∈ districtPathVertices hTv a := by
    rw [districtPathVertices_of_mem hTv haC]
    exact ⟨⟨v, H.self_mem_district v⟩, right_mem_treePathVertices hTv _ _, rfl⟩
  have hv₀ : v ∈ W₀ := .inl (.inr (by simpa [districtTowards_def] using hv_in))
  have hab₀ : {a, b} ⊆ W₀ := Set.subset_union_left.trans Set.subset_union_left
  have hadjC : (H.induce (H.district v)).bidir.Adj ⟨b, hbC⟩ ⟨a, haC⟩ := by
    rw [H.bidir_induce]; exact hbr.1.symm
  have hbv_sub : districtPathVertices hTv b ⊆ W₀ := by
    rw [districtPathVertices_of_mem hTv hbC]; rintro z ⟨u, hu, rfl⟩
    rcases treePathVertices_subset_union hTv ⟨b, hbC⟩ ⟨a, haC⟩ ⟨v, H.self_mem_district v⟩ hu with
      hba | hav
    · rw [treePathVertices_of_adj hTv hadjC] at hba
      rcases Set.mem_insert_iff.mp hba with rfl | hua
      · exact hab₀ (by simp)
      · exact (congrArg Subtype.val (Set.mem_singleton_iff.mp hua)) ▸ hab₀ (by simp)
    · refine .inl (.inr ?_)
      rw [districtTowards_def, Set.biUnion_singleton, districtPathVertices_of_mem hTv haC]
      exact ⟨u, hav, rfl⟩
  refine ⟨hv₀, fun x hx ↦ ?_⟩; rcases hx with (hab_m | hav_m) | hbw_m
  · rcases Set.mem_insert_iff.mp hab_m with rfl | hxb
    · exact fun z hz ↦ .inl (.inr (by simpa [districtTowards_def] using hz))
    · exact (Set.mem_singleton_iff.mp hxb) ▸ hbv_sub
  · rw [districtTowards_def, Set.biUnion_singleton] at hav_m
    exact (districtPathVertices_subset_of_mem hTv hav_m).trans
      fun z hz ↦ .inl (.inr (by simpa [districtTowards_def] using hz))
  · rw [districtTowards_def, Set.biUnion_singleton, hbw_eq] at hbw_m
    obtain ⟨⟨x', hx'C⟩, hx'_bw, rfl⟩ := hbw_m
    rw [treePathVertices_comm hTv ⟨b, hbC⟩ ⟨w, hw⟩] at hx'_bw
    have hxb_sub : treePathVertices hTv ⟨x', hx'C⟩ ⟨b, hbC⟩ ⊆
        treePathVertices hTv ⟨b, hbC⟩ ⟨w, hw⟩ := by
      rw [treePathVertices_comm hTv ⟨b, hbC⟩ ⟨w, hw⟩]
      exact treePathVertices_subset_right hTv hx'_bw
    rw [districtPathVertices_of_mem hTv hx'C]; rintro z ⟨u, hu, rfl⟩
    rcases treePathVertices_subset_union hTv ⟨x', hx'C⟩ ⟨b, hbC⟩ ⟨v, H.self_mem_district v⟩ hu with
      huxb | hubv
    · refine .inr ?_
      rw [districtTowards_def, Set.biUnion_singleton, hbw_eq]; exact ⟨u, hxb_sub huxb, rfl⟩
    · refine hbv_sub ?_; rw [districtPathVertices_of_mem hTv hbC]; exact ⟨u, hubv, rfl⟩

lemma algMiniLoop_properties {U : Type*} [Fintype U] {H : MixedGraph U} {v : U}
    (hTv : (H.induce (H.district v)).bidir.IsTree) {W₀ : Set U}
    (hpath₀ : ∀ x ∈ W₀, districtPathVertices hTv x ⊆ W₀) :
    let W := algMiniLoop hTv W₀
    W₀ ⊆ W ∧ H.descendants W = W ∧ (∀ x ∈ W, districtPathVertices hTv x ⊆ W) ∧
      ∀ S : Set U, W₀ ⊆ S → H.descendants S = S →
        (∀ x ∈ S, districtPathVertices hTv x ⊆ S) → W ⊆ S := by
  intro W; have hinf : ∀ X, X ⊆ algMiniStep hTv X := fun _ ↦ Set.subset_union_left
  have hfix : algMiniStep hTv W = W := iterate_fixed_of_inflationary hinf W₀
  have hinv : ∀ n, W₀ ⊆ (algMiniStep hTv)^[n] W₀ ∧
      ∀ x ∈ (algMiniStep hTv)^[n] W₀,
        districtPathVertices hTv x ⊆ (algMiniStep hTv)^[n] W₀ := fun n ↦ by
    induction n with
    | zero => exact ⟨Subset.rfl, hpath₀⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; refine ⟨ih.1.trans (hinf _), fun x hx ↦ ?_⟩
      rw [algMiniStep_eq_union] at hx ⊢; rcases hx with hxD | hxT
      · by_cases hxW : x ∈ (algMiniStep hTv)^[n] W₀
        · exact (ih.2 x hxW).trans ((H.subset_descendants _).trans Set.subset_union_left)
        · exact fun z hz ↦ .inr (Set.mem_iUnion₂.mpr ⟨x, ⟨hxD, hxW⟩, hz⟩)
      · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hxT
        exact fun z hz ↦ .inr (Set.mem_iUnion₂.mpr ⟨a, ha,
          districtPathVertices_subset_of_mem hTv hxa hz⟩)
  obtain ⟨hW₀W, hpathW⟩ := hinv (Fintype.card U)
  have hdescW : H.descendants W = W := Subset.antisymm
    ((by rw [algMiniStep_eq_union]; exact Set.subset_union_left :
      H.descendants W ⊆ algMiniStep hTv W).trans hfix.le) (H.subset_descendants W)
  refine ⟨hW₀W, hdescW, hpathW, fun S hS₀ hdescS hpathS ↦ ?_⟩
  have hmin : ∀ n, (algMiniStep hTv)^[n] W₀ ⊆ S := fun n ↦ by
    induction n with
    | zero => exact hS₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', algMiniStep_eq_union]
      exact Set.union_subset ((H.descendants_mono ih).trans hdescS.le)
        (Set.iUnion₂_subset fun a ha ↦ hpathS a (((H.descendants_mono ih).trans hdescS.le) ha.1))
  exact hmin (Fintype.card U)

/-- **Correctness and Minimality of Algorithm 7.1 (`if` branch)**: for any valid bridge edge
`IsBridgeEdge H v w a b`, `W = algMini1If hT v w a b` contains `{v, w}` and `{a, b}`, satisfies
`H.descendants W = W` (`Wᶜ` ancestral), `(H.induce W).bidir.IsTree` (`Wᶜ` almost encapsulated,
matching Proposition 5.3, `prop:complete`), and `(H.induce W).closure (Subtype.val ⁻¹' {v, w}) =
Set.univ`, and is minimal. -/
theorem algMini1If_spec {U : Type*} [Fintype U] {H : MixedGraph U} (hT : H.bidir.IsTree)
    {v w a b : U} (hF : IsConvergingForest H.dir {v, w}) (hbr : IsBridgeEdge H v w a b) :
    let W := algMini1If hT v w a b
    {v, w} ⊆ W ∧ {a, b} ⊆ W ∧ H.descendants W = W ∧ H.dir.IsAncestralSet Wᶜ ∧
      (H.induce W).bidir.IsTree ∧ IsAlmostEncapsulated H Wᶜ ∧
      IsConvergingForest (H.induce W).dir (Subtype.val ⁻¹' {v, w}) ∧
      (H.induce W).closure (Subtype.val ⁻¹' {v, w}) = Set.univ ∧
      ∀ S : Set U, {a, b} ⊆ S → H.descendants S = S → (H.induce S).bidir.Connected → W ⊆ S := by
  intro W; let hTv := isTree_induce_district_of_isTree hT v
  have hw : w ∈ H.district v := H.mem_district_iff.mpr (hT.connected v w)
  have hinit_eq : ({a, b} ∪ districtTowards hTv {a} ∪
      districtTowards ((H.district_eq_of_mem hw).symm ▸ hTv) {b}) = algMiniInitIf hT v w a b := by
    have hTw_eq : ((H.district_eq_of_mem hw).symm ▸ hTv : (H.induce (H.district w)).bidir.IsTree) =
        isTree_induce_district_of_isTree hT w := Subsingleton.elim _ _
    rw [hTw_eq, districtTowards_eq_disTowards hT v, districtTowards_eq_disTowards hT w]; rfl
  obtain ⟨hv₀, hpath₀⟩ := initIf_district_invariant hTv hw hbr; rw [hinit_eq] at hv₀ hpath₀
  have hw₀ : w ∈ algMiniInitIf hT v w a b :=
    .inr ((disTowards_singleton hT w b).symm ▸ right_mem_treePathVertices hT b w)
  have hab₀ : {a, b} ⊆ algMiniInitIf hT v w a b := Set.subset_union_left.trans Set.subset_union_left
  obtain ⟨hW₀W, hdescW, hpathW, hminLoop⟩ := algMiniLoop_properties hTv hpath₀
  change algMiniInitIf hT v w a b ⊆ W at hW₀W; change H.descendants W = W at hdescW
  change ∀ x ∈ W, districtPathVertices hTv x ⊆ W at hpathW
  have hvwW : {v, w} ⊆ W := Set.insert_subset (hW₀W hv₀) (Set.singleton_subset_iff.mpr (hW₀W hw₀))
  have habW : {a, b} ⊆ W := hab₀.trans hW₀W
  have hancWc : H.dir.IsAncestralSet Wᶜ := Digraph.isAncestralSet_iff.mpr fun x y hxy hyWc hxW ↦
    hyWc (hdescW ▸ H.mem_descendants_iff.mpr ⟨x, hxW, .single hxy⟩)
  have hdp_eq : ∀ z : U, districtPathVertices hTv z = treePathVertices hT z v := fun z ↦ by
    simpa [districtTowards_def] using districtTowards_eq_disTowards hT v {z}
  have hTW : (H.induce W).bidir.IsTree := by
    rw [H.bidir_induce]
    refine ⟨{ nonempty := ⟨⟨v, hW₀W hv₀⟩⟩, preconnected := fun x y ↦ ?_ },
      isAcyclic_induce_of_isAcyclic hT.isAcyclic W⟩
    exact (walk_induce_of_support_subset (hT.uniquePath x.1 v) x.2 (hW₀W hv₀) fun u hu ↦
      hpathW x.1 x.2 (hdp_eq x.1 ▸ (mem_treePathVertices_iff hT).mpr hu)).trans
      (walk_induce_of_support_subset (hT.uniquePath y.1 v) y.2 (hW₀W hv₀) fun u hu ↦
        hpathW y.1 y.2 (hdp_eq y.1 ▸ (mem_treePathVertices_iff hT).mpr hu)).symm
  have hencWc := isAlmostEncapsulated_compl_of_isTree_induce hT ⟨v, hW₀W hv₀⟩ hTW.connected
  have hFW : IsConvergingForest (H.induce W).dir (Subtype.val ⁻¹' {v, w}) := by
    have hF' := isConvergingForest_iff.mp hF
    rw [H.dir_induce]
    refine isConvergingForest_iff_of_finite.mpr ⟨hF'.1.induce W, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · refine Set.eq_empty_iff_forall_notMem.mpr fun z huz ↦ ?_
      have : z.1 ∈ H.dir.outNeighborSet u.1 :=
        Digraph.induce_adj.mp ((H.dir.induce W).mem_outNeighborSet_iff.mp huz)
      rw [hF'.2.1 u.1 hu] at this; exact this
    · obtain ⟨z, huz, huniq⟩ := hF'.2.2.1 u.1 hu
      exact ⟨⟨z, hdescW ▸ H.mem_descendants_iff.mpr ⟨u.1, u.2, .single huz⟩⟩,
        Digraph.induce_adj.mpr huz,
        fun z' hz' ↦ Subtype.ext (huniq z'.1 (Digraph.induce_adj.mp hz'))⟩
  refine ⟨hvwW, habW, hdescW, hancWc, hTW, hencWc, hFW,
    closure_eq_univ_of_isConvergingForest_of_isTree hFW hTW, fun S habS hdescS hconnS ↦ ?_⟩
  rw [H.bidir_induce] at hconnS
  obtain ⟨z₁, hz₁, haz₁⟩ := H.mem_ancestors_iff.mp hbr.2.1
  have hvS : v ∈ S := (Set.mem_singleton_iff.mp hz₁) ▸
    (hdescS ▸ H.mem_descendants_iff.mpr ⟨a, habS (by simp), haz₁⟩)
  obtain ⟨z₂, hz₂, hbz₂⟩ := H.mem_ancestors_iff.mp hbr.2.2.1
  have hwS : w ∈ S := (Set.mem_singleton_iff.mp hz₂) ▸
    (hdescS ▸ H.mem_descendants_iff.mpr ⟨b, habS (by simp), hbz₂⟩)
  refine hminLoop S (Set.union_subset (Set.union_subset habS ?_) ?_) hdescS fun x hx ↦ ?_
  · rw [disTowards_singleton]
    exact treePathVertices_subset_of_connected hT hconnS (habS (by simp)) hvS
  · rw [disTowards_singleton]
    exact treePathVertices_subset_of_connected hT hconnS (habS (by simp)) hwS
  · rw [hdp_eq]; exact treePathVertices_subset_of_connected hT hconnS hx hvS

/-- **Correctness of `algMini1` in the `if` branch** (`v ≠ w`, `H.bidir.IsTree`,
`IsConvergingForest H.dir {v, w}`). -/
theorem algMini1_if_spec {U : Type*} [Fintype U] {H : MixedGraph U} (hT : H.bidir.IsTree)
    {v w : U} (hvw : v ≠ w) (hF : IsConvergingForest H.dir {v, w}) :
    let W := algMini1 (isTree_induce_district_of_isTree hT v) w
    let br := canonicalBridge H v w
    IsBridgeEdge H v w br.1 br.2 ∧ {v, w} ⊆ W ∧ H.descendants W = W ∧
      (H.induce W).bidir.IsTree ∧ IsAlmostEncapsulated H Wᶜ ∧
      (H.induce W).closure (Subtype.val ⁻¹' {v, w}) = Set.univ ∧
      ∀ S : Set U, {br.1, br.2} ⊆ S → H.descendants S = S →
        (H.induce S).bidir.Connected → W ⊆ S := by
  intro W br
  have hbr := isBridgeEdge_canonicalBridge hvw (H.mem_district_iff.mpr (hT.connected v w)) hF
  have hspec := algMini1If_spec hT hF hbr; dsimp only at hspec
  rw [← algMini1_eq_algMini1If hT v w] at hspec
  exact ⟨hbr, hspec.1, hspec.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2⟩

private def bidirInduceInterIso {U : Type*} (H : MixedGraph U) (X C : Set U) :
    (H.induce (X ∩ C)).bidir ≃g ((H.induce C).bidir).induce {u : C | u.1 ∈ X} where
  toFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  invFun x := ⟨x.1.1, x.2, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro a b; rw [SimpleGraph.induce_adj, H.bidir_induce, H.bidir_induce]; rfl

/-- **Correctness and Minimality of Algorithm 7.1 (`else` branch)**: when `w ∉ C := H.district v`,
`W = algMini1 hTv w` contains `{v, w}`, preserves any arc `w → c₀ ∈ C`, induces a bidirected
spanning tree and converging forest onto `{v}` on `W ∩ C`, and is minimal. -/
theorem algMini1_else_spec {U : Type*} [Fintype U] {H : MixedGraph U} {v w : U}
    (hw : w ∉ H.district v) (hTv : (H.induce (H.district v)).bidir.IsTree)
    (hFv : IsConvergingForest (H.induce (H.district v)).dir (Subtype.val ⁻¹' {v})) :
    let C := H.district v
    let W := algMini1 hTv w
    {v, w} ⊆ W ∧ H.descendants W = W ∧ (∀ c₀ ∈ C, H.dir.Adj w c₀ → c₀ ∈ W ∩ C) ∧
      (H.induce (W ∩ C)).bidir.IsTree ∧
      IsConvergingForest (H.induce (W ∩ C)).dir (Subtype.val ⁻¹' {v}) ∧
      (H.induce (W ∩ C)).closure (Subtype.val ⁻¹' {v}) = Set.univ ∧
      ∀ S : Set U, {v, w} ⊆ S → H.descendants S = S →
        (H.induce (S ∩ C)).bidir.Connected → W ⊆ S := by
  intro C W; have hW_eq := algMini1_of_notMem_district hTv hw
  have hpath₀ : ∀ x ∈ ({v, w} : Set U), districtPathVertices hTv x ⊆ {v, w} := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hxw
    · rw [districtPathVertices_of_mem hTv (H.self_mem_district x)]; simp [treePathVertices_self]
    · rcases Set.mem_singleton_iff.mp hxw with rfl; simp [hw]
  obtain ⟨hvwW, hdescW, hpathW, hminLoop⟩ := algMiniLoop_properties hTv hpath₀
  rw [← hW_eq] at hvwW hdescW hpathW hminLoop
  change {v, w} ⊆ W at hvwW; change H.descendants W = W at hdescW
  change ∀ x ∈ W, districtPathVertices hTv x ⊆ W at hpathW
  have hvWC : v ∈ W ∩ C := ⟨hvwW (by simp), H.self_mem_district v⟩
  let subWC : Set C := {u : C | u.1 ∈ W}
  have hTWC : (H.induce (W ∩ C)).bidir.IsTree := by
    refine (bidirInduceInterIso H W C).isTree_iff.mpr
      ⟨{ nonempty := ⟨⟨⟨v, H.self_mem_district v⟩, hvWC.1⟩⟩
         preconnected := fun x y ↦ ?_ }, isAcyclic_induce_of_isAcyclic hTv.isAcyclic subWC⟩
    have hsub : ∀ z : subWC,
        ∀ u ∈ (hTv.uniquePath z.1 ⟨v, H.self_mem_district v⟩).support, u ∈ subWC :=
      fun z u hu ↦ by
        have hdp := hpathW z.1.1 z.2; rw [districtPathVertices_of_mem hTv z.1.2] at hdp
        exact hdp ⟨u, (mem_treePathVertices_iff hTv).mpr hu, rfl⟩
    exact (walk_induce_of_support_subset (hTv.uniquePath x.1 ⟨v, H.self_mem_district v⟩)
      x.2 hvWC.1 (hsub x)).trans
      (walk_induce_of_support_subset (hTv.uniquePath y.1 ⟨v, H.self_mem_district v⟩)
        y.2 hvWC.1 (hsub y)).symm
  have hFWC : IsConvergingForest (H.induce (W ∩ C)).dir (Subtype.val ⁻¹' {v}) := by
    have hdaWC : ∀ {a b : ↥(W ∩ C)},
        (H.induce (W ∩ C)).dir.Adj a b ↔ H.dir.Adj a.1 b.1 := by
      intro _ _; rw [H.dir_induce]; exact Digraph.induce_adj
    have hdaC : ∀ {a b : C}, (H.induce C).dir.Adj a b ↔ H.dir.Adj a.1 b.1 := by
      intro _ _; rw [H.dir_induce]; exact Digraph.induce_adj
    have hFv' := isConvergingForest_iff.mp hFv
    refine isConvergingForest_iff_of_finite.mpr ⟨?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · intro ⟨x, hx⟩ hxx
      have liftC : ∀ {a b : ↥(W ∩ C)}, TransGen (H.induce (W ∩ C)).dir.Adj a b →
          TransGen (H.induce C).dir.Adj ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ := fun h ↦ by
        induction h with
        | single h1 => exact .single (hdaC.mpr (hdaWC.mp h1))
        | tail _ h1 ih => exact ih.tail (hdaC.mpr (hdaWC.mp h1))
      exact hFv'.1 ⟨x, hx.2⟩ (liftC hxx)
    · refine Set.eq_empty_iff_forall_notMem.mpr fun z huz ↦ ?_
      have : (⟨z.1, z.2.2⟩ : C) ∈ (H.induce C).dir.outNeighborSet ⟨u.1, u.2.2⟩ :=
        hdaC.mpr (hdaWC.mp ((H.induce (W ∩ C)).dir.mem_outNeighborSet_iff.mp huz))
      rw [hFv'.2.1 ⟨u.1, u.2.2⟩ hu] at this; exact this
    · obtain ⟨y, huy, huniq⟩ := hFv'.2.2.1 ⟨u.1, u.2.2⟩ hu
      have hyW : y.1 ∈ W :=
        hdescW ▸ H.mem_descendants_iff.mpr ⟨u.1, u.2.1, .single (hdaC.mp huy)⟩
      refine ⟨⟨y.1, hyW, y.2⟩, hdaWC.mpr (hdaC.mp huy), fun y' hy' ↦ ?_⟩
      exact Subtype.ext (congrArg (Subtype.val : C → U)
        (huniq ⟨y'.1, y'.2.2⟩ (hdaC.mpr (hdaWC.mp hy'))))
  refine ⟨hvwW, hdescW, fun c₀ hc₀ hwc₀ ↦
      ⟨hdescW ▸ H.mem_descendants_iff.mpr ⟨w, hvwW (by simp), .single hwc₀⟩, hc₀⟩,
    hTWC, hFWC, closure_eq_univ_of_isConvergingForest_of_isTree hFWC hTWC,
    fun S hvwS hdescS hconnSC ↦ hminLoop S hvwS hdescS fun x hx ↦ ?_⟩
  by_cases hxC : x ∈ C
  · rw [districtPathVertices_of_mem hTv hxC]
    have hsub := treePathVertices_subset_of_connected hTv
      ((bidirInduceInterIso H S C).connected_iff.mp hconnSC)
      (x := ⟨x, hxC⟩) (y := ⟨v, H.self_mem_district v⟩) hx (hvwS (by simp))
    rintro z ⟨u, hu, rfl⟩; exact hsub hu
  · rw [districtPathVertices_of_notMem hTv hxC]; exact Set.empty_subset _


end Papers.arxiv_2106_07523
