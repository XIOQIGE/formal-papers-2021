module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.Caterpillar.Basic

/-!
# Exterior Major Vertices and Tree Metric Dimension (Section 5 Intro)

Formalizes Section 5 intro of Tillquist, Frongillo, and Lladser (`arXiv:2106.14314v1`):
leaves (`SimpleGraph.IsLeaf`, `SimpleGraph.leafFinset`), exterior major vertices
(`IsExteriorMajor`, `extMajorFinset`, `assocLeaves`), Chartrand et al. (2000) Theorem 5
(`nonemptyMetricDim_eq_card_leaves_sub_extMajor`), and minimal resolving sets without degree-`2`
vertices (`minimal_resolving_eq_of_no_deg_two`).

## Source correspondence
* `arxiv.tex` (`arXiv:2106.14314v1`), Section 5 intro & Sec. 5.1.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

variable {V : Type*}

private lemma degree_eq_ncard_neighborSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = (G.neighborSet v).ncard := by
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset (G.neighborFinset v), coe_neighborFinset]

/-- A finite subset `R : Finset V` is a minimal non-truncated resolving set of `G`. -/
def IsMinResolving (G : SimpleGraph V) (R : Finset V) : Prop :=
  (R : Set V).Nonempty ∧ G.IsMetricGenerator (R : Set V) ∧ R.card = nonemptyMetricDim G

/-- Definitional expansion of `IsMinResolving`. -/
theorem isMinResolving_def (G : SimpleGraph V) (R : Finset V) :
    IsMinResolving G R ↔ (R : Set V).Nonempty ∧ G.IsMetricGenerator (R : Set V) ∧
      R.card = nonemptyMetricDim G := Iff.rfl

/-- Graph isomorphisms preserve `IsMinResolving`. -/
theorem isMinResolving_iso_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : Finset V) : IsMinResolving H (R.map e.toEquiv.toEmbedding) ↔ IsMinResolving G R := by
  have hcoe : (⇑e.toEquiv '' (R : Set V)) = ⇑e '' (R : Set V) := rfl
  rw [isMinResolving_def, isMinResolving_def, Finset.coe_map, Equiv.coe_toEmbedding,
    iso_nonemptyMetricDim_eq e, Finset.card_map, hcoe, e.isMetricGenerator_iff,
    Set.image_nonempty]

/-- `v` is an exterior major vertex if `deg v ≥ 3` and some path `v ↝ u` to a leaf has all
vertices other than `v` of degree at most `2`. -/
noncomputable def IsExteriorMajor (G : SimpleGraph V) (v : V) : Prop :=
  3 ≤ (G.neighborSet v).ncard ∧ ∃ u : V, G.IsLeaf u ∧
    ∃ p : G.Walk v u, p.IsPath ∧ ∀ w ∈ p.support, w ≠ v → (G.neighborSet w).ncard ≤ 2

/-- Definitional expansion of `IsExteriorMajor`. -/
theorem isExteriorMajor_def (G : SimpleGraph V) (v : V) :
    IsExteriorMajor G v ↔ 3 ≤ (G.neighborSet v).ncard ∧ ∃ u : V, G.IsLeaf u ∧
      ∃ p : G.Walk v u, p.IsPath ∧ ∀ w ∈ p.support, w ≠ v → (G.neighborSet w).ncard ≤ 2 := Iff.rfl

/-- On a tree `T`, `IsExteriorMajor T v` simplifies to using `hT.uniquePath v u`. -/
theorem isExteriorMajor_isTree_iff {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    IsExteriorMajor T v ↔ 3 ≤ (T.neighborSet v).ncard ∧ ∃ u : V, T.IsLeaf u ∧
      ∀ w ∈ (hT.uniquePath v u).support, w ≠ v → (T.neighborSet w).ncard ≤ 2 :=
  and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, hp, hd⟩ ↦ hT.uniquePath_eq_of_isPath hp ▸ hd,
      fun hd ↦ ⟨hT.uniquePath v u, hT.uniquePath_isPath v u, hd⟩⟩

/-- The finset of all exterior major vertices $\sigma(G)$ of a finite graph `G`. -/
noncomputable def extMajorFinset [Fintype V] (G : SimpleGraph V) : Finset V :=
  let _ := Classical.decPred (IsExteriorMajor G); Finset.univ.filter (IsExteriorMajor G)

/-- Membership in `extMajorFinset G`. -/
@[simp] theorem mem_extMajorFinset_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ extMajorFinset G ↔ IsExteriorMajor G v := by classical simp [extMajorFinset]

/-- The finset $\Delta(v)$ of leaves associated with a vertex `v` in `G`. -/
noncomputable def assocLeaves [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.IsLeaf u ∧ ∃ p : G.Walk v u, p.IsPath ∧
    ∀ w ∈ p.support, w ≠ v → (G.neighborSet w).ncard ≤ 2

/-- Membership in `assocLeaves G v`. -/
@[simp] theorem mem_assocLeaves_iff [Fintype V] {G : SimpleGraph V} {v u : V} :
    u ∈ assocLeaves G v ↔ G.IsLeaf u ∧ ∃ p : G.Walk v u, p.IsPath ∧
      ∀ w ∈ p.support, w ≠ v → (G.neighborSet w).ncard ≤ 2 := by classical simp [assocLeaves]

/-- Membership in `assocLeaves T v` on a tree `T` in terms of `hT.uniquePath v u`. -/
theorem mem_assocLeaves_isTree_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {v u : V} :
    u ∈ assocLeaves T v ↔ T.IsLeaf u ∧
      ∀ w ∈ (hT.uniquePath v u).support, w ≠ v → (T.neighborSet w).ncard ≤ 2 := by
  rw [mem_assocLeaves_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, hp, hd⟩ ↦ hT.uniquePath_eq_of_isPath hp ▸ hd,
    fun hd ↦ ⟨hT.uniquePath v u, hT.uniquePath_isPath v u, hd⟩⟩

/-- Every exterior major vertex `v` has a nonempty `assocLeaves G v` finset. -/
theorem assocLeaves_nonempty [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : v ∈ extMajorFinset G) : (assocLeaves G v).Nonempty :=
  let ⟨_, u, hu, hp⟩ := mem_extMajorFinset_iff.mp hv; ⟨u, mem_assocLeaves_iff.mpr ⟨hu, hp⟩⟩

private lemma two_le_ncard_of_adj [Finite V] {T : SimpleGraph V} {w a b : V} (hab : a ≠ b)
    (ha : T.Adj w a) (hb : T.Adj w b) : 2 ≤ (T.neighborSet w).ncard :=
  Set.ncard_pair hab ▸ Set.ncard_le_ncard
    (fun _ hz ↦ by rcases hz with rfl | rfl; exacts [ha, hb]) (Set.toFinite _)

private lemma isLeaf_of_max_dist_on {T : SimpleGraph V} (hT : T.IsTree) {o u : V} (S : Set V)
    (hne : u ≠ o) (hmax : ∀ z ∈ S, T.dist o z ≤ T.dist o u)
    (hcl : ∀ z, hT.IsChild o u z → z ∈ S) : T.IsLeaf u := by
  rw [isLeaf_iff_exists_neighborSet_eq_singleton]
  refine ⟨hT.treeParent o u, Set.ext fun z ↦ ⟨fun huz ↦ ?_,
    fun hz ↦ hz ▸ (hT.adj_treeParent hne).symm⟩⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp huz with hc | hp
  · have := hc.vertexLength_eq; have := hmax z (hcl z hc)
    rw [vertexLength_def, vertexLength_def] at *; omega
  · exact (hT.isChild_treeParent hne).unique_parent hp |>.symm

/-- Every finite nontrivial tree has at least two distinct leaves. -/
theorem exists_two_leaves_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ l₁ l₂ : V, l₁ ≠ l₂ ∧ T.IsLeaf l₁ ∧ T.IsLeaf l₂ := by
  have : Fintype V := Fintype.ofFinite V; obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun q ↦ T.dist q.1 q.2) ⟨(a, b), Finset.mem_univ _⟩
  have hpos := (hT.connected.pos_dist_of_ne hab).trans_le (hp_max (a, b) (Finset.mem_univ _))
  have huv : p.1 ≠ p.2 := fun h ↦ by simp [h] at hpos
  refine ⟨p.1, p.2, huv, isLeaf_of_max_dist_on hT Set.univ huv (fun z _ ↦ ?_)
    (fun _ _ ↦ trivial), isLeaf_of_max_dist_on hT Set.univ huv.symm
    (fun z _ ↦ hp_max (p.1, z) (Finset.mem_univ _)) (fun _ _ ↦ trivial)⟩
  rw [T.dist_comm (u := p.2) (v := z), T.dist_comm (u := p.2) (v := p.1)]
  exact hp_max (z, p.2) (Finset.mem_univ _)

/-- Distance from any vertex `x ≠ l` to a leaf `l` adjacent to `v` is `T.dist x v + 1`. -/
theorem dist_eq_add_one_of_adj_isLeaf {T : SimpleGraph V} (hT : T.IsTree) {v l x : V}
    (hvl : T.Adj v l) (hl : T.IsLeaf l) (hxl : x ≠ l) : T.dist x l = T.dist x v + 1 := by
  obtain ⟨z, hz⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp hl
  have hvz : v = z := by simpa [hz] using (mem_neighborSet T l v).mpr hvl.symm
  have hmem : x ∈ ({l}ᶜ : Set V) := hxl
  rw [← hT.biUnion_bridgeReachSet_neighborSet l, hz, Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨_, hy, hxy⟩; rw [Set.mem_singleton_iff.mp hy, ← hvz] at hxy
  simpa [T.dist_self] using hT.connected.dist_eq_add_one_add_of_isBridge
    (hT.isBridge_of_adj hvl) hxy (T.self_mem_bridgeReachSet l v)

/-- Twin-leaf pigeonhole lemma: in any finite tree `T`, if `R` is a metric generator of `T`,
then for every vertex `v`, at most one leaf adjacent to `v` can be omitted from `R`. -/
theorem card_adj_leaves_not_mem_le_one [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {R : Finset V} (hR : T.IsMetricGenerator (R : Set V))
    (v : V) : ((T.neighborFinset v).filter fun l ↦ T.degree l = 1 ∧ l ∉ R).card ≤ 1 := by
  by_contra hgt; obtain ⟨l₁, hl1, l₂, hl2, hne⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((T.neighborFinset v).filter fun l ↦ T.degree l = 1 ∧ l ∉ R).card)
  have h1 := Finset.mem_filter.mp hl1; have h2 := Finset.mem_filter.mp hl2
  obtain ⟨_, hr, hdiff⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hR hne
  exact hdiff ((dist_eq_add_one_of_adj_isLeaf hT ((mem_neighborFinset T v l₁).mp h1.1)
    (isLeaf_iff_degree_eq_one.mpr h1.2.1) (fun h ↦ h1.2.2 (h ▸ hr))).trans
    (dist_eq_add_one_of_adj_isLeaf hT ((mem_neighborFinset T v l₂).mp h2.1)
    (isLeaf_iff_degree_eq_one.mpr h2.2.1) (fun h ↦ h2.2.2 (h ▸ hr))).symm)

private lemma neighborSet_ncard_ge_three [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {o w c₁ c₂ : V} (hwo : w ≠ o) (hc1 : hT.IsChild o w c₁) (hc2 : hT.IsChild o w c₂)
    (hc12 : c₁ ≠ c₂) : 3 ≤ (T.neighborSet w).ncard := by
  have hp := hT.isChild_treeParent hwo
  have hne : ∀ {c}, hT.IsChild o w c → hT.treeParent o w ≠ c := fun hc h ↦ by
    have := hp.vertexLength_eq; have := hc.vertexLength_eq; rw [h] at *; omega
  exact (by rw [Set.ncard_insert_of_notMem (by simp [hne hc1, hne hc2]), Set.ncard_pair hc12] :
    ({hT.treeParent o w, c₁, c₂} : Set V).ncard = 3) ▸ Set.ncard_le_ncard
      (fun _ hz ↦ by rcases hz with rfl | rfl | rfl; exacts [hp.adj.symm, hc1.adj, hc2.adj])
      (Set.toFinite _)

private lemma max_common_split [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {o w₀ x y : V}
    (hw₀x : w₀ ∈ (hT.uniquePath o x).support) (hw₀y : w₀ ∈ (hT.uniquePath o y).support) :
    ∃ w ∈ (hT.uniquePath o x).support, w ∈ (hT.uniquePath o y).support ∧
      T.dist o w₀ ≤ T.dist o w ∧ (w ≠ x → ∃ c1, hT.IsChild o w c1 ∧
        (w ≠ y → ∃ c2, hT.IsChild o w c2 ∧ c1 ≠ c2)) := by classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hwm, hwmax⟩ := Finset.exists_max_image (Finset.univ.filter fun w ↦
    w ∈ (hT.uniquePath o x).support ∧ w ∈ (hT.uniquePath o y).support) (T.dist o)
    ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀x, hw₀y⟩⟩
  obtain ⟨hwx, hwy⟩ := (Finset.mem_filter.mp hwm).2
  refine ⟨w, hwx, hwy, hwmax w₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀x, hw₀y⟩),
    fun hnx ↦ ?_⟩
  obtain ⟨c1, ⟨hwc1, hxc1⟩, _⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := w) (v := x)).mp ⟨hwx, hnx.symm⟩
  refine ⟨c1, hwc1, fun hny ↦ ?_⟩
  obtain ⟨c2, ⟨hwc2, hyc2⟩, _⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := w) (v := y)).mp ⟨hwy, hny.symm⟩
  exact ⟨c2, hwc2, fun h ↦ by
    subst h; have := hwmax c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc1, hyc2⟩)
    have := hwc1.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at *; omega⟩

private lemma mem_uniquePath_of_mem_sector_isLeaf [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {o c l : V} (hoc : hT.IsChild o o c) (hl_sec : l ∈ hT.sector o c)
    (hl_leaf : T.IsLeaf l)
    (hdeg : ∀ w ∈ (hT.uniquePath o l).support, w ≠ o → (T.neighborSet w).ncard ≤ 2) :
    ∀ x ∈ hT.sector o c, x ∈ (hT.uniquePath o l).support := by
  intro x hx_sec; obtain ⟨w, _, hwl, hle, hsplit⟩ := max_common_split hT hx_sec hl_sec
  by_cases heqx : w = x; · exact heqx ▸ hwl
  have hw0 : w ≠ o := fun h ↦ by
    subst h; have := hoc.vertexLength_eq
    rw [vertexLength_def, vertexLength_def, T.dist_self] at *; omega
  obtain ⟨c1, hwc1, hsplit2⟩ := hsplit heqx
  by_cases heql : w = l
  · subst heql; have hp := hT.isChild_treeParent hw0
    have hne : hT.treeParent o w ≠ c1 := fun heq ↦ by
      have := hp.vertexLength_eq; have := hwc1.vertexLength_eq; rw [heq] at *; omega
    exact absurd (hl_leaf.eq_of_adj hp.adj.symm hwc1.adj) hne
  · obtain ⟨c2, hwc2, hc12⟩ := hsplit2 heql
    have := neighborSet_ncard_ge_three hT hw0 hwc1 hwc2 hc12; have := hdeg w hwl hw0; omega

private lemma exists_deepest_leaf_in_sector [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {o v a : V} (hva : hT.IsChild o v a)
    (hno3 : ∀ w ∈ hT.sector o a, (T.neighborSet w).ncard ≤ 2) :
    ∃ l : V, T.IsLeaf l ∧ l ∈ hT.sector o a ∧
      ∀ w ∈ (hT.uniquePath v l).support, w ≠ v → (T.neighborSet w).ncard ≤ 2 := by classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ hT.sector o a))
    (T.dist o) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.self_mem_sector o a⟩⟩
  have hlA := (Finset.mem_filter.mp hl_mem).2
  have hl0 : l ≠ o := fun h ↦ by
    have := hva.vertexLength_eq; have := hT.vertexLength_le_of_isAncestor hlA
    rw [vertexLength_def, vertexLength_def, h, T.dist_self] at *; omega
  refine ⟨l, isLeaf_of_max_dist_on hT (hT.sector o a) hl0
    (fun z hz ↦ hl_max z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
    (fun z hc ↦ hT.isAncestor_trans hlA hc.isAncestor), hlA, fun w hw hwp ↦ hno3 w ?_⟩
  have ha_ol : a ∈ (hT.uniquePath o l).support := hlA
  rw [← hT.uniquePath_append_of_mem_support (u := o) (v := v) (w := l)
    (hT.isAncestor_trans hva.isAncestor hlA), Walk.mem_support_append_iff] at ha_ol
  rw [← hT.uniquePath_append_of_mem_support (u := v) (v := a) (w := l) (ha_ol.resolve_left
    fun h ↦ by have := hT.vertexLength_le_of_isAncestor h; have := hva.vertexLength_eq; omega),
    Walk.mem_support_append_iff] at hw
  rcases hw with hw_va | hw_al
  · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_va
    rw [dist_eq_one_iff_adj.mpr hva.adj] at *; have := hT.connected.pos_dist_of_ne hwp.symm
    exact (hT.connected.dist_eq_zero_iff.mp (by omega) : w = a) ▸ hT.self_mem_sector o a
  · have := hT.isAncestor_iff_dist_add_dist_eq.mp hlA
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_al
    have := hT.connected.dist_triangle (u := o) (v := a) (w := w)
    have := hT.connected.dist_triangle (u := o) (v := w) (w := l)
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]; omega

/-- Every leaf of a finite tree `T` with `(extMajorFinset T).Nonempty` is associated with a unique
exterior major vertex. -/
theorem existsUnique_extMajor_of_isLeaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hne : (extMajorFinset T).Nonempty) {u : V} (hu : T.IsLeaf u) :
    ∃! v : V, v ∈ extMajorFinset T ∧ u ∈ assocLeaves T v := by classical
  obtain ⟨z, hz⟩ := hne
  obtain ⟨v, hvm, hv_min⟩ := Finset.exists_min_image (Finset.univ.filter fun w ↦
    w ∈ (hT.uniquePath u z).support ∧ 3 ≤ (T.neighborSet w).ncard) (T.dist u)
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT.uniquePath u z).end_mem_support,
      (mem_extMajorFinset_iff.mp hz).1⟩⟩
  obtain ⟨hvs, hv3⟩ := (Finset.mem_filter.mp hvm).2
  have hv_deg : ∀ w ∈ (hT.uniquePath v u).support, w ≠ v → (T.neighborSet w).ncard ≤ 2 :=
    fun w hw hwv ↦ by
      have hw_rev : w ∈ (hT.uniquePath u v).support := by
        rwa [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse] at hw
      by_contra hgt; have := hv_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hT.uniquePath_append_of_mem_support hvs, Walk.mem_support_append_iff]
        exact .inl hw_rev, by omega⟩)
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_rev
      have := hT.connected.pos_dist_of_ne hwv; omega
  refine ⟨v, ⟨mem_extMajorFinset_iff.mpr ((isExteriorMajor_isTree_iff hT v).mpr
    ⟨hv3, u, hu, hv_deg⟩), (mem_assocLeaves_isTree_iff hT).mpr ⟨hu, hv_deg⟩⟩, ?_⟩
  rintro v' ⟨hv'_ext, hu_v'⟩; have hv'3 := (mem_extMajorFinset_iff.mp hv'_ext).1
  have hrev : ∀ {x}, (∀ w ∈ (hT.uniquePath x u).support, w ≠ x → (T.neighborSet w).ncard ≤ 2) →
      ∀ w ∈ (hT.uniquePath u x).support, w ≠ x → (T.neighborSet w).ncard ≤ 2 := fun h w hw ↦
    h w (by rwa [← hT.uniquePath_reverse u _, Walk.support_reverse, List.mem_reverse])
  have hv_deg' := hrev hv_deg; have hv'_deg := hrev ((mem_assocLeaves_isTree_iff hT).mp hu_v').2
  by_contra hv_ne; obtain ⟨w, hwv, hwv', _, hsplit⟩ := max_common_split hT
    (hT.uniquePath u v).start_mem_support (hT.uniquePath u v').start_mem_support
  obtain ⟨c1, hwc1, hsplit2⟩ := hsplit fun h ↦ by
    subst h; have := hv'_deg w hwv' (Ne.symm hv_ne); omega
  obtain ⟨c2, hwc2, hc12⟩ := hsplit2 fun h ↦ by subst h; have := hv_deg' w hwv hv_ne; omega
  by_cases hwu : w = u
  · subst hwu; exact hc12 (hu.eq_of_adj hwc1.adj hwc2.adj)
  · have := neighborSet_ncard_ge_three hT hwu hwc1 hwc2 hc12
    have := hv_deg' w hwv fun h ↦ by subst h; have := hv'_deg w hwv' (Ne.symm hv_ne); omega
    omega

/-- `assocLeaves T v` partitions `T.leafFinset` when `(extMajorFinset T).Nonempty`. -/
theorem biUnion_assocLeaves_eq_leafFinset [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hne : (extMajorFinset T).Nonempty) :
    (extMajorFinset T).biUnion (assocLeaves T) = T.leafFinset := by
  ext u; rw [Finset.mem_biUnion, mem_leafFinset]
  exact ⟨fun ⟨_, _, hu⟩ ↦ (mem_assocLeaves_iff.mp hu).1, fun hu ↦
    let ⟨v, hv, _⟩ := existsUnique_extMajor_of_isLeaf hT hne hu; ⟨v, hv.1, hv.2⟩⟩

/-- The sets `assocLeaves T v` are pairwise disjoint over `extMajorFinset T`. -/
theorem pairwiseDisjoint_assocLeaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hne : (extMajorFinset T).Nonempty) :
    Set.PairwiseDisjoint (extMajorFinset T : Set V) (assocLeaves T) :=
  fun _ hv₁ _ hv₂ hne12 ↦ Finset.disjoint_left.mpr fun _ hu1 hu2 ↦ hne12
    ((existsUnique_extMajor_of_isLeaf hT hne (mem_assocLeaves_iff.mp hu1).1).unique
      ⟨hv₁, hu1⟩ ⟨hv₂, hu2⟩)

/-- `|T.leafFinset|` equals the sum of `|(assocLeaves T v)|` over `extMajorFinset T`. -/
theorem card_leafFinset_eq_sum_assocLeaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hne : (extMajorFinset T).Nonempty) :
    T.leafFinset.card = ∑ v ∈ extMajorFinset T, (assocLeaves T v).card := by classical
  rw [← biUnion_assocLeaves_eq_leafFinset hT hne,
    Finset.card_biUnion (pairwiseDisjoint_assocLeaves hT hne)]

private lemma exists_max_deg3_assoc [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (o c : V)
    (hdeg3 : ∃ z ∈ hT.sector o c, 3 ≤ (T.neighborSet z).ncard) :
    ∃ p ∈ extMajorFinset T, p ∈ hT.sector o c ∧ ∃ l₁ ∈ assocLeaves T p,
      ∃ l₂ ∈ assocLeaves T p, l₁ ≠ l₂ ∧ l₁ ∈ hT.sector o c ∧ l₂ ∈ hT.sector o c := by classical
  let _ := Classical.decRel T.Adj; obtain ⟨z, hz, hz3⟩ := hdeg3
  obtain ⟨p, hpm, hp_max⟩ := Finset.exists_max_image (Finset.univ.filter fun w ↦
    w ∈ hT.sector o c ∧ 3 ≤ (T.neighborSet w).ncard) (T.dist o)
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hz3⟩⟩
  obtain ⟨hp_sec, hp3⟩ := (Finset.mem_filter.mp hpm).2
  let chFin := (T.neighborFinset p).erase (hT.treeParent o p)
  have hch_is : ∀ a ∈ chFin, hT.IsChild o p a := fun a ha ↦ by
    rw [Finset.mem_erase, mem_neighborFinset] at ha
    exact ((hT.adj_iff_isChild_or_isChild (o := o)).mp ha.2).resolve_right fun hp' ↦
      ha.1 ((hT.isChild_treeParent hp'.ne_root).unique_parent hp').symm
  have hdeep : ∀ a ∈ chFin, ∃ l ∈ assocLeaves T p, l ∈ hT.sector o a ∧ l ∈ hT.sector o c :=
    fun a ha ↦ by
      have hpa := hch_is a ha; have ha_sec := hT.isAncestor_trans hp_sec hpa.isAncestor
      obtain ⟨l, hl_leaf, hlA, hl_p⟩ := exists_deepest_leaf_in_sector hT hpa fun w hw ↦ by
        by_contra hgt; have := hp_max w (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hT.isAncestor_trans ha_sec hw, by omega⟩)
        have := hpa.vertexLength_eq; have := hT.vertexLength_le_of_isAncestor hw
        rw [vertexLength_def, vertexLength_def] at *; omega
      exact ⟨l, (mem_assocLeaves_isTree_iff hT).mpr ⟨hl_leaf, hl_p⟩, hlA,
        hT.isAncestor_trans ha_sec hlA⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by
    rw [← degree_eq_ncard_neighborSet, SimpleGraph.degree] at hp3
    exact lt_of_lt_of_le (by omega) Finset.pred_card_le_card_erase : 1 < chFin.card)
  obtain ⟨l₁, hl1, hl1A, hl1C⟩ := hdeep a₁ ha₁; obtain ⟨l₂, hl2, hl2A, hl2C⟩ := hdeep a₂ ha₂
  exact ⟨p, mem_extMajorFinset_iff.mpr ((isExteriorMajor_isTree_iff hT p).mpr
    ⟨hp3, l₁, (mem_assocLeaves_isTree_iff hT).mp hl1⟩), hp_sec, l₁, hl1, l₂, hl2,
    fun heq ↦ Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne (hch_is a₁ ha₁)
      (hch_is a₂ ha₂) ha12) hl1A (heq ▸ hl2A), hl1C, hl2C⟩

/-- Every finite tree with `(extMajorFinset T).Nonempty` has an exterior major vertex with `≥ 2`
associated leaves. -/
theorem exists_extMajor_two_le_card_assocLeaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hne : (extMajorFinset T).Nonempty) : ∃ v ∈ extMajorFinset T, 2 ≤ (assocLeaves T v).card := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨p, hp_ext, _, l₁, hl1, l₂, hl2, hne12, -⟩ :=
    exists_max_deg3_assoc hT r r ⟨r, hT.self_mem_sector r r, (mem_extMajorFinset_iff.mp hr).1⟩
  exact ⟨p, hp_ext, Finset.one_lt_card.mpr ⟨l₁, hl1, l₂, hl2, hne12⟩⟩

private lemma eq_of_mem_sector_assocLeaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v c u₁ u₂ : V} (hc : hT.IsChild v v c) (hu₁ : u₁ ∈ assocLeaves T v)
    (hu₂ : u₂ ∈ assocLeaves T v) (h1c : u₁ ∈ hT.sector v c) (h2c : u₂ ∈ hT.sector v c) :
    u₁ = u₂ := by
  obtain ⟨h1a, h1b⟩ := (mem_assocLeaves_isTree_iff hT).mp hu₁
  obtain ⟨h2a, h2b⟩ := (mem_assocLeaves_isTree_iff hT).mp hu₂
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support
    (mem_uniquePath_of_mem_sector_isLeaf hT hc h2c h2a h2b u₁ h1c)
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support
    (mem_uniquePath_of_mem_sector_isLeaf hT hc h1c h1a h1b u₂ h2c)
  rw [T.dist_comm (u := u₂) (v := u₁)] at *; exact hT.connected.dist_eq_zero_iff.mp (by omega)

private lemma branch_sector_disjoint [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ c₁ c₂ u₁ u₂ : V} (hv₁ : v₁ ∈ extMajorFinset T) (hv₂ : v₂ ∈ extMajorFinset T)
    (hu₁ : u₁ ∈ assocLeaves T v₁) (hu₂ : u₂ ∈ assocLeaves T v₂) (hc₁ : hT.IsChild v₁ v₁ c₁)
    (hc₂ : hT.IsChild v₂ v₂ c₂) (hu₁c : u₁ ∈ hT.sector v₁ c₁) (hu₂c : u₂ ∈ hT.sector v₂ c₂)
    (hne : v₁ ≠ v₂ ∨ u₁ ≠ u₂) : Disjoint (hT.sector v₁ c₁) (hT.sector v₂ c₂) := by
  rcases eq_or_ne v₁ v₂ with rfl | hvne
  · exact hT.disjoint_sector_of_isChild_ne hc₁ hc₂ fun h ↦ (hne.resolve_left fun e ↦ e rfl)
      (eq_of_mem_sector_assocLeaves hT hc₁ hu₁ hu₂ hu₁c (h ▸ hu₂c))
  · rw [Set.disjoint_left]; intro x hx1 hx2
    have hpath : ∀ {v c u : V}, u ∈ assocLeaves T v → hT.IsChild v v c → u ∈ hT.sector v c →
        ∀ z ∈ hT.sector v c, z ∈ (hT.uniquePath v u).support := fun hu hc huc ↦
      mem_uniquePath_of_mem_sector_isLeaf hT hc huc
        ((mem_assocLeaves_isTree_iff hT).mp hu).1 ((mem_assocLeaves_isTree_iff hT).mp hu).2
    have hv2_not : v₂ ∉ hT.sector v₁ c₁ := fun hm ↦ by
      have := ((mem_assocLeaves_isTree_iff hT).mp hu₁).2 v₂ (hpath hu₁ hc₁ hu₁c v₂ hm) hvne.symm
      have := (mem_extMajorFinset_iff.mp hv₂).1; omega
    have := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hc₁.adj)
      ((hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hc₁.adj.symm) v₂).mpr
        ((hT.bridgeReachSet_eq_sector hc₁.adj).symm ▸ hv2_not))
      ((hT.bridgeReachSet_eq_sector hc₁.adj).symm ▸ hx1)
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support (hpath hu₂ hc₂ hu₂c x hx2)
    have := hT.connected.dist_triangle (u := c₁) (v := x) (w := u₂)
    have := dist_eq_one_iff_adj.mpr hc₁.adj ▸
      hT.connected.dist_triangle (u := v₁) (v := c₁) (w := u₂)
    have := hT.connected.dist_triangle (u := v₂) (v := v₁) (w := u₂)
    have := ((mem_assocLeaves_isTree_iff hT).mp hu₂).2 v₁
      (by rw [← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]; omega) hvne
    have := (mem_extMajorFinset_iff.mp hv₁).1; omega

private lemma dist_getVert_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) :
    ∀ i ≤ p.length, T.dist u (p.getVert i) = i ∧ T.dist (p.getVert i) v = p.length - i := by
  induction p with
  | nil => intro i hi; simp [Nat.le_zero.mp hi]
  | @cons a b c hab q ih =>
    intro i hi; have hlen : (Walk.cons hab q).length = T.dist a c := by
      rw [hT.uniquePath_eq_of_isPath hp, hT.uniquePath_length_eq_dist]
    cases i with
    | zero => simpa [Walk.getVert_zero, T.dist_self] using hlen.symm
    | succ j =>
      rw [Walk.length_cons] at hi hlen ⊢; obtain ⟨h1, h2⟩ := ih hp.of_cons j (by omega)
      have := dist_eq_one_iff_adj.mpr hab ▸
        hT.connected.dist_triangle (u := a) (v := b) (w := q.getVert j)
      have := hT.connected.dist_triangle (u := a) (v := q.getVert j) (w := c)
      rw [Walk.getVert_cons_succ, Nat.succ_sub_succ]; exact ⟨by omega, h2⟩

private lemma sum_assocLeaves_sub_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hne : (extMajorFinset T).Nonempty) : ∑ v ∈ extMajorFinset T, ((assocLeaves T v).card - 1) =
      T.leafFinset.card - (extMajorFinset T).card := by
  have h1 : ∑ v ∈ extMajorFinset T, ((assocLeaves T v).card - 1) + (extMajorFinset T).card =
      T.leafFinset.card := by
    rw [card_leafFinset_eq_sum_assocLeaves hT hne, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ by
      have := Finset.card_pos.mpr (assocLeaves_nonempty hv); omega
  omega

private lemma card_biUnion_erase_assocLeaves [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hne : (extMajorFinset T).Nonempty) {f : V → V}
    (hf : ∀ v ∈ extMajorFinset T, f v ∈ assocLeaves T v) :
    ((extMajorFinset T).biUnion fun v ↦ (assocLeaves T v).erase (f v)).card =
      T.leafFinset.card - (extMajorFinset T).card := by
  rw [Finset.card_biUnion (fun _ hv₁ _ hv₂ hne12 ↦ (pairwiseDisjoint_assocLeaves hT hne
    hv₁ hv₂ hne12).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)),
    ← sum_assocLeaves_sub_one hT hne]
  exact Finset.sum_congr rfl fun v hv ↦ Finset.card_erase_of_mem (hf v hv)

private lemma isMetricGenerator_biUnion_erase_assocLeaves [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hne : (extMajorFinset T).Nonempty) {f : V → V}
    (hf : ∀ v ∈ extMajorFinset T, f v ∈ assocLeaves T v) :
    let Sf : Finset V := (extMajorFinset T).biUnion fun v ↦ (assocLeaves T v).erase (f v)
    (Sf : Set V).Nonempty ∧ T.IsMetricGenerator (Sf : Set V) := by
  let Sf : Finset V := (extMajorFinset T).biUnion fun v ↦ (assocLeaves T v).erase (f v)
  obtain ⟨v2, hv2, hc2⟩ := exists_extMajor_two_le_card_assocLeaves hT hne
  have hSf_ne : (Sf : Set V).Nonempty :=
    let ⟨r, hr⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (hf v2 hv2)]; omega :
      0 < ((assocLeaves T v2).erase (f v2)).card)
    ⟨r, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v2, hv2, hr⟩)⟩
  refine ⟨hSf_ne, (hT.connected.isMetricGenerator_iff_dist _).mpr fun {u v} huv ↦ ?_⟩
  by_contra heq; push Not at heq
  obtain ⟨d, hd1, huv_dist⟩ : ∃ d : ℕ, 1 ≤ d ∧ T.dist u v = 2 * d := by
    obtain ⟨r₀, hr₀⟩ := hSf_ne
    have hmod2 : ∀ {a b : V} (q : T.Walk a b), (T.dist a r₀ + T.dist b r₀) % 2 = q.length % 2 :=
      fun q ↦ by induction q with | nil => simp; omega | @cons _ _ _ hxy _ _ =>
        rw [Walk.length_cons]; rcases (hT.adj_iff_isChild_or_isChild (o := r₀)).mp hxy with h | h
        all_goals (have := h.vertexLength_eq; simp only [vertexLength_def,
          T.dist_comm (u := r₀)] at *; omega)
    have hmod := hmod2 (hT.uniquePath u v); rw [hT.uniquePath_length_eq_dist] at hmod
    have := heq r₀ hr₀
    rw [T.dist_comm (u := r₀) (v := u), T.dist_comm (u := r₀) (v := v)] at this
    have := hT.connected.pos_dist_of_ne huv; exact ⟨T.dist u v / 2, by omega, by omega⟩
  let p := hT.uniquePath u v; let m : V := p.getVert d
  have hp_len : p.length = 2 * d := (hT.uniquePath_length_eq_dist u v).trans huv_dist
  obtain ⟨hm_u', hm_v⟩ := dist_getVert_of_isPath hT p (hT.uniquePath_isPath u v) d (by omega)
  have hm_u : T.dist m u = d := (T.dist_comm (u := m) (v := u)).trans hm_u'
  have hm_v' : T.dist m v = d := by change T.dist m v = p.length - d at hm_v; omega
  obtain ⟨c1, ⟨hmc1, hu_sec⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := m) (u := m)
    (v := u)).mp ⟨hT.isAncestor_root m u, fun h ↦ by rw [← h, T.dist_self] at hm_u; omega⟩
  obtain ⟨c2, ⟨hmc2, hv_sec⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := m) (u := m)
    (v := v)).mp ⟨hT.isAncestor_root m v, fun h ↦ by rw [← h, T.dist_self] at hm_v'; omega⟩
  have hc12 : c1 ≠ c2 := fun hceq ↦ by
    subst hceq; have := hT.isAncestor_iff_dist_add_dist_eq.mp hu_sec
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hv_sec
    rw [dist_eq_one_iff_adj.mpr hmc1.adj] at *
    have := hT.connected.dist_triangle (u := u) (v := c1) (w := v)
    rw [T.dist_comm (u := u) (v := c1)] at *; omega
  have hnot_sec : ∀ {a b x y : V}, hT.IsChild m m a → hT.IsChild m m b → a ≠ b →
      x ∈ hT.sector m a → y ∈ hT.sector m b → T.dist m x = T.dist m y →
      (∀ r ∈ Sf, T.dist r x = T.dist r y) → ∀ r ∈ Sf, r ∉ hT.sector m a :=
    fun {a b x y} hma hmb hab hx_sec hy_sec _ hxy_eq r hrSf hr_sec ↦ by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hr_sec
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hx_sec
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hy_sec
      rw [dist_eq_one_iff_adj.mpr hma.adj, dist_eq_one_iff_adj.mpr hmb.adj] at *
      have hxr := hT.connected.dist_triangle (u := x) (v := a) (w := r)
      have hry := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hmb.adj hma.adj hab.symm
        ((hT.bridgeReachSet_eq_sector hmb.adj).symm ▸ hy_sec)
        ((hT.bridgeReachSet_eq_sector hma.adj).symm ▸ hr_sec)
      rw [T.dist_comm (u := x) (v := a), T.dist_comm (u := x) (v := r)] at hxr
      rw [T.dist_comm (u := y) (v := b), T.dist_comm (u := y) (v := r)] at hry
      have := hxy_eq r hrSf; omega
  have hno1 := hnot_sec hmc1 hmc2 hc12 hu_sec hv_sec (hm_u.trans hm_v'.symm) heq
  have hno2 := hnot_sec hmc2 hmc1 hc12.symm hv_sec hu_sec (hm_v'.trans hm_u.symm)
    fun r hr ↦ (heq r hr).symm
  by_cases hm3 : 3 ≤ (T.neighborSet m).ncard
  · have hmemSf : ∀ p' ∈ extMajorFinset T, ∀ l ∈ assocLeaves T p', l ≠ f p' → l ∈ Sf :=
      fun p' hp' l hl hne ↦ Finset.mem_biUnion.mpr ⟨p', hp', Finset.mem_erase.mpr ⟨hne, hl⟩⟩
    have hleaf_sec : ∀ {a : V}, hT.IsChild m m a → (∀ r ∈ Sf, r ∉ hT.sector m a) →
        ∃ l ∈ assocLeaves T m, l ∈ hT.sector m a := fun {a} hma hno ↦
      let ⟨l, hl_leaf, hl_A, hl_p⟩ := exists_deepest_leaf_in_sector hT hma fun w hw ↦ by
        by_contra hgt; obtain ⟨p', hp', _, l₁, hl1, l₂, hl2, hl12, hl1s, hl2s⟩ :=
          exists_max_deg3_assoc hT m a ⟨w, hw, by omega⟩
        exact (eq_or_ne l₁ (f p')).elim
          (fun h1 ↦ hno l₂ (hmemSf p' hp' l₂ hl2 (h1 ▸ hl12.symm)) hl2s)
          (fun h1 ↦ hno l₁ (hmemSf p' hp' l₁ hl1 h1) hl1s)
      ⟨l, (mem_assocLeaves_isTree_iff hT).mpr ⟨hl_leaf, hl_p⟩, hl_A⟩
    obtain ⟨l1, hl1, hl1s⟩ := hleaf_sec hmc1 hno1; obtain ⟨l2, hl2, hl2s⟩ := hleaf_sec hmc2 hno2
    have hm_ext := mem_extMajorFinset_iff.mpr ((isExteriorMajor_isTree_iff hT m).mpr
      ⟨hm3, l1, (mem_assocLeaves_isTree_iff hT).mp hl1⟩)
    have hl12 : l1 ≠ l2 := fun h ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne hmc1 hmc2 hc12) hl1s (h ▸ hl2s)
    exact (eq_or_ne l1 (f m)).elim
      (fun h1 ↦ hno2 l2 (hmemSf m hm_ext l2 hl2 (h1 ▸ hl12.symm)) hl2s)
      (fun h1 ↦ hno1 l1 (hmemSf m hm_ext l1 hl1 h1) hl1s)
  · have hm_nbr : T.neighborSet m = {c1, c2} := (Set.eq_of_subset_of_ncard_le (fun _ hz ↦ by
      rcases hz with rfl | rfl; exacts [hmc1.adj, hmc2.adj]) (by rw [Set.ncard_pair hc12]; omega)
      (Set.toFinite _)).symm
    obtain ⟨r0, hr0⟩ := hSf_ne
    have hr0_mem : r0 ∈ ({m}ᶜ : Set V) := fun heq ↦ by
      have hrl := (mem_assocLeaves_iff.mp (Finset.mem_erase.mp
        (Finset.mem_biUnion.mp (Finset.mem_coe.mp hr0)).choose_spec.2).2).1
      subst heq; rw [isLeaf_iff_ncard_neighborSet_eq_one, hm_nbr, Set.ncard_pair hc12] at hrl
      omega
    rw [← hT.biUnion_bridgeReachSet_neighborSet m, hm_nbr, Set.mem_iUnion₂] at hr0_mem
    rcases hr0_mem with ⟨_, rfl | rfl, hy_br⟩
    · exact hno1 r0 hr0 ((hT.bridgeReachSet_eq_sector hmc1.adj).symm ▸ hy_br)
    · exact hno2 r0 hr0 ((hT.bridgeReachSet_eq_sector hmc2.adj).symm ▸ hy_br)

/-- **Chartrand et al. (2000), Theorem 5**: for any finite tree `T` with at least one exterior
major vertex (`(extMajorFinset T).Nonempty`), $\beta(T) = |\ell(T)| - |\sigma(T)|$. -/
theorem nonemptyMetricDim_eq_card_leaves_sub_extMajor [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hne : (extMajorFinset T).Nonempty) :
    nonemptyMetricDim T = T.leafFinset.card - (extMajorFinset T).card := by classical
  have : Nonempty V := hT.connected.nonempty; apply le_antisymm
  · let f' : V → V := fun v ↦
      if hv : v ∈ extMajorFinset T then (assocLeaves_nonempty hv).choose else v
    have hf' : ∀ v ∈ extMajorFinset T, f' v ∈ assocLeaves T v := fun v hv ↦ by
      dsimp only [f']; split_ifs; exact (assocLeaves_nonempty hv).choose_spec
    let hSf := isMetricGenerator_biUnion_erase_assocLeaves hT hne hf'
    exact (nonemptyMetricDim_le_of_isMetricGenerator hSf.1 hSf.2).trans_eq
      (card_biUnion_erase_assocLeaves hT hne hf')
  · obtain ⟨R, hR_card, _, hR_gen⟩ := exists_finset_card_eq_nonemptyMetricDim T
    rw [← hR_card, ← sum_assocLeaves_sub_one hT hne]
    let br : V → V → Set V := fun v u ↦
      {x : V | ∃ c : V, hT.IsChild v v c ∧ u ∈ hT.sector v c ∧ x ∈ hT.sector v c}
    let hit : V → Finset V := fun v ↦ (assocLeaves T v).filter fun u ↦ ∃ r ∈ R, r ∈ br v u
    have hhit_ge : ∀ v ∈ extMajorFinset T, (assocLeaves T v).card - 1 ≤ (hit v).card :=
      fun v hv ↦ by
        have hmiss : ((assocLeaves T v).filter fun u ↦ ¬ ∃ r ∈ R, r ∈ br v u).card ≤ 1 := by
          by_contra hgt; obtain ⟨u₁, hu1, u₂, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega :
            1 < ((assocLeaves T v).filter fun u ↦ ¬ ∃ r ∈ R, r ∈ br v u).card)
          have hu1' := Finset.mem_filter.mp hu1; have hu2' := Finset.mem_filter.mp hu2
          have hex_ch : ∀ {u}, u ∈ assocLeaves T v → ∃ c, hT.IsChild v v c ∧ u ∈ hT.sector v c :=
            fun {u} hu ↦ ((hT.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := u)).mp
              ⟨hT.isAncestor_root v u, fun h ↦ by
                have := (mem_extMajorFinset_iff.mp hv).1; have := (mem_assocLeaves_iff.mp hu).1
                rw [isLeaf_iff_ncard_neighborSet_eq_one] at *; subst h; omega⟩).exists
          obtain ⟨c1, hc1, hu1c⟩ := hex_ch hu1'.1; obtain ⟨c2, hc2, hu2c⟩ := hex_ch hu2'.1
          have hc12 : c1 ≠ c2 := fun heq ↦
            hu12 (eq_of_mem_sector_assocLeaves hT hc1 hu1'.1 hu2'.1 hu1c (heq ▸ hu2c))
          obtain ⟨r, hr, hdiff⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hR_gen hc12
          have hdc : ∀ {u' c'}, hT.IsChild v v c' → u' ∈ hT.sector v c' →
              (¬ ∃ r ∈ R, r ∈ br v u') → T.dist c' r = 1 + T.dist v r := fun hc' huc' hnot ↦ by
            simpa [T.dist_self] using hT.connected.dist_eq_add_one_add_of_isBridge
              (hT.isBridge_of_adj hc'.adj.symm) (T.self_mem_bridgeReachSet _ v)
              ((hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
                (hT.isBridge_of_adj hc'.adj.symm) r).mpr fun hs ↦ hnot ⟨r, Finset.mem_coe.mp hr,
                  _, hc', huc', (hT.bridgeReachSet_eq_sector hc'.adj) ▸ hs⟩)
          have := hdc hc1 hu1c hu1'.2; have := hdc hc2 hu2c hu2'.2
          rw [T.dist_comm (u := r) (v := c1), T.dist_comm (u := r) (v := c2)] at hdiff; omega
        have hsp := Finset.card_filter_add_card_filter_not (s := assocLeaves T v)
          (p := fun u ↦ ∃ r ∈ R, r ∈ br v u)
        change (hit v).card + _ = (assocLeaves T v).card at hsp; omega
    let pairs : Finset (Σ _ : V, V) := (extMajorFinset T).sigma hit
    have hpairs : ∀ p ∈ pairs, ∃ r ∈ R, r ∈ br p.1 p.2 := fun ⟨_, _⟩ hp ↦
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    let g : (Σ _ : V, V) → V := fun p ↦ if hp : p ∈ pairs then (hpairs p hp).choose else p.1
    have hg_inj : Set.InjOn g (pairs : Set (Σ _ : V, V)) := by
      rintro ⟨v₁, u₁⟩ hp₁ ⟨v₂, u₂⟩ hp₂ heq; simp only [Finset.mem_coe] at hp₁ hp₂
      obtain ⟨c1, hc1, hu1c, hr1⟩ := (hpairs _ hp₁).choose_spec.2
      simp only [g, hp₁, hp₂, ↓reduceDIte] at heq
      obtain ⟨c2, hc2, hu2c, hr2⟩ : (hpairs _ hp₁).choose ∈ br v₂ u₂ :=
        heq ▸ (hpairs _ hp₂).choose_spec.2
      by_contra hne_p
      exact Set.disjoint_left.mp (branch_sector_disjoint hT (Finset.mem_sigma.mp hp₁).1
        (Finset.mem_sigma.mp hp₂).1 (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1 hc1 hc2 hu1c hu2c
        ((eq_or_ne v₁ v₂).elim (fun hv ↦ .inr fun hu ↦ hne_p (by subst hv hu; rfl)) .inl))
        hr1 hr2
    calc ∑ v ∈ extMajorFinset T, ((assocLeaves T v).card - 1)
        ≤ ∑ v ∈ extMajorFinset T, (hit v).card := Finset.sum_le_sum hhit_ge
      _ = pairs.card := (Finset.card_sigma (extMajorFinset T) hit).symm
      _ ≤ R.card := Finset.card_le_card_of_injOn g (fun p hp ↦ by
          simp only [g, Finset.mem_coe.mp hp, ↓reduceDIte]; exact (hpairs p hp).choose_spec.1)
          hg_inj

/-- If `T` has no vertices of degree `2`, `assocLeaves T v` for `deg v ≥ 3` is its adjacent
leaves. -/
theorem mem_assocLeaves_iff_adj_of_no_deg_two [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnodeg2 : ∀ w : V, (T.neighborSet w).ncard ≠ 2) {v u : V}
    (hv3 : 3 ≤ (T.neighborSet v).ncard) : u ∈ assocLeaves T v ↔ T.Adj v u ∧ T.IsLeaf u := by
  rw [mem_assocLeaves_isTree_iff hT]
  refine ⟨fun ⟨hl, hd⟩ ↦ ⟨?_, hl⟩, fun ⟨hadj, hl⟩ ↦ ⟨hl, fun w hw hwv ↦ ?_⟩⟩
  · have huv : u ≠ v := fun h ↦ by
      rw [isLeaf_iff_ncard_neighborSet_eq_one] at hl; subst h; omega
    have hpos : 0 < (hT.uniquePath v u).length :=
      hT.uniquePath_length_eq_dist v u ▸ hT.connected.pos_dist_of_ne huv.symm
    generalize hp : hT.uniquePath v u = p at hpos hd; cases p with
    | nil => simp at hpos
    | @cons _ w _ hvw q => cases q with
      | nil => exact hvw
      | @cons _ y _ hwy _ =>
        exfalso; have := hd w (hp ▸ (by simp : w ∈ (Walk.cons hvw _).support)) hvw.ne.symm
        have := hnodeg2 w; have hvy : v ≠ y := fun h ↦ by
          subst h; have hnd := (hp ▸ hT.uniquePath_isPath v u).support_nodup; simp at hnd
        have := two_le_ncard_of_adj hvy hvw.symm hwy; omega
  · have heq : hT.uniquePath v u = Walk.cons hadj .nil :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))).symm
    rw [heq, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact absurd rfl hwv
    · rw [isLeaf_iff_ncard_neighborSet_eq_one] at hl; omega

/-- If `T` is a finite tree with no vertices of degree `2` and `3 ≤ |V|`, then
`extMajorFinset T` is nonempty. -/
theorem nonempty_extMajorFinset_of_no_deg_two [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnodeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (hn3 : 3 ≤ Fintype.card V) :
    (extMajorFinset T).Nonempty := by classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, _, _, hl, -⟩ := exists_two_leaves_of_isTree hT
  obtain ⟨v, hv⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp hl
  have hadj : T.Adj l v := by rw [← mem_neighborSet, hv]; rfl
  have := ((Set.ncard_pos (Set.toFinite (T.neighborSet v))).mpr ⟨l, hadj.symm⟩).ne'
  have hv_ne1 : (T.neighborSet v).ncard ≠ 1 := fun hv1 ↦ by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hv1
    have hlw : l = w := by simpa [hw] using (mem_neighborSet T v l).mpr hadj.symm
    subst hlw; have hc := hT.ncard_bridgeReachSet_add_swap hadj
    rw [(by simp [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hadj, hv] :
        T.bridgeReachSet l v = {l}),
      (by simp [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hadj.symm, hw] :
        T.bridgeReachSet v l = {v}),
      Set.ncard_singleton, Set.ncard_singleton] at hc; omega
  have hv3 : 3 ≤ (T.neighborSet v).ncard := by have := hnodeg2 v; omega
  refine ⟨v, mem_extMajorFinset_iff.mpr ((isExteriorMajor_isTree_iff hT v).mpr ⟨hv3, l,
    isLeaf_iff_exists_neighborSet_eq_singleton.mpr ⟨v, hv⟩, fun w hw hwv ↦ ?_⟩)⟩
  have heq : hT.uniquePath v l = Walk.cons hadj.symm .nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne.symm]))).symm
  rw [heq, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
  rcases hw with rfl | rfl; exacts [absurd rfl hwv, by rw [hv, Set.ncard_singleton]; omega]

/-- Every selector choice over `extMajorFinset T` yields a minimal resolving set. -/
theorem isMinResolving_biUnion_erase_assocLeaves [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hne : (extMajorFinset T).Nonempty) {f : V → V}
    (hf : ∀ v ∈ extMajorFinset T, f v ∈ assocLeaves T v) :
    IsMinResolving T ((extMajorFinset T).biUnion fun v ↦ (assocLeaves T v).erase (f v)) :=
  let h := isMetricGenerator_biUnion_erase_assocLeaves hT hne hf
  ⟨h.1, h.2, (card_biUnion_erase_assocLeaves hT hne hf).trans
    (nonemptyMetricDim_eq_card_leaves_sub_extMajor hT hne).symm⟩

/-- Equivalence characterization of minimal non-truncated resolving sets on a finite tree `T` with
no vertices of degree `2` and `3 ≤ |V|`. -/
theorem minimal_resolving_eq_of_no_deg_two [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnodeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (hn3 : 3 ≤ Fintype.card V)
    (R : Finset V) : IsMinResolving T R ↔ ∃ f : V → V,
      (∀ v ∈ extMajorFinset T, f v ∈ assocLeaves T v) ∧
        R = (extMajorFinset T).biUnion fun v ↦ (assocLeaves T v).erase (f v) := by classical
  have hne := nonempty_extMajorFinset_of_no_deg_two hT hnodeg2 hn3
  refine ⟨fun ⟨_, hRgen, hRcard⟩ ↦ ?_,
    fun ⟨f, hf, hR⟩ ↦ hR ▸ isMinResolving_biUnion_erase_assocLeaves hT hne hf⟩
  let L := (extMajorFinset T).biUnion (assocLeaves T)
  have hdisj := pairwiseDisjoint_assocLeaves hT hne
  have hi : ∀ v, (assocLeaves T v).filter (· ∈ R) = R ∩ assocLeaves T v := fun v ↦ by
    ext x; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  have hge_v : ∀ v ∈ extMajorFinset T, (assocLeaves T v).card - 1 ≤ (R ∩ assocLeaves T v).card :=
    fun v hv ↦ by
      have hsub : (assocLeaves T v).filter (· ∉ R) =
          (T.neighborFinset v).filter fun l ↦ T.degree l = 1 ∧ l ∉ R := by
        ext x; simp only [Finset.mem_filter, mem_neighborFinset, ← isLeaf_iff_degree_eq_one,
          mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 (mem_extMajorFinset_iff.mp hv).1,
          and_assoc]
      have := hsub ▸ card_adj_leaves_not_mem_le_one hT hRgen v
      have := Finset.card_filter_add_card_filter_not (s := assocLeaves T v) (p := (· ∈ R))
      rw [hi] at *; omega
  have hdisj_R : Set.PairwiseDisjoint (extMajorFinset T : Set V) fun v ↦ R ∩ assocLeaves T v :=
    fun _ hv₁ _ hv₂ hne12 ↦
      (hdisj hv₁ hv₂ hne12).mono Finset.inter_subset_right Finset.inter_subset_right
  have hbi : (extMajorFinset T).biUnion (fun v ↦ R ∩ assocLeaves T v) = R ∩ L := by
    ext x; simp only [L, Finset.mem_biUnion, Finset.mem_inter]; tauto
  have hcard_sum : ∑ v ∈ extMajorFinset T, (R ∩ assocLeaves T v).card = (R ∩ L).card :=
    (Finset.card_biUnion hdisj_R).symm.trans (congrArg Finset.card hbi)
  have hsum_le := (Finset.sum_le_sum hge_v).trans_eq hcard_sum
  have hR_eq : R.card = ∑ v ∈ extMajorFinset T, ((assocLeaves T v).card - 1) :=
    hRcard.trans ((nonemptyMetricDim_eq_card_leaves_sub_extMajor hT hne).trans
      (sum_assocLeaves_sub_one hT hne).symm)
  have hRL_le := Finset.card_le_card (Finset.inter_subset_left (s₁ := R) (s₂ := L))
  have hcard_eq : ∀ v ∈ extMajorFinset T,
      (R ∩ assocLeaves T v).card = (assocLeaves T v).card - 1 := fun v hv ↦
    ((Finset.sum_eq_sum_iff_of_le hge_v).mp (by omega) v hv).symm
  have hex_one : ∀ v ∈ extMajorFinset T, ∃ x, (assocLeaves T v).filter (· ∉ R) = {x} := fun v hv ↦
    Finset.card_eq_one.mp (by
      have := Finset.card_filter_add_card_filter_not (s := assocLeaves T v) (p := (· ∈ R))
      have := Finset.card_pos.mpr (assocLeaves_nonempty hv); rw [hi, hcard_eq v hv] at *; omega)
  let f : V → V := fun v ↦ if hv : v ∈ extMajorFinset T then (hex_one v hv).choose else v
  have hf_mem : ∀ v ∈ extMajorFinset T, f v ∈ assocLeaves T v ∧ f v ∉ R := fun v hv ↦ by
    have hs := Finset.mem_singleton_self (hex_one v hv).choose
    rw [← (hex_one v hv).choose_spec, Finset.mem_filter] at hs
    simp only [f, hv, ↓reduceDIte]; exact hs
  refine ⟨f, fun v hv ↦ (hf_mem v hv).1, ?_⟩
  rw [← Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := R) (s₂ := L)) (by omega),
    ← hbi]
  exact Finset.biUnion_congr rfl fun v hv ↦ Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, fun h ↦
      (hf_mem v hv).2 (Finset.mem_inter.mp h).1⟩)
    (by rw [Finset.card_erase_of_mem (hf_mem v hv).1, hcard_eq v hv])

end Papers.arxiv_2106_14314
