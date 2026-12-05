module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. M. Mynhardt, L. Neilson, "Lower Bound
   and Exact Values for the Boundary Independence Broadcast Number of a Tree", arXiv:2105.02312,
   https://arxiv.org/abs/2105.02312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02312.Defs

/-!
# Endpaths, Branch Subtrees, and Interior Tree Decompositions

Reusable tree-path, endpath-neighborhood, branch-subtree convexity, and interior-vertex
decomposition APIs for `arXiv:2105.02312v1`, built on `Papers.arxiv_2105_02312.Defs`.

## Main declarations

- **Tree path distances**: `IsTree.dist_add_dist_eq_of_mem_support`,
  `IsTree.mem_support_iff_dist_add_dist_eq`, `IsTree.dist_getVert_of_isPath`,
  `IsTree.dist_getVert_end_of_isPath`.
- **Endpath neighborhoods and balls**: `IsEndpath.ne_of_isBranchVertex`,
  `IsEndpath.one_le_length_of_isBranchVertex`, `IsTree.mem_support_of_dist_le_endpath`,
  `IsTree.mem_support_or_adj_of_dist_le_endpath_add_one`,
  `IsTree.mem_branchSubtreeVerts_of_dist_le`, `IsTree.adj_mem_branchSubtreeVerts_of_ne`,
  `IsTree.exists_adj_notMem_branchSubtreeVerts_of_mem_smallLeafBranchSet`,
  `IsTree.dist_add_one_le_eccent_of_mem_smallLeafBranchSet`,
  `IsTree.dist_add_one_le_eccent_of_mem_branchEqSet_one`.
- **Branch subtree convexity and metric preservation**:
  `IsTree.path_support_subset_branchSubtreeVerts`, `IsTree.dist_branchSubtree_eq`,
  `IsTree.branchSubtreeVerts_eq_singleton_of_mem_branchEqSet_zero`.
- **Interior vertices and two-branch trees**: `disjoint_leafSet_interiorVerts`,
  `IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne`,
  `IsTree.exists_branchLeaves_mem_supp_of_disjoint_branchVertexSet`,
  `IsTree.two_le_ncard_branchLeaves_of_branchNum_eq_two`,
  `IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two`,
  `IsTree.rhoNum_eq_zero_of_branchNum_eq_two`.

## Source correspondence

Corresponds to the endpath, branch-subtree, and `R(T)` properties used in `arXiv:2105.02312v1`,
Sections `\ref{SecTreeDefs}`, `\ref{Sec_lower_pf}`, and `\ref{Thm_b(T)2_pf}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Walk, Path, and Distance Helpers in Trees -/

section TreePathDist

variable {V : Type*}

/-- In a tree, any vertex lying on a `u`–`v` path satisfies the metric additivity identity
`T.dist u w + T.dist w v = T.dist u v`. -/
theorem IsTree.dist_add_dist_eq_of_mem_support {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} {p : T.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support) :
    T.dist u w + T.dist w v = T.dist u v := by
  classical
  obtain ⟨q, r, hq, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hw
  rw [hT.dist_eq_length_of_isPath hq, hT.dist_eq_length_of_isPath hr,
    hT.dist_eq_length_of_isPath hp, Walk.length_append]

/-- In a tree, a vertex `w` lies on the unique `u`–`v` path iff
`T.dist u w + T.dist w v = T.dist u v`. -/
theorem IsTree.mem_support_iff_dist_add_dist_eq {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} {p : T.Walk u v} (hp : p.IsPath) :
    w ∈ p.support ↔ T.dist u w + T.dist w v = T.dist u v := by
  refine ⟨IsTree.dist_add_dist_eq_of_mem_support hT hp, fun hsum ↦ ?_⟩
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath u w
  obtain ⟨r, hr⟩ := hT.connected.exists_isPath w v
  have hlen : (q.append r).length = T.dist u v := by
    rw [Walk.length_append, ← hT.dist_eq_length_of_isPath hq,
      ← hT.dist_eq_length_of_isPath hr, hsum]
  have hqr : (q.append r).IsPath := (q.append r).isPath_of_length_eq_dist hlen
  have heq : p = q.append r :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q.append r, hqr⟩)
  rw [heq]
  exact q.support_subset_support_append_left r q.end_mem_support

/-- Along a `u`–`v` path `p` in a tree, the `i`-th vertex (`i ≤ p.length`) is at distance `i` from
the start `u`. -/
theorem IsTree.dist_getVert_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    T.dist u (p.getVert i) = i := by
  rw [hT.dist_eq_length_of_isPath (hp.take i), Walk.take_length, min_eq_left hi]

/-- Along a `u`–`v` path `p` in a tree, the `i`-th vertex is at distance `p.length - i` from the
end `v`. -/
theorem IsTree.dist_getVert_end_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) (i : ℕ) :
    T.dist (p.getVert i) v = p.length - i := by
  rw [hT.dist_eq_length_of_isPath (hp.drop i), Walk.drop_length]

end TreePathDist

/-! ### 2. Endpath Neighborhoods and Distance Balls -/

section EndpathBalls

variable {V : Type*}

/-- An endpath starting at a branch vertex has distinct endpoints (`b ≠ l`). -/
theorem IsEndpath.ne_of_isBranchVertex {T : SimpleGraph V} {b l : V} {p : T.Walk b l}
    (hp : IsEndpath T p) (hb : b ∈ T.branchVertexSet) : b ≠ l := by
  rintro rfl
  exact (T.mem_branchVertexSet_iff.mp hb).not_isLeaf (isEndpath_iff.mp hp).2.1

/-- An endpath starting at a branch vertex has length at least `1`. -/
theorem IsEndpath.one_le_length_of_isBranchVertex {T : SimpleGraph V} {b l : V} {p : T.Walk b l}
    (hp : IsEndpath T p) (hb : b ∈ T.branchVertexSet) : 1 ≤ p.length :=
  Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (hp.ne_of_isBranchVertex hb))

/-- Three pairwise distinct neighbors of a vertex contradict its membership in `degTwoSet T`. -/
private lemma eq_of_mem_degTwoSet_of_ne' {T : SimpleGraph V} {w prev u v : V}
    (hw : w ∈ degTwoSet T) (hprev : T.Adj w prev) (hu : T.Adj w u) (hv : T.Adj w v)
    (hup : u ≠ prev) (hvp : v ≠ prev) : u = v := by
  by_contra huv
  exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hw
    (T.mem_branchVertexSet_iff.mpr ⟨prev, u, v, hprev, hu, hv, hup.symm, hvp.symm, huv⟩)

/-- Deterministic trajectory along an endpath reversed from its leaf: any path `q` from the leaf
`l` of length at most `r.length` must coincide vertex-by-vertex with `r = p.reverse`. -/
private lemma getVert_eq_of_isEndpath_reverse {T : SimpleGraph V} {l b z : V}
    {r : T.Walk l b} {q : T.Walk l z} (hl : T.IsLeaf l) (hr : r.IsPath) (hq : q.IsPath)
    (hdeg : ∀ x ∈ r.support, x ≠ l → x ≠ b → x ∈ degTwoSet T) (hlen : q.length ≤ r.length) :
    ∀ i ≤ q.length, q.getVert i = r.getVert i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rcases i with _ | _ | k
    · simp
    · have hq1 : 0 < q.length := by omega
      have hr1 : 0 < r.length := by omega
      have hadj_q : T.Adj l (q.getVert 1) := by simpa using q.adj_getVert_succ hq1
      have hadj_r : T.Adj l (r.getVert 1) := by simpa using r.adj_getVert_succ hr1
      exact hl.eq_of_adj hadj_q hadj_r
    · have hk_eq : q.getVert k = r.getVert k := ih k (by omega) (by omega)
      have hk1_eq : q.getVert (k + 1) = r.getVert (k + 1) := ih (k + 1) (by omega) (by omega)
      have hk1_lt_q : k + 1 < q.length := by omega
      have hk1_lt_r : k + 1 < r.length := by omega
      let w := r.getVert (k + 1)
      let prev := r.getVert k
      have hw_mem : w ∈ r.support := r.getVert_mem_support (k + 1)
      have hw_l : w ≠ l := fun h ↦ by
        have := (hr.getVert_eq_start_iff (by omega : k + 1 ≤ r.length)).mp h
        omega
      have hw_b : w ≠ b := fun h ↦ by
        have := (hr.getVert_eq_end_iff (by omega : k + 1 ≤ r.length)).mp h
        omega
      have hw_deg : w ∈ degTwoSet T := hdeg w hw_mem hw_l hw_b
      have hprev : T.Adj w prev := (r.adj_getVert_succ (by omega : k < r.length)).symm
      have hr2 : T.Adj w (r.getVert (k + 2)) := r.adj_getVert_succ hk1_lt_r
      have hq2 : T.Adj w (q.getVert (k + 2)) := by
        simpa [w, hk1_eq] using q.adj_getVert_succ hk1_lt_q
      have hr_ne : r.getVert (k + 2) ≠ prev := fun h ↦ by
        have hinj := hr.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) h
        omega
      have hq_ne : q.getVert (k + 2) ≠ prev := fun h ↦ by
        dsimp only [prev] at h
        rw [← hk_eq] at h
        have hinj := hq.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) h
        omega
      exact eq_of_mem_degTwoSet_of_ne' hw_deg hprev hq2 hr2 hq_ne hr_ne

/-- In a tree, every vertex `z` within distance `T.dist b l` of a branch leaf
`l ∈ branchLeaves T b` lies on the `b`–`l` endpath. -/
theorem IsTree.mem_support_of_dist_le_endpath {T : SimpleGraph V} (hT : T.IsTree) {b l z : V}
    (hl : l ∈ branchLeaves T b) {p : T.Walk b l} (hp : p.IsPath)
    (hdist : T.dist l z ≤ T.dist b l) : z ∈ p.support := by
  have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
  have hl_leaf : T.IsLeaf l := (isEndpath_iff.mp hend).2.1
  have hdeg_p : ∀ x ∈ p.support, x ≠ b → x ≠ l → x ∈ degTwoSet T :=
    (isEndpath_iff.mp hend).2.2
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath l z
  have hlen : q.length ≤ p.reverse.length := by
    rw [Walk.length_reverse, ← hT.dist_eq_length_of_isPath hp, ← hT.dist_eq_length_of_isPath hq]
    exact hdist
  have hdeg_r : ∀ x ∈ p.reverse.support, x ≠ l → x ≠ b → x ∈ degTwoSet T := fun x hx hxl hxb ↦
    hdeg_p x (by simpa [Walk.support_reverse] using hx) hxb hxl
  have hz : q.getVert q.length = p.reverse.getVert q.length :=
    getVert_eq_of_isEndpath_reverse hl_leaf hp.reverse hq hdeg_r hlen q.length le_rfl
  rw [Walk.getVert_length] at hz
  have hz_mem : z ∈ p.reverse.support := hz ▸ p.reverse.getVert_mem_support q.length
  simpa [Walk.support_reverse] using hz_mem

/-- In a tree, any vertex `z` within distance `T.dist b l + 1` of `l ∈ branchLeaves T b` either
lies on the `b`–`l` path at distance `≤ T.dist b l` from `l`, or is adjacent to `b` at distance
`T.dist b l + 1` from `l`. -/
theorem IsTree.mem_support_or_adj_of_dist_le_endpath_add_one {T : SimpleGraph V} (hT : T.IsTree)
    {b l z : V} (hl : l ∈ branchLeaves T b) {p : T.Walk b l} (hp : p.IsPath)
    (hdist : T.dist l z ≤ T.dist b l + 1) :
    (z ∈ p.support ∧ T.dist l z ≤ T.dist b l) ∨ (T.Adj b z ∧ T.dist l z = T.dist b l + 1) := by
  by_cases hle : T.dist l z ≤ T.dist b l
  · exact Or.inl ⟨IsTree.mem_support_of_dist_le_endpath hT hl hp hle, hle⟩
  · have hEq : T.dist l z = T.dist b l + 1 := by omega
    refine Or.inr ⟨?_, hEq⟩
    have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
    have hl_leaf : T.IsLeaf l := (isEndpath_iff.mp hend).2.1
    have hdeg_p : ∀ x ∈ p.support, x ≠ b → x ≠ l → x ∈ degTwoSet T :=
      (isEndpath_iff.mp hend).2.2
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath l z
    have hq_len : q.length = p.length + 1 := by
      rw [← hT.dist_eq_length_of_isPath hq, ← hT.dist_eq_length_of_isPath hp, hEq]
    have hq_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hlen_drop : q.dropLast.length ≤ p.reverse.length := by
      rw [Walk.length_reverse]
      have := q.length_dropLast_add_one hq_nil
      omega
    have hdeg_r : ∀ x ∈ p.reverse.support, x ≠ l → x ≠ b → x ∈ degTwoSet T :=
      fun x hx hxl hxb ↦ hdeg_p x (by simpa [Walk.support_reverse] using hx) hxb hxl
    have hpen : q.dropLast.getVert q.dropLast.length = p.reverse.getVert q.dropLast.length :=
      getVert_eq_of_isEndpath_reverse hl_leaf hp.reverse hq.dropLast hdeg_r hlen_drop
        q.dropLast.length le_rfl
    have hpen_eq_len : q.dropLast.length = p.reverse.length := by
      rw [Walk.length_reverse]
      have := q.length_dropLast_add_one hq_nil
      omega
    rw [Walk.getVert_length, hpen_eq_len, Walk.getVert_length] at hpen
    rw [← hpen]
    exact q.adj_penultimate hq_nil

/-- In a tree, any vertex at distance at most `T.dist b l` from `l ∈ branchLeaves T b` belongs to
the branch subtree `branchSubtreeVerts T b`. -/
theorem IsTree.mem_branchSubtreeVerts_of_dist_le {T : SimpleGraph V} (hT : T.IsTree)
    {b l z : V} (hl : l ∈ branchLeaves T b) (hdist : T.dist l z ≤ T.dist b l) :
    z ∈ branchSubtreeVerts T b := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath b l
  exact mem_branchSubtreeVerts_iff.mpr
    (Or.inr ⟨l, hl, p, hp, IsTree.mem_support_of_dist_le_endpath hT hl hp hdist⟩)

/-- In a tree, every neighbor of a non-root vertex of `branchSubtreeVerts T b` also lies in
`branchSubtreeVerts T b`. -/
theorem IsTree.adj_mem_branchSubtreeVerts_of_ne {T : SimpleGraph V} (hT : T.IsTree)
    {b x y : V} (hx : x ∈ branchSubtreeVerts T b) (hxb : x ≠ b) (hxy : T.Adj x y) :
    y ∈ branchSubtreeVerts T b := by
  obtain ⟨l, hl, p, hp, hxp⟩ := (mem_branchSubtreeVerts_iff.mp hx).resolve_left hxb
  have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
  have hl_leaf : T.IsLeaf l := (isEndpath_iff.mp hend).2.1
  have hdeg_p : ∀ z ∈ p.support, z ≠ b → z ≠ l → z ∈ degTwoSet T :=
    (isEndpath_iff.mp hend).2.2
  refine mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l, hl, p, hp, ?_⟩)
  by_cases hxl : x = l
  · subst hxl
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne hxb.symm
    have hy : y = p.penultimate := hl_leaf.eq_of_adj hxy (p.adj_penultimate hnil).symm
    exact hy ▸ p.getVert_mem_support (p.length - 1)
  · have hx_deg : x ∈ degTwoSet T := hdeg_p x hxp hxb hxl
    obtain ⟨i, hix, hip⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ hxb (by rw [← hix, h, Walk.getVert_zero])
    have hil : i < p.length :=
      lt_of_le_of_ne hip fun h ↦ hxl (by rw [← hix, h, Walk.getVert_length])
    have hadj1 : T.Adj x (p.getVert (i - 1)) := by
      rw [← hix]
      have h1 := p.adj_getVert_succ (by omega : i - 1 < p.length)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    have hadj2 : T.Adj x (p.getVert (i + 1)) := by rw [← hix]; exact p.adj_getVert_succ hil
    have hne12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
      have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) heq
      omega
    by_cases hy1 : y = p.getVert (i - 1)
    · exact hy1 ▸ p.getVert_mem_support (i - 1)
    · by_cases hy2 : y = p.getVert (i + 1)
      · exact hy2 ▸ p.getVert_mem_support (i + 1)
      · exact False.elim (Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hx_deg
          (T.mem_branchVertexSet_iff.mpr ⟨p.getVert (i - 1), p.getVert (i + 1), y, hadj1, hadj2,
            hxy, hne12, Ne.symm hy1, Ne.symm hy2⟩))

/-- Helper: if `b` is a branch vertex whose leaf set `branchLeaves T b` is finite of cardinality at
most `1`, then `b` has a neighbor outside `branchSubtreeVerts T b`. -/
private lemma exists_adj_notMem_branchSubtreeVerts_of_finite_le_one {T : SimpleGraph V}
    (hT : T.IsTree) {b : V} (hb : b ∈ T.branchVertexSet) (hfin : (branchLeaves T b).Finite)
    (hcard : (branchLeaves T b).ncard ≤ 1) :
    ∃ w : V, T.Adj b w ∧ w ∉ branchSubtreeVerts T b := by
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := T.mem_branchVertexSet_iff.mp hb
  by_contra hno
  push Not at hno
  have hleaf : ∀ u : V, T.Adj b u →
      ∃ l ∈ branchLeaves T b, ∃ p : T.Walk b l, p.IsPath ∧ p.snd = u := fun u hu ↦ by
    have hu_sub : u ∈ branchSubtreeVerts T b := hno u hu
    obtain ⟨l, hl, p, hp, hup⟩ := (mem_branchSubtreeVerts_iff.mp hu_sub).resolve_left
      (T.ne_of_adj hu).symm
    exact ⟨l, hl, p, hp, (hT.isAcyclic.eq_snd_of_adj_start hp hu hup).symm⟩
  obtain ⟨l₁, hl₁, p₁, hp₁, hs₁⟩ := hleaf u₁ h1
  obtain ⟨l₂, hl₂, p₂, hp₂, hs₂⟩ := hleaf u₂ h2
  obtain ⟨l₃, hl₃, p₃, hp₃, hs₃⟩ := hleaf u₃ h3
  have hne_l : ∀ {a c : V} {pa : T.Walk b a} {pc : T.Walk b c},
      pa.IsPath → pc.IsPath → pa.snd ≠ pc.snd → a ≠ c := by
    rintro a c pa pc hpa hpc hsnd rfl
    have heq : pa = pc := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path b a).elim
      ⟨pa, hpa⟩ ⟨pc, hpc⟩)
    exact hsnd (congrArg Walk.snd heq)
  have hl12 : l₁ ≠ l₂ := hne_l hp₁ hp₂ (hs₁ ▸ hs₂ ▸ h12)
  have hl13 : l₁ ≠ l₃ := hne_l hp₁ hp₃ (hs₁ ▸ hs₃ ▸ h13)
  have hl23 : l₂ ≠ l₃ := hne_l hp₂ hp₃ (hs₂ ▸ hs₃ ▸ h23)
  have hsub : ({l₁, l₂, l₃} : Set V) ⊆ branchLeaves T b := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3le := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_insert_of_notMem (by simp [hl12, hl13]), Set.ncard_pair hl23] at h3le
  omega

/-- Every branch vertex in `smallLeafBranchSet T` of a finite tree has a neighbor outside
`branchSubtreeVerts T b`. -/
theorem IsTree.exists_adj_notMem_branchSubtreeVerts_of_mem_smallLeafBranchSet [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {b : V} (hb : b ∈ smallLeafBranchSet T) :
    ∃ w : V, T.Adj b w ∧ w ∉ branchSubtreeVerts T b := by
  rw [mem_smallLeafBranchSet_iff] at hb
  exact exists_adj_notMem_branchSubtreeVerts_of_finite_le_one hT hb.1 (Set.toFinite _) hb.2

/-- Helper: a neighbor of `b` outside `branchSubtreeVerts T b` forces
`(T.dist b l + 1 : ℕ∞) ≤ compEccent T l` for every `l ∈ branchLeaves T b`. -/
private lemma dist_add_one_le_compEccent_of_adj_notMem {T : SimpleGraph V} (hT : T.IsTree)
    {b l w : V} (hl : l ∈ branchLeaves T b) (hbw : T.Adj b w) (hw : w ∉ branchSubtreeVerts T b) :
    (T.dist b l + 1 : ℕ∞) ≤ compEccent T l := by
  have hle : T.dist l w ≤ T.dist b l + 1 := by
    calc
      T.dist l w ≤ T.dist l b + T.dist b w := hT.connected.dist_triangle
      _ = T.dist b l + 1 := by rw [dist_comm, dist_eq_one_iff_adj.mpr hbw]
  have hnot : ¬ T.dist l w ≤ T.dist b l := fun h ↦
    hw (IsTree.mem_branchSubtreeVerts_of_dist_le hT hl h)
  have heq : T.dist l w = T.dist b l + 1 := by omega
  have hreach : T.Reachable l w := hT.connected l w
  have hed : ((T.dist b l + 1 : ℕ) : ℕ∞) = T.edist l w := by
    rw [← heq, hreach.coe_dist_eq_edist]
  simpa only [Nat.cast_add, Nat.cast_one] using
    hed.le.trans (edist_le_compEccent_of_reachable hreach)

/-- For a branch vertex `b ∈ smallLeafBranchSet T` in a finite tree and any `l ∈ branchLeaves T b`,
the broadcast strength `T.dist b l + 1` at `l` is bounded by `compEccent T l`. -/
theorem IsTree.dist_add_one_le_eccent_of_mem_smallLeafBranchSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {b l : V} (hb : b ∈ smallLeafBranchSet T) (hl : l ∈ branchLeaves T b) :
    (T.dist b l + 1 : ℕ∞) ≤ compEccent T l := by
  obtain ⟨w, hbw, hw⟩ :=
    IsTree.exists_adj_notMem_branchSubtreeVerts_of_mem_smallLeafBranchSet hT hb
  exact dist_add_one_le_compEccent_of_adj_notMem hT hl hbw hw

/-- For a branch vertex `b ∈ branchEqSet T 1` and its leaf `l ∈ branchLeaves T b`, the broadcast
strength `T.dist b l + 1` at `l` is bounded by `compEccent T l`. -/
theorem IsTree.dist_add_one_le_eccent_of_mem_branchEqSet_one {T : SimpleGraph V}
    (hT : T.IsTree) {b l : V} (hb : b ∈ branchEqSet T 1) (hl : l ∈ branchLeaves T b) :
    (T.dist b l + 1 : ℕ∞) ≤ compEccent T l := by
  rw [mem_branchEqSet_iff] at hb
  have hfin : (branchLeaves T b).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hb.2]; decide)
  obtain ⟨w, hbw, hw⟩ := exists_adj_notMem_branchSubtreeVerts_of_finite_le_one hT hb.1 hfin hb.2.le
  exact dist_add_one_le_compEccent_of_adj_notMem hT hl hbw hw

end EndpathBalls

/-! ### 3. Branch Subtree Convexity and Distance Preservation -/

section BranchSubtreeConvexity

variable {V : Type*}

/-- Every branch subtree `branchSubtreeVerts T b` of a tree `T` is geodesically convex: any path
in `T` between two vertices of `branchSubtreeVerts T b` stays inside `branchSubtreeVerts T b`. -/
theorem IsTree.path_support_subset_branchSubtreeVerts {T : SimpleGraph V} (hT : T.IsTree)
    {b x y : V} (hx : x ∈ branchSubtreeVerts T b) (hy : y ∈ branchSubtreeVerts T b)
    {p : T.Walk x y} (hp : p.IsPath) : ∀ z ∈ p.support, z ∈ branchSubtreeVerts T b := by
  intro z hz
  have hTb : (T.induce (branchSubtreeVerts T b)).IsTree := by
    rw [← branchSubtree_def T b]
    exact IsTree.isTree_branchSubtree hT b
  obtain ⟨q, hq⟩ := hTb.connected.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  let qT : T.Walk x y := q.map (Embedding.induce (branchSubtreeVerts T b)).toHom
  have hqT : qT.IsPath := hq.map Subtype.val_injective
  have hpq : p = qT :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨qT, hqT⟩)
  rw [hpq] at hz
  change z ∈ (q.map (Embedding.induce (branchSubtreeVerts T b)).toHom).support at hz
  rw [Walk.support_map] at hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact w.2

/-- Graph distance in `branchSubtree T b` agrees with graph distance in `T`. -/
theorem IsTree.dist_branchSubtree_eq {T : SimpleGraph V} (hT : T.IsTree) (b : V)
    (x y : ↥(branchSubtreeVerts T b)) : (branchSubtree T b).dist x y = T.dist x.1 y.1 := by
  have hTb : (T.induce (branchSubtreeVerts T b)).IsTree := by
    rw [← branchSubtree_def T b]
    exact IsTree.isTree_branchSubtree hT b
  obtain ⟨q, hq⟩ := hTb.connected.exists_isPath x y
  have hlen : (T.induce (branchSubtreeVerts T b)).dist x y = q.length :=
    hTb.dist_eq_length_of_isPath hq
  let qT : T.Walk x.1 y.1 := q.map (Embedding.induce (branchSubtreeVerts T b)).toHom
  have hqT : qT.IsPath := hq.map Subtype.val_injective
  rw [branchSubtree_def T b, hlen, hT.dist_eq_length_of_isPath hqT]
  exact (Walk.length_map _ q).symm

/-- For a finite vertex type, a branch vertex in `branchEqSet T 0` has singleton branch subtree
`branchSubtreeVerts T b = {b}`. -/
theorem IsTree.branchSubtreeVerts_eq_singleton_of_mem_branchEqSet_zero [Finite V]
    {T : SimpleGraph V} {b : V} (hb : b ∈ branchEqSet T 0) :
    branchSubtreeVerts T b = {b} := by
  rw [mem_branchEqSet_iff] at hb
  have hempty : branchLeaves T b = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hb.2
  ext x
  simp only [mem_branchSubtreeVerts_iff, hempty, Set.mem_empty_iff_false, false_and, exists_false,
    or_false, Set.mem_singleton_iff]

end BranchSubtreeConvexity

/-! ### 4. Interior Vertices and Trees with Two Branch Vertices -/

section InteriorAndTwoBranch

variable {V : Type*}

/-- Leaves never belong to `interiorVerts T`. -/
theorem disjoint_leafSet_interiorVerts (T : SimpleGraph V) :
    Disjoint T.leafSet (interiorVerts T) := by
  rw [interiorVerts_def, Set.disjoint_union_right]
  refine ⟨Set.disjoint_left.mpr fun v hv hbv ↦ ?_, ?_⟩
  · rw [mem_smallLeafBranchSet_iff] at hbv
    exact (T.mem_branchVertexSet_iff.mp hbv.1).not_isLeaf (T.mem_leafSet_iff.mp hv)
  · rw [Set.disjoint_left]
    intro v hv hiv
    rw [mem_intDegTwoSet_iff] at hiv
    exact Set.disjoint_right.mp (disjoint_degTwoSet_leafSet T) hv hiv.1

/-- Non-root vertices of any branch subtree `branchSubtreeVerts T b` never belong to
`interiorVerts T`. -/
theorem IsTree.notMem_interiorVerts_of_mem_branchSubtreeVerts_ne {T : SimpleGraph V}
    (hT : T.IsTree) {b x : V} (hx : x ∈ branchSubtreeVerts T b) (hxb : x ≠ b) :
    x ∉ interiorVerts T := by
  obtain ⟨l, hl, p, hp, hxp⟩ := (mem_branchSubtreeVerts_iff.mp hx).resolve_left hxb
  have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
  have hl_leaf : T.IsLeaf l := (isEndpath_iff.mp hend).2.1
  have hdeg_p : ∀ z ∈ p.support, z ≠ b → z ≠ l → z ∈ degTwoSet T :=
    (isEndpath_iff.mp hend).2.2
  rw [interiorVerts_def, Set.mem_union]
  rintro (hsm | hint)
  · rw [mem_smallLeafBranchSet_iff] at hsm
    by_cases hxl : x = l
    · exact (T.mem_branchVertexSet_iff.mp hsm.1).not_isLeaf (hxl ▸ hl_leaf)
    · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
        (hdeg_p x hxp hxb hxl) hsm.1
  · rw [mem_intDegTwoSet_iff] at hint
    exact hint.2 (mem_extDegTwoSet_iff.mpr ⟨hint.1, b, l, p, hend, hxp⟩)

/-- Helper: every vertex `v'` in the `u`-component of `T.induce ({b}ᶜ)` is joined to `b` by a path
whose non-`b` vertices all lie in that component. -/
private lemma exists_isPath_mem_supp_of_mem_supp {T : SimpleGraph V} (hT : T.IsTree)
    {b u : V} (hu : T.Adj b u) {v' : ↥({b}ᶜ : Set V)}
    (hv' : v' ∈ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩).supp) :
    ∃ p : T.Walk b v'.1, p.IsPath ∧
      ∀ z ∈ p.support, ∀ hzb : z ≠ b,
        ⟨z, Set.mem_compl_singleton_iff.mpr hzb⟩ ∈
          (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩).supp := by
  let C := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩
  let u' : ↥({b}ᶜ : Set V) := ⟨u, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj hu).symm⟩
  have hu' : u' ∈ C.supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT b ⟨u, hu⟩).symm
  obtain ⟨q, hq⟩ := C.connected_toSimpleGraph.exists_isPath ⟨u', hu'⟩ ⟨v', hv'⟩
  let toT : C.toSimpleGraph →g T :=
    (Embedding.induce ({b}ᶜ : Set V)).toHom.comp C.toSimpleGraph_hom
  have htoT : Function.Injective toT := Subtype.val_injective.comp Subtype.val_injective
  let qT : T.Walk u v'.1 := q.map toT
  have hqT : qT.IsPath := hq.map htoT
  have hqT_supp : ∀ z ∈ qT.support, ∀ hzb : z ≠ b,
      ⟨z, Set.mem_compl_singleton_iff.mpr hzb⟩ ∈ C.supp := by
    intro z hz _
    change z ∈ (q.map toT).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.2
  have hb_not : b ∉ qT.support := by
    intro hb_mem
    change b ∈ (q.map toT).support at hb_mem
    rw [Walk.support_map] at hb_mem
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hb_mem
    exact Set.mem_compl_singleton_iff.mp w.1.2 hw
  refine ⟨Walk.cons hu qT, hqT.cons hb_not, fun z hz hzb ↦ ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hz
  exact hqT_supp z (hz.resolve_left hzb) hzb

/-- If a connected component of `T.induce ({b}ᶜ)` corresponding to a neighbor `u` of `b` contains
no branch vertices of `T`, then it contains a leaf `l ∈ branchLeaves T b`. -/
theorem IsTree.exists_branchLeaves_mem_supp_of_disjoint_branchVertexSet [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {b u : V} (hu : T.Adj b u)
    (hno : ∀ v ∈ (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩).supp,
      v.1 ∉ T.branchVertexSet) :
    ∃ l ∈ branchLeaves T b, ∃ hl : l ≠ b,
      ⟨l, Set.mem_compl_singleton_iff.mpr hl⟩ ∈
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩).supp := by
  classical
  let H : SimpleGraph ↥({b}ᶜ : Set V) := T.induce ({b}ᶜ : Set V)
  let C := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩
  let u' : ↥({b}ᶜ : Set V) := ⟨u, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj hu).symm⟩
  have hu' : u' ∈ C.supp :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT b ⟨u, hu⟩).symm
  have hleaf_end : ∀ (l' : ↥({b}ᶜ : Set V)) (hl'_mem : l' ∈ C.supp), T.IsLeaf l'.1 →
      ∃ l ∈ branchLeaves T b, ∃ hl : l ≠ b,
        ⟨l, Set.mem_compl_singleton_iff.mpr hl⟩ ∈ C.supp := by
    intro l' hl'_mem hl'_leaf
    obtain ⟨p, hp, hp_supp⟩ := exists_isPath_mem_supp_of_mem_supp hT hu hl'_mem
    have hl_mem : l'.1 ∈ branchLeaves T b := by
      refine mem_branchLeaves_iff.mpr ⟨T.mem_leafSet_iff.mpr hl'_leaf, p,
        isEndpath_iff.mpr ⟨hp, hl'_leaf, fun x hx hxb hxl ↦ ?_⟩⟩
      exact degTwo_of_internal_not_isBranchVertex hT.connected hp hx hxb hxl
        (hno ⟨x, Set.mem_compl_singleton_iff.mpr hxb⟩ (hp_supp x hx hxb))
    exact ⟨l'.1, hl_mem, Set.mem_compl_singleton_iff.mp l'.2, hl'_mem⟩
  rcases subsingleton_or_nontrivial ↥C.supp with hss | hnt
  · have hu_leaf : T.IsLeaf u := by
      refine ⟨b, hu.symm, fun w huw ↦ ?_⟩
      by_contra hwb
      let w' : ↥({b}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hwb⟩
      have hw'_mem : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp hu' huw
      have hw'_eq : (⟨w', hw'_mem⟩ : ↥C.supp) = ⟨u', hu'⟩ := Subsingleton.elim _ _
      exact T.ne_of_adj huw (congrArg (fun z : ↥C.supp ↦ z.1.1) hw'_eq).symm
    exact hleaf_end u' hu' hu_leaf
  · have hC_tree : C.toSimpleGraph.IsTree :=
      hT.isTree_connectedComponent_induce_compl_singleton b C
    have : Finite C.toSimpleGraph.edgeSet := Subtype.finite
    have : Fintype C := Fintype.ofFinite C
    obtain ⟨x, y, hxy, hx_deg, hy_deg⟩ := hC_tree.exists_ne_and_degree_eq_one
    obtain ⟨l_sub, hne_u, hdeg1⟩ :
        ∃ l_sub : C, l_sub ≠ ⟨u', hu'⟩ ∧ C.toSimpleGraph.degree l_sub = 1 := by
      by_cases hx_u : x = ⟨u', hu'⟩
      · exact ⟨y, fun hy_u ↦ hxy (hx_u.trans hy_u.symm), hy_deg⟩
      · exact ⟨x, hx_u, hx_deg⟩
    have hn_adj_b : ¬ T.Adj b l_sub.1.1 := fun hbl ↦ by
      have heq_C :
          TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨l_sub.1.1, hbl⟩ =
            TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b ⟨u, hu⟩ := by
        rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
        exact (C.mem_supp_iff l_sub.1).mp l_sub.2
      have hlu := (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b).injective heq_C
      have hval : l_sub.1.1 = u := congrArg (fun n : ↥(T.neighborSet b) ↦ n.1) hlu
      exact hne_u (Subtype.ext (Subtype.ext hval))
    have hl_leaf : T.IsLeaf l_sub.1.1 := by
      obtain ⟨z, hz_adj, hz_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
      refine ⟨z.1.1, hz_adj, fun w hlw ↦ ?_⟩
      have hwb : w ≠ b := fun h ↦ hn_adj_b (h ▸ hlw.symm)
      let w' : ↥({b}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hwb⟩
      have hw'_mem : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp l_sub.2 hlw
      have hcw : C.toSimpleGraph.Adj l_sub ⟨w', hw'_mem⟩ := hlw
      exact congrArg (fun a : C ↦ a.1.1) (hz_uniq ⟨w', hw'_mem⟩ hcw)
    exact hleaf_end l_sub.1 l_sub.2 hl_leaf

/-- In a finite tree with `branchNum T = 2`, every branch vertex has at least two attached
leaves. -/
theorem IsTree.two_le_ncard_branchLeaves_of_branchNum_eq_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb2 : branchNum T = 2) {b : V} (hb : b ∈ T.branchVertexSet) :
    2 ≤ (branchLeaves T b).ncard := by
  classical
  have hb_fin : b ∈ T.branchVertexFinset := T.mem_branchVertexFinset.mpr hb
  have hcard_erase : (T.branchVertexFinset.erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb_fin, ← branchNum_def, hb2]
  obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp hcard_erase
  have hb'_mem : b' ∈ T.branchVertexFinset.erase b := hb' ▸ Finset.mem_singleton_self b'
  have hb'_ne : b' ≠ b := (Finset.mem_erase.mp hb'_mem).1
  have honly_other : ∀ v : V, v ∈ T.branchVertexSet → v ≠ b → v = b' := fun v hv hvb ↦ by
    have hv_er : v ∈ T.branchVertexFinset.erase b :=
      Finset.mem_erase.mpr ⟨hvb, T.mem_branchVertexFinset.mpr hv⟩
    rw [hb', Finset.mem_singleton] at hv_er
    exact hv_er
  let H : SimpleGraph ↥({b}ᶜ : Set V) := T.induce ({b}ᶜ : Set V)
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT b
  let C' : H.ConnectedComponent := H.connectedComponentMk
    ⟨b', Set.mem_compl_singleton_iff.mpr hb'_ne⟩
  let u' := e.symm C'
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := T.mem_branchVertexSet_iff.mp hb
  let n₁ : ↥(T.neighborSet b) := ⟨u₁, h1⟩
  let n₂ : ↥(T.neighborSet b) := ⟨u₂, h2⟩
  let n₃ : ↥(T.neighborSet b) := ⟨u₃, h3⟩
  have hn12 : n₁ ≠ n₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have hn13 : n₁ ≠ n₃ := fun h ↦ h13 (congrArg Subtype.val h)
  have hn23 : n₂ ≠ n₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have h_eq_u' : ∀ n : ↥(T.neighborSet b), e n = C' → n = u' := fun n hn ↦
    e.injective (hn.trans (e.apply_symm_apply C').symm)
  obtain ⟨v₁, v₂, hv12, hv1_ne, hv2_ne⟩ :
      ∃ v₁ v₂ : ↥(T.neighborSet b), v₁ ≠ v₂ ∧ e v₁ ≠ C' ∧ e v₂ ≠ C' := by
    by_cases h_1 : n₁ = u'
    · refine ⟨n₂, n₃, hn23, fun h ↦ hn12 (h_1.trans (h_eq_u' n₂ h).symm),
        fun h ↦ hn13 (h_1.trans (h_eq_u' n₃ h).symm)⟩
    · by_cases h_2 : n₂ = u'
      · refine ⟨n₁, n₃, hn13, fun h ↦ h_1 (h_eq_u' n₁ h),
          fun h ↦ hn23 (h_2.trans (h_eq_u' n₃ h).symm)⟩
      · exact ⟨n₁, n₂, hn12, fun h ↦ h_1 (h_eq_u' n₁ h), fun h ↦ h_2 (h_eq_u' n₂ h)⟩
  have hdisj : ∀ {v : ↥(T.neighborSet b)}, e v ≠ C' →
      ∀ w ∈ (e v).supp, w.1 ∉ T.branchVertexSet := fun {v} hv_ne w hw hw_br ↦ by
    have hwb : w.1 ≠ b := Set.mem_compl_singleton_iff.mp w.2
    have hwb' : w.1 = b' := honly_other w.1 hw_br hwb
    have hw_eq : w = ⟨b', Set.mem_compl_singleton_iff.mpr hb'_ne⟩ := Subtype.ext hwb'
    have hmk : H.connectedComponentMk ⟨b', Set.mem_compl_singleton_iff.mpr hb'_ne⟩ = e v :=
      hw_eq ▸ (ConnectedComponent.mem_supp_iff (e v) w).mp hw
    exact hv_ne hmk.symm
  obtain ⟨l₁, hl₁, hl₁b, hl₁_supp⟩ :=
    IsTree.exists_branchLeaves_mem_supp_of_disjoint_branchVertexSet hT v₁.2 (hdisj hv1_ne)
  obtain ⟨l₂, hl₂, hl₂b, hl₂_supp⟩ :=
    IsTree.exists_branchLeaves_mem_supp_of_disjoint_branchVertexSet hT v₂.2 (hdisj hv2_ne)
  have hl12 : l₁ ≠ l₂ := by
    rintro rfl
    have he1 : H.connectedComponentMk ⟨l₁, Set.mem_compl_singleton_iff.mpr hl₁b⟩ = e v₁ :=
      hl₁_supp
    have he2 : H.connectedComponentMk ⟨l₁, Set.mem_compl_singleton_iff.mpr hl₂b⟩ = e v₂ :=
      hl₂_supp
    exact hv12 (e.injective (he1.symm.trans he2))
  have hsub : ({l₁, l₂} : Set V) ⊆ branchLeaves T b := by
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({l₁, l₂} : Set V).ncard := (Set.ncard_pair hl12).symm
    _ ≤ (branchLeaves T b).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- In a finite tree with `branchNum T = 2`, the set `smallLeafBranchSet T` is empty. -/
theorem IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb2 : branchNum T = 2) : smallLeafBranchSet T = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_
  rw [mem_smallLeafBranchSet_iff] at hb
  have h2 := IsTree.two_le_ncard_branchLeaves_of_branchNum_eq_two hT hb2 hb.1
  omega

/-- In a finite tree with `branchNum T = 2`, `rhoNum T = 0`. -/
theorem IsTree.rhoNum_eq_zero_of_branchNum_eq_two [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb2 : branchNum T = 2) : rhoNum T = 0 := by
  rw [rhoNum_def, Finset.card_eq_zero, ← Finset.coe_eq_empty, coe_smallLeafBranchFinset]
  exact IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two hT hb2

end InteriorAndTwoBranch

end Papers.arxiv_2105_02312
