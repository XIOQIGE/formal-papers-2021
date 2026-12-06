module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.Defs

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Tree Layouts and Layout Characterizations of Edge-Treewidth and Treewidth (Theorem 1)

This module proves Theorem 1 of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`, Section 2):
edge-treewidth equals the tree-layout edge parameter `p_{λ^e}`, and proves the companion layout
characterization of treewidth (`G.toSimpleGraph.treewidth = twLayout G = treeLayoutTw G`).

## Main results

* `Papers.arxiv_2112_07524.hasEtwLe_iff_hasTreeLayoutEtwLe`
* `Papers.arxiv_2112_07524.etw_eq_treeLayoutEtw` (Theorem 1)
* `Papers.arxiv_2112_07524.hasTwLayoutLe_iff_hasTreeLayoutTwLe`
* `Papers.arxiv_2112_07524.twLayout_eq_treeLayoutTw`
* `Papers.arxiv_2112_07524.treewidth_eq_twLayout`
* `Papers.arxiv_2112_07524.treewidth_le_etw`
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

variable {V : Type*} {E : Type*}

/-! ### 1. Tree Depth and Linearization of Tree Layouts -/

section LinearizeTreeLayout

private noncomputable def treeDepth {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r u : I) : ℕ :=
  (hT.existsUnique_path r u).choose.length

private lemma treeDepth_lt_of_isTreeAncestor_ne {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r a b : I} (hab : IsTreeAncestor T r a b) (hne : a ≠ b) :
    treeDepth hT r a < treeDepth hT r b := by
  classical
  let p := (hT.existsUnique_path r b).choose
  have hp : p.IsPath := (hT.existsUnique_path r b).choose_spec.1
  have ha : a ∈ p.support := isTreeAncestor_iff.mp hab p hp
  have htake : p.takeUntil a ha = (hT.existsUnique_path r a).choose :=
    (hT.existsUnique_path r a).unique (hp.takeUntil ha) (hT.existsUnique_path r a).choose_spec.1
  have hspec := congrArg Walk.length (Walk.take_spec p ha)
  rw [Walk.length_append, htake] at hspec
  have hdrop_pos : 0 < (p.dropUntil a ha).length := by
    by_contra h0
    have hzero : (p.dropUntil a ha).length = 0 := Nat.eq_zero_of_not_pos h0
    exact hne (Walk.eq_of_length_eq_zero hzero)
  change (hT.existsUnique_path r a).choose.length < p.length
  omega

/-- Every finite tree layout `(T, r, τ)` yields a linear layout `L` whose suffix components satisfy
`edgeCut G (layoutComp G L i) ⊆ edgeCut G (treeSubtreeVerts T r τ (τ (L i)))` and
`vertexBoundary G (layoutComp G L i) ⊆ vertexBoundary G (treeSubtreeVerts T r τ (τ (L i)))`. -/
private theorem exists_layout_of_isTreeLayout [Finite V] {G : Multigraph V E}
    {m : ℕ} {T : SimpleGraph (Fin m)} {r : Fin m} {τ : V → Fin m}
    (hTL : IsTreeLayout G T r τ) :
    ∃ (n : ℕ) (L : Fin n ≃ V), ∀ i : Fin n,
      edgeCut G (layoutComp G L i) ⊆ edgeCut G (treeSubtreeVerts T r τ (τ (L i))) ∧
      vertexBoundary G (layoutComp G L i) ⊆
        vertexBoundary G (treeSubtreeVerts T r τ (τ (L i))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let key : V → ℕ := fun v ↦ treeDepth hTL.isTree r (τ v) * (m + 1) + (τ v).val
  have hkey_inj : Function.Injective key := by
    intro v₁ v₂ h
    have hmod : (τ v₁).val = (τ v₂).val := by
      have h1 := congrArg (· % (m + 1)) h
      simp only [key] at h1
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (τ v₁).isLt),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (τ v₂).isLt)] at h1
      exact h1
    exact hTL.injective (Fin.ext hmod)
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let ordEmb : Fin (Fintype.card V) ↪o ℕ := S.orderEmbOfFin hScard
  have hmem_key : ∀ v : V, key v ∈ S := fun v ↦ Finset.mem_image_of_mem key (Finset.mem_univ v)
  have hsurj : ∀ i : Fin (Fintype.card V), ∃ v : V, key v = ordEmb i := fun i ↦ by
    have hmem : ordEmb i ∈ S := S.orderEmbOfFin_mem hScard i
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  choose f hf using hsurj
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ordEmb.injective ?_, fun v ↦ ?_⟩
    · rw [← hf i, ← hf j, hij]
    · have hmem : key v ∈ Set.range ordEmb := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem_key v
      rcases hmem with ⟨i, hi⟩
      exact ⟨i, hkey_inj ((hf i).trans hi)⟩
  let L : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
  have hL_key : ∀ i : Fin (Fintype.card V), key (L i) = ordEmb i := hf
  have hL_lt : ∀ {u v : V}, IsTreeAncestor T r (τ u) (τ v) → u ≠ v → L.symm u < L.symm v := by
    intro u v hanc hne
    have hdt : treeDepth hTL.isTree r (τ u) < treeDepth hTL.isTree r (τ v) :=
      treeDepth_lt_of_isTreeAncestor_ne hTL.isTree hanc (hTL.injective.ne hne)
    have hkey_lt : key u < key v := by
      dsimp only [key]
      have h1 : (treeDepth hTL.isTree r (τ u) + 1) * (m + 1) ≤
          treeDepth hTL.isTree r (τ v) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) hdt
      rw [Nat.add_mul, one_mul] at h1
      have hu := (τ u).isLt
      omega
    have hord_lt : ordEmb (L.symm u) < ordEmb (L.symm v) := by
      rw [← hL_key (L.symm u), ← hL_key (L.symm v), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hkey_lt
    exact ordEmb.lt_iff_lt.mp hord_lt
  refine ⟨Fintype.card V, L, fun i ↦ ?_⟩
  let u₀ := τ (L i)
  have hX_sub_S : treeSubtreeVerts T r τ u₀ ⊆ layoutSuffix L i := by
    intro v hv
    rw [mem_treeSubtreeVerts_iff] at hv
    by_cases hveq : v = L i
    · subst hveq; exact self_mem_layoutSuffix L i
    · have hlt : L.symm (L i) < L.symm v := hL_lt hv (Ne.symm hveq)
      simp only [Equiv.symm_apply_apply] at hlt
      exact mem_layoutSuffix_iff.mpr (le_of_lt hlt)
  have hC_sub_X : layoutComp G L i ⊆ treeSubtreeVerts T r τ u₀ := by
    intro v hv
    rcases mem_layoutComp_iff.mp hv with ⟨hvS, hreach⟩
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {a b : layoutSuffix L i}
        (p : (G.toSimpleGraph.induce (layoutSuffix L i)).Walk a b),
        a.1 ∈ treeSubtreeVerts T r τ u₀ → b.1 ∈ treeSubtreeVerts T r τ u₀ := by
      intro a b p
      induction p with
      | nil => intro ha; exact ha
      | @cons a b c hab p' ih =>
          intro ha
          apply ih
          rw [mem_treeSubtreeVerts_iff] at ha ⊢
          have hadj : G.Adj a.1 b.1 := G.toSimpleGraph_adj.mp hab
          rcases hTL.adj_comparable hadj with h_ab | h_ba
          · exact isTreeAncestor_trans hTL.isTree ha h_ab
          · rcases isTreeAncestor_total_of_le hTL.isTree ha h_ba with hu_b | hb_u
            · exact hu_b
            · by_cases hbe : b.1 = L i
              · rw [hbe]; exact isTreeAncestor_refl T r u₀
              · have hlt : L.symm b.1 < L.symm (L i) := hL_lt hb_u hbe
                rw [Equiv.symm_apply_apply] at hlt
                exact (not_le_of_gt hlt (mem_layoutSuffix_iff.mp b.2)).elim
    exact hwalk w (mem_treeSubtreeVerts_iff.mpr (isTreeAncestor_refl T r u₀))
  constructor
  · intro e he
    rcases mem_edgeCut_iff.mp he with ⟨a, haC, b, hbC, hlink⟩
    have haX : a ∈ treeSubtreeVerts T r τ u₀ := hC_sub_X haC
    have hbX : b ∉ treeSubtreeVerts T r τ u₀ := by
      intro hbX
      have hbS : b ∈ layoutSuffix L i := hX_sub_S hbX
      have hab : a ≠ b := fun h ↦ hbC (h ▸ haC)
      rcases mem_layoutComp_iff.mp haC with ⟨haS, haReach⟩
      have hadjS : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
        G.toSimpleGraph_adj.mpr ((G.adj_iff).mpr ⟨hab, e, hlink.ends_eq⟩)
      exact hbC (mem_layoutComp_iff.mpr ⟨hbS, haReach.trans hadjS.reachable⟩)
    exact mem_edgeCut_iff.mpr ⟨a, haX, b, hbX, hlink⟩
  · intro b hb
    rcases mem_vertexBoundary_iff.mp hb with ⟨hbC, a, haC, hadj⟩
    have haX : a ∈ treeSubtreeVerts T r τ u₀ := hC_sub_X haC
    have hbX : b ∉ treeSubtreeVerts T r τ u₀ := by
      intro hbX
      have hbS : b ∈ layoutSuffix L i := hX_sub_S hbX
      rcases mem_layoutComp_iff.mp haC with ⟨haS, haReach⟩
      have hadjS : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
        G.toSimpleGraph_adj.mpr hadj
      exact hbC (mem_layoutComp_iff.mpr ⟨hbS, haReach.trans hadjS.reachable⟩)
    exact mem_vertexBoundary_iff.mpr ⟨hbX, a, haX, hadj⟩

/-- `HasTreeLayoutEtwLe G k → HasEtwLe G k`. -/
theorem hasEtwLe_of_hasTreeLayoutEtwLe [Finite V] [Finite E] {G : Multigraph V E} {k : ℕ}
    (h : HasTreeLayoutEtwLe G k) : HasEtwLe G k := by
  rcases hasTreeLayoutEtwLe_iff.mp h with ⟨m, T, r, τ, hTL, hlam⟩
  obtain ⟨n, L, hsub⟩ := exists_layout_of_isTreeLayout hTL
  refine hasEtwLe_iff.mpr ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  exact (Set.ncard_le_ncard (hsub i).1 (Set.toFinite _)).trans
    ((lambdaE_eq G T r τ (τ (L i))) ▸ hlam (τ (L i)))

/-- `HasTreeLayoutTwLe G k → HasTwLayoutLe G k`. -/
theorem hasTwLayoutLe_of_hasTreeLayoutTwLe [Finite V] {G : Multigraph V E} {k : ℕ}
    (h : HasTreeLayoutTwLe G k) : HasTwLayoutLe G k := by
  rcases hasTreeLayoutTwLe_iff.mp h with ⟨m, T, r, τ, hTL, hlam⟩
  obtain ⟨n, L, hsub⟩ := exists_layout_of_isTreeLayout hTL
  refine hasTwLayoutLe_iff.mpr ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaVC_eq]
  exact (Set.ncard_le_ncard (hsub i).2 (Set.toFinite _)).trans
    ((lambdaV_eq G T r τ (τ (L i))) ▸ hlam (τ (L i)))

end LinearizeTreeLayout

/-! ### 2. Elimination Tree of a Linear Layout -/

section EliminationTree

/-- Undirected parent-pointer graph on `Fin (n + 1)` determined by a strictly decreasing parent
map `parent : Fin n → Fin (n + 1)`. -/
private def parentTree {n : ℕ} (parent : Fin n → Fin (n + 1))
    (hpar : ∀ i : Fin n, (parent i).val < i.succ.val) : SimpleGraph (Fin (n + 1)) where
  Adj a b :=
    (∃ i : Fin n, a = i.succ ∧ b = parent i) ∨
    (∃ i : Fin n, b = i.succ ∧ a = parent i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨i, rfl, heq⟩ | ⟨i, rfl, heq⟩
    · have hlt := hpar i; rw [← heq] at hlt; omega
    · have hlt := hpar i; rw [heq] at hlt; omega⟩

/-- Every node `u : Fin (n + 1)` has a strictly decreasing path to `0` in `parentTree`. -/
private lemma parentTree_reachable_zero {n : ℕ} (parent : Fin n → Fin (n + 1))
    (hpar : ∀ i : Fin n, (parent i).val < i.succ.val) (u : Fin (n + 1)) :
    (parentTree parent hpar).Reachable 0 u := by
  induction hk : u.val using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
    · exact Reachable.refl 0
    · have hlt : (parent i).val < k := hk ▸ hpar i
      have hadj : (parentTree parent hpar).Adj (parent i) i.succ := Or.inr ⟨i, rfl, rfl⟩
      exact (ih (parent i).val hlt (parent i) rfl).trans hadj.reachable

/-- In `parentTree`, the unique strictly smaller neighbor of `i.succ` is `parent i`. -/
private lemma parentTree_adj_lt_iff {n : ℕ} (parent : Fin n → Fin (n + 1))
    (hpar : ∀ i : Fin n, (parent i).val < i.succ.val) {i : Fin n} {b : Fin (n + 1)}
    (hlt : b.val < i.succ.val) :
    (parentTree parent hpar).Adj i.succ b ↔ b = parent i := by
  constructor
  · rintro (⟨j, hj, hb⟩ | ⟨j, hb, hj⟩)
    · have hij : i = j := Fin.succ_injective _ hj
      subst hij; exact hb
    · have h1 := hpar j
      rw [← hj] at h1
      rw [hb] at hlt
      omega
  · rintro rfl; exact Or.inl ⟨i, rfl, rfl⟩

/-- `parentTree parent hpar` is a tree on `Fin (n + 1)`. -/
private theorem parentTree_isTree {n : ℕ} (parent : Fin n → Fin (n + 1))
    (hpar : ∀ i : Fin n, (parent i).val < i.succ.val) :
    (parentTree parent hpar).IsTree := by
  refine ⟨⟨fun a b ↦ (parentTree_reachable_zero parent hpar a).symm.trans
    (parentTree_reachable_zero parent hpar b)⟩, ?_⟩
  intro u c hc
  have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun x : Fin (n + 1) ↦ x.val) hne
  have hm_sup : m ∈ c.support := List.mem_toFinset.mp hm_mem
  have h3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨idx, hidx_eq, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm_sup
  let idx' : ℕ := if idx = c.length then 0 else idx
  have hidx'_lt : idx' < c.length := by
    dsimp only [idx']
    split_ifs with h <;> omega
  have hidx'_eq : c.getVert idx' = m := by
    dsimp only [idx']
    split_ifs with h
    · rw [Walk.getVert_zero, ← Walk.getVert_length c, ← h, hidx_eq]
    · exact hidx_eq
  let prevIdx : ℕ := if idx' = 0 then c.length - 1 else idx' - 1
  let nextIdx : ℕ := if idx' + 1 = c.length then 0 else idx' + 1
  have hprev_lt : prevIdx < c.length := by dsimp only [prevIdx]; split_ifs <;> omega
  have hnext_lt : nextIdx < c.length := by dsimp only [nextIdx]; split_ifs <;> omega
  have hprev_adj : (parentTree parent hpar).Adj m (c.getVert prevIdx) := by
    rw [← hidx'_eq]
    dsimp only [prevIdx]
    split_ifs with h0
    · rw [h0, Walk.getVert_zero]
      exact (c.adj_penultimate hc.not_nil).symm
    · have hlt : idx' - 1 < c.length := by omega
      have := c.adj_getVert_succ hlt
      have heq : idx' - 1 + 1 = idx' := by omega
      rw [heq] at this
      exact this.symm
  have hnext_adj : (parentTree parent hpar).Adj m (c.getVert nextIdx) := by
    rw [← hidx'_eq]
    dsimp only [nextIdx]
    split_ifs with hlast
    · have h1 := c.adj_getVert_succ hidx'_lt
      rw [hlast, Walk.getVert_length] at h1
      simpa only [Walk.getVert_zero] using h1
    · exact c.adj_getVert_succ hidx'_lt
  have hprev_ne_next : c.getVert prevIdx ≠ c.getVert nextIdx := by
    intro heq
    have hidx_eq' : prevIdx = nextIdx :=
      hc.getVert_injOn' (by simp; omega) (by simp; omega) heq
    dsimp only [prevIdx, nextIdx] at hidx_eq'
    split_ifs at hidx_eq' <;> omega
  have hprev_lt_m : (c.getVert prevIdx).val < m.val := by
    have hle : (c.getVert prevIdx).val ≤ m.val :=
      hm_max _ (List.mem_toFinset.mpr (c.getVert_mem_support _))
    exact lt_of_le_of_ne hle (fun h ↦ hprev_adj.ne (Fin.ext h.symm))
  have hnext_lt_m : (c.getVert nextIdx).val < m.val := by
    have hle : (c.getVert nextIdx).val ≤ m.val :=
      hm_max _ (List.mem_toFinset.mpr (c.getVert_mem_support _))
    exact lt_of_le_of_ne hle (fun h ↦ hnext_adj.ne (Fin.ext h.symm))
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨i, rfl⟩
  · simp at hprev_lt_m
  · have hp1 := (parentTree_adj_lt_iff parent hpar hprev_lt_m).mp hprev_adj
    have hp2 := (parentTree_adj_lt_iff parent hpar hnext_lt_m).mp hnext_adj
    exact hprev_ne_next (hp1.trans hp2.symm)

/-- In `parentTree`, the parent `parent i` is an ancestor of `i.succ`. -/
private lemma isTreeAncestor_parent {n : ℕ} (parent : Fin n → Fin (n + 1))
    (hpar : ∀ i : Fin n, (parent i).val < i.succ.val) (i : Fin n) :
    IsTreeAncestor (parentTree parent hpar) 0 (parent i) i.succ := by
  have hT := parentTree_isTree parent hpar
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path 0 (parent i)
  have hnotmem : i.succ ∉ q.support := by
    have hle_all : ∀ {u : Fin (n + 1)} (p : (parentTree parent hpar).Walk 0 u),
        p.IsPath → ∀ x ∈ p.support, x.val ≤ u.val := by
      intro u
      induction k : u.val using Nat.strong_induction_on generalizing u with
      | _ k ih =>
        intro p hp x hx
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
        · have hnil : p = Walk.nil := (hT.existsUnique_path 0 0).unique hp Walk.IsPath.nil
          subst hnil; simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; omega
        · obtain ⟨r, hr, _⟩ := hT.existsUnique_path 0 (parent j)
          have hr_le : ∀ y ∈ r.support, y.val ≤ (parent j).val :=
            ih (parent j).val (k ▸ hpar j) rfl r hr
          have hnot_j : j.succ ∉ r.support := fun hmem ↦ by
            have := hr_le j.succ hmem; have := hpar j; omega
          have hadj : (parentTree parent hpar).Adj (parent j) j.succ := Or.inr ⟨j, rfl, rfl⟩
          let r' : (parentTree parent hpar).Walk 0 j.succ := r.concat hadj
          have hr'_path : r'.IsPath := hr.concat hnot_j hadj
          have hp_eq : p = r' := (hT.existsUnique_path 0 j.succ).unique hp hr'_path
          rw [hp_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · have := hr_le x hx'; have := hpar j; omega
          · omega
    intro hmem
    have := hle_all q hq i.succ hmem
    have := hpar i
    omega
  have hadj : (parentTree parent hpar).Adj (parent i) i.succ := Or.inr ⟨i, rfl, rfl⟩
  have hq'_path : (q.concat hadj).IsPath := hq.concat hnotmem hadj
  rw [isTreeAncestor_iff]
  intro p hp
  have hp_eq : p = q.concat hadj := (hT.existsUnique_path 0 i.succ).unique hp hq'_path
  rw [hp_eq, Walk.support_concat, List.mem_append]
  exact Or.inl q.end_mem_support

/-- Ancestor characterization in `parentTree`: `a` is an ancestor of `i.succ` iff `a = i.succ` or
`a` is an ancestor of `parent i`. -/
private lemma isTreeAncestor_succ_iff {n : ℕ} (parent : Fin n → Fin (n + 1))
    (hpar : ∀ i : Fin n, (parent i).val < i.succ.val) (a : Fin (n + 1)) (i : Fin n) :
    IsTreeAncestor (parentTree parent hpar) 0 a i.succ ↔
      a = i.succ ∨ IsTreeAncestor (parentTree parent hpar) 0 a (parent i) := by
  have hT := parentTree_isTree parent hpar
  constructor
  · intro hanc
    by_cases h : a = i.succ
    · exact Or.inl h
    · right
      have hpar_anc := isTreeAncestor_parent parent hpar i
      rcases isTreeAncestor_total_of_le hT hanc hpar_anc with h_ap | h_pa
      · exact h_ap
      · have hlt1 := treeDepth_lt_of_isTreeAncestor_ne hT hanc h
        have hstep : treeDepth hT 0 i.succ = treeDepth hT 0 (parent i) + 1 := by
          obtain ⟨q₀, hq₀, _⟩ := hT.existsUnique_path 0 (parent i)
          have hnot_i : i.succ ∉ q₀.support := by
            intro hmem
            have hrev : IsTreeAncestor (parentTree parent hpar) 0 i.succ (parent i) := by
              rw [isTreeAncestor_iff]
              intro r hr
              rw [(hT.existsUnique_path 0 (parent i)).unique hr hq₀]
              exact hmem
            have heq := isTreeAncestor_antisymm hT hpar_anc hrev
            have := hpar i
            rw [heq] at this; omega
          have hadj : (parentTree parent hpar).Adj (parent i) i.succ := Or.inr ⟨i, rfl, rfl⟩
          have hq1 : (q₀.concat hadj).IsPath := hq₀.concat hnot_i hadj
          have heq1 : (hT.existsUnique_path 0 i.succ).choose = q₀.concat hadj :=
            (hT.existsUnique_path 0 i.succ).unique
              (hT.existsUnique_path 0 i.succ).choose_spec.1 hq1
          have heq0 : (hT.existsUnique_path 0 (parent i)).choose = q₀ :=
            (hT.existsUnique_path 0 (parent i)).unique
              (hT.existsUnique_path 0 (parent i)).choose_spec.1 hq₀
          dsimp only [treeDepth]
          rw [heq1, heq0, Walk.length_concat]
        by_cases hpa_eq : parent i = a
        · rw [hpa_eq]; exact isTreeAncestor_refl _ _ _
        · have hlt2 := treeDepth_lt_of_isTreeAncestor_ne hT h_pa hpa_eq
          omega
  · rintro (rfl | h)
    · exact isTreeAncestor_refl _ _ _
    · exact isTreeAncestor_trans hT h (isTreeAncestor_parent parent hpar i)

/-- Every linear layout `L : Fin n ≃ V` of a multigraph `G` induces a finite tree layout on
`Fin (n + 1)` rooted at `0` with `treeSubtreeVerts T 0 τ 0 = Set.univ` and
`treeSubtreeVerts T 0 τ i.succ = layoutComp G L i` for every `i : Fin n`. -/
private theorem exists_treeLayout_of_layout {G : Multigraph V E} {n : ℕ} (L : Fin n ≃ V) :
    ∃ (T : SimpleGraph (Fin (n + 1))) (τ : V → Fin (n + 1)),
      IsTreeLayout G T 0 τ ∧
      treeSubtreeVerts T 0 τ 0 = Set.univ ∧
      ∀ i : Fin n, treeSubtreeVerts T 0 τ i.succ = layoutComp G L i := by
  classical
  have hcomp_mono : ∀ {j i : Fin n}, j ≤ i → L i ∈ layoutComp G L j →
      layoutComp G L i ⊆ layoutComp G L j := by
    intro j i hji hmem v hv
    rcases mem_layoutComp_iff.mp hmem with ⟨hmemS, hmemR⟩
    rcases mem_layoutComp_iff.mp hv with ⟨hvS, hvR⟩
    have hsub : layoutSuffix L i ⊆ layoutSuffix L j := fun x hx ↦
      mem_layoutSuffix_iff.mpr (hji.trans (mem_layoutSuffix_iff.mp hx))
    have hlift : (G.toSimpleGraph.induce (layoutSuffix L j)).Reachable
        ⟨L i, hmemS⟩ ⟨v, hsub hvS⟩ := by
      obtain ⟨w⟩ := hvR
      let emb : G.toSimpleGraph.induce (layoutSuffix L i) →g
          G.toSimpleGraph.induce (layoutSuffix L j) :=
        ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun hab ↦ hab⟩
      exact ⟨w.map emb⟩
    exact mem_layoutComp_iff.mpr ⟨hsub hvS, hmemR.trans hlift⟩
  let ancSet : Fin n → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun j ↦ j < i ∧ L i ∈ layoutComp G L j
  let parent : Fin n → Fin (n + 1) := fun i ↦
    if h : (ancSet i).Nonempty then ((ancSet i).max' h).succ else 0
  have hpar : ∀ i : Fin n, (parent i).val < i.succ.val := by
    intro i
    dsimp only [parent]
    split_ifs with h
    · have hmem : (ancSet i).max' h ∈ ancSet i := Finset.max'_mem _ h
      have hlt : (ancSet i).max' h < i := (Finset.mem_filter.mp hmem).2.1
      simp only [Fin.val_succ]; omega
    · simp only [Fin.val_zero, Fin.val_succ]; omega
  let T := parentTree parent hpar
  have hT : T.IsTree := parentTree_isTree parent hpar
  let τ : V → Fin (n + 1) := fun v ↦ (L.symm v).succ
  have hanc_iff : ∀ (a b : Fin n),
      IsTreeAncestor T 0 a.succ b.succ ↔ a ≤ b ∧ L b ∈ layoutComp G L a := by
    intro a b
    induction hk : b.val using Nat.strong_induction_on generalizing b with
    | _ k ih =>
      constructor
      · intro hanc
        rw [isTreeAncestor_succ_iff parent hpar] at hanc
        rcases hanc with heq | hanc_p
        · have hab : a = b := Fin.succ_injective _ heq
          subst hab; exact ⟨le_rfl, self_mem_layoutComp G L a⟩
        · dsimp only [parent] at hanc_p
          split_ifs at hanc_p with hne
          · let j := (ancSet b).max' hne
            have hj_mem : j ∈ ancSet b := Finset.max'_mem _ hne
            have hj_lt : j < b := (Finset.mem_filter.mp hj_mem).2.1
            have hj_comp : L b ∈ layoutComp G L j := (Finset.mem_filter.mp hj_mem).2.2
            have ⟨haj, hja⟩ := (ih j.val (hk ▸ hj_lt) j rfl).mp hanc_p
            exact ⟨haj.trans (le_of_lt hj_lt), hcomp_mono haj hja hj_comp⟩
          · have h0 : a.succ = 0 :=
              isTreeAncestor_antisymm hT hanc_p (isTreeAncestor_root T 0 a.succ)
            exact (Fin.succ_ne_zero a h0).elim
      · rintro ⟨hab, hmem⟩
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact isTreeAncestor_refl T 0 a.succ
        · have ha_in : a ∈ ancSet b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hmem⟩
          have hne : (ancSet b).Nonempty := ⟨a, ha_in⟩
          let j := (ancSet b).max' hne
          have hj_mem : j ∈ ancSet b := Finset.max'_mem _ hne
          have hj_lt : j < b := (Finset.mem_filter.mp hj_mem).2.1
          have hj_comp : L b ∈ layoutComp G L j := (Finset.mem_filter.mp hj_mem).2.2
          have haj : a ≤ j := Finset.le_max' (ancSet b) a ha_in
          have hsub : layoutSuffix L j ⊆ layoutSuffix L a := fun x hx ↦
            mem_layoutSuffix_iff.mpr (haj.trans (mem_layoutSuffix_iff.mp hx))
          rcases mem_layoutComp_iff.mp hmem with ⟨hmemS, hmemR⟩
          rcases mem_layoutComp_iff.mp hj_comp with ⟨_, hjR⟩
          have hjb_in_a : (G.toSimpleGraph.induce (layoutSuffix L a)).Reachable
              ⟨L j, hsub (self_mem_layoutSuffix L j)⟩ ⟨L b, hmemS⟩ := by
            obtain ⟨w⟩ := hjR
            let emb : G.toSimpleGraph.induce (layoutSuffix L j) →g
                G.toSimpleGraph.induce (layoutSuffix L a) :=
              ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun hadj ↦ hadj⟩
            exact ⟨w.map emb⟩
          have hlj_in_a : L j ∈ layoutComp G L a :=
            mem_layoutComp_iff.mpr ⟨hsub (self_mem_layoutSuffix L j), hmemR.trans hjb_in_a.symm⟩
          have hanc_aj : IsTreeAncestor T 0 a.succ j.succ :=
            (ih j.val (hk ▸ hj_lt) j rfl).mpr ⟨haj, hlj_in_a⟩
          rw [isTreeAncestor_succ_iff parent hpar]
          right
          dsimp only [parent]
          simp only [hne, ↓reduceDIte]
          exact hanc_aj
  refine ⟨T, τ, ⟨hT, (Fin.succ_injective n).comp L.symm.injective, ?_⟩, ?_, ?_⟩
  · intro u v hadj
    rcases le_total (L.symm u) (L.symm v) with hle | hle
    · left
      have hvS : v ∈ layoutSuffix L (L.symm u) := mem_layoutSuffix_iff.mpr hle
      have hadjS : (G.toSimpleGraph.induce (layoutSuffix L (L.symm u))).Adj
          ⟨L (L.symm u), self_mem_layoutSuffix L (L.symm u)⟩ ⟨v, hvS⟩ := by
        simpa [Multigraph.toSimpleGraph_adj] using hadj
      have hv_comp : L (L.symm v) ∈ layoutComp G L (L.symm u) := by
        simpa using mem_layoutComp_iff.mpr ⟨hvS, hadjS.reachable⟩
      exact (hanc_iff (L.symm u) (L.symm v)).mpr ⟨hle, hv_comp⟩
    · right
      have huS : u ∈ layoutSuffix L (L.symm v) := mem_layoutSuffix_iff.mpr hle
      have hadjS : (G.toSimpleGraph.induce (layoutSuffix L (L.symm v))).Adj
          ⟨L (L.symm v), self_mem_layoutSuffix L (L.symm v)⟩ ⟨u, huS⟩ := by
        simpa [Multigraph.toSimpleGraph_adj] using hadj.symm
      have hu_comp : L (L.symm u) ∈ layoutComp G L (L.symm v) := by
        simpa using mem_layoutComp_iff.mpr ⟨huS, hadjS.reachable⟩
      exact (hanc_iff (L.symm v) (L.symm u)).mpr ⟨hle, hu_comp⟩
  · ext v
    simp only [mem_treeSubtreeVerts_iff, Set.mem_univ, iff_true]
    exact isTreeAncestor_root T 0 (τ v)
  · intro i
    ext v
    rw [mem_treeSubtreeVerts_iff]
    change IsTreeAncestor T 0 i.succ (L.symm v).succ ↔ v ∈ layoutComp G L i
    rw [hanc_iff i (L.symm v), Equiv.apply_symm_apply]
    exact ⟨And.right, fun hv ↦ ⟨mem_layoutSuffix_iff.mp (layoutComp_subset_layoutSuffix G L i hv),
      hv⟩⟩

/-- `HasEtwLe G k → HasTreeLayoutEtwLe G k`. -/
theorem hasTreeLayoutEtwLe_of_hasEtwLe {G : Multigraph V E} {k : ℕ}
    (h : HasEtwLe G k) : HasTreeLayoutEtwLe G k := by
  rcases hasEtwLe_iff.mp h with ⟨n, L, hL⟩
  obtain ⟨T, τ, hTL, hroot, hsub⟩ := exists_treeLayout_of_layout (G := G) L
  refine hasTreeLayoutEtwLe_iff.mpr ⟨n + 1, T, 0, τ, hTL, fun u ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
  · rw [lambdaE_eq, hroot, edgeCut_univ, Set.ncard_empty]; exact Nat.zero_le _
  · rw [lambdaE_eq, hsub i, ← deltaEC_eq]
    exact (le_layoutCost (deltaEC G L) i).trans hL

/-- `HasTwLayoutLe G k → HasTreeLayoutTwLe G k`. -/
theorem hasTreeLayoutTwLe_of_hasTwLayoutLe {G : Multigraph V E} {k : ℕ}
    (h : HasTwLayoutLe G k) : HasTreeLayoutTwLe G k := by
  rcases hasTwLayoutLe_iff.mp h with ⟨n, L, hL⟩
  obtain ⟨T, τ, hTL, hroot, hsub⟩ := exists_treeLayout_of_layout (G := G) L
  refine hasTreeLayoutTwLe_iff.mpr ⟨n + 1, T, 0, τ, hTL, fun u ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
  · rw [lambdaV_eq, hroot, vertexBoundary_univ, Set.ncard_empty]; exact Nat.zero_le _
  · rw [lambdaV_eq, hsub i, ← deltaVC_eq]
    exact (le_layoutCost (deltaVC G L) i).trans hL

/-- **Theorem 1 (predicate form)**: `etw(G) ≤ k ↔ p_{λ^e}(G) ≤ k`. -/
theorem hasEtwLe_iff_hasTreeLayoutEtwLe [Finite V] [Finite E] (G : Multigraph V E) (k : ℕ) :
    HasEtwLe G k ↔ HasTreeLayoutEtwLe G k :=
  ⟨hasTreeLayoutEtwLe_of_hasEtwLe, hasEtwLe_of_hasTreeLayoutEtwLe⟩

/-- **Theorem 1** (`arXiv:2112.07524`, Section 2): edge-treewidth equals the tree-layout edge
parameter (`etw(G) = p_{λ^e}(G)`). -/
theorem etw_eq_treeLayoutEtw [Finite V] [Finite E] (G : Multigraph V E) :
    etw G = treeLayoutEtw G := by
  rw [etw_eq_sInf, treeLayoutEtw_eq_sInf]
  congr 1
  ext k
  exact hasEtwLe_iff_hasTreeLayoutEtwLe G k

/-- `HasTreeLayoutEtwLe` is attained at `etw G`. -/
theorem hasTreeLayoutEtwLe_etw [Finite V] [Finite E] (G : Multigraph V E) :
    HasTreeLayoutEtwLe G (etw G) :=
  (hasEtwLe_iff_hasTreeLayoutEtwLe G (etw G)).mp (hasEtwLe_etw G)

/-- Predicate equivalence for treewidth layouts (`p_{δ^{vc}}(G) ≤ k ↔ p_{λ^v}(G) ≤ k`). -/
theorem hasTwLayoutLe_iff_hasTreeLayoutTwLe [Finite V] (G : Multigraph V E) (k : ℕ) :
    HasTwLayoutLe G k ↔ HasTreeLayoutTwLe G k :=
  ⟨hasTreeLayoutTwLe_of_hasTwLayoutLe, hasTwLayoutLe_of_hasTreeLayoutTwLe⟩

/-- Layout treewidth equals the tree-layout vertex parameter (`p_{δ^{vc}}(G) = p_{λ^v}(G)`). -/
theorem twLayout_eq_treeLayoutTw [Finite V] (G : Multigraph V E) :
    twLayout G = treeLayoutTw G := by
  rw [twLayout_eq_sInf, treeLayoutTw_eq_sInf]
  congr 1
  ext k
  exact hasTwLayoutLe_iff_hasTreeLayoutTwLe G k

end EliminationTree

/-! ### 3. Equivalence Between Treewidth and Vertex-Component Layout Width -/

section TreewidthEquivalence

/-- From a finite tree layout `(T, r, τ)` with `∀ u, lambdaV G T r τ u ≤ k`, build a tree
decomposition of `G.toSimpleGraph` of width `≤ k`. -/
theorem hasTreewidthLe_of_hasTreeLayoutTwLe [Finite V] {G : Multigraph V E} {k : ℕ}
    (h : HasTreeLayoutTwLe G k) : G.toSimpleGraph.HasTreewidthLe k := by
  classical
  rcases hasTreeLayoutTwLe_iff.mp h with ⟨m, T, r, τ, hTL, hlam⟩
  let X : Fin m → Set V := fun u ↦ {v : V | τ v = u} ∪ vertexBoundary G (treeSubtreeVerts T r τ u)
  refine (G.toSimpleGraph.hasTreewidthLe_iff).mpr ⟨m, T, X, ?_, fun u ↦ ⟨Set.toFinite _, ?_⟩⟩
  · refine SimpleGraph.isTreeDecomposition_iff.mpr ⟨hTL.isTree, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨τ v, Or.inl rfl⟩
    · intro u v hadj
      have hadjM : G.Adj u v := G.toSimpleGraph_adj.mp hadj
      rcases hTL.adj_comparable hadjM with h_uv | h_vu
      · refine ⟨τ v, Or.inr (mem_vertexBoundary_iff.mpr
            ⟨?_, v, mem_treeSubtreeVerts_iff.mpr (isTreeAncestor_refl T r (τ v)), hadjM.symm⟩),
          Or.inl rfl⟩
        intro hu_in
        exact hadjM.ne (hTL.injective
          (isTreeAncestor_antisymm hTL.isTree h_uv (mem_treeSubtreeVerts_iff.mp hu_in)))
      · refine ⟨τ u, Or.inl rfl, Or.inr (mem_vertexBoundary_iff.mpr
            ⟨?_, u, mem_treeSubtreeVerts_iff.mpr (isTreeAncestor_refl T r (τ u)), hadjM⟩)⟩
        intro hv_in
        exact hadjM.ne (hTL.injective
          (isTreeAncestor_antisymm hTL.isTree (mem_treeSubtreeVerts_iff.mp hv_in) h_vu))
    · intro v
      have hmem_self : τ v ∈ {u : Fin m | v ∈ X u} := Or.inl rfl
      refine ((connected_iff_exists_forall_reachable _).mpr
        ⟨⟨τ v, hmem_self⟩, fun ⟨u, hu⟩ ↦ ?_⟩).preconnected
      rcases hu with rfl | huB
      · exact Reachable.refl _
      · rcases mem_vertexBoundary_iff.mp huB with ⟨hv_not, w, hw_sub, hadj⟩
        have hw_anc : IsTreeAncestor T r u (τ w) := mem_treeSubtreeVerts_iff.mp hw_sub
        have hvw_comp : IsTreeAncestor T r (τ v) (τ w) := by
          rcases hTL.adj_comparable hadj.symm with h | h
          · exact h
          · exact (hv_not (mem_treeSubtreeVerts_iff.mpr
              (isTreeAncestor_trans hTL.isTree hw_anc h))).elim
        have hvu_anc : IsTreeAncestor T r (τ v) u := by
          rcases isTreeAncestor_total_of_le hTL.isTree hvw_comp hw_anc with h | h
          · exact h
          · exact (hv_not (mem_treeSubtreeVerts_iff.mpr h)).elim
        obtain ⟨p, hp, _⟩ := hTL.isTree.existsUnique_path r u
        have hv_on_p : τ v ∈ p.support := isTreeAncestor_iff.mp hvu_anc p hp
        let q : T.Walk (τ v) u := p.dropUntil (τ v) hv_on_p
        have hq_mem : ∀ z ∈ q.support, v ∈ X z := by
          intro z hz
          by_cases hzv : z = τ v
          · exact Or.inl hzv.symm
          · right
            have hz_p : z ∈ p.support := Walk.support_dropUntil_subset_support p hv_on_p hz
            have hz_anc_u : IsTreeAncestor T r z u := isTreeAncestor_iff.mpr fun p' hp' ↦ by
              rw [(hTL.isTree.existsUnique_path r u).unique hp' hp]; exact hz_p
            have hw_z : w ∈ treeSubtreeVerts T r τ z :=
              mem_treeSubtreeVerts_iff.mpr (isTreeAncestor_trans hTL.isTree hz_anc_u hw_anc)
            have hv_anc_z : IsTreeAncestor T r (τ v) z := by
              rw [isTreeAncestor_iff]
              intro p' hp'
              have heq : p' = (p.takeUntil (τ v) hv_on_p).append (q.takeUntil z hz) := by
                apply (hTL.isTree.existsUnique_path r z).unique hp'
                have hsub : ((p.takeUntil (τ v) hv_on_p).append (q.takeUntil z hz)).append
                    (q.dropUntil z hz) = p := by
                  rw [← Walk.append_assoc, Walk.take_spec, Walk.take_spec]
                exact Walk.IsPath.of_append_left (hsub.symm ▸ hp)
              rw [heq, Walk.support_append, List.mem_append]
              exact Or.inl (Walk.end_mem_support _)
            have hv_not_z : v ∉ treeSubtreeVerts T r τ z := fun hz_v ↦
              hzv (isTreeAncestor_antisymm hTL.isTree (mem_treeSubtreeVerts_iff.mp hz_v) hv_anc_z)
            exact mem_vertexBoundary_iff.mpr ⟨hv_not_z, w, hw_z, hadj⟩
        exact ⟨q.induce {z : Fin m | v ∈ X z} hq_mem⟩
  · have hsing : ({v : V | τ v = u} : Set V).ncard ≤ 1 := by
      by_cases hne : ({v : V | τ v = u} : Set V).Nonempty
      · rcases hne with ⟨v₀, hv₀⟩
        have heq : ({v : V | τ v = u} : Set V) = {v₀} := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun hv ↦ hTL.injective (hv.trans hv₀.symm), fun hv ↦ hv ▸ hv₀⟩
        rw [heq, Set.ncard_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega
    calc (X u).ncard
        ≤ ({v : V | τ v = u} : Set V).ncard +
            (vertexBoundary G (treeSubtreeVerts T r τ u)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ 1 + lambdaV G T r τ u := Nat.add_le_add hsing (le_of_eq (lambdaV_eq G T r τ u).symm)
      _ ≤ k + 1 := by have := hlam u; omega

/-- Prefix of a walk up to step `k`. -/
private def walkTake {G' : SimpleGraph V} : ∀ {a b : V} (p : G'.Walk a b) (k : ℕ),
    G'.Walk a (p.getVert k)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h q, k + 1 => .cons h (walkTake q k)

/-- Suffix of a walk starting at step `k`. -/
private def walkDrop {G' : SimpleGraph V} : ∀ {a b : V} (p : G'.Walk a b) (k : ℕ),
    G'.Walk (p.getVert k) b
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, 0 => .cons h q
  | _, _, .cons _ q, k + 1 => walkDrop q k

private lemma walkTake_length {G' : SimpleGraph V} : ∀ {a b : V} (p : G'.Walk a b) (k : ℕ),
    (walkTake p k).length = min k p.length
  | _, _, .nil, _ => by simp [walkTake]
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons _ q, k + 1 => by
      change (walkTake q k).length + 1 = min (k + 1) (q.length + 1)
      rw [walkTake_length q k, Nat.add_min_add_right]

private lemma walkDrop_length {G' : SimpleGraph V} : ∀ {a b : V} (p : G'.Walk a b) (k : ℕ),
    (walkDrop p k).length = p.length - k
  | _, _, .nil, _ => by simp [walkDrop]
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons _ q, k + 1 => by
      change (walkDrop q k).length = (q.length + 1) - (k + 1)
      rw [walkDrop_length q k, Nat.add_sub_add_right]

private lemma walkTake_getVert {G' : SimpleGraph V} : ∀ {a b : V} (p : G'.Walk a b) (k j : ℕ),
    (walkTake p k).getVert j = p.getVert (min j k)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ _, 0, _ => by rw [Nat.min_zero]; rfl
  | _, _, .cons _ _, _ + 1, 0 => rfl
  | _, _, .cons _ q, k + 1, j + 1 => by
      change (walkTake q k).getVert j = (Walk.cons _ q).getVert (min (j + 1) (k + 1))
      rw [Nat.add_min_add_right]
      exact walkTake_getVert q k j

private lemma walkDrop_getVert {G' : SimpleGraph V} : ∀ {a b : V} (p : G'.Walk a b) (k j : ℕ),
    (walkDrop p k).getVert j = p.getVert (k + j)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ _, 0, j => by rw [Nat.zero_add]; rfl
  | _, _, .cons _ q, k + 1, j => by
      change (walkDrop q k).getVert j = (Walk.cons _ q).getVert (k + 1 + j)
      rw [show k + 1 + j = (k + j) + 1 by omega]
      exact walkDrop_getVert q k j

/-- Walk-shortcutting lemma for a perfect elimination ordering `σ` of a chordal graph `G'`:
if `a ≠ b` are joined by a walk whose internal vertices all have strictly smaller `σ`-index than
both `a` and `b`, then `G'.Adj a b`. -/
private lemma adj_of_peo_walk {n : ℕ} {G' : SimpleGraph V} {σ : Fin n ≃ V}
    (hpeo : G'.IsPerfectElimination σ) {a b : V} (hab : a ≠ b)
    (p : G'.Walk a b)
    (hint : ∀ k : ℕ, 0 < k → k < p.length →
      σ.symm (p.getVert k) < σ.symm a ∧ σ.symm (p.getVert k) < σ.symm b) :
    G'.Adj a b := by
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | _ len ih =>
    by_cases h0 : len = 0
    · exact (hab (Walk.eq_of_length_eq_zero (hlen.trans h0))).elim
    · by_cases h1 : len = 1
      · have hp1 : p.length = 1 := hlen.trans h1
        have hadj := p.adj_getVert_succ (i := 0) (by omega)
        rwa [Walk.getVert_zero, zero_add, ← hp1, Walk.getVert_length] at hadj
      · have h2 : 2 ≤ len := by omega
        let idxSet : Finset ℕ := Finset.Ioo 0 len
        have hne : idxSet.Nonempty := ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
        obtain ⟨m, hm_mem, hm_min⟩ :=
          Finset.exists_min_image idxSet (fun k ↦ (σ.symm (p.getVert k)).val) hne
        have hm_pos : 0 < m := (Finset.mem_Ioo.mp hm_mem).1
        have hm_lt : m < p.length := hlen.symm ▸ (Finset.mem_Ioo.mp hm_mem).2
        let u := p.getVert (m - 1)
        let w := p.getVert (m + 1)
        let vm := p.getVert m
        have hmu : G'.Adj vm u := by
          have := p.adj_getVert_succ (i := m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at this
          exact this.symm
        have hmw : G'.Adj vm w := p.adj_getVert_succ hm_lt
        have hlt_u : σ.symm vm < σ.symm u := by
          by_cases hm1 : m - 1 = 0
          · have hu : u = a := by dsimp only [u]; rw [hm1, Walk.getVert_zero]
            rw [hu]; exact (hint m hm_pos hm_lt).1
          · have hu_mem : m - 1 ∈ idxSet := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
            have hle := hm_min (m - 1) hu_mem
            have hne_vu : vm ≠ u := hmu.ne
            exact lt_of_le_of_ne hle (fun h ↦ hne_vu (σ.symm.injective h))
        have hlt_w : σ.symm vm < σ.symm w := by
          by_cases hm1 : m + 1 = p.length
          · have hw : w = b := by dsimp only [w]; rw [hm1, Walk.getVert_length]
            rw [hw]; exact (hint m hm_pos hm_lt).2
          · have hw_mem : m + 1 ∈ idxSet := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
            have hle := hm_min (m + 1) hw_mem
            have hne_vw : vm ≠ w := hmw.ne
            exact lt_of_le_of_ne hle (fun h ↦ hne_vw (σ.symm.injective h))
        have hmin_eq : min (m - 1) p.length = m - 1 := Nat.min_eq_left (by omega)
        by_cases huw : p.getVert (m - 1) = p.getVert (m + 1)
        · let q : G'.Walk a b :=
            (walkTake p (m - 1)).append ((walkDrop p (m + 1)).copy huw.symm rfl)
          have hq_len : q.length = len - 2 := by
            dsimp only [q]
            rw [Walk.length_append, walkTake_length, hmin_eq, Walk.length_copy, walkDrop_length]
            omega
          refine ih (len - 2) (by omega) q (fun j hj0 hjlt ↦ ?_) hq_len
          rw [hq_len] at hjlt
          by_cases hjm : j ≤ m - 1
          · have hgv : q.getVert j = p.getVert j := by
              dsimp only [q]
              rw [Walk.getVert_append, walkTake_length, hmin_eq]
              split_ifs with hcond
              · rw [walkTake_getVert, Nat.min_eq_left hjm]
              · have h0 : j - (m - 1) = 0 := by omega
                have hjeq : j = m - 1 := by omega
                rw [h0, Walk.getVert_zero, hjeq]
            rw [hgv]; exact hint j hj0 (by omega)
          · have hgv : q.getVert j = p.getVert (j + 2) := by
              dsimp only [q]
              rw [Walk.getVert_append, walkTake_length, hmin_eq]
              split_ifs with hcond
              · omega
              · rw [Walk.getVert_copy, walkDrop_getVert]
                congr 1; omega
            rw [hgv]; exact hint (j + 2) (by omega) (by omega)
        · have huw_adj : G'.Adj (p.getVert (m - 1)) (p.getVert (m + 1)) := by
            have := hpeo hlt_u hlt_w (σ.symm.injective.ne huw)
              (by simpa [u, vm] using hmu) (by simpa [w, vm] using hmw)
            simpa [u, w] using this
          let q : G'.Walk a b :=
            (walkTake p (m - 1)).append (Walk.cons huw_adj (walkDrop p (m + 1)))
          have hq_len : q.length = len - 1 := by
            dsimp only [q]
            rw [Walk.length_append, Walk.length_cons, walkTake_length, hmin_eq, walkDrop_length]
            omega
          refine ih (len - 1) (by omega) q (fun j hj0 hjlt ↦ ?_) hq_len
          rw [hq_len] at hjlt
          by_cases hjm : j ≤ m - 1
          · have hgv : q.getVert j = p.getVert j := by
              dsimp only [q]
              rw [Walk.getVert_append, walkTake_length, hmin_eq]
              split_ifs with hcond
              · rw [walkTake_getVert, Nat.min_eq_left hjm]
              · have h0 : j - (m - 1) = 0 := by omega
                have hjeq : j = m - 1 := by omega
                rw [h0, Walk.getVert_zero, hjeq]
            rw [hgv]; exact hint j hj0 (by omega)
          · have hgv : q.getVert j = p.getVert (j + 1) := by
              dsimp only [q]
              rw [Walk.getVert_append, walkTake_length, hmin_eq]
              split_ifs with hcond
              · omega
              · have hpos : ∃ d, j - (m - 1) = d + 1 := ⟨j - m, by omega⟩
                rcases hpos with ⟨d, hd⟩
                rw [hd, Walk.getVert_cons_succ, walkDrop_getVert]
                congr 1; omega
            rw [hgv]; exact hint (j + 1) (by omega) (by omega)

/-- From `G.toSimpleGraph.HasTreewidthLe k`, construct a linear layout `L` with
`layoutCost (deltaVC G L) ≤ k` by reversing a perfect elimination ordering of a chordal
supergraph. -/
theorem hasTwLayoutLe_of_hasTreewidthLe [Finite V] {G : Multigraph V E} {k : ℕ}
    (h : G.toSimpleGraph.HasTreewidthLe k) : HasTwLayoutLe G k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨G', hle, hchordal, hclq⟩ :=
    (G.toSimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph).mp h
  obtain ⟨σ, hpeo⟩ := (SimpleGraph.isChordal_iff_exists_isPerfectElimination).mp hchordal
  let n := Fintype.card V
  let revEquiv : Fin n ≃ Fin n :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let L : Fin n ≃ V := revEquiv.trans σ
  have hL_symm : ∀ v : V, L.symm v = (σ.symm v).rev := by
    intro v
    apply L.injective
    simp [L, revEquiv]
  refine hasTwLayoutLe_iff.mpr ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  let C := layoutComp G L i
  let B := vertexBoundary G C
  have hclq_set : G'.IsClique (insert (L i) B) := by
    have hlt_i : ∀ v ∈ B, σ.symm (L i) < σ.symm v := by
      intro v hv
      rcases mem_vertexBoundary_iff.mp hv with ⟨hvC, u, huC, hadj⟩
      have hlt := lt_of_adj_layoutComp G L i huC hvC hadj
      rw [hL_symm v] at hlt
      have hi_eq : i = (σ.symm (L i)).rev := by
        simpa [hL_symm] using (Equiv.symm_apply_apply L i).symm
      rw [hi_eq] at hlt
      exact Fin.rev_lt_rev.mp hlt
    have hlt_C : ∀ c ∈ C, c ≠ L i → σ.symm c < σ.symm (L i) := by
      intro c hc hne
      have hge : i ≤ L.symm c := mem_layoutSuffix_iff.mp (layoutComp_subset_layoutSuffix G L i hc)
      have hne_i : i ≠ L.symm c := fun heq ↦ hne (by simpa using congrArg L heq.symm)
      have hgt : i < L.symm c := lt_of_le_of_ne hge hne_i
      rw [hL_symm c] at hgt
      have hi_eq : i = (σ.symm (L i)).rev := by
        simpa [hL_symm] using (Equiv.symm_apply_apply L i).symm
      rw [hi_eq] at hgt
      exact Fin.rev_lt_rev.mp hgt
    have hadj_Li : ∀ v ∈ B, G'.Adj (L i) v := by
      intro v hv
      rcases mem_vertexBoundary_iff.mp hv with ⟨hvC, u, huC, hadj⟩
      rcases mem_layoutComp_iff.mp huC with ⟨huS, huR⟩
      obtain ⟨w⟩ := huR
      let w0 : G'.Walk (L i) u := w.map ⟨Subtype.val, fun hab ↦ hle hab⟩
      have hw0_in : ∀ x ∈ w0.support, x ∈ C := by
        intro x hx
        rw [Walk.support_map, List.mem_map] at hx
        rcases hx with ⟨⟨y, hyS⟩, hyw, rfl⟩
        exact mem_layoutComp_iff.mpr ⟨hyS, ⟨w.takeUntil ⟨y, hyS⟩ hyw⟩⟩
      let w1 : G'.Walk (L i) v := w0.concat (hle (G.toSimpleGraph_adj.mpr hadj))
      let q : G'.Walk (L i) v := w1.toPath.1
      have hq_path : q.IsPath := w1.toPath.2
      have hq_sub : ∀ x ∈ q.support, x ∈ w1.support :=
        fun _ hx ↦ Walk.support_toPath_subset_support w1 hx
      refine adj_of_peo_walk hpeo (fun h ↦ hvC (h ▸ self_mem_layoutComp G L i)) q
        fun j hj0 hjlt ↦ ?_
      have hx_mem : q.getVert j ∈ w1.support := hq_sub _ (q.getVert_mem_support j)
      have hx_ne_a : q.getVert j ≠ L i := by
        intro heq
        have h0 : j = 0 := hq_path.getVert_injOn (Set.mem_Iic.mpr (le_of_lt hjlt))
          (Set.mem_Iic.mpr (Nat.zero_le _)) (heq.trans (Walk.getVert_zero q).symm)
        omega
      have hx_ne_b : q.getVert j ≠ v := by
        intro heq
        have h0 : j = q.length := hq_path.getVert_injOn (Set.mem_Iic.mpr (le_of_lt hjlt))
          (Set.mem_Iic.mpr le_rfl) (heq.trans (Walk.getVert_length q).symm)
        omega
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx_mem
      have hx_C : q.getVert j ∈ C := by
        rcases hx_mem with hx0 | hxv
        · exact hw0_in _ hx0
        · exact (hx_ne_b hxv).elim
      have h1 := hlt_C _ hx_C hx_ne_a
      exact ⟨h1, h1.trans (hlt_i v (mem_vertexBoundary_iff.mpr ⟨hvC, u, huC, hadj⟩))⟩
    intro x hx y hy hxy
    rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
    · exact (hxy rfl).elim
    · exact hadj_Li y hyB
    · exact (hadj_Li x hxB).symm
    · have h1 := hadj_Li x hxB
      have h2 := hadj_Li y hyB
      have := hpeo (hlt_i x hxB) (hlt_i y hyB) (σ.symm.injective.ne hxy)
        (by simpa using h1) (by simpa using h2)
      simpa using this
  have hnotmem : L i ∉ B := fun h ↦ (mem_vertexBoundary_iff.mp h).1 (self_mem_layoutComp G L i)
  have hclq_fin : G'.IsClique ((insert (L i) B).toFinset : Set V) := by
    simpa only [Set.coe_toFinset] using hclq_set
  have hcard_le : (insert (L i) B).toFinset.card ≤ G'.cliqueNum :=
    hclq_fin.card_le_cliqueNum
  have hcard_eq : (insert (L i) B).toFinset.card = B.ncard + 1 := by
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_insert_of_notMem hnotmem (Set.toFinite _)]
  rw [deltaVC_eq]
  change B.ncard ≤ k
  omega

/-- Predicate equivalence: `G.toSimpleGraph.HasTreewidthLe k ↔ HasTwLayoutLe G k`. -/
theorem hasTreewidthLe_iff_hasTwLayoutLe [Finite V] (G : Multigraph V E) (k : ℕ) :
    G.toSimpleGraph.HasTreewidthLe k ↔ HasTwLayoutLe G k :=
  ⟨hasTwLayoutLe_of_hasTreewidthLe,
   fun h ↦ hasTreewidthLe_of_hasTreeLayoutTwLe (hasTreeLayoutTwLe_of_hasTwLayoutLe h)⟩

/-- Treewidth equals layout treewidth (`tw(G) = p_{δ^{vc}}(G)`). -/
theorem treewidth_eq_twLayout [Finite V] (G : Multigraph V E) :
    G.toSimpleGraph.treewidth = twLayout G := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.treewidth_le_iff, hasTreewidthLe_iff_hasTwLayoutLe]
    exact hasTwLayoutLe_twLayout G
  · rw [twLayout_le_iff, ← hasTreewidthLe_iff_hasTwLayoutLe]
    exact G.toSimpleGraph.hasTreewidthLe_treewidth

/-- Treewidth equals tree-layout vertex width (`tw(G) = p_{λ^v}(G)`). -/
theorem treewidth_eq_treeLayoutTw [Finite V] (G : Multigraph V E) :
    G.toSimpleGraph.treewidth = treeLayoutTw G :=
  (treewidth_eq_twLayout G).trans (twLayout_eq_treeLayoutTw G)

/-- Treewidth never exceeds edge-treewidth (`tw(G) ≤ etw(G)`). -/
theorem treewidth_le_etw [Finite V] [Finite E] (G : Multigraph V E) :
    G.toSimpleGraph.treewidth ≤ etw G := by
  rw [treewidth_eq_twLayout]
  exact twLayout_le_etw G

end TreewidthEquivalence

end Papers.arxiv_2112_07524
