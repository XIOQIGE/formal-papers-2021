module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15288.ExtremalFamilies

/-!
# Structural Characterization of the Tree Family $\mathcal{F}_2(n, \gamma)$ (`arXiv:2103.15288v1`)

Combinatorial characterization (under standard Lean axioms) of the large-domination extremal tree
family $\mathcal{F}_2(n, \gamma)$ (`InTreeFamilyF2Literal` and `InTreeFamilyF2`) from Section 3
Definition 3.1(ii), Theorem 3.2(ii), and Section 4 Theorem 4.1(ii) (``(ii)) of Chang
Liu and Jianping Li, *Sharp bounds on the zeroth-order general Randić index of trees in terms of
domination number* (`Zeroth-order.tex`, `arXiv:2103.15288v1`).

## Main declarations

- **Leaf-count characterization of paths**:
  - `Papers.arxiv_2103_15288.nonempty_iso_pathGraph_of_leaves_eq_two`,
    `Papers.arxiv_2103_15288.two_le_card_of_isTree_three_mul_eq`.
- **Inductive structural theorem and equivalence for `InTreeFamilyF2Literal`**:
  - `Papers.arxiv_2103_15288.inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq`,
    `Papers.arxiv_2103_15288.inTreeFamilyF2Literal_iff_three_mul_dominationNumber_eq`.
- **Branch specializations of `InTreeFamilyF2`**:
  - `Papers.arxiv_2103_15288.inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil`,
    `Papers.arxiv_2103_15288.inTreeFamilyF2_iff_literal_of_three_add_le`.

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 3, Definition 3.1(ii) (line 246) and Theorem 3.2(ii) proof (lines 362, 415–484):
    `nonempty_iso_pathGraph_of_leaves_eq_two`,
    `inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq`,
    `inTreeFamilyF2Literal_iff_three_mul_dominationNumber_eq`,
    `inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil`,
    `inTreeFamilyF2_iff_literal_of_three_add_le`.
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-! ### 1. Path Characterization at Two Leaves and Minimum Order Bound -/

/-- Every finite tree of order $n \ge 2$ with exactly $2$ leaves is isomorphic to `pathGraph n`. -/
theorem nonempty_iso_pathGraph_of_leaves_eq_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hleaves : G.leaves.card = 2) :
    Nonempty (G ≃g pathGraph n) := by
  have hsum := hT.sum_degree_sub_two_eq_card_leaves_sub_two (hn ▸ hn2)
  rw [hleaves] at hsum
  have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    by_contra hlt
    have hv_mem : v ∈ Finset.univ.filter (fun w : V ↦ 3 ≤ G.degree w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
    have hv_le : G.degree v - 2 ≤ ∑ w ∈ Finset.univ.filter (fun w : V ↦ 3 ≤ G.degree w),
        (G.degree w - 2) :=
      Finset.single_le_sum (f := fun w : V ↦ G.degree w - 2) (fun _ _ ↦ Nat.zero_le _) hv_mem
    omega
  obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
  exact ⟨hn ▸ e⟩

/-- Any finite tree of order $n$ satisfying $3 \gamma = n + |L(G)|$ has at least $2$ vertices. -/
theorem two_le_card_of_isTree_three_mul_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (heq : 3 * γ = n + G.leaves.card) :
    2 ≤ n := by
  have : Nonempty V := hT.connected.nonempty
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  by_contra hlt
  have hcard1 : Fintype.card V = 1 := by omega
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  have hleaves0 : G.leaves = ∅ := by
    ext v
    simp only [mem_leaves_iff, Finset.notMem_empty, iff_false]
    intro hdeg
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
    exact hvw.ne (@Subsingleton.elim V hsub v w)
  rw [hleaves0, Finset.card_empty] at heq
  omega

/-! ### 2. Inductive Structural Theorem for $3\gamma = n + |L(G)|$ with $\Delta(G) \le 3$ -/

private def HasF2DomSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℕ) : Prop :=
  ∃ D : Finset V,
    G.IsDominatingSet (D : Set V) ∧
    D.card = γ ∧
    (∀ v ∈ D, G.degree v = 1 ∨ G.degree v = 2) ∧
    (∀ v : V, v ∉ D → G.degree v = 2 ∨ G.degree v = 3)

private lemma unique_dom_neighbor_of_hasF2DomSet_data
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : n + 2 ≤ 3 * γ) (h2γ : 2 * γ ≤ n)
    (heq : 3 * γ = n + G.leaves.card) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hDcard : D.card = γ)
    (hdD : ∀ v ∈ D, G.degree v = 1 ∨ G.degree v = 2)
    (hdC : ∀ v : V, v ∉ D → G.degree v = 2 ∨ G.degree v = 3) :
    (D.filter fun v ↦ G.degree v = 1).card = 3 * γ - n ∧
      (D.filter fun v ↦ G.degree v = 2).card = n - 2 * γ ∧
      (∀ v : V, v ∉ D → (D.filter fun u ↦ G.Adj v u).card = 1) := by
  classical
  have hD1_eq : D.filter (fun v ↦ G.degree v = 1) = G.leaves := by
    ext v
    simp only [Finset.mem_filter, mem_leaves_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by_contra fun hv ↦ by have := hdC v hv; omega, h⟩⟩
  have hc1 : (D.filter fun v ↦ G.degree v = 1).card = 3 * γ - n := by
    rw [hD1_eq]; omega
  have hdisj12 : Disjoint (D.filter fun v ↦ G.degree v = 1)
      (D.filter fun v ↦ G.degree v = 2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunionD : (D.filter fun v ↦ G.degree v = 1) ∪
      (D.filter fun v ↦ G.degree v = 2) = D := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ (hdD v hv).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
  have hc2 : (D.filter fun v ↦ G.degree v = 2).card = n - 2 * γ := by
    have h := Finset.card_union_of_disjoint hdisj12
    rw [hunionD, hDcard, hc1] at h
    omega
  refine ⟨hc1, hc2, fun v hv ↦ ?_⟩
  have hsumD : ∑ u ∈ D, G.degree u = n - γ := by
    rw [← hunionD, Finset.sum_union hdisj12,
      Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2,
      Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hc1, hc2]
    omega
  have hswap : ∑ w ∈ Finset.univ \ D, (D.filter fun u ↦ G.Adj w u).card =
      ∑ u ∈ D, ((Finset.univ \ D).filter fun w ↦ G.Adj u w).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [adj_comm]
  have hub : ∑ w ∈ Finset.univ \ D, (D.filter fun u ↦ G.Adj w u).card ≤
      (Finset.univ \ D).card := by
    rw [hswap, Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, hn,
      hDcard, ← hsumD]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree u]
    exact Finset.card_le_card fun w hw ↦
      (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
  have hlb_pt : ∀ w ∈ Finset.univ \ D, 1 ≤ (D.filter fun u ↦ G.Adj w u).card := fun w hw ↦ by
    obtain ⟨u, huD, hwu⟩ := hD w (Finset.mem_coe.not.mpr (Finset.mem_sdiff.mp hw).2)
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huD, hwu⟩⟩
  have hsum_one : ∑ _w ∈ Finset.univ \ D, 1 = (Finset.univ \ D).card := by simp
  have heq_sum : ∑ w ∈ Finset.univ \ D, (D.filter fun u ↦ G.Adj w u).card =
      ∑ _w ∈ Finset.univ \ D, 1 :=
    le_antisymm (hub.trans_eq hsum_one.symm) (Finset.sum_le_sum hlb_pt)
  exact ((Finset.sum_eq_sum_iff_of_le hlb_pt).mp heq_sum.symm v
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm

private lemma inTreeFamilyF2Literal_of_hasF2DomSet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hn2 : n + 2 ≤ 3 * γ) (heq : 3 * γ = n + G.leaves.card) (hF2 : HasF2DomSet G γ) :
    InTreeFamilyF2Literal G n γ := by
  classical
  have hn_ge2 : 2 ≤ n := two_le_card_of_isTree_three_mul_eq hT hn heq
  have h2γ : 2 * γ ≤ n := by
    have := hT.two_mul_dominationNumber_le_card (hn ▸ hn_ge2); omega
  obtain ⟨D, hD, hDcard, hdD, hdC⟩ := hF2
  obtain ⟨hc1, hc2, h1nbr⟩ :=
    unique_dom_neighbor_of_hasF2DomSet_data hn hn2 h2γ heq hD hDcard hdD hdC
  have htwin : ∀ u : V, (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.degree w = 1).card ≤ 1 := by
    intro u
    by_contra hlt
    have heq_set : Finset.univ.filter (fun w ↦ G.Adj u w ∧ G.degree w = 1) =
        G.neighborFinset u ∩ G.leaves := by
      ext w; simp [mem_neighborFinset, mem_leaves_iff]
    have hlt3 := hT.three_mul_dominationNumber_lt_of_exists_two_leaf_neighbors
      ⟨u, by rw [← heq_set]; omega⟩
    omega
  have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v ↦ by
    by_cases hv : v ∈ D
    · rcases hdD v hv with h | h <;> omega
    · rcases hdC v hv with h | h <;> omega
  have hB_eq : Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v) =
      Finset.univ.filter (fun v : V ↦ G.degree v = 3) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by have := hdeg_le3 v; omega, fun h ↦ by omega⟩
  have hN3 : (Finset.univ.filter fun v : V ↦ G.degree v = 3).card = 3 * γ - n - 2 := by
    have hex := hT.sum_degree_sub_two_eq_card_leaves_sub_two (hn ▸ hn_ge2)
    rw [hB_eq, Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
      Finset.sum_const, smul_eq_mul] at hex
    omega
  have hD3 : (D.filter fun v ↦ G.degree v = 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv; have := hdD v hv; omega
  have hN2 : (Finset.univ.filter fun v : V ↦ G.degree v = 2).card = 3 * n - 6 * γ + 2 := by
    let U₁ := Finset.univ.filter (fun v : V ↦ G.degree v = 1)
    let U₂ := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
    let U₃ := Finset.univ.filter (fun v : V ↦ G.degree v = 3)
    have hd12 : Disjoint U₁ U₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd123 : Disjoint (U₁ ∪ U₂) U₃ := Finset.disjoint_left.mpr fun v h12 h3 ↦ by
      rw [Finset.mem_filter] at h3
      rcases Finset.mem_union.mp h12 with h1 | h2 <;> rw [Finset.mem_filter] at * <;> omega
    have hu : U₁ ∪ U₂ ∪ U₃ = Finset.univ := by
      ext v; simp only [U₁, U₂, U₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := hT.one_le_degree (hn ▸ hn_ge2) v; have := hdeg_le3 v; omega
    have hsum_u : U₁.card + U₂.card + U₃.card = n := by
      rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hu,
        Finset.card_univ, hn]
    have hU₁ : U₁.card = G.leaves.card := by rw [leaves_def]
    dsimp only [U₁, U₂, U₃] at hsum_u hU₁
    omega
  rw [inTreeFamilyF2Literal_iff]
  refine ⟨hT, hn, hdom, hn2, h2γ, htwin, D, hD, hDcard, Or.inr ⟨hdD, hc2, hc1, hdC, ?_, ?_, h1nbr⟩⟩
  · rw [hN2, hc2]; omega
  · rw [hN3, hD3]; omega

private lemma dominationNumber_le_add_one_of_emb_cover
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (u : V) (f : W ↪ V) (h_adj : ∀ x y : W, H.Adj x y → G.Adj (f x) (f y))
    (h_cover : ∀ x : V, x ≠ u → (∃ y : W, f y = x) ∨ G.Adj x u) :
    G.dominationNumber ≤ H.dominationNumber + 1 := by
  classical
  obtain ⟨D', hD'_dom, hD'_card⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  let D : Finset V := insert u (D'.map f)
  have hD_dom : G.IsDominatingSet (D : Set V) := fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, not_or] at hx
    rcases h_cover x hx.1 with ⟨y, rfl⟩ | hadj
    · obtain ⟨z, hzD', hyz⟩ := hD'_dom y fun h ↦ hx.2 ⟨y, h, rfl⟩
      exact ⟨f z, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hzD', rfl⟩)),
        h_adj y z hyz⟩
    · exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), hadj⟩
  exact (G.dominationNumber_le_of_isDominatingSet hD_dom).trans
    ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map, hD'_card]))

private lemma card_subtype_ne_add_one' {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma parent_shift_not_mem
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ v₃ : V} (hv₁₂ : G.Adj v₁ v₂) (hv₂₃ : G.Adj v₂ v₃) (hv₁₃ : v₁ ≠ v₃)
    {γ : ℕ} (hdom : G.dominationNumber = γ) (hγ2 : 2 ≤ γ)
    (hT₂ : ((G.deleteVertex v₁).deleteVertex ⟨v₂, hv₁₂.ne'⟩).IsTree)
    {D₂ : Finset {x : {v : V // v ≠ v₁} // x ≠ ⟨v₂, hv₁₂.ne'⟩}}
    (hD₂_dom : ((G.deleteVertex v₁).deleteVertex ⟨v₂, hv₁₂.ne'⟩).IsDominatingSet (D₂ : Set _))
    (hD₂_card : D₂.card = γ - 1)
    (hdC₂ : ∀ x, x ∉ D₂ →
      ((G.deleteVertex v₁).deleteVertex ⟨v₂, hv₁₂.ne'⟩).degree x = 2 ∨
        ((G.deleteVertex v₁).deleteVertex ⟨v₂, hv₁₂.ne'⟩).degree x = 3)
    (h1nbr₂ : ∀ x, x ∉ D₂ →
      (D₂.filter fun y ↦ ((G.deleteVertex v₁).deleteVertex ⟨v₂, hv₁₂.ne'⟩).Adj x y).card = 1) :
    (⟨⟨v₃, hv₁₃.symm⟩, fun h ↦ hv₂₃.ne' (congrArg Subtype.val h)⟩ :
      {x : {v : V // v ≠ v₁} // x ≠ ⟨v₂, hv₁₂.ne'⟩}) ∉ D₂ := by
  let T₂ := (G.deleteVertex v₁).deleteVertex ⟨v₂, hv₁₂.ne'⟩
  let v₃'' : {x : {v : V // v ≠ v₁} // x ≠ ⟨v₂, hv₁₂.ne'⟩} :=
    ⟨⟨v₃, hv₁₃.symm⟩, fun h ↦ hv₂₃.ne' (congrArg Subtype.val h)⟩
  let ι₂ : {x : {v : V // v ≠ v₁} // x ≠ ⟨v₂, hv₁₂.ne'⟩} ↪ V :=
    ⟨fun x ↦ x.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  intro hv₃_in
  let p := hT₂.treeParent v₃''
  let S₂ := (D₂.erase v₃'').image p
  let D' : Finset V := insert v₂ (S₂.map ι₂)
  have hS_card : S₂.card ≤ γ - 2 := by
    refine Finset.card_image_le.trans ?_
    have her : (D₂.erase v₃'').card = D₂.card - 1 := Finset.card_erase_of_mem hv₃_in
    omega
  have hD'_card : D'.card ≤ γ - 1 := by
    have hins : D'.card ≤ (S₂.map ι₂).card + 1 := Finset.card_insert_le v₂ (S₂.map ι₂)
    rw [Finset.card_map] at hins
    omega
  have hD'_dom : G.IsDominatingSet (D' : Set V) := fun u hu ↦ by
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, not_or] at hu
    by_cases huv₁ : u = v₁
    · exact ⟨v₂, Finset.mem_coe.mpr (Finset.mem_insert_self v₂ _), huv₁ ▸ hv₁₂⟩
    · by_cases huv₃ : u = v₃
      · exact ⟨v₂, Finset.mem_coe.mpr (Finset.mem_insert_self v₂ _), huv₃ ▸ hv₂₃.symm⟩
      · let w : {x : {v : V // v ≠ v₁} // x ≠ ⟨v₂, hv₁₂.ne'⟩} :=
          ⟨⟨u, huv₁⟩, fun h ↦ hu.1 (congrArg Subtype.val h)⟩
        have hw_ne : w ≠ v₃'' := fun h ↦ huv₃ (congrArg (fun z ↦ z.1.1) h)
        have hw_notS : w ∉ S₂ := fun h ↦ hu.2 ⟨w, h, rfl⟩
        by_cases hwD₂ : w ∈ D₂
        · have hpw_mem : p w ∈ S₂ :=
            Finset.mem_image_of_mem p (Finset.mem_erase.mpr ⟨hw_ne, hwD₂⟩)
          exact ⟨ι₂ (p w), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨p w, hpw_mem, rfl⟩)), (hT₂.adj_treeParent hw_ne).symm⟩
        · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (h1nbr₂ w hwD₂)
          have hx_mem : x ∈ D₂.filter (fun y ↦ T₂.Adj w y) := hx_eq ▸ Finset.mem_singleton_self x
          rw [Finset.mem_filter] at hx_mem
          rcases (hT₂.adj_iff_isChild_or_isChild (o := v₃'')).mp hx_mem.2 with hwx_c | hxw_c
          · have hpx : p x = w := hT₂.isAncestor_treeParent_of_isChild hwx_c
            exact absurd (hpx ▸ Finset.mem_image_of_mem p
              (Finset.mem_erase.mpr ⟨hwx_c.ne_root, hx_mem.1⟩)) hw_notS
          · have hdegw : 2 ≤ T₂.degree w := by
              have hd := hdC₂ w hwD₂
              change T₂.degree w = 2 ∨ T₂.degree w = 3 at hd
              omega
            obtain ⟨c, hc_nbr, hcx⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := ({x} : Finset _)) (t := T₂.neighborFinset w)
              (by rw [Finset.card_singleton, T₂.card_neighborFinset_eq_degree]; omega)
            rw [Finset.mem_singleton] at hcx
            rw [mem_neighborFinset] at hc_nbr
            have hwc_c : hT₂.IsChild v₃'' w c :=
              ((hT₂.adj_iff_isChild_or_isChild (o := v₃'')).mp hc_nbr).resolve_right
                fun hcw ↦ hcx (hcw.unique_parent hxw_c)
            have hc_notD₂ : c ∉ D₂ := fun hcD ↦ hcx <| Finset.mem_singleton.mp <|
              hx_eq ▸ Finset.mem_filter.mpr ⟨hcD, hc_nbr⟩
            obtain ⟨xc, hxcD, hcxc_adj⟩ := hD₂_dom c (Finset.mem_coe.not.mpr hc_notD₂)
            have hxcD' : xc ∈ D₂ := Finset.mem_coe.mp hxcD
            have hxc_ne_w : xc ≠ w := fun h ↦ hwD₂ (h ▸ hxcD')
            have hcxc_c : hT₂.IsChild v₃'' c xc :=
              ((hT₂.adj_iff_isChild_or_isChild (o := v₃'')).mp hcxc_adj).resolve_right
                fun h ↦ hxc_ne_w (h.unique_parent hwc_c)
            have hc_memS : c ∈ S₂ := hT₂.isAncestor_treeParent_of_isChild hcxc_c ▸
              Finset.mem_image_of_mem p (Finset.mem_erase.mpr ⟨hcxc_c.ne_root, hxcD'⟩)
            exact ⟨ι₂ c, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨c, hc_memS, rfl⟩)), hc_nbr⟩
  have hle := G.dominationNumber_le_of_isDominatingSet hD'_dom
  omega

/-- Inductive structural theorem for equality in $3 \gamma(G) = n + |L(G)|$ with $\Delta(G) \le 3$:
every finite tree $G$ of order $n$ and domination number $\gamma$ satisfying $n + 2 \le 3 \gamma$,
$\forall v, \deg_G(v) \le 3$, and $3 \gamma = n + |L(G)|$ belongs to `InTreeFamilyF2Literal G n γ`.
-/
theorem inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hn2 : n + 2 ≤ 3 * γ) (hdeg : ∀ v : V, G.degree v ≤ 3)
    (heq : 3 * γ = n + G.leaves.card) :
    InTreeFamilyF2Literal G n γ := by
  suffices hmain : ∀ m : ℕ, ∀ {W : Type _} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
      {g : ℕ}, Fintype.card W = m → H.IsTree → H.dominationNumber = g →
      m + 2 ≤ 3 * g → (∀ v : W, H.degree v ≤ 3) → 3 * g = m + H.leaves.card →
      HasF2DomSet H g from
    inTreeFamilyF2Literal_of_hasF2DomSet hT hn hdom hn2 heq
      (hmain n hn hT hdom hn2 hdeg heq)
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro W _ H _ g hm hHT hHdom hm2 hHdeg hHeq
  classical
  have hm_ge2 : 2 ≤ m := two_le_card_of_isTree_three_mul_eq hHT hm hHeq
  have h2g : 2 * g ≤ m := by
    have := hHT.two_mul_dominationNumber_le_card (hm ▸ hm_ge2); omega
  have hg_ge2 : 2 ≤ g := by omega
  have hm_ge4 : 4 ≤ m := by omega
  obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hv₁₃, hdeg₁, hdeg₃_ge2, hleaf₂⟩ :=
    hHT.exists_end_of_longestPath (hHdom ▸ hg_ge2)
  have hdeg₂_ge2 : 2 ≤ H.degree v₂ := by
    rw [← H.card_neighborFinset_eq_degree]
    refine (Finset.card_pair hv₁₃).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hv₁₂.symm
    · rw [Finset.mem_singleton.mp hz]; exact hv₂₃
  have hdeg₂ : H.degree v₂ = 2 := by
    by_contra hne2
    have hsub_lt : ({v₁, v₃} : Finset W).card < (H.neighborFinset v₂).card := by
      rw [Finset.card_pair hv₁₃, H.card_neighborFinset_eq_degree]; omega
    obtain ⟨v₁', hv₁'_nbr, hv₁'_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
    rw [mem_neighborFinset] at hv₁'_nbr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁'_not
    have hdeg₁' : H.degree v₁' = 1 := hleaf₂ v₁' hv₁'_nbr hv₁'_not.2
    have hpair_sub : ({v₁, v₁'} : Finset W) ⊆ H.neighborFinset v₂ ∩ H.leaves := fun z hz ↦ by
      rw [Finset.mem_inter, mem_neighborFinset, mem_leaves_iff]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨hv₁₂.symm, hdeg₁⟩
      · rw [Finset.mem_singleton.mp hz]; exact ⟨hv₁'_nbr, hdeg₁'⟩
    have hlt3 := hHT.three_mul_dominationNumber_lt_of_exists_two_leaf_neighbors
      ⟨v₂, (Finset.card_pair (Ne.symm hv₁'_not.1)).symm.trans_le (Finset.card_le_card hpair_sub)⟩
    omega
  let H₁ := H.deleteVertex v₁
  have hT₁ : H₁.IsTree := hHT.isTree_deleteVertex_of_degree_eq_one hdeg₁
  have hcard₁ := card_subtype_ne_add_one' v₁
  let v₂' : {v : W // v ≠ v₁} := ⟨v₂, hv₁₂.ne'⟩
  let v₃' : {v : W // v ≠ v₁} := ⟨v₃, hv₁₃.symm⟩
  have hdeg₁_v₂ : H₁.degree v₂' = 1 := by rw [H.degree_deleteVertex_of_adj hv₁₂, hdeg₂]
  have hdeg₁_other : ∀ (w : W) (hw : w ≠ v₁), w ≠ v₂ → H₁.degree ⟨w, hw⟩ = H.degree w :=
    fun w hw hwu ↦ (H.degree_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂).2 w hw hwu
  have hdeg₁_v₃ : H₁.degree v₃' = H.degree v₃ := hdeg₁_other v₃ hv₁₃.symm hv₂₃.ne'
  have hleaves₁ : H₁.leaves.card = H.leaves.card := by
    simpa [hdeg₂] using H.card_leaves_deleteVertex_of_degree_eq_one hdeg₁ hv₁₂ hdeg₂_ge2
  let H₂ := H₁.deleteVertex v₂'
  have hT₂ : H₂.IsTree := hT₁.isTree_deleteVertex_of_degree_eq_one hdeg₁_v₂
  have hcard₂ := card_subtype_ne_add_one' v₂'
  have hv₂'₃' : H₁.Adj v₂' v₃' := hv₂₃
  let v₃'' : {x : {v : W // v ≠ v₁} // x ≠ v₂'} := ⟨v₃', hv₂'₃'.ne'⟩
  let ι₂ : {x : {v : W // v ≠ v₁} // x ≠ v₂'} ↪ W :=
    ⟨fun x ↦ x.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  have hdeg₂_v₃ : H₂.degree v₃'' = H.degree v₃ - 1 := by
    rw [H₁.degree_deleteVertex_of_adj hv₂'₃', hdeg₁_v₃]
  have hdeg₂_other : ∀ x : {x : {v : W // v ≠ v₁} // x ≠ v₂'}, x ≠ v₃'' →
      H₂.degree x = H.degree (ι₂ x) := fun x hx ↦ by
    have h1 := (H₁.degree_deleteVertex_of_degree_eq_one hdeg₁_v₂ hv₂'₃').2 x.1 x.2
      (fun h ↦ hx (Subtype.ext h))
    exact h1.trans (hdeg₁_other x.1.1 x.1.2 (fun h ↦ x.2 (Subtype.ext h)))
  have hdeg₃_le3 : H.degree v₃ ≤ 3 := hHdeg v₃
  by_cases hdeg₃_eq2 : H.degree v₃ = 2
  · have hdeg₂_v₃_eq1 : H₂.degree v₃'' = 1 := by rw [hdeg₂_v₃, hdeg₃_eq2]
    have hleaves₂ : H₂.leaves.card = H.leaves.card := by
      have heq2 : H₁.degree v₃' = 2 := by rw [hdeg₁_v₃, hdeg₃_eq2]
      have hupd := H₁.card_leaves_deleteVertex_of_degree_eq_one hdeg₁_v₂ hv₂'₃'
        (by rw [hdeg₁_v₃]; omega)
      simp only [heq2, ↓reduceIte] at hupd; rw [hupd, hleaves₁]
    obtain ⟨v₄'', hv₃₄, huniq₄⟩ :=
      (H₂.degree_eq_one_iff_existsUnique_adj (v := v₃'')).mp hdeg₂_v₃_eq1
    by_cases hm4 : m = 4
    · have hg2 : g = 2 := by omega
      let v₄ : W := ι₂ v₄''
      have hv₁₄ : v₁ ≠ v₄ := v₄''.1.2.symm
      have hcardH₂ : Fintype.card {x : {v : W // v ≠ v₁} // x ≠ v₂'} = 2 := by omega
      have hdeg₂_v₄ : H₂.degree v₄'' = 1 := by
        have hsum2 := H₂.sum_degrees_eq_twice_card_edges
        have hedge2 := hT₂.card_edgeFinset
        have huniv2 : (Finset.univ : Finset {x : {v : W // v ≠ v₁} // x ≠ v₂'}) = {v₃'', v₄''} :=
          (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hcardH₂, Finset.card_pair hv₃₄.ne])).symm
        rw [huniv2, Finset.sum_pair hv₃₄.ne, hdeg₂_v₃_eq1] at hsum2
        omega
      have hdeg_v₄ : H.degree v₄ = 1 := (hdeg₂_other v₄'' hv₃₄.ne').symm.trans hdeg₂_v₄
      have hunivW : (Finset.univ : Finset W) = {v₁, v₂, v₃, v₄} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_univ, hm, hm4]
        have h1 : v₁ ∉ ({v₂, v₃, v₄} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hv₁₂.ne, hv₁₃, hv₁₄⟩
        have h2 : v₂ ∉ ({v₃, v₄} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hv₂₃.ne, fun h ↦ v₄''.2 (Subtype.ext h.symm)⟩
        have h3 : v₃ ≠ v₄ := fun h ↦ hv₃₄.ne (Subtype.ext (Subtype.ext h))
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
      refine ⟨{v₁, v₄}, ?_, by rw [Finset.card_pair hv₁₄, hg2], ?_, ?_⟩
      · intro u hu
        have hu_univ : u ∈ ({v₁, v₂, v₃, v₄} : Finset W) := hunivW ▸ Finset.mem_univ u
        rw [Finset.mem_coe] at hu
        rcases Finset.mem_insert.mp hu_univ with huv₁ | hu2
        · rw [huv₁] at hu; exact absurd (Finset.mem_insert_self v₁ _) hu
        · rcases Finset.mem_insert.mp hu2 with huv₂ | hu3
          · exact ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self v₁ _), huv₂ ▸ hv₁₂.symm⟩
          · rcases Finset.mem_insert.mp hu3 with huv₃ | hu4
            · exact ⟨v₄, Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), huv₃ ▸ hv₃₄⟩
            · rw [Finset.mem_singleton.mp hu4] at hu
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu
      · intro u hu
        rcases Finset.mem_insert.mp hu with huv₁ | hu4
        · exact Or.inl (huv₁ ▸ hdeg₁)
        · rw [Finset.mem_singleton.mp hu4]; exact Or.inl hdeg_v₄
      · intro u hu
        have hu_univ : u ∈ ({v₁, v₂, v₃, v₄} : Finset W) := hunivW ▸ Finset.mem_univ u
        rcases Finset.mem_insert.mp hu_univ with huv₁ | hu2
        · rw [huv₁] at hu; exact absurd (Finset.mem_insert_self v₁ _) hu
        · rcases Finset.mem_insert.mp hu2 with huv₂ | hu3
          · exact Or.inl (huv₂ ▸ hdeg₂)
          · rcases Finset.mem_insert.mp hu3 with huv₃ | hu4
            · exact Or.inl (huv₃ ▸ hdeg₃_eq2)
            · rw [Finset.mem_singleton.mp hu4] at hu
              exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu
    · have hm_ge5 : 5 ≤ m := by omega
      let H₃ := H₂.deleteVertex v₃''
      have hT₃ : H₃.IsTree := hT₂.isTree_deleteVertex_of_degree_eq_one hdeg₂_v₃_eq1
      have hcard₃ := card_subtype_ne_add_one' v₃''
      let ι₃ : {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''} ↪ W :=
        ⟨fun y ↦ y.1.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))⟩
      have hdom_le3 : H.dominationNumber ≤ H₃.dominationNumber + 1 :=
        dominationNumber_le_add_one_of_emb_cover v₂ ι₃ (fun _ _ h ↦ h) fun x hx ↦ by
          by_cases hxv₁ : x = v₁
          · exact Or.inr (hxv₁ ▸ hv₁₂)
          · by_cases hxv₃ : x = v₃
            · exact Or.inr (hxv₃ ▸ hv₂₃.symm)
            · exact Or.inl ⟨⟨⟨⟨x, hxv₁⟩, fun h ↦ hx (congrArg Subtype.val h)⟩,
                fun h ↦ hxv₃ (congrArg (fun z ↦ z.1.1) h)⟩, rfl⟩
      have hv₄_ge2 : 2 ≤ H₂.degree v₄'' := by
        obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({v₃'', v₄''} : Finset _)) (t := Finset.univ)
          (by rw [Finset.card_pair hv₃₄.ne, Finset.card_univ]; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        let q := hT₂.uniquePath v₄'' z
        have hq_ne : ¬q.Nil := Walk.not_nil_of_ne (Ne.symm hz.2)
        have hsnd_ne : q.snd ≠ v₃'' := fun heq ↦ by
          have ht_ne : ¬q.tail.Nil := by
            rw [Walk.not_nil_iff_lt_length]
            have hlen := q.length_tail_add_one hq_ne
            by_contra h0
            have h1 : q.length = 1 := by omega
            exact hz.1 ((by simpa [h1] using q.getVert_length.symm : z = q.snd).trans heq)
          have hadj_t : H₂.Adj v₃'' q.tail.snd := heq ▸ q.tail.adj_snd ht_ne
          have htsnd_eq : q.tail.snd = v₄'' := huniq₄ q.tail.snd hadj_t
          have hq_cons : (Walk.cons (q.adj_snd hq_ne) q.tail).IsPath := by
            rw [Walk.cons_tail_eq q hq_ne]; exact hT₂.uniquePath_isPath v₄'' z
          have hmem_t : q.tail.snd ∈ q.tail.support := q.tail.getVert_mem_support 1
          rw [htsnd_eq] at hmem_t
          exact ((Walk.cons_isPath_iff _ _).mp hq_cons).2 hmem_t
        rw [← H₂.card_neighborFinset_eq_degree]
        refine (Finset.card_pair hsnd_ne.symm).symm.trans_le (Finset.card_le_card fun u hu ↦ ?_)
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv₃₄.symm
        · rw [Finset.mem_singleton.mp hu]; exact q.adj_snd hq_ne
      have hleaves_upd : H₃.leaves.card =
          if H₂.degree v₄'' = 2 then H₂.leaves.card else H₂.leaves.card - 1 :=
        H₂.card_leaves_deleteVertex_of_degree_eq_one hdeg₂_v₃_eq1 hv₃₄ hv₄_ge2
      have hcardH₃ : Fintype.card {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''} = m - 3 :=
        by omega
      have h3le_H₃ := hT₃.three_mul_dominationNumber_le_card_add_card_leaves (by omega)
      have hleaves_pos : 2 ≤ H.leaves.card := hHT.two_le_card_leaves (hm ▸ hm_ge2)
      have hv₄_deg2 : H₂.degree v₄'' = 2 := by
        by_contra hne2
        simp only [hne2, ↓reduceIte, hleaves₂] at hleaves_upd
        omega
      have hleaves₃_eq : H₃.leaves.card = H.leaves.card := by
        simp only [hv₄_deg2, ↓reduceIte] at hleaves_upd
        exact hleaves_upd.trans hleaves₂
      have hdom₃_eq : H₃.dominationNumber = g - 1 := by omega
      let v₄''' : {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''} := ⟨v₄'', hv₃₄.ne'⟩
      have hdeg₃_v₄ : H₃.degree v₄''' = 1 := by
        rw [H₂.degree_deleteVertex_of_adj hv₃₄, hv₄_deg2]
      have hdeg₃_other : ∀ y : {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''},
          y ≠ v₄''' → H₃.degree y = H.degree (ι₃ y) := fun y hy ↦ by
        have h1 := (H₂.degree_deleteVertex_of_degree_eq_one hdeg₂_v₃_eq1 hv₃₄).2 y.1 y.2
          (fun h ↦ hy (Subtype.ext h))
        exact h1.trans (hdeg₂_other y.1 y.2)
      have hdeg₃_all : ∀ y, H₃.degree y ≤ 3 := fun y ↦ by
        by_cases hy : y = v₄'''
        · rw [hy, hdeg₃_v₄]; omega
        · rw [hdeg₃_other y hy]; exact hHdeg (ι₃ y)
      obtain ⟨D₃, hD₃_dom, hD₃_card, hdD₃, hdC₃⟩ :=
        ih (m - 3) (by omega) hcardH₃ hT₃ hdom₃_eq (by omega) hdeg₃_all (by omega)
      have hv₄_in : v₄''' ∈ D₃ := by
        by_contra hnot
        have := hdC₃ v₄''' hnot
        omega
      let D : Finset W := insert v₁ (D₃.map ι₃)
      have hv₁_not : v₁ ∉ D₃.map ι₃ := by
        simp only [Finset.mem_map, ι₃, not_exists, not_and]
        intro y _; exact y.1.1.2
      refine ⟨D, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, not_or] at hu
        by_cases huv₂ : u = v₂
        · exact ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self v₁ _), huv₂ ▸ hv₁₂.symm⟩
        · by_cases huv₃ : u = v₃
          · exact ⟨ι₃ v₄''', Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨v₄''', hv₄_in, rfl⟩)), huv₃ ▸ hv₃₄⟩
          · let y : {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''} :=
              ⟨⟨⟨u, hu.1⟩, fun h ↦ huv₂ (congrArg Subtype.val h)⟩,
                fun h ↦ huv₃ (congrArg (fun z ↦ z.1.1) h)⟩
            obtain ⟨z, hzD₃, hyz⟩ := hD₃_dom y (Finset.mem_coe.not.mpr fun h ↦ hu.2 ⟨y, h, rfl⟩)
            exact ⟨ι₃ z, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨z, Finset.mem_coe.mp hzD₃, rfl⟩)), hyz⟩
      · rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_map, hD₃_card]; omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with huv₁ | hu_map
        · exact Or.inl (huv₁ ▸ hdeg₁)
        · obtain ⟨y, hyD₃, rfl⟩ := Finset.mem_map.mp hu_map
          by_cases hy4 : y = v₄'''
          · subst hy4
            exact Or.inr ((hdeg₂_other v₄'' hv₃₄.ne').symm.trans hv₄_deg2)
          · rw [← hdeg₃_other y hy4]; exact hdD₃ y hyD₃
      · intro u hu
        rw [Finset.mem_insert, Finset.mem_map, not_or] at hu
        by_cases huv₂ : u = v₂
        · exact Or.inl (huv₂ ▸ hdeg₂)
        · by_cases huv₃ : u = v₃
          · exact Or.inl (huv₃ ▸ hdeg₃_eq2)
          · let y : {y : {x : {v : W // v ≠ v₁} // x ≠ v₂'} // y ≠ v₃''} :=
              ⟨⟨⟨u, hu.1⟩, fun h ↦ huv₂ (congrArg Subtype.val h)⟩,
                fun h ↦ huv₃ (congrArg (fun z ↦ z.1.1) h)⟩
            have hy_not : y ∉ D₃ := fun h ↦ hu.2 ⟨y, h, rfl⟩
            have hy_ne4 : y ≠ v₄''' := fun h ↦ hy_not (h ▸ hv₄_in)
            change H.degree (ι₃ y) = 2 ∨ H.degree (ι₃ y) = 3
            rw [← hdeg₃_other y hy_ne4]
            exact hdC₃ y hy_not
  · have hdeg₃_eq3 : H.degree v₃ = 3 := by omega
    have hdeg₂_v₃_eq2 : H₂.degree v₃'' = 2 := by rw [hdeg₂_v₃, hdeg₃_eq3]
    have hleaves₂ : H₂.leaves.card = H.leaves.card - 1 := by
      have hne2 : H₁.degree v₃' ≠ 2 := by rw [hdeg₁_v₃, hdeg₃_eq3]; decide
      have hupd := H₁.card_leaves_deleteVertex_of_degree_eq_one hdeg₁_v₂ hv₂'₃'
        (by rw [hdeg₁_v₃]; omega)
      simp only [hne2, ↓reduceIte] at hupd; rw [hupd, hleaves₁]
    have hcardH₂ : Fintype.card {x : {v : W // v ≠ v₁} // x ≠ v₂'} = m - 2 := by omega
    have hdom_le2 : H.dominationNumber ≤ H₂.dominationNumber + 1 :=
      dominationNumber_le_add_one_of_emb_cover v₂ ι₂ (fun _ _ h ↦ h) fun x hx ↦ by
        by_cases hxv₁ : x = v₁
        · exact Or.inr (hxv₁ ▸ hv₁₂)
        · exact Or.inl ⟨⟨⟨x, hxv₁⟩, fun h ↦ hx (congrArg Subtype.val h)⟩, rfl⟩
    have h3le_H₂ := hT₂.three_mul_dominationNumber_le_card_add_card_leaves (by omega)
    have hleaves_H₂_ge2 : 2 ≤ H₂.leaves.card := hT₂.two_le_card_leaves (by omega)
    have hleaves_H_ge2 : 2 ≤ H.leaves.card := hHT.two_le_card_leaves (hm ▸ hm_ge2)
    have hdom₂_eq : H₂.dominationNumber = g - 1 := by omega
    have hdeg₂_all : ∀ x, H₂.degree x ≤ 3 := fun x ↦ by
      by_cases hx : x = v₃''
      · rw [hx, hdeg₂_v₃_eq2]; omega
      · rw [hdeg₂_other x hx]; exact hHdeg (ι₂ x)
    obtain ⟨D₂, hD₂_dom, hD₂_card, hdD₂, hdC₂⟩ :=
      ih (m - 2) (by omega) hcardH₂ hT₂ hdom₂_eq (by omega) hdeg₂_all (by omega)
    have h2g₂ : 2 * (g - 1) ≤ m - 2 := by
      have := hT₂.two_mul_dominationNumber_le_card (by omega); omega
    obtain ⟨_, _, h1nbr₂⟩ := unique_dom_neighbor_of_hasF2DomSet_data
      hcardH₂ (by omega) h2g₂ (by omega) hD₂_dom hD₂_card hdD₂ hdC₂
    have hv₃_not : v₃'' ∉ D₂ :=
      parent_shift_not_mem hv₁₂ hv₂₃ hv₁₃ hHdom hg_ge2 hT₂ hD₂_dom hD₂_card hdC₂ h1nbr₂
    let D : Finset W := insert v₁ (D₂.map ι₂)
    have hv₁_not : v₁ ∉ D₂.map ι₂ := by
      simp only [Finset.mem_map, ι₂, not_exists, not_and]
      intro x _; exact x.1.2
    refine ⟨D, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, not_or] at hu
      by_cases huv₂ : u = v₂
      · exact ⟨v₁, Finset.mem_coe.mpr (Finset.mem_insert_self v₁ _), huv₂ ▸ hv₁₂.symm⟩
      · let x : {x : {v : W // v ≠ v₁} // x ≠ v₂'} :=
          ⟨⟨u, hu.1⟩, fun h ↦ huv₂ (congrArg Subtype.val h)⟩
        obtain ⟨z, hzD₂, hxz⟩ := hD₂_dom x (Finset.mem_coe.not.mpr fun h ↦ hu.2 ⟨x, h, rfl⟩)
        exact ⟨ι₂ z, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨z, Finset.mem_coe.mp hzD₂, rfl⟩)), hxz⟩
    · rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_map, hD₂_card]; omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with huv₁ | hu_map
      · exact Or.inl (huv₁ ▸ hdeg₁)
      · obtain ⟨x, hxD₂, rfl⟩ := Finset.mem_map.mp hu_map
        have hx_ne : x ≠ v₃'' := fun h ↦ hv₃_not (h ▸ hxD₂)
        rw [← hdeg₂_other x hx_ne]; exact hdD₂ x hxD₂
    · intro u hu
      rw [Finset.mem_insert, Finset.mem_map, not_or] at hu
      by_cases huv₂ : u = v₂
      · exact Or.inl (huv₂ ▸ hdeg₂)
      · by_cases huv₃ : u = v₃
        · exact Or.inr (huv₃ ▸ hdeg₃_eq3)
        · let x : {x : {v : W // v ≠ v₁} // x ≠ v₂'} :=
            ⟨⟨u, hu.1⟩, fun h ↦ huv₂ (congrArg Subtype.val h)⟩
          have hx_not : x ∉ D₂ := fun h ↦ hu.2 ⟨x, h, rfl⟩
          have hx_ne : x ≠ v₃'' := fun h ↦ huv₃ (congrArg (fun z ↦ z.1.1) h)
          change H.degree (ι₂ x) = 2 ∨ H.degree (ι₂ x) = 3
          rw [← hdeg₂_other x hx_ne]
          exact hdC₂ x hx_not

private lemma degree_le_three_and_three_mul_eq_of_inTreeFamilyF2Literal
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (h : InTreeFamilyF2Literal G n γ) :
    (∀ v : V, G.degree v ≤ 3) ∧ 3 * γ = n + G.leaves.card := by
  classical
  rw [inTreeFamilyF2Literal_iff] at h
  rcases h with ⟨_, _, _, hn2, _, _, D, _, _, hcases⟩
  rcases hcases with ⟨hdD, _, _, hdC, _, hcC1⟩ | ⟨hdD, _, hc1, hdC, _, _, _⟩
  · refine ⟨fun v ↦ ?_, ?_⟩
    · by_cases hv : v ∈ D
      · rcases hdD v hv with h | h <;> omega
      · rcases hdC v hv with h | h <;> omega
    · have hD1 : (D.filter fun v ↦ G.degree v = 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv; have := hdD v hv; omega
      rw [hD1, Nat.sub_zero, ← leaves_def] at hcC1
      omega
  · refine ⟨fun v ↦ ?_, ?_⟩
    · by_cases hv : v ∈ D
      · rcases hdD v hv with h | h <;> omega
      · rcases hdC v hv with h | h <;> omega
    · have hleaves_eq : G.leaves = D.filter (fun v ↦ G.degree v = 1) := by
        ext v; simp only [mem_leaves_iff, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨by_contra fun hv ↦ by have := hdC v hv; omega, h⟩, fun h ↦ h.2⟩
      rw [hleaves_eq, hc1]
      omega

/-- Exact degree-and-leaf characterization of `InTreeFamilyF2Literal`: a graph $G$ belongs to
`InTreeFamilyF2Literal G n γ` if and only if $G$ is an $n$-vertex tree of domination number $\gamma$
satisfying $n + 2 \le 3 \gamma$, $\Delta(G) \le 3$, and $3 \gamma = n + |L(G)|$. -/
theorem inTreeFamilyF2Literal_iff_three_mul_dominationNumber_eq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n γ : ℕ) :
    InTreeFamilyF2Literal G n γ ↔
      G.IsTree ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧
        n + 2 ≤ 3 * γ ∧ (∀ v : V, G.degree v ≤ 3) ∧ 3 * γ = n + G.leaves.card := by
  constructor
  · intro h
    obtain ⟨hdeg, heq⟩ := degree_le_three_and_three_mul_eq_of_inTreeFamilyF2Literal h
    rw [inTreeFamilyF2Literal_iff] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hdeg, heq⟩
  · rintro ⟨hT, hn, hdom, hn2, hdeg, heq⟩
    exact inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq hT hn hdom hn2 hdeg heq

/-! ### 3. Branch Specializations of `InTreeFamilyF2` -/

/-- At $\gamma = (n + 2) / 3$ with $n \ge 2$ and $|V| = n$, membership in `InTreeFamilyF2 G n γ`
is equivalent to graph isomorphism with `pathGraph n`. -/
theorem inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n) (hγ : γ = (n + 2) / 3) :
    InTreeFamilyF2 G n γ ↔ Nonempty (G ≃g pathGraph n) := by
  rw [inTreeFamilyF2_iff]
  constructor
  · rintro (⟨_, _, _, hiso⟩ | hlit)
    · exact hiso
    · obtain ⟨hT, _, _, hn_add2, _, heq⟩ :=
        (inTreeFamilyF2Literal_iff_three_mul_dominationNumber_eq G n γ).mp hlit
      exact nonempty_iso_pathGraph_of_leaves_eq_two hT hn hn2 (by omega)
  · exact fun hiso ↦ Or.inl ⟨hn2, hn, hγ, hiso⟩

/-- In the strict large-domination regime $n + 3 \le 3 \gamma$, `InTreeFamilyF2 G n γ` coincides
with `InTreeFamilyF2Literal G n γ`. -/
theorem inTreeFamilyF2_iff_literal_of_three_add_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n γ : ℕ} (hn3 : n + 3 ≤ 3 * γ) :
    InTreeFamilyF2 G n γ ↔ InTreeFamilyF2Literal G n γ := by
  rw [inTreeFamilyF2_iff]
  exact ⟨fun h ↦ h.resolve_left fun ⟨_, _, hceil, _⟩ ↦ by omega, Or.inr⟩

end Papers.arxiv_2103_15288
