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

public import Papers.arxiv_2112_07524.WeakTopMinor

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Hereditary Invariants Under `≤_wtp` and Figure 3 Non-Closure Counterexamples

This module establishes:

1. **Hereditary invariants under `WeakTopMinor` (`≤_wtp`)** used throughout Sections 3–5:
   treewidth (`WeakTopMinor.treewidth_le`), high-degree vertex counts (`count_edeg_ge_le`,
   `count_vdeg_ge_le` for `d ≥ 3`), high-multiplicity edges (`exists_edgeMultiplicity_ge` for
   `d ≥ 3`), absence of adjacent `edeg ≥ 3` vertices (`no_adj_edeg_ge_three`), and the
   star-domination property (`hasApexMaxEdegTwo`).
2. **Figure 3 non-closure counterexamples** (`fig3G1`, `fig3G2`, `fig3G3`, `fig3G4`):
   `etw(G₁) = 3 < 4 = etw(G₂)` with `IsImmersion G₂ G₁`, and `etw(G₃) = 6 < 8 = etw(G₄)` with
   `IsTopMinor G₄ G₃`, showing that `etw` is closed under neither immersions nor topological
   minors.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Hereditary Invariants Under Weak Topological Minors -/

section HereditaryInvariants

/-- Treewidth never increases under `WeakTopMinor`. -/
theorem WeakTopMinor.treewidth_le {H G : FinMultigraph} (h : WeakTopMinor H G) :
    H.graph.toSimpleGraph.treewidth ≤ G.graph.toSimpleGraph.treewidth := by
  have hstep_tw : ∀ {A B : FinMultigraph}, WeakContractStep A B →
      B.graph.toSimpleGraph.treewidth ≤ A.graph.toSimpleGraph.treewidth := by
    intro A B hstep
    rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoB⟩⟩
    rw [iso_treewidth_eq isoB]
    let q : Fin A.n → Quotient (A.graph.contractSetoid e₀) := Quotient.mk _
    have hmin : IsMinor (A.graph.contractEdge e₀).toSimpleGraph A.graph.toSimpleGraph := by
      refine (isMinor_iff _ _).mpr ⟨fun c ↦ {v : Fin A.n | q v = c},
        (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro c; obtain ⟨v, rfl⟩ := Quotient.exists_rep c; exact ⟨v, rfl⟩
      · intro c
        obtain ⟨v, rfl⟩ := Quotient.exists_rep c
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, rfl⟩, fun ⟨u, hu⟩ ↦ ?_⟩
        have hrel := (Multigraph.contractQuotient_mk_eq_iff A.graph e₀).mp hu
        rw [hlink.ends_eq] at hrel
        rcases hrel with rfl | hpair
        · exact Reachable.refl _
        · have hadj : A.graph.toSimpleGraph.Adj v u := by
            rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(A.loopless.ne_of_isLink hlink).symm, e₀, by rw [hlink.ends_eq, Sym2.eq_swap]⟩
            · exact ⟨A.loopless.ne_of_isLink hlink, e₀, hlink.ends_eq⟩
          exact (show (A.graph.toSimpleGraph.induce _).Adj ⟨v, rfl⟩ ⟨u, hu⟩ from hadj).reachable
      · intro c₁ c₂ hne
        exact Set.disjoint_left.mpr fun v hv1 hv2 ↦ hne (hv1.symm.trans hv2)
      · intro c₁ c₂ hadj
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hadj
        rcases hadj with ⟨hne, ⟨e, _⟩, he⟩
        rcases A.graph.exists_isLink e with ⟨a, b, hab⟩
        rw [Multigraph.contractEdge_ends, hab.ends_eq] at he
        change s(q a, q b) = s(c₁, c₂) at he
        have hab_adj : A.graph.toSimpleGraph.Adj a b :=
          (Multigraph.toSimpleGraph_adj _).mpr ((A.graph.adj_iff).mpr
            ⟨A.loopless.ne_of_isLink hab, e, hab.ends_eq⟩)
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, rfl, b, rfl, hab_adj⟩
        · exact ⟨b, rfl, a, rfl, hab_adj.symm⟩
    exact hmin.treewidth_le
  have hstar_tw : ∀ {A B : FinMultigraph}, WeakContractStar A B →
      B.graph.toSimpleGraph.treewidth ≤ A.graph.toSimpleGraph.treewidth := by
    intro A B hs
    induction hs with
    | of_iso e => exact le_of_eq (iso_treewidth_eq e)
    | step hstep _ ih => exact ih.trans (hstep_tw hstep)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  exact (hstar_tw hs).trans hsub.treewidth_le

/-- Exact vertex-degree and edge-degree preservation on non-contracted vertices during a
`WeakContractStep`. -/
lemma contractEdge_deg22_degrees {G : FinMultigraph} {e₀ : Fin G.m} {x y : Fin G.n}
    (hlink : G.graph.IsLink e₀ x y)
    (hvx : vdeg G.graph x = 2) (hex : edeg G.graph x = 2)
    (hvy : vdeg G.graph y = 2) (hey : edeg G.graph y = 2) :
    let q : Fin G.n → Quotient (G.graph.contractSetoid e₀) := Quotient.mk _
    edeg (G.graph.contractEdge e₀) (q x) = 2 ∧
    vdeg (G.graph.contractEdge e₀) (q x) ≤ 2 ∧
    (∀ u : Fin G.n, u ≠ x → u ≠ y → edeg (G.graph.contractEdge e₀) (q u) = edeg G.graph u) ∧
    (∀ u : Fin G.n, u ≠ x → u ≠ y → vdeg (G.graph.contractEdge e₀) (q u) ≤ vdeg G.graph u) := by
  classical
  obtain ⟨e_x, e_y, w, z, hex_ne, hey_ne, hexy_ne, hxy, hwx, hwy, hzx, hzy,
    hlink_x, hlink_y, hinc_x, hinc_y⟩ := contractEdge_deg22_info hlink hvx hex hvy hey
  intro q
  have hqx_eq : q x = q y :=
    (Multigraph.contractQuotient_mk_eq_iff G.graph e₀).mpr (Or.inr hlink.ends_eq)
  have hinc_qx : ∀ e : {e : Fin G.m // e ≠ e₀},
      (G.graph.contractEdge e₀).Inc e (q x) ↔ e.1 = e_x ∨ e.1 = e_y := by
    intro ⟨e, he⟩
    rw [Multigraph.inc_iff, Multigraph.contractEdge_ends, Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hqa⟩
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hqa
      rcases hqa with rfl | hpair
      · exact (hinc_x e ((G.graph.inc_iff).mpr ha)).elim (fun h ↦ (he h).elim) Or.inl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hinc_x e ((G.graph.inc_iff).mpr ha)).elim (fun h ↦ (he h).elim) Or.inl
        · exact (hinc_y e ((G.graph.inc_iff).mpr ha)).elim (fun h ↦ (he h).elim) Or.inr
    · rintro (rfl | rfl)
      · exact ⟨x, hlink_x.left_mem, rfl⟩
      · exact ⟨y, hlink_y.left_mem, hqx_eq.symm⟩
  have hedeg_qx : edeg (G.graph.contractEdge e₀) (q x) = 2 := by
    rw [edeg_eq]
    have hset : {e : {e : Fin G.m // e ≠ e₀} | (G.graph.contractEdge e₀).Inc e (q x)} =
        {⟨e_x, hex_ne⟩, ⟨e_y, hey_ne⟩} := by
      ext ⟨e, he⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
      exact hinc_qx ⟨e, he⟩
    rw [hset, Set.ncard_pair (fun h ↦ hexy_ne (congrArg Subtype.val h))]
  refine ⟨hedeg_qx, (vdeg_le_edeg _ _).trans hedeg_qx.le, fun u hux huy ↦ ?_, fun u hux huy ↦ ?_⟩
  · rw [edeg_eq, edeg_eq]
    have he0_not : ¬ G.graph.Inc e₀ u := by
      rw [Multigraph.inc_iff, hlink.ends_eq, Sym2.mem_iff]; push Not; exact ⟨hux, huy⟩
    have himg : {e : Fin G.m | G.graph.Inc e u} =
        Subtype.val '' {e : {e : Fin G.m // e ≠ e₀} | (G.graph.contractEdge e₀).Inc e (q u)} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image, Multigraph.inc_iff, Multigraph.contractEdge_ends,
        Sym2.mem_map]
      constructor
      · intro heu
        have he_ne : e ≠ e₀ := fun h ↦ he0_not ((G.graph.inc_iff).mpr (h ▸ heu))
        exact ⟨⟨e, he_ne⟩, ⟨u, heu, rfl⟩, rfl⟩
      · rintro ⟨⟨e', _⟩, ⟨a, ha, hqa⟩, rfl⟩
        rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hqa
        rcases hqa with rfl | hpair
        · exact ha
        · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact (huy rfl).elim
          · exact (hux rfl).elim
    rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  · rw [vdeg_eq, vdeg_eq]
    have hsub : (G.graph.contractEdge e₀).toSimpleGraph.neighborSet (q u) ⊆
        q '' G.graph.toSimpleGraph.neighborSet u := by
      intro c hc
      rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hc
      rcases hc with ⟨hne, ⟨e, _⟩, he⟩
      rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
      rw [Multigraph.contractEdge_ends, hab.ends_eq] at he
      change s(q a, q b) = s(q u, c) at he
      have hq_u : ∀ v : Fin G.n, q v = q u → v = u := by
        intro v hqv
        rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hqv
        rcases hqv with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact (huy rfl).elim
          · exact (hux rfl).elim
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hau : a = u := hq_u a h1
        subst hau
        exact ⟨b, (SimpleGraph.mem_neighborSet _ _ _).mpr ((Multigraph.toSimpleGraph_adj _).mpr
          ((G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hab, e, hab.ends_eq⟩)), h2⟩
      · have hbu : b = u := hq_u b h2
        subst hbu
        exact ⟨a, (SimpleGraph.mem_neighborSet _ _ _).mpr ((Multigraph.toSimpleGraph_adj _).mpr
          ((G.graph.adj_iff).mpr ⟨(G.loopless.ne_of_isLink hab).symm, e, hab.symm.ends_eq⟩)), h1⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- For `d ≥ 3`, the number of vertices of edge-degree `≥ d` never increases under `≤_wtp`. -/
theorem WeakTopMinor.count_edeg_ge_le {H G : FinMultigraph} {d : ℕ} (hd : 3 ≤ d)
    (h : WeakTopMinor H G) :
    {v : Fin H.n | d ≤ edeg H.graph v}.ncard ≤ {v : Fin G.n | d ≤ edeg G.graph v}.ncard := by
  have hstep_cnt : ∀ {A B : FinMultigraph}, WeakContractStep A B →
      {v : Fin B.n | d ≤ edeg B.graph v}.ncard ≤ {v : Fin A.n | d ≤ edeg A.graph v}.ncard := by
    intro A B hstep
    rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoB⟩⟩
    obtain ⟨hdeg_qx, hdeg_vqx, hdeg_e, hdeg_v⟩ :=
      contractEdge_deg22_degrees hlink hvx hex hvy hey
    have hB_eq : {v : Fin B.n | d ≤ edeg B.graph v}.ncard =
        {c : Quotient (A.graph.contractSetoid e₀) |
          d ≤ edeg (A.graph.contractEdge e₀) c}.ncard := by
      have himg : {v : Fin B.n | d ≤ edeg B.graph v} =
          isoB.vertexEquiv '' {c | d ≤ edeg (A.graph.contractEdge e₀) c} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv; refine ⟨isoB.vertexEquiv.symm v, ?_, isoB.vertexEquiv.apply_symm_apply v⟩
          have := iso_edeg_eq isoB (isoB.vertexEquiv.symm v)
          rw [Equiv.apply_symm_apply] at this; omega
        · rintro ⟨c, hc, rfl⟩; rw [iso_edeg_eq isoB c]; exact hc
      rw [himg, Set.ncard_image_of_injective _ isoB.vertexEquiv.injective]
    rw [hB_eq]
    let q : Fin A.n → Quotient (A.graph.contractSetoid e₀) := Quotient.mk _
    change edeg (A.graph.contractEdge e₀) (q x) = 2 at hdeg_qx
    have hsub : {c | d ≤ edeg (A.graph.contractEdge e₀) c} ⊆
        q '' {v : Fin A.n | d ≤ edeg A.graph v} := by
      intro c hc
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      have hux : u ≠ x := fun h ↦ by
        rw [h] at hc; change d ≤ edeg _ (q x) at hc; omega
      have huy : u ≠ y := fun h ↦ by
        have hqx : q y = q x := Quotient.sound ((Multigraph.contractSetoid_rel A.graph e₀).mpr
          (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
        rw [h] at hc; change d ≤ edeg _ (q y) at hc; rw [hqx] at hc; omega
      have heq : edeg (A.graph.contractEdge e₀) (q u) = edeg A.graph u := hdeg_e u hux huy
      exact ⟨u, by change d ≤ edeg A.graph u; change d ≤ edeg _ (q u) at hc; omega, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have hstar_cnt : ∀ {A B : FinMultigraph}, WeakContractStar A B →
      {v : Fin B.n | d ≤ edeg B.graph v}.ncard ≤ {v : Fin A.n | d ≤ edeg A.graph v}.ncard := by
    intro A B hs
    induction hs with
    | @of_iso A B e =>
      have himg : {v : Fin B.n | d ≤ edeg B.graph v} =
          e.vertexEquiv '' {v : Fin A.n | d ≤ edeg A.graph v} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv; refine ⟨e.vertexEquiv.symm v, ?_, e.vertexEquiv.apply_symm_apply v⟩
          have := iso_edeg_eq e (e.vertexEquiv.symm v); rw [Equiv.apply_symm_apply] at this; omega
        · rintro ⟨u, hu, rfl⟩; rw [iso_edeg_eq e u]; exact hu
      rw [himg, Set.ncard_image_of_injective _ e.vertexEquiv.injective]
    | step hstep _ ih => exact ih.trans (hstep_cnt hstep)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  refine (hstar_cnt hs).trans ?_
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, hfE⟩
  refine Set.ncard_le_ncard_of_injOn f.toVertex ?_ hfV.injOn (Set.toFinite _)
  intro v hv
  exact le_trans hv (hom_edeg_le f hfE v)

/-- For `d ≥ 3`, the number of vertices of vertex-degree `≥ d` never increases under `≤_wtp`. -/
theorem WeakTopMinor.count_vdeg_ge_le {H G : FinMultigraph} {d : ℕ} (hd : 3 ≤ d)
    (h : WeakTopMinor H G) :
    {v : Fin H.n | d ≤ vdeg H.graph v}.ncard ≤ {v : Fin G.n | d ≤ vdeg G.graph v}.ncard := by
  have hstep_cnt : ∀ {A B : FinMultigraph}, WeakContractStep A B →
      {v : Fin B.n | d ≤ vdeg B.graph v}.ncard ≤ {v : Fin A.n | d ≤ vdeg A.graph v}.ncard := by
    intro A B hstep
    rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoB⟩⟩
    obtain ⟨hdeg_qx, hdeg_vqx, hdeg_e, hdeg_v⟩ :=
      contractEdge_deg22_degrees hlink hvx hex hvy hey
    have hB_eq : {v : Fin B.n | d ≤ vdeg B.graph v}.ncard =
        {c : Quotient (A.graph.contractSetoid e₀) |
          d ≤ vdeg (A.graph.contractEdge e₀) c}.ncard := by
      have himg : {v : Fin B.n | d ≤ vdeg B.graph v} =
          isoB.vertexEquiv '' {c | d ≤ vdeg (A.graph.contractEdge e₀) c} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv; refine ⟨isoB.vertexEquiv.symm v, ?_, isoB.vertexEquiv.apply_symm_apply v⟩
          have := iso_vdeg_eq isoB (isoB.vertexEquiv.symm v)
          rw [Equiv.apply_symm_apply] at this; omega
        · rintro ⟨c, hc, rfl⟩; rw [iso_vdeg_eq isoB c]; exact hc
      rw [himg, Set.ncard_image_of_injective _ isoB.vertexEquiv.injective]
    rw [hB_eq]
    let q : Fin A.n → Quotient (A.graph.contractSetoid e₀) := Quotient.mk _
    change vdeg (A.graph.contractEdge e₀) (q x) ≤ 2 at hdeg_vqx
    have hsub : {c | d ≤ vdeg (A.graph.contractEdge e₀) c} ⊆
        q '' {v : Fin A.n | d ≤ vdeg A.graph v} := by
      intro c hc
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      have hux : u ≠ x := fun h ↦ by
        rw [h] at hc; change d ≤ vdeg _ (q x) at hc; omega
      have huy : u ≠ y := fun h ↦ by
        have hqx : q y = q x := Quotient.sound ((Multigraph.contractSetoid_rel A.graph e₀).mpr
          (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
        rw [h] at hc; change d ≤ vdeg _ (q y) at hc; rw [hqx] at hc; omega
      have hle : vdeg (A.graph.contractEdge e₀) (q u) ≤ vdeg A.graph u := hdeg_v u hux huy
      exact ⟨u, by change d ≤ vdeg A.graph u; change d ≤ vdeg _ (q u) at hc; omega, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have hstar_cnt : ∀ {A B : FinMultigraph}, WeakContractStar A B →
      {v : Fin B.n | d ≤ vdeg B.graph v}.ncard ≤ {v : Fin A.n | d ≤ vdeg A.graph v}.ncard := by
    intro A B hs
    induction hs with
    | @of_iso A B e =>
      have himg : {v : Fin B.n | d ≤ vdeg B.graph v} =
          e.vertexEquiv '' {v : Fin A.n | d ≤ vdeg A.graph v} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv; refine ⟨e.vertexEquiv.symm v, ?_, e.vertexEquiv.apply_symm_apply v⟩
          have := iso_vdeg_eq e (e.vertexEquiv.symm v); rw [Equiv.apply_symm_apply] at this; omega
        · rintro ⟨u, hu, rfl⟩; rw [iso_vdeg_eq e u]; exact hu
      rw [himg, Set.ncard_image_of_injective _ e.vertexEquiv.injective]
    | step hstep _ ih => exact ih.trans (hstep_cnt hstep)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  refine (hstar_cnt hs).trans ?_
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, _⟩
  refine Set.ncard_le_ncard_of_injOn f.toVertex ?_ hfV.injOn (Set.toFinite _)
  intro v hv
  exact le_trans hv (hom_vdeg_le f hfV v)

/-- Edge multiplicity is preserved under multigraph isomorphism. -/
private theorem iso_edgeMultiplicity_eq {V₁ E₁ V₂ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {A : Multigraph V₁ E₁} {B : Multigraph V₂ E₂} (e : Multigraph.Iso A B) (u v : V₁) :
    B.edgeMultiplicity (e.vertexEquiv u) (e.vertexEquiv v) = A.edgeMultiplicity u v := by
  classical
  rw [Multigraph.edgeMultiplicity_def, Multigraph.edgeMultiplicity_def]
  refine Finset.card_bij (fun f _ ↦ e.edgeEquiv.symm f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    apply Sym2.map.injective e.vertexEquiv.injective
    rw [← e.map_ends (e.edgeEquiv.symm f), Equiv.apply_symm_apply, hf]; rfl
  · intro f₁ _ f₂ _ h; exact e.edgeEquiv.symm.injective h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨e.edgeEquiv g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      e.edgeEquiv.symm_apply_apply g⟩
    rw [e.map_ends g, hg]; rfl

/-- Having an edge of multiplicity `≥ d` (for `d ≥ 3`) is preserved upwards under `≤_wtp`. -/
theorem WeakTopMinor.exists_edgeMultiplicity_ge {H G : FinMultigraph} {d : ℕ} (hd : 3 ≤ d)
    (h : WeakTopMinor H G) (hmult : ∃ u v : Fin H.n, d ≤ H.graph.edgeMultiplicity u v) :
    ∃ u v : Fin G.n, d ≤ G.graph.edgeMultiplicity u v := by
  have hstep_m : ∀ {A B : FinMultigraph}, WeakContractStep A B →
      (∃ u v : Fin B.n, d ≤ B.graph.edgeMultiplicity u v) →
      ∃ u v : Fin A.n, d ≤ A.graph.edgeMultiplicity u v := by
    intro A B hstep ⟨u, v, huv⟩
    classical
    rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoB⟩⟩
    obtain ⟨hdeg_qx, _, _, _⟩ := contractEdge_deg22_degrees hlink hvx hex hvy hey
    let cu := isoB.vertexEquiv.symm u
    let cv := isoB.vertexEquiv.symm v
    have hcuv : d ≤ (A.graph.contractEdge e₀).edgeMultiplicity cu cv := by
      have h1 := iso_edgeMultiplicity_eq isoB cu cv
      rw [show isoB.vertexEquiv cu = u from isoB.vertexEquiv.apply_symm_apply u,
          show isoB.vertexEquiv cv = v from isoB.vertexEquiv.apply_symm_apply v] at h1
      omega
    have hle_edeg : ∀ c₁ c₂ : Quotient (A.graph.contractSetoid e₀),
        (A.graph.contractEdge e₀).edgeMultiplicity c₁ c₂ ≤ edeg (A.graph.contractEdge e₀) c₁ := by
      intro c₁ c₂
      rw [Multigraph.edgeMultiplicity_def, edeg_eq, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite _)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact (Multigraph.inc_iff _).mpr (he ▸ Sym2.mem_mk_left c₁ c₂)
    obtain ⟨a, ha⟩ := Quotient.exists_rep cu
    obtain ⟨b, hb⟩ := Quotient.exists_rep cv
    let q : Fin A.n → Quotient (A.graph.contractSetoid e₀) := Quotient.mk _
    change edeg (A.graph.contractEdge e₀) (q x) = 2 at hdeg_qx
    change q a = cu at ha
    change q b = cv at hb
    have hcuv' : d ≤ (A.graph.contractEdge e₀).edgeMultiplicity (q a) (q b) := by
      rwa [ha, hb]
    have hqx : q y = q x := Quotient.sound ((Multigraph.contractSetoid_rel A.graph e₀).mpr
      (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
    have hax : a ≠ x := fun h ↦ by
      rw [h] at hcuv'; have := hle_edeg (q x) (q b); omega
    have hay : a ≠ y := fun h ↦ by
      rw [h, hqx] at hcuv'; have := hle_edeg (q x) (q b); omega
    have hbx : b ≠ x := fun h ↦ by
      rw [h, Multigraph.edgeMultiplicity_comm] at hcuv'
      have := hle_edeg (q x) (q a); omega
    have hby : b ≠ y := fun h ↦ by
      rw [h, hqx, Multigraph.edgeMultiplicity_comm] at hcuv'
      have := hle_edeg (q x) (q a); omega
    refine ⟨a, b, hcuv'.trans ?_⟩
    rw [Multigraph.edgeMultiplicity_def, Multigraph.edgeMultiplicity_def]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro ⟨e, _⟩ he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Multigraph.contractEdge_ends] at he ⊢
    rcases A.graph.exists_isLink e with ⟨p₁, p₂, hp⟩
    rw [hp.ends_eq] at he ⊢
    change s(q p₁, q p₂) = s(q a, q b) at he
    have hq_eq_a : ∀ z : Fin A.n, q z = q a → z = a := fun z hz ↦ by
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hz
      rcases hz with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact (hay rfl).elim
        · exact (hax rfl).elim
    have hq_eq_b : ∀ z : Fin A.n, q z = q b → z = b := fun z hz ↦ by
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hz
      rcases hz with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact (hby rfl).elim
        · exact (hbx rfl).elim
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hq_eq_a p₁ h1, hq_eq_b p₂ h2]
    · rw [hq_eq_b p₁ h1, hq_eq_a p₂ h2, Sym2.eq_swap]
  have hstar_m : ∀ {A B : FinMultigraph}, WeakContractStar A B →
      (∃ u v : Fin B.n, d ≤ B.graph.edgeMultiplicity u v) →
      ∃ u v : Fin A.n, d ≤ A.graph.edgeMultiplicity u v := by
    intro A B hs
    induction hs with
    | @of_iso A B e =>
      rintro ⟨u, v, huv⟩
      refine ⟨e.vertexEquiv.symm u, e.vertexEquiv.symm v, ?_⟩
      have h1 := iso_edgeMultiplicity_eq e (e.vertexEquiv.symm u) (e.vertexEquiv.symm v)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      omega
    | step hstep _ ih => exact fun hB ↦ hstep_m hstep (ih hB)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  obtain ⟨u, v, huv⟩ := hstar_m hs hmult
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, _, hfE⟩
  refine ⟨f.toVertex u, f.toVertex v, huv.trans ?_⟩
  classical
  rw [Multigraph.edgeMultiplicity_def, Multigraph.edgeMultiplicity_def]
  refine Finset.card_le_card_of_injOn f.toEdge ?_ hfE.injOn
  intro e he
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rw [f.map_ends e, he]; rfl

/-- Having no two adjacent vertices both of `edeg ≥ 3` is hereditary under `≤_wtp`. -/
theorem WeakTopMinor.no_adj_edeg_ge_three {H G : FinMultigraph} (h : WeakTopMinor H G)
    (hG : ∀ u v : Fin G.n, G.graph.Adj u v → 3 ≤ edeg G.graph u → 3 ≤ edeg G.graph v → False) :
    ∀ u v : Fin H.n, H.graph.Adj u v → 3 ≤ edeg H.graph u → 3 ≤ edeg H.graph v → False := by
  have hstep_p : ∀ {A B : FinMultigraph}, WeakContractStep A B →
      (∀ u v : Fin A.n, A.graph.Adj u v → 3 ≤ edeg A.graph u → 3 ≤ edeg A.graph v → False) →
      ∀ u v : Fin B.n, B.graph.Adj u v → 3 ≤ edeg B.graph u → 3 ≤ edeg B.graph v → False := by
    intro A B hstep hA u v huv hu hv
    rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoB⟩⟩
    obtain ⟨hdeg_qx, _, hdeg_e, _⟩ := contractEdge_deg22_degrees hlink hvx hex hvy hey
    let cu := isoB.vertexEquiv.symm u
    let cv := isoB.vertexEquiv.symm v
    have hcu_deg : 3 ≤ edeg (A.graph.contractEdge e₀) cu := by
      have h1 := iso_edeg_eq isoB cu
      rw [show isoB.vertexEquiv cu = u from isoB.vertexEquiv.apply_symm_apply u] at h1
      omega
    have hcv_deg : 3 ≤ edeg (A.graph.contractEdge e₀) cv := by
      have h1 := iso_edeg_eq isoB cv
      rw [show isoB.vertexEquiv cv = v from isoB.vertexEquiv.apply_symm_apply v] at h1
      omega
    have hc_adj : (A.graph.contractEdge e₀).Adj cu cv := by
      have h3 : B.graph.toSimpleGraph.Adj ((isoToSimpleGraph isoB) cu)
          ((isoToSimpleGraph isoB) cv) := by
        rw [isoToSimpleGraph_apply, isoToSimpleGraph_apply,
            show isoB.vertexEquiv cu = u from isoB.vertexEquiv.apply_symm_apply u,
            show isoB.vertexEquiv cv = v from isoB.vertexEquiv.apply_symm_apply v]
        exact (Multigraph.toSimpleGraph_adj _).mpr huv
      exact (Multigraph.toSimpleGraph_adj _).mp ((isoToSimpleGraph isoB).map_rel_iff.mp h3)
    obtain ⟨a, ha⟩ := Quotient.exists_rep cu
    obtain ⟨b, hb⟩ := Quotient.exists_rep cv
    let q : Fin A.n → Quotient (A.graph.contractSetoid e₀) := Quotient.mk _
    change edeg (A.graph.contractEdge e₀) (q x) = 2 at hdeg_qx
    change q a = cu at ha
    change q b = cv at hb
    have hcu_deg' : 3 ≤ edeg (A.graph.contractEdge e₀) (q a) := by rwa [ha]
    have hcv_deg' : 3 ≤ edeg (A.graph.contractEdge e₀) (q b) := by rwa [hb]
    have hc_adj' : (A.graph.contractEdge e₀).Adj (q a) (q b) := by rwa [ha, hb]
    have hqx : q y = q x := Quotient.sound ((Multigraph.contractSetoid_rel A.graph e₀).mpr
      (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
    have hax : a ≠ x := fun h ↦ by rw [h] at hcu_deg'; omega
    have hay : a ≠ y := fun h ↦ by rw [h, hqx] at hcu_deg'; omega
    have hbx : b ≠ x := fun h ↦ by rw [h] at hcv_deg'; omega
    have hby : b ≠ y := fun h ↦ by rw [h, hqx] at hcv_deg'; omega
    rcases ((A.graph.contractEdge e₀).adj_iff).mp hc_adj' with ⟨hne, ⟨e, _⟩, he⟩
    rcases A.graph.exists_isLink e with ⟨p₁, p₂, hp⟩
    rw [Multigraph.contractEdge_ends, hp.ends_eq] at he
    change s(q p₁, q p₂) = s(q a, q b) at he
    have hq_a : ∀ z, q z = q a → z = a := fun z hz ↦ by
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hz
      rcases hz with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact (hay rfl).elim
        · exact (hax rfl).elim
    have hq_b : ∀ z, q z = q b → z = b := fun z hz ↦ by
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hz
      rcases hz with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact (hby rfl).elim
        · exact (hbx rfl).elim
    have hab_adj : A.graph.Adj a b := by
      refine (A.graph.adj_iff).mpr ⟨fun h ↦ hne (congrArg q h), e, ?_⟩
      rw [hp.ends_eq]
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hq_a p₁ h1, hq_b p₂ h2]
      · rw [hq_b p₁ h1, hq_a p₂ h2, Sym2.eq_swap]
    have ha_deg : 3 ≤ edeg A.graph a := by
      have h1 : edeg (A.graph.contractEdge e₀) (q a) = edeg A.graph a := hdeg_e a hax hay
      omega
    have hb_deg : 3 ≤ edeg A.graph b := by
      have h1 : edeg (A.graph.contractEdge e₀) (q b) = edeg A.graph b := hdeg_e b hbx hby
      omega
    exact hA a b hab_adj ha_deg hb_deg
  have hstar_p : ∀ {A B : FinMultigraph}, WeakContractStar A B →
      (∀ u v : Fin A.n, A.graph.Adj u v → 3 ≤ edeg A.graph u → 3 ≤ edeg A.graph v → False) →
      ∀ u v : Fin B.n, B.graph.Adj u v → 3 ≤ edeg B.graph u → 3 ≤ edeg B.graph v → False := by
    intro A B hs
    induction hs with
    | @of_iso A B e =>
      intro hA u v huv hu hv
      have hu' : 3 ≤ edeg A.graph (e.vertexEquiv.symm u) := by
        have h1 := iso_edeg_eq e (e.vertexEquiv.symm u)
        rw [Equiv.apply_symm_apply] at h1; omega
      have hv' : 3 ≤ edeg A.graph (e.vertexEquiv.symm v) := by
        have h1 := iso_edeg_eq e (e.vertexEquiv.symm v)
        rw [Equiv.apply_symm_apply] at h1; omega
      have huv' : A.graph.Adj (e.vertexEquiv.symm u) (e.vertexEquiv.symm v) := by
        have h3 : B.graph.toSimpleGraph.Adj ((isoToSimpleGraph e) (e.vertexEquiv.symm u))
            ((isoToSimpleGraph e) (e.vertexEquiv.symm v)) := by
          rw [isoToSimpleGraph_apply, isoToSimpleGraph_apply,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact (Multigraph.toSimpleGraph_adj _).mpr huv
        exact (Multigraph.toSimpleGraph_adj _).mp ((isoToSimpleGraph e).map_rel_iff.mp h3)
      exact hA _ _ huv' hu' hv'
    | step hstep _ ih => exact fun hA ↦ ih (hstep_p hstep hA)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  refine hstar_p hs (fun u v huv hu hv ↦ ?_)
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, hfE⟩
  rcases (S.graph.adj_iff).mp huv with ⟨hne, e, he⟩
  have huvG : G.graph.Adj (f.toVertex u) (f.toVertex v) :=
    (G.graph.adj_iff).mpr ⟨hfV.ne hne, f.toEdge e, by rw [f.map_ends e, he]; rfl⟩
  exact hG _ _ huvG (hu.trans (hom_edeg_le f hfE u)) (hv.trans (hom_edeg_le f hfE v))

/-- Having an apex vertex `u` whose removal leaves every remaining vertex with edge-degree `≤ 2`
is hereditary under `≤_wtp` (for nonempty `H`). Used in Claim 2 to separate `dot(φ_m)` from
`tilde(φ_m)`. -/
theorem WeakTopMinor.hasApexMaxEdegTwo {H G : FinMultigraph} (h : WeakTopMinor H G)
    (hHn : 0 < H.n)
    (hG : ∃ u : Fin G.n, ∀ v : Fin G.n, v ≠ u →
      {e : Fin G.m | G.graph.Inc e v ∧ ¬ G.graph.Inc e u}.ncard ≤ 2) :
    ∃ u : Fin H.n, ∀ v : Fin H.n, v ≠ u →
      {e : Fin H.m | H.graph.Inc e v ∧ ¬ H.graph.Inc e u}.ncard ≤ 2 := by
  classical
  have hstep_a : ∀ {A B : FinMultigraph}, WeakContractStep A B →
      (∃ u : Fin A.n, ∀ v : Fin A.n, v ≠ u →
        {e : Fin A.m | A.graph.Inc e v ∧ ¬ A.graph.Inc e u}.ncard ≤ 2) →
      ∃ u : Fin B.n, ∀ v : Fin B.n, v ≠ u →
        {e : Fin B.m | B.graph.Inc e v ∧ ¬ B.graph.Inc e u}.ncard ≤ 2 := by
    intro A B hstep ⟨u, hu⟩
    rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoB⟩⟩
    have hdeg := contractEdge_deg22_degrees hlink hvx hex hvy hey
    let q : Fin A.n → Quotient (A.graph.contractSetoid e₀) := Quotient.mk _
    refine ⟨isoB.vertexEquiv (q u), fun v hvu ↦ ?_⟩
    let cv := isoB.vertexEquiv.symm v
    have hcv_ne : cv ≠ q u := fun h ↦ hvu (by simpa [cv] using congrArg isoB.vertexEquiv h)
    have hcard_eq :
        {e : Fin B.m | B.graph.Inc e v ∧ ¬ B.graph.Inc e (isoB.vertexEquiv (q u))}.ncard =
        {e : {e : Fin A.m // e ≠ e₀} |
          (A.graph.contractEdge e₀).Inc e cv ∧ ¬ (A.graph.contractEdge e₀).Inc e (q u)}.ncard := by
      have himg : {e : Fin B.m | B.graph.Inc e v ∧ ¬ B.graph.Inc e (isoB.vertexEquiv (q u))} =
          isoB.edgeEquiv '' {e : {e : Fin A.m // e ≠ e₀} |
            (A.graph.contractEdge e₀).Inc e cv ∧ ¬ (A.graph.contractEdge e₀).Inc e (q u)} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_image, Multigraph.inc_iff]
        constructor
        · rintro ⟨hf1, hf2⟩
          refine ⟨isoB.edgeEquiv.symm f, ⟨?_, ?_⟩, isoB.edgeEquiv.apply_symm_apply f⟩
          · have h1 := isoB.map_ends (isoB.edgeEquiv.symm f)
            rw [Equiv.apply_symm_apply] at h1
            rw [h1, Sym2.mem_map] at hf1
            rcases hf1 with ⟨c, hc, hcv⟩
            have hceq : c = cv := by simpa [cv] using congrArg isoB.vertexEquiv.symm hcv
            exact hceq ▸ hc
          · intro hqu
            apply hf2
            have h1 := isoB.map_ends (isoB.edgeEquiv.symm f)
            rw [Equiv.apply_symm_apply] at h1
            rw [h1, Sym2.mem_map]
            exact ⟨q u, hqu, rfl⟩
        · rintro ⟨g, ⟨hg1, hg2⟩, rfl⟩
          rw [isoB.map_ends g, Sym2.mem_map, Sym2.mem_map]
          refine ⟨⟨cv, hg1, isoB.vertexEquiv.apply_symm_apply v⟩, fun ⟨c, hc, hceq⟩ ↦
            hg2 (isoB.vertexEquiv.injective hceq ▸ hc)⟩
      rw [himg, Set.ncard_image_of_injective _ isoB.edgeEquiv.injective]
    rw [hcard_eq]
    obtain ⟨a, ha⟩ := Quotient.exists_rep cv
    rw [← ha]
    by_cases hax : a = x ∨ a = y
    · have hqa : q a = q x := by
        rcases hax with rfl | rfl
        · rfl
        · exact Quotient.sound ((Multigraph.contractSetoid_rel A.graph e₀).mpr
            (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
      have hle : {e : {e : Fin A.m // e ≠ e₀} | (A.graph.contractEdge e₀).Inc e (q a) ∧
          ¬ (A.graph.contractEdge e₀).Inc e (q u)}.ncard ≤
          edeg (A.graph.contractEdge e₀) (q a) := by
        rw [edeg_eq]; exact Set.ncard_le_ncard (fun _ he ↦ he.1) (Set.toFinite _)
      exact hle.trans (by rw [hqa, hdeg.1])
    · push Not at hax
      have hau : a ≠ u := fun h ↦ hcv_ne (ha.symm.trans (h ▸ rfl))
      have hsub : Subtype.val '' {e : {e : Fin A.m // e ≠ e₀} |
            (A.graph.contractEdge e₀).Inc e (q a) ∧ ¬ (A.graph.contractEdge e₀).Inc e (q u)} ⊆
          {e : Fin A.m | A.graph.Inc e a ∧ ¬ A.graph.Inc e u} := by
        rintro _ ⟨⟨e, _⟩, ⟨he1, he2⟩, rfl⟩
        rw [Multigraph.inc_iff, Multigraph.contractEdge_ends, Sym2.mem_map] at he1 he2
        rcases he1 with ⟨b, hb, hqb⟩
        have hba : b = a := by
          rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hqb
          rcases hqb with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact (hax.2 rfl).elim
            · exact (hax.1 rfl).elim
        exact ⟨(A.graph.inc_iff).mpr (hba ▸ hb),
          fun hu_inc ↦ he2 ⟨u, (A.graph.inc_iff).mp hu_inc, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hu a hau)
  have hstar_a : ∀ {A B : FinMultigraph}, WeakContractStar A B →
      (∃ u : Fin A.n, ∀ v : Fin A.n, v ≠ u →
        {e : Fin A.m | A.graph.Inc e v ∧ ¬ A.graph.Inc e u}.ncard ≤ 2) →
      ∃ u : Fin B.n, ∀ v : Fin B.n, v ≠ u →
        {e : Fin B.m | B.graph.Inc e v ∧ ¬ B.graph.Inc e u}.ncard ≤ 2 := by
    intro A B hs
    induction hs with
    | @of_iso A B e =>
      rintro ⟨u, hu⟩
      refine ⟨e.vertexEquiv u, fun v hv ↦ ?_⟩
      let u' := e.vertexEquiv.symm v
      have hu'ne : u' ≠ u := fun h ↦ hv (by simpa [u'] using congrArg e.vertexEquiv h)
      have himg : {f : Fin B.m | B.graph.Inc f v ∧ ¬ B.graph.Inc f (e.vertexEquiv u)} =
          e.edgeEquiv '' {g : Fin A.m | A.graph.Inc g u' ∧ ¬ A.graph.Inc g u} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_image, Multigraph.inc_iff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨e.edgeEquiv.symm f, ⟨?_, ?_⟩, e.edgeEquiv.apply_symm_apply f⟩
          · have hm := e.map_ends (e.edgeEquiv.symm f); rw [Equiv.apply_symm_apply] at hm
            rw [hm, Sym2.mem_map] at h1; rcases h1 with ⟨a, ha, hav⟩
            have haeq : a = u' := by simpa [u'] using congrArg e.vertexEquiv.symm hav
            exact haeq ▸ ha
          · intro hu_in; apply h2
            have hm := e.map_ends (e.edgeEquiv.symm f); rw [Equiv.apply_symm_apply] at hm
            rw [hm, Sym2.mem_map]; exact ⟨u, hu_in, rfl⟩
        · rintro ⟨g, ⟨h1, h2⟩, rfl⟩
          rw [e.map_ends g, Sym2.mem_map, Sym2.mem_map]
          exact ⟨⟨u', h1, e.vertexEquiv.apply_symm_apply v⟩,
            fun ⟨a, ha, hau⟩ ↦ h2 (e.vertexEquiv.injective hau ▸ ha)⟩
      rw [himg, Set.ncard_image_of_injective _ e.edgeEquiv.injective]
      exact hu u' hu'ne
    | step hstep _ ih => exact fun hA ↦ ih (hstep_a hstep hA)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  refine hstar_a hs ?_
  rcases hG with ⟨uG, huG⟩
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, hfE⟩
  by_cases hSn : S.n = 0
  · exfalso
    have hHS := (weakTopMinor_iff.mpr ⟨S, isMultigraphSubgraph_refl S.graph, hs⟩).counts_le
    omega
  · by_cases hu_in : uG ∈ Set.range f.toVertex
    · rcases hu_in with ⟨uS, huS⟩
      refine ⟨uS, fun v hv ↦ ?_⟩
      refine (Set.ncard_le_ncard_of_injOn f.toEdge ?_ hfE.injOn (Set.toFinite _)).trans
        (huG (f.toVertex v) (fun h ↦ hv (hfV (h.trans huS.symm))))
      intro e ⟨he1, he2⟩
      refine ⟨f.map_inc he1, fun hu_inc ↦ he2 ?_⟩
      rw [Multigraph.inc_iff, f.map_ends e, Sym2.mem_map] at hu_inc
      rcases hu_inc with ⟨a, ha, hau⟩
      exact (S.graph.inc_iff).mpr (hfV (hau.trans huS.symm) ▸ ha)
    · refine ⟨⟨0, Nat.pos_of_ne_zero hSn⟩, fun v _ ↦ ?_⟩
      refine (Set.ncard_le_ncard_of_injOn f.toEdge ?_ hfE.injOn (Set.toFinite _)).trans
        (huG (f.toVertex v) (fun h ↦ hu_in ⟨v, h⟩))
      intro e ⟨he1, _⟩
      refine ⟨f.map_inc he1, fun hu_inc ↦ ?_⟩
      rw [Multigraph.inc_iff, f.map_ends e, Sym2.mem_map] at hu_inc
      rcases hu_inc with ⟨a, _, hau⟩
      exact hu_in ⟨a, hau⟩

end HereditaryInvariants

end Papers.arxiv_2112_07524
