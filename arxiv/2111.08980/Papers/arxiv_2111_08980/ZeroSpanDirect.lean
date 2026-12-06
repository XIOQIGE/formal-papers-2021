module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08980.SpanEquiv
import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Direct Zero-Span Characterization and Radius-1 Equality (`arXiv:2111.08980`)

This module formalizes the direct-span zero characterization and radius-1 equality results of
Section 4 (`tri`, lines 649–671) of Banič and Taranenko, *Span of a Graph: Keeping the Safety
Distance* (`arXiv:2111.08980`, DMTCS 25:1, 2023).

## Main declarations

- **Direct 0-span characterization (`thm:dsZero`)**: `one_le_directEdgeSpan_of_nontrivial`,
  `direct_span_eq_zero_tfae`, `direct_span_eq_zero_tfae_fintype`,
  `direct_span_eq_zero_tfae_subsingleton`.
- **Radius-1 equality (`equal:d`)**: `directEdgeSpan_eq_one_of_radius_eq_one`,
  `directVertexSpan_eq_one_of_radius_eq_one`,
  `directEdgeSpan_eq_directVertexSpan_of_subsingleton_or_radius_eq_one`.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980`):
- `thm:dsZero` (L649–661) and `equal:d` (L663–671).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph

/-! ### 0. Shared Connectivity and Subgraph Helpers -/

section Helpers

private lemma exists_adj_of_connected_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : ∃ v : V, G.Adj u v := by
  obtain ⟨w, hne⟩ := exists_ne u
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact absurd rfl hne.symm
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma subgraph_connected_of_le_base {V : Type*} {P : SimpleGraph V}
    {B Z : P.Subgraph} (hB : B.Connected) (hle : B ≤ Z)
    (hreach : ∀ p : Z.verts, ∃ q : B.verts,
      Z.coe.Reachable ⟨q.1, hle.1 q.2⟩ p) : Z.Connected := by
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  have : Nonempty Z.verts := ⟨⟨b₀, hle.1 hb₀⟩⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  obtain ⟨bp, hbp⟩ := hreach p
  obtain ⟨bq, hbq⟩ := hreach q
  have hmid : Z.coe.Reachable ⟨bp.1, hle.1 bp.2⟩ ⟨bq.1, hle.1 bq.2⟩ :=
    (hB.coe bp bq).map (Subgraph.inclusion hle)
  exact hbp.symm.trans (hmid.trans hbq)

private lemma nontrivial_of_radius_eq_one {V : Type*} {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius = 1) : Nontrivial V := by
  by_contra hns
  rw [not_nontrivial_iff_subsingleton] at hns
  have : Nonempty V := hH.nonempty
  have hr0 : H.radius = 0 := H.radius_eq_zero_iff.mpr ⟨this, hns⟩
  rw [hr0] at hr
  exact zero_ne_one hr

private lemma mem_verts_iSup_iff {W : Type*} {P : SimpleGraph W} {ι : Type*}
    (F : ι → P.Subgraph) {p : W} :
    p ∈ (⨆ i, F i).verts ↔ ∃ i, p ∈ (F i).verts := by
  simp [iSup, Subgraph.verts_sSup]

end Helpers

/-! ### 2. Direct Zero-Span Characterization (`thm:dsZero`, `equal:d`) -/

section DirectZero

variable {V : Type*}

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ c) (hbc : b ≠ c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma oppositeColor_walk_fst {T : SimpleGraph V} (c : T.Coloring (Fin 2))
    {H : (T.tensorProd T).Subgraph} (hH_verts : H.verts = {p : V × V | c p.1 ≠ c p.2})
    (hH_adj : ∀ p q : V × V, H.Adj p q ↔ (T.tensorProd T).Adj p q ∧ c p.1 ≠ c p.2)
    {u₁ u₂ v v' : V} (w : T.Walk u₁ u₂) (hv : T.Adj v v') (hc : c u₁ ≠ c v) :
    ∃ hmem : (u₂, if Even w.length then v else v') ∈ H.verts,
      H.coe.Reachable ⟨(u₁, v), by simpa [hH_verts] using hc⟩
        ⟨(u₂, if Even w.length then v else v'), hmem⟩ := by
  induction w generalizing v v' with
  | nil => exact ⟨by simpa [hH_verts] using hc, Reachable.refl _⟩
  | @cons a b d hab w' ih =>
    have hc' : c b ≠ c v' := fun heq ↦
      hc (fin2_eq_of_ne_of_ne (c.valid hab) (heq ▸ c.valid hv))
    have hstep : H.coe.Adj ⟨(a, v), by simpa [hH_verts] using hc⟩
        ⟨(b, v'), by simpa [hH_verts] using hc'⟩ :=
      (hH_adj (a, v) (b, v')).mpr ⟨⟨hab, hv⟩, hc⟩
    obtain ⟨hmem, hreach⟩ := ih hv.symm hc'
    have hpar : (if Even (Walk.cons hab w').length then v else v') =
        if Even w'.length then v' else v := by
      by_cases he : Even w'.length <;> simp [Walk.length_cons, Nat.even_add_one, he]
    refine ⟨hpar.symm ▸ hmem, hstep.reachable.trans ?_⟩
    exact (Subtype.ext (Prod.ext rfl hpar.symm) :
      (⟨(d, if Even w'.length then v' else v), hmem⟩ : H.verts) =
      ⟨(d, if Even (Walk.cons hab w').length then v else v'), hpar.symm ▸ hmem⟩) ▸ hreach

/-- Every finite connected nontrivial graph has direct edge span at least `1` (`thm:dsZero`,
`dmtcs-final.tex:649-661`). -/
theorem one_le_directEdgeSpan_of_nontrivial [Finite V] [Nontrivial V] {H : SimpleGraph V}
    (hH : H.Connected) : 1 ≤ directEdgeSpan H := by
  obtain ⟨T, hTle, hT⟩ := hH.exists_isTree_le
  let c : T.Coloring (Fin 2) := hT.coloringTwo
  let HT : (T.tensorProd T).Subgraph :=
    { verts := {p : V × V | c p.1 ≠ c p.2}
      Adj := fun p q ↦ (T.tensorProd T).Adj p q ∧ c p.1 ≠ c p.2
      adj_sub := fun h ↦ h.1
      edge_vert := fun h ↦ h.2
      symm.symm := fun _ _ ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨h1.symm, h2.symm⟩, fun heq ↦
        hne (fin2_eq_of_ne_of_ne (c.valid h1) (heq ▸ c.valid h2))⟩ }
  have hHT_conn : HT.Connected := by
    obtain ⟨u₀⟩ := hT.connected.nonempty
    obtain ⟨v₀, hv₀⟩ := exists_adj_of_connected_nontrivial hT.connected u₀
    have : Nonempty HT.verts := ⟨⟨(u₀, v₀), c.valid hv₀⟩⟩
    let swapHom : HT.coe →g HT.coe :=
      ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨h2, h1⟩, hne.symm⟩⟩
    refine ⟨⟨?_⟩⟩
    rintro ⟨⟨u₁, v₁⟩, h1⟩ ⟨⟨u₂, v₂⟩, h2⟩
    obtain ⟨v₁', hv₁'⟩ := exists_adj_of_connected_nontrivial hT.connected v₁
    obtain ⟨w₁⟩ := hT.connected u₁ u₂
    obtain ⟨hmem₁, hreach₁⟩ :=
      oppositeColor_walk_fst c (H := HT) rfl (fun _ _ ↦ Iff.rfl) w₁ hv₁' h1
    let vstar : V := if Even w₁.length then v₁ else v₁'
    have hvstar : c u₂ ≠ c vstar := hmem₁
    obtain ⟨u₂', hu₂'⟩ := exists_adj_of_connected_nontrivial hT.connected u₂
    obtain ⟨w₂⟩ := hT.connected vstar v₂
    obtain ⟨hmem₂, hreach₂_swap⟩ :=
      oppositeColor_walk_fst c (H := HT) rfl (fun _ _ ↦ Iff.rfl) w₂ hu₂' hvstar.symm
    have hpar_eq : (if Even w₂.length then u₂ else u₂') = u₂ := by
      split_ifs with hev
      · rfl
      · exfalso
        have hcu : c v₂ ≠ c u₂' := by simpa [HT, hev] using hmem₂
        exact c.valid hu₂' (fin2_eq_of_ne_of_ne h2 hcu.symm)
    have hend : swapHom ⟨(v₂, if Even w₂.length then u₂ else u₂'), hmem₂⟩ =
        ⟨(u₂, v₂), h2⟩ := Subtype.ext (Prod.ext hpar_eq rfl)
    exact hreach₁.trans (hend ▸ hreach₂_swap.map swapHom)
  let hle : T.tensorProd T ≤ H.tensorProd H := fun _ _ ⟨h1, h2⟩ ↦ ⟨hTle h1, hTle h2⟩
  let HT_H : (H.tensorProd H).Subgraph := HT.map (Hom.ofLE hle)
  have hHT_H_conn : HT_H.Connected := by
    obtain ⟨p₀, hp₀⟩ := hHT_conn.nonempty
    have : Nonempty HT_H.verts := ⟨⟨p₀, p₀, hp₀, rfl⟩⟩
    let φ : HT.coe →g HT_H.coe :=
      ⟨fun x ↦ ⟨x.1, x.1, x.2, rfl⟩, fun hadj ↦ ⟨_, _, hadj, rfl, rfl⟩⟩
    refine ⟨⟨?_⟩⟩
    rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩
    exact (hHT_conn.coe ⟨p, hp⟩ ⟨q, hq⟩).map φ
  let EIdx := {q : V × V × V // H.Adj q.1 q.2.1 ∧ T.Adj q.1 q.2.2}
  let Z_fst : (H.tensorProd H).Subgraph := ⨆ q : EIdx,
    (H.tensorProd H).subgraphOfAdj (v := (q.1.1, q.1.2.2)) (w := (q.1.2.1, q.1.1))
      (tensorProd_adj.mpr ⟨q.2.1, hTle q.2.2.symm⟩)
  let Z_snd : (H.tensorProd H).Subgraph := ⨆ q : EIdx,
    (H.tensorProd H).subgraphOfAdj (v := (q.1.2.2, q.1.1)) (w := (q.1.1, q.1.2.1))
      (tensorProd_adj.mpr ⟨hTle q.2.2.symm, q.2.1⟩)
  let Z : (H.tensorProd H).Subgraph := HT_H ⊔ Z_fst ⊔ Z_snd
  have hHT_le : HT_H ≤ Z := le_sup_left.trans le_sup_left
  have hZ_fst_le : Z_fst ≤ Z := le_sup_right.trans le_sup_left
  have hZ_snd_le : Z_snd ≤ Z := le_sup_right
  have hZ_conn : Z.Connected := by
    refine subgraph_connected_of_le_base hHT_H_conn hHT_le ?_
    rintro ⟨p, hp⟩
    simp only [Z, Subgraph.verts_sup, Set.mem_union] at hp
    rcases hp with (hpHT | hpf) | hps
    · exact ⟨⟨p, hpHT⟩, Reachable.refl _⟩
    · rw [mem_verts_iSup_iff] at hpf
      obtain ⟨⟨⟨a, b, x⟩, hab, hax⟩, hmem⟩ := hpf
      have ha_HT : (a, x) ∈ HT_H.verts := ⟨(a, x), c.valid hax, rfl⟩
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨⟨(a, x), ha_HT⟩, Reachable.refl _⟩
      · have hle_q : (H.tensorProd H).subgraphOfAdj (v := (a, x)) (w := (b, a))
            (tensorProd_adj.mpr ⟨hab, hTle hax.symm⟩) ≤ Z :=
          (le_iSup (fun q : EIdx ↦ (H.tensorProd H).subgraphOfAdj
            (v := (q.1.1, q.1.2.2)) (w := (q.1.2.1, q.1.1))
            (tensorProd_adj.mpr ⟨q.2.1, hTle q.2.2.symm⟩))
            ⟨(a, b, x), hab, hax⟩).trans hZ_fst_le
        have hstep : Z.Adj (a, x) (b, a) :=
          hle_q.2 ((H.tensorProd H).subgraphOfAdj_adj_self _)
        exact ⟨⟨(a, x), ha_HT⟩, ⟨Walk.cons (v := (⟨(b, a), hp⟩ : Z.verts)) hstep .nil⟩⟩
    · rw [mem_verts_iSup_iff] at hps
      obtain ⟨⟨⟨a, b, x⟩, hab, hax⟩, hmem⟩ := hps
      have hx_HT : (x, a) ∈ HT_H.verts := ⟨(x, a), c.valid hax.symm, rfl⟩
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨⟨(x, a), hx_HT⟩, Reachable.refl _⟩
      · have hle_q : (H.tensorProd H).subgraphOfAdj (v := (x, a)) (w := (a, b))
            (tensorProd_adj.mpr ⟨hTle hax.symm, hab⟩) ≤ Z :=
          (le_iSup (fun q : EIdx ↦ (H.tensorProd H).subgraphOfAdj
            (v := (q.1.2.2, q.1.1)) (w := (q.1.1, q.1.2.1))
            (tensorProd_adj.mpr ⟨hTle q.2.2.symm, q.2.1⟩))
            ⟨(a, b, x), hab, hax⟩).trans hZ_snd_le
        have hstep : Z.Adj (x, a) (a, b) :=
          hle_q.2 ((H.tensorProd H).subgraphOfAdj_adj_self _)
        exact ⟨⟨(x, a), hx_HT⟩, ⟨Walk.cons (v := (⟨(a, b), hp⟩ : Z.verts)) hstep .nil⟩⟩
  have hZ_span : Subgraph.EdgeSpansBothFactors Z H := by
    refine Subgraph.edgeSpansBothFactors_iff.mpr
      ⟨Subgraph.spansBothFactors_iff.mpr fun a ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨x, hax⟩ := exists_adj_of_connected_nontrivial hT.connected a
      exact ⟨⟨x, hHT_le.1 ⟨(a, x), c.valid hax, rfl⟩⟩,
        ⟨x, hHT_le.1 ⟨(x, a), c.valid hax.symm, rfl⟩⟩⟩
    · obtain ⟨x, hax⟩ := exists_adj_of_connected_nontrivial hT.connected a
      have hle_q : (H.tensorProd H).subgraphOfAdj (v := (a, x)) (w := (b, a))
          (tensorProd_adj.mpr ⟨hab, hTle hax.symm⟩) ≤ Z :=
        (le_iSup (fun q : EIdx ↦ (H.tensorProd H).subgraphOfAdj
          (v := (q.1.1, q.1.2.2)) (w := (q.1.2.1, q.1.1))
          (tensorProd_adj.mpr ⟨q.2.1, hTle q.2.2.symm⟩))
          ⟨(a, b, x), hab, hax⟩).trans hZ_fst_le
      exact ⟨(a, x), (b, a), hle_q.2 ((H.tensorProd H).subgraphOfAdj_adj_self _), rfl, rfl⟩
    · obtain ⟨x, hax⟩ := exists_adj_of_connected_nontrivial hT.connected a
      have hle_q : (H.tensorProd H).subgraphOfAdj (v := (x, a)) (w := (a, b))
          (tensorProd_adj.mpr ⟨hTle hax.symm, hab⟩) ≤ Z :=
        (le_iSup (fun q : EIdx ↦ (H.tensorProd H).subgraphOfAdj
          (v := (q.1.2.2, q.1.1)) (w := (q.1.1, q.1.2.1))
          (tensorProd_adj.mpr ⟨hTle q.2.2.symm, q.2.1⟩))
          ⟨(a, b, x), hab, hax⟩).trans hZ_snd_le
      exact ⟨(x, a), (a, b), hle_q.2 ((H.tensorProd H).subgraphOfAdj_adj_self _), rfl, rfl⟩
  have hZ_min : 1 ≤ Z.projDistMin H := by
    rw [Subgraph.le_projDistMin_iff hZ_conn.nonempty]
    intro p hp
    have hpne : p.1 ≠ p.2 := by
      simp only [Z, Subgraph.verts_sup, Set.mem_union] at hp
      rcases hp with (hpHT | hpf) | hps
      · obtain ⟨q, hq, rfl⟩ := hpHT
        exact fun heq ↦ hq (by change q.1 = q.2 at heq; rw [heq])
      · rw [mem_verts_iSup_iff] at hpf
        obtain ⟨⟨⟨a, b, x⟩, hab, hax⟩, hmem⟩ := hpf
        simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hax.ne
        · exact hab.ne.symm
      · rw [mem_verts_iSup_iff] at hps
        obtain ⟨⟨⟨a, b, x⟩, hab, hax⟩, hmem⟩ := hps
        simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hax.ne.symm
        · exact hab.ne
    exact (hH p.1 p.2).pos_dist_of_ne hpne
  exact (le_directEdgeSpan_iff_exists_subgraph hH 1).mpr ⟨Z, hZ_conn, hZ_span, hZ_min⟩

/-- **Theorem 4.3 (`thm:dsZero`, `Nat.card` form)**: for a finite connected graph `H`,
`directEdgeSpan H = 0`, `H.directVertexSpan = 0`, and `Nat.card V = 1` are equivalent. -/
theorem direct_span_eq_zero_tfae [Finite V] {H : SimpleGraph V} (hH : H.Connected) :
    List.TFAE [directEdgeSpan H = 0, H.directVertexSpan = 0, Nat.card V = 1] := by
  tfae_have 1 → 3 := by
    intro h0
    have : Nonempty V := hH.nonempty
    by_contra hne
    have hnt : Nontrivial V := by
      by_contra hns
      rw [not_nontrivial_iff_subsingleton] at hns
      exact hne (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩)
    have h1 := one_le_directEdgeSpan_of_nontrivial hH
    omega
  tfae_have 3 → 2 := by
    intro hcard
    have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hcard.le
    exact directVertexSpan_eq_zero_of_subsingleton H
  tfae_have 2 → 1 := by
    intro h0
    have hle := directEdgeSpan_le_directVertexSpan hH
    omega
  tfae_finish

/-- **Theorem 4.3 (`thm:dsZero`, `Fintype.card` form)**: for a finite connected graph `H`,
`directEdgeSpan H = 0`, `H.directVertexSpan = 0`, and `Fintype.card V = 1` are equivalent. -/
theorem direct_span_eq_zero_tfae_fintype [Fintype V] {H : SimpleGraph V} (hH : H.Connected) :
    List.TFAE [directEdgeSpan H = 0, H.directVertexSpan = 0, Fintype.card V = 1] := by
  simpa [Nat.card_eq_fintype_card] using direct_span_eq_zero_tfae hH

/-- **Theorem 4.3 (`thm:dsZero`, `Subsingleton` form)**: for a finite connected graph `H`,
`directEdgeSpan H = 0`, `H.directVertexSpan = 0`, and `Subsingleton V` are equivalent. -/
theorem direct_span_eq_zero_tfae_subsingleton [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) :
    List.TFAE [directEdgeSpan H = 0, H.directVertexSpan = 0, Subsingleton V] := by
  have : Nonempty V := hH.nonempty
  have hiff : Nat.card V = 1 ↔ Subsingleton V :=
    ⟨fun h ↦ Finite.card_le_one_iff_subsingleton.mp h.le,
      fun _ ↦ Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩⟩
  have h13 := (direct_span_eq_zero_tfae hH).out 1 3
  have h23 := (direct_span_eq_zero_tfae hH).out 2 3
  tfae_have 1 ↔ 3 := h13.trans hiff
  tfae_have 2 ↔ 3 := h23.trans hiff
  tfae_finish

/-- Every finite connected graph of radius `1` has direct edge span `1`. -/
theorem directEdgeSpan_eq_one_of_radius_eq_one [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius = 1) : directEdgeSpan H = 1 := by
  have : Nontrivial V := nontrivial_of_radius_eq_one hH hr
  have h1 : 1 ≤ directEdgeSpan H := one_le_directEdgeSpan_of_nontrivial hH
  have h2 : directEdgeSpan H ≤ 1 := by
    calc directEdgeSpan H ≤ H.radius.toNat := directEdgeSpan_le_toNat_radius hH
      _ = 1 := by rw [hr, ENat.toNat_one]
  omega

/-- Every finite connected graph of radius `1` has direct vertex span `1`. -/
theorem directVertexSpan_eq_one_of_radius_eq_one [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius = 1) : H.directVertexSpan = 1 := by
  have h1 : 1 ≤ H.directVertexSpan :=
    (directEdgeSpan_eq_one_of_radius_eq_one hH hr).symm ▸ directEdgeSpan_le_directVertexSpan hH
  have h2 : H.directVertexSpan ≤ 1 := by
    calc H.directVertexSpan ≤ H.radius.toNat := hH.directVertexSpan_le_toNat_radius
      _ = 1 := by rw [hr, ENat.toNat_one]
  omega

/-- **Theorem 4.4 (`equal:d`)**: if `H` is a one-vertex graph or `H.radius = 1`, then
`directEdgeSpan H = H.directVertexSpan`. -/
theorem directEdgeSpan_eq_directVertexSpan_of_subsingleton_or_radius_eq_one
    [Finite V] {H : SimpleGraph V} (hH : H.Connected) (h : Subsingleton V ∨ H.radius = 1) :
    directEdgeSpan H = H.directVertexSpan := by
  rcases h with hsub | hr
  · rw [directEdgeSpan_eq_zero_of_subsingleton, directVertexSpan_eq_zero_of_subsingleton]
  · rw [directEdgeSpan_eq_one_of_radius_eq_one hH hr,
      directVertexSpan_eq_one_of_radius_eq_one hH hr]

end DirectZero

end Papers.arxiv_2111_08980
