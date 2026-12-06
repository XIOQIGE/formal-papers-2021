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
# Strong Zero-Span Characterization and Radius-1 Equality (`arXiv:2111.08980`)

This module formalizes the strong-span zero characterization and radius-1 equality results of
Section 4 (`tri`, lines 518–639) of Banič and Taranenko, *Span of a Graph: Keeping the Safety
Distance* (`arXiv:2111.08980`, DMTCS 25:1, 2023).

## Main declarations

- **Explicit bridge and pair witnesses (`thm:ssZero`)**: `strongProdSubgraph`,
  `strongEdgePairSubgraph`, `strongEdgePairSubgraph_spec`, `strongBridgeSubgraph`,
  `strongBridgeSubgraph_spec`, `one_le_strongEdgeSpan_of_nontrivial`.
- **Strong 0-span equivalence (`thm:ssZero`)**: `strong_span_eq_zero_tfae`,
  `strong_span_eq_zero_tfae_fintype`, `strong_span_eq_zero_tfae_subsingleton`.
- **Radius-1 equality (`equal:s`)**: `strongEdgeSpan_eq_one_of_radius_eq_one`,
  `strongVertexSpan_eq_one_of_radius_eq_one`,
  `strongEdgeSpan_eq_strongVertexSpan_of_subsingleton_or_radius_eq_one`.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980`):
- `thm:ssZero` (L518–627, including the 2-vertex case at L530–538 and the explicit `fig:sketch1`
  subgraph `Z` at L540–557).
- `equal:s` (L631–639).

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

private lemma exists_boundary_walk {V : Type*} {H : SimpleGraph V} (S : Set V)
    {a b : V} (p : H.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ x y : V, x ∉ S ∧ y ∈ S ∧ H.Adj x y ∧
      ∃ w : H.Walk a x, ∀ z ∈ w.support, z ∉ S := by
  induction p with
  | nil => exact absurd hb ha
  | @cons a d b hadj p' ih =>
    by_cases hd : d ∈ S
    · exact ⟨a, d, ha, hd, hadj, .nil, fun z hz ↦ by simp_all⟩
    · obtain ⟨x, y, hx, hy, hxy, w, hw⟩ := ih hd hb
      refine ⟨x, y, hx, hy, hxy, .cons hadj w, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact hw z hz'

private lemma nontrivial_of_radius_eq_one {V : Type*} {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius = 1) : Nontrivial V := by
  by_contra hns
  rw [not_nontrivial_iff_subsingleton] at hns
  have : Nonempty V := hH.nonempty
  have hr0 : H.radius = 0 := H.radius_eq_zero_iff.mpr ⟨this, hns⟩
  rw [hr0] at hr
  exact zero_ne_one hr

end Helpers

/-! ### 1. Strong Zero-Span Characterization (`thm:ssZero`, `equal:s`) -/

section StrongZero

variable {V : Type*}

/-- Canonical embedding of the strong product `A.coe ⊠ B.coe` of two subgraphs `A, B : H.Subgraph`
as a subgraph of `H ⊠ H`. -/
def strongProdSubgraph {H : SimpleGraph V} (A B : H.Subgraph) : (H ⊠ H).Subgraph where
  verts := A.verts ×ˢ B.verts
  Adj p q := p ≠ q ∧ (A.Adj p.1 q.1 ∨ (p.1 ∈ A.verts ∧ p.1 = q.1)) ∧
    (B.Adj p.2 q.2 ∨ (p.2 ∈ B.verts ∧ p.2 = q.2))
  adj_sub h := by
    refine strongProd_adj.mpr ⟨h.1, ?_, ?_⟩
    · exact h.2.1.elim (fun ha ↦ Or.inr (A.adj_sub ha)) (fun ⟨_, heq⟩ ↦ Or.inl heq)
    · exact h.2.2.elim (fun hb ↦ Or.inr (B.adj_sub hb)) (fun ⟨_, heq⟩ ↦ Or.inl heq)
  edge_vert h := ⟨h.2.1.elim (fun ha ↦ ha.fst_mem) And.left,
    h.2.2.elim (fun hb ↦ hb.fst_mem) And.left⟩
  symm.symm _ _ h := ⟨h.1.symm,
    h.2.1.imp (fun ha ↦ ha.symm) (fun ⟨hm, he⟩ ↦ ⟨he ▸ hm, he.symm⟩),
    h.2.2.imp (fun hb ↦ hb.symm) (fun ⟨hm, he⟩ ↦ ⟨he ▸ hm, he.symm⟩)⟩

theorem strongProdSubgraph_def {H : SimpleGraph V} (A B : H.Subgraph) :
    strongProdSubgraph A B =
      { verts := A.verts ×ˢ B.verts
        Adj := fun p q ↦ p ≠ q ∧ (A.Adj p.1 q.1 ∨ (p.1 ∈ A.verts ∧ p.1 = q.1)) ∧
          (B.Adj p.2 q.2 ∨ (p.2 ∈ B.verts ∧ p.2 = q.2))
        adj_sub := fun h ↦ strongProd_adj.mpr ⟨h.1,
          h.2.1.elim (fun ha ↦ Or.inr (A.adj_sub ha)) (fun ⟨_, heq⟩ ↦ Or.inl heq),
          h.2.2.elim (fun hb ↦ Or.inr (B.adj_sub hb)) (fun ⟨_, heq⟩ ↦ Or.inl heq)⟩
        edge_vert := fun h ↦ ⟨h.2.1.elim (fun ha ↦ ha.fst_mem) And.left,
          h.2.2.elim (fun hb ↦ hb.fst_mem) And.left⟩
        symm.symm := fun _ _ h ↦ ⟨h.1.symm,
          h.2.1.imp (fun ha ↦ ha.symm) (fun ⟨hm, he⟩ ↦ ⟨he ▸ hm, he.symm⟩),
          h.2.2.imp (fun hb ↦ hb.symm) (fun ⟨hm, he⟩ ↦ ⟨he ▸ hm, he.symm⟩)⟩ } := by rfl

@[simp, grind =]
theorem strongProdSubgraph_verts {H : SimpleGraph V} (A B : H.Subgraph) :
    (strongProdSubgraph A B).verts = A.verts ×ˢ B.verts := (rfl)

@[simp, grind =]
theorem strongProdSubgraph_adj {H : SimpleGraph V} (A B : H.Subgraph) {p q : V × V} :
    (strongProdSubgraph A B).Adj p q ↔
      p ≠ q ∧ (A.Adj p.1 q.1 ∨ (p.1 ∈ A.verts ∧ p.1 = q.1)) ∧
        (B.Adj p.2 q.2 ∨ (p.2 ∈ B.verts ∧ p.2 = q.2)) := (Iff.rfl)

private lemma strongProdSubgraph_reachable_left {H : SimpleGraph V} {A B : H.Subgraph}
    {a₁ a₂ : A.verts} (w : A.coe.Walk a₁ a₂) {b : B.verts} :
    (strongProdSubgraph A B).coe.Reachable ⟨(a₁.1, b.1), a₁.2, b.2⟩
      ⟨(a₂.1, b.1), a₂.2, b.2⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hstep : (strongProdSubgraph A B).coe.Adj ⟨(x.1, b.1), x.2, b.2⟩
        ⟨(y.1, b.1), y.2, b.2⟩ :=
      (strongProdSubgraph_adj A B).mpr
        ⟨fun h ↦ A.coe.ne_of_adj hxy (Subtype.ext (congrArg Prod.fst h)),
          Or.inl hxy, Or.inr ⟨b.2, rfl⟩⟩
    exact hstep.reachable.trans ih

private lemma strongProdSubgraph_reachable_right {H : SimpleGraph V} {A B : H.Subgraph}
    (a : A.verts) {b₁ b₂ : B.verts} (w : B.coe.Walk b₁ b₂) :
    (strongProdSubgraph A B).coe.Reachable ⟨(a.1, b₁.1), a.2, b₁.2⟩
      ⟨(a.1, b₂.1), a.2, b₂.2⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hstep : (strongProdSubgraph A B).coe.Adj ⟨(a.1, x.1), a.2, x.2⟩
        ⟨(a.1, y.1), a.2, y.2⟩ :=
      (strongProdSubgraph_adj A B).mpr
        ⟨fun h ↦ B.coe.ne_of_adj hxy (Subtype.ext (congrArg Prod.snd h)),
          Or.inr ⟨a.2, rfl⟩, Or.inl hxy⟩
    exact hstep.reachable.trans ih

/-- The embedded strong product `strongProdSubgraph A B` is connected whenever `A` and `B` are. -/
theorem strongProdSubgraph_connected {H : SimpleGraph V} {A B : H.Subgraph}
    (hA : A.Connected) (hB : B.Connected) : (strongProdSubgraph A B).Connected := by
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  have : Nonempty (strongProdSubgraph A B).verts := ⟨⟨(a₀, b₀), ha₀, hb₀⟩⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  obtain ⟨w₁⟩ := hA.coe ⟨p.1.1, p.2.1⟩ ⟨q.1.1, q.2.1⟩
  obtain ⟨w₂⟩ := hB.coe ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩
  exact (strongProdSubgraph_reachable_left w₁).trans
    (strongProdSubgraph_reachable_right ⟨q.1.1, q.2.1⟩ w₂)

/-- Two-vertex witness subgraph `{(u₀, v₀), (v₀, u₀)}` in `H ⊠ H` for `thm:ssZero` when
`|V(H)| = 2` (`dmtcs-final.tex:530-538`). -/
def strongEdgePairSubgraph (H : SimpleGraph V) {u₀ v₀ : V} (huv : H.Adj u₀ v₀) :
    (H ⊠ H).Subgraph :=
  (H ⊠ H).subgraphOfAdj (v := (u₀, v₀)) (w := (v₀, u₀))
    (strongProd_adj.mpr ⟨fun h ↦ huv.ne (congrArg Prod.fst h), Or.inr huv, Or.inr huv.symm⟩)

theorem strongEdgePairSubgraph_def (H : SimpleGraph V) {u₀ v₀ : V} (huv : H.Adj u₀ v₀) :
    strongEdgePairSubgraph H huv =
      (H ⊠ H).subgraphOfAdj (v := (u₀, v₀)) (w := (v₀, u₀))
        (strongProd_adj.mpr
          ⟨fun h ↦ huv.ne (congrArg Prod.fst h), Or.inr huv, Or.inr huv.symm⟩) := by rfl

/-- For a 2-vertex connected graph `H` on `{u₀, v₀}`, `strongEdgePairSubgraph H huv` is
connected, edge-spans both factors, and keeps distance at least `1`. -/
theorem strongEdgePairSubgraph_spec {H : SimpleGraph V} (hH : H.Connected)
    {u₀ v₀ : V} (huv : H.Adj u₀ v₀) (hpair : ∀ x : V, x = u₀ ∨ x = v₀) :
    (strongEdgePairSubgraph H huv).Connected ∧
      Subgraph.EdgeSpansBothFactors (strongEdgePairSubgraph H huv) H ∧
      1 ≤ (strongEdgePairSubgraph H huv).projDistMin H := by
  let hadj : (H ⊠ H).Adj (u₀, v₀) (v₀, u₀) :=
    strongProd_adj.mpr ⟨fun h ↦ huv.ne (congrArg Prod.fst h), Or.inr huv, Or.inr huv.symm⟩
  let Z := strongEdgePairSubgraph H huv
  have hZeq : Z = (H ⊠ H).subgraphOfAdj hadj := strongEdgePairSubgraph_def H huv
  have hconn : Z.Connected := by
    have : Nonempty Z.verts := ⟨⟨(u₀, v₀), by simp [hZeq]⟩⟩
    refine ⟨⟨fun p q ↦ ?_⟩⟩
    have hedge : Z.coe.Adj ⟨(u₀, v₀), by simp [hZeq]⟩ ⟨(v₀, u₀), by simp [hZeq]⟩ := by
      simp [hZeq]
    have hto : ∀ r : Z.verts, Z.coe.Reachable ⟨(u₀, v₀), by simp [hZeq]⟩ r := by
      rintro ⟨r, hr⟩
      simp only [hZeq, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact Reachable.refl _
      · exact hedge.reachable
    exact (hto p).symm.trans (hto q)
  have hspan : Subgraph.EdgeSpansBothFactors Z H := by
    refine Subgraph.edgeSpansBothFactors_iff.mpr
      ⟨Subgraph.spansBothFactors_iff.mpr fun x ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases hpair x with rfl | rfl
      · exact ⟨⟨v₀, by simp [hZeq]⟩, ⟨v₀, by simp [hZeq]⟩⟩
      · exact ⟨⟨u₀, by simp [hZeq]⟩, ⟨u₀, by simp [hZeq]⟩⟩
    · have hZadj : Z.Adj (u₀, v₀) (v₀, u₀) := by simp [hZeq]
      rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
      · exact absurd rfl (H.ne_of_adj hab)
      · exact ⟨(a, b), (b, a), hZadj, rfl, rfl⟩
      · exact ⟨(a, b), (b, a), hZadj.symm, rfl, rfl⟩
      · exact absurd rfl (H.ne_of_adj hab)
    · have hZadj : Z.Adj (u₀, v₀) (v₀, u₀) := by simp [hZeq]
      rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
      · exact absurd rfl (H.ne_of_adj hab)
      · exact ⟨(b, a), (a, b), hZadj.symm, rfl, rfl⟩
      · exact ⟨(b, a), (a, b), hZadj, rfl, rfl⟩
      · exact absurd rfl (H.ne_of_adj hab)
  have hmin : 1 ≤ Z.projDistMin H := by
    rw [Subgraph.le_projDistMin_iff hconn.nonempty]
    intro p hp
    simp only [hZeq, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact (hH u₀ v₀).pos_dist_of_ne huv.ne
    · exact (hH v₀ u₀).pos_dist_of_ne huv.ne.symm
  exact ⟨hconn, hspan, hmin⟩

/-- Explicit `fig:sketch1` subgraph `Z` of `H ⊠ H` (`dmtcs-final.tex:540-557`) built from an edge
`G = subgraphOfAdj huv`, the components of `H - G` (`subgraphDiff H G`), and the neighbor-bridge
edges `U_i = N(u₀) ∩ V(H_i)` and `V_i = N(v₀) ∩ V(H_i)`. -/
def strongBridgeSubgraph (H : SimpleGraph V) {u₀ v₀ : V} (huv : H.Adj u₀ v₀) :
    (H ⊠ H).Subgraph :=
  let G := H.subgraphOfAdj huv
  let D := subgraphDiff H G
  let HC (C : D.coe.ConnectedComponent) : H.Subgraph := C.toSubgraph.map D.hom
  let Z1 := ⨆ C : D.coe.ConnectedComponent, strongProdSubgraph (HC C) G
  let Z2 := ⨆ C : D.coe.ConnectedComponent, strongProdSubgraph G (HC C)
  let Z0 := (H ⊠ H).subgraphOfAdj (v := (u₀, v₀)) (w := (v₀, u₀))
    (strongProd_adj.mpr ⟨fun h ↦ huv.ne (congrArg Prod.fst h), Or.inr huv, Or.inr huv.symm⟩)
  let ZU1 := ⨆ x : {x : V // x ∈ H.neighborSet u₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (v := (x.1, v₀)) (w := (u₀, v₀)) (strongProd_adj.mpr
      ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
        (by rw [show x.1 = u₀ from congrArg Prod.fst h]; exact Set.mem_insert u₀ _),
        Or.inr x.2.1.symm, Or.inl rfl⟩)
  let ZV1 := ⨆ x : {x : V // x ∈ H.neighborSet v₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (v := (x.1, u₀)) (w := (v₀, u₀)) (strongProd_adj.mpr
      ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
        (by rw [show x.1 = v₀ from congrArg Prod.fst h]; exact Set.mem_insert_of_mem u₀ rfl),
        Or.inr x.2.1.symm, Or.inl rfl⟩)
  let ZU2 := ⨆ x : {x : V // x ∈ H.neighborSet u₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (v := (v₀, x.1)) (w := (v₀, u₀)) (strongProd_adj.mpr
      ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
        (by rw [show x.1 = u₀ from congrArg Prod.snd h]; exact Set.mem_insert u₀ _),
        Or.inl rfl, Or.inr x.2.1.symm⟩)
  let ZV2 := ⨆ x : {x : V // x ∈ H.neighborSet v₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (v := (u₀, x.1)) (w := (u₀, v₀)) (strongProd_adj.mpr
      ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
        (by rw [show x.1 = v₀ from congrArg Prod.snd h]; exact Set.mem_insert_of_mem u₀ rfl),
        Or.inl rfl, Or.inr x.2.1.symm⟩)
  Z1 ⊔ Z2 ⊔ Z0 ⊔ ZU1 ⊔ ZV1 ⊔ ZU2 ⊔ ZV2

private lemma subgraphOfAdj_connected_pair {W : Type*} {P : SimpleGraph W}
    {a b : W} (hab : P.Adj a b) : (P.subgraphOfAdj hab).Connected := by
  have : Nonempty (P.subgraphOfAdj hab).verts := ⟨⟨a, by simp⟩⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  have hedge : (P.subgraphOfAdj hab).coe.Adj ⟨a, by simp⟩ ⟨b, by simp⟩ :=
    P.subgraphOfAdj_adj_self hab
  have hto : ∀ r : (P.subgraphOfAdj hab).verts,
      (P.subgraphOfAdj hab).coe.Reachable ⟨a, by simp⟩ r := by
    rintro ⟨r, hr⟩
    simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Reachable.refl _
    · exact hedge.reachable
  exact (hto p).symm.trans (hto q)

private lemma mem_verts_iSup_iff {W : Type*} {P : SimpleGraph W} {ι : Type*}
    (F : ι → P.Subgraph) {p : W} :
    p ∈ (⨆ i, F i).verts ↔ ∃ i, p ∈ (F i).verts := by
  simp [iSup, Subgraph.verts_sSup]

private lemma subgraphDiff_walk_reachable {W : Type*} {P : SimpleGraph W} (G : P.Subgraph)
    {a b : W} (q : P.Walk a b) (hq : ∀ z ∈ q.support, z ∉ G.verts)
    (ha : a ∈ (subgraphDiff P G).verts) (hb : b ∈ (subgraphDiff P G).verts) :
    (subgraphDiff P G).coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q' ih =>
    have hy : y ∈ (subgraphDiff P G).verts :=
      (subgraphDiff_verts P G).symm ▸ hq y (List.mem_cons_of_mem x q'.start_mem_support)
    have hadj : (subgraphDiff P G).coe.Adj ⟨x, ha⟩ ⟨y, hy⟩ :=
      (subgraphDiff_adj P G).mpr ⟨hq x List.mem_cons_self,
        hq y (List.mem_cons_of_mem x q'.start_mem_support), hxy⟩
    exact hadj.reachable.trans (ih (fun w hw ↦ hq w (List.mem_cons_of_mem x hw)) hy hb)

private lemma strongBridgeSubgraph_component_has_boundary {H : SimpleGraph V}
    (hH : H.Connected) {u₀ v₀ : V} (huv : H.Adj u₀ v₀)
    (C : (subgraphDiff H (H.subgraphOfAdj huv)).coe.ConnectedComponent) :
    ∃ x ∈ (C.toSubgraph.map (subgraphDiff H (H.subgraphOfAdj huv)).hom).verts,
      x ∈ (H.neighborSet u₀ ∩
          (C.toSubgraph.map (subgraphDiff H (H.subgraphOfAdj huv)).hom).verts) ∪
        (H.neighborSet v₀ ∩
          (C.toSubgraph.map (subgraphDiff H (H.subgraphOfAdj huv)).hom).verts) := by
  let G := H.subgraphOfAdj huv
  let D := subgraphDiff H G
  have hcomp : IsComponentSubgraph D.coe C.toSubgraph :=
    (isComponentSubgraph_iff_exists_connectedComponent (H := D.coe)).mpr ⟨C, rfl⟩
  obtain ⟨w, hwC⟩ := ((isComponentSubgraph_iff _).mp hcomp).1.nonempty
  obtain ⟨p⟩ := hH w.1 u₀
  have hw_not : w.1 ∉ G.verts := by simpa [D] using w.2
  have hu_mem : u₀ ∈ G.verts := Set.mem_insert u₀ _
  obtain ⟨x, y, hxD_not, hyG, hxy, q, hq⟩ := exists_boundary_walk G.verts p hw_not hu_mem
  have hxD : x ∈ D.verts := (subgraphDiff_verts H G).symm ▸ hxD_not
  have hreach_D : D.coe.Reachable w ⟨x, hxD⟩ :=
    subgraphDiff_walk_reachable G q hq w.2 hxD
  have hxC : (⟨x, hxD⟩ : D.verts) ∈ C.supp := by
    have hCw : C = D.coe.connectedComponentMk w := by
      have hw' : w ∈ C.supp := hwC
      rw [ConnectedComponent.mem_supp_iff] at hw'
      exact hw'.symm
    rw [hCw, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hreach_D.symm
  have hxmap : x ∈ (C.toSubgraph.map D.hom).verts := ⟨⟨x, hxD⟩, hxC, rfl⟩
  rcases hyG with rfl | hyG'
  · exact ⟨x, hxmap, Or.inl ⟨hxy.symm, hxmap⟩⟩
  · have hy_eq : y = v₀ := hyG'
    subst hy_eq
    exact ⟨x, hxmap, Or.inr ⟨hxy.symm, hxmap⟩⟩

/-- For `2 < Nat.card V`, the explicit `fig:sketch1` subgraph `strongBridgeSubgraph H huv` has
at least one component of `H - G`, is connected, edge-spans both factors, and satisfies
`1 ≤ Z.projDistMin H` (`dmtcs-final.tex:540-627`). -/
theorem strongBridgeSubgraph_spec [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (hcard : 2 < Nat.card V) {u₀ v₀ : V} (huv : H.Adj u₀ v₀) :
    Nonempty (subgraphDiff H (H.subgraphOfAdj huv)).coe.ConnectedComponent ∧
      (∀ C : (subgraphDiff H (H.subgraphOfAdj huv)).coe.ConnectedComponent,
        IsComponentSubgraph (subgraphDiff H (H.subgraphOfAdj huv)).coe C.toSubgraph) ∧
      (strongBridgeSubgraph H huv).Connected ∧
      Subgraph.EdgeSpansBothFactors (strongBridgeSubgraph H huv) H ∧
      1 ≤ (strongBridgeSubgraph H huv).projDistMin H := by
  let G := H.subgraphOfAdj huv
  let D := subgraphDiff H G
  let HC (C : D.coe.ConnectedComponent) : H.Subgraph := C.toSubgraph.map D.hom
  let Z1 : (H ⊠ H).Subgraph := ⨆ C : D.coe.ConnectedComponent, strongProdSubgraph (HC C) G
  let Z2 : (H ⊠ H).Subgraph := ⨆ C : D.coe.ConnectedComponent, strongProdSubgraph G (HC C)
  let hadj_core : (H ⊠ H).Adj (u₀, v₀) (v₀, u₀) :=
    strongProd_adj.mpr ⟨fun h ↦ huv.ne (congrArg Prod.fst h), Or.inr huv, Or.inr huv.symm⟩
  let Z0 : (H ⊠ H).Subgraph := (H ⊠ H).subgraphOfAdj hadj_core
  let adjU1 (x : {x : V // x ∈ H.neighborSet u₀ ∧ x ∈ D.verts}) :
      (H ⊠ H).Adj (x.1, v₀) (u₀, v₀) :=
    strongProd_adj.mpr ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
      (by rw [show x.1 = u₀ from congrArg Prod.fst h]; exact Set.mem_insert u₀ _),
      Or.inr x.2.1.symm, Or.inl rfl⟩
  let adjV1 (x : {x : V // x ∈ H.neighborSet v₀ ∧ x ∈ D.verts}) :
      (H ⊠ H).Adj (x.1, u₀) (v₀, u₀) :=
    strongProd_adj.mpr ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
      (by rw [show x.1 = v₀ from congrArg Prod.fst h]; exact Set.mem_insert_of_mem u₀ rfl),
      Or.inr x.2.1.symm, Or.inl rfl⟩
  let adjU2 (x : {x : V // x ∈ H.neighborSet u₀ ∧ x ∈ D.verts}) :
      (H ⊠ H).Adj (v₀, x.1) (v₀, u₀) :=
    strongProd_adj.mpr ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
      (by rw [show x.1 = u₀ from congrArg Prod.snd h]; exact Set.mem_insert u₀ _),
      Or.inl rfl, Or.inr x.2.1.symm⟩
  let adjV2 (x : {x : V // x ∈ H.neighborSet v₀ ∧ x ∈ D.verts}) :
      (H ⊠ H).Adj (u₀, x.1) (u₀, v₀) :=
    strongProd_adj.mpr ⟨fun h ↦ (by simpa [D] using x.2.2 : x.1 ∉ G.verts)
      (by rw [show x.1 = v₀ from congrArg Prod.snd h]; exact Set.mem_insert_of_mem u₀ rfl),
      Or.inl rfl, Or.inr x.2.1.symm⟩
  let ZU1 : (H ⊠ H).Subgraph := ⨆ x : {x : V // x ∈ H.neighborSet u₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (adjU1 x)
  let ZV1 : (H ⊠ H).Subgraph := ⨆ x : {x : V // x ∈ H.neighborSet v₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (adjV1 x)
  let ZU2 : (H ⊠ H).Subgraph := ⨆ x : {x : V // x ∈ H.neighborSet u₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (adjU2 x)
  let ZV2 : (H ⊠ H).Subgraph := ⨆ x : {x : V // x ∈ H.neighborSet v₀ ∧ x ∈ D.verts},
    (H ⊠ H).subgraphOfAdj (adjV2 x)
  let Z := strongBridgeSubgraph H huv
  have hZ_def : Z = Z1 ⊔ Z2 ⊔ Z0 ⊔ ZU1 ⊔ ZV1 ⊔ ZU2 ⊔ ZV2 := rfl
  have hDne : D.verts.Nonempty := by
    by_contra hde
    rw [Set.not_nonempty_iff_eq_empty] at hde
    have hsub : Set.univ ⊆ ({u₀, v₀} : Set V) := fun x _ ↦ by
      by_contra hx
      have hxm : x ∈ D.verts := (subgraphDiff_verts H G).symm ▸ hx
      rw [hde] at hxm
      exact hxm
    have hle : Nat.card V ≤ 2 := by
      classical
      have : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]
      have hcard_pair : Fintype.card ({u₀, v₀} : Set V) ≤ 2 := by
        calc Fintype.card ({u₀, v₀} : Set V)
            = ({u₀, v₀} : Finset V).card := by simp
          _ ≤ 2 := Finset.card_le_two
      exact (Fintype.card_le_of_injective
        (fun x : V ↦ (⟨x, hsub (Set.mem_univ x)⟩ : ({u₀, v₀} : Set V)))
        fun _ _ h ↦ congrArg Subtype.val h).trans hcard_pair
    omega
  obtain ⟨w₀, hw₀⟩ := hDne
  have hCne : Nonempty D.coe.ConnectedComponent := ⟨D.coe.connectedComponentMk ⟨w₀, hw₀⟩⟩
  have hcomp : ∀ C : D.coe.ConnectedComponent, IsComponentSubgraph D.coe C.toSubgraph :=
    fun C ↦ (isComponentSubgraph_iff_exists_connectedComponent (H := D.coe)).mpr ⟨C, rfl⟩
  have hGconn : G.Connected := subgraphOfAdj_connected_pair huv
  have hHCconn : ∀ C : D.coe.ConnectedComponent, (HC C).Connected := fun C ↦ by
    have : Nonempty (HC C).verts := by
      obtain ⟨w, hw⟩ := ((isComponentSubgraph_iff _).mp (hcomp C)).1.nonempty
      exact ⟨⟨w.1, w, hw, rfl⟩⟩
    let φ : C.toSubgraph.coe →g (HC C).coe :=
      ⟨fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩, fun hadj ↦ ⟨_, _, hadj, rfl, rfl⟩⟩
    refine ⟨⟨?_⟩⟩
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    exact (((isComponentSubgraph_iff _).mp (hcomp C)).1.coe ⟨x, hx⟩ ⟨y, hy⟩).map φ
  have hZ0_le : Z0 ≤ Z := by
    rw [hZ_def]
    exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have hu0v0_Z : (u₀, v₀) ∈ Z.verts := hZ0_le.1 (by dsimp only [Z0]; simp)
  have hv0u0_Z : (v₀, u₀) ∈ Z.verts := hZ0_le.1 (by dsimp only [Z0]; simp)
  have hedge_core_Z : Z.Adj (u₀, v₀) (v₀, u₀) :=
    hZ0_le.2 ((H ⊠ H).subgraphOfAdj_adj_self hadj_core)
  have hZ1_le : ∀ C : D.coe.ConnectedComponent, strongProdSubgraph (HC C) G ≤ Z := fun C ↦ by
    rw [hZ_def]
    exact (le_iSup (fun C' ↦ strongProdSubgraph (HC C') G) C).trans
      (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans
        (le_sup_left.trans (le_sup_left.trans le_sup_left)))))
  have hZ2_le : ∀ C : D.coe.ConnectedComponent, strongProdSubgraph G (HC C) ≤ Z := fun C ↦ by
    rw [hZ_def]
    exact (le_iSup (fun C' ↦ strongProdSubgraph G (HC C')) C).trans
      (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans
        (le_sup_left.trans (le_sup_left.trans le_sup_left)))))
  have hZU1_adj : ∀ x : V, x ∈ H.neighborSet u₀ → x ∈ D.verts → Z.Adj (x, v₀) (u₀, v₀) :=
    fun x hxu hxD ↦ by
      have hle : ZU1 ≤ Z := by
        rw [hZ_def]
        exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
      have hsub : (H ⊠ H).subgraphOfAdj (adjU1 ⟨x, hxu, hxD⟩) ≤ ZU1 :=
        le_iSup (fun y ↦ (H ⊠ H).subgraphOfAdj (adjU1 y)) ⟨x, hxu, hxD⟩
      exact (hsub.trans hle).2 ((H ⊠ H).subgraphOfAdj_adj_self _)
  have hZV1_adj : ∀ x : V, x ∈ H.neighborSet v₀ → x ∈ D.verts → Z.Adj (x, u₀) (v₀, u₀) :=
    fun x hxv hxD ↦ by
      have hle : ZV1 ≤ Z := by
        rw [hZ_def]
        exact le_sup_right.trans (le_sup_left.trans le_sup_left)
      have hsub : (H ⊠ H).subgraphOfAdj (adjV1 ⟨x, hxv, hxD⟩) ≤ ZV1 :=
        le_iSup (fun y ↦ (H ⊠ H).subgraphOfAdj (adjV1 y)) ⟨x, hxv, hxD⟩
      exact (hsub.trans hle).2 ((H ⊠ H).subgraphOfAdj_adj_self _)
  have hZU2_adj : ∀ x : V, x ∈ H.neighborSet u₀ → x ∈ D.verts → Z.Adj (v₀, x) (v₀, u₀) :=
    fun x hxu hxD ↦ by
      have hle : ZU2 ≤ Z := by
        rw [hZ_def]
        exact le_sup_right.trans le_sup_left
      have hsub : (H ⊠ H).subgraphOfAdj (adjU2 ⟨x, hxu, hxD⟩) ≤ ZU2 :=
        le_iSup (fun y ↦ (H ⊠ H).subgraphOfAdj (adjU2 y)) ⟨x, hxu, hxD⟩
      exact (hsub.trans hle).2 ((H ⊠ H).subgraphOfAdj_adj_self _)
  have hZV2_adj : ∀ x : V, x ∈ H.neighborSet v₀ → x ∈ D.verts → Z.Adj (u₀, x) (u₀, v₀) :=
    fun x hxv hxD ↦ by
      have hle : ZV2 ≤ Z := by
        rw [hZ_def]
        exact le_sup_right
      have hsub : (H ⊠ H).subgraphOfAdj (adjV2 ⟨x, hxv, hxD⟩) ≤ ZV2 :=
        le_iSup (fun y ↦ (H ⊠ H).subgraphOfAdj (adjV2 y)) ⟨x, hxv, hxD⟩
      exact (hsub.trans hle).2 ((H ⊠ H).subgraphOfAdj_adj_self _)
  have hHC_D : ∀ {C : D.coe.ConnectedComponent} {x : V}, x ∈ (HC C).verts → x ∈ D.verts := by
    rintro C x ⟨w, _, rfl⟩
    exact w.2
  have hconn : Z.Connected := by
    refine subgraph_connected_of_le_base (subgraphOfAdj_connected_pair hadj_core) hZ0_le ?_
    rintro ⟨p, hp⟩
    have hcore_adj : Z.Adj (v₀, u₀) (u₀, v₀) := hedge_core_Z.symm
    have hcore_reach : Z.coe.Reachable ⟨(v₀, u₀), hv0u0_Z⟩ ⟨(u₀, v₀), hu0v0_Z⟩ :=
      ⟨Walk.cons (v := (⟨(u₀, v₀), hu0v0_Z⟩ : Z.verts)) hcore_adj .nil⟩
    simp only [hZ_def, Subgraph.verts_sup, Set.mem_union] at hp
    rcases hp with (((((hp1 | hp2) | hp0) | hpu1) | hpv1) | hpu2) | hpv2
    · rw [mem_verts_iSup_iff] at hp1
      obtain ⟨C, hpC⟩ := hp1
      obtain ⟨x, hxHC, hxb⟩ := strongBridgeSubgraph_component_has_boundary hH huv C
      have hxD : x ∈ D.verts := hHC_D hxHC
      have hp_eq : Z.coe.Reachable ⟨(u₀, v₀), hu0v0_Z⟩ ⟨p, hp⟩ := by
        rcases hxb with ⟨hxu, _⟩ | ⟨hxv, _⟩
        · have hadj1 : Z.Adj (u₀, v₀) (x, v₀) := (hZU1_adj x hxu hxD).symm
          let w : Z.verts := ⟨(x, v₀), (hZ1_le C).1 ⟨hxHC, Set.mem_insert_of_mem u₀ rfl⟩⟩
          have h1 : Z.coe.Reachable ⟨(u₀, v₀), hu0v0_Z⟩ w :=
            ⟨Walk.cons (v := w) hadj1 .nil⟩
          have h2 : Z.coe.Reachable w ⟨p, hp⟩ :=
            ((strongProdSubgraph_connected (hHCconn C) hGconn).coe
              ⟨(x, v₀), hxHC, Set.mem_insert_of_mem u₀ rfl⟩ ⟨p, hpC⟩).map
              (Subgraph.inclusion (hZ1_le C))
          exact h1.trans h2
        · have hadj1 : Z.Adj (v₀, u₀) (x, u₀) := (hZV1_adj x hxv hxD).symm
          let w : Z.verts := ⟨(x, u₀), (hZ1_le C).1 ⟨hxHC, Set.mem_insert u₀ _⟩⟩
          have h1 : Z.coe.Reachable ⟨(u₀, v₀), hu0v0_Z⟩ w :=
            hcore_reach.symm.trans ⟨Walk.cons (v := w) hadj1 .nil⟩
          have h2 : Z.coe.Reachable w ⟨p, hp⟩ :=
            ((strongProdSubgraph_connected (hHCconn C) hGconn).coe
              ⟨(x, u₀), hxHC, Set.mem_insert u₀ _⟩ ⟨p, hpC⟩).map
              (Subgraph.inclusion (hZ1_le C))
          exact h1.trans h2
      exact ⟨⟨(u₀, v₀), by simp⟩, hp_eq⟩
    · rw [mem_verts_iSup_iff] at hp2
      obtain ⟨C, hpC⟩ := hp2
      obtain ⟨x, hxHC, hxb⟩ := strongBridgeSubgraph_component_has_boundary hH huv C
      have hxD : x ∈ D.verts := hHC_D hxHC
      have hp_eq : Z.coe.Reachable ⟨(u₀, v₀), hu0v0_Z⟩ ⟨p, hp⟩ := by
        rcases hxb with ⟨hxu, _⟩ | ⟨hxv, _⟩
        · have hadj1 : Z.Adj (v₀, u₀) (v₀, x) := (hZU2_adj x hxu hxD).symm
          let w : Z.verts := ⟨(v₀, x), (hZ2_le C).1 ⟨Set.mem_insert_of_mem u₀ rfl, hxHC⟩⟩
          have h1 : Z.coe.Reachable ⟨(u₀, v₀), hu0v0_Z⟩ w :=
            hcore_reach.symm.trans ⟨Walk.cons (v := w) hadj1 .nil⟩
          have h2 : Z.coe.Reachable w ⟨p, hp⟩ :=
            ((strongProdSubgraph_connected hGconn (hHCconn C)).coe
              ⟨(v₀, x), Set.mem_insert_of_mem u₀ rfl, hxHC⟩ ⟨p, hpC⟩).map
              (Subgraph.inclusion (hZ2_le C))
          exact h1.trans h2
        · have hadj1 : Z.Adj (u₀, v₀) (u₀, x) := (hZV2_adj x hxv hxD).symm
          let w : Z.verts := ⟨(u₀, x), (hZ2_le C).1 ⟨Set.mem_insert u₀ _, hxHC⟩⟩
          have h1 : Z.coe.Reachable ⟨(u₀, v₀), hu0v0_Z⟩ w :=
            ⟨Walk.cons (v := w) hadj1 .nil⟩
          have h2 : Z.coe.Reachable w ⟨p, hp⟩ :=
            ((strongProdSubgraph_connected hGconn (hHCconn C)).coe
              ⟨(u₀, x), Set.mem_insert u₀ _, hxHC⟩ ⟨p, hpC⟩).map
              (Subgraph.inclusion (hZ2_le C))
          exact h1.trans h2
      exact ⟨⟨(u₀, v₀), by simp⟩, hp_eq⟩
    · exact ⟨⟨p, hp0⟩, Reachable.refl _⟩
    · rw [mem_verts_iSup_iff] at hpu1
      obtain ⟨⟨x, hxu, hxD⟩, hpx⟩ := hpu1
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · have hadj1 : Z.Adj (u₀, v₀) (x, v₀) := (hZU1_adj x hxu hxD).symm
        refine ⟨⟨(u₀, v₀), by simp⟩, ?_⟩
        exact ⟨Walk.cons (v := (⟨(x, v₀), hp⟩ : Z.verts)) hadj1 .nil⟩
      · exact ⟨⟨(u₀, v₀), by simp⟩, Reachable.refl _⟩
    · rw [mem_verts_iSup_iff] at hpv1
      obtain ⟨⟨x, hxv, hxD⟩, hpx⟩ := hpv1
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · have hadj1 : Z.Adj (v₀, u₀) (x, u₀) := (hZV1_adj x hxv hxD).symm
        refine ⟨⟨(u₀, v₀), by simp⟩, hcore_reach.symm.trans ?_⟩
        exact ⟨Walk.cons (v := (⟨(x, u₀), hp⟩ : Z.verts)) hadj1 .nil⟩
      · exact ⟨⟨(v₀, u₀), by simp⟩, Reachable.refl _⟩
    · rw [mem_verts_iSup_iff] at hpu2
      obtain ⟨⟨x, hxu, hxD⟩, hpx⟩ := hpu2
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · have hadj1 : Z.Adj (v₀, u₀) (v₀, x) := (hZU2_adj x hxu hxD).symm
        refine ⟨⟨(u₀, v₀), by simp⟩, hcore_reach.symm.trans ?_⟩
        exact ⟨Walk.cons (v := (⟨(v₀, x), hp⟩ : Z.verts)) hadj1 .nil⟩
      · exact ⟨⟨(v₀, u₀), by simp⟩, Reachable.refl _⟩
    · rw [mem_verts_iSup_iff] at hpv2
      obtain ⟨⟨x, hxv, hxD⟩, hpx⟩ := hpv2
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · have hadj1 : Z.Adj (u₀, v₀) (u₀, x) := (hZV2_adj x hxv hxD).symm
        refine ⟨⟨(u₀, v₀), by simp⟩, ?_⟩
        exact ⟨Walk.cons (v := (⟨(u₀, x), hp⟩ : Z.verts)) hadj1 .nil⟩
      · exact ⟨⟨(u₀, v₀), by simp⟩, Reachable.refl _⟩
  have hspan : Subgraph.EdgeSpansBothFactors Z H := by
    refine Subgraph.edgeSpansBothFactors_iff.mpr
      ⟨Subgraph.spansBothFactors_iff.mpr fun a ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases haG : a ∈ G.verts
      · rcases haG with ha_eq | ha_eq
        · exact ⟨⟨v₀, ha_eq.symm ▸ hu0v0_Z⟩, ⟨v₀, ha_eq.symm ▸ hv0u0_Z⟩⟩
        · have ha_v0 : a = v₀ := ha_eq
          exact ⟨⟨u₀, ha_v0.symm ▸ hv0u0_Z⟩, ⟨u₀, ha_v0.symm ▸ hu0v0_Z⟩⟩
      · have haD : a ∈ D.verts := (subgraphDiff_verts H G).symm ▸ haG
        let C := D.coe.connectedComponentMk ⟨a, haD⟩
        have haHC : a ∈ (HC C).verts := ⟨⟨a, haD⟩, rfl, rfl⟩
        exact ⟨⟨u₀, (hZ1_le C).1 ⟨haHC, Set.mem_insert u₀ _⟩⟩,
          ⟨u₀, (hZ2_le C).1 ⟨Set.mem_insert u₀ _, haHC⟩⟩⟩
    · by_cases haG : a ∈ G.verts <;> by_cases hbG : b ∈ G.verts
      · rcases haG with ha_eq | ha_eq <;> rcases hbG with hb_eq | hb_eq
        · exact absurd (ha_eq.trans hb_eq.symm) (H.ne_of_adj hab)
        · have hb_v0 : b = v₀ := hb_eq
          exact ⟨(u₀, v₀), (v₀, u₀), hedge_core_Z, ha_eq.symm, hb_v0.symm⟩
        · have ha_v0 : a = v₀ := ha_eq
          exact ⟨(v₀, u₀), (u₀, v₀), hedge_core_Z.symm, ha_v0.symm, hb_eq.symm⟩
        · exact absurd (ha_eq.trans (hb_eq : b = v₀).symm) (H.ne_of_adj hab)
      · have hbD : b ∈ D.verts := (subgraphDiff_verts H G).symm ▸ hbG
        rcases haG with ha_eq | ha_eq
        · exact ⟨(u₀, v₀), (b, v₀), (hZU1_adj b (ha_eq ▸ hab) hbD).symm, ha_eq.symm, rfl⟩
        · have ha_v0 : a = v₀ := ha_eq
          exact ⟨(v₀, u₀), (b, u₀), (hZV1_adj b (ha_v0 ▸ hab) hbD).symm, ha_v0.symm, rfl⟩
      · have haD : a ∈ D.verts := (subgraphDiff_verts H G).symm ▸ haG
        rcases hbG with hb_eq | hb_eq
        · exact ⟨(a, v₀), (u₀, v₀), hZU1_adj a (hb_eq ▸ hab.symm) haD, rfl, hb_eq.symm⟩
        · have hb_v0 : b = v₀ := hb_eq
          exact ⟨(a, u₀), (v₀, u₀), hZV1_adj a (hb_v0 ▸ hab.symm) haD, rfl, hb_v0.symm⟩
      · have haD : a ∈ D.verts := (subgraphDiff_verts H G).symm ▸ haG
        have hbD : b ∈ D.verts := (subgraphDiff_verts H G).symm ▸ hbG
        let C := D.coe.connectedComponentMk ⟨a, haD⟩
        have hadjD : D.coe.Adj ⟨a, haD⟩ ⟨b, hbD⟩ :=
          (subgraphDiff_adj H G).mpr ⟨haG, hbG, hab⟩
        have haC : (⟨a, haD⟩ : D.verts) ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]
        have hbC : (⟨b, hbD⟩ : D.verts) ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
          exact hadjD.reachable.symm
        have habHC : (HC C).Adj a b := ⟨⟨a, haD⟩, ⟨b, hbD⟩, ⟨haC, hbC, hadjD⟩, rfl, rfl⟩
        refine ⟨(a, u₀), (b, u₀), (hZ1_le C).2 ?_, rfl, rfl⟩
        exact (strongProdSubgraph_adj (HC C) G).mpr
          ⟨fun h ↦ H.ne_of_adj hab (congrArg Prod.fst h), Or.inl habHC,
            Or.inr ⟨Set.mem_insert u₀ _, rfl⟩⟩
    · by_cases haG : a ∈ G.verts <;> by_cases hbG : b ∈ G.verts
      · rcases haG with ha_eq | ha_eq <;> rcases hbG with hb_eq | hb_eq
        · exact absurd (ha_eq.trans hb_eq.symm) (H.ne_of_adj hab)
        · have hb_v0 : b = v₀ := hb_eq
          exact ⟨(v₀, u₀), (u₀, v₀), hedge_core_Z.symm, ha_eq.symm, hb_v0.symm⟩
        · have ha_v0 : a = v₀ := ha_eq
          exact ⟨(u₀, v₀), (v₀, u₀), hedge_core_Z, ha_v0.symm, hb_eq.symm⟩
        · exact absurd (ha_eq.trans (hb_eq : b = v₀).symm) (H.ne_of_adj hab)
      · have hbD : b ∈ D.verts := (subgraphDiff_verts H G).symm ▸ hbG
        rcases haG with ha_eq | ha_eq
        · exact ⟨(v₀, u₀), (v₀, b), (hZU2_adj b (ha_eq ▸ hab) hbD).symm, ha_eq.symm, rfl⟩
        · have ha_v0 : a = v₀ := ha_eq
          exact ⟨(u₀, v₀), (u₀, b), (hZV2_adj b (ha_v0 ▸ hab) hbD).symm, ha_v0.symm, rfl⟩
      · have haD : a ∈ D.verts := (subgraphDiff_verts H G).symm ▸ haG
        rcases hbG with hb_eq | hb_eq
        · exact ⟨(v₀, a), (v₀, u₀), hZU2_adj a (hb_eq ▸ hab.symm) haD, rfl, hb_eq.symm⟩
        · have hb_v0 : b = v₀ := hb_eq
          exact ⟨(u₀, a), (u₀, v₀), hZV2_adj a (hb_v0 ▸ hab.symm) haD, rfl, hb_v0.symm⟩
      · have haD : a ∈ D.verts := (subgraphDiff_verts H G).symm ▸ haG
        have hbD : b ∈ D.verts := (subgraphDiff_verts H G).symm ▸ hbG
        let C := D.coe.connectedComponentMk ⟨a, haD⟩
        have hadjD : D.coe.Adj ⟨a, haD⟩ ⟨b, hbD⟩ :=
          (subgraphDiff_adj H G).mpr ⟨haG, hbG, hab⟩
        have haC : (⟨a, haD⟩ : D.verts) ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]
        have hbC : (⟨b, hbD⟩ : D.verts) ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
          exact hadjD.reachable.symm
        have habHC : (HC C).Adj a b := ⟨⟨a, haD⟩, ⟨b, hbD⟩, ⟨haC, hbC, hadjD⟩, rfl, rfl⟩
        refine ⟨(u₀, a), (u₀, b), (hZ2_le C).2 ?_, rfl, rfl⟩
        exact (strongProdSubgraph_adj G (HC C)).mpr
          ⟨fun h ↦ H.ne_of_adj hab (congrArg Prod.snd h),
            Or.inr ⟨Set.mem_insert u₀ _, rfl⟩, Or.inl habHC⟩
  have hne_diag : ∀ p ∈ Z.verts, p.1 ≠ p.2 := by
    intro p hp
    simp only [hZ_def, Subgraph.verts_sup, Set.mem_union] at hp
    rcases hp with (((((hp1 | hp2) | hp0) | hpu1) | hpv1) | hpu2) | hpv2
    · rw [mem_verts_iSup_iff] at hp1
      obtain ⟨C, hpC⟩ := hp1
      intro heq
      have hp1G : p.1 ∉ G.verts := by simpa [D] using hHC_D hpC.1
      exact hp1G (heq ▸ hpC.2)
    · rw [mem_verts_iSup_iff] at hp2
      obtain ⟨C, hpC⟩ := hp2
      intro heq
      have hp2G : p.2 ∉ G.verts := by simpa [D] using hHC_D hpC.2
      exact hp2G (heq.symm ▸ hpC.1)
    · simp only [Z0, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp0
      rcases hp0 with rfl | rfl
      · exact huv.ne
      · exact huv.ne.symm
    · rw [mem_verts_iSup_iff] at hpu1
      obtain ⟨⟨x, _, hxD⟩, hpx⟩ := hpu1
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · intro heq
        change x = v₀ at heq
        exact (by simpa [D] using hxD : x ∉ G.verts) (heq ▸ Set.mem_insert_of_mem u₀ rfl)
      · exact huv.ne
    · rw [mem_verts_iSup_iff] at hpv1
      obtain ⟨⟨x, _, hxD⟩, hpx⟩ := hpv1
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · intro heq
        change x = u₀ at heq
        exact (by simpa [D] using hxD : x ∉ G.verts) (heq ▸ Set.mem_insert u₀ _)
      · exact huv.ne.symm
    · rw [mem_verts_iSup_iff] at hpu2
      obtain ⟨⟨x, _, hxD⟩, hpx⟩ := hpu2
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · intro heq
        change v₀ = x at heq
        exact (by simpa [D] using hxD : x ∉ G.verts) (heq ▸ Set.mem_insert_of_mem u₀ rfl)
      · exact huv.ne.symm
    · rw [mem_verts_iSup_iff] at hpv2
      obtain ⟨⟨x, _, hxD⟩, hpx⟩ := hpv2
      simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpx
      rcases hpx with rfl | rfl
      · intro heq
        change u₀ = x at heq
        exact (by simpa [D] using hxD : x ∉ G.verts) (heq ▸ Set.mem_insert u₀ _)
      · exact huv.ne
  have hmin : 1 ≤ Z.projDistMin H := by
    rw [Subgraph.le_projDistMin_iff hconn.nonempty]
    intro p hp
    exact (hH p.1 p.2).pos_dist_of_ne (hne_diag p hp)
  exact ⟨hCne, hcomp, hconn, hspan, hmin⟩

/-- Every finite connected nontrivial graph has strong edge span at least `1`. -/
theorem one_le_strongEdgeSpan_of_nontrivial [Finite V] [Nontrivial V] {H : SimpleGraph V}
    (hH : H.Connected) : 1 ≤ strongEdgeSpan H := by
  obtain ⟨u₀⟩ := hH.nonempty
  obtain ⟨v₀, huv⟩ := exists_adj_of_connected_nontrivial hH u₀
  have hcard1 : 1 < Nat.card V := by
    rw [← not_le]
    intro hle
    have := Finite.card_le_one_iff_subsingleton.mp hle
    exact huv.ne (Subsingleton.elim u₀ v₀)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcard1) with hcard2 | hcard_gt2
  · have hpair : ∀ x : V, x = u₀ ∨ x = v₀ := by
      classical
      have : Fintype V := Fintype.ofFinite V
      have hfc : Fintype.card V = 2 := by simpa [Nat.card_eq_fintype_card] using hcard2.symm
      have hsub : ({u₀, v₀} : Finset V) = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_pair huv.ne, hfc])
      intro x
      have hx : x ∈ ({u₀, v₀} : Finset V) := hsub ▸ Finset.mem_univ x
      simpa using hx
    obtain ⟨hconn, hspan, hmin⟩ := strongEdgePairSubgraph_spec hH huv hpair
    exact (le_strongEdgeSpan_iff_exists_subgraph hH 1).mpr
      ⟨strongEdgePairSubgraph H huv, hconn, hspan, hmin⟩
  · obtain ⟨_, _, hconn, hspan, hmin⟩ := strongBridgeSubgraph_spec hH hcard_gt2 huv
    exact (le_strongEdgeSpan_iff_exists_subgraph hH 1).mpr
      ⟨strongBridgeSubgraph H huv, hconn, hspan, hmin⟩

/-- **Theorem 4.1 (`thm:ssZero`, `Nat.card` form)**: for a finite connected graph `H`,
`strongEdgeSpan H = 0`, `H.strongVertexSpan = 0`, and `Nat.card V = 1` are equivalent. -/
theorem strong_span_eq_zero_tfae [Finite V] {H : SimpleGraph V} (hH : H.Connected) :
    List.TFAE [strongEdgeSpan H = 0, H.strongVertexSpan = 0, Nat.card V = 1] := by
  tfae_have 1 → 3 := by
    intro h0
    have : Nonempty V := hH.nonempty
    by_contra hne
    have hnt : Nontrivial V := by
      by_contra hns
      rw [not_nontrivial_iff_subsingleton] at hns
      exact hne (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩)
    have h1 := one_le_strongEdgeSpan_of_nontrivial hH
    omega
  tfae_have 3 → 2 := by
    intro hcard
    have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hcard.le
    exact strongVertexSpan_eq_zero_of_subsingleton H
  tfae_have 2 → 1 := by
    intro h0
    have hle := strongEdgeSpan_le_strongVertexSpan hH
    omega
  tfae_finish

/-- **Theorem 4.1 (`thm:ssZero`, `Fintype.card` form)**: for a finite connected graph `H`,
`strongEdgeSpan H = 0`, `H.strongVertexSpan = 0`, and `Fintype.card V = 1` are equivalent. -/
theorem strong_span_eq_zero_tfae_fintype [Fintype V] {H : SimpleGraph V} (hH : H.Connected) :
    List.TFAE [strongEdgeSpan H = 0, H.strongVertexSpan = 0, Fintype.card V = 1] := by
  simpa [Nat.card_eq_fintype_card] using strong_span_eq_zero_tfae hH

/-- **Theorem 4.1 (`thm:ssZero`, `Subsingleton` form)**: for a finite connected graph `H`,
`strongEdgeSpan H = 0`, `H.strongVertexSpan = 0`, and `Subsingleton V` are equivalent. -/
theorem strong_span_eq_zero_tfae_subsingleton [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) :
    List.TFAE [strongEdgeSpan H = 0, H.strongVertexSpan = 0, Subsingleton V] := by
  have : Nonempty V := hH.nonempty
  have hiff : Nat.card V = 1 ↔ Subsingleton V :=
    ⟨fun h ↦ Finite.card_le_one_iff_subsingleton.mp h.le,
      fun _ ↦ Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩⟩
  have h13 := (strong_span_eq_zero_tfae hH).out 1 3
  have h23 := (strong_span_eq_zero_tfae hH).out 2 3
  tfae_have 1 ↔ 3 := h13.trans hiff
  tfae_have 2 ↔ 3 := h23.trans hiff
  tfae_finish

/-- Every finite connected graph of radius `1` has strong edge span `1`. -/
theorem strongEdgeSpan_eq_one_of_radius_eq_one [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius = 1) : strongEdgeSpan H = 1 := by
  have : Nontrivial V := nontrivial_of_radius_eq_one hH hr
  have h1 : 1 ≤ strongEdgeSpan H := one_le_strongEdgeSpan_of_nontrivial hH
  have h2 : strongEdgeSpan H ≤ 1 := by
    calc strongEdgeSpan H ≤ H.radius.toNat := strongEdgeSpan_le_toNat_radius hH
      _ = 1 := by rw [hr, ENat.toNat_one]
  omega

/-- Every finite connected graph of radius `1` has strong vertex span `1`. -/
theorem strongVertexSpan_eq_one_of_radius_eq_one [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius = 1) : H.strongVertexSpan = 1 := by
  have h1 : 1 ≤ H.strongVertexSpan :=
    (strongEdgeSpan_eq_one_of_radius_eq_one hH hr).symm ▸ strongEdgeSpan_le_strongVertexSpan hH
  have h2 : H.strongVertexSpan ≤ 1 := by
    calc H.strongVertexSpan ≤ H.radius.toNat := hH.strongVertexSpan_le_toNat_radius
      _ = 1 := by rw [hr, ENat.toNat_one]
  omega

/-- **Theorem 4.2 (`equal:s`)**: if `H` is a one-vertex graph or `H.radius = 1`, then
`strongEdgeSpan H = H.strongVertexSpan`. -/
theorem strongEdgeSpan_eq_strongVertexSpan_of_subsingleton_or_radius_eq_one
    [Finite V] {H : SimpleGraph V} (hH : H.Connected) (h : Subsingleton V ∨ H.radius = 1) :
    strongEdgeSpan H = H.strongVertexSpan := by
  rcases h with hsub | hr
  · rw [strongEdgeSpan_eq_zero_of_subsingleton, strongVertexSpan_eq_zero_of_subsingleton]
  · rw [strongEdgeSpan_eq_one_of_radius_eq_one hH hr,
      strongVertexSpan_eq_one_of_radius_eq_one hH hr]

end StrongZero

end Papers.arxiv_2111_08980
