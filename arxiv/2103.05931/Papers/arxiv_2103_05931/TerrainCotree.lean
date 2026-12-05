module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TerrainEuler
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Cotree and Geometric Separation for Face-Glued Terrain Triangulations

Given a `GluedTriangulation T P` (`M`), this module proves:

1. **`ZMod 2` tree-parity helpers** (`even_iff_zmod2_eq_zero`, `empty_of_even_deg_sub_tree`,
   `trail_edges_deg_zmod2`).
2. **Geometric regions and cuts**: `regionOf M ℱ`, `bdEdges M ℱ`, `cutEdges M ℱ`, the fan-based
   separation bound `regionOf_inter_sdiff_subset_cutEdges`, connectedness
   `empty_or_all_of_cutEdges_empty`, and even vertex degree `bdEdges_even_deg`.
3. **Dual cotree `cotree M : SimpleGraph (Option ↥M.tris)`**: proven to be a tree (`cotree_isTree`)
   by combining `M.euler_formula`, `M.exists_tree_edge_of_two_bd_edges_in_tri`, and `ZMod 2` tree
   parity.
-/

public section

open scoped BigOperators
open SimpleGraph

namespace Papers.arxiv_2103_05931

/-! ### 1. `ZMod 2` Degree Parity in Finite Trees -/

section TreeParity

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem even_iff_zmod2_eq_zero (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

theorem card_filter_symmDiff_zmod2 {α : Type*} [DecidableEq α]
    (A B : Finset α) (p : α → Prop) [DecidablePred p] :
    (((symmDiff A B).filter p).card : ZMod 2) =
      ((A.filter p).card : ZMod 2) + ((B.filter p).card : ZMod 2) := by
  have hsub_eq : ∀ S : Finset α, S ⊆ A ∪ B →
      ((S.filter p).card : ZMod 2) = ∑ x ∈ A ∪ B, if x ∈ S ∧ p x then (1 : ZMod 2) else 0 := by
    intro S hS
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxS, hpx⟩ ↦ ⟨hS hxS, hxS, hpx⟩, fun ⟨_, hxS, hpx⟩ ↦ ⟨hxS, hpx⟩⟩
  rw [hsub_eq (symmDiff A B) (fun x hx ↦ by
        rcases Finset.mem_symmDiff.mp hx with ⟨hA, _⟩ | ⟨hB, _⟩
        · exact Finset.mem_union_left B hA
        · exact Finset.mem_union_right A hB),
      hsub_eq A Finset.subset_union_left,
      hsub_eq B Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hp : p x <;> by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [Finset.mem_symmDiff, hp, hA, hB, zmod2_add_self]

theorem trail_edges_deg_zmod2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hnd : p.edges.Nodup) (v : V) :
    (((p.edges.toFinset).filter (fun e ↦ v ∈ e)).card : ZMod 2) =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then (1 : ZMod 2) else 0) := by
  induction p with
  | @nil a => simp [zmod2_add_self]
  | @cons u w b huw rest ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    rw [Walk.edges_cons, List.toFinset_cons]
    have hnotmem : s(u, w) ∉ rest.edges.toFinset := by rw [List.mem_toFinset]; exact hnd.1
    have hfilt : ((insert s(u, w) rest.edges.toFinset).filter (fun e ↦ v ∈ e)).card =
        (if v ∈ s(u, w) then 1 else 0) + (rest.edges.toFinset.filter (fun e ↦ v ∈ e)).card := by
      by_cases hv : v ∈ s(u, w)
      · simp only [Finset.filter_insert, hv, ↓reduceIte,
          Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1), add_comm]
      · simp only [Finset.filter_insert, hv, ↓reduceIte, zero_add]
    rw [hfilt, Nat.cast_add, ih']
    have huw_ne : u ≠ w := G.ne_of_adj huw
    have hind : (((if v ∈ s(u, w) then (1 : ℕ) else 0) : ℕ) : ZMod 2) =
        (if v = u then (1 : ZMod 2) else 0) + (if v = w then (1 : ZMod 2) else 0) := by
      by_cases hvu : v = u
      · subst hvu; simp [huw_ne]
      · by_cases hvw : v = w
        · subst hvw; simp [Ne.symm huw_ne]
        · simp [Sym2.mem_iff, hvu, hvw]
    rw [hind, add_assoc]
    have hcancel : (if v = w then (1 : ZMod 2) else 0) +
        ((if v = w then (1 : ZMod 2) else 0) + (if v = b then (1 : ZMod 2) else 0)) =
        if v = b then (1 : ZMod 2) else 0 := by
      rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hcancel]

theorem empty_of_even_deg_sub_tree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (S : Finset (Sym2 V))
    (hST : S ⊆ T.edgeFinset) (heven : ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card) :
    S = ∅ := by
  classical
  have _ : Nonempty V := hT.connected.nonempty
  by_contra hne
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let GS : SimpleGraph V := fromEdgeSet (S : Set (Sym2 V))
  have hGS_le : GS ≤ T := fun u v huv ↦ mem_edgeFinset.mp (hST huv.1)
  have hGS_acyc : GS.IsAcyclic := hT.isAcyclic.anti hGS_le
  have hGS_edges : GS.edgeFinset = S := by
    ext e; rw [mem_edgeFinset]
    induction e using Sym2.ind with | _ x y =>
      simp only [GS, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, T.ne_of_adj (mem_edgeFinset.mp (hST h))⟩⟩
  have hex_max : ∃ (u v : V) (p : GS.Walk u v), p.IsPath ∧
      ∀ (u' v' : V) (q : GS.Walk u' v'), q.IsPath → q.length ≤ p.length := by
    let L : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
      ∃ (u v : V) (p : GS.Walk u v), p.IsPath ∧ p.length = k
    have hL_ne : L.Nonempty := by
      obtain ⟨v₀⟩ := hT.connected.nonempty
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩⟩
    obtain ⟨u, v, p, hp, hlen⟩ := (Finset.mem_filter.mp (L.max'_mem hL_ne)).2
    refine ⟨u, v, p, hp, fun u' v' q hq ↦ ?_⟩
    have hq_lt : q.length < Fintype.card V + 1 := by
      have hcard := hq.support_nodup.length_le_card; rw [Walk.length_support] at hcard; omega
    rw [hlen]
    exact L.le_max' q.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hq_lt, u', v', q, hq, rfl⟩)
  obtain ⟨u, v, p, hp, hmax⟩ := hex_max
  have he₀_edge : e₀ ∈ GS.edgeFinset := hGS_edges.symm ▸ he₀
  have hp_pos : 1 ≤ p.length := by
    induction e₀ using Sym2.ind with | _ x y =>
      have hxy : GS.Adj x y := mem_edgeFinset.mp he₀_edge
      simpa using hmax x y (Walk.cons hxy .nil)
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
  have hp_not_nil : ¬ p.Nil := fun hnil ↦ by rw [Walk.length_eq_zero_iff.mpr hnil] at hp_pos; omega
  have hdeg_eq : GS.degree u = (S.filter (fun e ↦ u ∈ e)).card := by
    rw [← GS.card_incidenceFinset_eq_degree u]; congr 1; ext e
    simp only [mem_incidenceFinset, Finset.mem_filter, ← hGS_edges, mem_edgeFinset]; rfl
  have hdeg_pos : 1 ≤ GS.degree u := by
    rw [SimpleGraph.degree, Finset.one_le_card]
    exact ⟨p.snd, (mem_neighborFinset GS u _).mpr (p.adj_snd hp_not_nil)⟩
  have hdeg_ge2 : 2 ≤ GS.degree u := by obtain ⟨k, hk⟩ := hdeg_eq ▸ heven u; omega
  have hex_other : ∃ w ∈ GS.neighborFinset u, w ≠ p.snd := by
    by_contra h; push Not at h
    have hle : (GS.neighborFinset u).card ≤ 1 :=
      (Finset.card_le_card fun w hw ↦ Finset.mem_singleton.mpr (h w hw)).trans (by simp)
    rw [← SimpleGraph.degree] at hle; omega
  obtain ⟨w, hw_nbr, hw_ne⟩ := hex_other
  have huw : GS.Adj u w := (mem_neighborFinset GS u w).mp hw_nbr
  by_cases hw_supp : w ∈ p.support
  · exact hw_ne (hGS_acyc.eq_snd_of_adj_start hp huw hw_supp)
  · have hlonger := hmax w v (Walk.cons huw.symm p)
      ((Walk.cons_isPath_iff huw.symm p).mpr ⟨hp, hw_supp⟩)
    rw [Walk.length_cons] at hlonger; omega

end TreeParity

/-! ### 2. Regions, Boundaries, and Separation -/

section RegionsAndCuts

variable {T : PolyhedralTerrain} {P : Finset ↥T.surface} (M : GluedTriangulation T P)

/-- Closed 2D region covered by a triangle subset `ℱ ⊆ M.tris`. -/
noncomputable def regionOf (ℱ : Finset (Finset ↥M.spt.verts)) : Set ℂ :=
  ⋃ τ ∈ ℱ, triClosed τ

/-- Closed segment associated with an undirected edge `e : Sym2 ↥M.spt.verts`. -/
noncomputable def edgeSeg (e : Sym2 ↥M.spt.verts) : Set ℂ :=
  Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun _ _ ↦ segment_symm ℝ _ _⟩ e

theorem edgeSeg_mk (u v : ↥M.spt.verts) : edgeSeg M s(u, v) = segment ℝ u.1 v.1 := by rfl

/-- Boundary edge `j` of the outer polygon (`j : Fin M.bdLen`). -/
def bEdge (j : Fin M.bdLen) : Sym2 ↥M.spt.verts :=
  s(M.bdVert j, M.bdVert (finNext j))

theorem bEdge_eq (j : Fin M.bdLen) :
    bEdge M j = s(M.bdVert j, M.bdVert (finNext j)) := by rfl

theorem bEdge_mem_edgeSet (j : Fin M.bdLen) : bEdge M j ∈ M.G.edgeSet := M.bdEdge_adj j

/-- Finset of all boundary edges of `M.G`. -/
noncomputable def bdEdgeFinset : Finset (Sym2 ↥M.spt.verts) :=
  Finset.univ.image (bEdge M)

/-- Non-tree edges of `M.G` (`E(G) \ E(T)`). -/
noncomputable def nonTreeEdges : Finset (Sym2 ↥M.spt.verts) := by
  classical
  exact M.G.edgeFinset \ M.spt.tree.edgeFinset

/-- Mod-2 boundary edges of a triangle family `ℱ ⊆ M.tris` (edges with odd incidence in `ℱ`). -/
noncomputable def bdEdges (ℱ : Finset (Finset ↥M.spt.verts)) : Finset (Sym2 ↥M.spt.verts) := by
  classical
  exact M.G.edgeFinset.filter fun e ↦ Odd ((ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card)

/-- Interior cut edges separating `ℱ` from `M.tris \ ℱ`. -/
noncomputable def cutEdges (ℱ : Finset (Finset ↥M.spt.verts)) : Finset (Sym2 ↥M.spt.verts) := by
  classical
  exact M.G.edgeFinset.filter fun e ↦
    (∃ τ₁ ∈ ℱ, ∀ v ∈ e, v ∈ τ₁) ∧ (∃ τ₂ ∈ M.tris \ ℱ, ∀ v ∈ e, v ∈ τ₂)

theorem mem_regionOf_iff {ℱ : Finset (Finset ↥M.spt.verts)} {z : ℂ} :
    z ∈ regionOf M ℱ ↔ ∃ τ ∈ ℱ, z ∈ triClosed τ := by
  simp [regionOf]

theorem regionOf_mono {ℱ₁ ℱ₂ : Finset (Finset ↥M.spt.verts)} (h : ℱ₁ ⊆ ℱ₂) :
    regionOf M ℱ₁ ⊆ regionOf M ℱ₂ := fun _ hz ↦
  let ⟨τ, hτ, hzτ⟩ := (mem_regionOf_iff M).mp hz; (mem_regionOf_iff M).mpr ⟨τ, h hτ, hzτ⟩

theorem regionOf_union (ℱ₁ ℱ₂ : Finset (Finset ↥M.spt.verts)) :
    regionOf M (ℱ₁ ∪ ℱ₂) = regionOf M ℱ₁ ∪ regionOf M ℱ₂ := by
  ext z; simp only [regionOf, Set.mem_union, Set.mem_iUnion, Finset.mem_union]
  exact ⟨fun ⟨τ, h, hz⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨τ, h1, hz⟩) (fun h2 ↦ Or.inr ⟨τ, h2, hz⟩),
    fun h ↦ h.elim (fun ⟨τ, h1, hz⟩ ↦ ⟨τ, Or.inl h1, hz⟩) (fun ⟨τ, h2, hz⟩ ↦ ⟨τ, Or.inr h2, hz⟩)⟩

theorem regionOf_empty : regionOf M ∅ = ∅ := by ext z; simp [regionOf]

theorem regionOf_all : regionOf M M.tris = T.base.outer.region := M.tris_cover.symm

theorem regionOf_union_compl {ℱ : Finset (Finset ↥M.spt.verts)} (hℱ : ℱ ⊆ M.tris) :
    regionOf M ℱ ∪ regionOf M (M.tris \ ℱ) = T.base.outer.region := by
  rw [← regionOf_union, Finset.union_sdiff_of_subset hℱ, regionOf_all]

theorem isClosed_regionOf {ℱ : Finset (Finset ↥M.spt.verts)} (hℱ : ℱ ⊆ M.tris) :
    IsClosed (regionOf M ℱ) := by
  refine ℱ.finite_toSet.isClosed_biUnion fun τ hτ ↦ ?_
  obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ (hℱ hτ)
  rw [triClosed_eq_closedTri htri.orient_pos]
  exact isClosed_closedTri a.1 b.1 c.1

theorem vert_mem_triClosed {τ : Finset ↥M.spt.verts} (hτ : τ ∈ M.tris) {v : ↥M.spt.verts}
    (hv : v ∈ τ) : v.1 ∈ triClosed τ := by
  obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
  rw [triClosed_eq_closedTri htri.orient_pos, mem_closedTri_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨by simp, by rw [← orient2D_cyclic]; exact htri.orient_pos.le, by simp⟩
  · exact ⟨by simp, by simp, by rw [orient2D_cyclic c.1 a.1 v.1]; exact htri.orient_pos.le⟩
  · exact ⟨htri.orient_pos.le, by simp, by simp⟩

theorem mem_bdEdgeFinset_iff {e : Sym2 ↥M.spt.verts} :
    e ∈ bdEdgeFinset M ↔ ∃ j : Fin M.bdLen, e = bEdge M j := by
  simp [bdEdgeFinset, eq_comm]

theorem bEdge_adj (j : Fin M.bdLen) :
    M.G.Adj (M.bdVert j) (M.bdVert (finNext j)) := M.bdEdge_adj j

theorem bEdge_inj : Function.Injective (bEdge M) := by
  intro j₁ j₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact M.bdVert_inj h1
  · exfalso
    have h1' := M.bdVert_inj h1; have h2' := M.bdVert_inj h2
    have hfn2 : finNext (finNext j₂) = j₂ := by rw [← h1', h2']
    have hk := M.bdLen_ge; have hj := j₂.2
    have hv := congrArg Fin.val hfn2
    rw [finNext_val, finNext_val] at hv
    have hmod : ((j₂.1 + 1) % M.bdLen + 1) % M.bdLen = (j₂.1 + 2) % M.bdLen := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hv
    by_cases hlt : j₂.1 + 2 < M.bdLen
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : j₂.1 + 2 = (j₂.1 + 2 - M.bdLen) + M.bdLen := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem bdEdgeFinset_card : (bdEdgeFinset M).card = M.bdLen := by
  rw [bdEdgeFinset, Finset.card_image_of_injective _ (bEdge_inj M), Finset.card_univ,
    Fintype.card_fin]

theorem mem_nonTreeEdges_iff {e : Sym2 ↥M.spt.verts} :
    e ∈ nonTreeEdges M ↔ e ∈ M.G.edgeSet ∧ e ∉ M.spt.tree.edgeSet := by
  classical
  simp [nonTreeEdges, mem_edgeFinset]

theorem tri_card_eq_three {τ : Finset ↥M.spt.verts} (hτ : τ ∈ M.tris) : τ.card = 3 := by
  obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
  have hab := M.G.ne_of_adj htri.adj_ab
  have hbc := M.G.ne_of_adj htri.adj_bc
  have hca := M.G.ne_of_adj htri.adj_ca
  rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

theorem edge_inc_card_sym2 {e : Sym2 ↥M.spt.verts} (he : e ∈ M.G.edgeSet) :
    (e ∈ bdEdgeFinset M → (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 1) ∧
    (e ∉ bdEdgeFinset M → (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 2) := by
  induction e using Sym2.ind with | _ u v =>
    have huv : M.G.Adj u v := he
    have hfilt : M.tris.filter (fun τ ↦ ∀ w ∈ s(u, v), w ∈ τ) =
        M.tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ) := by
      ext τ; simp [Sym2.mem_iff]
    rw [hfilt]
    constructor
    · intro hbd
      obtain ⟨j, hj⟩ := (mem_bdEdgeFinset_iff M).mp hbd
      exact (M.edge_inc_card u v huv).1 ((M.bdEdge_iff u v huv).mpr ⟨j, hj⟩)
    · intro hnot
      exact (M.edge_inc_card u v huv).2 fun hbd ↦ by
        obtain ⟨j, hj⟩ := (M.bdEdge_iff u v huv).mp hbd
        exact hnot ((mem_bdEdgeFinset_iff M).mpr ⟨j, hj⟩)

theorem mem_bdEdges_iff {ℱ : Finset (Finset ↥M.spt.verts)} {e : Sym2 ↥M.spt.verts} :
    e ∈ bdEdges M ℱ ↔ e ∈ M.G.edgeSet ∧ Odd ((ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card) := by
  classical
  simp [bdEdges, mem_edgeFinset]

theorem mem_cutEdges_iff {ℱ : Finset (Finset ↥M.spt.verts)} {e : Sym2 ↥M.spt.verts} :
    e ∈ cutEdges M ℱ ↔ e ∈ M.G.edgeSet ∧
      (∃ τ₁ ∈ ℱ, ∀ v ∈ e, v ∈ τ₁) ∧ (∃ τ₂ ∈ M.tris \ ℱ, ∀ v ∈ e, v ∈ τ₂) := by
  classical
  simp [cutEdges, mem_edgeFinset]

theorem cutEdges_eq_bdEdges_sdiff_bd {ℱ : Finset (Finset ↥M.spt.verts)} (hℱ : ℱ ⊆ M.tris) :
    cutEdges M ℱ = bdEdges M ℱ \ bdEdgeFinset M := by
  ext e
  rw [mem_cutEdges_iff, Finset.mem_sdiff, mem_bdEdges_iff]
  constructor
  · rintro ⟨heG, ⟨τ₁, hτ₁, he₁⟩, ⟨τ₂, hτ₂, he₂⟩⟩
    obtain ⟨hτ₂_m, hτ₂_n⟩ := Finset.mem_sdiff.mp hτ₂
    have hne : τ₁ ≠ τ₂ := fun h ↦ hτ₂_n (h ▸ hτ₁)
    have hge2 : 2 ≤ (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card := by
      calc 2 = ({τ₁, τ₂} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card := Finset.card_le_card fun τ hτ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
            rcases hτ with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hℱ hτ₁, he₁⟩
            · exact Finset.mem_filter.mpr ⟨hτ₂_m, he₂⟩
    have hnot_bd : e ∉ bdEdgeFinset M := fun hbd ↦ by
      have := (edge_inc_card_sym2 M heG).1 hbd; omega
    have htot2 : (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 2 :=
      (edge_inc_card_sym2 M heG).2 hnot_bd
    have hsplit : (ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card +
        ((M.tris \ ℱ).filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
        ← Finset.filter_union, Finset.union_sdiff_of_subset hℱ, htot2]
    have h1 : 1 ≤ (ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card :=
      Finset.one_le_card.mpr ⟨τ₁, Finset.mem_filter.mpr ⟨hτ₁, he₁⟩⟩
    have h2 : 1 ≤ ((M.tris \ ℱ).filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card :=
      Finset.one_le_card.mpr ⟨τ₂, Finset.mem_filter.mpr ⟨hτ₂, he₂⟩⟩
    exact ⟨⟨heG, by rw [show (ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 1 by omega]; exact odd_one⟩,
      hnot_bd⟩
  · rintro ⟨⟨heG, hodd⟩, hnot_bd⟩
    have htot2 : (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 2 :=
      (edge_inc_card_sym2 M heG).2 hnot_bd
    have hsplit : (ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card +
        ((M.tris \ ℱ).filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
        ← Finset.filter_union, Finset.union_sdiff_of_subset hℱ, htot2]
    obtain ⟨k, hk⟩ := hodd
    have h1 : (ℱ.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 1 := by omega
    have h2 : ((M.tris \ ℱ).filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 1 := by omega
    obtain ⟨τ₁, hτ₁⟩ := Finset.card_pos.mp (h1.symm ▸ Nat.zero_lt_one)
    obtain ⟨τ₂, hτ₂⟩ := Finset.card_pos.mp (h2.symm ▸ Nat.zero_lt_one)
    exact ⟨heG, ⟨τ₁, (Finset.mem_filter.mp hτ₁).1, (Finset.mem_filter.mp hτ₁).2⟩,
      ⟨τ₂, (Finset.mem_filter.mp hτ₂).1, (Finset.mem_filter.mp hτ₂).2⟩⟩

theorem cutEdges_subset_bdEdges {ℱ : Finset (Finset ↥M.spt.verts)} (hℱ : ℱ ⊆ M.tris) :
    cutEdges M ℱ ⊆ bdEdges M ℱ := by
  rw [cutEdges_eq_bdEdges_sdiff_bd M hℱ]; exact Finset.sdiff_subset

/-- **Fan-based geometric separation**: any point in `regionOf M ℱ ∩ regionOf M (M.tris \ ℱ)` lies
on an edge segment of `cutEdges M ℱ`. -/
theorem regionOf_inter_sdiff_subset_cutEdges {ℱ : Finset (Finset ↥M.spt.verts)}
    (hℱ : ℱ ⊆ M.tris) :
    regionOf M ℱ ∩ regionOf M (M.tris \ ℱ) ⊆ ⋃ e ∈ cutEdges M ℱ, edgeSeg M e := by
  intro z ⟨hz1, hz2⟩
  obtain ⟨τ₁, hτ₁, hzτ₁⟩ := (mem_regionOf_iff M).mp hz1
  obtain ⟨τ₂, hτ₂, hzτ₂⟩ := (mem_regionOf_iff M).mp hz2
  obtain ⟨hτ₂_m, hτ₂_n⟩ := Finset.mem_sdiff.mp hτ₂
  have hne_τ : τ₁ ≠ τ₂ := fun h ↦ hτ₂_n (h ▸ hτ₁)
  obtain ⟨a₁, b₁, c₁, rfl, htri₁⟩ := M.tri_spec τ₁ (hℱ hτ₁)
  obtain ⟨a₂, b₂, c₂, rfl, htri₂⟩ := M.tri_spec τ₂ hτ₂_m
  have hz_cl₁ : z ∈ closedTri a₁.1 b₁.1 c₁.1 := (triClosed_eq_closedTri htri₁.orient_pos) ▸ hzτ₁
  have hz_cl₂ : z ∈ closedTri a₂.1 b₂.1 c₂.1 := (triClosed_eq_closedTri htri₂.orient_pos) ▸ hzτ₂
  have hopen_disj_closed : ∀ {x₁ y₁ w₁ x₂ y₂ w₂ : ℂ},
      0 < orient2D x₂ y₂ w₂ →
      Disjoint (openTri x₁ y₁ w₁) (openTri x₂ y₂ w₂) →
      Disjoint (openTri x₁ y₁ w₁) (closedTri x₂ y₂ w₂) := by
    intro x₁ y₁ w₁ x₂ y₂ w₂ hpos hdisj
    rw [Set.disjoint_left]; intro q hq1 hq2
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_openTri x₁ y₁ w₁) q hq1
    set g := (1 / 3 : ℝ) • x₂ + (1 / 3 : ℝ) • y₂ + (1 / 3 : ℝ) • w₂
    have hg_open : g ∈ openTri x₂ y₂ w₂ := by
      rw [mem_openTri_iff]
      have h1 : orient2D x₂ y₂ g = (1 / 3) * orient2D x₂ y₂ w₂ := by
        simp only [g, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have h2 : orient2D y₂ w₂ g = (1 / 3) * orient2D x₂ y₂ w₂ := by
        simp only [g, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have h3 : orient2D w₂ x₂ g = (1 / 3) * orient2D x₂ y₂ w₂ := by
        simp only [g, orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      exact ⟨by linarith, by linarith, by linarith⟩
    set t : ℝ := min (1 / 2) (r / (2 * (‖g - q‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set q' := (1 - t) • q + t • g
    have hq'_ball : q' ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - q = t • (g - q) := by simp only [q']; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hle : t ≤ r / (2 * (‖g - q‖ + 1)) := min_le_right _ _
      have hpos_d : 0 < 2 * (‖g - q‖ + 1) := by positivity
      have h1 : t * ‖g - q‖ ≤ r / (2 * (‖g - q‖ + 1)) * ‖g - q‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have h2 : r / (2 * (‖g - q‖ + 1)) * ‖g - q‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_d]; nlinarith [norm_nonneg (g - q)]
      exact h1.trans_lt h2
    have hq'_open2 : q' ∈ openTri x₂ y₂ w₂ := by
      rw [mem_openTri_iff] at hg_open ⊢
      rw [mem_closedTri_iff] at hq2
      refine ⟨?_, ?_, ?_⟩
      · rw [orient2D_affine_third x₂ y₂ q g (1 - t) t (by ring)]; nlinarith [hq2.1, hg_open.1]
      · rw [orient2D_affine_third y₂ w₂ q g (1 - t) t (by ring)]; nlinarith [hq2.2.1, hg_open.2.1]
      · rw [orient2D_affine_third w₂ x₂ q g (1 - t) t (by ring)]; nlinarith [hq2.2.2, hg_open.2.2]
    exact Set.disjoint_left.mp hdisj (hball hq'_ball) hq'_open2
  have hdisj_o := M.tris_disjoint a₁ b₁ c₁ a₂ b₂ c₂ (hℱ hτ₁) hτ₂_m htri₁ htri₂ hne_τ
  have hz_no₁ : z ∉ openTri a₁.1 b₁.1 c₁.1 := fun h ↦
    Set.disjoint_left.mp (hopen_disj_closed htri₂.orient_pos hdisj_o) h hz_cl₂
  have hz_no₂ : z ∉ openTri a₂.1 b₂.1 c₂.1 := fun h ↦
    Set.disjoint_left.mp (hopen_disj_closed htri₁.orient_pos hdisj_o.symm) h hz_cl₁
  have hex_side : ∀ {x y w : ↥M.spt.verts}, IsEmptyTri M.G x y w →
      z ∈ closedTri x.1 y.1 w.1 → z ∉ openTri x.1 y.1 w.1 →
      ∃ u v : ↥M.spt.verts, M.G.Adj u v ∧ u ∈ ({x, y, w} : Finset _) ∧
        v ∈ ({x, y, w} : Finset _) ∧ z ∈ segment ℝ u.1 v.1 := by
    intro x y w htri hzcl hzno
    rcases mem_sides_of_mem_closedTri_not_openTri htri.orient_pos hzcl hzno with hs | hs | hs
    · exact ⟨x, y, htri.adj_ab, by simp, by simp, hs⟩
    · exact ⟨y, w, htri.adj_bc, by simp, by simp, hs⟩
    · exact ⟨w, x, htri.adj_ca, by simp, by simp, hs⟩
  obtain ⟨u₁, v₁, huv₁, hu₁_τ, hv₁_τ, hz_s1⟩ := hex_side htri₁ hz_cl₁ hz_no₁
  obtain ⟨u₂, v₂, huv₂, hu₂_τ, hv₂_τ, hz_s2⟩ := hex_side htri₂ hz_cl₂ hz_no₂
  have hshared_v : ∀ v : ↥M.spt.verts, z = v.1 →
      v ∈ ({a₁, b₁, c₁} : Finset _) → v ∈ ({a₂, b₂, c₂} : Finset _) →
      z ∈ ⋃ e ∈ cutEdges M ℱ, edgeSeg M e := by
    intro v hzv hv1 hv2
    obtain ⟨w, hvw, σ₁, hσ₁, σ₂, hσ₂, hvσ₁, hwσ₁, hvσ₂, hwσ₂⟩ :=
      M.exists_cut_edge_at_vertex hτ₁ hv1 hτ₂ hv2 hℱ
    refine Set.mem_iUnion₂.mpr ⟨s(v, w), (mem_cutEdges_iff M).mpr ⟨hvw,
      ⟨σ₁, hσ₁, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩,
      ⟨σ₂, hσ₂, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩⟩, ?_⟩
    rw [edgeSeg_mk, hzv]; exact left_mem_segment ℝ v.1 w.1
  have hseg_dich : ∀ {u v : ↥M.spt.verts}, z ∈ segment ℝ u.1 v.1 →
      z = u.1 ∨ z = v.1 ∨ z ∈ openSegment ℝ u.1 v.1 := by
    intro u v hseg
    rw [segment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hseg; dsimp only at hteq
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exact Or.inl (by simpa using hteq.symm)
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · exact Or.inr (Or.inl (by simpa using hteq.symm))
      · exact Or.inr (Or.inr (by rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, hteq⟩))
  have hvert_on_seg : ∀ {u v w : ↥M.spt.verts}, M.G.Adj u v → w.1 ∈ segment ℝ u.1 v.1 →
      w = u ∨ w = v := by
    intro u v w huv hwseg
    rw [segment_eq_image] at hwseg; obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hwseg; dsimp only at hteq
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exact Or.inl (Subtype.ext (by simpa using hteq.symm))
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · exact Or.inr (Subtype.ext (by simpa using hteq.symm))
      · exact absurd (by rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, hteq⟩)
          (M.adm.no_vert_in_openEdge u v w huv)
  rcases hseg_dich hz_s1 with hzu | hzv | hz_o1
  · rcases hvert_on_seg huv₂ (hzu ▸ hz_s2) with rfl | rfl
    · exact hshared_v u₁ hzu hu₁_τ hu₂_τ
    · exact hshared_v u₁ hzu hu₁_τ hv₂_τ
  · rcases hvert_on_seg huv₂ (hzv ▸ hz_s2) with rfl | rfl
    · exact hshared_v v₁ hzv hv₁_τ hu₂_τ
    · exact hshared_v v₁ hzv hv₁_τ hv₂_τ
  · rcases hseg_dich hz_s2 with hzu | hzv | hz_o2
    · rcases hvert_on_seg huv₁ (hzu ▸ hz_s1) with rfl | rfl
      · exact hshared_v u₂ hzu hu₁_τ hu₂_τ
      · exact hshared_v u₂ hzu hv₁_τ hu₂_τ
    · rcases hvert_on_seg huv₁ (hzv ▸ hz_s1) with rfl | rfl
      · exact hshared_v v₂ hzv hu₁_τ hv₂_τ
      · exact hshared_v v₂ hzv hv₁_τ hv₂_τ
    · have hsame : s(u₁, v₁) = s(u₂, v₂) := by
        by_contra hne
        exact Set.disjoint_left.mp (M.adm.edges_disjoint_open u₁ v₁ u₂ v₂ huv₁ huv₂ hne) hz_o1 hz_o2
      refine Set.mem_iUnion₂.mpr ⟨s(u₁, v₁), (mem_cutEdges_iff M).mpr ⟨huv₁,
        ⟨{a₁, b₁, c₁}, hτ₁, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩,
        ⟨{a₂, b₂, c₂}, hτ₂, fun x hx ↦ by
          rw [hsame] at hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩⟩, ?_⟩
      rw [edgeSeg_mk]; exact hz_s1

/-- Any triangle subset `ℱ ⊆ M.tris` with empty `cutEdges M ℱ` is either `∅` or `M.tris`. -/
theorem empty_or_all_of_cutEdges_empty {ℱ : Finset (Finset ↥M.spt.verts)} (hℱ : ℱ ⊆ M.tris)
    (hcut : cutEdges M ℱ = ∅) : ℱ = ∅ ∨ ℱ = M.tris := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hne1, hne2⟩ := hneither
  obtain ⟨τ₁, hτ₁⟩ := hne1
  have hcomp_ne : (M.tris \ ℱ).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE
    exact hne2 (Finset.Subset.antisymm hℱ hE)
  obtain ⟨τ₂, hτ₂⟩ := hcomp_ne
  obtain ⟨a₁, b₁, c₁, rfl, htri₁⟩ := M.tri_spec τ₁ (hℱ hτ₁)
  obtain ⟨a₂, b₂, c₂, rfl, htri₂⟩ := M.tri_spec τ₂ (Finset.mem_sdiff.mp hτ₂).1
  have hinter_empty : regionOf M ℱ ∩ regionOf M (M.tris \ ℱ) = ∅ := by
    apply Set.eq_empty_of_subset_empty
    calc regionOf M ℱ ∩ regionOf M (M.tris \ ℱ)
        ⊆ ⋃ e ∈ cutEdges M ℱ, edgeSeg M e := regionOf_inter_sdiff_subset_cutEdges M hℱ
      _ = ∅ := by simp [hcut]
  have hu_open : IsOpen (regionOf M ℱ)ᶜ := (isClosed_regionOf M hℱ).isOpen_compl
  have hv_open : IsOpen (regionOf M (M.tris \ ℱ))ᶜ :=
    (isClosed_regionOf M Finset.sdiff_subset).isOpen_compl
  have hcov : T.base.outer.region ⊆ (regionOf M ℱ)ᶜ ∪ (regionOf M (M.tris \ ℱ))ᶜ := by
    rw [← Set.compl_inter, hinter_empty, Set.compl_empty]; exact Set.subset_univ _
  have ha₁_reg : a₁.1 ∈ regionOf M ℱ :=
    (mem_regionOf_iff M).mpr ⟨_, hτ₁, vert_mem_triClosed M (hℱ hτ₁) (by simp)⟩
  have ha₂_reg : a₂.1 ∈ regionOf M (M.tris \ ℱ) :=
    (mem_regionOf_iff M).mpr ⟨_, hτ₂, vert_mem_triClosed M (Finset.mem_sdiff.mp hτ₂).1 (by simp)⟩
  have ha₁_v : a₁.1 ∈ T.base.outer.region ∩ (regionOf M (M.tris \ ℱ))ᶜ :=
    ⟨M.spt.verts_sub a₁.1 a₁.2, fun h ↦ by
      have : a₁.1 ∈ (∅ : Set ℂ) := hinter_empty ▸ ⟨ha₁_reg, h⟩; exact this⟩
  have ha₂_u : a₂.1 ∈ T.base.outer.region ∩ (regionOf M ℱ)ᶜ :=
    ⟨M.spt.verts_sub a₂.1 a₂.2, fun h ↦ by
      have : a₂.1 ∈ (∅ : Set ℂ) := hinter_empty ▸ ⟨h, ha₂_reg⟩; exact this⟩
  obtain ⟨x, hx_reg, hx_u, hx_v⟩ := T.base.convex_domain.isPreconnected _ _ hu_open hv_open hcov
    ⟨a₂.1, ha₂_u⟩ ⟨a₁.1, ha₁_v⟩
  rw [← regionOf_union_compl M hℱ] at hx_reg
  exact hx_reg.elim hx_u hx_v

/-! ### 3. `ZMod 2` Parity of `bdEdges` -/

theorem bdEdges_empty : bdEdges M ∅ = ∅ := by
  ext e; simp [mem_bdEdges_iff]

theorem bdEdges_union_disjoint {ℱ₁ ℱ₂ : Finset (Finset ↥M.spt.verts)} (hdisj : Disjoint ℱ₁ ℱ₂) :
    bdEdges M (ℱ₁ ∪ ℱ₂) = symmDiff (bdEdges M ℱ₁) (bdEdges M ℱ₂) := by
  ext e
  rw [Finset.mem_symmDiff, mem_bdEdges_iff, mem_bdEdges_iff, mem_bdEdges_iff]
  have hadd : ((ℱ₁ ∪ ℱ₂).filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card =
      (ℱ₁.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card + (ℱ₂.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  by_cases he : e ∈ M.G.edgeSet
  · simp only [he, true_and, hadd, Nat.odd_add, ← Nat.not_odd_iff_even]; tauto
  · simp [he]

theorem bdEdges_singleton {τ : Finset ↥M.spt.verts} {a b c : ↥M.spt.verts}
    (hτ : τ = {a, b, c}) (htri : IsEmptyTri M.G a b c) :
    bdEdges M {τ} = {s(a, b), s(b, c), s(c, a)} := by
  ext e; rw [mem_bdEdges_iff, hτ]
  induction e using Sym2.ind with | _ u v =>
    have hcard : Odd (({({a, b, c} : Finset ↥M.spt.verts)} : Finset _).filter
        fun τ ↦ ∀ w ∈ s(u, v), w ∈ τ).card ↔ ∀ w ∈ s(u, v), w ∈ ({a, b, c} : Finset _) := by
      rw [Finset.filter_singleton]; split_ifs with hp
      · rw [Finset.card_singleton]; exact iff_of_true odd_one hp
      · rw [Finset.card_empty]; exact iff_of_false Nat.not_odd_zero hp
    rw [hcard]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huv, hall⟩
      have hu : u = a ∨ u = b ∨ u = c := by simpa using hall u (Sym2.mem_mk_left u v)
      have hv : v = a ∨ v = b ∨ v = c := by simpa using hall v (Sym2.mem_mk_right u v)
      have hne := M.G.ne_of_adj huv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact absurd rfl hne
    · rintro (h | h | h)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨htri.adj_ab, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
        · exact ⟨htri.adj_ab.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨htri.adj_bc, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
        · exact ⟨htri.adj_bc.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨htri.adj_ca, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
        · exact ⟨htri.adj_ca.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩

theorem bdEdges_even_deg {ℱ : Finset (Finset ↥M.spt.verts)} (hℱ : ℱ ⊆ M.tris)
    (v : ↥M.spt.verts) : Even ((bdEdges M ℱ).filter fun e ↦ v ∈ e).card := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => simp [bdEdges_empty]
  | @insert τ ℱ' hnot ih =>
    have hτ : τ ∈ M.tris := hℱ (Finset.mem_insert_self _ _)
    have hℱ' : ℱ' ⊆ M.tris := Finset.Subset.trans (Finset.subset_insert _ _) hℱ
    have hdisj : Disjoint ({τ} : Finset _) ℱ' := Finset.disjoint_singleton_left.mpr hnot
    have hunion : insert τ ℱ' = {τ} ∪ ℱ' := (Finset.singleton_union _ _).symm
    rw [hunion, bdEdges_union_disjoint M hdisj, even_iff_zmod2_eq_zero,
      card_filter_symmDiff_zmod2, (even_iff_zmod2_eq_zero _).mp (ih hℱ'), add_zero,
      ← even_iff_zmod2_eq_zero]
    obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
    rw [bdEdges_singleton M rfl htri]
    have hab := M.G.ne_of_adj htri.adj_ab
    have hbc := M.G.ne_of_adj htri.adj_bc
    have hca := M.G.ne_of_adj htri.adj_ca
    have h12 : s(a, b) ≠ s(b, c) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hca h1.symm
    have h13 : s(a, b) ≠ s(c, a) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hca h1.symm
      · exact hbc h2
    have h23 : s(b, c) ≠ s(c, a) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc h1
      · exact hab h1.symm
    by_cases hva : v = a
    · subst hva
      have hEq : ({s(v, b), s(b, c), s(c, v)} : Finset _).filter (fun e ↦ v ∈ e) =
          {s(v, b), s(c, v)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · exact Or.inl rfl
          · exfalso; simp only [Sym2.mem_iff, hab, hca.symm, or_self] at hv
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
          · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right _ _⟩
      rw [hEq, Finset.card_pair h13]; exact ⟨1, rfl⟩
    · by_cases hvb : v = b
      · subst hvb
        have hEq : ({s(a, v), s(v, c), s(c, a)} : Finset _).filter (fun e ↦ v ∈ e) =
            {s(a, v), s(v, c)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hv⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; simp only [Sym2.mem_iff, hbc, hab.symm, or_self] at hv
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
            · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
        rw [hEq, Finset.card_pair h12]; exact ⟨1, rfl⟩
      · by_cases hvc : v = c
        · subst hvc
          have hEq : ({s(a, b), s(b, v), s(v, a)} : Finset _).filter (fun e ↦ v ∈ e) =
              {s(b, v), s(v, a)} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hv⟩
              · exfalso; simp only [Sym2.mem_iff, hca, hbc.symm, or_self] at hv
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
              · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _⟩
          rw [hEq, Finset.card_pair h23]; exact ⟨1, rfl⟩
        · have hEq : ({s(a, b), s(b, c), s(c, a)} : Finset _).filter (fun e ↦ v ∈ e) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl) <;> simp [Sym2.mem_iff, hva, hvb, hvc]
          rw [hEq, Finset.card_empty]; exact ⟨0, rfl⟩

theorem bdEdges_all : bdEdges M M.tris = bdEdgeFinset M := by
  ext e; rw [mem_bdEdges_iff]
  by_cases he : e ∈ M.G.edgeSet
  · simp only [he, true_and]
    by_cases hbd : e ∈ bdEdgeFinset M
    · rw [(edge_inc_card_sym2 M he).1 hbd]; simp [hbd]
    · rw [(edge_inc_card_sym2 M he).2 hbd]; simp [hbd]
  · refine ⟨fun h ↦ absurd h.1 he, fun hbd ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (mem_bdEdgeFinset_iff M).mp hbd
    exact absurd (bEdge_adj M j) he

end RegionsAndCuts

/-! ### 4. Dual Cotree `cotree M` -/

section DualCotree

variable {T : PolyhedralTerrain} {P : Finset ↥T.surface} (M : GluedTriangulation T P)

/-- **Dual cotree** on `Option ↥M.tris` (`none` = outer face, `some τ` = triangle `τ ∈ M.tris`),
whose edges correspond bijectively to `nonTreeEdges M`. -/
def cotree : SimpleGraph (Option ↥M.tris) where
  Adj x y := match x, y with
    | none, none => False
    | none, some τ => ∃ e ∈ nonTreeEdges M, e ∈ bdEdgeFinset M ∧ ∀ v ∈ e, v ∈ τ.1
    | some τ, none => ∃ e ∈ nonTreeEdges M, e ∈ bdEdgeFinset M ∧ ∀ v ∈ e, v ∈ τ.1
    | some τ₁, some τ₂ =>
      τ₁ ≠ τ₂ ∧ ∃ e ∈ nonTreeEdges M, (∀ v ∈ e, v ∈ τ₁.1) ∧ (∀ v ∈ e, v ∈ τ₂.1)
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · obtain ⟨hne, e, he, h1, h2⟩ := h; exact ⟨hne.symm, e, he, h2, h1⟩⟩
  loopless := ⟨fun x h ↦ by cases x with | none => exact h | some τ => exact h.1 rfl⟩

theorem cotree_adj_none_none : ¬ (cotree M).Adj none none := by intro h; exact h

theorem cotree_adj_none_some (τ : ↥M.tris) :
    (cotree M).Adj none (some τ) ↔
      ∃ e ∈ nonTreeEdges M, e ∈ bdEdgeFinset M ∧ ∀ v ∈ e, v ∈ τ.1 := by rfl

theorem cotree_adj_some_none (τ : ↥M.tris) :
    (cotree M).Adj (some τ) none ↔
      ∃ e ∈ nonTreeEdges M, e ∈ bdEdgeFinset M ∧ ∀ v ∈ e, v ∈ τ.1 := by rfl

theorem cotree_adj_some_some (τ₁ τ₂ : ↥M.tris) :
    (cotree M).Adj (some τ₁) (some τ₂) ↔
      τ₁ ≠ τ₂ ∧ ∃ e ∈ nonTreeEdges M, (∀ v ∈ e, v ∈ τ₁.1) ∧ (∀ v ∈ e, v ∈ τ₂.1) := by rfl

/-- Unique pair of dual vertices `(x, y)` separated by any edge `e ∈ M.G.edgeSet`. -/
theorem dual_endpoints_of_edge {e : Sym2 ↥M.spt.verts} (he : e ∈ M.G.edgeSet) :
    ∃ x y : Option ↥M.tris, x ≠ y ∧
      (e ∈ bdEdgeFinset M →
        ∃ τ : ↥M.tris, s(x, y) = s(none, some τ) ∧
          (∀ σ : ↥M.tris, (∀ v ∈ e, v ∈ σ.1) ↔ σ = τ)) ∧
      (e ∉ bdEdgeFinset M →
        ∃ τ₁ τ₂ : ↥M.tris, τ₁ ≠ τ₂ ∧ s(x, y) = s(some τ₁, some τ₂) ∧
          (∀ σ : ↥M.tris, (∀ v ∈ e, v ∈ σ.1) ↔ σ = τ₁ ∨ σ = τ₂)) := by
  by_cases hbd : e ∈ bdEdgeFinset M
  · have h1 := (edge_inc_card_sym2 M he).1 hbd
    obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp h1
    have hτ_mem : τ ∈ M.tris := (Finset.mem_filter.mp (hτ.symm ▸ Finset.mem_singleton_self τ)).1
    refine ⟨none, some ⟨τ, hτ_mem⟩, (fun h ↦ by cases h),
      fun _ ↦ ⟨⟨τ, hτ_mem⟩, rfl, fun σ ↦ ?_⟩, fun h ↦ absurd hbd h⟩
    have hiff : σ.1 ∈ M.tris.filter (fun t ↦ ∀ v ∈ e, v ∈ t) ↔ σ.1 = τ := by
      rw [hτ, Finset.mem_singleton]
    simp only [Finset.mem_filter, σ.2, true_and] at hiff
    exact hiff.trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  · have h2 := (edge_inc_card_sym2 M he).2 hbd
    obtain ⟨τ₁, τ₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
    have h1_m : τ₁ ∈ M.tris :=
      (Finset.mem_filter.mp (hpair.symm ▸ Finset.mem_insert_self τ₁ {τ₂})).1
    have h2_m : τ₂ ∈ M.tris := (Finset.mem_filter.mp
      (hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self τ₂))).1
    have hne' : (⟨τ₁, h1_m⟩ : ↥M.tris) ≠ ⟨τ₂, h2_m⟩ := fun h ↦ hne (Subtype.mk.inj h)
    refine ⟨some ⟨τ₁, h1_m⟩, some ⟨τ₂, h2_m⟩, fun h ↦ hne' (Option.some.inj h),
      fun h ↦ absurd h hbd, fun _ ↦ ⟨⟨τ₁, h1_m⟩, ⟨τ₂, h2_m⟩, hne', rfl, fun σ ↦ ?_⟩⟩
    have hiff : σ.1 ∈ M.tris.filter (fun t ↦ ∀ v ∈ e, v ∈ t) ↔ σ.1 = τ₁ ∨ σ.1 = τ₂ := by
      rw [hpair, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_filter, σ.2, true_and] at hiff
    exact hiff.trans ⟨fun h ↦ h.imp (fun h' ↦ Subtype.ext h') (fun h' ↦ Subtype.ext h'),
      fun h ↦ h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

/-- Unique non-tree edge of `M.G` corresponding to a dual cotree edge. -/
theorem existsUnique_nonTreeEdge_of_cotree_adj {x y : Option ↥M.tris}
    (hxy : (cotree M).Adj x y) :
    ∃! e : Sym2 ↥M.spt.verts, e ∈ nonTreeEdges M ∧
      (∀ τ : ↥M.tris, x = some τ → ∀ v ∈ e, v ∈ τ.1) ∧
      (∀ τ : ↥M.tris, y = some τ → ∀ v ∈ e, v ∈ τ.1) ∧
      (x = none ∨ y = none → e ∈ bdEdgeFinset M) := by
  have huniq_int : ∀ {τ₁ τ₂ : ↥M.tris} {e₁ e₂ : Sym2 ↥M.spt.verts},
      τ₁ ≠ τ₂ → e₁ ∈ M.G.edgeSet → e₂ ∈ M.G.edgeSet →
      (∀ v ∈ e₁, v ∈ τ₁.1 ∧ v ∈ τ₂.1) → (∀ v ∈ e₂, v ∈ τ₁.1 ∧ v ∈ τ₂.1) → e₁ = e₂ := by
    intro τ₁ τ₂ e₁ e₂ hne he₁ he₂ h1 h2
    by_contra hne_e
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have huv1 : u₁ ≠ v₁ := M.G.ne_of_adj he₁
      have huv2 : u₂ ≠ v₂ := M.G.ne_of_adj he₂
      have hsub1 : ({u₁, v₁, u₂, v₂} : Finset _) ⊆ τ₁.1 := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact (h1 _ (Sym2.mem_mk_left _ _)).1
        · exact (h1 _ (Sym2.mem_mk_right _ _)).1
        · exact (h2 _ (Sym2.mem_mk_left _ _)).1
        · exact (h2 _ (Sym2.mem_mk_right _ _)).1
      have hsub2 : ({u₁, v₁, u₂, v₂} : Finset _) ⊆ τ₂.1 := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact (h1 _ (Sym2.mem_mk_left _ _)).2
        · exact (h1 _ (Sym2.mem_mk_right _ _)).2
        · exact (h2 _ (Sym2.mem_mk_left _ _)).2
        · exact (h2 _ (Sym2.mem_mk_right _ _)).2
      have hge3 : 3 ≤ ({u₁, v₁, u₂, v₂} : Finset _).card := by
        have hnot_sub : ¬ ({u₂, v₂} : Finset _) ⊆ {u₁, v₁} := fun hsub ↦ by
          have hu2 : u₂ = u₁ ∨ u₂ = v₁ := by simpa using hsub (Finset.mem_insert_self _ _)
          have hv2 : v₂ = u₁ ∨ v₂ = v₁ := by
            simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
          · exact huv2 rfl
          · exact hne_e rfl
          · exact hne_e Sym2.eq_swap
          · exact huv2 rfl
        obtain ⟨w, hw2, hw1⟩ := Finset.not_subset.mp hnot_sub
        have h3 : ({w, u₁, v₁} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem hw1, Finset.card_pair huv1]
        rw [← h3]
        refine Finset.card_le_card fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw2 ⊢
        rcases hz with rfl | rfl | rfl
        · rcases hw2 with rfl | rfl <;> tauto
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have hEq1 : ({u₁, v₁, u₂, v₂} : Finset _) = τ₁.1 :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [tri_card_eq_three M τ₁.2]; omega)
      have hEq2 : ({u₁, v₁, u₂, v₂} : Finset _) = τ₂.1 :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [tri_card_eq_three M τ₂.2]; omega)
      exact hne (Subtype.ext (hEq1.symm.trans hEq2))
  have huniq_bd : ∀ {τ : ↥M.tris} {e₁ e₂ : Sym2 ↥M.spt.verts},
      e₁ ∈ nonTreeEdges M → e₂ ∈ nonTreeEdges M →
      e₁ ∈ bdEdgeFinset M → e₂ ∈ bdEdgeFinset M →
      (∀ v ∈ e₁, v ∈ τ.1) → (∀ v ∈ e₂, v ∈ τ.1) → e₁ = e₂ := by
    intro τ e₁ e₂ he₁ he₂ hb₁ hb₂ h1 h2
    obtain ⟨j₁, rfl⟩ := (mem_bdEdgeFinset_iff M).mp hb₁
    obtain ⟨j₂, rfl⟩ := (mem_bdEdgeFinset_iff M).mp hb₂
    by_contra hne
    have hjne : j₁ ≠ j₂ := fun h ↦ hne (h ▸ rfl)
    have htree := M.exists_tree_edge_of_two_bd_edges_in_tri τ.2 hjne
      ⟨h1 _ (Sym2.mem_mk_left _ _), h1 _ (Sym2.mem_mk_right _ _)⟩
      ⟨h2 _ (Sym2.mem_mk_left _ _), h2 _ (Sym2.mem_mk_right _ _)⟩
    rcases htree with ht | ht
    · exact ((mem_nonTreeEdges_iff M).mp he₁).2 ht
    · exact ((mem_nonTreeEdges_iff M).mp he₂).2 ht
  cases x with
  | none =>
    cases y with
    | none => exact hxy.elim
    | some τ =>
      obtain ⟨e, he, hbd, hinc⟩ := hxy
      exact ⟨e, ⟨he, (fun _ h ↦ by cases h),
          fun σ hσ ↦ Option.some.inj hσ ▸ hinc, fun _ ↦ hbd⟩,
        fun e' ⟨he', _, hinc', hbd'⟩ ↦ huniq_bd he' he (hbd' (Or.inl rfl)) hbd (hinc' τ rfl) hinc⟩
  | some τ₁ =>
    cases y with
    | none =>
      obtain ⟨e, he, hbd, hinc⟩ := hxy
      exact ⟨e, ⟨he, fun σ hσ ↦ Option.some.inj hσ ▸ hinc,
          (fun _ h ↦ by cases h), fun _ ↦ hbd⟩,
        fun e' ⟨he', hinc', _, hbd'⟩ ↦ huniq_bd he' he (hbd' (Or.inr rfl)) hbd (hinc' τ₁ rfl) hinc⟩
    | some τ₂ =>
      obtain ⟨hne, e, he, h1, h2⟩ := hxy
      refine ⟨e, ⟨he, fun σ hσ ↦ Option.some.inj hσ ▸ h1, fun σ hσ ↦ Option.some.inj hσ ▸ h2,
          fun h ↦ by rcases h with h | h <;> cases h⟩,
        fun e' ⟨he', h1', h2', _⟩ ↦ huniq_int hne ((mem_nonTreeEdges_iff M).mp he').1
          ((mem_nonTreeEdges_iff M).mp he).1 (fun v hv ↦ ⟨h1' τ₁ rfl v hv, h2' τ₂ rfl v hv⟩)
          (fun v hv ↦ ⟨h1 v hv, h2 v hv⟩)⟩

/-- **The dual cotree `cotree M` is a tree** (`Connected` and `|E*| + 1 = |V*|`). -/
theorem GluedTriangulation.cotree_isTree (M : GluedTriangulation T P) :
    (cotree M).IsTree := by
  classical
  have hconn : (cotree M).Connected := by
    refine Connected.mk fun u v ↦ ?_
    have hreach : ∀ x : Option ↥M.tris, (cotree M).Reachable none x := by
      let A : Finset (Option ↥M.tris) := Finset.univ.filter fun x ↦ (cotree M).Reachable none x
      let ℱ : Finset (Finset ↥M.spt.verts) :=
        M.tris.filter fun τ ↦ ∃ h : τ ∈ M.tris, some ⟨τ, h⟩ ∉ A
      have hℱ_sub : ℱ ⊆ M.tris := Finset.filter_subset _ _
      have hbd_sub_tree : bdEdges M ℱ ⊆ M.spt.tree.edgeFinset := by
        intro e he
        obtain ⟨heG, hodd⟩ := (mem_bdEdges_iff M).mp he
        by_contra hnotT
        have he_nt : e ∈ nonTreeEdges M :=
          (mem_nonTreeEdges_iff M).mpr ⟨heG, fun ht ↦ hnotT (mem_edgeFinset.mpr ht)⟩
        by_cases hbd : e ∈ bdEdgeFinset M
        · obtain ⟨_, _, _, hbd_spec, _⟩ := dual_endpoints_of_edge M heG
          obtain ⟨τ, _, hτ_iff⟩ := hbd_spec hbd
          have hτ_in : τ.1 ∈ ℱ := by
            by_contra hτ_not
            have h0 : (ℱ.filter fun σ ↦ ∀ v ∈ e, v ∈ σ).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro σ hσ; obtain ⟨hσℱ, hσe⟩ := Finset.mem_filter.mp hσ
              have hEq : (⟨σ, hℱ_sub hσℱ⟩ : ↥M.tris) = τ := (hτ_iff ⟨σ, hℱ_sub hσℱ⟩).mp hσe
              exact hτ_not (congrArg Subtype.val hEq ▸ hσℱ)
            rw [h0] at hodd; exact Nat.not_odd_zero hodd
          have hnotA : some τ ∉ A := by
            obtain ⟨_, hn⟩ := (Finset.mem_filter.mp hτ_in).2; exact hn
          have hadj : (cotree M).Adj none (some τ) := ⟨e, he_nt, hbd, (hτ_iff τ).mpr rfl⟩
          exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable⟩)
        · have he_cut : e ∈ cutEdges M ℱ := by
            rw [cutEdges_eq_bdEdges_sdiff_bd M hℱ_sub]; exact Finset.mem_sdiff.mpr ⟨he, hbd⟩
          obtain ⟨_, ⟨τ₁, hτ₁ℱ, he₁⟩, ⟨τ₂, hτ₂s, he₂⟩⟩ := (mem_cutEdges_iff M).mp he_cut
          obtain ⟨hτ₂_m, hτ₂_n⟩ := Finset.mem_sdiff.mp hτ₂s
          have h1_m : τ₁ ∈ M.tris := hℱ_sub hτ₁ℱ
          have hne : (⟨τ₁, h1_m⟩ : ↥M.tris) ≠ ⟨τ₂, hτ₂_m⟩ := fun h ↦
            hτ₂_n (Subtype.mk.inj h ▸ hτ₁ℱ)
          have h1_notA : some (⟨τ₁, h1_m⟩ : ↥M.tris) ∉ A := by
            obtain ⟨_, hn⟩ := (Finset.mem_filter.mp hτ₁ℱ).2; exact hn
          have h2_inA : some (⟨τ₂, hτ₂_m⟩ : ↥M.tris) ∈ A := by
            by_contra h2n
            exact hτ₂_n (Finset.mem_filter.mpr ⟨hτ₂_m, hτ₂_m, h2n⟩)
          have hadj : (cotree M).Adj (some ⟨τ₂, hτ₂_m⟩) (some ⟨τ₁, h1_m⟩) :=
            ⟨hne.symm, e, he_nt, he₂, he₁⟩
          exact h1_notA (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2_inA).2.trans hadj.reachable⟩)
      have hbd_empty : bdEdges M ℱ = ∅ := empty_of_even_deg_sub_tree M.spt.isTree (bdEdges M ℱ)
        hbd_sub_tree (bdEdges_even_deg M hℱ_sub)
      have hcut_empty : cutEdges M ℱ = ∅ :=
        Finset.subset_empty.mp
          ((cutEdges_subset_bdEdges M hℱ_sub).trans (hbd_empty ▸ Finset.Subset.rfl))
      have hℱ_empty : ℱ = ∅ := by
        rcases empty_or_all_of_cutEdges_empty M hℱ_sub hcut_empty with h | h
        · exact h
        · exfalso
          rw [h, bdEdges_all] at hbd_empty
          have := bdEdgeFinset_card M; rw [hbd_empty, Finset.card_empty] at this
          have := M.bdLen_ge; omega
      intro x
      cases x with
      | none => exact Reachable.refl _
      | some τ =>
        by_contra hnot
        have hmem : τ.1 ∈ ℱ :=
          Finset.mem_filter.mpr ⟨τ.2, τ.2, fun h ↦ hnot (Finset.mem_filter.mp h).2⟩
        rw [hℱ_empty] at hmem; exact Finset.notMem_empty _ hmem
    exact (hreach u).symm.trans (hreach v)
  have hcard_edges : (cotree M).edgeFinset.card = (nonTreeEdges M).card := by
    symm
    let f : ∀ e ∈ nonTreeEdges M, Sym2 (Option ↥M.tris) := fun e he ↦
      let h := dual_endpoints_of_edge M ((mem_nonTreeEdges_iff M).mp he).1
      s(Classical.choose h, Classical.choose (Classical.choose_spec h))
    refine Finset.card_bij f ?_ ?_ ?_
    · intro e he
      have heG := ((mem_nonTreeEdges_iff M).mp he).1
      set h := dual_endpoints_of_edge M heG
      set x := Classical.choose h
      set y := Classical.choose (Classical.choose_spec h)
      obtain ⟨_, hbd_s, hint_s⟩ := Classical.choose_spec (Classical.choose_spec h)
      rw [mem_edgeFinset]
      change (cotree M).Adj x y
      by_cases hbd : e ∈ bdEdgeFinset M
      · obtain ⟨τ, heq, hiff⟩ := hbd_s hbd
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [show x = none from hx, show y = some τ from hy]
          exact ⟨e, he, hbd, (hiff τ).mpr rfl⟩
        · rw [show x = some τ from hx, show y = none from hy]
          exact ⟨e, he, hbd, (hiff τ).mpr rfl⟩
      · obtain ⟨τ₁, τ₂, hne, heq, hiff⟩ := hint_s hbd
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [show x = some τ₁ from hx, show y = some τ₂ from hy]
          exact ⟨hne, e, he, (hiff τ₁).mpr (Or.inl rfl), (hiff τ₂).mpr (Or.inr rfl)⟩
        · rw [show x = some τ₂ from hx, show y = some τ₁ from hy]
          exact ⟨hne.symm, e, he, (hiff τ₂).mpr (Or.inr rfl), (hiff τ₁).mpr (Or.inl rfl)⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hprop : ∀ {e} (he : e ∈ nonTreeEdges M),
          ∀ x y : Option ↥M.tris, f e he = s(x, y) →
            (cotree M).Adj x y ∧
            (∀ τ : ↥M.tris, x = some τ → ∀ v ∈ e, v ∈ τ.1) ∧
            (∀ τ : ↥M.tris, y = some τ → ∀ v ∈ e, v ∈ τ.1) ∧
            (x = none ∨ y = none → e ∈ bdEdgeFinset M) := by
        intro e he x y hf
        have heG := ((mem_nonTreeEdges_iff M).mp he).1
        set h := dual_endpoints_of_edge M heG
        obtain ⟨_, hbd_s, hint_s⟩ := Classical.choose_spec (Classical.choose_spec h)
        by_cases hbd : e ∈ bdEdgeFinset M
        · obtain ⟨τ, heq', hiff⟩ := hbd_s hbd
          have hxy : s(x, y) = s(none, some τ) := hf.symm.trans heq'
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨e, he, hbd, (hiff τ).mpr rfl⟩, (fun _ h' ↦ by cases h'),
              fun σ hσ ↦ Option.some.inj hσ ▸ (hiff τ).mpr rfl, fun _ ↦ hbd⟩
          · exact ⟨⟨e, he, hbd, (hiff τ).mpr rfl⟩,
              fun σ hσ ↦ Option.some.inj hσ ▸ (hiff τ).mpr rfl,
              (fun _ h' ↦ by cases h'), fun _ ↦ hbd⟩
        · obtain ⟨τ₁, τ₂, hne, heq', hiff⟩ := hint_s hbd
          have hxy : s(x, y) = s(some τ₁, some τ₂) := hf.symm.trans heq'
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨hne, e, he, (hiff τ₁).mpr (Or.inl rfl), (hiff τ₂).mpr (Or.inr rfl)⟩,
              fun σ hσ ↦ Option.some.inj hσ ▸ (hiff τ₁).mpr (Or.inl rfl),
              fun σ hσ ↦ Option.some.inj hσ ▸ (hiff τ₂).mpr (Or.inr rfl),
              fun h' ↦ by rcases h' with h' | h' <;> cases h'⟩
          · exact ⟨⟨hne.symm, e, he, (hiff τ₂).mpr (Or.inr rfl), (hiff τ₁).mpr (Or.inl rfl)⟩,
              fun σ hσ ↦ Option.some.inj hσ ▸ (hiff τ₂).mpr (Or.inr rfl),
              fun σ hσ ↦ Option.some.inj hσ ▸ (hiff τ₁).mpr (Or.inl rfl),
              fun h' ↦ by rcases h' with h' | h' <;> cases h'⟩
      set h₁ := dual_endpoints_of_edge M ((mem_nonTreeEdges_iff M).mp he₁).1
      set x := Classical.choose h₁; set y := Classical.choose (Classical.choose_spec h₁)
      obtain ⟨hadj, h1x, h1y, h1bd⟩ := hprop he₁ x y rfl
      obtain ⟨_, h2x, h2y, h2bd⟩ := hprop he₂ x y heq.symm
      obtain ⟨eStar, _, huniq⟩ := existsUnique_nonTreeEdge_of_cotree_adj M hadj
      exact (huniq e₁ ⟨he₁, h1x, h1y, h1bd⟩).trans (huniq e₂ ⟨he₂, h2x, h2y, h2bd⟩).symm
    · intro ef hef
      induction ef using Sym2.ind with | _ x y =>
        have hadj : (cotree M).Adj x y := mem_edgeFinset.mp hef
        obtain ⟨e, ⟨he, h1, h2, hbd_of⟩, _⟩ := existsUnique_nonTreeEdge_of_cotree_adj M hadj
        refine ⟨e, he, ?_⟩
        have heG := ((mem_nonTreeEdges_iff M).mp he).1
        set h := dual_endpoints_of_edge M heG
        obtain ⟨_, hbd_s, hint_s⟩ := Classical.choose_spec (Classical.choose_spec h)
        by_cases hbd : e ∈ bdEdgeFinset M
        · obtain ⟨τ, heq', hiff⟩ := hbd_s hbd
          change s(Classical.choose h, Classical.choose (Classical.choose_spec h)) = s(x, y)
          rw [heq']
          cases x with
          | none =>
            cases y with
            | none => exact hadj.elim
            | some σ => rw [(hiff σ).mp (h2 σ rfl)]
          | some σ₁ =>
            cases y with
            | none => rw [(hiff σ₁).mp (h1 σ₁ rfl), Sym2.eq_swap]
            | some σ₂ =>
              exfalso
              exact hadj.1 (((hiff σ₁).mp (h1 σ₁ rfl)).trans ((hiff σ₂).mp (h2 σ₂ rfl)).symm)
        · obtain ⟨τ₁, τ₂, hne, heq', hiff⟩ := hint_s hbd
          change s(Classical.choose h, Classical.choose (Classical.choose_spec h)) = s(x, y)
          rw [heq']
          cases x with
          | none => exact absurd (hbd_of (Or.inl rfl)) hbd
          | some σ₁ =>
            cases y with
            | none => exact absurd (hbd_of (Or.inr rfl)) hbd
            | some σ₂ =>
              have hσ₁ := (hiff σ₁).mp (h1 σ₁ rfl)
              have hσ₂ := (hiff σ₂).mp (h2 σ₂ rfl)
              rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
              · exact absurd rfl hadj.1
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hadj.1
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, hcard_edges]
  have htree_sub : M.spt.tree.edgeFinset ⊆ M.G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono M.tree_le (mem_edgeFinset.mp he))
  have hnt_card : (nonTreeEdges M).card = M.G.edgeFinset.card - M.spt.tree.edgeFinset.card := by
    simp only [nonTreeEdges, Finset.card_sdiff, Finset.inter_eq_left.mpr htree_sub]
  have heuler := M.euler_formula
  have hT_card : M.spt.tree.edgeFinset.card + 1 = M.spt.verts.card := by
    have := M.spt.isTree.card_edgeFinset
    rwa [Fintype.card_coe] at this
  have hT_le_G : M.spt.tree.edgeFinset.card ≤ M.G.edgeFinset.card := Finset.card_le_card htree_sub
  have hopt_card : Fintype.card (Option ↥M.tris) = M.tris.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  omega

end DualCotree

end Papers.arxiv_2103_05931
