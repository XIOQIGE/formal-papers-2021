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

public import Papers.arxiv_2103_05931.TerrainCotree

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental-Cycle Subtree Cuts and Boundary Prefix Sweep on Terrains

Building on `cotree M` (`TerrainCotree.lean`), this module proves the two structural cut theorems
used to establish Theorem 4 (`thm7`) on polyhedral terrains:

1. **Subtree fundamental-cycle cuts (`subTrisOf M x y`)**: exact boundary `bdEdges_subTrisOf`
   (single non-tree edge plus shortest-path tree path) and parent-triangle plus `≤ 2` strictly
   smaller child-subtrees decomposition (`subTrisOf_decomp`).
2. **Boundary prefix sweep (`prefixSweep M m`)**: monotone partition of `M.tris` into pairwise
   disjoint root-incident branches `bdBranch M j`, with `cutEdges M (prefixSweep M m)` contained in
   the single root-to-`M.bdVert m` tree path (`cutEdges_prefixSweep_subset`).
-/

public section

open scoped BigOperators
open SimpleGraph

namespace Papers.arxiv_2103_05931

section SubtreesAndSweep

variable {T : PolyhedralTerrain} {P : Finset ↥T.surface} (M : GluedTriangulation T P)

/-- Unique simple path in `M.spt.tree` between `u` and `v`. -/
noncomputable def treePath (u v : ↥M.spt.verts) : M.spt.tree.Walk u v :=
  (M.spt.isTree.existsUnique_path u v).choose

theorem treePath_isPath (u v : ↥M.spt.verts) : (treePath M u v).IsPath :=
  (M.spt.isTree.existsUnique_path u v).choose_spec.1

theorem treePath_unique {u v : ↥M.spt.verts} (p : M.spt.tree.Walk u v) (hp : p.IsPath) :
    p = treePath M u v :=
  (M.spt.isTree.existsUnique_path u v).choose_spec.2 p hp

/-- Triangle subset on the `y`-side of a directed cotree edge `(x, y)` (where `x` is on the
`none`-side of bridge `s(x, y)`). -/
noncomputable def subTrisOf (x y : Option ↥M.tris) : Finset (Finset ↥M.spt.verts) := by
  classical
  exact M.tris.filter fun τ ↦
    ∃ h : τ ∈ M.tris, ((cotree M).deleteEdges {s(x, y)}).Reachable y (some ⟨τ, h⟩)

theorem subTrisOf_subset (x y : Option ↥M.tris) : subTrisOf M x y ⊆ M.tris := by
  classical
  exact Finset.filter_subset _ _

theorem mem_subTrisOf_iff {x y : Option ↥M.tris} {τ : ↥M.tris} :
    τ.1 ∈ subTrisOf M x y ↔ ((cotree M).deleteEdges {s(x, y)}).Reachable y (some τ) := by
  classical
  rw [subTrisOf, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨τ.2, τ.2, h⟩⟩

/-- **Fundamental-cycle cut theorem**: for any directed cotree edge `(x, y)` with `x` on the
`none`-side of `s(x, y)` and corresponding non-tree edge `s(u₀, v₀)`, the mod-2 boundary of
`subTrisOf M x y` equals `insert s(u₀, v₀) (treePath M u₀ v₀).edges.toFinset`. -/
theorem bdEdges_subTrisOf {x y : Option ↥M.tris} (hxy : (cotree M).Adj x y)
    (hx_root : ((cotree M).deleteEdges {s(x, y)}).Reachable none x)
    {u₀ v₀ : ↥M.spt.verts}
    (he0 : s(u₀, v₀) ∈ nonTreeEdges M ∧
      (∀ τ : ↥M.tris, x = some τ → ∀ v ∈ s(u₀, v₀), v ∈ τ.1) ∧
      (∀ τ : ↥M.tris, y = some τ → ∀ v ∈ s(u₀, v₀), v ∈ τ.1) ∧
      (x = none ∨ y = none → s(u₀, v₀) ∈ bdEdgeFinset M)) :
    bdEdges M (subTrisOf M x y) = insert s(u₀, v₀) (treePath M u₀ v₀).edges.toFinset := by
  classical
  have hbr : (cotree M).IsBridge s(x, y) :=
    (isAcyclic_iff_forall_adj_isBridge.mp M.cotree_isTree.isAcyclic) hxy
  have hnot_xy : ¬ ((cotree M).deleteEdges {s(x, y)}).Reachable x y := isBridge_iff.mp hbr
  have hy_not_none : y ≠ none := fun hy ↦ hnot_xy (hy ▸ hx_root.symm)
  obtain ⟨τ₀, rfl⟩ : ∃ τ₀ : ↥M.tris, y = some τ₀ := Option.ne_none_iff_exists'.mp hy_not_none
  have hτ₀_in : τ₀.1 ∈ subTrisOf M x (some τ₀) :=
    (mem_subTrisOf_iff M).mpr (Reachable.refl _)
  have he0_in : s(u₀, v₀) ∈ bdEdges M (subTrisOf M x (some τ₀)) := by
    have he0G := ((mem_nonTreeEdges_iff M).mp he0.1).1
    cases x with
    | none =>
      have hbd := he0.2.2.2 (Or.inl rfl)
      have h1 := (edge_inc_card_sym2 M he0G).1 hbd
      have hfilt : (subTrisOf M none (some τ₀)).filter
          (fun τ ↦ ∀ v ∈ s(u₀, v₀), v ∈ τ) = {τ₀.1} := by
        obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp h1
        have hτ₀_eq : τ₀.1 = σ := by
          have : τ₀.1 ∈ M.tris.filter (fun τ ↦ ∀ v ∈ s(u₀, v₀), v ∈ τ) :=
            Finset.mem_filter.mpr ⟨τ₀.2, he0.2.2.1 τ₀ rfl⟩
          rw [hσ, Finset.mem_singleton] at this; exact this
        ext τ; constructor
        · intro hτ
          have h1' : τ ∈ M.tris.filter (fun t ↦ ∀ v ∈ s(u₀, v₀), v ∈ t) :=
            Finset.mem_filter.mpr ⟨subTrisOf_subset M _ _ (Finset.mem_filter.mp hτ).1,
              (Finset.mem_filter.mp hτ).2⟩
          rw [hσ, Finset.mem_singleton] at h1'; rw [Finset.mem_singleton, h1', ← hτ₀_eq]
        · intro hτ; rw [Finset.mem_singleton.mp hτ]
          exact Finset.mem_filter.mpr ⟨hτ₀_in, he0.2.2.1 τ₀ rfl⟩
      exact (mem_bdEdges_iff M).mpr ⟨he0G, by rw [hfilt, Finset.card_singleton]; exact odd_one⟩
    | some τx =>
      have hτx_not : τx.1 ∉ subTrisOf M (some τx) (some τ₀) := fun h ↦
        hnot_xy ((mem_subTrisOf_iff M).mp h).symm
      have he0_cut : s(u₀, v₀) ∈ cutEdges M (subTrisOf M (some τx) (some τ₀)) :=
        (mem_cutEdges_iff M).mpr ⟨he0G, ⟨τ₀.1, hτ₀_in, he0.2.2.1 τ₀ rfl⟩,
          ⟨τx.1, Finset.mem_sdiff.mpr ⟨τx.2, hτx_not⟩, he0.2.1 τx rfl⟩⟩
      exact cutEdges_subset_bdEdges M (subTrisOf_subset M _ _) he0_cut
  have hsub_tree : bdEdges M (subTrisOf M x (some τ₀)) \ {s(u₀, v₀)} ⊆ M.spt.tree.edgeFinset := by
    intro e he
    obtain ⟨he_bd, he_ne⟩ := Finset.mem_sdiff.mp he
    rw [Finset.mem_singleton] at he_ne
    obtain ⟨heG, hodd⟩ := (mem_bdEdges_iff M).mp he_bd
    by_contra hnotT
    have he_nt : e ∈ nonTreeEdges M :=
      (mem_nonTreeEdges_iff M).mpr ⟨heG, fun ht ↦ hnotT (mem_edgeFinset.mpr ht)⟩
    obtain ⟨_, _, _, hbd_s, _⟩ := dual_endpoints_of_edge M heG
    have he_ne_dual : ∀ u v : Option ↥M.tris, (cotree M).Adj u v →
        (∀ τ : ↥M.tris, u = some τ → ∀ w ∈ e, w ∈ τ.1) →
        (∀ τ : ↥M.tris, v = some τ → ∀ w ∈ e, w ∈ τ.1) →
        (u = none ∨ v = none → e ∈ bdEdgeFinset M) →
        s(u, v) ≠ s(x, some τ₀) := by
      intro u v huv hu hv hbd_uv hEq
      obtain ⟨_, _, huniq⟩ := existsUnique_nonTreeEdge_of_cotree_adj M hxy
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he_ne ((huniq e ⟨he_nt, hu, hv, hbd_uv⟩).trans (huniq s(u₀, v₀) he0).symm)
      · exact he_ne ((huniq e ⟨he_nt, hv, hu, fun h ↦ hbd_uv h.symm⟩).trans
          (huniq s(u₀, v₀) he0).symm)
    by_cases hbd : e ∈ bdEdgeFinset M
    · obtain ⟨τ, _, hτ_iff⟩ := hbd_s hbd
      have hτ_in : τ.1 ∈ subTrisOf M x (some τ₀) := by
        by_contra hnot
        have h0 : ((subTrisOf M x (some τ₀)).filter fun σ ↦ ∀ w ∈ e, w ∈ σ).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro σ hσ; obtain ⟨hσS, hσe⟩ := Finset.mem_filter.mp hσ
          have hEq := (hτ_iff ⟨σ, subTrisOf_subset M _ _ hσS⟩).mp hσe
          exact hnot (congrArg Subtype.val hEq ▸ hσS)
        rw [h0] at hodd; exact Nat.not_odd_zero hodd
      have hadj : (cotree M).Adj none (some τ) :=
        (cotree_adj_none_some M τ).mpr ⟨e, he_nt, hbd, (hτ_iff τ).mpr rfl⟩
      have hne_s := he_ne_dual none (some τ) hadj (fun _ h ↦ by cases h)
        (fun σ hσ ↦ Option.some.inj hσ ▸ (hτ_iff τ).mpr rfl) (fun _ ↦ hbd)
      have hadj' : ((cotree M).deleteEdges {s(x, some τ₀)}).Adj none (some τ) :=
        ⟨hadj, fun h ↦ hne_s (Set.mem_singleton_iff.mp h.1)⟩
      exact hnot_xy (hx_root.symm.trans (hadj'.reachable.trans
        ((mem_subTrisOf_iff M).mp hτ_in).symm))
    · have he_cut : e ∈ cutEdges M (subTrisOf M x (some τ₀)) := by
        rw [cutEdges_eq_bdEdges_sdiff_bd M (subTrisOf_subset M _ _)]
        exact Finset.mem_sdiff.mpr ⟨he_bd, hbd⟩
      obtain ⟨_, ⟨τ₁, hτ₁, he₁⟩, ⟨τ₂, hτ₂s, he₂⟩⟩ := (mem_cutEdges_iff M).mp he_cut
      obtain ⟨hτ₂_m, hτ₂_n⟩ := Finset.mem_sdiff.mp hτ₂s
      have h1_m := subTrisOf_subset M _ _ hτ₁
      have hne12 : (⟨τ₁, h1_m⟩ : ↥M.tris) ≠ ⟨τ₂, hτ₂_m⟩ := fun h ↦
        hτ₂_n (Subtype.mk.inj h ▸ hτ₁)
      have hadj : (cotree M).Adj (some ⟨τ₁, h1_m⟩) (some ⟨τ₂, hτ₂_m⟩) :=
        (cotree_adj_some_some M _ _).mpr ⟨hne12, e, he_nt, he₁, he₂⟩
      have hne_s := he_ne_dual (some ⟨τ₁, h1_m⟩) (some ⟨τ₂, hτ₂_m⟩) hadj
        (fun σ hσ ↦ Option.some.inj hσ ▸ he₁) (fun σ hσ ↦ Option.some.inj hσ ▸ he₂)
        (fun h ↦ by rcases h with h | h <;> cases h)
      have hadj' : ((cotree M).deleteEdges {s(x, some τ₀)}).Adj
          (some ⟨τ₁, h1_m⟩) (some ⟨τ₂, hτ₂_m⟩) :=
        ⟨hadj, fun h ↦ hne_s (Set.mem_singleton_iff.mp h.1)⟩
      exact hτ₂_n ((mem_subTrisOf_iff M (τ := ⟨τ₂, hτ₂_m⟩)).mpr
        (((mem_subTrisOf_iff M (τ := ⟨τ₁, h1_m⟩)).mp hτ₁).trans hadj'.reachable))
  let p₀ := treePath M u₀ v₀
  have hp₀_sub : p₀.edges.toFinset ⊆ M.spt.tree.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (p₀.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have he0_notP : s(u₀, v₀) ∉ p₀.edges.toFinset := fun h ↦
    ((mem_nonTreeEdges_iff M).mp he0.1).2 (mem_edgeFinset.mp (hp₀_sub h))
  let Δ := symmDiff (bdEdges M (subTrisOf M x (some τ₀))) (insert s(u₀, v₀) p₀.edges.toFinset)
  have hΔ_sub : Δ ⊆ M.spt.tree.edgeFinset := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsub_tree (Finset.mem_sdiff.mpr ⟨h1, fun hEq ↦
        h2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hEq)))⟩)
    · rcases Finset.mem_insert.mp h1 with rfl | hP
      · exact absurd he0_in h2
      · exact hp₀_sub hP
  have hΔ_even : ∀ v : ↥M.spt.verts, Even (Δ.filter fun e ↦ v ∈ e).card := by
    intro v
    rw [even_iff_zmod2_eq_zero, card_filter_symmDiff_zmod2,
      (even_iff_zmod2_eq_zero _).mp (bdEdges_even_deg M (subTrisOf_subset M _ _) v), zero_add]
    have hins : ((insert s(u₀, v₀) p₀.edges.toFinset).filter fun e ↦ v ∈ e).card =
        (if v ∈ s(u₀, v₀) then 1 else 0) + (p₀.edges.toFinset.filter fun e ↦ v ∈ e).card := by
      by_cases hv : v ∈ s(u₀, v₀)
      · simp only [Finset.filter_insert, hv, ↓reduceIte,
          Finset.card_insert_of_notMem (fun h ↦ he0_notP (Finset.mem_filter.mp h).1), add_comm]
      · simp only [Finset.filter_insert, hv, ↓reduceIte, zero_add]
    rw [hins, Nat.cast_add, trail_edges_deg_zmod2 p₀ (treePath_isPath M u₀ v₀).edges_nodup v]
    have hne_uv : u₀ ≠ v₀ := M.G.ne_of_adj ((mem_nonTreeEdges_iff M).mp he0.1).1
    have hind : (((if v ∈ s(u₀, v₀) then (1 : ℕ) else 0) : ℕ) : ZMod 2) =
        (if v = u₀ then (1 : ZMod 2) else 0) + (if v = v₀ then (1 : ZMod 2) else 0) := by
      by_cases h1 : v = u₀
      · subst h1; simp [hne_uv]
      · by_cases h2 : v = v₀
        · subst h2; simp [Ne.symm hne_uv]
        · simp [Sym2.mem_iff, h1, h2]
    rw [hind, zmod2_add_self]
  exact symmDiff_eq_bot.mp (empty_of_even_deg_sub_tree M.spt.isTree Δ hΔ_sub hΔ_even)

/-- **Parent-triangle + `≤ 2` child-subtrees decomposition**: for any directed cotree edge
`(x, some τ₀)` with `x` on the `none`-side of `s(x, some τ₀)`, writing `τ₀ = {u₀, v₀, w₀}` with
parent non-tree edge `s(u₀, v₀)`, the subtree `subTrisOf M x (some τ₀)` decomposes as
`{τ₀.1} ∪ S₁ ∪ S₂` where each `Sᵢ` is either `∅` or a strictly smaller child subtree
`subTrisOf M (some τ₀) (some τᵢ)` containing the shared edge (`{v₀, w₀}` for `S₁`, `{w₀, u₀}` for
`S₂`). -/
theorem subTrisOf_decomp {x : Option ↥M.tris} {τ₀ : ↥M.tris}
    (hxy : (cotree M).Adj x (some τ₀))
    (hx_root : ((cotree M).deleteEdges {s(x, some τ₀)}).Reachable none x) :
    ∃ (u₀ v₀ w₀ : ↥M.spt.verts) (S₁ S₂ : Finset (Finset ↥M.spt.verts)),
      τ₀.1 = {u₀, v₀, w₀} ∧
      s(u₀, v₀) ∈ nonTreeEdges M ∧
      subTrisOf M x (some τ₀) = {τ₀.1} ∪ S₁ ∪ S₂ ∧
      S₁ ⊆ subTrisOf M x (some τ₀) ∧ S₂ ⊆ subTrisOf M x (some τ₀) ∧
      S₁.card < (subTrisOf M x (some τ₀)).card ∧ S₂.card < (subTrisOf M x (some τ₀)).card ∧
      (S₁ = ∅ ∨ ∃ (τ₁ : ↥M.tris), (cotree M).Adj (some τ₀) (some τ₁) ∧
        ((cotree M).deleteEdges {s(some τ₀, some τ₁)}).Reachable none (some τ₀) ∧
        S₁ = subTrisOf M (some τ₀) (some τ₁) ∧
        v₀.1 ∈ regionOf M S₁ ∧ w₀.1 ∈ regionOf M S₁) ∧
      (S₂ = ∅ ∨ ∃ (τ₂ : ↥M.tris), (cotree M).Adj (some τ₀) (some τ₂) ∧
        ((cotree M).deleteEdges {s(some τ₀, some τ₂)}).Reachable none (some τ₀) ∧
        S₂ = subTrisOf M (some τ₀) (some τ₂) ∧
        w₀.1 ∈ regionOf M S₂ ∧ u₀.1 ∈ regionOf M S₂) := by
  classical
  have hbr : (cotree M).IsBridge s(x, some τ₀) :=
    (isAcyclic_iff_forall_adj_isBridge.mp M.cotree_isTree.isAcyclic) hxy
  have hnot_xy : ¬ ((cotree M).deleteEdges {s(x, some τ₀)}).Reachable x (some τ₀) :=
    isBridge_iff.mp hbr
  obtain ⟨e₀, ⟨he0_nt, he0_x, he0_y, he0_bd⟩, he0_uniq⟩ :=
    existsUnique_nonTreeEdge_of_cotree_adj M hxy
  obtain ⟨a, b, c, hτ₀_abc, htri⟩ := M.tri_spec τ₀.1 τ₀.2
  have he0_in_τ : ∀ v ∈ e₀, v ∈ τ₀.1 := he0_y τ₀ rfl
  have halign : ∃ u₀ v₀ w₀ : ↥M.spt.verts, τ₀.1 = {u₀, v₀, w₀} ∧ e₀ = s(u₀, v₀) ∧
      M.G.Adj v₀ w₀ ∧ M.G.Adj w₀ u₀ := by
    induction e₀ using Sym2.ind with | _ p q =>
      have hpq : M.G.Adj p q := ((mem_nonTreeEdges_iff M).mp he0_nt).1
      have hp : p ∈ ({a, b, c} : Finset _) := hτ₀_abc ▸ he0_in_τ p (Sym2.mem_mk_left _ _)
      have hq : q ∈ ({a, b, c} : Finset _) := hτ₀_abc ▸ he0_in_τ q (Sym2.mem_mk_right _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      have hne := M.G.ne_of_adj hpq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ⟨p, q, c, hτ₀_abc, rfl, htri.adj_bc, htri.adj_ca⟩
      · exact ⟨p, q, b, by rw [hτ₀_abc]; ext z; simp; tauto, rfl,
          htri.adj_bc.symm, htri.adj_ab.symm⟩
      · exact ⟨p, q, c, by rw [hτ₀_abc]; ext z; simp; tauto, rfl,
          htri.adj_ca.symm, htri.adj_bc.symm⟩
      · exact absurd rfl hne
      · exact ⟨p, q, a, by rw [hτ₀_abc]; ext z; simp; tauto, rfl, htri.adj_ca, htri.adj_ab⟩
      · exact ⟨p, q, b, by rw [hτ₀_abc]; ext z; simp; tauto, rfl, htri.adj_ab, htri.adj_bc⟩
      · exact ⟨p, q, a, by rw [hτ₀_abc]; ext z; simp; tauto, rfl,
          htri.adj_ab.symm, htri.adj_ca.symm⟩
      · exact absurd rfl hne
  obtain ⟨u₀, v₀, w₀, hτ₀_eq, rfl, hvw_adj, hwu_adj⟩ := halign
  have hchild_props : ∀ z : Option ↥M.tris, (cotree M).Adj (some τ₀) z → z ≠ x →
      ∃ τz : ↥M.tris, z = some τz ∧
        ((cotree M).deleteEdges {s(some τ₀, some τz)}).Reachable none (some τ₀) ∧
        subTrisOf M (some τ₀) (some τz) ⊆ subTrisOf M x (some τ₀) ∧
        τ₀.1 ∉ subTrisOf M (some τ₀) (some τz) := by
    intro z hτz hz_ne
    have hnot_z_x : ¬ ((cotree M).deleteEdges {s(x, some τ₀)}).Reachable x z := fun hrxz ↦ by
      have hadj' : ((cotree M).deleteEdges {s(x, some τ₀)}).Adj z (some τ₀) :=
        ⟨hτz.symm, fun h ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hz_ne h1
          · exact hxy.ne.symm h2⟩
      exact hnot_xy (hrxz.trans hadj'.reachable)
    have hz_ne_none : z ≠ none := fun h ↦ hnot_z_x (h ▸ hx_root.symm)
    obtain ⟨τz, rfl⟩ := Option.ne_none_iff_exists'.mp hz_ne_none
    have hbr_z : (cotree M).IsBridge s(some τ₀, some τz) :=
      (isAcyclic_iff_forall_adj_isBridge.mp M.cotree_isTree.isAcyclic) hτz
    have hnot_τ0_τz :
        ¬ ((cotree M).deleteEdges {s(some τ₀, some τz)}).Reachable (some τ₀) (some τz) :=
      isBridge_iff.mp hbr_z
    have hroot_τ0 : ((cotree M).deleteEdges {s(some τ₀, some τz)}).Reachable none (some τ₀) := by
      obtain ⟨p⟩ := hx_root
      have hp_no_τ0 : some τ₀ ∉ p.support := fun hmem ↦
        hnot_xy ((p.dropUntil (some τ₀) hmem).reachable.symm)
      have hp_tr : ((cotree M).deleteEdges {s(some τ₀, some τz)}).Reachable none x :=
        ⟨p.transfer _ fun e he ↦ by
          have hp_e := p.edges_subset_edgeSet he
          rw [edgeSet_deleteEdges] at hp_e ⊢
          refine ⟨hp_e.1, fun hEq ↦ ?_⟩
          exact hp_no_τ0
            (Walk.fst_mem_support_of_mem_edges p ((Set.mem_singleton_iff.mp hEq) ▸ he))⟩
      have hxy' : ((cotree M).deleteEdges {s(some τ₀, some τz)}).Adj x (some τ₀) :=
        ⟨hxy, fun h ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy.ne h1
          · exact hz_ne h1.symm⟩
      exact hp_tr.trans hxy'.reachable
    have hsub : subTrisOf M (some τ₀) (some τz) ⊆ subTrisOf M x (some τ₀) := by
      intro τ hτ
      have hτ_m := subTrisOf_subset M _ _ hτ
      obtain ⟨q⟩ := (mem_subTrisOf_iff M (τ := ⟨τ, hτ_m⟩)).mp hτ
      have hq_no_τ0 : some τ₀ ∉ q.support := fun hmem ↦
        hnot_τ0_τz (q.takeUntil (some τ₀) hmem).reachable.symm
      have hq_tr : ((cotree M).deleteEdges {s(x, some τ₀)}).Reachable (some τz) (some ⟨τ, hτ_m⟩) :=
        ⟨q.transfer _ fun e he ↦ by
          have hq_e := q.edges_subset_edgeSet he
          rw [edgeSet_deleteEdges] at hq_e ⊢
          refine ⟨hq_e.1, fun hEq ↦ ?_⟩
          exact hq_no_τ0
            (Walk.snd_mem_support_of_mem_edges q ((Set.mem_singleton_iff.mp hEq) ▸ he))⟩
      have hτz' : ((cotree M).deleteEdges {s(x, some τ₀)}).Adj (some τ₀) (some τz) :=
        ⟨hτz, fun h ↦ by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hxy.ne h1.symm
          · exact hz_ne h2⟩
      exact (mem_subTrisOf_iff M (τ := ⟨τ, hτ_m⟩)).mpr (hτz'.reachable.trans hq_tr)
    have hnot_self : τ₀.1 ∉ subTrisOf M (some τ₀) (some τz) := fun h ↦
      hnot_τ0_τz ((mem_subTrisOf_iff M).mp h).symm
    exact ⟨τz, rfl, hroot_τ0, hsub, hnot_self⟩
  have hbuild_child : ∀ (p q : ↥M.spt.verts), M.G.Adj p q →
      p ∈ τ₀.1 → q ∈ τ₀.1 → s(p, q) ≠ s(u₀, v₀) →
      ∃ S : Finset (Finset ↥M.spt.verts),
        S ⊆ subTrisOf M x (some τ₀) ∧ S.card < (subTrisOf M x (some τ₀)).card ∧
        (S = ∅ ∨ ∃ (τc : ↥M.tris), (cotree M).Adj (some τ₀) (some τc) ∧
          ((cotree M).deleteEdges {s(some τ₀, some τc)}).Reachable none (some τ₀) ∧
          S = subTrisOf M (some τ₀) (some τc) ∧
          p.1 ∈ regionOf M S ∧ q.1 ∈ regionOf M S) ∧
        (∀ z : Option ↥M.tris, (cotree M).Adj (some τ₀) z → z ≠ x →
          (∀ σ : ↥M.tris, z = some σ → p ∈ σ.1 ∧ q ∈ σ.1) →
          subTrisOf M (some τ₀) z ⊆ S) := by
    intro p q hpq hpτ hqτ hne_e0
    by_cases hnt : s(p, q) ∈ nonTreeEdges M
    · obtain ⟨_, _, _, _, hint_s⟩ := dual_endpoints_of_edge M (e := s(p, q)) hpq
      have hnot_bd : s(p, q) ∉ bdEdgeFinset M := by
        intro hbd
        have hadj_none : (cotree M).Adj (some τ₀) none :=
          (cotree_adj_some_none M τ₀).mpr ⟨s(p, q), hnt, hbd,
            fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
        have hne_x : (none : Option ↥M.tris) ≠ x := by
          intro hx_none
          subst hx_none
          obtain ⟨_, _, huniq⟩ := existsUnique_nonTreeEdge_of_cotree_adj M hxy
          have h1 := huniq s(p, q) ⟨hnt, (fun _ h ↦ by cases h),
            fun σ hσ ↦ Option.some.inj hσ ▸ fun v hv ↦ by
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption, fun _ ↦ hbd⟩
          have h2 := huniq s(u₀, v₀) ⟨he0_nt, he0_x, he0_y, he0_bd⟩
          exact hne_e0 (h1.trans h2.symm)
        obtain ⟨_, hz_eq, _, _, _⟩ := hchild_props none hadj_none hne_x
        cases hz_eq
      obtain ⟨τ₁, τ₂, hne12, _, hiff⟩ := hint_s hnot_bd
      have hτ₀_is := (hiff τ₀).mp fun v hv ↦ by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      have hex_c : ∃ τc : ↥M.tris, τc ≠ τ₀ ∧ p ∈ τc.1 ∧ q ∈ τc.1 ∧
          (∀ σ : ↥M.tris, (p ∈ σ.1 ∧ q ∈ σ.1) → σ = τ₀ ∨ σ = τc) := by
        rcases hτ₀_is with rfl | rfl
        · exact ⟨τ₂, hne12.symm, (hiff τ₂).mpr (Or.inr rfl) p (Sym2.mem_mk_left _ _),
            (hiff τ₂).mpr (Or.inr rfl) q (Sym2.mem_mk_right _ _),
            fun σ ⟨hpσ, hqσ⟩ ↦ (hiff σ).mp fun v hv ↦ by
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
        · exact ⟨τ₁, hne12, (hiff τ₁).mpr (Or.inl rfl) p (Sym2.mem_mk_left _ _),
            (hiff τ₁).mpr (Or.inl rfl) q (Sym2.mem_mk_right _ _),
            fun σ ⟨hpσ, hqσ⟩ ↦ ((hiff σ).mp fun v hv ↦ by
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption).symm⟩
      obtain ⟨τc, hτc_ne, hp_c, hq_c, hσ_only⟩ := hex_c
      have hadj_c : (cotree M).Adj (some τ₀) (some τc) :=
        (cotree_adj_some_some M τ₀ τc).mpr ⟨hτc_ne.symm, s(p, q), hnt,
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption,
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
      have hτc_ne_x : some τc ≠ x := by
        intro hEq; subst hEq
        have h1 := he0_uniq s(p, q) ⟨hnt,
          fun σ hσ ↦ Option.some.inj hσ ▸ fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption,
          fun σ hσ ↦ Option.some.inj hσ ▸ fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption,
          fun h ↦ by rcases h with h | h <;> cases h⟩
        exact hne_e0 h1
      obtain ⟨τc', hEq', hroot_c, hsub_c, hnot_self⟩ := hchild_props (some τc) hadj_c hτc_ne_x
      rcases Option.some.inj hEq' with rfl
      have hcard_lt : (subTrisOf M (some τ₀) (some τc)).card < (subTrisOf M x (some τ₀)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_c, fun hEq ↦
          hnot_self (hEq.symm ▸ (mem_subTrisOf_iff M).mpr (Reachable.refl _))⟩)
      have hτc_in : τc.1 ∈ subTrisOf M (some τ₀) (some τc) :=
        (mem_subTrisOf_iff M).mpr (Reachable.refl _)
      refine ⟨subTrisOf M (some τ₀) (some τc), hsub_c, hcard_lt,
        Or.inr ⟨τc, hadj_c, hroot_c, rfl,
          (mem_regionOf_iff M).mpr ⟨τc.1, hτc_in, vert_mem_triClosed M τc.2 hp_c⟩,
          (mem_regionOf_iff M).mpr ⟨τc.1, hτc_in, vert_mem_triClosed M τc.2 hq_c⟩⟩,
        fun z hadj_z hz_ne hz_pq ↦ ?_⟩
      obtain ⟨τz, rfl, _, _, _⟩ := hchild_props z hadj_z hz_ne
      rcases hσ_only τz (hz_pq τz rfl) with rfl | rfl
      · exact absurd rfl ((cotree_adj_some_some M _ _).mp hadj_z).1
      · exact Finset.Subset.rfl
    · have hτ₀_in : τ₀.1 ∈ subTrisOf M x (some τ₀) :=
        (mem_subTrisOf_iff M).mpr (Reachable.refl _)
      refine ⟨∅, Finset.empty_subset _, Finset.card_pos.mpr ⟨τ₀.1, hτ₀_in⟩, Or.inl rfl,
        fun z hadj_z hz_ne hz_pq ↦ ?_⟩
      exfalso
      obtain ⟨τz, rfl, _, _, _⟩ := hchild_props z hadj_z hz_ne
      obtain ⟨hτ_ne, e, he_nt, he_τ0, he_τz⟩ := (cotree_adj_some_some M _ _).mp hadj_z
      have he_eq : e = s(p, q) := by
        by_contra hne_e
        induction e using Sym2.ind with | _ r s =>
          have hrs : M.G.Adj r s := ((mem_nonTreeEdges_iff M).mp he_nt).1
          have hsub1 : ({p, q, r, s} : Finset _) ⊆ τ₀.1 := fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact hpτ
            · exact hqτ
            · exact he_τ0 _ (Sym2.mem_mk_left _ _)
            · exact he_τ0 _ (Sym2.mem_mk_right _ _)
          have hsub2 : ({p, q, r, s} : Finset _) ⊆ τz.1 := fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact (hz_pq τz rfl).1
            · exact (hz_pq τz rfl).2
            · exact he_τz _ (Sym2.mem_mk_left _ _)
            · exact he_τz _ (Sym2.mem_mk_right _ _)
          have hge3 : 3 ≤ ({p, q, r, s} : Finset _).card := by
            have hnot_sub : ¬ ({r, s} : Finset _) ⊆ {p, q} := fun hs ↦ by
              have hr : r = p ∨ r = q := by simpa using hs (Finset.mem_insert_self _ _)
              have hs' : s = p ∨ s = q := by
                simpa using hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              rcases hr with rfl | rfl <;> rcases hs' with rfl | rfl
              · exact M.G.ne_of_adj hrs rfl
              · exact hne_e rfl
              · exact hne_e Sym2.eq_swap
              · exact M.G.ne_of_adj hrs rfl
            obtain ⟨w, hw2, hw1⟩ := Finset.not_subset.mp hnot_sub
            have h3 : ({w, p, q} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem hw1, Finset.card_pair (M.G.ne_of_adj hpq)]
            rw [← h3]
            refine Finset.card_le_card fun z hz ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw2 ⊢
            rcases hz with rfl | rfl | rfl
            · rcases hw2 with rfl | rfl <;> tauto
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          have hEq1 := Finset.eq_of_subset_of_card_le hsub1
            (by rw [tri_card_eq_three M τ₀.2]; omega)
          have hEq2 := Finset.eq_of_subset_of_card_le hsub2
            (by rw [tri_card_eq_three M τz.2]; omega)
          exact hτ_ne (Subtype.ext (hEq1.symm.trans hEq2))
      exact hnt (he_eq ▸ he_nt)
  have hu_ne_v : u₀ ≠ v₀ := M.G.ne_of_adj ((mem_nonTreeEdges_iff M).mp he0_nt).1
  have hv_ne_w : v₀ ≠ w₀ := M.G.ne_of_adj hvw_adj
  have hw_ne_u : w₀ ≠ u₀ := M.G.ne_of_adj hwu_adj
  have h1_ne : s(v₀, w₀) ≠ s(u₀, v₀) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hu_ne_v h1.symm
    · exact hw_ne_u h2
  have h2_ne : s(w₀, u₀) ≠ s(u₀, v₀) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hw_ne_u h1
    · exact hv_ne_w h1.symm
  obtain ⟨S₁, hS1_sub, hS1_lt, hS1_spec, hS1_cov⟩ :=
    hbuild_child v₀ w₀ hvw_adj (by rw [hτ₀_eq]; simp) (by rw [hτ₀_eq]; simp) h1_ne
  obtain ⟨S₂, hS2_sub, hS2_lt, hS2_spec, hS2_cov⟩ :=
    hbuild_child w₀ u₀ hwu_adj (by rw [hτ₀_eq]; simp) (by rw [hτ₀_eq]; simp) h2_ne
  refine ⟨u₀, v₀, w₀, S₁, S₂, hτ₀_eq, he0_nt, ?_, hS1_sub, hS2_sub, hS1_lt, hS2_lt,
    hS1_spec, hS2_spec⟩
  apply Finset.Subset.antisymm
  · intro τ hτ
    have hτ_m := subTrisOf_subset M _ _ hτ
    by_cases hEq : τ = τ₀.1
    · rw [hEq]; simp
    · obtain ⟨p, hp⟩ := ((mem_subTrisOf_iff M (τ := ⟨τ, hτ_m⟩)).mp hτ).exists_isPath
      cases p with
      | nil => exact absurd rfl hEq
      | @cons _ z _ hadj' rest =>
        have hadj_z : (cotree M).Adj (some τ₀) z := hadj'.1
        have hz_ne_x : z ≠ x := fun hzx ↦ by
          subst hzx
          exact hadj'.2 ⟨Set.mem_singleton_iff.mpr Sym2.eq_swap, hxy.ne.symm⟩
        obtain ⟨τz, rfl, _, _, _⟩ := hchild_props z hadj_z hz_ne_x
        have hτ_in_z : τ ∈ subTrisOf M (some τ₀) (some τz) := by
          have hno_τ0 : some τ₀ ∉ rest.support := (Walk.cons_isPath_iff hadj' rest).mp hp |>.2
          refine (mem_subTrisOf_iff M (τ := ⟨τ, hτ_m⟩)).mpr ⟨rest.transfer _ fun e he ↦ ?_⟩
          have hr_e := rest.edges_subset_edgeSet he
          rw [edgeSet_deleteEdges] at hr_e ⊢
          refine ⟨hr_e.1, fun hEq' ↦ ?_⟩
          exact hno_τ0
            (Walk.fst_mem_support_of_mem_edges rest ((Set.mem_singleton_iff.mp hEq') ▸ he))
        obtain ⟨hτ_ne, e, he_nt, he_τ0, he_τz⟩ := (cotree_adj_some_some M _ _).mp hadj_z
        have he_ne_e0 : e ≠ s(u₀, v₀) := fun hEq' ↦ by
          subst hEq'
          have h1 := ((mem_nonTreeEdges_iff M).mp he0_nt).1
          obtain ⟨_, _, _, hbd_s, hint_s⟩ := dual_endpoints_of_edge M h1
          by_cases hbd : s(u₀, v₀) ∈ bdEdgeFinset M
          · obtain ⟨σ, _, hiff⟩ := hbd_s hbd
            exact hτ_ne (((hiff τ₀).mp he_τ0).trans ((hiff τz).mp he_τz).symm)
          · obtain ⟨σ₁, σ₂, _, _, hiff⟩ := hint_s hbd
            cases x with
            | none => exact absurd (he0_bd (Or.inl rfl)) hbd
            | some τx =>
              have hxy_ne : τx ≠ τ₀ := ((cotree_adj_some_some M _ _).mp hxy).1
              have h0 := (hiff τ₀).mp he_τ0
              have hx := (hiff τx).mp (he0_x τx rfl)
              have hz := (hiff τz).mp he_τz
              rcases h0 with rfl | rfl <;> rcases hx with h1' | h1' <;> rcases hz with h2' | h2'
              · exact absurd h1' hxy_ne
              · exact absurd h1' hxy_ne
              · exact absurd h2'.symm hτ_ne
              · exact hz_ne_x (congrArg some (h2'.trans h1'.symm))
              · exact hz_ne_x (congrArg some (h2'.trans h1'.symm))
              · exact absurd h2'.symm hτ_ne
              · exact absurd h1' hxy_ne
              · exact absurd h1' hxy_ne
        have he_is_12 : e = s(v₀, w₀) ∨ e = s(w₀, u₀) := by
          induction e using Sym2.ind with | _ p q =>
            have hpq := ((mem_nonTreeEdges_iff M).mp he_nt).1
            have hp : p ∈ ({u₀, v₀, w₀} : Finset _) := hτ₀_eq ▸ he_τ0 p (Sym2.mem_mk_left _ _)
            have hq : q ∈ ({u₀, v₀, w₀} : Finset _) := hτ₀_eq ▸ he_τ0 q (Sym2.mem_mk_right _ _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
            have hne := M.G.ne_of_adj hpq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact absurd rfl he_ne_e0
            · exact Or.inr Sym2.eq_swap
            · exact absurd Sym2.eq_swap he_ne_e0
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inl Sym2.eq_swap
            · exact absurd rfl hne
        rcases he_is_12 with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (hS1_cov (some τz) hadj_z hz_ne_x (fun σ hσ ↦ Option.some.inj hσ ▸
              ⟨he_τz v₀ (Sym2.mem_mk_left _ _), he_τz w₀ (Sym2.mem_mk_right _ _)⟩) hτ_in_z))
        · exact Finset.mem_union_right _
            (hS2_cov (some τz) hadj_z hz_ne_x (fun σ hσ ↦ Option.some.inj hσ ▸
              ⟨he_τz w₀ (Sym2.mem_mk_left _ _), he_τz u₀ (Sym2.mem_mk_right _ _)⟩) hτ_in_z)
  · intro τ hτ
    simp only [Finset.mem_union, Finset.mem_singleton] at hτ
    rcases hτ with (rfl | h1) | h2
    · exact (mem_subTrisOf_iff M).mpr (Reachable.refl _)
    · exact hS1_sub h1
    · exact hS2_sub h2

/-- Root-incident dual-tree branch attached to boundary edge `bEdge M j` (empty when `bEdge M j`
is a tree edge of `M.spt.tree`). -/
noncomputable def bdBranch (j : Fin M.bdLen) : Finset (Finset ↥M.spt.verts) := by
  classical
  exact if bEdge M j ∈ nonTreeEdges M then
    let h1 := (edge_inc_card_sym2 M (bEdge_mem_edgeSet M j)).1
      ((mem_bdEdgeFinset_iff M).mpr ⟨j, rfl⟩)
    let τ := Classical.choose (Finset.card_eq_one.mp h1)
    have hτ : τ ∈ M.tris := (Finset.mem_filter.mp
      ((Classical.choose_spec (Finset.card_eq_one.mp h1)).symm ▸ Finset.mem_singleton_self τ)).1
    subTrisOf M none (some ⟨τ, hτ⟩)
  else ∅

/-- Boundary prefix sweep of `M.tris` over the first `m` boundary branches (`0 ≤ m ≤ M.bdLen`). -/
noncomputable def prefixSweep (m : ℕ) : Finset (Finset ↥M.spt.verts) :=
  (Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < m).biUnion (bdBranch M)

theorem bdBranch_subset (j : Fin M.bdLen) : bdBranch M j ⊆ M.tris := by
  classical
  dsimp only [bdBranch]; split_ifs
  · exact subTrisOf_subset M _ _
  · exact Finset.empty_subset _

theorem prefixSweep_subset (m : ℕ) : prefixSweep M m ⊆ M.tris := by
  intro τ hτ; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hτ; exact bdBranch_subset M j hj

theorem prefixSweep_zero : prefixSweep M 0 = ∅ := by
  ext τ; simp [prefixSweep]

theorem bdBranch_spec (j : Fin M.bdLen) :
    (bEdge M j ∈ M.spt.tree.edgeSet → bdBranch M j = ∅) ∧
    (bEdge M j ∉ M.spt.tree.edgeSet →
      ∃ τ : ↥M.tris, (cotree M).Adj none (some τ) ∧
        bdBranch M j = subTrisOf M none (some τ) ∧
        (∀ v ∈ bEdge M j, v ∈ τ.1) ∧
        (∀ σ : ↥M.tris, (∀ v ∈ bEdge M j, v ∈ σ.1) ↔ σ = τ)) := by
  classical
  constructor
  · intro ht
    have hnot : bEdge M j ∉ nonTreeEdges M := fun h ↦ ((mem_nonTreeEdges_iff M).mp h).2 ht
    simp [bdBranch, hnot]
  · intro hnt_t
    have hnt : bEdge M j ∈ nonTreeEdges M :=
      (mem_nonTreeEdges_iff M).mpr ⟨bEdge_mem_edgeSet M j, hnt_t⟩
    simp only [bdBranch, hnt, ↓reduceIte]
    set h1 := (edge_inc_card_sym2 M (bEdge_mem_edgeSet M j)).1
      ((mem_bdEdgeFinset_iff M).mpr ⟨j, rfl⟩)
    set τ := Classical.choose (Finset.card_eq_one.mp h1)
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp h1)
    have hτ_m : τ ∈ M.tris := (Finset.mem_filter.mp (hspec.symm ▸ Finset.mem_singleton_self τ)).1
    have hτ_e : ∀ v ∈ bEdge M j, v ∈ τ :=
      (Finset.mem_filter.mp (hspec.symm ▸ Finset.mem_singleton_self τ)).2
    refine ⟨⟨τ, hτ_m⟩,
      (cotree_adj_none_some M ⟨τ, hτ_m⟩).mpr ⟨bEdge M j, hnt, (mem_bdEdgeFinset_iff M).mpr ⟨j, rfl⟩,
        hτ_e⟩,
      rfl, hτ_e, fun σ ↦ ?_⟩
    have hiff : σ.1 ∈ M.tris.filter (fun t ↦ ∀ v ∈ bEdge M j, v ∈ t) ↔ σ.1 = τ := by
      rw [hspec, Finset.mem_singleton]
    simp only [Finset.mem_filter, σ.2, true_and] at hiff
    exact hiff.trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

theorem bdBranch_disjoint {j₁ j₂ : Fin M.bdLen} (hne : j₁ ≠ j₂) :
    Disjoint (bdBranch M j₁) (bdBranch M j₂) := by
  classical
  rw [Finset.disjoint_left]; intro τ h1 h2
  have hnt1 : bEdge M j₁ ∉ M.spt.tree.edgeSet := fun ht ↦ by
    rw [(bdBranch_spec M j₁).1 ht] at h1; exact Finset.notMem_empty _ h1
  have hnt2 : bEdge M j₂ ∉ M.spt.tree.edgeSet := fun ht ↦ by
    rw [(bdBranch_spec M j₂).1 ht] at h2; exact Finset.notMem_empty _ h2
  obtain ⟨τ₁, hadj1, hbr1, hinc1, _⟩ := (bdBranch_spec M j₁).2 hnt1
  obtain ⟨τ₂, hadj2, hbr2, hinc2, _⟩ := (bdBranch_spec M j₂).2 hnt2
  have hτ_m : τ ∈ M.tris := bdBranch_subset M j₁ h1
  rw [hbr1] at h1; rw [hbr2] at h2
  have hτ1_ne_τ2 : τ₁ ≠ τ₂ := fun hEq ↦ by
    subst hEq
    rw [bEdge_eq] at hinc1 hinc2
    have := M.exists_tree_edge_of_two_bd_edges_in_tri τ₁.2 hne
      ⟨hinc1 _ (Sym2.mem_mk_left _ _), hinc1 _ (Sym2.mem_mk_right _ _)⟩
      ⟨hinc2 _ (Sym2.mem_mk_left _ _), hinc2 _ (Sym2.mem_mk_right _ _)⟩
    rw [bEdge_eq] at hnt1 hnt2
    exact this.elim hnt1 hnt2
  have hbr_1 : (cotree M).IsBridge s(none, some τ₁) :=
    (isAcyclic_iff_forall_adj_isBridge.mp M.cotree_isTree.isAcyclic) hadj1
  have hnot1 : ¬ ((cotree M).deleteEdges {s(none, some τ₁)}).Reachable none (some τ₁) :=
    isBridge_iff.mp hbr_1
  obtain ⟨q⟩ := (mem_subTrisOf_iff M (τ := ⟨τ, hτ_m⟩)).mp h2
  have hbr_2 : (cotree M).IsBridge s(none, some τ₂) :=
    (isAcyclic_iff_forall_adj_isBridge.mp M.cotree_isTree.isAcyclic) hadj2
  have hnot2 : ¬ ((cotree M).deleteEdges {s(none, some τ₂)}).Reachable none (some τ₂) :=
    isBridge_iff.mp hbr_2
  have hq_no_none : none ∉ q.support := fun hm ↦ hnot2 (q.takeUntil none hm).reachable.symm
  have hq_tr : ((cotree M).deleteEdges {s(none, some τ₁)}).Reachable (some τ₂) (some ⟨τ, hτ_m⟩) :=
    ⟨q.transfer _ fun e he ↦ by
      have hq_e := q.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges] at hq_e ⊢
      refine ⟨hq_e.1, fun hEq ↦ ?_⟩
      exact hq_no_none (Walk.fst_mem_support_of_mem_edges q ((Set.mem_singleton_iff.mp hEq) ▸ he))⟩
  have hadj2' : ((cotree M).deleteEdges {s(none, some τ₁)}).Adj none (some τ₂) :=
    ⟨hadj2, fun h ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hτ1_ne_τ2 (Option.some.inj h2').symm
      · cases h1'⟩
  exact hnot1 (hadj2'.reachable.trans
    (hq_tr.trans ((mem_subTrisOf_iff M (τ := ⟨τ, hτ_m⟩)).mp h1).symm))

theorem prefixSweep_succ {m : ℕ} (hm : m < M.bdLen) :
    prefixSweep M (m + 1) = prefixSweep M m ∪ bdBranch M ⟨m, hm⟩ := by
  ext τ
  simp only [prefixSweep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hτ⟩
    by_cases hlt : j.1 < m
    · exact Or.inl ⟨j, hlt, hτ⟩
    · have hEq : j = ⟨m, hm⟩ := Fin.ext (by change j.1 = m; omega)
      exact Or.inr (hEq ▸ hτ)
  · rintro (⟨j, hj, hτ⟩ | hτ)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hτ⟩
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hτ⟩

theorem prefixSweep_full : prefixSweep M M.bdLen = M.tris := by
  classical
  apply Finset.Subset.antisymm (prefixSweep_subset M M.bdLen)
  intro τ hτ
  obtain ⟨p, hp⟩ := M.cotree_isTree.connected.exists_isPath none (some ⟨τ, hτ⟩)
  cases p with
  | @cons _ z _ hadj rest =>
    cases z with
    | none => exact (cotree_adj_none_none M hadj).elim
    | some τ₁ =>
      have hno_none : none ∉ rest.support := (Walk.cons_isPath_iff hadj rest).mp hp |>.2
      obtain ⟨e, he_nt, hbd, hinc⟩ := (cotree_adj_none_some M τ₁).mp hadj
      obtain ⟨j, rfl⟩ := (mem_bdEdgeFinset_iff M).mp hbd
      have hnt_t : bEdge M j ∉ M.spt.tree.edgeSet := ((mem_nonTreeEdges_iff M).mp he_nt).2
      obtain ⟨τ', _, hbr, _, huniq⟩ := (bdBranch_spec M j).2 hnt_t
      have hτ1_eq : τ₁ = τ' := (huniq τ₁).mp hinc
      subst hτ1_eq
      have hreach : ((cotree M).deleteEdges {s(none, some τ₁)}).Reachable
          (some τ₁) (some ⟨τ, hτ⟩) :=
        ⟨rest.transfer _ fun e' he' ↦ by
          rw [edgeSet_deleteEdges]
          refine ⟨rest.edges_subset_edgeSet he', fun hEq ↦ ?_⟩
          exact hno_none (Walk.fst_mem_support_of_mem_edges rest
            ((Set.mem_singleton_iff.mp hEq) ▸ he'))⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        hbr ▸ (mem_subTrisOf_iff M (τ := ⟨τ, hτ⟩)).mpr hreach⟩

/-- **Boundary prefix sweep cut theorem**: for every `m < M.bdLen`, every interior cut edge of
`prefixSweep M m` belongs to the unique root-to-`M.bdVert ⟨m, hm⟩` path in `M.spt.tree`. -/
theorem cutEdges_prefixSweep_subset {m : ℕ} (hm : m < M.bdLen) :
    cutEdges M (prefixSweep M m) ⊆
      (treePath M (M.bdVert ⟨0, Nat.lt_of_lt_of_le (by decide) M.bdLen_ge⟩)
        (M.bdVert ⟨m, hm⟩)).edges.toFinset := by
  classical
  have h0 : 0 < M.bdLen := Nat.lt_of_lt_of_le (by decide) M.bdLen_ge
  let arcEdges : Finset (Sym2 ↥M.spt.verts) :=
    (Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < m).image (bEdge M)
  let p := treePath M (M.bdVert ⟨0, h0⟩) (M.bdVert ⟨m, hm⟩)
  let Δ := symmDiff (bdEdges M (prefixSweep M m)) (symmDiff arcEdges p.edges.toFinset)
  have hΔ_sub : Δ ⊆ M.spt.tree.edgeFinset := by
    intro e he
    by_contra hnotT
    have he_notP : e ∉ p.edges.toFinset := fun hp' ↦
      hnotT (mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hp')))
    have hG_of_mem : e ∈ M.G.edgeSet := by
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ((mem_bdEdges_iff M).mp h1).1
      · rcases Finset.mem_symmDiff.mp h1 with ⟨ha, _⟩ | ⟨hp', _⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha; exact bEdge_mem_edgeSet M j
        · exact absurd hp' he_notP
    have he_nt : e ∈ nonTreeEdges M :=
      (mem_nonTreeEdges_iff M).mpr ⟨hG_of_mem, fun ht ↦ hnotT (mem_edgeFinset.mpr ht)⟩
    by_cases hbd : e ∈ bdEdgeFinset M
    · obtain ⟨j, rfl⟩ := (mem_bdEdgeFinset_iff M).mp hbd
      obtain ⟨τj, _, hbr_j, hinc_j, huniq_j⟩ :=
        (bdBranch_spec M j).2 ((mem_nonTreeEdges_iff M).mp he_nt).2
      have hτj_in_j : τj.1 ∈ bdBranch M j := hbr_j ▸ (mem_subTrisOf_iff M).mpr (Reachable.refl _)
      have hiff_bd : bEdge M j ∈ bdEdges M (prefixSweep M m) ↔ j.1 < m := by
        rw [mem_bdEdges_iff]
        have hcard1 : ((prefixSweep M m).filter fun σ ↦ ∀ v ∈ bEdge M j, v ∈ σ) =
            if τj.1 ∈ prefixSweep M m then {τj.1} else ∅ := by
          ext σ; by_cases hmem : τj.1 ∈ prefixSweep M m
          · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hσ, hσe⟩ ↦ congrArg Subtype.val
              ((huniq_j ⟨σ, prefixSweep_subset M m hσ⟩).mp hσe),
              fun hEq ↦ hEq ▸ ⟨hmem, hinc_j⟩⟩
          · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hσ hσe
            have hEq := congrArg Subtype.val ((huniq_j ⟨σ, prefixSweep_subset M m hσ⟩).mp hσe)
            exact hmem (hEq ▸ hσ)
        have hτj_sweep : τj.1 ∈ prefixSweep M m ↔ j.1 < m := by
          simp only [prefixSweep, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨j', hj', hτ'⟩ ↦ ?_, fun hj ↦ ⟨j, hj, hτj_in_j⟩⟩
          by_cases hEq : j' = j
          · exact hEq ▸ hj'
          · exact absurd hτ' (Finset.disjoint_left.mp (bdBranch_disjoint M hEq).symm hτj_in_j)
        rw [hcard1]
        by_cases hj : j.1 < m
        · have hm' : τj.1 ∈ prefixSweep M m := hτj_sweep.mpr hj
          simp [hj, hm', bEdge_mem_edgeSet M j]
        · have hm' : τj.1 ∉ prefixSweep M m := fun h ↦ hj (hτj_sweep.mp h)
          simp [hj, hm']
      have hiff_arc : bEdge M j ∈ arcEdges ↔ j.1 < m := by
        simp only [arcEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j', hj', hEq⟩ ↦ (bEdge_inj M hEq) ▸ hj', fun hj ↦ ⟨j, hj, rfl⟩⟩
      rcases Finset.mem_symmDiff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (Finset.mem_symmDiff.mpr (Or.inl ⟨hiff_arc.mpr (hiff_bd.mp h1), he_notP⟩))
      · rcases Finset.mem_symmDiff.mp h1 with ⟨ha, _⟩ | ⟨hp', _⟩
        · exact h2 (hiff_bd.mpr (hiff_arc.mp ha))
        · exact he_notP hp'
    · have he_notA : e ∉ arcEdges := fun ha ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
        exact hbd ((mem_bdEdgeFinset_iff M).mpr ⟨j, rfl⟩)
      have he_notBD : e ∉ bdEdges M (prefixSweep M m) := by
        intro hmem_bd
        have hcut : e ∈ cutEdges M (prefixSweep M m) := by
          rw [cutEdges_eq_bdEdges_sdiff_bd M (prefixSweep_subset M m)]
          exact Finset.mem_sdiff.mpr ⟨hmem_bd, hbd⟩
        obtain ⟨_, ⟨τ₁, hτ₁, he₁⟩, ⟨τ₂, hτ₂s, he₂⟩⟩ := (mem_cutEdges_iff M).mp hcut
        obtain ⟨hτ₂_m, hτ₂_n⟩ := Finset.mem_sdiff.mp hτ₂s
        obtain ⟨j₁, hj₁_f, hτ₁_j⟩ := Finset.mem_biUnion.mp hτ₁
        have hnt1 : bEdge M j₁ ∉ M.spt.tree.edgeSet := fun ht ↦ by
          rw [(bdBranch_spec M j₁).1 ht] at hτ₁_j; exact Finset.notMem_empty _ hτ₁_j
        obtain ⟨τj, _, hbr_j, _, _⟩ := (bdBranch_spec M j₁).2 hnt1
        have h1_m := prefixSweep_subset M m hτ₁
        have hne12 : (⟨τ₁, h1_m⟩ : ↥M.tris) ≠ ⟨τ₂, hτ₂_m⟩ := fun h ↦
          hτ₂_n (Subtype.mk.inj h ▸ hτ₁)
        have hadj : (cotree M).Adj (some ⟨τ₁, h1_m⟩) (some ⟨τ₂, hτ₂_m⟩) :=
          (cotree_adj_some_some M _ _).mpr ⟨hne12, e, he_nt, he₁, he₂⟩
        have hadj' : ((cotree M).deleteEdges {s(none, some τj)}).Adj
            (some ⟨τ₁, h1_m⟩) (some ⟨τ₂, hτ₂_m⟩) :=
          ⟨hadj, fun h ↦ by
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨h1', _⟩ | ⟨_, h2'⟩
            · cases h1'
            · cases h2'⟩
        have hτ₂_in_j : τ₂ ∈ bdBranch M j₁ := by
          rw [hbr_j] at hτ₁_j ⊢
          exact (mem_subTrisOf_iff M (τ := ⟨τ₂, hτ₂_m⟩)).mpr
            (((mem_subTrisOf_iff M (τ := ⟨τ₁, h1_m⟩)).mp hτ₁_j).trans hadj'.reachable)
        exact hτ₂_n (Finset.mem_biUnion.mpr ⟨j₁, hj₁_f, hτ₂_in_j⟩)
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact he_notBD h1
      · rcases Finset.mem_symmDiff.mp h1 with ⟨ha, _⟩ | ⟨hp', _⟩
        · exact he_notA ha
        · exact he_notP hp'
  have harc_deg : ∀ v : ↥M.spt.verts,
      ((arcEdges.filter fun e ↦ v ∈ e).card : ZMod 2) =
        (if v = M.bdVert ⟨0, h0⟩ then (1 : ZMod 2) else 0) +
        (if v = M.bdVert ⟨m, hm⟩ then (1 : ZMod 2) else 0) := by
    intro v
    have hcard_sum : ∀ k : ℕ, (hk : k < M.bdLen) →
        ((((Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < k).image (bEdge M)).filter
          fun e ↦ v ∈ e).card : ZMod 2) =
          (if v = M.bdVert ⟨0, h0⟩ then (1 : ZMod 2) else 0) +
          (if v = M.bdVert ⟨k, hk⟩ then (1 : ZMod 2) else 0) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hEq : (Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < 0) = ∅ := by ext j; simp
        rw [hEq, Finset.image_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
          zmod2_add_self]
      | succ k ih =>
        intro hk
        have hk' : k < M.bdLen := Nat.lt_of_succ_lt hk
        have hEq : (Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < k + 1).image (bEdge M) =
            insert (bEdge M ⟨k, hk'⟩)
              ((Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < k).image (bEdge M)) := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · rintro ⟨j, hj, rfl⟩
            by_cases hlt : j.1 < k
            · exact Or.inr ⟨j, hlt, rfl⟩
            · exact Or.inl (congrArg (bEdge M) (Fin.ext (by change j.1 = k; omega)))
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨⟨k, hk'⟩, Nat.lt_succ_self k, rfl⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        have hnotmem : bEdge M ⟨k, hk'⟩ ∉
            (Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < k).image (bEdge M) := by
          intro hm'; obtain ⟨j, hj, hEqj⟩ := Finset.mem_image.mp hm'
          have hval : j.1 = k := congrArg Fin.val (bEdge_inj M hEqj)
          have := (Finset.mem_filter.mp hj).2; omega
        have hfn : finNext (⟨k, hk'⟩ : Fin M.bdLen) = ⟨k + 1, hk⟩ := by
          ext; rw [finNext_val, Nat.mod_eq_of_lt hk]
        have hne_end : M.bdVert ⟨k, hk'⟩ ≠ M.bdVert ⟨k + 1, hk⟩ := fun h ↦ by
          have hval : k = k + 1 := congrArg Fin.val (M.bdVert_inj h); omega
        rw [hEq]
        have hfilt : ((insert (bEdge M ⟨k, hk'⟩)
            ((Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < k).image (bEdge M))).filter
              fun e ↦ v ∈ e).card =
            (if v ∈ bEdge M ⟨k, hk'⟩ then 1 else 0) +
              (((Finset.univ.filter fun j : Fin M.bdLen ↦ j.1 < k).image (bEdge M)).filter
                fun e ↦ v ∈ e).card := by
          by_cases hv : v ∈ bEdge M ⟨k, hk'⟩
          · simp only [Finset.filter_insert, hv, ↓reduceIte,
              Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1), add_comm]
          · simp only [Finset.filter_insert, hv, ↓reduceIte, zero_add]
        rw [hfilt, Nat.cast_add, ih hk']
        have hind : (((if v ∈ bEdge M ⟨k, hk'⟩ then (1 : ℕ) else 0) : ℕ) : ZMod 2) =
            (if v = M.bdVert ⟨k, hk'⟩ then (1 : ZMod 2) else 0) +
            (if v = M.bdVert ⟨k + 1, hk⟩ then (1 : ZMod 2) else 0) := by
          rw [bEdge_eq, hfn]
          by_cases h1 : v = M.bdVert ⟨k, hk'⟩
          · subst h1; simp [hne_end]
          · by_cases h2 : v = M.bdVert ⟨k + 1, hk⟩
            · subst h2; simp [Ne.symm hne_end]
            · simp [Sym2.mem_iff, h1, h2]
        rw [hind]
        have hring : ∀ a b c : ZMod 2, (b + c) + (a + b) = a + c := fun a b c ↦ by
          calc (b + c) + (a + b) = (a + c) + (b + b) := by ring
            _ = a + c := by rw [zmod2_add_self, add_zero]
        exact hring _ _ _
    exact hcard_sum m hm
  have hΔ_even : ∀ v : ↥M.spt.verts, Even (Δ.filter fun e ↦ v ∈ e).card := by
    intro v
    rw [even_iff_zmod2_eq_zero, card_filter_symmDiff_zmod2,
      (even_iff_zmod2_eq_zero _).mp (bdEdges_even_deg M (prefixSweep_subset M m) v), zero_add,
      card_filter_symmDiff_zmod2, harc_deg v,
      trail_edges_deg_zmod2 p (treePath_isPath M _ _).edges_nodup v, zmod2_add_self]
  have hbd_eq : bdEdges M (prefixSweep M m) = symmDiff arcEdges p.edges.toFinset :=
    symmDiff_eq_bot.mp (empty_of_even_deg_sub_tree M.spt.isTree Δ hΔ_sub hΔ_even)
  intro e he
  rw [cutEdges_eq_bdEdges_sdiff_bd M (prefixSweep_subset M m), hbd_eq] at he
  obtain ⟨he_sd, he_not_bd⟩ := Finset.mem_sdiff.mp he
  rcases Finset.mem_symmDiff.mp he_sd with ⟨ha, _⟩ | ⟨hp', _⟩
  · exfalso; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact he_not_bd ((mem_bdEdgeFinset_iff M).mpr ⟨j, rfl⟩)
  · exact hp'

end SubtreesAndSweep

end Papers.arxiv_2103_05931
