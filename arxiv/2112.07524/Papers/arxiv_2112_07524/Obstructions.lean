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

public import Papers.arxiv_2112_07524.ForestAndCactus

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2112_07524.Figure3
import Papers.arxiv_2112_07524.WeakTopMinorInvariants
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Section 3 Obstructions: Theorem 4 (`obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}`)

This module completes Section 3 of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`):

1. **Theorem 4 (`isCactus_iff_edgeInAtMostOneCycle`, `etw_le_two_iff_isCactus`,
   `etw_le_two_iff_edgeInAtMostOneCycle`, `etw_le_two_iff_no_obs2`,
   `etwObstruction_two_obs2Graph`, `etwObstruction_two_iff_iso_obs2`)**: `etw(G) ≤ 2` iff `G` is a
   cactus graph iff every edge lies in at most one cycle iff `G` excludes `obs2Graph 0..3`, and
   `obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}` up to isomorphism.
2. **Lemma 1 (`obs3Graph`, `etw_obs3Graph`, `etwObstruction_three_obs3Graph`,
   `not_weakTopMinor_obs3Graph_of_ne`, `infinite_etwObstruction_three`)**: the doubled cycles
   `Z_n^3` (`n ≥ 2`) form an infinite pairwise `≤_wtp`-incomparable (hence pairwise non-isomorphic)
   family inside `obs_3`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

section Theorem4Complete

/-- Any cycle `cycleGraph r` (`r ≥ 2`) is biconnected (connected with no cut vertex). -/
private lemma cycleGraph_connected (r : ℕ) (hr : 2 ≤ r) :
    (cycleGraph r hr).graph.toSimpleGraph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(⟨0, by omega⟩ : Fin r), fun v ↦ ?_⟩
  have hstep : ∀ k (hk : k < r),
      (cycleGraph r hr).graph.toSimpleGraph.Reachable
        (⟨0, by omega⟩ : Fin r) (⟨k, hk⟩ : Fin r) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hk
      have hadj : (cycleGraph r hr).graph.toSimpleGraph.Adj
          (⟨m, by omega⟩ : Fin r) (⟨m + 1, hk⟩ : Fin r) := by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        refine ⟨by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega,
          (⟨m, by omega⟩ : Fin r), ?_⟩
        change s((⟨m, by omega⟩ : Fin r), (⟨(m + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) =
          s((⟨m, by omega⟩ : Fin r), (⟨m + 1, hk⟩ : Fin r))
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
      exact (ih (by omega)).trans hadj.reachable
  exact hstep v.1 v.isLt

private lemma cycleGraph_not_isCutVertex (r : ℕ) (hr : 2 ≤ r) (x : Fin r) :
    ¬ (cycleGraph r hr).graph.toSimpleGraph.IsCutVertex x := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hax, hbx, _, hsep⟩
  -- Walk around the cycle in the direction starting from `(x + 1) % r` to `(x + r - 1) % r`,
  -- never hitting `x`!
  let rot : Fin r → Fin r := fun t ↦ ⟨(x.1 + t.1) % r, Nat.mod_lt _ (by omega)⟩
  let invRot : Fin r → Fin r := fun v ↦ ⟨(v.1 + r - x.1) % r, Nat.mod_lt _ (by omega)⟩
  have hri : ∀ v : Fin r, rot (invRot v) = v := fun v ↦ Fin.ext (by
    change (x.1 + (v.1 + r - x.1) % r) % r = v.1
    have hx : x.1 < r := x.isLt; have hv : v.1 < r := v.isLt
    by_cases h1 : x.1 ≤ v.1
    · have : v.1 + r - x.1 = r + (v.1 - x.1) := by omega
      have hsub : v.1 - x.1 < r := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      have : x.1 + (v.1 - x.1) = v.1 := by omega
      rw [this, Nat.mod_eq_of_lt hv]
    · have hlt : v.1 + r - x.1 < r := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : x.1 + (v.1 + r - x.1) = r + v.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hv])
  have hrot_ne : ∀ (k : ℕ) (hk : k < r), 0 < k → rot ⟨k, hk⟩ ≠ x := fun k hk hpos heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only [rot] at hv
    have hx := x.isLt
    by_cases h1 : x.1 + k < r
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : x.1 + k = r + (x.1 + k - r) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hpath : ∀ (s t : ℕ) (hs0 : 0 < s) (hst : s ≤ t) (ht : t < r),
      ∃ p : (cycleGraph r hr).graph.toSimpleGraph.Walk (rot ⟨s, by omega⟩) (rot ⟨t, ht⟩),
        x ∉ p.support := by
    intro s t hs0 hst ht
    have hdiff : ∀ d (hd : s + d < r),
        ∃ p : (cycleGraph r hr).graph.toSimpleGraph.Walk (rot ⟨s, by omega⟩) (rot ⟨s + d, hd⟩),
          x ∉ p.support := by
      intro d
      induction d with
      | zero =>
        intro hd; refine ⟨Walk.nil, ?_⟩
        simp only [Walk.support_nil, List.mem_singleton]
        exact (hrot_ne s (by omega) hs0).symm
      | succ m ihm =>
        intro hd
        obtain ⟨p, hp⟩ := ihm (by omega)
        have hadj : (cycleGraph r hr).graph.toSimpleGraph.Adj (rot ⟨s + m, by omega⟩)
            (rot ⟨s + (m + 1), hd⟩) := by
          rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
          refine ⟨fun h ↦ by
            have h1 := congrArg (fun z ↦ (z.1 + r - x.1) % r) h
            -- Actually simpler: `rot` is injective because `invRot` is its left inverse!
            have hv := congrArg Fin.val h; dsimp only [rot] at hv
            have hx := x.isLt
            have hmod : ((x.1 + (s + m)) % r + 1) % r = (x.1 + (s + (m + 1))) % r := by
              rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc]
            rw [← hv] at hmod
            have hlt' : (x.1 + (s + m)) % r < r := Nat.mod_lt _ (by omega)
            by_cases hlast : (x.1 + (s + m)) % r + 1 < r
            · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
            · have : (x.1 + (s + m)) % r + 1 = r := by omega
              rw [this, Nat.mod_self] at hmod; omega,
            rot ⟨s + m, by omega⟩, ?_⟩
          change s(rot ⟨s + m, by omega⟩, ⟨((rot ⟨s + m, by omega⟩).1 + 1) % r, _⟩) =
            s(rot ⟨s + m, by omega⟩, rot ⟨s + (m + 1), hd⟩)
          congr 1; apply Fin.ext
          change ((x.1 + (s + m)) % r + 1) % r = (x.1 + (s + (m + 1))) % r
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc]
        refine ⟨p.concat hadj, ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        push Not; exact ⟨hp, (hrot_ne (s + (m + 1)) hd (by omega)).symm⟩
    obtain ⟨p, hp⟩ := hdiff (t - s) (by omega)
    have heq : s + (t - s) = t := by omega
    have hteq : rot ⟨s + (t - s), by omega⟩ = rot ⟨t, ht⟩ := by congr 1; exact Fin.ext heq
    exact ⟨p.copy rfl hteq, by rw [Walk.support_copy]; exact hp⟩
  let ia := invRot a; let ib := invRot b
  have hia0 : 0 < ia.1 := by
    by_contra h0
    have hia : invRot a = ⟨0, by omega⟩ := Fin.ext (by change ia.1 = 0; omega)
    have := hri a; rw [hia] at this
    have hx0 : rot ⟨0, by omega⟩ = x := Fin.ext (by
      change (x.1 + 0) % r = x.1; rw [add_zero, Nat.mod_eq_of_lt x.isLt])
    exact hax (this.symm.trans hx0)
  have hib0 : 0 < ib.1 := by
    by_contra h0
    have hib : invRot b = ⟨0, by omega⟩ := Fin.ext (by change ib.1 = 0; omega)
    have := hri b; rw [hib] at this
    have hx0 : rot ⟨0, by omega⟩ = x := Fin.ext (by
      change (x.1 + 0) % r = x.1; rw [add_zero, Nat.mod_eq_of_lt x.isLt])
    exact hbx (this.symm.trans hx0)
  rcases le_total ia.1 ib.1 with hle | hle
  · obtain ⟨p, hp⟩ := hpath ia.1 ib.1 hia0 hle ib.isLt
    exact hp (by
      have h' := hsep (p.copy (hri a) (hri b))
      rwa [Walk.support_copy] at h')
  · obtain ⟨p, hp⟩ := hpath ib.1 ia.1 hib0 hle ia.isLt
    have hp' : x ∉ p.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
    exact hp' (by
      have h' := hsep (p.reverse.copy (hri a) (hri b))
      rwa [Walk.support_copy] at h')

/-- **Cactus equivalence (`arXiv:2112.07524`, Section 3)**: `G` is a cactus graph (every block is
a singleton, simple edge, `C_2`, or simple cycle `C_r`) if and only if every edge belongs to at
most one cycle. -/
theorem isCactus_iff_edgeInAtMostOneCycle (G : FinMultigraph) :
    IsCactus G ↔ EdgeInAtMostOneCycle G := by
  classical
  rw [isCactus_iff, edgeInAtMostOneCycle_iff]
  constructor
  · intro hC e C₁ C₂ hC1 hC2 he1 he2
    -- Any cycle `C` has its vertex image contained in a single block of `G`.
    have hcyc_in_block : ∀ (C : Set (Fin G.m)), IsMultigraphCycle G C → e ∈ C →
        ∃ B : Set (Fin G.n), G.graph.toSimpleGraph.IsBlock B ∧
          (∀ f ∈ C, ∀ v ∈ G.graph.ends f, v ∈ B) ∧
          (∀ f ∈ C, ∃ (r : ℕ) (hr : 2 ≤ r) (φ : Multigraph.Hom (cycleGraph r hr).graph G.graph),
            Function.Injective φ.toVertex ∧ Function.Injective φ.toEdge ∧
            Set.range φ.toEdge = C ∧ ∀ k : Fin r, φ.toVertex k ∈ B) := by
      intro C hC_cyc heC
      rcases isMultigraphCycle_iff.mp hC_cyc with ⟨r, hr, φ, hφv, hφe, rfl⟩
      let S : Set (Fin G.n) := Set.range φ.toVertex
      let embC : (cycleGraph r hr).graph.toSimpleGraph →g G.graph.toSimpleGraph.induce S :=
        ⟨fun k ↦ ⟨φ.toVertex k, ⟨k, rfl⟩⟩, fun hadj ↦ by
          rcases (Multigraph.toSimpleGraph_adj _).mp hadj with hne
          rcases ((cycleGraph r hr).graph.adj_iff).mp hne with ⟨hab, f, hf⟩
          exact (Multigraph.toSimpleGraph_adj _).mpr ((G.graph.adj_iff).mpr
            ⟨hφv.ne hab, φ.toEdge f, by rw [φ.map_ends f, hf]; rfl⟩)⟩
      have hS_conn : (G.graph.toSimpleGraph.induce S).Connected := by
        refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
          ⟨⟨φ.toVertex (⟨0, by omega⟩ : Fin r), ⟨(⟨0, by omega⟩ : Fin r), rfl⟩⟩,
            fun ⟨v, k, hk⟩ ↦ ?_⟩
        subst hk
        exact ((cycleGraph_connected r hr) (⟨0, by omega⟩ : Fin r) k).map embC
      have hS_cut : ∀ z : S, ¬ (G.graph.toSimpleGraph.induce S).IsCutVertex z := by
        rintro ⟨v, k, rfl⟩ hcut
        rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
        rcases hcut with ⟨⟨a, ka, rfl⟩, ⟨b, kb, rfl⟩, hax, hbx, _, hsep⟩
        have hka_ne : ka ≠ k := fun h ↦ hax (Subtype.ext (congrArg φ.toVertex h))
        have hkb_ne : kb ≠ k := fun h ↦ hbx (Subtype.ext (congrArg φ.toVertex h))
        obtain ⟨p, hp⟩ :=
          ((cycleGraph_connected r hr) ka kb).exists_walk_notMem_support_of_not_isCutVertex
            (cycleGraph_not_isCutVertex r hr k) hka_ne hkb_ne
        have hmem := hsep (p.map embC)
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨w, hw, hweq⟩
        exact hp (hφv (congrArg Subtype.val hweq) ▸ hw)
      obtain ⟨B, hBisB, hSB⟩ := SimpleGraph.exists_isBlock_superset hS_conn hS_cut
      refine ⟨B, hBisB, fun f hf v hv ↦ ?_, fun _ _ ↦ ⟨r, hr, φ, hφv, hφe, rfl, fun k ↦ hSB ⟨k,
        rfl⟩⟩⟩
      rcases hf with ⟨k, rfl⟩
      rw [φ.map_ends k, Sym2.mem_map] at hv
      rcases hv with ⟨w, _, rfl⟩
      exact hSB ⟨w, rfl⟩
    obtain ⟨B₁, hB1, hE1, hD1⟩ := hcyc_in_block C₁ hC1 he1
    obtain ⟨B₂, hB2, hE2, hD2⟩ := hcyc_in_block C₂ hC2 he2
    rcases G.graph.exists_isLink e with ⟨u, v, huv⟩
    have hadj : G.graph.toSimpleGraph.Adj u v :=
      (Multigraph.toSimpleGraph_adj _).mpr ((G.graph.adj_iff).mpr
        ⟨G.loopless.ne_of_isLink huv, e, huv.ends_eq⟩)
    have hBeq : B₁ = B₂ := hB1.eq_of_adj_mem hB2 hadj
      (hE1 e he1 u huv.left_mem) (hE1 e he1 v huv.right_mem)
      (hE2 e he2 u huv.left_mem) (hE2 e he2 v huv.right_mem)
    subst hBeq
    -- Show every cycle inside a cactus block `B₁` equals the entire edge set of `induce G.graph
    -- B₁`!
    have hcyc_eq_all : ∀ C : Set (Fin G.m), IsMultigraphCycle G C → e ∈ C →
        (∀ f ∈ C, ∀ w ∈ G.graph.ends f, w ∈ B₁) →
        C = {f : Fin G.m | ∀ w ∈ G.graph.ends f, w ∈ B₁} := by
      intro C hC_cyc heC hCB
      rcases isMultigraphCycle_iff.mp hC_cyc with ⟨r, hr, φ, hφv, hφe, rfl⟩
      have hsub : Set.range φ.toEdge ⊆ {f : Fin G.m | ∀ w ∈ G.graph.ends f, w ∈ B₁} := hCB
      rcases isCactusBlock_iff.mp (hC B₁ hB1) with h1 | ⟨_, hE2card⟩ | ⟨hconn, _, hreg⟩
      · exfalso
        have hsub1 : Subsingleton B₁ := Finite.card_le_one_iff_subsingleton.mp h1
        have := hsub1.elim ⟨u, hCB e heC u huv.left_mem⟩ ⟨v, hCB e heC v huv.right_mem⟩
        exact G.loopless.ne_of_isLink huv (congrArg Subtype.val this)
      · have hcard_ge : 2 ≤ (Set.range φ.toEdge).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hφe, Set.ncard_univ, Nat.card_fin]
          exact hr
        have hcard_all : ({f : Fin G.m | ∀ w ∈ G.graph.ends f, w ∈ B₁}).ncard ≤ 2 := by
          rw [← Nat.card_coe_set_eq]; exact hE2card
        exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
      · -- `induce G.graph B₁` is connected and 2-regular; every vertex in `Set.range φ.toVertex`
        -- already has 2 incident edges in `Set.range φ.toEdge`, so `Set.range φ.toVertex = B₁`
        -- and `Set.range φ.toEdge = all edges of B₁`!
        have hV_sub : Set.range φ.toVertex ⊆ B₁ := by
          rintro w ⟨k, rfl⟩
          have hk_inc : (cycleGraph r hr).graph.Inc k k :=
            ((cycleGraph r hr).graph.inc_iff).mpr (Sym2.mem_mk_left _ _)
          have hmem : φ.toVertex k ∈ G.graph.ends (φ.toEdge k) := by
            rw [φ.map_ends k]; exact Sym2.mem_map.mpr ⟨k,
              ((cycleGraph r hr).graph.inc_iff).mp hk_inc, rfl⟩
          exact hCB (φ.toEdge k) ⟨k, rfl⟩ _ hmem
        have hinc_eq : ∀ k : Fin r,
            {f : Fin G.m | (∀ w ∈ G.graph.ends f, w ∈ B₁) ∧ G.graph.Inc f (φ.toVertex k)} ⊆
              Set.range φ.toEdge := by
          intro k
          have h2le : 2 ≤ ({f ∈ Set.range φ.toEdge | G.graph.Inc f (φ.toVertex k)}).ncard := by
            let prev : Fin r := ⟨(k.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
            have hne : k ≠ prev := by
              intro h; have hv := congrArg Fin.val h; dsimp only [prev] at hv; have hk := k.isLt
              by_cases hk0 : k.1 = 0
              · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · have : k.1 + r - 1 = r + (k.1 - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
            have hinc1 : G.graph.Inc (φ.toEdge k) (φ.toVertex k) := by
              rw [Multigraph.inc_iff, φ.map_ends k]; exact Sym2.mem_map.mpr ⟨k,
                Sym2.mem_mk_left _ _, rfl⟩
            have hinc2 : G.graph.Inc (φ.toEdge prev) (φ.toVertex k) := by
              rw [Multigraph.inc_iff, φ.map_ends prev]
              refine Sym2.mem_map.mpr ⟨k, ?_, rfl⟩
              change k ∈ s(prev, (⟨(prev.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r))
              have heq : (⟨(prev.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = k := by
                apply Fin.ext; dsimp only [prev]; have hk := k.isLt
                by_cases hk0 : k.1 = 0
                · have hmod1 : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hk0, zero_add, hmod1]
                  have h2 : r - 1 + 1 = r := by omega
                  rw [h2, Nat.mod_self]
                · have hsub1 : k.1 + r - 1 = r + (k.1 - 1) := by omega
                  have hmod1 : (r + (k.1 - 1)) % r = k.1 - 1 := by
                    rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hsub1, hmod1]
                  have h2 : k.1 - 1 + 1 = k.1 := by omega
                  rw [h2, Nat.mod_eq_of_lt hk]
              rw [heq]; exact Sym2.mem_mk_right _ _
            calc 2 = ({φ.toEdge k, φ.toEdge prev} : Set (Fin G.m)).ncard :=
                  (Set.ncard_pair (hφe.ne hne)).symm
              _ ≤ _ := Set.ncard_le_ncard (by
                  intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
                  rcases hf with rfl | rfl
                  · exact ⟨⟨k, rfl⟩, hinc1⟩
                  · exact ⟨⟨prev, rfl⟩, hinc2⟩) (Set.toFinite _)
          have hcard2 : ({f : Fin G.m | (∀ w ∈ G.graph.ends f, w ∈ B₁) ∧
              G.graph.Inc f (φ.toVertex k)}).ncard = 2 := by
            have hregk := hreg ⟨φ.toVertex k, hV_sub ⟨k, rfl⟩⟩
            rw [edeg_eq] at hregk
            have himg : ({f : Fin G.m | (∀ w ∈ G.graph.ends f, w ∈ B₁) ∧
                G.graph.Inc f (φ.toVertex k)}) =
                Subtype.val '' {e : {f : Fin G.m // ∀ w ∈ G.graph.ends f, w ∈ B₁} |
                  (induce G.graph B₁).Inc e ⟨φ.toVertex k, hV_sub ⟨k, rfl⟩⟩} := by
              ext f; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
              constructor
              · rintro ⟨hfB, hfI⟩
                refine ⟨f, hfB, ?_, rfl⟩
                rw [Multigraph.inc_iff] at hfI ⊢
                have hm := induce_ends_map G.graph B₁ ⟨f, hfB⟩
                rw [← hm, Sym2.mem_map] at hfI
                rcases hfI with ⟨z, hz, hzv⟩
                have hzeq : z = ⟨φ.toVertex k, hV_sub ⟨k, rfl⟩⟩ := Subtype.ext hzv
                exact hzeq ▸ hz
              · rintro ⟨f, hfB, hfI, rfl⟩
                refine ⟨hfB, ?_⟩
                rw [Multigraph.inc_iff] at hfI ⊢
                rw [← induce_ends_map G.graph B₁ ⟨f, hfB⟩]
                exact Sym2.mem_map.mpr ⟨_, hfI, rfl⟩
            rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, hregk]
          have hsub_inc : {f ∈ Set.range φ.toEdge | G.graph.Inc f (φ.toVertex k)} ⊆
              {f : Fin G.m | (∀ w ∈ G.graph.ends f, w ∈ B₁) ∧ G.graph.Inc f (φ.toVertex k)} :=
            fun f ⟨hfR, hfI⟩ ↦ ⟨hCB f hfR, hfI⟩
          have heq_inc := Set.eq_of_subset_of_ncard_le hsub_inc (by omega) (Set.toFinite _)
          intro f hf; rw [← heq_inc] at hf; exact hf.1
        -- Every vertex `z ∈ B₁` is in `Set.range φ.toVertex` (connectedness of `B₁`).
        have hV_eq : ∀ z : B₁, z.1 ∈ Set.range φ.toVertex := by
          intro z
          by_contra hzn
          obtain ⟨w⟩ :=
            hconn ⟨φ.toVertex (⟨0, by omega⟩ : Fin r), hV_sub ⟨(⟨0, by omega⟩ : Fin r), rfl⟩⟩ z
          obtain ⟨a, ⟨k, hka⟩, b, hbn, _, hab⟩ :=
            walk_exists_exit_edge (A := {y : B₁ | y.1 ∈ Set.range φ.toVertex}) w
              ⟨(⟨0, by omega⟩ : Fin r), rfl⟩ hzn
          have hadjB : (induce G.graph B₁).Adj a b := (Multigraph.toSimpleGraph_adj _).mp hab
          rcases ((induce G.graph B₁).adj_iff).mp hadjB with ⟨_, ⟨f, hfB⟩, hfends⟩
          have hlink : G.graph.IsLink f a.1 b.1 := by
            rw [← induce_isLink_iff G.graph B₁ ⟨f, hfB⟩ a b, Multigraph.isLink_iff]; exact hfends
          have hf_in : f ∈ Set.range φ.toEdge :=
            hinc_eq k ⟨hfB, (G.graph.inc_iff).mpr (hka ▸ hlink.left_mem)⟩
          rcases hf_in with ⟨j, rfl⟩
          have hb_mem : b.1 ∈ Sym2.map φ.toVertex ((cycleGraph r hr).graph.ends j) := by
            rw [← φ.map_ends j]; exact hlink.right_mem
          rcases Sym2.mem_map.mp hb_mem with ⟨t, _, ht⟩
          exact hbn ⟨t, ht⟩
        ext f; refine ⟨fun hf ↦ hsub hf, fun hf ↦ ?_⟩
        rcases G.graph.exists_isLink f with ⟨a, _, hab⟩
        obtain ⟨k, hka⟩ := hV_eq ⟨a, hf a hab.left_mem⟩
        exact hinc_eq k ⟨hf, (G.graph.inc_iff).mpr (hka ▸ hab.left_mem)⟩
    exact (hcyc_eq_all C₁ hC1 he1 hE1).trans (hcyc_eq_all C₂ hC2 he2 hE2).symm
  · -- Contrapositive: if `¬ IsCactus G`, we get a `thetaPathGraph` subgraph, yielding two
    -- distinct cycles sharing edge `0` of path 1!
    intro hAtMost
    by_contra hnC
    rw [← isCactus_iff] at hnC
    obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, φ, hφv, hφe⟩ :=
      not_isCactus_implies_exists_thetaPathGraph_subgraph hnC
    -- Build cycle `C_a` (path 1 forward + path 2 backward, length `l₁ + l₂ ≥ 2`) and
    -- `C_b` (path 1 forward + path 3 backward, length `l₁ + l₃ ≥ 2`) in `thetaPathGraph l₁ l₂ l₃`!
    let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
    let cyc12V : Fin (l₁ + l₂) → Fin N := fun k ↦
      if hk : k.1 < l₁ then
        ⟨thetaPathVert 2 l₁ k.1, thetaPathVert_lt (by omega) (by omega) (by omega)⟩
      else
        ⟨thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - k.1),
          thetaPathVert_lt (by omega) (by omega) (by omega)⟩
    let cyc12E : Fin (l₁ + l₂) → Fin (l₁ + l₂ + l₃) := fun k ↦
      if hk : k.1 < l₁ then ⟨k.1, by omega⟩
      else ⟨l₁ + (l₁ + l₂ - 1 - k.1), by omega⟩
    have hcyc12 : IsMultigraphCycle G (Set.range (φ.toEdge ∘ cyc12E)) := by
      have hvinj : Function.Injective cyc12V := by
        intro a b hab
        have ha : a.1 < l₁ + l₂ := a.isLt; have hb : b.1 < l₁ + l₂ := b.isLt
        have hv := congrArg Fin.val hab; dsimp only [cyc12V] at hv
        by_cases ha1 : a.1 < l₁ <;> by_cases hb1 : b.1 < l₁ <;>
          simp only [ha1, hb1, ↓reduceDIte, thetaPathVert_eq] at hv <;>
          (split_ifs at hv <;> exact Fin.ext (by omega))
      have heinj : Function.Injective cyc12E := by
        intro a b hab
        have ha : a.1 < l₁ + l₂ := a.isLt; have hb : b.1 < l₁ + l₂ := b.isLt
        have hv := congrArg Fin.val hab; dsimp only [cyc12E] at hv
        by_cases ha1 : a.1 < l₁ <;> by_cases hb1 : b.1 < l₁ <;>
          simp only [ha1, hb1, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
      refine isMultigraphCycle_iff.mpr
        ⟨l₁ + l₂, by omega, ⟨φ.toVertex ∘ cyc12V, φ.toEdge ∘ cyc12E, fun k ↦ ?_⟩,
          hφv.comp hvinj, hφe.comp heinj, rfl⟩
      rw [Function.comp_apply, φ.map_ends, ← Sym2.map_map]
      congr 1
      change thetaPathEnds l₁ l₂ l₃ (cyc12E k) =
        Sym2.map cyc12V (cycleGraphEnds (l₁ + l₂) (by omega) k)
      have hkLt : k.1 < l₁ + l₂ := k.isLt
      dsimp only [cyc12E]; rw [thetaPathEnds_eq, cycleGraphEnds_eq]
      rw [Sym2.map_mk]
      by_cases hk1 : k.1 < l₁
      · simp only [hk1, ↓reduceDIte]
        by_cases hk1' : k.1 + 1 < l₁
        · have hmod : (⟨(k.1 + 1) % (l₁ + l₂), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₂)) =
              ⟨k.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hmod]
          dsimp only [cyc12V]
          simp only [hk1, hk1', ↓reduceDIte]
          rfl
        · have hmod : (⟨(k.1 + 1) % (l₁ + l₂), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₂)) =
              ⟨l₁, by omega⟩ := Fin.ext (by
                dsimp only
                have : k.1 + 1 = l₁ := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)])
          rw [hmod]
          dsimp only [cyc12V]
          have hnot : ¬ l₁ < l₁ := by omega
          simp only [hk1, hnot, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) rfl (Fin.ext (by
            change thetaPathVert 2 l₁ (k.1 + 1) = thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - l₁)
            have h1 : k.1 + 1 = l₁ := by omega
            have h2 : l₁ + l₂ - l₁ = l₂ := by omega
            have hl10 : l₁ ≠ 0 := by omega
            have hl20 : l₂ ≠ 0 := by omega
            rw [h1, h2]; rw [thetaPathVert_self hl10, thetaPathVert_self hl20]))
      · have ha : ¬ l₁ + (l₁ + l₂ - 1 - k.1) < l₁ := by omega
        have hb : l₁ + (l₁ + l₂ - 1 - k.1) < l₁ + l₂ := by omega
        simp only [hk1, ha, hb, ↓reduceDIte]
        rw [Sym2.eq_swap]
        by_cases hlast : k.1 + 1 < l₁ + l₂
        · have hmod : (⟨(k.1 + 1) % (l₁ + l₂), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₂)) =
              ⟨k.1 + 1, hlast⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
          rw [hmod]
          dsimp only [cyc12V]
          have hnot : ¬ k.1 + 1 < l₁ := by omega
          simp only [hk1, hnot, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + (l₁ + l₂ - 1 - k.1) - l₁ + 1) =
                thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - k.1)
              congr 1; omega)
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + (l₁ + l₂ - 1 - k.1) - l₁) =
                thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - (k.1 + 1))
              congr 1; omega)
        · have hlast' : k.1 + 1 = l₁ + l₂ := by omega
          have hmod : (⟨(k.1 + 1) % (l₁ + l₂), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₂)) =
              ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [hlast', Nat.mod_self])
          rw [hmod]
          dsimp only [cyc12V]
          have h0 : (0 : ℕ) < l₁ := by omega
          simp only [hk1, h0, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + (l₁ + l₂ - 1 - k.1) - l₁ + 1) =
                thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - k.1)
              congr 1; omega)
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + (l₁ + l₂ - 1 - k.1) - l₁) =
                thetaPathVert 2 l₁ 0
              have hz : l₁ + (l₁ + l₂ - 1 - k.1) - l₁ = 0 := by omega
              rw [hz]; rfl)
    let cyc13V : Fin (l₁ + l₃) → Fin N := fun k ↦
      if hk : k.1 < l₁ then
        ⟨thetaPathVert 2 l₁ k.1, thetaPathVert_lt (by omega) (by omega) (by omega)⟩
      else
        ⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₃ - k.1),
          thetaPathVert_lt (by omega) (by omega) (by omega)⟩
    let cyc13E : Fin (l₁ + l₃) → Fin (l₁ + l₂ + l₃) := fun k ↦
      if hk : k.1 < l₁ then ⟨k.1, by omega⟩
      else ⟨l₁ + l₂ + (l₁ + l₃ - 1 - k.1), by omega⟩
    have hcyc13 : IsMultigraphCycle G (Set.range (φ.toEdge ∘ cyc13E)) := by
      have hvinj : Function.Injective cyc13V := by
        intro a b hab
        have ha : a.1 < l₁ + l₃ := a.isLt; have hb : b.1 < l₁ + l₃ := b.isLt
        have hv := congrArg Fin.val hab; dsimp only [cyc13V] at hv
        by_cases ha1 : a.1 < l₁ <;> by_cases hb1 : b.1 < l₁ <;>
          simp only [ha1, hb1, ↓reduceDIte, thetaPathVert_eq] at hv <;>
          (split_ifs at hv <;> exact Fin.ext (by omega))
      have heinj : Function.Injective cyc13E := by
        intro a b hab
        have ha : a.1 < l₁ + l₃ := a.isLt; have hb : b.1 < l₁ + l₃ := b.isLt
        have hv := congrArg Fin.val hab; dsimp only [cyc13E] at hv
        by_cases ha1 : a.1 < l₁ <;> by_cases hb1 : b.1 < l₁ <;>
          simp only [ha1, hb1, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
      refine isMultigraphCycle_iff.mpr
        ⟨l₁ + l₃, by omega, ⟨φ.toVertex ∘ cyc13V, φ.toEdge ∘ cyc13E, fun k ↦ ?_⟩,
          hφv.comp hvinj, hφe.comp heinj, rfl⟩
      rw [Function.comp_apply, φ.map_ends, ← Sym2.map_map]
      congr 1
      change thetaPathEnds l₁ l₂ l₃ (cyc13E k) =
        Sym2.map cyc13V (cycleGraphEnds (l₁ + l₃) (by omega) k)
      have hkLt : k.1 < l₁ + l₃ := k.isLt
      dsimp only [cyc13E]; rw [thetaPathEnds_eq, cycleGraphEnds_eq]
      rw [Sym2.map_mk]
      by_cases hk1 : k.1 < l₁
      · simp only [hk1, ↓reduceDIte]
        by_cases hk1' : k.1 + 1 < l₁
        · have hmod : (⟨(k.1 + 1) % (l₁ + l₃), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₃)) =
              ⟨k.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hmod]
          dsimp only [cyc13V]
          simp only [hk1, hk1', ↓reduceDIte]
          rfl
        · have hmod : (⟨(k.1 + 1) % (l₁ + l₃), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₃)) =
              ⟨l₁, by omega⟩ := Fin.ext (by
                dsimp only
                have : k.1 + 1 = l₁ := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)])
          rw [hmod]
          dsimp only [cyc13V]
          have hnot : ¬ l₁ < l₁ := by omega
          simp only [hk1, hnot, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) rfl (Fin.ext (by
            change thetaPathVert 2 l₁ (k.1 + 1) =
              thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₃ - l₁)
            have h1 : k.1 + 1 = l₁ := by omega
            have h2 : l₁ + l₃ - l₁ = l₃ := by omega
            have hl10 : l₁ ≠ 0 := by omega
            have hl30 : l₃ ≠ 0 := by omega
            rw [h1, h2]; rw [thetaPathVert_self hl10, thetaPathVert_self hl30]))
      · have ha : ¬ l₁ + l₂ + (l₁ + l₃ - 1 - k.1) < l₁ := by omega
        have hb : ¬ l₁ + l₂ + (l₁ + l₃ - 1 - k.1) < l₁ + l₂ := by omega
        simp only [hk1, ha, hb, ↓reduceDIte]
        rw [Sym2.eq_swap]
        by_cases hlast : k.1 + 1 < l₁ + l₃
        · have hmod : (⟨(k.1 + 1) % (l₁ + l₃), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₃)) =
              ⟨k.1 + 1, hlast⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
          rw [hmod]
          dsimp only [cyc13V]
          have hnot : ¬ k.1 + 1 < l₁ := by omega
          simp only [hk1, hnot, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                (l₁ + l₂ + (l₁ + l₃ - 1 - k.1) - l₁ - l₂ + 1) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₃ - k.1)
              congr 1; omega)
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                (l₁ + l₂ + (l₁ + l₃ - 1 - k.1) - l₁ - l₂) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₃ - (k.1 + 1))
              congr 1; omega)
        · have hlast' : k.1 + 1 = l₁ + l₃ := by omega
          have hmod : (⟨(k.1 + 1) % (l₁ + l₃), Nat.mod_lt _ (by omega)⟩ : Fin (l₁ + l₃)) =
              ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [hlast', Nat.mod_self])
          rw [hmod]
          dsimp only [cyc13V]
          have h0 : (0 : ℕ) < l₁ := by omega
          simp only [hk1, h0, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                (l₁ + l₂ + (l₁ + l₃ - 1 - k.1) - l₁ - l₂ + 1) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₃ - k.1)
              congr 1; omega)
          · exact Fin.ext (by
              change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                (l₁ + l₂ + (l₁ + l₃ - 1 - k.1) - l₁ - l₂) = thetaPathVert 2 l₁ 0
              have hz : l₁ + l₂ + (l₁ + l₃ - 1 - k.1) - l₁ - l₂ = 0 := by omega
              rw [hz]; rfl)
    have h0_in12 : φ.toEdge (⟨0, by omega⟩ : Fin (l₁ + l₂ + l₃)) ∈
        Set.range (φ.toEdge ∘ cyc12E) :=
      ⟨⟨0, by omega⟩, by
        dsimp only [Function.comp_apply, cyc12E]
        have h0lt : (0 : ℕ) < l₁ := by omega
        simp only [h0lt, ↓reduceDIte]⟩
    have h0_in13 : φ.toEdge (⟨0, by omega⟩ : Fin (l₁ + l₂ + l₃)) ∈
        Set.range (φ.toEdge ∘ cyc13E) :=
      ⟨⟨0, by omega⟩, by
        dsimp only [Function.comp_apply, cyc13E]
        have h0lt : (0 : ℕ) < l₁ := by omega
        simp only [h0lt, ↓reduceDIte]⟩
    have heq := hAtMost (φ.toEdge (⟨0, by omega⟩ : Fin (l₁ + l₂ + l₃))) _ _ hcyc12 hcyc13
      h0_in12 h0_in13
    -- Edge `l₁ + l₂` of path 3 lies in `C_13` but NOT in `C_12`!
    have hin13 : φ.toEdge (⟨l₁ + l₂ + (l₃ - 1), by omega⟩ : Fin (l₁ + l₂ + l₃)) ∈
        Set.range (φ.toEdge ∘ cyc13E) :=
      ⟨⟨l₁, by omega⟩, by
        dsimp only [Function.comp_apply, cyc13E]
        have hnot : ¬ l₁ < l₁ := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)⟩
    rw [← heq] at hin13
    rcases hin13 with ⟨k, hk⟩
    have hkeq := congrArg Fin.val (hφe hk)
    dsimp only [cyc12E] at hkeq
    have hkLt := k.isLt
    by_cases hk1 : k.1 < l₁ <;> (simp only [hk1, ↓reduceDIte] at hkeq; omega)

/-- **Theorem 4 (1 ↔ 2)** (`arXiv:2112.07524`, Section 3):
`etw(G) ≤ 2` if and only if `G` is a cactus graph. -/
theorem etw_le_two_iff_isCactus (G : FinMultigraph) : etw G.graph ≤ 2 ↔ IsCactus G := by
  constructor
  · intro h
    by_contra hnC
    obtain ⟨i, hwtp⟩ := not_isCactus_implies_exists_weakTopMinor_obs2 hnC
    have hle := etw_le_of_weakTopMinor hwtp
    rw [etw_obs2Graph i] at hle; omega
  · exact isCactus_implies_etw_le_two

/-- **Theorem 4 (cycle formulation)**: `etw(G) ≤ 2` iff every edge belongs to at most one cycle. -/
theorem etw_le_two_iff_edgeInAtMostOneCycle (G : FinMultigraph) :
    etw G.graph ≤ 2 ↔ EdgeInAtMostOneCycle G :=
  (etw_le_two_iff_isCactus G).trans (isCactus_iff_edgeInAtMostOneCycle G)

/-- **Theorem 4 (1 ↔ excluded `obs_2`)**: `etw(G) ≤ 2` iff `G` excludes all four `obs2Graph i`. -/
theorem etw_le_two_iff_no_obs2 (G : FinMultigraph) :
    etw G.graph ≤ 2 ↔ ∀ i : Fin 4, ¬ WeakTopMinor (obs2Graph i) G := by
  constructor
  · intro h i hwtp
    have hle := etw_le_of_weakTopMinor hwtp
    rw [etw_obs2Graph i] at hle; omega
  · intro hno
    apply isCactus_implies_etw_le_two
    by_contra hnC
    obtain ⟨i, hwtp⟩ := not_isCactus_implies_exists_weakTopMinor_obs2 hnC
    exact hno i hwtp

/-- Deleting any single edge from `thetaPathGraph l₁ l₂ l₃` (`l₁, l₂, l₃ ∈ {1, 2}`) leaves a
multigraph in which every edge belongs to at most one cycle (hence `etw ≤ 2`). -/
private lemma etw_deleteEdgeFin_thetaPathGraph_le_two (l₁ l₂ l₃ : ℕ)
    (h₁ : 1 ≤ l₁) (h₁' : l₁ ≤ 2) (h₂ : 1 ≤ l₂) (h₂' : l₂ ≤ 2) (h₃ : 1 ≤ l₃) (h₃' : l₃ ≤ 2)
    (e₀ : Fin (l₁ + l₂ + l₃)) :
    etw (deleteEdgeFin (thetaPathGraph l₁ l₂ l₃) e₀).graph ≤ 2 := by
  classical
  rw [etw_le_two_iff_edgeInAtMostOneCycle]
  let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  let G' := deleteEdgeFin (thetaPathGraph l₁ l₂ l₃) e₀
  let orig : Fin G'.m → Fin (l₁ + l₂ + l₃) := fun e ↦
    ⟨if e.1 < e₀.1 then e.1 else e.1 + 1, by
      have : e.1 < l₁ + l₂ + l₃ - 1 := e.isLt; have := e₀.isLt; split_ifs <;> omega⟩
  have horig_inj : Function.Injective orig := fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only [orig] at hv; split_ifs at hv <;> omega)
  have horig_ne : ∀ e, orig e ≠ e₀ := fun e h ↦ by
    have hv := congrArg Fin.val h; dsimp only [orig] at hv; split_ifs at hv <;> omega
  have horig_surj : ∀ e : Fin (l₁ + l₂ + l₃), e ≠ e₀ → ∃ f : Fin G'.m, orig f = e := by
    intro e he
    have hev : e.1 ≠ e₀.1 := fun h ↦ he (Fin.ext h)
    have hlt : e.1 < l₁ + l₂ + l₃ := e.isLt
    have he0lt : e₀.1 < l₁ + l₂ + l₃ := e₀.isLt
    by_cases h : e.1 < e₀.1
    · refine ⟨(⟨e.1, by omega⟩ : Fin (l₁ + l₂ + l₃ - 1)), Fin.ext (by
        change (if e.1 < e₀.1 then e.1 else e.1 + 1) = e.1; simp only [h, ↓reduceIte])⟩
    · refine ⟨(⟨e.1 - 1, by omega⟩ : Fin (l₁ + l₂ + l₃ - 1)), Fin.ext (by
        change (if e.1 - 1 < e₀.1 then e.1 - 1 else e.1 - 1 + 1) = e.1
        have hnot : ¬ e.1 - 1 < e₀.1 := by omega
        simp only [hnot, ↓reduceIte]; omega)⟩
  let pOf : Fin (l₁ + l₂ + l₃) → Fin 3 := fun e ↦
    if e.1 < l₁ then 0 else if e.1 < l₁ + l₂ then 1 else 2
  let p₀ := pOf e₀
  -- Every vertex in the image of a cycle homomorphism has `≥ 2` incident edges in the cycle.
  have hcyc_two_inc : ∀ (r : ℕ) (hr : 2 ≤ r)
      (φ : Multigraph.Hom (cycleGraph r hr).graph G'.graph)
      (hφe : Function.Injective φ.toEdge) (j : Fin r),
      2 ≤ ({f ∈ Set.range φ.toEdge | G'.graph.Inc f (φ.toVertex j)}).ncard := by
    intro r hr φ hφe j
    let prv : Fin r := ⟨(j.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
    have hne : j ≠ prv := by
      intro h; have hv := congrArg Fin.val h; dsimp only [prv] at hv; have hj := j.isLt
      by_cases hj0 : j.1 = 0
      · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have : j.1 + r - 1 = r + (j.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hi1 : G'.graph.Inc (φ.toEdge j) (φ.toVertex j) := by
      rw [Multigraph.inc_iff, φ.map_ends j]
      exact Sym2.mem_map.mpr ⟨j, Sym2.mem_mk_left _ _, rfl⟩
    have hi2 : G'.graph.Inc (φ.toEdge prv) (φ.toVertex j) := by
      rw [Multigraph.inc_iff, φ.map_ends prv]
      refine Sym2.mem_map.mpr ⟨j, ?_, rfl⟩
      change j ∈ s(prv, (⟨(prv.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r))
      have heq : (⟨(prv.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := by
        apply Fin.ext; dsimp only [prv]; have hj := j.isLt
        by_cases hj0 : j.1 = 0
        · have hr1 : r - 1 < r := by omega
          rw [hj0, zero_add, Nat.mod_eq_of_lt hr1]
          have : r - 1 + 1 = r := by omega
          rw [this, Nat.mod_self]
        · have : j.1 + r - 1 = r + (j.1 - 1) := by omega
          have hj1 : j.1 - 1 < r := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj1]
          have h1 : j.1 - 1 + 1 = j.1 := by omega
          rw [h1, Nat.mod_eq_of_lt hj]
      rw [heq]; exact Sym2.mem_mk_right _ _
    calc 2 = ({φ.toEdge j, φ.toEdge prv} : Set (Fin G'.m)).ncard :=
          (Set.ncard_pair (hφe.ne hne)).symm
      _ ≤ _ := Set.ncard_le_ncard (by
          intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
          rcases hf with rfl | rfl
          · exact ⟨⟨j, rfl⟩, hi1⟩
          · exact ⟨⟨prv, rfl⟩, hi2⟩) (Set.toFinite _)
  -- Every cycle in `G'` avoids the broken path `p₀`.
  let E_intact : Set (Fin G'.m) := {f : Fin G'.m | pOf (orig f) ≠ p₀}
  have hno_p0 : ∀ (C : Set (Fin G'.m)), IsMultigraphCycle G' C → C ⊆ E_intact := by
    intro C hC_cyc
    rcases isMultigraphCycle_iff.mp hC_cyc with ⟨r, hr, φ, _, hφe, rfl⟩
    rintro e ⟨k, rfl⟩ hp
    change pOf (orig (φ.toEdge k)) = p₀ at hp
    have hmid : ∃ w : Fin N, G'.graph.Inc (φ.toEdge k) w ∧
        ∀ f : Fin G'.m, G'.graph.Inc f w → f = φ.toEdge k := by
      have he0Lt : e₀.1 < l₁ + l₂ + l₃ := e₀.isLt
      have heLt : (orig (φ.toEdge k)).1 < l₁ + l₂ + l₃ := (orig (φ.toEdge k)).isLt
      have hne_val : (orig (φ.toEdge k)).1 ≠ e₀.1 := fun h ↦ horig_ne (φ.toEdge k) (Fin.ext h)
      dsimp only [p₀, pOf] at hp
      by_cases h1 : (orig (φ.toEdge k)).1 < l₁
      · by_cases h3 : e₀.1 < l₁
        · refine ⟨⟨2, by omega⟩, ?_, fun f hf ↦ horig_inj (Fin.ext ?_)⟩
          · rw [Multigraph.inc_iff]
            change (⟨2, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ (orig (φ.toEdge k))
            rw [thetaPathEnds_eq]; simp only [h1, ↓reduceDIte, Sym2.mem_iff]
            have hl1 : l₁ = 2 := by omega
            by_cases hk0 : (orig (φ.toEdge k)).1 = 0
            · right; exact Fin.ext (by
                change 2 = thetaPathVert 2 l₁ ((orig (φ.toEdge k)).1 + 1)
                rw [hk0, hl1]; rfl)
            · left; exact Fin.ext (by
                change 2 = thetaPathVert 2 l₁ (orig (φ.toEdge k)).1
                have hk1 : (orig (φ.toEdge k)).1 = 1 := by omega
                rw [hk1, hl1]; rfl)
          · rw [Multigraph.inc_iff] at hf
            change (⟨2, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ (orig f) at hf
            have hfne : (orig f).1 ≠ e₀.1 := fun h ↦ horig_ne f (Fin.ext h)
            have hfLt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
            simp only [thetaPathEnds_eq] at hf
            by_cases hf1 : (orig f).1 < l₁
            · omega
            · by_cases hf2 : (orig f).1 < l₁ + l₂
              · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
                rcases hf with h | h
                · have hv : 2 = thetaPathVert (2 + (l₁ - 1)) l₂ ((orig f).1 - l₁) :=
                    congrArg Fin.val h
                  simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                · have hv : 2 = thetaPathVert (2 + (l₁ - 1)) l₂ ((orig f).1 - l₁ + 1) :=
                    congrArg Fin.val h
                  simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
              · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
                rcases hf with h | h
                · have hv : 2 =
                      thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ ((orig f).1 - l₁ - l₂) :=
                    congrArg Fin.val h
                  simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                · have hv : 2 =
                      thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ ((orig f).1 - l₁ - l₂ + 1) :=
                    congrArg Fin.val h
                  simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
        · simp only [h1, h3, ↓reduceIte] at hp; split_ifs at hp <;> exact absurd hp (by decide)
      · by_cases h2 : (orig (φ.toEdge k)).1 < l₁ + l₂
        · by_cases h3 : e₀.1 < l₁
          · simp only [h1, h2, h3, ↓reduceIte] at hp; exact absurd hp (by decide)
          · by_cases h4 : e₀.1 < l₁ + l₂
            · refine ⟨⟨2 + (l₁ - 1), by omega⟩, ?_, fun f hf ↦ horig_inj (Fin.ext ?_)⟩
              · rw [Multigraph.inc_iff]
                change (⟨2 + (l₁ - 1), by omega⟩ : Fin N) ∈
                  thetaPathEnds l₁ l₂ l₃ (orig (φ.toEdge k))
                rw [thetaPathEnds_eq]; simp only [h1, h2, ↓reduceDIte, Sym2.mem_iff]
                have hl2 : l₂ = 2 := by omega
                by_cases hk0 : (orig (φ.toEdge k)).1 = l₁
                · right; exact Fin.ext (by
                    change 2 + (l₁ - 1) =
                      thetaPathVert (2 + (l₁ - 1)) l₂ ((orig (φ.toEdge k)).1 - l₁ + 1)
                    rw [hk0, Nat.sub_self, hl2]; rfl)
                · left; exact Fin.ext (by
                    change 2 + (l₁ - 1) =
                      thetaPathVert (2 + (l₁ - 1)) l₂ ((orig (φ.toEdge k)).1 - l₁)
                    have hsub : (orig (φ.toEdge k)).1 - l₁ = 1 := by omega
                    rw [hsub, hl2]; rfl)
              · rw [Multigraph.inc_iff] at hf
                change (⟨2 + (l₁ - 1), by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ (orig f) at hf
                have hfne : (orig f).1 ≠ e₀.1 := fun h ↦ horig_ne f (Fin.ext h)
                have hfLt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
                simp only [thetaPathEnds_eq] at hf
                by_cases hf1 : (orig f).1 < l₁
                · simp only [hf1, ↓reduceDIte, Sym2.mem_iff] at hf
                  rcases hf with h | h
                  · have hv : 2 + (l₁ - 1) = thetaPathVert 2 l₁ (orig f).1 := congrArg Fin.val h
                    simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                  · have hv : 2 + (l₁ - 1) = thetaPathVert 2 l₁ ((orig f).1 + 1) :=
                      congrArg Fin.val h
                    simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                · by_cases hf2 : (orig f).1 < l₁ + l₂
                  · omega
                  · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
                    rcases hf with h | h
                    · have hv : 2 + (l₁ - 1) =
                          thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ ((orig f).1 - l₁ - l₂) :=
                        congrArg Fin.val h
                      simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                    · have hv : 2 + (l₁ - 1) =
                          thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ ((orig f).1 - l₁ - l₂ + 1) :=
                        congrArg Fin.val h
                      simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
            · simp only [h1, h2, h3, h4, ↓reduceIte] at hp; exact absurd hp (by decide)
        · by_cases h3 : e₀.1 < l₁
          · simp only [h1, h2, h3, ↓reduceIte] at hp; exact absurd hp (by decide)
          · by_cases h4 : e₀.1 < l₁ + l₂
            · simp only [h1, h2, h3, h4, ↓reduceIte] at hp; exact absurd hp (by decide)
            · refine ⟨⟨2 + (l₁ - 1) + (l₂ - 1), by omega⟩, ?_, fun f hf ↦ horig_inj (Fin.ext ?_)⟩
              · rw [Multigraph.inc_iff]
                change (⟨2 + (l₁ - 1) + (l₂ - 1), by omega⟩ : Fin N) ∈
                  thetaPathEnds l₁ l₂ l₃ (orig (φ.toEdge k))
                rw [thetaPathEnds_eq]; simp only [h1, h2, ↓reduceDIte, Sym2.mem_iff]
                have hl3 : l₃ = 2 := by omega
                by_cases hk0 : (orig (φ.toEdge k)).1 = l₁ + l₂
                · right; exact Fin.ext (by
                    change 2 + (l₁ - 1) + (l₂ - 1) = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                      ((orig (φ.toEdge k)).1 - l₁ - l₂ + 1)
                    have hsub : (orig (φ.toEdge k)).1 - l₁ - l₂ = 0 := by omega
                    rw [hsub, hl3]; rfl)
                · left; exact Fin.ext (by
                    change 2 + (l₁ - 1) + (l₂ - 1) = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                      ((orig (φ.toEdge k)).1 - l₁ - l₂)
                    have hsub : (orig (φ.toEdge k)).1 - l₁ - l₂ = 1 := by omega
                    rw [hsub, hl3]; rfl)
              · rw [Multigraph.inc_iff] at hf
                change (⟨2 + (l₁ - 1) + (l₂ - 1), by omega⟩ : Fin N) ∈
                  thetaPathEnds l₁ l₂ l₃ (orig f) at hf
                have hfne : (orig f).1 ≠ e₀.1 := fun h ↦ horig_ne f (Fin.ext h)
                have hfLt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
                simp only [thetaPathEnds_eq] at hf
                by_cases hf1 : (orig f).1 < l₁
                · simp only [hf1, ↓reduceDIte, Sym2.mem_iff] at hf
                  rcases hf with h | h
                  · have hv : 2 + (l₁ - 1) + (l₂ - 1) = thetaPathVert 2 l₁ (orig f).1 :=
                      congrArg Fin.val h
                    simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                  · have hv : 2 + (l₁ - 1) + (l₂ - 1) = thetaPathVert 2 l₁ ((orig f).1 + 1) :=
                      congrArg Fin.val h
                    simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                · by_cases hf2 : (orig f).1 < l₁ + l₂
                  · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
                    rcases hf with h | h
                    · have hv : 2 + (l₁ - 1) + (l₂ - 1) =
                          thetaPathVert (2 + (l₁ - 1)) l₂ ((orig f).1 - l₁) := congrArg Fin.val h
                      simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                    · have hv : 2 + (l₁ - 1) + (l₂ - 1) =
                          thetaPathVert (2 + (l₁ - 1)) l₂ ((orig f).1 - l₁ + 1) :=
                        congrArg Fin.val h
                      simp only [thetaPathVert_eq] at hv; split_ifs at hv <;> omega
                  · omega
    obtain ⟨w, hw_inc, hw_uniq⟩ := hmid
    have hw_range : w ∈ Set.range φ.toVertex := by
      have hw_mem : w ∈ Sym2.map φ.toVertex ((cycleGraph r hr).graph.ends k) := by
        rw [← φ.map_ends k]; exact (G'.graph.inc_iff).mp hw_inc
      rcases Sym2.mem_map.mp hw_mem with ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
    rcases hw_range with ⟨j, rfl⟩
    have hge2 := hcyc_two_inc r hr φ hφe j
    have hle1 : ({f ∈ Set.range φ.toEdge | G'.graph.Inc f (φ.toVertex j)}).ncard ≤ 1 := by
      calc ({f ∈ Set.range φ.toEdge | G'.graph.Inc f (φ.toVertex j)}).ncard
          ≤ ({φ.toEdge k} : Set (Fin G'.m)).ncard :=
            Set.ncard_le_ncard (fun f ⟨_, hf⟩ ↦ hw_uniq f hf) (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega
  -- Every vertex has at most `2` incident edges inside `E_intact`.
  have hdeg_intact : ∀ v : Fin N, ({f ∈ E_intact | G'.graph.Inc f v}).ncard ≤ 2 := by
    intro v
    have hvLt : v.1 < N := v.isLt
    by_cases hv2 : v.1 < 2
    · have hinj : Set.InjOn (fun f ↦ pOf (orig f)) {f ∈ E_intact | G'.graph.Inc f v} := by
        intro f₁ ⟨_, hi1⟩ f₂ ⟨_, hi2⟩ hp
        by_contra hne
        have hne_val : (orig f₁).1 ≠ (orig f₂).1 := fun h ↦ hne (horig_inj (Fin.ext h))
        have h1lt : (orig f₁).1 < l₁ + l₂ + l₃ := (orig f₁).isLt
        have h2lt : (orig f₂).1 < l₁ + l₂ + l₃ := (orig f₂).isLt
        rw [Multigraph.inc_iff] at hi1 hi2
        change v ∈ thetaPathEnds l₁ l₂ l₃ (orig f₁) at hi1
        change v ∈ thetaPathEnds l₁ l₂ l₃ (orig f₂) at hi2
        dsimp only [pOf] at hp; simp only [thetaPathEnds_eq] at hi1 hi2
        by_cases h1a : (orig f₁).1 < l₁
        · by_cases h2a : (orig f₂).1 < l₁
          · simp only [h1a, ↓reduceDIte, Sym2.mem_iff] at hi1
            simp only [h2a, ↓reduceDIte, Sym2.mem_iff] at hi2
            rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;>
              (have hv1 := congrArg Fin.val h1; have hv2' := congrArg Fin.val h2
               simp only [thetaPathVert_eq] at hv1 hv2'; split_ifs at hv1 hv2' <;> omega)
          · simp only [h1a, h2a, ↓reduceIte] at hp; split_ifs at hp <;> exact absurd hp (by decide)
        · by_cases h1b : (orig f₁).1 < l₁ + l₂
          · by_cases h2a : (orig f₂).1 < l₁
            · simp only [h1a, h1b, h2a, ↓reduceIte] at hp; exact absurd hp (by decide)
            · by_cases h2b : (orig f₂).1 < l₁ + l₂
              · simp only [h1a, h1b, ↓reduceDIte, Sym2.mem_iff] at hi1
                simp only [h2a, h2b, ↓reduceDIte, Sym2.mem_iff] at hi2
                rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;>
                  (have hv1 := congrArg Fin.val h1; have hv2' := congrArg Fin.val h2
                   simp only [thetaPathVert_eq] at hv1 hv2'; split_ifs at hv1 hv2' <;> omega)
              · simp only [h1a, h1b, h2a, h2b, ↓reduceIte] at hp; exact absurd hp (by decide)
          · by_cases h2a : (orig f₂).1 < l₁
            · simp only [h1a, h1b, h2a, ↓reduceIte] at hp; exact absurd hp (by decide)
            · by_cases h2b : (orig f₂).1 < l₁ + l₂
              · simp only [h1a, h1b, h2a, h2b, ↓reduceIte] at hp; exact absurd hp (by decide)
              · simp only [h1a, h1b, ↓reduceDIte, Sym2.mem_iff] at hi1
                simp only [h2a, h2b, ↓reduceDIte, Sym2.mem_iff] at hi2
                rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;>
                  (have hv1 := congrArg Fin.val h1; have hv2' := congrArg Fin.val h2
                   simp only [thetaPathVert_eq] at hv1 hv2'; split_ifs at hv1 hv2' <;> omega)
      calc ({f ∈ E_intact | G'.graph.Inc f v}).ncard
          ≤ ((Set.univ : Set (Fin 3)) \ {p₀}).ncard :=
            Set.ncard_le_ncard_of_injOn (fun f ↦ pOf (orig f))
              (fun f ⟨hf, _⟩ ↦ ⟨Set.mem_univ _, hf⟩) hinj (Set.toFinite _)
        _ = 2 := by
            have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ p₀) (Set.toFinite _)
            rw [Set.ncard_univ, Nat.card_fin] at this; omega
    · -- Internal vertex `v.1 ≥ 2`: belongs to a single path of length 2, so `≤ 2` incident edges.
      by_cases hv_p1 : v.1 < 2 + (l₁ - 1)
      · have hsub : orig '' {f ∈ E_intact | G'.graph.Inc f v} ⊆
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          rintro _ ⟨f, ⟨_, hf⟩, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rw [Multigraph.inc_iff] at hf; change v ∈ thetaPathEnds l₁ l₂ l₃ (orig f) at hf
          have hflt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
          simp only [thetaPathEnds_eq] at hf
          by_cases hf1 : (orig f).1 < l₁
          · by_cases h0 : (orig f).1 = 0
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by dsimp only; omega))
          · by_cases hf2 : (orig f).1 < l₁ + l₂
            · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
              rcases hf with h | h <;>
                (have hv := congrArg Fin.val h; simp only [thetaPathVert_eq] at hv
                 split_ifs at hv <;> omega)
            · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
              rcases hf with h | h <;>
                (have hv := congrArg Fin.val h; simp only [thetaPathVert_eq] at hv
                 split_ifs at hv <;> omega)
        rw [← Set.ncard_image_of_injective _ horig_inj]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      · by_cases hv_p2 : v.1 < 2 + (l₁ - 1) + (l₂ - 1)
        · have hsub : orig '' {f ∈ E_intact | G'.graph.Inc f v} ⊆
              {⟨l₁, by omega⟩, ⟨l₁ + 1, by omega⟩} := by
            rintro _ ⟨f, ⟨_, hf⟩, rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rw [Multigraph.inc_iff] at hf; change v ∈ thetaPathEnds l₁ l₂ l₃ (orig f) at hf
            have hflt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
            simp only [thetaPathEnds_eq] at hf
            by_cases hf1 : (orig f).1 < l₁
            · simp only [hf1, ↓reduceDIte, Sym2.mem_iff] at hf
              rcases hf with h | h <;>
                (have hv := congrArg Fin.val h; simp only [thetaPathVert_eq] at hv
                 split_ifs at hv <;> omega)
            · by_cases hf2 : (orig f).1 < l₁ + l₂
              · by_cases h0 : (orig f).1 = l₁
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext (by dsimp only; omega))
              · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
                rcases hf with h | h <;>
                  (have hv := congrArg Fin.val h; simp only [thetaPathVert_eq] at hv
                   split_ifs at hv <;> omega)
          rw [← Set.ncard_image_of_injective _ horig_inj]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
        · have hsub : orig '' {f ∈ E_intact | G'.graph.Inc f v} ⊆
              {⟨l₁ + l₂, by omega⟩, ⟨l₁ + l₂ + 1, by omega⟩} := by
            rintro _ ⟨f, ⟨_, hf⟩, rfl⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rw [Multigraph.inc_iff] at hf; change v ∈ thetaPathEnds l₁ l₂ l₃ (orig f) at hf
            have hflt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
            simp only [thetaPathEnds_eq] at hf
            by_cases hf1 : (orig f).1 < l₁
            · simp only [hf1, ↓reduceDIte, Sym2.mem_iff] at hf
              rcases hf with h | h <;>
                (have hv := congrArg Fin.val h; simp only [thetaPathVert_eq] at hv
                 split_ifs at hv <;> omega)
            · by_cases hf2 : (orig f).1 < l₁ + l₂
              · simp only [hf1, hf2, ↓reduceDIte, Sym2.mem_iff] at hf
                rcases hf with h | h <;>
                  (have hv := congrArg Fin.val h; simp only [thetaPathVert_eq] at hv
                   split_ifs at hv <;> omega)
              · by_cases h0 : (orig f).1 = l₁ + l₂
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext (by dsimp only; omega))
          rw [← Set.ncard_image_of_injective _ horig_inj]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  -- Therefore every cycle in `G'` equals `E_intact`!
  have hcyc_eq_intact : ∀ (C : Set (Fin G'.m)), IsMultigraphCycle G' C → C = E_intact := by
    intro C hC
    have hsub : C ⊆ E_intact := hno_p0 C hC
    rcases isMultigraphCycle_iff.mp hC with ⟨r, hr, φ, _, hφe, rfl⟩
    let VC : Set (Fin N) := Set.range φ.toVertex
    have hstep : ∀ (u v : Fin N), u ∈ VC → ∀ f ∈ E_intact, G'.graph.IsLink f u v →
        f ∈ Set.range φ.toEdge ∧ v ∈ VC := by
      intro u v ⟨j, hj⟩ f hfE hlink
      have hge2 := hcyc_two_inc r hr φ hφe j
      have hle2 := hdeg_intact u
      have hsub_u : {g ∈ Set.range φ.toEdge | G'.graph.Inc g u} ⊆
          {g ∈ E_intact | G'.graph.Inc g u} := fun g ⟨hgC, hgI⟩ ↦ ⟨hsub hgC, hgI⟩
      have heq_u := Set.eq_of_subset_of_ncard_le hsub_u (by rw [hj] at hge2; omega) (Set.toFinite _)
      have hfC : f ∈ Set.range φ.toEdge := by
        have : f ∈ {g ∈ Set.range φ.toEdge | G'.graph.Inc g u} := by
          rw [heq_u]; exact ⟨hfE, (G'.graph.inc_iff).mpr hlink.left_mem⟩
        exact this.1
      rcases hfC with ⟨k, rfl⟩
      have hv_mem : v ∈ Sym2.map φ.toVertex ((cycleGraph r hr).graph.ends k) := by
        rw [← φ.map_ends k]; exact hlink.right_mem
      rcases Sym2.mem_map.mp hv_mem with ⟨t, _, rfl⟩
      exact ⟨⟨k, rfl⟩, ⟨t, rfl⟩⟩
    -- Any edge in `thetaPathGraph` (`l₁, l₂, l₃ ≤ 2`) touches `0` or `1`, so `0 ∈ VC ∨ 1 ∈ VC`.
    let u0 : Fin N := ⟨0, by omega⟩
    let u1 : Fin N := ⟨1, by omega⟩
    have h0_or_1 : u0 ∈ VC ∨ u1 ∈ VC := by
      let f0 := φ.toEdge (⟨0, by omega⟩ : Fin r)
      have hend_in : ∀ z : Fin N, z ∈ G'.graph.ends f0 → z ∈ VC := by
        intro z hz
        rw [φ.map_ends (⟨0, by omega⟩ : Fin r), Sym2.mem_map] at hz
        rcases hz with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      have hlt : (orig f0).1 < l₁ + l₂ + l₃ := (orig f0).isLt
      have hdef : G'.graph.ends f0 = thetaPathEnds l₁ l₂ l₃ (orig f0) := rfl
      rw [hdef] at hend_in; simp only [thetaPathEnds_eq] at hend_in
      by_cases ha : (orig f0).1 < l₁
      · simp only [ha, ↓reduceDIte] at hend_in
        by_cases h0 : (orig f0).1 = 0
        · left; apply hend_in; rw [Sym2.mem_iff]; left
          exact Fin.ext (by change 0 = thetaPathVert 2 l₁ (orig f0).1; rw [h0]; rfl)
        · right; apply hend_in; rw [Sym2.mem_iff]; right
          exact Fin.ext (by
            change 1 = thetaPathVert 2 l₁ ((orig f0).1 + 1)
            have : (orig f0).1 + 1 = l₁ := by omega
            have hl0 : l₁ ≠ 0 := by omega
            rw [this]; rw [thetaPathVert_self hl0])
      · by_cases hb : (orig f0).1 < l₁ + l₂
        · simp only [ha, hb, ↓reduceDIte] at hend_in
          by_cases h0 : (orig f0).1 = l₁
          · left; apply hend_in; rw [Sym2.mem_iff]; left
            exact Fin.ext (by
              change 0 = thetaPathVert (2 + (l₁ - 1)) l₂ ((orig f0).1 - l₁)
              rw [h0, Nat.sub_self]; rfl)
          · right; apply hend_in; rw [Sym2.mem_iff]; right
            exact Fin.ext (by
              change 1 = thetaPathVert (2 + (l₁ - 1)) l₂ ((orig f0).1 - l₁ + 1)
              have : (orig f0).1 - l₁ + 1 = l₂ := by omega
              have hl0 : l₂ ≠ 0 := by omega
              rw [this]; rw [thetaPathVert_self hl0])
        · simp only [ha, hb, ↓reduceDIte] at hend_in
          by_cases h0 : (orig f0).1 = l₁ + l₂
          · left; apply hend_in; rw [Sym2.mem_iff]; left
            exact Fin.ext (by
              change 0 = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ ((orig f0).1 - l₁ - l₂)
              have : (orig f0).1 - l₁ - l₂ = 0 := by omega
              rw [this]; rfl)
          · right; apply hend_in; rw [Sym2.mem_iff]; right
            exact Fin.ext (by
              change 1 = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ ((orig f0).1 - l₁ - l₂ + 1)
              have : (orig f0).1 - l₁ - l₂ + 1 = l₃ := by omega
              have hl0 : l₃ ≠ 0 := by omega
              rw [this]; rw [thetaPathVert_self hl0])
    -- Helper: traversing any intact path `p ≠ p₀` connects `u0 ↔ u1` and adds all its edges to `C`.
    have hpath_cover : ∀ (p : Fin 3), p ≠ p₀ →
        (u0 ∈ VC → u1 ∈ VC ∧ ∀ f : Fin G'.m, pOf (orig f) = p → f ∈ Set.range φ.toEdge) ∧
        (u1 ∈ VC → u0 ∈ VC) := by
      intro p hp_ne
      have hlink_of_orig : ∀ (e : Fin (l₁ + l₂ + l₃)) (he : pOf e = p) (a b : Fin N),
          thetaPathEnds l₁ l₂ l₃ e = s(a, b) →
          ∃ f : Fin G'.m, orig f = e ∧ f ∈ E_intact ∧ G'.graph.IsLink f a b := by
        intro e he a b hend
        have hne_e0 : e ≠ e₀ := fun h ↦ hp_ne (he.symm.trans (congrArg pOf h))
        obtain ⟨f, hf⟩ := horig_surj e hne_e0
        refine ⟨f, hf, ?_, (G'.graph.isLink_iff).mpr ?_⟩
        · change pOf (orig f) ≠ p₀; rw [hf, he]; exact hp_ne
        · change thetaPathEnds l₁ l₂ l₃ (orig f) = s(a, b); rw [hf]; exact hend
      have htraverse : ∀ (e_first e_last : Fin (l₁ + l₂ + l₃)) (len : ℕ) (w : Fin N),
          (len = 1 → pOf e_first = p ∧ thetaPathEnds l₁ l₂ l₃ e_first = s(u0, u1) ∧
            ∀ f : Fin G'.m, pOf (orig f) = p → orig f = e_first) →
          (len = 2 → pOf e_first = p ∧ pOf e_last = p ∧
            thetaPathEnds l₁ l₂ l₃ e_first = s(u0, w) ∧
            thetaPathEnds l₁ l₂ l₃ e_last = s(w, u1) ∧
            ∀ f : Fin G'.m, pOf (orig f) = p → orig f = e_first ∨ orig f = e_last) →
          (len = 1 ∨ len = 2) →
          (u0 ∈ VC → u1 ∈ VC ∧ ∀ f : Fin G'.m, pOf (orig f) = p → f ∈ Set.range φ.toEdge) ∧
          (u1 ∈ VC → u0 ∈ VC) := by
        intro ea eb len w hlen1 hlen2 hcases
        rcases hcases with rfl | rfl
        · obtain ⟨hpa, henda, huniq⟩ := hlen1 rfl
          obtain ⟨fa, hfa, hfaE, hfaL⟩ := hlink_of_orig ea hpa u0 u1 henda
          refine ⟨fun h0 ↦ ?_, fun h1 ↦ (hstep u1 u0 h1 fa hfaE hfaL.symm).2⟩
          obtain ⟨hfaC, h1⟩ := hstep u0 u1 h0 fa hfaE hfaL
          exact ⟨h1, fun f hf ↦ by
            have : f = fa := horig_inj ((huniq f hf).trans hfa.symm)
            rw [this]; exact hfaC⟩
        · obtain ⟨hpa, hpb, henda, hendb, huniq⟩ := hlen2 rfl
          obtain ⟨fa, hfa, hfaE, hfaL⟩ := hlink_of_orig ea hpa u0 w henda
          obtain ⟨fb, hfb, hfbE, hfbL⟩ := hlink_of_orig eb hpb w u1 hendb
          refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
          · obtain ⟨hfaC, hw⟩ := hstep u0 w h0 fa hfaE hfaL
            obtain ⟨hfbC, h1⟩ := hstep w u1 hw fb hfbE hfbL
            exact ⟨h1, fun f hf ↦ by
              rcases huniq f hf with h | h
              · rw [horig_inj (h.trans hfa.symm)]; exact hfaC
              · rw [horig_inj (h.trans hfb.symm)]; exact hfbC⟩
          · obtain ⟨_, hw⟩ := hstep u1 w h1 fb hfbE hfbL.symm
            exact (hstep w u0 hw fa hfaE hfaL.symm).2
      fin_cases p
      · refine htraverse ⟨0, by omega⟩ ⟨l₁ - 1, by omega⟩ l₁
          (if h : l₁ = 2 then ⟨2, by omega⟩ else u0) ?_ ?_ (by omega)
        · intro hl1
          refine ⟨by dsimp only [pOf]; simp [hl1], ?_, fun f hf ↦ Fin.ext ?_⟩
          · rw [thetaPathEnds_eq]; simp only [hl1, Nat.zero_lt_one, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext ?_)
            change thetaPathVert 2 1 1 = 1; rfl
          · dsimp only [pOf] at hf; by_cases h : (orig f).1 < l₁
            · dsimp only; omega
            · simp only [h, ↓reduceIte] at hf; split_ifs at hf <;> exact absurd hf (by decide)
        · intro hl1
          rw [dite_eq_left hl1]
          refine ⟨by dsimp only [pOf]; simp [hl1], by dsimp only [pOf]; simp [hl1], ?_, ?_,
            fun f hf ↦ ?_⟩
          · rw [thetaPathEnds_eq]; have h0lt : (0 : ℕ) < l₁ := by omega
            simp only [h0lt, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext ?_)
            change thetaPathVert 2 l₁ 1 = 2; rw [hl1]; rfl
          · rw [thetaPathEnds_eq]; have h1lt : l₁ - 1 < l₁ := by omega
            simp only [h1lt, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert 2 l₁ (l₁ - 1) = 2; rw [hl1]; rfl
            · change thetaPathVert 2 l₁ (l₁ - 1 + 1) = 1; rw [hl1]; rfl
          · dsimp only [pOf] at hf; by_cases h : (orig f).1 < l₁
            · by_cases h0 : (orig f).1 = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (by dsimp only; omega))
            · simp only [h, ↓reduceIte] at hf; split_ifs at hf <;> exact absurd hf (by decide)
      · refine htraverse ⟨l₁, by omega⟩ ⟨l₁ + l₂ - 1, by omega⟩ l₂
          (if h : l₂ = 2 then ⟨2 + (l₁ - 1), by omega⟩ else u0) ?_ ?_ (by omega)
        · intro hl2
          have ha : ¬ l₁ < l₁ := by omega
          have hb : l₁ < l₁ + l₂ := by omega
          refine ⟨by dsimp only [pOf]; simp only [ha, hb, ↓reduceIte]; rfl, ?_,
            fun f hf ↦ Fin.ext ?_⟩
          · rw [thetaPathEnds_eq]; simp only [ha, hb, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ - l₁) = 0; rw [Nat.sub_self]; rfl
            · change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ - l₁ + 1) = 1
              rw [Nat.sub_self, hl2]; rfl
          · dsimp only [pOf] at hf
            by_cases h1f : (orig f).1 < l₁
            · simp only [h1f, ↓reduceIte] at hf; exact absurd hf (by decide)
            · by_cases h2f : (orig f).1 < l₁ + l₂
              · dsimp only; omega
              · simp only [h1f, h2f, ↓reduceIte] at hf; exact absurd hf (by decide)
        · intro hl2
          rw [dite_eq_left hl2]
          have ha1 : ¬ l₁ < l₁ := by omega
          have hb1 : l₁ < l₁ + l₂ := by omega
          have ha2 : ¬ l₁ + l₂ - 1 < l₁ := by omega
          have hb2 : l₁ + l₂ - 1 < l₁ + l₂ := by omega
          refine ⟨by dsimp only [pOf]; simp only [ha1, hb1, ↓reduceIte]; rfl,
            by dsimp only [pOf]; simp only [ha2, hb2, ↓reduceIte]; rfl, ?_, ?_, fun f hf ↦ ?_⟩
          · rw [thetaPathEnds_eq]; simp only [ha1, hb1, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ - l₁) = 0; rw [Nat.sub_self]; rfl
            · change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ - l₁ + 1) = 2 + (l₁ - 1)
              rw [Nat.sub_self, hl2]; rfl
          · rw [thetaPathEnds_eq]; simp only [ha2, hb2, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - 1 - l₁) = 2 + (l₁ - 1)
              have hs : l₁ + l₂ - 1 - l₁ = 1 := by omega
              rw [hs, hl2]; rfl
            · change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - 1 - l₁ + 1) = 1
              have hs : l₁ + l₂ - 1 - l₁ = 1 := by omega
              rw [hs, hl2]; rfl
          · dsimp only [pOf] at hf
            by_cases h1f : (orig f).1 < l₁
            · simp only [h1f, ↓reduceIte] at hf; exact absurd hf (by decide)
            · by_cases h2f : (orig f).1 < l₁ + l₂
              · by_cases h0 : (orig f).1 = l₁
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext (by dsimp only; omega))
              · simp only [h1f, h2f, ↓reduceIte] at hf; exact absurd hf (by decide)
      · refine htraverse ⟨l₁ + l₂, by omega⟩ ⟨l₁ + l₂ + l₃ - 1, by omega⟩ l₃
          (if h : l₃ = 2 then ⟨2 + (l₁ - 1) + (l₂ - 1), by omega⟩ else u0) ?_ ?_ (by omega)
        · intro hl3
          have ha : ¬ l₁ + l₂ < l₁ := by omega
          have hb : ¬ l₁ + l₂ < l₁ + l₂ := by omega
          refine ⟨by dsimp only [pOf]; simp only [ha, hb, ↓reduceIte]; rfl, ?_,
            fun f hf ↦ Fin.ext ?_⟩
          · rw [thetaPathEnds_eq]; simp only [ha, hb, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ - l₁ - l₂) = 0
              have hs : l₁ + l₂ - l₁ - l₂ = 0 := by omega
              rw [hs]; rfl
            · change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ - l₁ - l₂ + 1) = 1
              have hs : l₁ + l₂ - l₁ - l₂ = 0 := by omega
              rw [hs, hl3]; rfl
          · dsimp only [pOf] at hf
            have hflt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
            by_cases h1f : (orig f).1 < l₁
            · simp only [h1f, ↓reduceIte] at hf; exact absurd hf (by decide)
            · by_cases h2f : (orig f).1 < l₁ + l₂
              · simp only [h1f, h2f, ↓reduceIte] at hf; exact absurd hf (by decide)
              · dsimp only; omega
        · intro hl3
          rw [dite_eq_left hl3]
          have ha1 : ¬ l₁ + l₂ < l₁ := by omega
          have hb1 : ¬ l₁ + l₂ < l₁ + l₂ := by omega
          have ha2 : ¬ l₁ + l₂ + l₃ - 1 < l₁ := by omega
          have hb2 : ¬ l₁ + l₂ + l₃ - 1 < l₁ + l₂ := by omega
          refine ⟨by dsimp only [pOf]; simp only [ha1, hb1, ↓reduceIte]; rfl,
            by dsimp only [pOf]; simp only [ha2, hb2, ↓reduceIte]; rfl, ?_, ?_, fun f hf ↦ ?_⟩
          · rw [thetaPathEnds_eq]; simp only [ha1, hb1, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ - l₁ - l₂) = 0
              have hs : l₁ + l₂ - l₁ - l₂ = 0 := by omega
              rw [hs]; rfl
            · change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ - l₁ - l₂ + 1) =
                2 + (l₁ - 1) + (l₂ - 1)
              have hs : l₁ + l₂ - l₁ - l₂ = 0 := by omega
              rw [hs, hl3]; rfl
          · rw [thetaPathEnds_eq]; simp only [ha2, hb2, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
            · change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ + l₃ - 1 - l₁ - l₂) =
                2 + (l₁ - 1) + (l₂ - 1)
              have hs : l₁ + l₂ + l₃ - 1 - l₁ - l₂ = 1 := by omega
              rw [hs, hl3]; rfl
            · change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                (l₁ + l₂ + l₃ - 1 - l₁ - l₂ + 1) = 1
              have hs : l₁ + l₂ + l₃ - 1 - l₁ - l₂ = 1 := by omega
              rw [hs, hl3]; rfl
          · dsimp only [pOf] at hf
            have hflt : (orig f).1 < l₁ + l₂ + l₃ := (orig f).isLt
            by_cases h1f : (orig f).1 < l₁
            · simp only [h1f, ↓reduceIte] at hf; exact absurd hf (by decide)
            · by_cases h2f : (orig f).1 < l₁ + l₂
              · simp only [h1f, h2f, ↓reduceIte] at hf; exact absurd hf (by decide)
              · by_cases h0 : (orig f).1 = l₁ + l₂
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext (by dsimp only; omega))
    have h0_in : u0 ∈ VC := by
      rcases h0_or_1 with h0 | h1
      · exact h0
      · obtain ⟨p, hp⟩ : ∃ p : Fin 3, p ≠ p₀ := by
          by_cases h : (0 : Fin 3) = p₀
          · exact ⟨1, by rw [← h]; decide⟩
          · exact ⟨0, h⟩
        exact (hpath_cover p hp).2 h1
    ext f
    exact ⟨fun hf ↦ hsub hf, fun hf ↦ (hpath_cover (pOf (orig f)) hf).1 h0_in |>.2 f rfl⟩
  rw [edgeInAtMostOneCycle_iff]
  intro e C₁ C₂ hC1 hC2 _ _
  exact (hcyc_eq_intact C₁ hC1).trans (hcyc_eq_intact C₂ hC2).symm

/-- Helper: `thetaPathGraph l₁ l₂ l₃` (`l₁, l₂, l₃ ∈ {1, 2}`) belongs to `obs_2`. -/
private lemma etwObstruction_two_thetaPathGraph (l₁ l₂ l₃ : ℕ)
    (h₁ : 1 ≤ l₁) (h₁' : l₁ ≤ 2) (h₂ : 1 ≤ l₂) (h₂' : l₂ ≤ 2) (h₃ : 1 ≤ l₃) (h₃' : l₃ ≤ 2) :
    etwObstruction 2 (thetaPathGraph l₁ l₂ l₃) := by
  classical
  let G := thetaPathGraph l₁ l₂ l₃
  let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  rw [etwObstruction_iff, isWeakTopMinorObstruction_iff]
  refine ⟨by
    change ¬ etw (thetaPathGraph l₁ l₂ l₃).graph ≤ 2
    have h3 := three_le_etw_thetaPathGraph l₁ l₂ l₃ h₁ h₂ h₃; omega,
    fun H hwtp hniso ↦ ?_⟩
  have hdeg0 : 3 ≤ edeg G.graph (⟨0, by omega⟩ : Fin N) := by
    let e1 : Fin (l₁ + l₂ + l₃) := ⟨0, by omega⟩
    let e2 : Fin (l₁ + l₂ + l₃) := ⟨l₁, by omega⟩
    let e3 : Fin (l₁ + l₂ + l₃) := ⟨l₁ + l₂, by omega⟩
    have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e2] at hv; omega
    have h13 : e1 ≠ e3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e3] at hv; omega
    have h23 : e2 ≠ e3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e2, e3] at hv; omega
    rw [edeg_eq]
    calc 3 = ({e1, e2, e3} : Set (Fin (l₁ + l₂ + l₃))).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
      _ ≤ _ := Set.ncard_le_ncard (by
          intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl
          · change G.graph.Inc e1 (⟨0, by omega⟩ : Fin N)
            rw [Multigraph.inc_iff]; change (⟨0, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ e1
            dsimp only [e1]; rw [thetaPathEnds_eq]; have ha : (0 : ℕ) < l₁ := by omega
            simp only [ha, ↓reduceDIte, Sym2.mem_iff]; left; exact Fin.ext rfl
          · change G.graph.Inc e2 (⟨0, by omega⟩ : Fin N)
            rw [Multigraph.inc_iff]; change (⟨0, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ e2
            dsimp only [e2]; rw [thetaPathEnds_eq]
            have ha : ¬ l₁ < l₁ := by omega
            have hb : l₁ < l₁ + l₂ := by omega
            simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff]; left
            exact Fin.ext (by change 0 = thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ - l₁)
                              rw [Nat.sub_self]; rfl)
          · change G.graph.Inc e3 (⟨0, by omega⟩ : Fin N)
            rw [Multigraph.inc_iff]; change (⟨0, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ e3
            dsimp only [e3]; rw [thetaPathEnds_eq]
            have ha : ¬ l₁ + l₂ < l₁ := by omega
            have hb : ¬ l₁ + l₂ < l₁ + l₂ := by omega
            simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff]; left
            exact Fin.ext (by
              change 0 = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ - l₁ - l₂)
              have hs : l₁ + l₂ - l₁ - l₂ = 0 := by omega
              rw [hs]; rfl)) (Set.toFinite _)
  have hdeg1 : 3 ≤ edeg G.graph (⟨1, by omega⟩ : Fin N) := by
    let e1 : Fin (l₁ + l₂ + l₃) := ⟨l₁ - 1, by omega⟩
    let e2 : Fin (l₁ + l₂ + l₃) := ⟨l₁ + l₂ - 1, by omega⟩
    let e3 : Fin (l₁ + l₂ + l₃) := ⟨l₁ + l₂ + l₃ - 1, by omega⟩
    have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e2] at hv; omega
    have h13 : e1 ≠ e3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e3] at hv; omega
    have h23 : e2 ≠ e3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e2, e3] at hv; omega
    rw [edeg_eq]
    calc 3 = ({e1, e2, e3} : Set (Fin (l₁ + l₂ + l₃))).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
      _ ≤ _ := Set.ncard_le_ncard (by
          intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl
          · change G.graph.Inc e1 (⟨1, by omega⟩ : Fin N)
            rw [Multigraph.inc_iff]; change (⟨1, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ e1
            dsimp only [e1]; rw [thetaPathEnds_eq]; have ha : l₁ - 1 < l₁ := by omega
            simp only [ha, ↓reduceDIte, Sym2.mem_iff]; right
            exact Fin.ext (by
              change 1 = thetaPathVert 2 l₁ (l₁ - 1 + 1)
              have hs : l₁ - 1 + 1 = l₁ := by omega
              have hl0 : l₁ ≠ 0 := by omega
              rw [hs]; rw [thetaPathVert_self hl0])
          · change G.graph.Inc e2 (⟨1, by omega⟩ : Fin N)
            rw [Multigraph.inc_iff]; change (⟨1, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ e2
            dsimp only [e2]; rw [thetaPathEnds_eq]
            have ha : ¬ l₁ + l₂ - 1 < l₁ := by omega
            have hb : l₁ + l₂ - 1 < l₁ + l₂ := by omega
            simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff]; right
            exact Fin.ext (by
              change 1 = thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + l₂ - 1 - l₁ + 1)
              have hs : l₁ + l₂ - 1 - l₁ + 1 = l₂ := by omega
              have hl0 : l₂ ≠ 0 := by omega
              rw [hs]; rw [thetaPathVert_self hl0])
          · change G.graph.Inc e3 (⟨1, by omega⟩ : Fin N)
            rw [Multigraph.inc_iff]; change (⟨1, by omega⟩ : Fin N) ∈ thetaPathEnds l₁ l₂ l₃ e3
            dsimp only [e3]; rw [thetaPathEnds_eq]
            have ha : ¬ l₁ + l₂ + l₃ - 1 < l₁ := by omega
            have hb : ¬ l₁ + l₂ + l₃ - 1 < l₁ + l₂ := by omega
            simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff]; right
            exact Fin.ext (by
              change 1 = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                (l₁ + l₂ + l₃ - 1 - l₁ - l₂ + 1)
              have hs : l₁ + l₂ + l₃ - 1 - l₁ - l₂ + 1 = l₃ := by omega
              have hl0 : l₃ ≠ 0 := by omega
              rw [hs]; rw [thetaPathVert_self hl0])) (Set.toFinite _)
  have hnoIsoVert : ∀ v : Fin N, 1 ≤ edeg G.graph v := by
    intro v
    have hvLt : v.1 < N := v.isLt
    by_cases hv0 : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0]; omega
    · by_cases hv1 : v.1 = 1
      · rw [show v = ⟨1, by omega⟩ from Fin.ext hv1]; omega
      · rw [edeg_eq]
        by_cases hp1 : v.1 < 2 + (l₁ - 1)
        · have hl1 : l₁ = 2 := by omega
          have hinc : G.graph.Inc (⟨0, by omega⟩ : Fin (l₁ + l₂ + l₃)) v := by
            rw [Multigraph.inc_iff]; change v ∈ thetaPathEnds l₁ l₂ l₃ ⟨0, by omega⟩
            have ha : (0 : ℕ) < l₁ := by omega
            rw [thetaPathEnds_eq]; simp only [ha, ↓reduceDIte, Sym2.mem_iff]; right
            exact Fin.ext (by change v.1 = thetaPathVert 2 l₁ 1; rw [hl1]; change v.1 = 2; omega)
          exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hinc (Set.toFinite _))
        · by_cases hp2 : v.1 < 2 + (l₁ - 1) + (l₂ - 1)
          · have hl2 : l₂ = 2 := by omega
            have hinc : G.graph.Inc (⟨l₁, by omega⟩ : Fin (l₁ + l₂ + l₃)) v := by
              rw [Multigraph.inc_iff]; change v ∈ thetaPathEnds l₁ l₂ l₃ ⟨l₁, by omega⟩
              have ha : ¬ l₁ < l₁ := by omega
              have hb : l₁ < l₁ + l₂ := by omega
              rw [thetaPathEnds_eq]; simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff]; right
              exact Fin.ext (by
                change v.1 = thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ - l₁ + 1)
                rw [Nat.sub_self, hl2]; change v.1 = 2 + (l₁ - 1); omega)
            exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hinc (Set.toFinite _))
          · have hl3 : l₃ = 2 := by omega
            have hinc : G.graph.Inc (⟨l₁ + l₂, by omega⟩ : Fin (l₁ + l₂ + l₃)) v := by
              rw [Multigraph.inc_iff]; change v ∈ thetaPathEnds l₁ l₂ l₃ ⟨l₁ + l₂, by omega⟩
              have ha : ¬ l₁ + l₂ < l₁ := by omega
              have hb : ¬ l₁ + l₂ < l₁ + l₂ := by omega
              rw [thetaPathEnds_eq]; simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff]; right
              exact Fin.ext (by
                change v.1 = thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ - l₁ - l₂ + 1)
                have hs : l₁ + l₂ - l₁ - l₂ = 0 := by omega
                rw [hs, hl3]; change v.1 = 2 + (l₁ - 1) + (l₂ - 1); omega)
            exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hinc (Set.toFinite _))
  have hno22 : ∀ (e : Fin (l₁ + l₂ + l₃)) (u v : Fin N), G.graph.IsLink e u v →
      ¬ (vdeg G.graph u = 2 ∧ edeg G.graph u = 2 ∧ vdeg G.graph v = 2 ∧ edeg G.graph v = 2) := by
    intro e u v hlink ⟨_, heu, _, hev⟩
    have hlt : e.1 < l₁ + l₂ + l₃ := e.isLt
    have hend : thetaPathEnds l₁ l₂ l₃ e = s(u, v) := hlink.ends_eq
    have hu_ne0 : u.1 ≠ 0 := fun h ↦ by rw [show u = ⟨0, by omega⟩ from Fin.ext h] at heu; omega
    have hu_ne1 : u.1 ≠ 1 := fun h ↦ by rw [show u = ⟨1, by omega⟩ from Fin.ext h] at heu; omega
    have hv_ne0 : v.1 ≠ 0 := fun h ↦ by rw [show v = ⟨0, by omega⟩ from Fin.ext h] at hev; omega
    have hv_ne1 : v.1 ≠ 1 := fun h ↦ by rw [show v = ⟨1, by omega⟩ from Fin.ext h] at hev; omega
    simp only [thetaPathEnds_eq] at hend
    by_cases ha : e.1 < l₁
    · simp only [ha, ↓reduceDIte, Sym2.eq_iff] at hend
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
         simp only [thetaPathVert_eq] at hv1 hv2; split_ifs at hv1 hv2 <;> omega)
    · by_cases hb : e.1 < l₁ + l₂
      · simp only [ha, hb, ↓reduceDIte, Sym2.eq_iff] at hend
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
           simp only [thetaPathVert_eq] at hv1 hv2; split_ifs at hv1 hv2 <;> omega)
      · simp only [ha, hb, ↓reduceDIte, Sym2.eq_iff] at hend
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
           simp only [thetaPathVert_eq] at hv1 hv2; split_ifs at hv1 hv2 <;> omega)
  obtain ⟨e₀, hdel⟩ := weakTopMinor_proper_imp_deleteEdgeFin_of_no_deg22 hnoIsoVert hno22 hwtp hniso
  exact (etw_le_of_weakTopMinor hdel).trans
    (etw_deleteEdgeFin_thetaPathGraph_le_two l₁ l₂ l₃ h₁ h₁' h₂ h₂' h₃ h₃' e₀)

/-- Each of the four graphs `obs2Graph i` (`Z_1^2, …, Z_4^2`) belongs to `obs_2`. -/
theorem etwObstruction_two_obs2Graph (i : Fin 4) : etwObstruction 2 (obs2Graph i) := by
  fin_cases i
  · exact etwObstruction_two_thetaPathGraph 1 1 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · exact etwObstruction_two_thetaPathGraph 2 1 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · exact etwObstruction_two_thetaPathGraph 2 2 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · exact etwObstruction_two_thetaPathGraph 2 2 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)

/-- **Theorem 4 (obstruction set)** (`arXiv:2112.07524`, Section 3):
`obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}` up to isomorphism. -/
theorem etwObstruction_two_iff_iso_obs2 (H : FinMultigraph) :
    etwObstruction 2 H ↔ ∃ i : Fin 4, Nonempty (Multigraph.Iso H.graph (obs2Graph i).graph) := by
  constructor
  · intro hH
    rcases (isWeakTopMinorObstruction_iff.mp (etwObstruction_iff.mp hH)) with ⟨hgt, hmin⟩
    change ¬ etw H.graph ≤ 2 at hgt
    have hex : ∃ i : Fin 4, WeakTopMinor (obs2Graph i) H := by
      by_contra hno; push Not at hno
      have := (etw_le_two_iff_no_obs2 H).mpr hno; omega
    obtain ⟨i, hwtp⟩ := hex
    refine ⟨i, ?_⟩
    by_contra hniso
    have hle : etw (obs2Graph i).graph ≤ 2 := hmin (obs2Graph i) hwtp fun ⟨e⟩ ↦ hniso ⟨e.symm⟩
    rw [etw_obs2Graph i] at hle; omega
  · rintro ⟨i, ⟨iso⟩⟩
    rcases (isWeakTopMinorObstruction_iff.mp (etwObstruction_iff.mp
      (etwObstruction_two_obs2Graph i))) with ⟨hgt, hmin⟩
    change ¬ etw (obs2Graph i).graph ≤ 2 at hgt
    rw [etwObstruction_iff, isWeakTopMinorObstruction_iff]
    refine ⟨by change ¬ etw H.graph ≤ 2; rw [← iso_etw_eq iso]; exact hgt,
      fun K hwtp hniso ↦ ?_⟩
    exact hmin K (hwtp.trans (WeakTopMinor.of_iso iso)) fun ⟨e⟩ ↦ hniso ⟨e.trans iso.symm⟩

end Theorem4Complete

end Papers.arxiv_2112_07524
