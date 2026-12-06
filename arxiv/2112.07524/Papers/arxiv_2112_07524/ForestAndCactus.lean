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

public import Papers.arxiv_2112_07524.ThetaPaths

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2112_07524.Figure3
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Section 3 Foundations: Forests (`obs_1`, Theorem 3) and Cactus Graphs

This module formalizes Section 3 of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`):

1. **Theorem 3 (`etw_le_one_iff_isMultigraphForest`, `etw_le_one_iff_not_weakTopMinor_cycleC2`,
   `etwObstruction_one_iff_iso_cycleC2`)**: `etw(G) ≤ 1` iff `G` is a forest iff `C_2 ≰_wtp G`,
   and `obs_1 = {C_2}` up to isomorphism.
2. **Theorem 4 (`isCactus_iff_edgeInAtMostOneCycle`, `etw_le_two_iff_isCactus`,
   `etw_le_two_iff_no_obs2`, `etwObstruction_two_iff_iso_obs2`)**: `etw(G) ≤ 2` iff `G` is a
   cactus graph (every edge belongs to at most one cycle, equivalently every block is a singleton,
   simple edge, `C_2`, or simple cycle `C_r`) iff `G` excludes `obs2Graph 0 .. obs2Graph 3`, and
   `obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}` up to isomorphism.
3. **Lemma 1 (`obs3Graph`, `etw_obs3Graph`, `etwObstruction_three_obs3Graph`,
   `not_weakTopMinor_obs3Graph_of_ne`, `infinite_etwObstruction_three`)**: the doubled cycles
   `Z_n^3` (`n ≥ 2`) form an infinite `≤_wtp`-antichain inside `obs_3`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Theorem 3: Forests and `obs_1 = {C_2}` -/

section Theorem3

/-- A finite loopless multigraph is a forest iff its underlying simple graph is acyclic and it
has no parallel edges (edge multiplicity at most `1`). -/
def IsMultigraphForest (G : FinMultigraph) : Prop :=
  G.graph.toSimpleGraph.IsAcyclic ∧ ∀ u v : Fin G.n, G.graph.edgeMultiplicity u v ≤ 1

theorem isMultigraphForest_iff {G : FinMultigraph} :
    IsMultigraphForest G ↔
      G.graph.toSimpleGraph.IsAcyclic ∧ ∀ u v : Fin G.n, G.graph.edgeMultiplicity u v ≤ 1 :=
  Iff.rfl

private lemma edgeMultiplicity_le_one_iff {G : FinMultigraph} {u v : Fin G.n} :
    G.graph.edgeMultiplicity u v ≤ 1 ↔
      ∀ e₁ e₂ : Fin G.m, G.graph.IsLink e₁ u v → G.graph.IsLink e₂ u v → e₁ = e₂ := by
  classical
  rw [Multigraph.edgeMultiplicity_def, Finset.card_le_one]
  constructor
  · intro h e₁ e₂ h1 h2
    exact h e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.ends_eq⟩)
      e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.ends_eq⟩)
  · intro h e₁ he₁ e₂ he₂
    exact h e₁ e₂ ((G.graph.isLink_iff).mpr (Finset.mem_filter.mp he₁).2)
      ((G.graph.isLink_iff).mpr (Finset.mem_filter.mp he₂).2)

/-- Every forest has edge-treewidth at most `1`. -/
theorem isMultigraphForest_implies_etw_le_one {G : FinMultigraph} (hF : IsMultigraphForest G) :
    etw G.graph ≤ 1 := by
  classical
  refine etw_le_of_forall_isBlock G.loopless fun B hB x ↦ ?_
  refine (rootedEtw_le_ncard_edges (induce G.graph B) x).trans ?_
  by_cases hnt : B.Nontrivial
  · obtain ⟨u, v, huv, rfl⟩ := hF.1.exists_adj_pair_of_isBlock hB hnt
    let _ : Fintype {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ ({u, v} : Set (Fin G.n))} :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    apply Subtype.ext
    have hlink_of : ∀ (e : Fin G.m), (∀ w ∈ G.graph.ends e, w ∈ ({u, v} : Set (Fin G.n))) →
        G.graph.IsLink e u v := by
      intro e he
      rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
      have ha : a = u ∨ a = v := he a hab.left_mem
      have hb : b = u ∨ b = v := he b hab.right_mem
      have hne : a ≠ b := G.loopless.ne_of_isLink hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hne rfl).elim
    exact edgeMultiplicity_le_one_iff.mp (hF.2 u v) e₁ e₂ (hlink_of e₁ he₁) (hlink_of e₂ he₂)
  · have hsub : B.Subsingleton := Set.not_nontrivial_iff.mp hnt
    have hempty : IsEmpty {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B} := ⟨fun ⟨e, he⟩ ↦ by
      rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
      exact G.loopless.ne_of_isLink hab (hsub (he a hab.left_mem) (he b hab.right_mem))⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; omega

/-- Any multigraph that is not a forest contains `C_2` as a weak topological minor. -/
theorem not_isMultigraphForest_implies_weakTopMinor_cycleC2 {G : FinMultigraph}
    (hnF : ¬ IsMultigraphForest G) : WeakTopMinor cycleC2 G := by
  classical
  rw [isMultigraphForest_iff, not_and_or] at hnF
  rcases hnF with hcyc | hmult
  · rw [SimpleGraph.IsAcyclic, not_forall] at hcyc
    obtain ⟨u, hcyc⟩ := hcyc
    rw [not_forall] at hcyc
    obtain ⟨c, hc⟩ := hcyc
    have hc : c.IsCycle := not_not.mp hc
    let r := c.length
    have hr3 : 3 ≤ r := hc.three_le_length
    let vertFn : Fin r → Fin G.n := fun k ↦ c.getVert k.1
    have hvert_inj : Function.Injective vertFn := by
      intro a b hab
      have hdrop_nd : c.support.dropLast.Nodup := by
        have hrev : c.support.reverse.tail.Nodup := by
          rw [← Walk.support_reverse]; exact hc.reverse.support_nodup
        have heq : c.support.dropLast = c.support.reverse.tail.reverse := by
          have hne : c.support ≠ [] := Walk.support_ne_nil c
          have hlast := List.dropLast_append_getLast hne
          have hrev_eq := congrArg List.reverse hlast
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev_eq
          have htail := congrArg List.tail hrev_eq
          simp only [List.tail_cons] at htail
          have hrev2 := congrArg List.reverse htail
          simp only [List.reverse_reverse] at hrev2
          exact hrev2
        rw [heq]; exact List.nodup_reverse.mpr hrev
      have hdl_len : c.support.dropLast.length = r := by
        rw [List.length_dropLast, c.length_support]; omega
      have hdl_get : ∀ k : Fin r, vertFn k = c.support.dropLast[k.1]'(by omega) := fun k ↦ by
        dsimp only [vertFn]
        rw [Walk.getVert_eq_support_getElem c (by omega)]
        exact (List.getElem_dropLast (i := k.1) (h := by omega)).symm
      have hab' : c.support.dropLast[a.1]'(by omega) = c.support.dropLast[b.1]'(by omega) := by
        rw [← hdl_get a, ← hdl_get b]; exact hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hdrop_nd).mp hab')
    have hcyc_adj : ∀ k : Fin r,
        G.graph.Adj (vertFn k) (vertFn ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := fun k ↦ by
      have hadj := Walk.adj_getVert_succ c k.isLt
      have h2 : c.getVert (k.1 + 1) = vertFn ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [vertFn]
        by_cases hlast : k.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlast]
        · have hlast' : k.1 + 1 = r := by omega
          rw [hlast', Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
      rw [← h2]; exact (Multigraph.toSimpleGraph_adj _).mp hadj
    have hex_e : ∀ k : Fin r, ∃ e : Fin G.m,
        G.graph.IsLink e (vertFn k) (vertFn ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := fun k ↦ by
      rcases (G.graph.adj_iff).mp (hcyc_adj k) with ⟨_, e, he⟩
      exact ⟨e, (G.graph.isLink_iff).mpr he⟩
    let edgeFn : Fin r → Fin G.m := fun k ↦ (hex_e k).choose
    have hedge_inj : Function.Injective edgeFn := by
      intro k₁ k₂ heq
      have h1 := (hex_e k₁).choose_spec.ends_eq
      have h2 := (hex_e k₂).choose_spec.ends_eq
      have hpair : s(vertFn k₁, vertFn ⟨(k₁.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) =
          s(vertFn k₂, vertFn ⟨(k₂.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) :=
        h1.symm.trans ((congrArg G.graph.ends heq).trans h2)
      rcases Sym2.eq_iff.mp hpair with ⟨ha, _⟩ | ⟨hab, hba⟩
      · exact hvert_inj ha
      · exfalso
        have h1' := congrArg Fin.val (hvert_inj hab)
        have h2' := congrArg Fin.val (hvert_inj hba)
        dsimp only at h1' h2'
        have hk1 := k₁.isLt; have hk2 := k₂.isLt
        by_cases h1lt : k₁.1 + 1 < r <;> by_cases h2lt : k₂.1 + 1 < r
        · rw [Nat.mod_eq_of_lt h1lt] at h2'; rw [Nat.mod_eq_of_lt h2lt] at h1'; omega
        · have : k₂.1 + 1 = r := by omega
          rw [this, Nat.mod_self] at h1'; rw [Nat.mod_eq_of_lt h1lt] at h2'; omega
        · have : k₁.1 + 1 = r := by omega
          rw [this, Nat.mod_self] at h2'; rw [Nat.mod_eq_of_lt h2lt] at h1'; omega
        · have : k₂.1 + 1 = r := by omega
          rw [this, Nat.mod_self] at h1'; omega
    have hsub : IsMultigraphSubgraph (cycleGraph r (by omega)).graph G.graph := by
      refine isMultigraphSubgraph_iff.mpr ⟨⟨vertFn, edgeFn, fun k ↦ ?_⟩, hvert_inj, hedge_inj⟩
      change G.graph.ends (edgeFn k) = Sym2.map vertFn (cycleGraphEnds r (by omega) k)
      rw [(hex_e k).choose_spec.ends_eq, cycleGraphEnds_eq, Sym2.map_mk]
    exact (weakTopMinor_cycleC2_cycleGraph r (by omega)).trans (WeakTopMinor.of_subgraph hsub)
  · push Not at hmult
    obtain ⟨u, v, huv⟩ := hmult
    have hnot1 : ¬ G.graph.edgeMultiplicity u v ≤ 1 := by omega
    rw [edgeMultiplicity_le_one_iff] at hnot1
    push Not at hnot1
    obtain ⟨e₁, e₂, h1, h2, he12⟩ := hnot1
    have huv_ne : u ≠ v := G.loopless.ne_of_isLink h1
    refine WeakTopMinor.of_subgraph (isMultigraphSubgraph_iff.mpr
      ⟨⟨fun i : Fin 2 ↦ if i.1 = 0 then u else v,
        fun e : Fin 2 ↦ if e.1 = 0 then e₁ else e₂, fun e ↦ ?_⟩,
       fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [huv_ne, huv_ne.symm] at h ⊢,
       fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [he12, he12.symm] at h ⊢⟩)
    fin_cases e
    · change G.graph.ends e₁ = Sym2.map _ s(0, 1)
      rw [Sym2.map_mk]; exact h1.ends_eq
    · change G.graph.ends e₂ = Sym2.map _ s(1, 0)
      rw [Sym2.map_mk]; exact h2.symm.ends_eq

/-- **Theorem 3 (1 ↔ 2)** (`arXiv:2112.07524`, Section 3):
`etw(G) ≤ 1` if and only if `G` is a forest. -/
theorem etw_le_one_iff_isMultigraphForest (G : FinMultigraph) :
    etw G.graph ≤ 1 ↔ IsMultigraphForest G := by
  constructor
  · intro h
    by_contra hnF
    have hle := etw_le_of_weakTopMinor (not_isMultigraphForest_implies_weakTopMinor_cycleC2 hnF)
    rw [etw_cycleC2] at hle; omega
  · exact isMultigraphForest_implies_etw_le_one

/-- **Theorem 3 (1 ↔ excluded `C_2`)**: `etw(G) ≤ 1` iff `C_2 ≰_wtp G`. -/
theorem etw_le_one_iff_not_weakTopMinor_cycleC2 (G : FinMultigraph) :
    etw G.graph ≤ 1 ↔ ¬ WeakTopMinor cycleC2 G := by
  constructor
  · intro h hwtp
    have hle := etw_le_of_weakTopMinor hwtp
    rw [etw_cycleC2] at hle; omega
  · intro hno
    apply isMultigraphForest_implies_etw_le_one
    by_contra hnF
    exact hno (not_isMultigraphForest_implies_weakTopMinor_cycleC2 hnF)

/-- `C_2 ∈ obs_1`. -/
theorem etwObstruction_one_cycleC2 : etwObstruction 1 cycleC2 := by
  rw [etwObstruction_iff, isWeakTopMinorObstruction_iff]
  refine ⟨by change ¬ etw cycleC2.graph ≤ 1; rw [etw_cycleC2]; omega, fun H hwtp hniso ↦ ?_⟩
  have hno22 : ∀ (e : Fin 2) (u v : Fin 2), cycleC2.graph.IsLink e u v →
      ¬ (vdeg cycleC2.graph u = 2 ∧ edeg cycleC2.graph u = 2 ∧
         vdeg cycleC2.graph v = 2 ∧ edeg cycleC2.graph v = 2) := by
    intro _ u _ _ ⟨hvu, _, _, _⟩
    have hle : vdeg cycleC2.graph u ≤ 1 := by
      rw [vdeg_eq]
      calc (cycleC2.graph.toSimpleGraph.neighborSet u).ncard
          ≤ ({v : Fin 2 | v ≠ u}).ncard := Set.ncard_le_ncard
            (fun w hw ↦ (SimpleGraph.Adj.ne hw).symm) (Set.toFinite _)
        _ ≤ ({if u = 0 then (1 : Fin 2) else 0} : Set (Fin 2)).ncard := Set.ncard_le_ncard
            (fun w hw ↦ by fin_cases u <;> fin_cases w <;> simp at hw ⊢) (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega
  obtain ⟨e₀, hdel⟩ := weakTopMinor_proper_imp_deleteEdgeFin_of_no_deg22
    (fun v ↦ by rw [edeg_cycleGraph 2 (by omega) v]; omega) hno22 hwtp hniso
  have hetw_del : etw (deleteEdgeFin cycleC2 e₀).graph ≤ 1 := by
    refine (etw_le_rootedEtw _ 0).trans ((rootedEtw_le_ncard_edges _ 0).trans ?_)
    simp
  exact (etw_le_of_weakTopMinor hdel).trans hetw_del

/-- **Theorem 3 (obstruction set)** (`arXiv:2112.07524`, Section 3):
`obs_1 = {C_2}` up to isomorphism. -/
theorem etwObstruction_one_iff_iso_cycleC2 (H : FinMultigraph) :
    etwObstruction 1 H ↔ Nonempty (Multigraph.Iso H.graph cycleC2.graph) := by
  constructor
  · intro hH
    rcases (isWeakTopMinorObstruction_iff.mp (etwObstruction_iff.mp hH)) with ⟨hgt, hmin⟩
    change ¬ etw H.graph ≤ 1 at hgt
    have hwtp : WeakTopMinor cycleC2 H := by
      by_contra hno
      have := (etw_le_one_iff_not_weakTopMinor_cycleC2 H).mpr hno; omega
    by_contra hniso
    have hle : etw cycleC2.graph ≤ 1 := hmin cycleC2 hwtp (fun ⟨e⟩ ↦ hniso ⟨e.symm⟩)
    rw [etw_cycleC2] at hle; omega
  · rintro ⟨iso⟩
    rcases (isWeakTopMinorObstruction_iff.mp (etwObstruction_iff.mp etwObstruction_one_cycleC2))
      with ⟨hgt, hmin⟩
    change ¬ etw cycleC2.graph ≤ 1 at hgt
    rw [etwObstruction_iff, isWeakTopMinorObstruction_iff]
    refine ⟨by change ¬ etw H.graph ≤ 1; rw [← iso_etw_eq iso]; exact hgt, fun K hwtp hniso ↦ ?_⟩
    exact hmin K (hwtp.trans (WeakTopMinor.of_iso iso)) fun ⟨e⟩ ↦ hniso ⟨e.trans iso.symm⟩

end Theorem3

/-! ### 2. Theorem 4: Cacti and `obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}` -/

section Theorem4

/-- A subset of edges `C` of `G` is a multigraph cycle iff it is the edge image of an injective
homomorphism from `cycleGraph r` for some `r ≥ 2`. -/
def IsMultigraphCycle (G : FinMultigraph) (C : Set (Fin G.m)) : Prop :=
  ∃ (r : ℕ) (hr : 2 ≤ r) (φ : Multigraph.Hom (cycleGraph r hr).graph G.graph),
    Function.Injective φ.toVertex ∧ Function.Injective φ.toEdge ∧ Set.range φ.toEdge = C

theorem isMultigraphCycle_iff {G : FinMultigraph} {C : Set (Fin G.m)} :
    IsMultigraphCycle G C ↔
      ∃ (r : ℕ) (hr : 2 ≤ r) (φ : Multigraph.Hom (cycleGraph r hr).graph G.graph),
        Function.Injective φ.toVertex ∧ Function.Injective φ.toEdge ∧ Set.range φ.toEdge = C :=
  Iff.rfl

/-- Every edge of `G` belongs to at most one cycle (`arXiv:2112.07524`, Section 3). -/
def EdgeInAtMostOneCycle (G : FinMultigraph) : Prop :=
  ∀ (e : Fin G.m) (C₁ C₂ : Set (Fin G.m)),
    IsMultigraphCycle G C₁ → IsMultigraphCycle G C₂ → e ∈ C₁ → e ∈ C₂ → C₁ = C₂

theorem edgeInAtMostOneCycle_iff {G : FinMultigraph} :
    EdgeInAtMostOneCycle G ↔
      ∀ (e : Fin G.m) (C₁ C₂ : Set (Fin G.m)),
        IsMultigraphCycle G C₁ → IsMultigraphCycle G C₂ → e ∈ C₁ → e ∈ C₂ → C₁ = C₂ :=
  Iff.rfl

/-- A biconnected induced block is a cactus block iff it has at most `1` vertex, `2` vertices with
at most `2` edges, or is a connected simple `2`-regular multigraph (a simple cycle `C_r`, `r ≥
  3`). -/
def IsCactusBlock {V E : Type*} (B : Multigraph V E) : Prop :=
  Nat.card V ≤ 1 ∨
  (Nat.card V = 2 ∧ Nat.card E ≤ 2) ∨
  (B.toSimpleGraph.Connected ∧
    (∀ u v : V, ∀ e₁ e₂ : E, B.IsLink e₁ u v → B.IsLink e₂ u v → e₁ = e₂) ∧
    ∀ v : V, edeg B v = 2)

theorem isCactusBlock_iff {V E : Type*} {B : Multigraph V E} :
    IsCactusBlock B ↔
      Nat.card V ≤ 1 ∨
      (Nat.card V = 2 ∧ Nat.card E ≤ 2) ∨
      (B.toSimpleGraph.Connected ∧
        (∀ u v : V, ∀ e₁ e₂ : E, B.IsLink e₁ u v → B.IsLink e₂ u v → e₁ = e₂) ∧
        ∀ v : V, edeg B v = 2) :=
  Iff.rfl

/-- A finite loopless multigraph is a cactus graph iff every block is a cactus block. -/
def IsCactus (G : FinMultigraph) : Prop :=
  ∀ B : Set (Fin G.n), G.graph.toSimpleGraph.IsBlock B → IsCactusBlock (induce G.graph B)

theorem isCactus_iff {G : FinMultigraph} :
    IsCactus G ↔
      ∀ B : Set (Fin G.n), G.graph.toSimpleGraph.IsBlock B → IsCactusBlock (induce G.graph B) :=
  Iff.rfl

/-- Every cactus graph has edge-treewidth at most `2`. -/
theorem isCactus_implies_etw_le_two {G : FinMultigraph} (hC : IsCactus G) : etw G.graph ≤ 2 := by
  refine etw_le_of_forall_isBlock G.loopless fun B hB x ↦ ?_
  rcases hC B hB with h1 | ⟨_, hE⟩ | ⟨hconn, hsimp, hreg⟩
  · have hempty : IsEmpty {e : Fin G.m // ∀ v ∈ G.graph.ends e, v ∈ B} := ⟨fun ⟨e, he⟩ ↦ by
      rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
      have hsub : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp h1
      have := hsub.elim ⟨a, he a hab.left_mem⟩ ⟨b, he b hab.right_mem⟩
      exact G.loopless.ne_of_isLink hab (congrArg Subtype.val this)⟩
    exact (rootedEtw_le_ncard_edges _ x).trans
      (by rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; omega)
  · exact (rootedEtw_le_ncard_edges _ x).trans hE
  · obtain ⟨r, hr3, ⟨iso⟩⟩ :=
      exists_iso_cycleGraph_of_two_regular (induce_isLoopless G.graph B G.loopless) hconn hsimp hreg
    rw [← iso_rootedEtw_eq iso x]
    exact rootedEtw_cycleGraph_le_two r (by omega) (iso.vertexEquiv x)

/-- Extract the prefix of a simple path `q` up to the first vertex hitting a set `P`. -/
private lemma exists_first_hit_path {V : Type*} {G : SimpleGraph V} {P : Set V} {a b : V}
    (q : G.Path a b) (hb : b ∈ P) :
    ∃ (y : V) (_ : y ∈ P) (r : G.Path a y),
      (∀ z ∈ r.1.support, z ≠ y → z ∉ P) ∧ ∀ z ∈ r.1.support, z ∈ q.1.support := by
  classical
  have haux : ∀ {a b : V} (w : G.Walk a b), w.IsPath → b ∈ P →
      ∃ (y : V) (hy : y ∈ P) (r : G.Path a y),
        (∀ z ∈ r.1.support, z ≠ y → z ∉ P) ∧ ∀ z ∈ r.1.support, z ∈ w.support := by
    intro a b w
    induction w with
    | @nil u =>
      intro _ hb
      exact ⟨u, hb, ⟨Walk.nil, Walk.IsPath.nil⟩,
        fun z hz hzu ↦ (hzu (by simpa [Walk.support_nil] using hz)).elim, fun z hz ↦ hz⟩
    | @cons x y z hxy rest ih =>
      intro hpath hz
      by_cases hxP : x ∈ P
      · exact ⟨x, hxP, ⟨Walk.nil, Walk.IsPath.nil⟩,
          fun w hw hwx ↦ (hwx (by simpa using hw)).elim,
          fun w hw ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hw
            exact hw ▸ List.mem_cons_self ..⟩
      · obtain ⟨t, htP, r, hr_nov, hr_sub⟩ := ih hpath.of_cons hz
        have hx_not : x ∉ r.1.support := fun hx ↦
          (List.nodup_cons.mp hpath.support_nodup).1 (hr_sub x hx)
        refine ⟨t, htP, ⟨Walk.cons hxy r.1, Walk.IsPath.cons r.2 hx_not⟩, ?_, ?_⟩
        · intro w hw hwt
          rcases List.mem_cons.mp hw with rfl | hwr
          · exact hxP
          · exact hr_nov w hwr hwt
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hwr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem x (hr_sub w hwr)
  exact haux q.1 q.2 hb

/-- Build an injective `thetaPathGraph l₁ l₂ l₃` embedding into `G` from three internally
vertex-disjoint simple paths of lengths `l₁, l₂, l₃ ≥ 1` between `u ≠ v` with pairwise distinct
edges. -/
private lemma embed_thetaPathGraph_from_paths {G : FinMultigraph} {u v : Fin G.n} (huv : u ≠ v)
    {l₁ l₂ l₃ : ℕ} (h₁ : 1 ≤ l₁) (h₂ : 1 ≤ l₂) (h₃ : 1 ≤ l₃)
    (v1 : Fin (l₁ + 1) → Fin G.n) (e1 : Fin l₁ → Fin G.m)
    (v2 : Fin (l₂ + 1) → Fin G.n) (e2 : Fin l₂ → Fin G.m)
    (v3 : Fin (l₃ + 1) → Fin G.n) (e3 : Fin l₃ → Fin G.m)
    (hv1_0 : v1 ⟨0, by omega⟩ = u) (hv1_end : v1 ⟨l₁, by omega⟩ = v)
    (hv2_0 : v2 ⟨0, by omega⟩ = u) (hv2_end : v2 ⟨l₂, by omega⟩ = v)
    (hv3_0 : v3 ⟨0, by omega⟩ = u) (hv3_end : v3 ⟨l₃, by omega⟩ = v)
    (hv1_inj : Function.Injective v1) (hv2_inj : Function.Injective v2)
    (hv3_inj : Function.Injective v3)
    (hd12 : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₂ + 1)),
      0 < i.1 → i.1 < l₁ → 0 < j.1 → j.1 < l₂ → v1 i ≠ v2 j)
    (hd13 : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₃ + 1)),
      0 < i.1 → i.1 < l₁ → 0 < j.1 → j.1 < l₃ → v1 i ≠ v3 j)
    (hd23 : ∀ (i : Fin (l₂ + 1)) (j : Fin (l₃ + 1)),
      0 < i.1 → i.1 < l₂ → 0 < j.1 → j.1 < l₃ → v2 i ≠ v3 j)
    (hl1 : ∀ k : Fin l₁, G.graph.IsLink (e1 k) (v1 ⟨k.1, by omega⟩) (v1 ⟨k.1 + 1, by omega⟩))
    (hl2 : ∀ k : Fin l₂, G.graph.IsLink (e2 k) (v2 ⟨k.1, by omega⟩) (v2 ⟨k.1 + 1, by omega⟩))
    (hl3 : ∀ k : Fin l₃, G.graph.IsLink (e3 k) (v3 ⟨k.1, by omega⟩) (v3 ⟨k.1 + 1, by omega⟩))
    (he1_inj : Function.Injective e1) (he2_inj : Function.Injective e2)
    (he3_inj : Function.Injective e3)
    (he12 : ∀ a b, e1 a ≠ e2 b) (he13 : ∀ a b, e1 a ≠ e3 b) (he23 : ∀ a b, e2 a ≠ e3 b) :
    ∃ φ : Multigraph.Hom (thetaPathGraph l₁ l₂ l₃).graph G.graph,
      Function.Injective φ.toVertex ∧ Function.Injective φ.toEdge := by
  let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  let fV : Fin N → Fin G.n := fun x ↦
    if hx0 : x.1 = 0 then u
    else if hx1 : x.1 = 1 then v
    else if hx2 : x.1 < 2 + (l₁ - 1) then v1 ⟨x.1 - 1, by omega⟩
    else if hx3 : x.1 < 2 + (l₁ - 1) + (l₂ - 1) then v2 ⟨x.1 - (2 + (l₁ - 1)) + 1, by omega⟩
    else v3 ⟨x.1 - (2 + (l₁ - 1) + (l₂ - 1)) + 1, by have := x.isLt; omega⟩
  let fE : Fin (l₁ + l₂ + l₃) → Fin G.m := fun e ↦
    if he1 : e.1 < l₁ then e1 ⟨e.1, he1⟩
    else if he2 : e.1 < l₁ + l₂ then e2 ⟨e.1 - l₁, by omega⟩
    else e3 ⟨e.1 - l₁ - l₂, by have := e.isLt; omega⟩
  have hfV_inj : Function.Injective fV := by
    intro a b hab
    have haLt := a.isLt; have hbLt := b.isLt
    dsimp only [fV] at hab
    split_ifs at hab with ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    all_goals first
      | exact Fin.ext (by omega)
      | (exfalso; have h := congrArg Fin.val (hv1_inj (hv1_0.trans hab)); dsimp only at h; omega)
      | (exfalso; have h := congrArg Fin.val (hv1_inj (hv1_end.trans hab)); dsimp only at h; omega)
      | (exfalso; have h := congrArg Fin.val (hv2_inj (hv2_0.trans hab)); dsimp only at h; omega)
      | (exfalso; have h := congrArg Fin.val (hv2_inj (hv2_end.trans hab)); dsimp only at h; omega)
      | (exfalso; have h := congrArg Fin.val (hv3_inj (hv3_0.trans hab)); dsimp only at h; omega)
      | (exfalso; have h := congrArg Fin.val (hv3_inj (hv3_end.trans hab)); dsimp only at h; omega)
      | (exfalso; have h :=
          congrArg Fin.val (hv1_inj (hab.trans hv1_0.symm)); dsimp only at h; omega)
      | (exfalso; have h :=
          congrArg Fin.val (hv1_inj (hab.trans hv1_end.symm)); dsimp only at h; omega)
      | (exfalso; have h :=
          congrArg Fin.val (hv2_inj (hab.trans hv2_0.symm)); dsimp only at h; omega)
      | (exfalso; have h :=
          congrArg Fin.val (hv2_inj (hab.trans hv2_end.symm)); dsimp only at h; omega)
      | (exfalso; have h :=
          congrArg Fin.val (hv3_inj (hab.trans hv3_0.symm)); dsimp only at h; omega)
      | (exfalso; have h :=
          congrArg Fin.val (hv3_inj (hab.trans hv3_end.symm)); dsimp only at h; omega)
      | (have h := congrArg Fin.val (hv1_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | (have h := congrArg Fin.val (hv2_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | (have h := congrArg Fin.val (hv3_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | (refine (hd12 _ _ ?_ ?_ ?_ ?_ hab).elim <;> (dsimp only; omega))
      | (refine (hd12 _ _ ?_ ?_ ?_ ?_ hab.symm).elim <;> (dsimp only; omega))
      | (refine (hd13 _ _ ?_ ?_ ?_ ?_ hab).elim <;> (dsimp only; omega))
      | (refine (hd13 _ _ ?_ ?_ ?_ ?_ hab.symm).elim <;> (dsimp only; omega))
      | (refine (hd23 _ _ ?_ ?_ ?_ ?_ hab).elim <;> (dsimp only; omega))
      | (refine (hd23 _ _ ?_ ?_ ?_ ?_ hab.symm).elim <;> (dsimp only; omega))
  have hfE_inj : Function.Injective fE := by
    intro a b hab
    have haLt := a.isLt; have hbLt := b.isLt
    dsimp only [fE] at hab
    split_ifs at hab
    all_goals first
      | (have h := congrArg Fin.val (he1_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | (have h := congrArg Fin.val (he2_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | (have h := congrArg Fin.val (he3_inj hab); dsimp only at h; exact Fin.ext (by omega))
      | exact (he12 _ _ hab).elim
      | exact (he12 _ _ hab.symm).elim
      | exact (he13 _ _ hab).elim
      | exact (he13 _ _ hab.symm).elim
      | exact (he23 _ _ hab).elim
      | exact (he23 _ _ hab.symm).elim
  have hfv1 : ∀ (k : ℕ) (hk : k ≤ l₁),
      fV ⟨thetaPathVert 2 l₁ k, thetaPathVert_lt hk (by omega) (by omega)⟩ = v1 ⟨k, by omega⟩ := by
    intro k hk; dsimp only [fV]; simp only [thetaPathVert_eq]
    by_cases h0 : k = 0
    · subst h0; simp only [↓reduceIte, ↓reduceDIte]; exact hv1_0.symm
    · by_cases hl : k = l₁
      · subst hl; simp only [h0, ↓reduceIte, one_ne_zero, ↓reduceDIte]; exact hv1_end.symm
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (k - 1) = 0 := by omega
        have hb : ¬ 2 + (k - 1) = 1 := by omega
        have hc : 2 + (k - 1) < 2 + (l₁ - 1) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hfv2 : ∀ (k : ℕ) (hk : k ≤ l₂),
      fV ⟨thetaPathVert (2 + (l₁ - 1)) l₂ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
        v2 ⟨k, by omega⟩ := by
    intro k hk; dsimp only [fV]; simp only [thetaPathVert_eq]
    by_cases h0 : k = 0
    · subst h0; simp only [↓reduceIte, ↓reduceDIte]; exact hv2_0.symm
    · by_cases hl : k = l₂
      · subst hl; simp only [h0, ↓reduceIte, one_ne_zero, ↓reduceDIte]; exact hv2_end.symm
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (l₁ - 1) + (k - 1) = 0 := by omega
        have hb : ¬ 2 + (l₁ - 1) + (k - 1) = 1 := by omega
        have hc : ¬ 2 + (l₁ - 1) + (k - 1) < 2 + (l₁ - 1) := by omega
        have hd : 2 + (l₁ - 1) + (k - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, hc, hd, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hfv3 : ∀ (k : ℕ) (hk : k ≤ l₃),
      fV ⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ k,
        thetaPathVert_lt hk (by omega) (by omega)⟩ = v3 ⟨k, by omega⟩ := by
    intro k hk; dsimp only [fV]; simp only [thetaPathVert_eq]
    by_cases h0 : k = 0
    · subst h0; simp only [↓reduceIte, ↓reduceDIte]; exact hv3_0.symm
    · by_cases hl : k = l₃
      · subst hl; simp only [h0, ↓reduceIte, one_ne_zero, ↓reduceDIte]; exact hv3_end.symm
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) = 0 := by omega
        have hb : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) = 1 := by omega
        have hc : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 + (l₁ - 1) := by omega
        have hd : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, hc, hd, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  refine ⟨⟨fV, fE, fun e ↦ ?_⟩, hfV_inj, hfE_inj⟩
  change G.graph.ends (fE e) = Sym2.map fV (thetaPathEnds l₁ l₂ l₃ e)
  have heLt : e.1 < l₁ + l₂ + l₃ := e.isLt
  dsimp only [fE]; rw [thetaPathEnds_eq]
  split_ifs with he1 he2
  · rw [Sym2.map_mk, hfv1 e.1 (by omega), hfv1 (e.1 + 1) (by omega)]
    exact (hl1 ⟨e.1, he1⟩).ends_eq
  · rw [Sym2.map_mk, hfv2 (e.1 - l₁) (by omega), hfv2 (e.1 - l₁ + 1) (by omega)]
    exact (hl2 ⟨e.1 - l₁, by omega⟩).ends_eq
  · rw [Sym2.map_mk, hfv3 (e.1 - l₁ - l₂) (by omega), hfv3 (e.1 - l₁ - l₂ + 1) (by omega)]
    exact (hl3 ⟨e.1 - l₁ - l₂, by omega⟩).ends_eq

/-- Helper: extract vertex/edge arrays from a simple path `p` in `G.toSimpleGraph`. -/
private lemma path_to_arrays {G : FinMultigraph} {u v : Fin G.n}
    (p : G.graph.toSimpleGraph.Path u v) :
    ∃ (vArr : Fin (p.1.length + 1) → Fin G.n) (eArr : Fin p.1.length → Fin G.m),
      vArr ⟨0, by omega⟩ = u ∧ vArr ⟨p.1.length, by omega⟩ = v ∧
      Function.Injective vArr ∧ Function.Injective eArr ∧
      (∀ k : Fin (p.1.length + 1), vArr k = p.1.getVert k.1) ∧
      ∀ k : Fin p.1.length, G.graph.IsLink (eArr k) (vArr ⟨k.1, by omega⟩) (vArr ⟨k.1 +
        1, by omega⟩)
    := by
  classical
  let vArr : Fin (p.1.length + 1) → Fin G.n := fun k ↦ p.1.getVert k.1
  have hv_inj : Function.Injective vArr := by
    intro a b hab
    have ha := Walk.getVert_eq_support_getElem p.1 (by omega : a.1 ≤ p.1.length)
    have hb := Walk.getVert_eq_support_getElem p.1 (by omega : b.1 ≤ p.1.length)
    dsimp only [vArr] at hab; rw [ha, hb] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff p.2.support_nodup).mp hab)
  have hex : ∀ k : Fin p.1.length, ∃ e : Fin G.m,
      G.graph.IsLink e (vArr ⟨k.1, by omega⟩) (vArr ⟨k.1 + 1, by omega⟩) := fun k ↦ by
    have hadj := (Multigraph.toSimpleGraph_adj _).mp (Walk.adj_getVert_succ p.1 k.isLt)
    rcases (G.graph.adj_iff).mp hadj with ⟨_, e, he⟩
    exact ⟨e, (G.graph.isLink_iff).mpr he⟩
  let eArr : Fin p.1.length → Fin G.m := fun k ↦ (hex k).choose
  have he_inj : Function.Injective eArr := by
    intro a b hab
    have h1 := (hex a).choose_spec.ends_eq
    have h2 := (hex b).choose_spec.ends_eq
    have hpair : s(vArr ⟨a.1, by omega⟩, vArr ⟨a.1 + 1, by omega⟩) =
        s(vArr ⟨b.1, by omega⟩, vArr ⟨b.1 + 1, by omega⟩) :=
      h1.symm.trans ((congrArg G.graph.ends hab).trans h2)
    rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h1', h2'⟩
    · have := congrArg Fin.val (hv_inj h); dsimp only at this; exact Fin.ext this
    · have h1'' := congrArg Fin.val (hv_inj h1')
      have h2'' := congrArg Fin.val (hv_inj h2')
      dsimp only at h1'' h2''; omega
  exact ⟨vArr, eArr, Walk.getVert_zero p.1, Walk.getVert_length p.1, hv_inj, he_inj,
    fun _ ↦ rfl, fun k ↦ (hex k).choose_spec⟩

/-- Every non-cactus multigraph contains some `thetaPathGraph l₁ l₂ l₃` (`l₁, l₂, l₃ ≥ 1`) as a
subgraph. -/
theorem not_isCactus_implies_exists_thetaPathGraph_subgraph {G : FinMultigraph}
    (hnC : ¬ IsCactus G) :
    ∃ (l₁ l₂ l₃ : ℕ), 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ 1 ≤ l₃ ∧
      ∃ φ : Multigraph.Hom (thetaPathGraph l₁ l₂ l₃).graph G.graph,
        Function.Injective φ.toVertex ∧ Function.Injective φ.toEdge := by
  classical
  rw [IsCactus, not_forall] at hnC
  obtain ⟨B, hB⟩ := hnC
  rw [Classical.not_imp] at hB
  obtain ⟨hB_block, hB_not⟩ := hB
  let H := induce G.graph B
  have hH_loop : H.IsLoopless := induce_isLoopless G.graph B G.loopless
  have hH_conn : H.toSimpleGraph.Connected := by rw [induce_toSimpleGraph]; exact hB_block.connected
  have hH_cut : ∀ v : B, ¬ H.toSimpleGraph.IsCutVertex v := fun v ↦ by
    rw [induce_toSimpleGraph]; exact hB_block.not_isCutVertex v
  have hB_card2 : 2 ≤ Nat.card B := by
    by_contra hlt; apply hB_not; exact Or.inl (by omega)
  -- Helper: lift a path in `H.toSimpleGraph` to `G.graph.toSimpleGraph`.
  let embB : H.toSimpleGraph →g G.graph.toSimpleGraph :=
    ⟨Subtype.val, fun h ↦ by rw [induce_toSimpleGraph] at h; exact h⟩
  -- Case A: some pair in `H` has multiplicity `≥ 3`.
  by_cases hmult3 : ∃ u v : B, 3 ≤ ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).ncard
  · obtain ⟨u, v, h3⟩ := hmult3
    have hne1 : ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e₁, he₁⟩ := hne1
    have hne2 : ({e : Fin G.m | G.graph.IsLink e u.1 v.1} \ {e₁}).Nonempty := by
      have := Set.ncard_sdiff_singleton_add_one he₁ (Set.toFinite _)
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e₂, he₂, h21⟩ := hne2
    have hne3 : (({e : Fin G.m | G.graph.IsLink e u.1 v.1} \ {e₁}) \ {e₂}).Nonempty := by
      have h1 := Set.ncard_sdiff_singleton_add_one he₁ (Set.toFinite _)
      have h2 := Set.ncard_sdiff_singleton_add_one
        (s := {e : Fin G.m | G.graph.IsLink e u.1 v.1} \ {e₁}) (a := e₂) ⟨he₂, h21⟩ (Set.toFinite _)
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e₃, ⟨he₃, h31⟩, h32⟩ := hne3
    have huv : u.1 ≠ v.1 := G.loopless.ne_of_isLink he₁
    refine ⟨1, 1, 1, le_rfl, le_rfl, le_rfl,
      embed_thetaPathGraph_from_paths huv le_rfl le_rfl le_rfl
        (fun i ↦ if i.1 = 0 then u.1 else v.1) (fun _ ↦ e₁)
        (fun i ↦ if i.1 = 0 then u.1 else v.1) (fun _ ↦ e₂)
        (fun i ↦ if i.1 = 0 then u.1 else v.1) (fun _ ↦ e₃)
        rfl rfl rfl rfl rfl rfl
        (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [huv, huv.symm] at h ⊢)
        (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [huv, huv.symm] at h ⊢)
        (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [huv, huv.symm] at h ⊢)
        (fun i _ hi1 hi2 _ _ ↦ by omega) (fun i _ hi1 hi2 _ _ ↦ by omega)
        (fun i _ hi1 hi2 _ _ ↦ by omega)
        (fun k ↦ by fin_cases k; exact he₁)
        (fun k ↦ by fin_cases k; exact he₂)
        (fun k ↦ by fin_cases k; exact he₃)
        (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
        (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
        (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
        (fun _ _ ↦ Ne.symm h21) (fun _ _ ↦ Ne.symm h31) (fun _ _ ↦ Ne.symm h32)⟩
  · -- Now every pair in `B` has multiplicity `≤ 2`.
    push Not at hmult3
    -- Case B: some pair `{u, v}` in `B` has multiplicity `= 2`.
    by_cases hmult2 : ∃ u v : B, 2 ≤ ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).ncard
    · obtain ⟨u, v, h2⟩ := hmult2
      have hne2' : ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e₂, he₂⟩ := hne2'
      have hne3 : ({e : Fin G.m | G.graph.IsLink e u.1 v.1} \ {e₂}).Nonempty := by
        have := Set.ncard_sdiff_singleton_add_one he₂ (Set.toFinite _)
        exact Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨e₃, he₃, h32⟩ := hne3
      have huv_val : u.1 ≠ v.1 := G.loopless.ne_of_isLink he₂
      have huv : u ≠ v := fun h ↦ huv_val (congrArg Subtype.val h)
      -- Since `B` is not a cactus block and `edgeMultiplicity ≤ 2`, `|B| ≥ 3`!
      have hB_card3 : 3 ≤ Nat.card B := by
        by_contra hlt
        have hB2 : Nat.card B = 2 := by omega
        apply hB_not; refine Or.inr (Or.inl ⟨hB2, ?_⟩)
        have hsubE : ∀ e : {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B},
            G.graph.IsLink e.1 u.1 v.1 := fun ⟨e, he⟩ ↦ by
          rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
          have hpair : ∀ z : B, z = u ∨ z = v := fun z ↦ by
            by_contra hz; push Not at hz
            have h3 : 3 ≤ Nat.card B := by
              rw [← Set.ncard_univ]
              calc 3 = ({u, v, z} : Set B).ncard := by
                    rw [Set.ncard_insert_of_notMem (by simp [huv, hz.1.symm]),
                      Set.ncard_pair hz.2.symm]
                _ ≤ (Set.univ : Set B).ncard :=
                  Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            omega
          have ha := hpair ⟨a, he a hab.left_mem⟩
          have hb := hpair ⟨b, he b hab.right_mem⟩
          have hne := G.loopless.ne_of_isLink hab
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact (hne ((congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm)).elim
          · rw [← congrArg Subtype.val ha, ← congrArg Subtype.val hb]; exact hab
          · rw [← congrArg Subtype.val ha, ← congrArg Subtype.val hb]; exact hab.symm
          · exact (hne ((congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm)).elim
        calc Nat.card {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B}
            = (Set.univ : Set {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B}).ncard :=
              (Set.ncard_univ _).symm
          _ ≤ ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).ncard :=
              Set.ncard_le_ncard_of_injOn Subtype.val (fun e _ ↦ hsubE e)
                Subtype.val_injective.injOn (Set.toFinite _)
          _ ≤ 2 := by have := hmult3 u v; omega
      -- Pick a third vertex `w ∈ B \ {u, v}`!
      have hex_w : ∃ w : B, w ≠ u ∧ w ≠ v := by
        by_contra hall; push Not at hall
        have hle : Nat.card B ≤ 2 := by
          rw [← Set.ncard_univ]
          calc (Set.univ : Set B).ncard
              ≤ ({u, v} : Set B).ncard := Set.ncard_le_ncard (fun z _ ↦ by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                by_cases h : z = u
                · exact Or.inl h
                · exact Or.inr (hall z h)) (Set.toFinite _)
            _ = 2 := Set.ncard_pair huv
        omega
      obtain ⟨w, hwu, hwv⟩ := hex_w
      obtain ⟨p₁, hp₁⟩ :=
        (hH_conn w u).exists_walk_notMem_support_of_not_isCutVertex (hH_cut v) hwv huv
      obtain ⟨p₂, hp₂⟩ :=
        (hH_conn w v).exists_walk_notMem_support_of_not_isCutVertex (hH_cut u) hwu huv.symm
      -- Combine `p₁.reverse` (`u ↝ w`, avoiding `v`) and `p₂` (`w ↝ v`, avoiding `u`) into a simple
      -- path `q` from `u` to `v` of length `≥ 2` (it never uses edge `{u, v}`!).
      let qWalk := p₁.reverse.append p₂
      let q := qWalk.toPath
      have hq_len2 : 2 ≤ q.1.length := by
        by_contra hlt
        have hq0 : q.1.length ≠ 0 := fun h0 ↦ by
          have := Walk.getVert_zero q.1; have h1 := Walk.getVert_length q.1
          rw [h0] at h1; exact huv (this.symm.trans h1)
        have hq1 : q.1.length = 1 := by omega
        -- Then `q.1` is a single edge `s(u, v)`, which must appear in `qWalk.edges`!
        have huv_edge : s(u, v) ∈ q.1.edges := by
          cases hqe : q.1 with
          | nil => simp [hqe] at hq1
          | @cons _ y _ hxy rest =>
            cases rest with
            | nil => simp
            | cons _ _ => simp [hqe] at hq1
        have hsub_e : q.1.edges ⊆ qWalk.edges := Walk.edges_toPath_subset_edges qWalk
        have hmem := hsub_e huv_edge
        rw [Walk.edges_append, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · rw [Walk.edges_reverse, List.mem_reverse] at h1
          exact hp₁ (Walk.snd_mem_support_of_mem_edges p₁ h1)
        · exact hp₂ (Walk.fst_mem_support_of_mem_edges p₂ h2)
      let qG : G.graph.toSimpleGraph.Path u.1 v.1 :=
        ⟨q.1.map embB, by
          rw [Walk.isPath_def, Walk.support_map]
          exact q.2.support_nodup.map Subtype.val_injective⟩
      have hqG_len : qG.1.length = q.1.length := Walk.length_map embB q.1
      obtain ⟨v1, e1, hv10, hv1e, hv1i, he1i, _, hl1⟩ := path_to_arrays qG
      -- Every edge `e1 k` has at least one internal endpoint `∉ {u.1, v.1}`, so `e1 k ∉ {e₂, e₃}`!
      have he1_ne : ∀ (k : Fin qG.1.length) (e' : Fin G.m), G.graph.IsLink e' u.1 v.1 →
        e1 k ≠ e' := by
        intro k e' he' heq
        have hpair : s(v1 ⟨k.1, by omega⟩, v1 ⟨k.1 + 1, by omega⟩) = s(u.1, v.1) :=
          (hl1 k).ends_eq.symm.trans ((congrArg G.graph.ends heq).trans he'.ends_eq)
        rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1' := congrArg Fin.val (hv1i (ha.trans hv10.symm))
          have h2' := congrArg Fin.val (hv1i (hb.trans hv1e.symm))
          dsimp only at h1' h2'; omega
        · have h1' := congrArg Fin.val (hv1i (ha.trans hv1e.symm))
          have h2' := congrArg Fin.val (hv1i (hb.trans hv10.symm))
          dsimp only at h1' h2'; omega
      refine ⟨qG.1.length, 1, 1, by omega, le_rfl, le_rfl,
        embed_thetaPathGraph_from_paths huv_val (by omega) le_rfl le_rfl
          v1 e1
          (fun i ↦ if i.1 = 0 then u.1 else v.1) (fun _ ↦ e₂)
          (fun i ↦ if i.1 = 0 then u.1 else v.1) (fun _ ↦ e₃)
          hv10 hv1e rfl rfl rfl rfl
          hv1i
          (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [huv_val, huv_val.symm] at h ⊢)
          (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [huv_val, huv_val.symm] at h ⊢)
          (fun _ _ _ _ hj1 hj2 ↦ by omega) (fun _ _ _ _ hj1 hj2 ↦ by omega)
          (fun _ _ hi1 hi2 _ _ ↦ by omega)
          hl1 (fun k ↦ by fin_cases k; exact he₂) (fun k ↦ by fin_cases k; exact he₃)
          he1i (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
          (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
          (fun k _ ↦ he1_ne k e₂ he₂) (fun k _ ↦ he1_ne k e₃ he₃) (fun _ _ ↦ Ne.symm h32)⟩
    · -- Case C: `H` is simple (`∀ u v, edgeMultiplicity ≤ 1`)!
      push Not at hmult2
      have hH_simp : ∀ u v : B, ∀ e₁ e₂ : {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B},
          H.IsLink e₁ u v → H.IsLink e₂ u v → e₁ = e₂ := by
        intro u v e₁ e₂ h1 h2
        apply Subtype.ext
        have hle1 : ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).ncard ≤ 1 := by
          have := hmult2 u v; omega
        by_contra hne
        have h2le : 2 ≤ ({e : Fin G.m | G.graph.IsLink e u.1 v.1}).ncard := by
          calc 2 = ({e₁.1, e₂.1} : Set (Fin G.m)).ncard := (Set.ncard_pair hne).symm
            _ ≤ _ := Set.ncard_le_ncard (by
              intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
              rcases hf with rfl | rfl
              · exact (induce_isLink_iff G.graph B _ _ _).mp h1
              · exact (induce_isLink_iff G.graph B _ _ _).mp h2) (Set.toFinite _)
        omega
      have hB_card3 : 3 ≤ Nat.card B := by
        by_contra hlt
        have hB2 : Nat.card B = 2 := by omega
        apply hB_not; refine Or.inr (Or.inl ⟨hB2, ?_⟩)
        obtain ⟨u, v, huv⟩ : ∃ u v : B, u ≠ v := by
          by_contra hall; push Not at hall
          have : Subsingleton B := ⟨hall⟩
          have := Finite.card_le_one_iff_subsingleton.mpr this; omega
        have hle1 : Nat.card {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B} ≤ 1 := by
          let _ : Fintype {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B} := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
          intro e₁ e₂
          have hpair : ∀ z : B, z = u ∨ z = v := fun z ↦ by
            by_contra hz; push Not at hz
            have h3 : 3 ≤ Nat.card B := by
              rw [← Set.ncard_univ]
              calc 3 = ({u, v, z} : Set B).ncard := by
                    rw [Set.ncard_insert_of_notMem (by simp [huv, hz.1.symm]),
                      Set.ncard_pair hz.2.symm]
                _ ≤ _ := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            omega
          have hlink_of : ∀ e : {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B}, H.IsLink e u v := by
            intro e; rcases H.exists_isLink e with ⟨a, b, hab⟩
            have hne := hH_loop.ne_of_isLink hab
            rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
            · exact (hne rfl).elim
            · exact hab
            · exact hab.symm
            · exact (hne rfl).elim
          exact hH_simp u v e₁ e₂ (hlink_of e₁) (hlink_of e₂)
        omega
      -- Every vertex in a simple biconnected graph on `≥ 3` vertices has `vdeg = edeg ≥ 2`.
      have hvdeg_eq_edeg : ∀ x : B, vdeg H x = edeg H x := fun x ↦ by
        apply le_antisymm (vdeg_le_edeg H x)
        let _ : Fintype B := Fintype.ofFinite B
        let _ : Fintype {e : Fin G.m // ∀ w ∈ G.graph.ends e, w ∈ B} := Fintype.ofFinite _
        have hcov : ({e | H.Inc e x}).toFinset ⊆
            (H.toSimpleGraph.neighborSet x).toFinset.biUnion
              (fun w ↦ Finset.univ.filter fun e ↦ H.IsLink e x w) := by
          intro e he
          rw [Set.mem_toFinset] at he
          rcases H.inc_iff_exists_isLink.mp he with ⟨w, hlink⟩
          exact Finset.mem_biUnion.mpr ⟨w, Set.mem_toFinset.mpr
            ((Multigraph.toSimpleGraph_adj _).mpr ((H.adj_iff).mpr
              ⟨hH_loop.ne_of_isLink hlink, e, hlink.ends_eq⟩)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlink⟩⟩
        calc edeg H x
            = ({e | H.Inc e x}).toFinset.card := by
              rw [edeg_eq, ← Set.ncard_coe_finset, Set.coe_toFinset]
          _ ≤ _ := Finset.card_le_card hcov
          _ ≤ ∑ w ∈ (H.toSimpleGraph.neighborSet x).toFinset,
                (Finset.univ.filter fun e ↦ H.IsLink e x w).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ (H.toSimpleGraph.neighborSet x).toFinset, 1 := Finset.sum_le_sum fun w _ ↦ by
              rw [Finset.card_le_one]; intro e₁ h1 e₂ h2
              exact hH_simp x w e₁ e₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          _ = vdeg H x := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, vdeg_eq, ← Set.ncard_coe_finset,
                Set.coe_toFinset]
      have hdeg_ge2 : ∀ x : B, 2 ≤ vdeg H x := by
        intro x
        by_contra hlt
        have hne1 : ∃ y : B, H.toSimpleGraph.Adj x y := by
          have hex_other : ∃ z : B, z ≠ x := by
            by_contra hall; push Not at hall
            have : Subsingleton B := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
            have := Finite.card_le_one_iff_subsingleton.mpr this; omega
          obtain ⟨z, hzx⟩ := hex_other
          obtain ⟨w⟩ := hH_conn x z
          cases w with
          | nil => exact (hzx rfl).elim
          | @cons _ y _ hxy _ => exact ⟨y, hxy⟩
        obtain ⟨y, hxy⟩ := hne1
        have hdeg1 : vdeg H x = 1 := by
          have hpos : 1 ≤ vdeg H x := by
            rw [vdeg_eq]
            exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hxy (Set.toFinite _))
          omega
        have hex_z : ∃ z : B, z ≠ x ∧ z ≠ y := by
          by_contra hall; push Not at hall
          have hle : Nat.card B ≤ 2 := by
            rw [← Set.ncard_univ]
            calc (Set.univ : Set B).ncard
                ≤ ({x, y} : Set B).ncard := Set.ncard_le_ncard (fun z _ ↦ by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                  by_cases h : z = x
                  · exact Or.inl h
                  · exact Or.inr (hall z h)) (Set.toFinite _)
              _ = 2 := Set.ncard_pair hxy.ne
          omega
        obtain ⟨z, hzx, hzy⟩ := hex_z
        obtain ⟨p, hp⟩ := (hH_conn x z).exists_walk_notMem_support_of_not_isCutVertex (hH_cut y)
          hxy.ne hzy
        cases p with
        | nil => exact hzx rfl
        | @cons _ y' _ hxy' rest =>
          have hy'_ne : y' ≠ y := fun h ↦ hp (List.mem_cons_of_mem x (h ▸ rest.start_mem_support))
          have h2le : 2 ≤ vdeg H x := by
            rw [vdeg_eq]
            calc 2 = ({y, y'} : Set B).ncard := (Set.ncard_pair hy'_ne.symm).symm
              _ ≤ (H.toSimpleGraph.neighborSet x).ncard := Set.ncard_le_ncard (by
                intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                rcases hw with rfl | rfl
                · exact hxy
                · exact hxy') (Set.toFinite _)
          omega
      -- Since `H` is NOT a cactus block, some `x : B` has `vdeg H x ≥ 3`!
      have hex_x : ∃ x : B, 3 ≤ vdeg H x := by
        by_contra hall; push Not at hall
        apply hB_not; refine Or.inr (Or.inr ⟨hH_conn, hH_simp, fun x ↦ ?_⟩)
        change edeg H x = 2
        have h1 := hvdeg_eq_edeg x; have h2 := hdeg_ge2 x; have h3 := hall x; omega
      obtain ⟨x, hx3⟩ := hex_x
      -- Extract 3 distinct neighbors `a, b, c` of `x` in `H.toSimpleGraph`.
      have hne_a : (H.toSimpleGraph.neighborSet x).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [← vdeg_eq]; omega)
      obtain ⟨a, hxa⟩ := hne_a
      have hne_b : (H.toSimpleGraph.neighborSet x \ {a}).Nonempty := by
        have := Set.ncard_sdiff_singleton_add_one hxa (Set.toFinite _)
        rw [← vdeg_eq] at this; exact Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨b, hxb, hba⟩ := hne_b
      have hne_c : ((H.toSimpleGraph.neighborSet x \ {a}) \ {b}).Nonempty := by
        have h1 := Set.ncard_sdiff_singleton_add_one hxa (Set.toFinite _)
        have h2 := Set.ncard_sdiff_singleton_add_one
          (s := H.toSimpleGraph.neighborSet x \ {a}) (a := b) ⟨hxb, hba⟩ (Set.toFinite _)
        rw [← vdeg_eq] at h1; exact Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨c, ⟨hxc, hca⟩, hcb⟩ := hne_c
      rw [SimpleGraph.mem_neighborSet] at hxa hxb hxc
      -- Build a simple path `p` from `a` to `b` avoiding `x`, and `q₀` from `c` to `a` avoiding
      -- `x`.
      obtain ⟨pWalk, hp_nox⟩ :=
        (hH_conn a b).exists_walk_notMem_support_of_not_isCutVertex
          (hH_cut x) hxa.ne.symm hxb.ne.symm
      let p : H.toSimpleGraph.Path a b := pWalk.toPath
      have hp_nox' : x ∉ p.1.support :=
        fun hx ↦ hp_nox (Walk.support_toPath_subset_support pWalk hx)
      obtain ⟨q0Walk, hq0_nox⟩ :=
        (hH_conn c a).exists_walk_notMem_support_of_not_isCutVertex
          (hH_cut x) hxc.ne.symm hxa.ne.symm
      let q0 : H.toSimpleGraph.Path c a := q0Walk.toPath
      have hq0_nox' : x ∉ q0.1.support :=
        fun hx ↦ hq0_nox (Walk.support_toPath_subset_support q0Walk hx)
      -- Truncate `q0` at its first hit `y ∈ p.1.support`!
      obtain ⟨y, hyP, q, hq_nov, hq_sub⟩ :=
        exists_first_hit_path (P := {z : B | z ∈ p.1.support}) q0 p.1.start_mem_support
      have hq_nox : x ∉ q.1.support := fun hx ↦ hq0_nox' (hq_sub x hx)
      have hxy_ne : x ≠ y := fun h ↦ hp_nox' (h ▸ hyP)
      -- Helper: build a `thetaPathGraph` embedding from 3 internally vertex-disjoint paths in `H`
      -- between `x` and a pole `t ≠ x`, where at most ONE path has length `1`!
      have hbuild_from_H : ∀ {t : B} (hxt : x ≠ t)
          (P1 P2 P3 : H.toSimpleGraph.Path x t),
          1 ≤ P1.1.length → 2 ≤ P2.1.length → 2 ≤ P3.1.length →
          (∀ z ∈ P1.1.support, z ≠ x → z ≠ t → z ∉ P2.1.support ∧ z ∉ P3.1.support) →
          (∀ z ∈ P2.1.support, z ≠ x → z ≠ t → z ∉ P3.1.support) →
          ∃ (l₁ l₂ l₃ : ℕ), 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ 1 ≤ l₃ ∧
            ∃ φ : Multigraph.Hom (thetaPathGraph l₁ l₂ l₃).graph G.graph,
              Function.Injective φ.toVertex ∧ Function.Injective φ.toEdge := by
        intro t hxt P1 P2 P3 hL1 hL2 hL3 hd1 hd23
        let liftP : ∀ P : H.toSimpleGraph.Path x t, G.graph.toSimpleGraph.Path x.1 t.1 := fun P ↦
          ⟨P.1.map embB, by
            rw [Walk.isPath_def, Walk.support_map]
            exact P.2.support_nodup.map Subtype.val_injective⟩
        let G1 := liftP P1; let G2 := liftP P2; let G3 := liftP P3
        have hlenG1 : G1.1.length = P1.1.length := Walk.length_map embB P1.1
        have hlenG2 : G2.1.length = P2.1.length := Walk.length_map embB P2.1
        have hlenG3 : G3.1.length = P3.1.length := Walk.length_map embB P3.1
        obtain ⟨v1, e1, hv10, hv1e, hv1i, he1i, hv1g, hl1⟩ := path_to_arrays G1
        obtain ⟨v2, e2, hv20, hv2e, hv2i, he2i, hv2g, hl2⟩ := path_to_arrays G2
        obtain ⟨v3, e3, hv30, hv3e, hv3i, he3i, hv3g, hl3⟩ := path_to_arrays G3
        have hmemP : ∀ (P : H.toSimpleGraph.Path x t) (k : ℕ) (hk : k ≤ P.1.length),
            (liftP P).1.getVert k = (P.1.getVert k).1 := fun P k _ ↦ Walk.getVert_map embB P.1 k
        have hdisj_arr : ∀ (Pa Pb : H.toSimpleGraph.Path x t)
            (va : Fin ((liftP Pa).1.length + 1) → Fin G.n)
            (vb : Fin ((liftP Pb).1.length + 1) → Fin G.n),
            (∀ k, va k = (liftP Pa).1.getVert k.1) → (∀ k, vb k = (liftP Pb).1.getVert k.1) →
            (∀ z ∈ Pa.1.support, z ≠ x → z ≠ t → z ∉ Pb.1.support) →
            ∀ (i : Fin ((liftP Pa).1.length + 1)) (j : Fin ((liftP Pb).1.length + 1)),
              0 < i.1 → i.1 < (liftP Pa).1.length →
              0 < j.1 → j.1 < (liftP Pb).1.length → va i ≠ vb j := by
          intro Pa Pb va vb hva hvb hdisj i j hi0 hiL hj0 hjL heq
          have hla : (liftP Pa).1.length = Pa.1.length := Walk.length_map embB Pa.1
          have hlb : (liftP Pb).1.length = Pb.1.length := Walk.length_map embB Pb.1
          rw [hva, hvb, hmemP Pa i.1 (by omega), hmemP Pb j.1 (by omega)] at heq
          have heqB : Pa.1.getVert i.1 = Pb.1.getVert j.1 := Subtype.ext heq
          have hne_x : Pa.1.getVert i.1 ≠ x := fun h ↦ by
            have h0 : Pa.1.getVert 0 = x := Walk.getVert_zero Pa.1
            have h1 := Walk.getVert_eq_support_getElem Pa.1 (by omega : i.1 ≤ Pa.1.length)
            have h2 := Walk.getVert_eq_support_getElem Pa.1 (Nat.zero_le _)
            have := (List.Nodup.getElem_inj_iff Pa.2.support_nodup).mp
              (h1.symm.trans (h.trans (h0.symm.trans h2)))
            omega
          have hne_t : Pa.1.getVert i.1 ≠ t := fun h ↦ by
            have hL : Pa.1.getVert Pa.1.length = t := Walk.getVert_length Pa.1
            have h1 := Walk.getVert_eq_support_getElem Pa.1 (by omega : i.1 ≤ Pa.1.length)
            have h2 := Walk.getVert_eq_support_getElem Pa.1 le_rfl
            have := (List.Nodup.getElem_inj_iff Pa.2.support_nodup).mp
              (h1.symm.trans (h.trans (hL.symm.trans h2)))
            omega
          exact hdisj _ (Walk.getVert_mem_support Pa.1 i.1) hne_x hne_t
            (heqB ▸ Walk.getVert_mem_support Pb.1 j.1)
        have hne_edges : ∀ (Pa Pb : H.toSimpleGraph.Path x t)
            (va : Fin ((liftP Pa).1.length + 1) → Fin G.n) (ea : Fin (liftP Pa).1.length → Fin G.m)
            (vb : Fin ((liftP Pb).1.length + 1) → Fin G.n) (eb : Fin (liftP Pb).1.length → Fin G.m),
            2 ≤ Pb.1.length →
            va ⟨0, by omega⟩ = x.1 → va ⟨(liftP Pa).1.length, by omega⟩ = t.1 →
            vb ⟨0, by omega⟩ = x.1 → vb ⟨(liftP Pb).1.length, by omega⟩ = t.1 →
            Function.Injective va → Function.Injective vb →
            (∀ k, G.graph.IsLink (ea k) (va ⟨k.1, by omega⟩) (va ⟨k.1 + 1, by omega⟩)) →
            (∀ k, G.graph.IsLink (eb k) (vb ⟨k.1, by omega⟩) (vb ⟨k.1 + 1, by omega⟩)) →
            (∀ (i : Fin ((liftP Pa).1.length + 1)) (j : Fin ((liftP Pb).1.length + 1)),
              0 < i.1 → i.1 < (liftP Pa).1.length →
              0 < j.1 → j.1 < (liftP Pb).1.length → va i ≠ vb j) →
            ∀ (ka : Fin (liftP Pa).1.length) (kb : Fin (liftP Pb).1.length), ea ka ≠ eb kb := by
          intro Pa Pb va ea vb eb hPb2 hva0 hvae hvb0 hvbe hvai hvbi hla hlb hd ka kb heq
          have hlb_len : (liftP Pb).1.length = Pb.1.length := Walk.length_map embB Pb.1
          have hpair : s(va ⟨ka.1, by omega⟩, va ⟨ka.1 + 1, by omega⟩) =
              s(vb ⟨kb.1, by omega⟩, vb ⟨kb.1 + 1, by omega⟩) :=
            (hla ka).ends_eq.symm.trans ((congrArg G.graph.ends heq).trans (hlb kb).ends_eq)
          -- At least one endpoint of `eb kb` is an internal vertex `vb j` (`0 < j < len(Pb)`)!
          have hint_b : (0 < kb.1 ∧ kb.1 < (liftP Pb).1.length) ∨
              (0 < kb.1 + 1 ∧ kb.1 + 1 < (liftP Pb).1.length) := by
            have := kb.isLt; omega
          have hnot_eq_a : ∀ (j : Fin ((liftP Pb).1.length + 1)),
              0 < j.1 → j.1 < (liftP Pb).1.length →
              ∀ (i : Fin ((liftP Pa).1.length + 1)), va i ≠ vb j := by
            intro j hj0 hjL i heq'
            by_cases hi0 : i.1 = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi_eq, hva0] at heq'
              have h := congrArg Fin.val (hvbi (heq'.symm.trans hvb0.symm)); omega
            · by_cases hiL : i.1 = (liftP Pa).1.length
              · have hi_eq : i = ⟨(liftP Pa).1.length, by omega⟩ := Fin.ext hiL
                rw [hi_eq, hvae] at heq'
                have h := congrArg Fin.val (hvbi (heq'.symm.trans hvbe.symm))
                dsimp only at h; omega
              · exact hd i j (by omega) (by have := i.isLt; omega) hj0 hjL heq'
          rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hint_b with ⟨h0, hL⟩ | ⟨h0, hL⟩
            · exact hnot_eq_a ⟨kb.1, by omega⟩ h0 hL ⟨ka.1, by omega⟩ h1
            · exact hnot_eq_a ⟨kb.1 + 1, by omega⟩ h0 hL ⟨ka.1 + 1, by omega⟩ h2
          · rcases hint_b with ⟨h0, hL⟩ | ⟨h0, hL⟩
            · exact hnot_eq_a ⟨kb.1, by omega⟩ h0 hL ⟨ka.1 + 1, by omega⟩ h2
            · exact hnot_eq_a ⟨kb.1 + 1, by omega⟩ h0 hL ⟨ka.1, by omega⟩ h1
        have hd12' := hdisj_arr P1 P2 v1 v2 hv1g hv2g (fun z hz hx ht ↦ (hd1 z hz hx ht).1)
        have hd13' := hdisj_arr P1 P3 v1 v3 hv1g hv3g (fun z hz hx ht ↦ (hd1 z hz hx ht).2)
        have hd23' := hdisj_arr P2 P3 v2 v3 hv2g hv3g hd23
        refine ⟨G1.1.length, G2.1.length, G3.1.length, by omega, by omega, by omega,
          embed_thetaPathGraph_from_paths (fun h ↦ hxt (Subtype.ext h)) (by omega) (by omega)
            (by omega) v1 e1 v2 e2 v3 e3 hv10 hv1e hv20 hv2e hv30 hv3e hv1i hv2i hv3i
            hd12' hd13' hd23' hl1 hl2 hl3 he1i he2i he3i
            (hne_edges P1 P2 v1 e1 v2 e2 hL2 hv10 hv1e hv20 hv2e hv1i hv2i hl1 hl2 hd12')
            (hne_edges P1 P3 v1 e1 v3 e3 hL3 hv10 hv1e hv30 hv3e hv1i hv3i hl1 hl3 hd13')
            (hne_edges P2 P3 v2 e2 v3 e3 hL3 hv20 hv2e hv30 hv3e hv2i hv3i hl2 hl3 hd23')⟩
      -- Case split on whether `y = a`, `y = b`, or `y` is strictly internal to `p`!
      by_cases hya : y = a
      · subst hya
        have hq_len : 1 ≤ q.1.length := by
          cases hqe : q.1 with
          | nil => exact (hca rfl).elim
          | cons _ _ => simp
        have hp_len : 1 ≤ p.1.length := by
          cases hpe : p.1 with
          | nil => exact (hba rfl).elim
          | cons _ _ => simp
        let P1 : H.toSimpleGraph.Path x y :=
          ⟨Walk.cons hxa Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxa.ne])⟩
        let P2 : H.toSimpleGraph.Path x y := ⟨Walk.cons hxc q.1, Walk.IsPath.cons q.2 hq_nox⟩
        let P3 : H.toSimpleGraph.Path x y :=
          ⟨Walk.cons hxb p.1.reverse, Walk.IsPath.cons p.2.reverse (by
            rw [Walk.support_reverse, List.mem_reverse]; exact hp_nox')⟩
        exact hbuild_from_H hxa.ne P1 P2 P3
          (by change 1 ≤ (Walk.cons hxa Walk.nil).length; simp)
          (by change 2 ≤ (Walk.cons hxc q.1).length; rw [Walk.length_cons]; omega)
          (by change 2 ≤ (Walk.cons hxb p.1.reverse).length
              rw [Walk.length_cons, Walk.length_reverse]; omega)
          (fun z hz hzx hzy ↦ by
            change z ∈ (Walk.cons hxa Walk.nil).support at hz
            rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (hzx rfl).elim
            · exact (hzy rfl).elim)
          (fun z hz hzx hzy h3 ↦ by
            change z ∈ (Walk.cons hxc q.1).support at hz
            change z ∈ (Walk.cons hxb p.1.reverse).support at h3
            rw [Walk.support_cons, List.mem_cons] at hz
            rw [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at h3
            exact hq_nov z (hz.resolve_left hzx) hzy (h3.resolve_left hzx))
      · by_cases hyb : y = b
        · subst hyb
          have hq_len : 1 ≤ q.1.length := by
            cases hqe : q.1 with
            | nil => exact (hcb rfl).elim
            | cons _ _ => simp
          have hp_len : 1 ≤ p.1.length := by
            cases hpe : p.1 with
            | nil => exact (hba rfl).elim
            | cons _ _ => simp
          let P1 : H.toSimpleGraph.Path x y :=
            ⟨Walk.cons hxb Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxb.ne])⟩
          let P2 : H.toSimpleGraph.Path x y := ⟨Walk.cons hxc q.1, Walk.IsPath.cons q.2 hq_nox⟩
          let P3 : H.toSimpleGraph.Path x y := ⟨Walk.cons hxa p.1, Walk.IsPath.cons p.2 hp_nox'⟩
          exact hbuild_from_H hxb.ne P1 P2 P3
            (by change 1 ≤ (Walk.cons hxb Walk.nil).length; simp)
            (by change 2 ≤ (Walk.cons hxc q.1).length; rw [Walk.length_cons]; omega)
            (by change 2 ≤ (Walk.cons hxa p.1).length; rw [Walk.length_cons]; omega)
            (fun z hz hzx hzy ↦ by
              change z ∈ (Walk.cons hxb Walk.nil).support at hz
              rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact (hzx rfl).elim
              · exact (hzy rfl).elim)
            (fun z hz hzx hzy h3 ↦ by
              change z ∈ (Walk.cons hxc q.1).support at hz
              change z ∈ (Walk.cons hxa p.1).support at h3
              rw [Walk.support_cons, List.mem_cons] at hz
              rw [Walk.support_cons, List.mem_cons] at h3
              exact hq_nov z (hz.resolve_left hzx) hzy (h3.resolve_left hzx))
        · -- `y` is strictly internal to `p`: paths `x-c-q-y`, `x-a-(p.takeUntil y)`,
          -- `x-b-(p.dropUntil y).reverse`!
          let p1 := p.1.takeUntil y hyP
          let p2 := p.1.dropUntil y hyP
          have hp1_path : p1.IsPath := p.2.takeUntil hyP
          have hp2_path : p2.IsPath := p.2.dropUntil hyP
          have hp1_len : 1 ≤ p1.length := by
            cases h1 : p1 with
            | nil =>
              have h0 := Walk.getVert_zero p1; have hL := Walk.getVert_length p1
              rw [h1] at h0 hL; exact (hya (hL.symm.trans h0).symm).elim
            | cons _ _ => simp
          have hp2_len : 1 ≤ p2.length := by
            cases h2 : p2 with
            | nil =>
              have h0 := Walk.getVert_zero p2; have hL := Walk.getVert_length p2
              rw [h2] at h0 hL; exact (hyb (h0.symm.trans hL)).elim
            | cons _ _ => simp
          have hp1_nox : x ∉ p1.support :=
            fun hx ↦ hp_nox' (Walk.support_takeUntil_subset_support p.1 hyP hx)
          have hp2_nox : x ∉ p2.support :=
            fun hx ↦ hp_nox' (Walk.support_dropUntil_subset_support p.1 hyP hx)
          have hsplit : p.1.support = p1.support.dropLast ++ p2.support := by
            have hsup := congrArg Walk.support (Walk.take_spec p.1 hyP)
            rw [Walk.support_append] at hsup; rw [← hsup]
            have hne1 : p1.support ≠ [] := Walk.support_ne_nil p1
            have hlast1 : p1.support.getLast hne1 = y := Walk.getLast_support p1
            have hhead2 : p2.support = y :: p2.support.tail := by
              cases p2 with
              | nil => rfl
              | cons _ _ => rfl
            conv_lhs => rw [← List.dropLast_append_getLast hne1, hlast1, List.append_assoc,
              List.singleton_append, ← hhead2]
          let P1 : H.toSimpleGraph.Path x y := ⟨Walk.cons hxc q.1, Walk.IsPath.cons q.2 hq_nox⟩
          let P2 : H.toSimpleGraph.Path x y := ⟨Walk.cons hxa p1, Walk.IsPath.cons hp1_path hp1_nox⟩
          let P3 : H.toSimpleGraph.Path x y :=
            ⟨Walk.cons hxb p2.reverse, Walk.IsPath.cons hp2_path.reverse (by
              rw [Walk.support_reverse, List.mem_reverse]; exact hp2_nox)⟩
          exact hbuild_from_H hxy_ne P1 P2 P3
            (by change 1 ≤ (Walk.cons hxc q.1).length; rw [Walk.length_cons]; omega)
            (by change 2 ≤ (Walk.cons hxa p1).length; rw [Walk.length_cons]; omega)
            (by change 2 ≤ (Walk.cons hxb p2.reverse).length
                rw [Walk.length_cons, Walk.length_reverse]; omega)
            (fun z hz hzx hzy ↦ by
              change z ∈ (Walk.cons hxc q.1).support at hz
              rw [Walk.support_cons, List.mem_cons] at hz
              have hzq := hz.resolve_left hzx
              have hznP := hq_nov z hzq hzy
              refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
              · change z ∈ (Walk.cons hxa p1).support at h2
                rw [Walk.support_cons, List.mem_cons] at h2
                exact hznP (Walk.support_takeUntil_subset_support p.1 hyP (h2.resolve_left hzx))
              · change z ∈ (Walk.cons hxb p2.reverse).support at h3
                rw [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at h3
                exact hznP (Walk.support_dropUntil_subset_support p.1 hyP (h3.resolve_left hzx)))
            (fun z hz hzx hzy h3 ↦ by
              change z ∈ (Walk.cons hxa p1).support at hz
              change z ∈ (Walk.cons hxb p2.reverse).support at h3
              rw [Walk.support_cons, List.mem_cons] at hz
              rw [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at h3
              have h1 := hz.resolve_left hzx
              have h2 := h3.resolve_left hzx
              have hnd := p.2.support_nodup
              rw [hsplit, List.nodup_append] at hnd
              have hne1 : p1.support ≠ [] := Walk.support_ne_nil p1
              have hdl := List.dropLast_append_getLast hne1
              rw [Walk.getLast_support p1] at hdl
              rw [← hdl, List.mem_append, List.mem_singleton] at h1
              exact hnd.2.2 z (h1.resolve_right hzy) z h2 rfl)

/-- Every non-cactus multigraph contains one of `obs2Graph 0 .. obs2Graph 3` as a weak topological
minor. -/
theorem not_isCactus_implies_exists_weakTopMinor_obs2 {G : FinMultigraph} (hnC : ¬ IsCactus G) :
    ∃ i : Fin 4, WeakTopMinor (obs2Graph i) G := by
  obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, φ, hφv, hφe⟩ :=
    not_isCactus_implies_exists_thetaPathGraph_subgraph hnC
  obtain ⟨i, hwtp⟩ := exists_weakTopMinor_obs2_of_thetaPathGraph l₁ l₂ l₃ h₁ h₂ h₃
  exact ⟨i, hwtp.trans (WeakTopMinor.of_subgraph (isMultigraphSubgraph_iff.mpr ⟨φ, hφv, hφe⟩))⟩


end Theorem4

end Papers.arxiv_2112_07524
