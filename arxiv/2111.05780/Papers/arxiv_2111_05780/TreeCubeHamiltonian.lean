module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2111_05780.Defs

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate

/-!
# Cube of a Tree is Hamiltonian (Karaganis / Lesniak) and Bottleneck TSP Extension

This module proves the classic theorem of Sekanina (1960), Karaganis (1968), and Lesniak (1973)
cited in Sections 1.2 (`main.tex:139-141`) and 4.2 (`main.tex:475`) of Biniaz, Maheshwari, and
Smid (`arXiv:2111.05780`), together with the general $3\alpha$-approximation extension from
bottleneck spanning trees to bottleneck TSP tours:

* `exists_tree_cube_hamiltonian_order`: every finite tree `T` admits a Hamiltonian ordering
  `L : List V` with `T.dist ≤ 3` between consecutive vertices and `T.dist ≤ 1` between the last
  and first vertex.
* `graphPower`, `isHamiltonian_graphPower_three_of_isTree`, and
  `isHamiltonian_graphPower_three_of_connected`: for every finite connected graph `G` on at least
  `3` vertices, its cube `graphPower G 3` is Hamiltonian (`SimpleGraph.IsHamiltonian`).
* `BottleneckTour`, `exists_tour_of_isTree_le_three_mul`, `exists_isTree_of_tour_le`: Section 1.2
  reduction giving $3\alpha$-approximations for bottleneck TSP tours from $\alpha$-approximations
  for bottleneck spanning trees (in particular a 12-approximation for two disjoint TSP tours).
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Graph distance power and Hamiltonian ordering in the cube of a tree -/

/-- The `k`-th distance power `G^k` of a simple graph `G`: distinct vertices `u ≠ v` are adjacent
iff their extended graph distance in `G` is at most `k`. -/
def graphPower {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graphPower_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (graphPower G k).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ k :=
  Iff.rfl

private theorem dist_triangle_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have htri : G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
  rw [← (hG u w).coe_dist_eq_edist, ← (hG u v).coe_dist_eq_edist,
    ← (hG v w).coe_dist_eq_edist, ← Nat.cast_add] at htri
  exact_mod_cast htri

private theorem dist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v = 1 := by
  have hed : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h
  rw [← h.reachable.coe_dist_eq_edist] at hed
  exact_mod_cast hed

private theorem card_rootedSubtree_child_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v c : V) (hc : c ∈ childrenFinset hT r v) :
    (rootedSubtree hT r c).card < (rootedSubtree hT r v).card := by
  classical
  have hsub : rootedSubtree hT r c ⊆ (rootedSubtree hT r v).erase v := by
    intro u hu
    rw [Finset.mem_erase, rootedSubtree_eq_insert_biUnion_children hT r v]
    refine ⟨?_, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hu⟩)⟩
    rintro rfl
    rw [mem_rootedSubtree] at hu
    have hle := rootedDepth_le_of_mem_pathTo hT r hu
    rw [mem_childrenFinset] at hc
    have hd := rootedDepth_parent hT r hc.1
    rw [hc.2] at hd
    omega
  exact (Finset.card_le_card hsub).trans_lt
    (Finset.card_erase_lt_of_mem (self_mem_rootedSubtree hT r v))

private theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {L : List α} (h : L.IsChain R) : L.reverse.IsChain R := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      have hrev := ih h.2
      simp only [List.reverse_cons] at hrev ⊢
      rw [List.isChain_append]
      refine ⟨hrev, List.isChain_singleton a, ?_⟩
      intro x hx y hy
      rw [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      have hlast : (t'.reverse ++ [b]).getLast? = some b := by simp
      rw [hlast, Option.mem_some_iff] at hx
      subst hx
      exact hsym a b h.1

private theorem exists_subtree_cube_order {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∀ (v : V), ∃ L : List V,
      L ≠ [] ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ rootedSubtree hT r v) ∧
      (∀ hne : L ≠ [], L.head hne = v) ∧
      (∀ hne : L ≠ [], T.dist (L.getLast hne) v ≤ 1) ∧
      L.IsChain (fun a b => T.dist a b ≤ 3) := by
  classical
  suffices ∀ n (v : V), (rootedSubtree hT r v).card = n →
      ∃ L : List V,
        L ≠ [] ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ rootedSubtree hT r v) ∧
        (∀ hne : L ≠ [], L.head hne = v) ∧
        (∀ hne : L ≠ [], T.dist (L.getLast hne) v ≤ 1) ∧
        L.IsChain (fun a b => T.dist a b ≤ 3) from
    fun v => this (rootedSubtree hT r v).card v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn
    have hfold : ∀ (cs : List V), cs.Nodup → (∀ c ∈ cs, c ∈ childrenFinset hT r v) →
        ∃ L : List V,
          L ≠ [] ∧ L.Nodup ∧
          (∀ x, x ∈ L ↔ x = v ∨ ∃ c ∈ cs, x ∈ rootedSubtree hT r c) ∧
          (∀ hne : L ≠ [], L.head hne = v) ∧
          (∀ hne : L ≠ [], T.dist (L.getLast hne) v ≤ 1) ∧
          L.IsChain (fun a b => T.dist a b ≤ 3) := by
      intro cs
      induction cs using List.reverseRecOn with
      | nil =>
        intro _ _
        refine ⟨[v], List.cons_ne_nil _ _, List.nodup_singleton v, ?_, ?_, ?_,
          List.isChain_singleton v⟩
        · intro x; simp
        · intro _; rfl
        · intro _; simp
      | append_singleton ps c ihps =>
        intro hnd hmem
        have hps_nd : ps.Nodup := (List.nodup_append.mp hnd).1
        have hc_nmem : c ∉ ps := fun h =>
          (List.nodup_append.mp hnd).2.2 c h c List.mem_cons_self rfl
        have hps_ch : ∀ c' ∈ ps, c' ∈ childrenFinset hT r v :=
          fun c' hc' => hmem c' (List.mem_append_left _ hc')
        have hc_ch : c ∈ childrenFinset hT r v :=
          hmem c (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨L₁, hL₁_ne, hL₁_nd, hL₁_mem, hL₁_head, hL₁_last, hL₁_chain⟩ :=
          ihps hps_nd hps_ch
        have hlt : (rootedSubtree hT r c).card < n :=
          hn ▸ card_rootedSubtree_child_lt hT r v c hc_ch
        obtain ⟨L₂, hL₂_ne, hL₂_nd, hL₂_mem, hL₂_head, hL₂_last, hL₂_chain⟩ :=
          ih _ hlt c rfl
        let M : List V := L₂.reverse
        have hM_ne : M ≠ [] := by simpa [M] using hL₂_ne
        have hM_nd : M.Nodup := List.nodup_reverse.mpr hL₂_nd
        have hM_mem : ∀ x, x ∈ M ↔ x ∈ rootedSubtree hT r c := by
          intro x; simp [M, hL₂_mem]
        have hM_head : T.dist (M.head hM_ne) c ≤ 1 := by
          have : M.head hM_ne = L₂.getLast hL₂_ne := List.head_reverse hM_ne
          rw [this]
          exact hL₂_last hL₂_ne
        have hM_last : M.getLast hM_ne = c := by
          rw [List.getLast_reverse]
          exact hL₂_head hL₂_ne
        have hM_chain : M.IsChain (fun a b => T.dist a b ≤ 3) :=
          isChain_reverse_of_symm (fun a b h => by rwa [SimpleGraph.dist_comm]) hL₂_chain
        have hcv : T.Adj c v := by
          rw [mem_childrenFinset] at hc_ch
          exact hc_ch.2 ▸ hT.adj_parent r hc_ch.1
        have hcv_dist : T.dist v c = 1 := by
          rw [SimpleGraph.dist_comm]
          exact dist_eq_one_of_adj hcv
        have hdisj : ∀ a ∈ L₁, ∀ b ∈ M, a ≠ b := by
          intro a ha b hb hEq
          subst hEq
          rw [hL₁_mem] at ha
          rw [hM_mem] at hb
          rcases ha with rfl | ⟨c', hc'ps, hxc'⟩
          · rw [mem_rootedSubtree] at hb
            have hle := rootedDepth_le_of_mem_pathTo hT r hb
            rw [mem_childrenFinset] at hc_ch
            have hd := rootedDepth_parent hT r hc_ch.1
            rw [hc_ch.2] at hd
            omega
          · have hne : c' ≠ c := fun h => hc_nmem (h ▸ hc'ps)
            exact Finset.disjoint_left.mp
              (disjoint_rootedSubtree_children hT r v (hps_ch c' hc'ps) hc_ch hne) hxc' hb
        refine ⟨L₁ ++ M, List.append_ne_nil_of_left_ne_nil hL₁_ne M,
          List.nodup_append.mpr ⟨hL₁_nd, hM_nd, hdisj⟩, ?_, ?_, ?_, ?_⟩
        · intro x
          simp only [List.mem_append, hL₁_mem, hM_mem, List.mem_singleton]
          constructor
          · rintro ((rfl | ⟨c', hc', hxc'⟩) | hxc)
            · exact Or.inl rfl
            · exact Or.inr ⟨c', Or.inl hc', hxc'⟩
            · exact Or.inr ⟨c, Or.inr rfl, hxc⟩
          · rintro (rfl | ⟨c', hc' | rfl, hxc'⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨c', hc', hxc'⟩)
            · exact Or.inr hxc'
        · intro hne
          rw [List.head_append_of_ne_nil hL₁_ne]
          exact hL₁_head hL₁_ne
        · intro hne
          rw [List.getLast_append_of_ne_nil _ hM_ne, hM_last]
          exact (dist_eq_one_of_adj hcv).le
        · rw [List.isChain_append]
          refine ⟨hL₁_chain, hM_chain, ?_⟩
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast hL₁_ne, Option.mem_some_iff] at hx
          rw [List.head?_eq_some_head hM_ne, Option.mem_some_iff] at hy
          subst hx; subst hy
          have h1 := hL₁_last hL₁_ne
          have htri1 := dist_triangle_of_connected hT.connected (L₁.getLast hL₁_ne) v (M.head hM_ne)
          have htri2 := dist_triangle_of_connected hT.connected v c (M.head hM_ne)
          have hcm : T.dist c (M.head hM_ne) ≤ 1 := by rwa [SimpleGraph.dist_comm]
          omega
    obtain ⟨L, hne, hnd, hmem, hhead, hlast, hchain⟩ :=
      hfold (childrenFinset hT r v).toList (Finset.nodup_toList _) (fun c hc =>
        Finset.mem_toList.mp hc)
    refine ⟨L, hne, hnd, ?_, hhead, hlast, hchain⟩
    intro x
    rw [hmem, rootedSubtree_eq_insert_biUnion_children hT r v]
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_toList]

/-- **Karaganis–Lesniak–Sekanina Hamiltonian ordering for trees**: every finite tree `T` on a
nonempty vertex set admits a Hamiltonian vertex list `L` whose consecutive vertices lie at graph
distance at most `3` in `T`, and whose endpoints lie at graph distance at most `1` in `T`. -/
theorem exists_tree_cube_hamiltonian_order {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∃ L : List V,
      L ≠ [] ∧ L.Nodup ∧ (∀ x : V, x ∈ L) ∧
      L.IsChain (fun a b => T.dist a b ≤ 3) ∧
      ∀ hne : L ≠ [], T.dist (L.getLast hne) (L.head hne) ≤ 1 := by
  have := Fintype.ofFinite V
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨L, hne, hnd, hmem, hhead, hlast, hchain⟩ := exists_subtree_cube_order hT r r
  refine ⟨L, hne, hnd, fun x => (hmem x).mpr (by rw [rootedSubtree_root]; exact Finset.mem_univ x),
    hchain, fun hne' => ?_⟩
  rw [hhead hne']
  exact hlast hne'

/-- Build a walk in `G` from a chain `L : List V` with `L.IsChain G.Adj`. -/
private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain G.Adj →
      G.Walk (L.head hne) (L.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => SimpleGraph.Walk.nil
  | _ :: b :: t, _, h =>
    have h' := List.isChain_cons_cons.mp h
    SimpleGraph.Walk.cons h'.1 (walkOfChain (b :: t) (List.cons_ne_nil _ _) h'.2)

private theorem support_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hne : L ≠ []) (h : L.IsChain G.Adj),
      (walkOfChain L hne h).support = L
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | a :: b :: t, _, h => by
    change a :: (walkOfChain (b :: t) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp h).2).support = a :: b :: t
    rw [support_walkOfChain (b :: t) (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp h).2]

private theorem head_ne_getLast_of_nodup {α : Type*} :
    ∀ (L : List α) (hne : L ≠ []), L.Nodup → 2 ≤ L.length → L.head hne ≠ L.getLast hne
  | [], hne, _, _ => absurd rfl hne
  | [_], _, _, hlen => by simp at hlen
  | a :: b :: t, hne, hnd, _ => fun hEq => by
    have hmem : (a :: b :: t).getLast hne ∈ b :: t := by
      simp only [List.getLast_cons (List.cons_ne_nil b t)]
      exact List.getLast_mem _
    simp only [List.head_cons] at hEq
    exact (List.nodup_cons.mp hnd).1 (hEq ▸ hmem)

/-- **Karaganis (1968) / Lesniak (1973) for trees**: for every finite tree `T` on at least `3`
vertices, its cube `graphPower T 3` is Hamiltonian (`SimpleGraph.IsHamiltonian`). -/
theorem isHamiltonian_graphPower_three_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    (graphPower T 3).IsHamiltonian := by
  obtain ⟨L, hne, hnd, hcov, hchain, hclose⟩ := exists_tree_cube_hamiltonian_order hT
  have hLlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : L.toFinset = Finset.univ := by ext x; simp [hcov]
    rw [this, Finset.card_univ]
  have hAdj_of_dist : ∀ {a b : V}, a ≠ b → T.dist a b ≤ 3 → (graphPower T 3).Adj a b := by
    intro a b hab hd
    rw [graphPower_adj]
    refine ⟨hab, ?_⟩
    rw [← (hT.connected a b).coe_dist_eq_edist]
    exact_mod_cast hd
  have hchain_adj : L.IsChain (graphPower T 3).Adj := by
    have hgen : ∀ (M : List V), M.Nodup → M.IsChain (fun a b => T.dist a b ≤ 3) →
        M.IsChain (graphPower T 3).Adj := by
      intro M
      induction M with
      | nil => intro _ _; exact List.isChain_nil
      | cons a t ih =>
        cases t with
        | nil => intro _ _; exact List.isChain_singleton a
        | cons b t' =>
          intro hnd' hc'
          rw [List.isChain_cons_cons] at hc' ⊢
          have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd').1 (h ▸ List.mem_cons_self)
          exact ⟨hAdj_of_dist hab hc'.1, ih (List.nodup_cons.mp hnd').2 hc'.2⟩
    exact hgen L hnd hchain
  let p := walkOfChain L hne hchain_adj
  have hp_supp : p.support = L := support_walkOfChain L hne hchain_adj
  have hp_ham : p.IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
    exact ⟨SimpleGraph.Walk.IsPath.mk' (by rw [hp_supp]; exact hnd),
      fun w => by rw [hp_supp]; exact hcov w⟩
  have hne_end : L.head hne ≠ L.getLast hne :=
    head_ne_getLast_of_nodup L hne hnd (by omega)
  have hclose_adj : (graphPower T 3).Adj (L.head hne) (L.getLast hne) := by
    apply hAdj_of_dist hne_end
    rw [SimpleGraph.dist_comm]
    exact (hclose hne).trans (by omega)
  have hplen_ne_one : p.length ≠ 1 := by
    have hsupp_len := p.length_support
    rw [hp_supp, hLlen] at hsupp_len
    omega
  exact hp_ham.isHamiltonian_of_adj hclose_adj hplen_ne_one

/-- **Karaganis (1968) / Lesniak (1973)**: the cube `graphPower G 3` of every finite connected
graph `G` on at least `3` vertices is Hamiltonian. -/
theorem isHamiltonian_graphPower_three_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    (graphPower G 3).IsHamiltonian := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hle : graphPower T 3 ≤ graphPower G 3 := by
    intro u v huv
    rw [graphPower_adj] at huv ⊢
    refine ⟨huv.1, le_trans ?_ huv.2⟩
    exact SimpleGraph.edist_anti hTG
  have hTHam := isHamiltonian_graphPower_three_of_isTree hT hcard
  intro hne1
  obtain ⟨v, c, hc⟩ := hTHam hne1
  refine ⟨v, c.transfer (graphPower G 3)
    (fun e he => SimpleGraph.edgeSet_mono hle (c.edges_subset_edgeSet he)), ?_⟩
  exact (SimpleGraph.Walk.isHamiltonianCycle_transfer _).mpr hc

/-! ### Section 1.2 Extension to Bottleneck TSP Tours (`main.tex:139-141`) -/

/-- A traveling salesperson tour on a finite vertex set `V`: a duplicate-free cyclic ordering
visiting every vertex of `V` exactly once. -/
@[ext]
structure BottleneckTour (V : Type*) where
  /-- Cyclic ordering of all vertices of `V`. -/
  order : List V
  /-- Every vertex appears at most once. -/
  nodup : order.Nodup
  /-- Every vertex of `V` appears in the tour. -/
  mem_order : ∀ v : V, v ∈ order

/-- The bottleneck of a TSP tour in a pseudometric space: the largest distance between consecutive
vertices in the cyclic order (`0` if fewer than `2` vertices). -/
noncomputable def BottleneckTour.bottleneck {V : Type*} [PseudoMetricSpace V]
    (tour : BottleneckTour V) : ℝ :=
  (((List.zipWith nndist tour.order (tour.order.rotate 1)).foldr max 0 : NNReal) : ℝ)

theorem BottleneckTour.bottleneck_nonneg {V : Type*} [PseudoMetricSpace V]
    (tour : BottleneckTour V) : 0 ≤ tour.bottleneck :=
  NNReal.coe_nonneg _

private theorem foldr_max_le_iff {α : Type*} [LinearOrder α] (l : List α) (b c : α) :
    l.foldr max b ≤ c ↔ b ≤ c ∧ ∀ x ∈ l, x ≤ c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem BottleneckTour.bottleneck_le_iff {V : Type*} [PseudoMetricSpace V]
    (tour : BottleneckTour V) {B : ℝ} (hB : 0 ≤ B) :
    tour.bottleneck ≤ B ↔
      ∀ i (hi : i < tour.order.length),
        dist tour.order[i] (tour.order[(i + 1) % tour.order.length]'(Nat.mod_lt _ (by omega))) ≤
          B := by
  lift B to NNReal using hB
  rw [BottleneckTour.bottleneck, NNReal.coe_le_coe, foldr_max_le_iff]
  simp only [zero_le, true_and]
  constructor
  · intro h i hi
    have hmem : nndist tour.order[i]
        (tour.order[(i + 1) % tour.order.length]'(Nat.mod_lt _ (by omega))) ∈
        List.zipWith nndist tour.order (tour.order.rotate 1) := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi], by simp [List.getElem_rotate]⟩
    exact_mod_cast h _ hmem
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < tour.order.length := by simpa using hi
    have hle : nndist tour.order[i]
        (tour.order[(i + 1) % tour.order.length]'(Nat.mod_lt _ (by omega))) ≤ B := by
      exact_mod_cast h i hi'
    simpa [List.getElem_zipWith, List.getElem_rotate] using hle

/-- **Section 1.2 (Tree-to-Tour `3×` bound)**: Every spanning tree `T` on a finite pseudometric
space yields a TSP tour whose bottleneck is at most `3 * bottleneck T`. -/
theorem exists_tour_of_isTree_le_three_mul {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ tour : BottleneckTour V, tour.bottleneck ≤ 3 * bottleneck T := by
  obtain ⟨L, hne, hnd, hcov, hchain, hclose⟩ := exists_tree_cube_hamiltonian_order hT
  refine ⟨⟨L, hnd, hcov⟩, ?_⟩
  rw [BottleneckTour.bottleneck_le_iff _ (mul_nonneg (by norm_num) (bottleneck_nonneg T))]
  intro i hi
  dsimp only at hi ⊢
  by_cases hlast : i + 1 < L.length
  · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    have hd : T.dist L[i] L[i + 1] ≤ 3 :=
      (List.isChain_iff_getElem.mp hchain) i hlast
    have := dist_le_mul_bottleneck_of_dist_le hT.connected hd
    norm_num at this ⊢
    exact this
  · have hi_eq : i + 1 = L.length := by omega
    have hmod : (i + 1) % L.length = 0 := by rw [hi_eq, Nat.mod_self]
    simp only [hmod]
    have hhead : L[0]'(by omega) = L.head hne := (List.head_eq_getElem hne).symm
    have hgetLast : L[i] = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      congr 1; omega
    rw [hhead, hgetLast]
    have hd : T.dist (L.getLast hne) (L.head hne) ≤ 3 := (hclose hne).trans (by omega)
    have := dist_le_mul_bottleneck_of_dist_le hT.connected hd
    norm_num at this ⊢
    exact this

private theorem idxOf_head_eq_zero {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (hne : L ≠ []), L.idxOf (L.head hne) = 0
  | [], hne => absurd rfl hne
  | a :: _, _ => by simp

/-- **Section 1.2 (Tour-to-Tree lower bound)**: Deleting one edge from any TSP tour on a nonempty
finite pseudometric space yields a spanning tree (Hamiltonian path) whose bottleneck is at most
the tour's bottleneck. -/
theorem exists_isTree_of_tour_le {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (tour : BottleneckTour V) :
    ∃ T : SimpleGraph V, T.IsTree ∧ bottleneck T ≤ tour.bottleneck := by
  classical
  have hne : tour.order ≠ [] := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have := tour.mem_order v
    rw [h] at this
    simp at this
  let idx : V → ℕ := fun v => tour.order.idxOf v
  have hidx_lt : ∀ v : V, idx v < tour.order.length :=
    fun v => List.idxOf_lt_length_iff.mpr (tour.mem_order v)
  have hget_idx : ∀ v : V, tour.order[idx v]'(hidx_lt v) = v :=
    fun v => List.getElem_idxOf (hidx_lt v)
  let r : V := tour.order.head hne
  let p : V → V := fun v =>
    if h : idx v = 0 then r else tour.order[idx v - 1]'(by have := hidx_lt v; omega)
  have hr_idx : idx r = 0 := idxOf_head_eq_zero tour.order hne
  have hp_r : p r = r := by simp [p, hr_idx]
  have hidx_ne_zero : ∀ v : V, v ≠ r → idx v ≠ 0 := by
    intro v hvr hz
    have hgv := hget_idx v
    have hhead := List.head_eq_getElem hne
    have hEq : tour.order[0]'(by have := hidx_lt v; omega) = v := by
      convert hgv using 2; exact hz.symm
    exact hvr (hEq.symm.trans hhead.symm)
  have hp_lt : ∀ v, v ≠ r → idx (p v) < idx v := by
    intro v hvr
    have h0 := hidx_ne_zero v hvr
    simp only [p, h0, ↓reduceDIte]
    have hlt : idx v - 1 < tour.order.length := by have := hidx_lt v; omega
    have hpos : idx (tour.order[idx v - 1]'hlt) = idx v - 1 :=
      List.Nodup.idxOf_getElem tour.nodup (idx v - 1) hlt
    omega
  refine ⟨SimpleGraph.parentGraph p, isTree_parentGraph_of_rank_lt r p idx hp_r hp_lt, ?_⟩
  rw [bottleneck_le_iff tour.bottleneck_nonneg]
  intro u v huv
  rw [SimpleGraph.parentGraph_adj] at huv
  have hstep : ∀ a : V, a ≠ r → dist (p a) a ≤ tour.bottleneck := by
    intro a har
    have h0 := hidx_ne_zero a har
    have hlt1 : idx a - 1 < tour.order.length := by have := hidx_lt a; omega
    have hlt2 : idx a - 1 + 1 < tour.order.length := by have := hidx_lt a; omega
    have hpa : p a = tour.order[idx a - 1]'hlt1 := by simp [p, h0]
    have hle := (BottleneckTour.bottleneck_le_iff tour tour.bottleneck_nonneg).mp le_rfl
      (idx a - 1) hlt1
    have ha_eq : tour.order[(idx a - 1 + 1) % tour.order.length]'(Nat.mod_lt _ (by omega)) = a := by
      have hmod : (idx a - 1 + 1) % tour.order.length = idx a := by
        rw [Nat.mod_eq_of_lt hlt2]; omega
      convert hget_idx a using 2
    rw [hpa]
    rwa [ha_eq] at hle
  rcases huv.2 with rfl | rfl
  · have hu : u ≠ r := fun h => huv.1 (by rw [h, hp_r])
    rw [dist_comm]
    exact hstep u hu
  · have hv : v ≠ r := fun h => huv.1 (by rw [h, hp_r])
    exact hstep v hv

end Papers.arxiv_2111_05780
