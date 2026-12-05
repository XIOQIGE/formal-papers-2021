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

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2103_05931.DomainCycleRank

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Papers.arxiv_2103_05931.PlanarTriangulation

/-!
# Clean Tree Piece Decomposition of a Generic Polygonal Domain (`≤ 20 h + 1` Pieces)

This module constructs, for every generic polygonal domain `P` with `h = P.numHoles` holes, a
partition `DomainPieceDecomp P hgen` of `P.ActiveTrap hgen` into `m ≤ 20 h + 1` pairwise disjoint
clean tree subregions (`P.IsCleanTreeSubregion hgen`) such that:
1. Each piece has at most `4` boundary vertical portals in `P.trapGraph hgen`.
2. The quotient adjacency graph `quotGraph` on `Fin m` is a contraction minor of `P.trapGraph hgen`
   and hence Wagner-planar (`quotGraph.IsWagnerPlanar`), as is every induced subgraph
   `quotGraph.induce W`.
3. Any point in the intersection of two non-adjacent piece regions lies on a boundary portal of a
   common `quotGraph`-neighbor, and any point shared with a piece `r` lies on one of the `≤ 4`
   boundary portals of `r`.

The construction picks a spanning tree `T ≤ G = P.trapGraph hgen`, collects the `h` non-tree chord
endpoints `U_ends` (`|U_ends| ≤ 2 h`), forms the minimal spanning subtree `T_span` of `U_ends` and
its branch closure `K = U_ends ∪ {v ∈ T_span | deg_{T_span}(v) ≥ 3}` (`|K| ≤ 4 h`), and takes the
pieces to be `{k}` (`k ∈ K`) together with the connected components of `T \ K`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

open SimpleGraph

/-! ### 1. Tree-Path and Subtree Helpers -/

section TreeHelpers

/-- Lift a walk in `G` whose support lies inside `S` to a walk in `G.induce S`. -/
private noncomputable def liftWalkInduce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    (G.induce S).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact .nil
  | @cons a b c hab q ih =>
    have hb : b ∈ S := hp b (by simp [SimpleGraph.Walk.support_cons])
    exact .cons (show (G.induce S).Adj ⟨a, _⟩ ⟨b, hb⟩ from hab)
      (ih fun w hw ↦ hp w (by simp [SimpleGraph.Walk.support_cons, hw]))

/-- Unique path between `u` and `v` in a tree `T`. -/
private noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    { p : T.Walk u v // p.IsPath } :=
  ⟨((SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u v).exists.choose,
   ((SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u v).exists.choose_spec⟩

private lemma treePath_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = (treePath hT u v).1 := by
  have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u v
  exact huniq.unique hp (treePath hT u v).2

/-- If `w` is an internal vertex of a simple path `p : T.Walk a b` (`w ≠ a`, `w ≠ b`), then `w`
has two distinct neighbors on `p.support`. -/
private lemma exists_two_nbrs_on_path {V : Type*} {T : SimpleGraph V}
    {a b w : V} {p : T.Walk a b} (hp : p.IsPath) (hw : w ∈ p.support)
    (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ x₁ ∈ p.support ∧ x₂ ∈ p.support ∧ T.Adj w x₁ ∧ T.Adj w x₂ := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact (hwa hw).elim
  | @cons u v c huv q ih =>
    have hnd : (u :: q.support).Nodup := hp.support_nodup
    have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hnd).1
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.of_cons hp
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact (hwa rfl).elim
    · by_cases hwv : w = v
      · subst hwv
        cases q with
        | nil => exact (hwb rfl).elim
        | @cons _ z _ hvz q' =>
          refine ⟨u, z, fun huz ↦ hu_not_q (by rw [huz]; simp [SimpleGraph.Walk.support_cons]),
            by simp [SimpleGraph.Walk.support_cons],
            by simp [SimpleGraph.Walk.support_cons], huv.symm, hvz⟩
      · obtain ⟨x₁, x₂, hne, h1, h2, ha1, ha2⟩ := ih hq_path hwq hwv hwb
        exact ⟨x₁, x₂, hne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, ha1, ha2⟩

/-- In a walk `q : T.Walk a b` whose start `a ∈ S` and end `b ∉ S`, there is a step `w → x` along
`q` with `w ∈ S` and `x ∉ S`. -/
private lemma exists_exit_step_of_walk {V : Type*} {T : SimpleGraph V} {S : Set V}
    {a b : V} (q : T.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ w x : V, w ∈ q.support ∧ x ∈ q.support ∧ w ∈ S ∧ x ∉ S ∧ T.Adj w x := by
  induction q with
  | nil => exact (hb ha).elim
  | @cons u v c huv q' ih =>
    by_cases hv : v ∈ S
    · obtain ⟨w, x, hw, hx, hwS, hxS, hadj⟩ := ih hv hb
      exact ⟨w, x, List.mem_cons_of_mem _ hw, List.mem_cons_of_mem _ hx, hwS, hxS, hadj⟩
    · exact ⟨u, v, SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), ha, hv, huv⟩

/-- Every finite tree `T` with a nonempty terminal set `U` admits a closure `K` (`U ⊆ K`,
`|K| ≤ 2 * |U|`) such that every connected component `B` of `T \ K` has at most `2` boundary
edges in `T` (all going to `K`). -/
private lemma tree_branch_closure {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (U : Finset V) (hU : U.Nonempty) :
    ∃ K : Finset V, U ⊆ K ∧ K.card ≤ 2 * U.card ∧
      ∀ (B : Set V), (T.induce B).Connected →
        (∀ u ∈ B, u ∉ K) →
        (∀ u ∈ B, ∀ v, T.Adj u v → v ∈ B ∨ v ∈ K) →
        ({p : V × V | p.1 ∈ B ∧ p.2 ∉ B ∧ T.Adj p.1 p.2}).ncard ≤ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r, hrU⟩ := hU
  let T_spanV : Finset V := Finset.univ.filter fun v ↦
    ∃ y ∈ U, v ∈ (treePath hT r y).1.support
  have hU_sub : U ⊆ T_spanV := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, SimpleGraph.Walk.end_mem_support _⟩
  have hpath_sub : ∀ x ∈ T_spanV, ∀ y ∈ T_spanV, ∀ w ∈ (treePath hT x y).1.support,
      w ∈ T_spanV := by
    intro x hx y hy w hw
    obtain ⟨a, haU, hxa⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b, hbU, hyb⟩ := (Finset.mem_filter.mp hy).2
    let p1 := (treePath hT r a).1.takeUntil x hxa
    let p2 := (treePath hT r b).1.takeUntil y hyb
    let q := (p1.reverse.append p2).toPath
    have hq_eq : q.1 = (treePath hT x y).1 := treePath_unique hT q.2
    have hw_in : w ∈ (p1.reverse.append p2).support :=
      SimpleGraph.Walk.support_toPath_subset_support _ (hq_eq.symm ▸ hw)
    rw [SimpleGraph.Walk.support_append] at hw_in
    rcases List.mem_append.mp hw_in with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, a, haU, SimpleGraph.Walk.support_takeUntil_subset_support _ hxa h1⟩
    · have h2' : w ∈ p2.support := List.mem_of_mem_tail h2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, b, hbU, SimpleGraph.Walk.support_takeUntil_subset_support _ hyb h2'⟩
  let T_span : SimpleGraph (T_spanV : Set V) := T.induce (T_spanV : Set V)
  have hT_span_tree : T_span.IsTree := by
    have hconn : T_span.Connected := by
      have hrS : r ∈ (T_spanV : Set V) := hU_sub hrU
      let _ : Nonempty (T_spanV : Set V) := ⟨⟨r, hrS⟩⟩
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have hsub : ∀ w ∈ (treePath hT a.1 b.1).1.support, w ∈ (T_spanV : Set V) :=
        fun w hw ↦ hpath_sub a.1 a.2 b.1 b.2 w hw
      exact ⟨liftWalkInduce (treePath hT a.1 b.1).1 hsub⟩
    refine ⟨hconn, fun u c hc ↦ ?_⟩
    exact hT.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := T) (T_spanV : Set V)).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := T) (T_spanV : Set V)).injective)
  have hdeg_ge_two : ∀ x : (T_spanV : Set V), x.1 ∉ U → 2 ≤ T_span.degree x := by
    intro x hxU
    obtain ⟨y, hyU, hxy⟩ := (Finset.mem_filter.mp x.2).2
    have hxr : x.1 ≠ r := fun h ↦ hxU (h ▸ hrU)
    have hxy_ne : x.1 ≠ y := fun h ↦ hxU (h ▸ hyU)
    obtain ⟨a₁, a₂, hne, ha1, ha2, hadj1, hadj2⟩ :=
      exists_two_nbrs_on_path (treePath hT r y).2 hxy hxr hxy_ne
    have h1S : a₁ ∈ (T_spanV : Set V) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyU, ha1⟩
    have h2S : a₂ ∈ (T_spanV : Set V) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyU, ha2⟩
    have hpair_sub : ({⟨a₁, h1S⟩, ⟨a₂, h2S⟩} : Finset (T_spanV : Set V)) ⊆
        T_span.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj1
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj2
    have hpair_ne : (⟨a₁, h1S⟩ : (T_spanV : Set V)) ≠ ⟨a₂, h2S⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    calc 2 = ({⟨a₁, h1S⟩, ⟨a₂, h2S⟩} : Finset (T_spanV : Set V)).card :=
          (Finset.card_pair hpair_ne).symm
      _ ≤ (T_span.neighborFinset x).card := Finset.card_le_card hpair_sub
      _ = T_span.degree x := rfl
  let branchSub : Finset (T_spanV : Set V) :=
    Finset.univ.filter fun x ↦ 3 ≤ T_span.degree x ∧ x.1 ∉ U
  have hbranch_card : branchSub.card ≤ U.card := by
    by_cases hcard1 : Fintype.card (T_spanV : Set V) ≤ 1
    · have hemp : branchSub = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h3 := (Finset.mem_filter.mp hx).2.1
        have hle : T_span.degree x ≤ Fintype.card (T_spanV : Set V) :=
          Finset.card_le_univ _
        omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hdeg_pos : ∀ x : (T_spanV : Set V), 1 ≤ T_span.degree x := by
        intro x
        have h2 : 1 < Fintype.card (T_spanV : Set V) := by omega
        obtain ⟨y, hxy⟩ := Fintype.exists_ne_of_one_lt_card h2 x
        obtain ⟨w⟩ := hT_span_tree.1 x y
        cases w with
        | nil => exact (hxy rfl).elim
        | @cons _ z _ hxz _ =>
          have hmem : z ∈ T_span.neighborFinset x :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hxz
          exact Finset.one_le_card.mpr ⟨z, hmem⟩
      have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges T_span
      have htree_e := hT_span_tree.card_edgeFinset
      have hsum_int : ∑ x : (T_spanV : Set V), ((T_span.degree x : ℤ) - 2) = -2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcast : (∑ x : (T_spanV : Set V), (T_span.degree x : ℤ)) =
            2 * (T_span.edgeFinset.card : ℤ) := by
          exact_mod_cast hhand
        rw [hcast]; omega
      let Usub : Finset (T_spanV : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ U
      have hUsub_le : Usub.card ≤ U.card := by
        calc Usub.card = (Usub.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ U.card := Finset.card_le_card fun v hv ↦ by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
              exact (Finset.mem_filter.mp hx).2
      have hdisj : Disjoint Usub branchSub := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
      have hsum_ge : (branchSub.card : ℤ) - (Usub.card : ℤ) ≤
          ∑ x : (T_spanV : Set V), ((T_span.degree x : ℤ) - 2) := by
        have hterm : ∀ x : (T_spanV : Set V),
            (if x ∈ branchSub then (1 : ℤ) else if x ∈ Usub then -1 else 0) ≤
              (T_span.degree x : ℤ) - 2 := by
          intro x
          split_ifs with hb hu
          · have := (Finset.mem_filter.mp hb).2.1; omega
          · have := hdeg_pos x; omega
          · have hxU : x.1 ∉ U := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have := hdeg_ge_two x hxU; omega
        have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
        have hsplit : (∑ x : (T_spanV : Set V),
            (if x ∈ branchSub then (1 : ℤ) else if x ∈ Usub then -1 else 0)) =
            (branchSub.card : ℤ) - (Usub.card : ℤ) := by
          have h1 : ∀ x : (T_spanV : Set V),
              (if x ∈ branchSub then (1 : ℤ) else if x ∈ Usub then -1 else 0) =
              (if x ∈ branchSub then (1 : ℤ) else 0) - (if x ∈ Usub then (1 : ℤ) else 0) := by
            intro x
            by_cases hb : x ∈ branchSub
            · have hu : x ∉ Usub := Finset.disjoint_right.mp hdisj hb
              simp [hb, hu]
            · by_cases hu : x ∈ Usub <;> simp [hb, hu]
          simp only [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
        linarith
      omega
  let K : Finset V := U ∪ branchSub.image Subtype.val
  have hK_sub : K ⊆ T_spanV := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact hU_sub h1
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2; exact x.2
  refine ⟨K, Finset.subset_union_left, ?_, ?_⟩
  · calc K.card ≤ U.card + (branchSub.image Subtype.val).card := Finset.card_union_le _ _
      _ ≤ U.card + branchSub.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 * U.card := by omega
  · intro B hB_conn hB_disj hB_bdry
    let E : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ∈ B ∧ p.2 ∉ B ∧ T.Adj p.1 p.2
    have hE_ncard : ({p : V × V | p.1 ∈ B ∧ p.2 ∉ B ∧ T.Adj p.1 p.2}).ncard = E.card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext p; simp [E]
    rw [hE_ncard]
    by_contra hgt
    have h3 : 3 ≤ E.card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (show 2 < E.card by omega)
    have hp_spec : ∀ p ∈ E, p.1 ∈ B ∧ p.2 ∈ K ∧ T.Adj p.1 p.2 := fun p hp ↦ by
      have hm := (Finset.mem_filter.mp hp).2
      refine ⟨hm.1, ?_, hm.2.2⟩
      rcases hB_bdry p.1 hm.1 p.2 hm.2.2 with hB | hK
      · exact (hm.2.1 hB).elim
      · exact hK
    have hspec1 := hp_spec p₁ hp₁
    have hspec2 := hp_spec p₂ hp₂
    have hspec3 := hp_spec p₃ hp₃
    -- Distinct boundary edges leaving a connected component of `T \ K` go to distinct `k ∈ K`.
    have h_k_ne : ∀ a b : V × V, a ∈ E → b ∈ E → a ≠ b → a.2 ≠ b.2 := by
      intro a b ha hb hab hkeq
      have ha' := hp_spec a ha; have hb' := hp_spec b hb
      have hu_ne : a.1 ≠ b.1 := fun hu ↦ hab (Prod.ext hu hkeq)
      obtain ⟨wB⟩ := hB_conn ⟨a.1, ha'.1⟩ ⟨b.1, hb'.1⟩
      let qB := wB.toPath
      let qT : T.Walk a.1 b.1 := qB.1.map (SimpleGraph.Embedding.induce (G := T) B).toHom
      have hqT_path : qT.IsPath := qB.2.map (SimpleGraph.Embedding.induce (G := T) B).injective
      have hqT_inB : ∀ v ∈ qT.support, v ∈ B := by
        intro v hv
        change v ∈ (qB.1.map (SimpleGraph.Embedding.induce (G := T) B).toHom).support at hv
        rw [SimpleGraph.Walk.support_map] at hv
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
        exact x.2
      have hk_not_q : a.2 ∉ qT.support := fun hm ↦ hB_disj a.2 (hqT_inB _ hm) ha'.2.1
      let cyc : T.Walk a.2 a.2 :=
        SimpleGraph.Walk.cons ha'.2.2.symm (qT.concat (hkeq ▸ hb'.2.2))
      have hcyc : cyc.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def]
          have h1 : (qT.concat (hkeq ▸ hb'.2.2)).edges = qT.edges ++ [s(b.1, a.2)] := by
            rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]
          have hq_nd : qT.edges.Nodup := hqT_path.isTrail.edges_nodup
          have hnot_e1 : s(a.2, a.1) ∉ (qT.concat (hkeq ▸ hb'.2.2)).edges := by
            rw [h1, List.mem_append, List.mem_singleton]
            rintro (he | he)
            · exact hk_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges qT he)
            · rcases Sym2.eq_iff.mp he with ⟨_, h'⟩ | ⟨_, h'⟩
              · exact T.ne_of_adj ha'.2.2.symm h'.symm
              · exact hu_ne h'
          have hnot_e2 : s(b.1, a.2) ∉ qT.edges := fun he ↦
            hk_not_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges qT he)
          dsimp only [cyc]
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
          refine ⟨hnot_e1, ?_⟩
          rw [h1, List.nodup_append]
          refine ⟨hq_nd, List.nodup_singleton _, fun e he e' he' hEq ↦ ?_⟩
          rw [List.mem_singleton.mp he'] at hEq
          exact hnot_e2 (hEq ▸ he)
        · simp [cyc]
        · have hq_nd : qT.support.Nodup := hqT_path.support_nodup
          simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons,
            SimpleGraph.Walk.support_concat]
          rw [List.nodup_append]
          refine ⟨hq_nd, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton.mp hy] at hxy
          exact hk_not_q (hxy ▸ hx)
      exact hT.isAcyclic cyc hcyc
    have hk12 : p₁.2 ≠ p₂.2 := h_k_ne p₁ p₂ hp₁ hp₂ h12
    have hk13 : p₁.2 ≠ p₃.2 := h_k_ne p₁ p₃ hp₁ hp₃ h13
    have hk23 : p₂.2 ≠ p₃.2 := h_k_ne p₂ p₃ hp₂ hp₃ h23
    -- Construct the unique `T`-paths `p₁₂ : p₁.2 → p₂.2` and `p₁₃ : p₁.2 → p₃.2` via `B`.
    have hpath_via_B : ∀ (a b : V × V) (ha : a ∈ E) (hb : b ∈ E), a ≠ b →
        ∃ q : T.Walk a.1 b.1, q.IsPath ∧ (∀ v ∈ q.support, v ∈ B) ∧
          (treePath hT a.2 b.2).1 =
            SimpleGraph.Walk.cons (hp_spec a ha).2.2.symm
              (q.concat (hp_spec b hb).2.2) := by
      intro a b ha hb hab
      have ha' := hp_spec a ha; have hb' := hp_spec b hb
      have hkab : a.2 ≠ b.2 := h_k_ne a b ha hb hab
      obtain ⟨wB⟩ := hB_conn ⟨a.1, ha'.1⟩ ⟨b.1, hb'.1⟩
      let qB := wB.toPath
      let qT : T.Walk a.1 b.1 := qB.1.map (SimpleGraph.Embedding.induce (G := T) B).toHom
      have hqT_path : qT.IsPath := qB.2.map (SimpleGraph.Embedding.induce (G := T) B).injective
      have hqT_inB : ∀ v ∈ qT.support, v ∈ B := fun v hv ↦ by
        change v ∈ (qB.1.map (SimpleGraph.Embedding.induce (G := T) B).toHom).support at hv
        rw [SimpleGraph.Walk.support_map] at hv
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
        exact x.2
      let P_ab : T.Walk a.2 b.2 :=
        SimpleGraph.Walk.cons ha'.2.2.symm (qT.concat hb'.2.2)
      have hP_path : P_ab.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp only [P_ab, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
          List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
        refine ⟨⟨fun hm ↦ hB_disj a.2 (hqT_inB _ hm) ha'.2.1, hkab⟩, ?_⟩
        rw [List.nodup_append]
        refine ⟨hqT_path.support_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton.mp hy] at hxy
        exact hB_disj b.2 (hqT_inB _ (hxy ▸ hx)) hb'.2.1
      exact ⟨qT, hqT_path, hqT_inB, (treePath_unique hT hP_path).symm⟩
    obtain ⟨q12, _, hq12_B, hP12⟩ := hpath_via_B p₁ p₂ hp₁ hp₂ h12
    obtain ⟨q13, _, hq13_B, hP13⟩ := hpath_via_B p₁ p₃ hp₁ hp₃ h13
    let P12 := (treePath hT p₁.2 p₂.2).1
    let P13 := (treePath hT p₁.2 p₃.2).1
    have hP12_sub : ∀ v ∈ P12.support, v ∈ T_spanV :=
      hpath_sub p₁.2 (hK_sub hspec1.2.1) p₂.2 (hK_sub hspec2.2.1)
    have hP13_sub : ∀ v ∈ P13.support, v ∈ T_spanV :=
      hpath_sub p₁.2 (hK_sub hspec1.2.1) p₃.2 (hK_sub hspec3.2.1)
    have hu1_in13 : p₁.1 ∈ P13.support := by
      change p₁.1 ∈ (treePath hT p₁.2 p₃.2).1.support
      rw [hP13, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (SimpleGraph.Walk.start_mem_support _))
    have hk2_not13 : p₂.2 ∉ P13.support := by
      change p₂.2 ∉ (treePath hT p₁.2 p₃.2).1.support
      rw [hP13, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      exact ⟨hk12.symm, fun hm ↦ hB_disj p₂.2 (hq13_B _ hm) hspec2.2.1, hk23⟩
    -- Take the exit step `w → x₂` of `q12.concat hspec2.2.2` out of `P13.support`!
    obtain ⟨w, x₂, hw_q, hx2_q, hw13, hx2_not13, hwx2⟩ :=
      exists_exit_step_of_walk (S := {v | v ∈ P13.support}) (q12.concat hspec2.2.2)
        hu1_in13 hk2_not13
    have hw_inB : w ∈ B := by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw_q
      rcases hw_q with hq | rfl
      · exact hq12_B w hq
      · exact (hk2_not13 hw13).elim
    have hw_ne1 : w ≠ p₁.2 := fun h ↦ hB_disj w hw_inB (h ▸ hspec1.2.1)
    have hw_ne3 : w ≠ p₃.2 := fun h ↦ hB_disj w hw_inB (h ▸ hspec3.2.1)
    obtain ⟨x₁, x₃, hx13_ne, hx1_13, hx3_13, hwx1, hwx3⟩ :=
      exists_two_nbrs_on_path (treePath hT p₁.2 p₃.2).2 hw13 hw_ne1 hw_ne3
    have hx2_12 : x₂ ∈ P12.support := by
      change x₂ ∈ (treePath hT p₁.2 p₂.2).1.support
      rw [hP12, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ hx2_q
    have hw_S : w ∈ (T_spanV : Set V) := hP13_sub w hw13
    have hx1_S : x₁ ∈ (T_spanV : Set V) := hP13_sub x₁ hx1_13
    have hx2_S : x₂ ∈ (T_spanV : Set V) := hP12_sub x₂ hx2_12
    have hx3_S : x₃ ∈ (T_spanV : Set V) := hP13_sub x₃ hx3_13
    have hx2_ne1 : x₂ ≠ x₁ := fun h ↦ hx2_not13 (h ▸ hx1_13)
    have hx2_ne3 : x₂ ≠ x₃ := fun h ↦ hx2_not13 (h ▸ hx3_13)
    let S3 : Finset (T_spanV : Set V) := {⟨x₁, hx1_S⟩, ⟨x₂, hx2_S⟩, ⟨x₃, hx3_S⟩}
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ hx2_ne3 (congrArg Subtype.val h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hx2_ne1 (congrArg Subtype.val h).symm,
          fun h ↦ hx13_ne (congrArg Subtype.val h)⟩
    have hS3_sub : S3 ⊆ T_span.neighborFinset ⟨w, hw_S⟩ := by
      intro z hz
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx1
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx2
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx3
    have hdeg3 : 3 ≤ T_span.degree ⟨w, hw_S⟩ := by
      calc 3 = S3.card := hS3_card.symm
        _ ≤ (T_span.neighborFinset ⟨w, hw_S⟩).card := Finset.card_le_card hS3_sub
        _ = T_span.degree ⟨w, hw_S⟩ := rfl
    have hwK : w ∈ K := by
      by_cases hwU : w ∈ U
      · exact Finset.mem_union_left _ hwU
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨w, hw_S⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg3, hwU⟩, rfl⟩)
    exact hB_disj w hw_inB hwK

end TreeHelpers

/-! ### 2. `DomainPieceDecomp` Structure and Existence Theorem -/

section PieceDecomp

/-- Clean tree piece decomposition of a generic polygonal domain `P` into `m ≤ 20 h + 1`
disjoint clean tree subregions with Wagner-planar quotient graph and `≤ 4` boundary portals per
piece. -/
structure DomainPieceDecomp (P : PolygonalDomain) (hgen : P.HasGenericVertices) where
  /-- Number of clean tree pieces in the decomposition. -/
  numPieces : ℕ
  numPieces_pos : 1 ≤ numPieces
  numPieces_le : numPieces ≤ 20 * P.numHoles + 1
  /-- Active trapezoid set belonging to each piece. -/
  piece : Fin numPieces → Set (P.ActiveTrap hgen)
  piece_clean : ∀ α, P.IsCleanTreeSubregion hgen (piece α)
  piece_disjoint : Pairwise fun α β ↦ Disjoint (piece α) (piece β)
  piece_cover : ⋃ α, piece α = Set.univ
  /-- Quotient adjacency graph on the pieces. -/
  quotGraph : SimpleGraph (Fin numPieces)
  quotGraph_adj_iff : ∀ α β, quotGraph.Adj α β ↔
    α ≠ β ∧ ∃ u ∈ piece α, ∃ v ∈ piece β, (P.trapGraph hgen).Adj u v
  quotGraph_wagnerPlanar : quotGraph.IsWagnerPlanar
  /-- Boundary portals incident to each piece. -/
  boundaryPortals : Fin numPieces → Finset (P.ActiveTrap hgen × P.ActiveTrap hgen)
  mem_boundaryPortals_iff : ∀ α uv, uv ∈ boundaryPortals α ↔
    P.trapRightAdj hgen uv.1 uv.2 ∧
      ((uv.1 ∈ piece α ∧ uv.2 ∉ piece α) ∨ (uv.2 ∈ piece α ∧ uv.1 ∉ piece α))
  card_boundaryPortals_le : ∀ α, (boundaryPortals α).card ≤ 4

/-- Closed geometric region `P.subRegion hgen (D.piece α)` of piece `α`. -/
noncomputable def DomainPieceDecomp.region {P : PolygonalDomain} {hgen : P.HasGenericVertices}
    (D : DomainPieceDecomp P hgen) (α : Fin D.numPieces) : Set ℂ :=
  P.subRegion hgen (D.piece α)

theorem DomainPieceDecomp.region_eq {P : PolygonalDomain} {hgen : P.HasGenericVertices}
    (D : DomainPieceDecomp P hgen) (α : Fin D.numPieces) :
    D.region α = P.subRegion hgen (D.piece α) := by rfl

/-- Every active trapezoid belongs to a unique piece of `D`. -/
theorem DomainPieceDecomp.existsUnique_piece {P : PolygonalDomain} {hgen : P.HasGenericVertices}
    (D : DomainPieceDecomp P hgen) (τ : P.ActiveTrap hgen) :
    ∃! α : Fin D.numPieces, τ ∈ D.piece α := by
  have hm : τ ∈ ⋃ α, D.piece α := D.piece_cover.symm ▸ Set.mem_univ τ
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hm
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (D.piece_disjoint hne) hβ hα

/-- Any induced subgraph of `D.quotGraph` is Wagner-planar. -/
theorem DomainPieceDecomp.quotGraph_induce_wagnerPlanar {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} (D : DomainPieceDecomp P hgen) (W : Set (Fin D.numPieces)) :
    (D.quotGraph.induce W).IsWagnerPlanar := by
  have hmin : IsMinor (D.quotGraph.induce W) D.quotGraph :=
    IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h
  exact ⟨fun h5 ↦ D.quotGraph_wagnerPlanar.1 (h5.trans hmin),
    fun h33 ↦ D.quotGraph_wagnerPlanar.2 (h33.trans hmin)⟩

/-- Helper: if `u ∈ D.piece r`, `v ∉ D.piece r`, `(P.trapGraph hgen).Adj u v`, and
`z ∈ P.closedTrap u ∩ P.closedTrap v`, then `z` lies on some boundary portal of `r`. -/
private lemma mem_boundaryPortals_of_adj {P : PolygonalDomain} {hgen : P.HasGenericVertices}
    (D : DomainPieceDecomp P hgen) {r : Fin D.numPieces} {u v : P.ActiveTrap hgen}
    (hu : u ∈ D.piece r) (hv : v ∉ D.piece r) (hadj : (P.trapGraph hgen).Adj u v)
    {z : ℂ} (hzu : z ∈ P.closedTrap hgen u) (hzv : z ∈ P.closedTrap hgen v) :
    ∃ uv ∈ D.boundaryPortals r, z ∈ P.closedPortal hgen uv.1 uv.2 := by
  rcases (P.trapGraph_adj_iff hgen u v).mp hadj with hrl | hlr
  · refine ⟨(u, v), (D.mem_boundaryPortals_iff r (u, v)).mpr ⟨hrl, Or.inl ⟨hu, hv⟩⟩, ?_⟩
    rw [P.closedPortal_eq_inter_closedTrap hgen hrl]
    exact ⟨hzu, hzv⟩
  · refine ⟨(v, u), (D.mem_boundaryPortals_iff r (v, u)).mpr ⟨hlr, Or.inr ⟨hu, hv⟩⟩, ?_⟩
    rw [P.closedPortal_eq_inter_closedTrap hgen hlr]
    exact ⟨hzv, hzu⟩

/-- Any point in `D.region r ∩ D.region β` (`r ≠ β`) lies on one of the `≤ 4` boundary portals of
piece `r`. -/
theorem DomainPieceDecomp.inter_region_subset_portals {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} (D : DomainPieceDecomp P hgen)
    {r β : Fin D.numPieces} (hne : r ≠ β) {z : ℂ}
    (hzr : z ∈ D.region r) (hzβ : z ∈ D.region β) :
    ∃ uv ∈ D.boundaryPortals r, z ∈ P.closedPortal hgen uv.1 uv.2 := by
  obtain ⟨u, hu, hzu⟩ := (P.mem_subRegion_iff hgen _ z).mp hzr
  obtain ⟨v, hv, hzv⟩ := (P.mem_subRegion_iff hgen _ z).mp hzβ
  have hv_not : v ∉ D.piece r := Set.disjoint_right.mp (D.piece_disjoint hne) hv
  rcases P.starTraps_diam_le_two hgen hzu hzv with rfl | hadj | ⟨σ, hzσ, h1, h2⟩
  · exact (hv_not hu).elim
  · exact mem_boundaryPortals_of_adj D hu hv_not hadj hzu hzv
  · by_cases hσ : σ ∈ D.piece r
    · exact mem_boundaryPortals_of_adj D hσ hv_not h2 hzσ hzv
    · exact mem_boundaryPortals_of_adj D hu hσ h1 hzu hzσ

/-- Any point in `D.region α ∩ D.region β` for distinct non-adjacent pieces `α, β` lies on a
boundary portal of some common `D.quotGraph`-neighbor `γ` of `α` and `β`. -/
theorem DomainPieceDecomp.inter_nonadj_subset_common_nbr_portals {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} (D : DomainPieceDecomp P hgen)
    {α β : Fin D.numPieces} (hne : α ≠ β) (hnadj : ¬ D.quotGraph.Adj α β) {z : ℂ}
    (hzα : z ∈ D.region α) (hzβ : z ∈ D.region β) :
    ∃ γ : Fin D.numPieces, D.quotGraph.Adj α γ ∧ D.quotGraph.Adj γ β ∧
      ∃ uv ∈ D.boundaryPortals γ, z ∈ P.closedPortal hgen uv.1 uv.2 := by
  obtain ⟨u, hu, hzu⟩ := (P.mem_subRegion_iff hgen _ z).mp hzα
  obtain ⟨v, hv, hzv⟩ := (P.mem_subRegion_iff hgen _ z).mp hzβ
  have hv_not : v ∉ D.piece α := Set.disjoint_right.mp (D.piece_disjoint hne) hv
  rcases P.starTraps_diam_le_two hgen hzu hzv with rfl | hadj | ⟨σ, hzσ, h1, h2⟩
  · exact (hv_not hu).elim
  · exact (hnadj ((D.quotGraph_adj_iff α β).mpr ⟨hne, u, hu, v, hv, hadj⟩)).elim
  · obtain ⟨γ, hγ, -⟩ := D.existsUnique_piece σ
    have hγα : α ≠ γ := by
      rintro rfl
      exact hnadj ((D.quotGraph_adj_iff α β).mpr ⟨hne, σ, hγ, v, hv, h2⟩)
    have hγβ : γ ≠ β := by
      rintro rfl
      exact hnadj ((D.quotGraph_adj_iff α γ).mpr ⟨hne, u, hu, σ, hγ, h1⟩)
    have hadj_αγ : D.quotGraph.Adj α γ :=
      (D.quotGraph_adj_iff α γ).mpr ⟨hγα, u, hu, σ, hγ, h1⟩
    have hadj_γβ : D.quotGraph.Adj γ β :=
      (D.quotGraph_adj_iff γ β).mpr ⟨hγβ, σ, hγ, v, hv, h2⟩
    have hu_not : u ∉ D.piece γ := Set.disjoint_left.mp (D.piece_disjoint hγα) hu
    exact ⟨γ, hadj_αγ, hadj_γβ, mem_boundaryPortals_of_adj D hγ hu_not h1.symm hzσ hzu⟩

/-- Quotient contraction graph `quotGraph` on a partition of `V` into connected subsets of `G` is
a minor of `G`, hence Wagner-planar whenever `G` is topologically planar. -/
private lemma quotGraph_wagnerPlanar_of_partition {V : Type*} {G : SimpleGraph V}
    (hG_top : G.IsTopologicallyPlanar) {m : ℕ} (piece : Fin m → Set V)
    (hconn : ∀ α, (G.induce (piece α)).Connected)
    (hdisj : Pairwise fun α β ↦ Disjoint (piece α) (piece β))
    (Q : SimpleGraph (Fin m))
    (hQ_adj : ∀ α β, Q.Adj α β ↔ α ≠ β ∧ ∃ u ∈ piece α, ∃ v ∈ piece β, G.Adj u v) :
    Q.IsWagnerPlanar := by
  have hGW : G.IsWagnerPlanar := isWagnerPlanar_of_isTopologicallyPlanar hG_top
  have hmin : IsMinor Q G := by
    refine ⟨piece, (isMinorModel_iff _ _ _).mpr ⟨?_, hconn, hdisj, ?_⟩⟩
    · intro α
      obtain ⟨x⟩ := (hconn α).nonempty
      exact ⟨x.1, x.2⟩
    · intro α β hadj
      obtain ⟨_, u, hu, v, hv, huv⟩ := (hQ_adj α β).mp hadj
      exact ⟨u, hu, v, hv, huv⟩
  exact ⟨fun h5 ↦ hGW.1 (h5.trans hmin), fun h33 ↦ hGW.2 (h33.trans hmin)⟩

/-- Helper: boundary right-adjacent portal count of a subset `A` is bounded by the count of
ordered boundary pairs `(u, v)` (`u ∈ A`, `v ∉ A`, `G.Adj u v`). -/
private lemma card_boundaryPortals_le_ordered {P : PolygonalDomain} {hgen : P.HasGenericVertices}
    [Fintype (P.ActiveTrap hgen)] (A : Set (P.ActiveTrap hgen)) : by
    classical
    exact
      (Finset.univ.filter fun uv : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
        P.trapRightAdj hgen uv.1 uv.2 ∧
          ((uv.1 ∈ A ∧ uv.2 ∉ A) ∨ (uv.2 ∈ A ∧ uv.1 ∉ A))).card ≤
      (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
        p.1 ∈ A ∧ p.2 ∉ A ∧ (P.trapGraph hgen).Adj p.1 p.2).card := by
  classical
  let f : P.ActiveTrap hgen × P.ActiveTrap hgen → P.ActiveTrap hgen × P.ActiveTrap hgen :=
    fun uv ↦ if uv.1 ∈ A then uv else (uv.2, uv.1)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro uv huv
    obtain ⟨hrl, hside⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp huv)).2
    have hadj : (P.trapGraph hgen).Adj uv.1 uv.2 :=
      (P.trapGraph_adj_iff hgen uv.1 uv.2).mpr (Or.inl hrl)
    rcases hside with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hf : f uv = uv := by dsimp only [f]; simp only [eq_true h1, ↓reduceIte]
        rw [hf]; exact ⟨h1, h2, hadj⟩⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hf : f uv = (uv.2, uv.1) := by dsimp only [f]; simp only [eq_false h1, ↓reduceIte]
        rw [hf]; exact ⟨h2, h1, hadj.symm⟩⟩)
  · intro a ha b hb hfab
    obtain ⟨ha_r, ha_s⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    obtain ⟨hb_r, hb_s⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have ha_sl := ((P.trapRightAdj_iff hgen a.1 a.2).mp ha_r).1
    have hb_sl := ((P.trapRightAdj_iff hgen b.1 b.2).mp hb_r).1
    rcases ha_s with ⟨ha1, _⟩ | ⟨ha2, ha1⟩ <;> rcases hb_s with ⟨hb1, _⟩ | ⟨hb2, hb1⟩
    · simpa [f, ha1, hb1] using hfab
    · simp only [f, ha1, hb1, ↓reduceIte] at hfab
      have h1 : a.1 = b.2 := congrArg Prod.fst hfab
      have h2 : a.2 = b.1 := congrArg Prod.snd hfab
      rw [h1, h2] at ha_sl; omega
    · simp only [f, ha1, hb1, ↓reduceIte] at hfab
      have h1 : a.2 = b.1 := congrArg Prod.fst hfab
      have h2 : a.1 = b.2 := congrArg Prod.snd hfab
      rw [← h1, ← h2] at hb_sl; omega
    · simp only [f, ha1, hb1, ↓reduceIte, Prod.mk.injEq] at hfab
      exact Prod.ext hfab.2 hfab.1

/-- **Existence of a `≤ 20 h + 1` Clean Tree Piece Decomposition** for every generic polygonal
domain `P` with `h = P.numHoles` holes. -/
theorem PolygonalDomain.exists_pieceDecomp (P : PolygonalDomain) (hgen : P.HasGenericVertices) :
    Nonempty (DomainPieceDecomp P hgen) := by
  classical
  let _ : Fintype (P.ActiveTrap hgen) := Fintype.ofFinite _
  let G := P.trapGraph hgen
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨T, hT_le, hT_tree⟩ := (P.isConnected_trapGraph hgen).exists_isTree_le
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  have hcyc : G.edgeFinset.card + 1 = Fintype.card (P.ActiveTrap hgen) + P.numHoles :=
    P.cycleRank_trapGraph hgen
  have hT_card : T.edgeFinset.card + 1 = Fintype.card (P.ActiveTrap hgen) :=
    hT_tree.card_edgeFinset
  have hT_sub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hT_le (SimpleGraph.mem_edgeFinset.mp he))
  let chords : Finset (Sym2 (P.ActiveTrap hgen)) := G.edgeFinset \ T.edgeFinset
  have hchords_card : chords.card = P.numHoles := by
    have hs := Finset.card_sdiff_add_card_eq_card hT_sub
    dsimp only [chords]; omega
  -- Case 1: `P.numHoles = 0` → `G = T` is already a tree; single clean piece `Set.univ`.
  by_cases hh0 : P.numHoles = 0
  · have hchords_empty : chords = ∅ := Finset.card_eq_zero.mp (hchords_card.trans hh0)
    have hG_eq_T : ∀ u v, G.Adj u v → T.Adj u v := by
      intro u v huv
      have hm : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      by_contra hnot
      have hm_ch : s(u, v) ∈ chords :=
        Finset.mem_sdiff.mpr ⟨hm, fun ht ↦ hnot (SimpleGraph.mem_edgeFinset.mp ht)⟩
      rw [hchords_empty] at hm_ch
      exact Finset.notMem_empty _ hm_ch
    have hclean_univ : P.IsCleanTreeSubregion hgen Set.univ := by
      have hiso : (T.induce Set.univ) ≃g T :=
        { toEquiv := Equiv.Set.univ _, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      exact P.isCleanTreeSubregion_of_tree_avoiding_chord_endpoints hgen hT_tree hT_le
        (hiso.connected_iff.mpr hT_tree.1) fun u _ v huv ↦ hG_eq_T u v huv
    let Q : SimpleGraph (Fin 1) := ⊥
    have hQ_adj : ∀ α β : Fin 1, Q.Adj α β ↔
        α ≠ β ∧ ∃ u ∈ (Set.univ : Set (P.ActiveTrap hgen)),
          ∃ v ∈ (Set.univ : Set (P.ActiveTrap hgen)), G.Adj u v := by
      intro α β
      have hEq : α = β := Subsingleton.elim α β
      simp [Q, hEq]
    refine ⟨{
      numPieces := 1
      numPieces_pos := le_rfl
      numPieces_le := by omega
      piece := fun _ ↦ Set.univ
      piece_clean := fun _ ↦ hclean_univ
      piece_disjoint := fun α β hne ↦ (hne (Subsingleton.elim α β)).elim
      piece_cover := by ext τ; simp
      quotGraph := Q
      quotGraph_adj_iff := hQ_adj
      quotGraph_wagnerPlanar := quotGraph_wagnerPlanar_of_partition
        (P.isTopologicallyPlanar_trapGraph hgen) (fun _ ↦ Set.univ)
        (fun _ ↦ hclean_univ.isTree.1) (fun α β hne ↦ (hne (Subsingleton.elim α β)).elim)
        Q hQ_adj
      boundaryPortals := fun _ ↦ ∅
      mem_boundaryPortals_iff := fun _ _ ↦ by simp
      card_boundaryPortals_le := fun _ ↦ by simp
    }⟩
  -- Case 2: `1 ≤ P.numHoles` → build branch closure `K` of chord endpoints `U_ends`.
  · have hchords_ne : chords.Nonempty := Finset.card_pos.mp (by omega)
    let U_ends : Finset (P.ActiveTrap hgen) :=
      Finset.univ.filter fun v ↦ ∃ e ∈ chords, v ∈ e
    have hU_ne : U_ends.Nonempty := by
      obtain ⟨e, he⟩ := hchords_ne
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(u, v), he, by simp⟩⟩
    have hU_card : U_ends.card ≤ 2 * P.numHoles := by
      have hsub : U_ends ⊆ chords.biUnion fun e ↦
          Finset.univ.filter fun v : P.ActiveTrap hgen ↦ v ∈ e := by
        intro v hv
        obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩⟩
      have h2 : ∀ e ∈ chords,
          (Finset.univ.filter fun v : P.ActiveTrap hgen ↦ v ∈ e).card ≤ 2 := by
        intro e _
        induction e using Sym2.ind with
        | _ u v =>
          have hsub2 : (Finset.univ.filter fun w : P.ActiveTrap hgen ↦ w ∈ s(u, v)) ⊆ {u, v} := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            exact hw
          exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
      calc U_ends.card ≤ (chords.biUnion fun e ↦
            Finset.univ.filter fun v : P.ActiveTrap hgen ↦ v ∈ e).card := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ chords, (Finset.univ.filter fun v : P.ActiveTrap hgen ↦ v ∈ e).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ chords, 2 := Finset.sum_le_sum h2
        _ = 2 * P.numHoles := by rw [Finset.sum_const, smul_eq_mul, hchords_card, mul_comm]
    obtain ⟨K, hU_sub_K, hK_card_le, hK_bdry⟩ := tree_branch_closure hT_tree U_ends hU_ne
    have hK_le_4h : K.card ≤ 4 * P.numHoles := by omega
    have hK_ne : K.Nonempty := hU_ne.mono hU_sub_K
    -- Connected components of `T_rem = T.induce Kᶜ`.
    let Kc : Set (P.ActiveTrap hgen) := (K : Set (P.ActiveTrap hgen))ᶜ
    let T_rem : SimpleGraph Kc := T.induce Kc
    let comps := T_rem.ConnectedComponent
    have _ : Finite comps :=
      Finite.of_surjective T_rem.connectedComponentMk fun C ↦ C.exists_rep
    let _ : Fintype comps := Fintype.ofFinite _
    let compSet (C : comps) : Set (P.ActiveTrap hgen) := Subtype.val '' C.supp
    -- Each component `C` has at least one `T`-edge to `K`, bounding `Fintype.card comps ≤ 4 |K|`.
    have hcomp_edge_to_K : ∀ C : comps,
        ∃ k ∈ K, ∃ u ∈ compSet C, T.Adj k u := by
      intro C
      obtain ⟨x, hxC⟩ := C.nonempty_supp
      obtain ⟨k₀, hk₀⟩ := hK_ne
      obtain ⟨w⟩ := hT_tree.1 k₀ x.1
      have hx_in : x.1 ∈ compSet C := ⟨x, hxC, rfl⟩
      have hk0_not : k₀ ∉ compSet C := by
        rintro ⟨y, _, hy⟩; exact y.2 (hy ▸ hk₀)
      obtain ⟨u', k', _, _, hu'C, hk'_notC, hu'k'⟩ :=
        exists_exit_step_of_walk (S := compSet C) w.reverse hx_in hk0_not
      have hk'K : k' ∈ K := by
        by_contra hk'_notK
        obtain ⟨y, hyC, rfl⟩ := hu'C
        have hadj_rem : T_rem.Adj y ⟨k', hk'_notK⟩ := hu'k'
        have hmem_C : (⟨k', hk'_notK⟩ : Kc) ∈ C.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hyC ⊢
          rw [← hyC]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_rem.reachable).symm
        exact hk'_notC ⟨⟨k', hk'_notK⟩, hmem_C, rfl⟩
      exact ⟨k', hk'K, u', hu'C, hu'k'.symm⟩
    have hcomps_card : Fintype.card comps ≤ 4 * K.card := by
      let adjPairs : Finset (P.ActiveTrap hgen × P.ActiveTrap hgen) :=
        Finset.univ.filter fun p ↦ p.1 ∈ K ∧ G.Adj p.1 p.2
      have hcard_adj : adjPairs.card ≤ 4 * K.card := by
        have hbij : adjPairs = K.biUnion fun k ↦
            (G.neighborFinset k).image fun u ↦ (k, u) := by
          ext ⟨k, u⟩
          simp only [adjPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
          constructor
          · rintro ⟨hk, hadj⟩; exact ⟨k, hk, u, hadj, rfl, rfl⟩
          · rintro ⟨_, hk, _, hadj, rfl, rfl⟩; exact ⟨hk, hadj⟩
        have hdeg4 : ∀ k ∈ K, ((G.neighborFinset k).image fun u ↦ (k, u)).card ≤ 4 := by
          intro k _
          have hnc := P.ncard_neighbors_trapGraph_le_four hgen k
          have heq : (G.neighborFinset k).card = (G.neighborSet k).ncard := by
            rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
          exact Finset.card_image_le.trans (heq.symm ▸ hnc)
        calc adjPairs.card
            ≤ ∑ k ∈ K, ((G.neighborFinset k).image fun u ↦ (k, u)).card := by
                rw [hbij]; exact Finset.card_biUnion_le
          _ ≤ ∑ _k ∈ K, 4 := Finset.sum_le_sum hdeg4
          _ = 4 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      let f : comps → P.ActiveTrap hgen × P.ActiveTrap hgen := fun C ↦
        ((hcomp_edge_to_K C).choose, (hcomp_edge_to_K C).choose_spec.2.choose)
      have hf_mem : ∀ C : comps, f C ∈ adjPairs := fun C ↦ by
        have h1 := (hcomp_edge_to_K C).choose_spec.1
        have h2 := (hcomp_edge_to_K C).choose_spec.2.choose_spec.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hT_le h2⟩
      have hf_inj : Function.Injective f := by
        intro C₁ C₂ hEq
        have hu1 := (hcomp_edge_to_K C₁).choose_spec.2.choose_spec.1
        have hu2 := (hcomp_edge_to_K C₂).choose_spec.2.choose_spec.1
        have h2 : (f C₁).2 = (f C₂).2 := congrArg Prod.snd hEq
        obtain ⟨x₁, hx₁, hfx1⟩ := hu1
        obtain ⟨x₂, hx₂, hfx2⟩ := hu2
        have hx12 : x₁ = x₂ := Subtype.ext (hfx1.trans (h2.trans hfx2.symm))
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
        rw [← hx₁, hx12, hx₂]
      calc Fintype.card comps = (Finset.univ.image f).card :=
            (Finset.card_image_of_injective Finset.univ hf_inj).symm
        _ ≤ adjPairs.card := Finset.card_le_card fun p hp ↦ by
            obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hp; exact hf_mem C
        _ ≤ 4 * K.card := hcard_adj
    -- Index the pieces as `Fin m ≃ K ⊕ comps`.
    let m : ℕ := Fintype.card (↥K ⊕ comps)
    let eIdx : Fin m ≃ (↥K ⊕ comps) := (Fintype.equivFin (↥K ⊕ comps)).symm
    have hm_pos : 1 ≤ m := by
      have : Fintype.card ↥K = K.card := Fintype.card_coe K
      have hpos : 0 < K.card := Finset.card_pos.mpr hK_ne
      dsimp only [m]; rw [Fintype.card_sum, this]; omega
    have hm_le : m ≤ 20 * P.numHoles + 1 := by
      have : Fintype.card ↥K = K.card := Fintype.card_coe K
      dsimp only [m]; rw [Fintype.card_sum, this]; omega
    let pieceFn : Fin m → Set (P.ActiveTrap hgen) := fun α ↦
      match eIdx α with
      | Sum.inl k => {k.1}
      | Sum.inr C => compSet C
    have hpiece_clean : ∀ α : Fin m, P.IsCleanTreeSubregion hgen (pieceFn α) := by
      intro α
      dsimp only [pieceFn]
      cases hα : eIdx α with
      | inl k => exact P.isCleanTreeSubregion_singleton hgen k.1
      | inr C =>
        have hconn : (T.induce (compSet C)).Connected := by
          obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
          let _ : Nonempty (compSet C) := ⟨⟨x₀.1, x₀, hx₀, rfl⟩⟩
          refine SimpleGraph.Connected.mk fun ⟨a, x, hx, hxa⟩ ⟨b, y, hy, hyb⟩ ↦ ?_
          subst hxa; subst hyb
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)
          have hlift : ∀ {x' y' : Kc}
              (p : T_rem.Walk x' y') (hx' : x' ∈ C.supp),
              (T.induce (compSet C)).Reachable ⟨x'.1, x', hx', rfl⟩
                ⟨y'.1, y', by
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' ⊢
                  rw [← hx']
                  exact (SimpleGraph.ConnectedComponent.eq.mpr p.reachable).symm, rfl⟩ := by
            intro x' y' p hx'
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a' b' c' hab q ih =>
              have hb' : b' ∈ C.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' ⊢
                rw [← hx']
                exact (SimpleGraph.ConnectedComponent.eq.mpr hab.reachable).symm
              exact (SimpleGraph.Adj.reachable
                (show (T.induce (compSet C)).Adj ⟨a'.1, a', hx', rfl⟩ ⟨b'.1, b', hb', rfl⟩ from
                  hab)).trans (ih hb')
          exact hlift w (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hx)
        refine P.isCleanTreeSubregion_of_tree_avoiding_chord_endpoints hgen hT_tree hT_le hconn
          fun u hu v huv ↦ ?_
        obtain ⟨x, _, rfl⟩ := hu
        have hu_notU : x.1 ∉ U_ends := fun h ↦ x.2 (hU_sub_K h)
        by_contra hnotT
        have hch : s(x.1, v) ∈ chords :=
          Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv,
            fun ht ↦ hnotT (SimpleGraph.mem_edgeFinset.mp ht)⟩
        exact hu_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(x.1, v), hch, by simp⟩)
    have hpiece_disj : Pairwise fun α β : Fin m ↦ Disjoint (pieceFn α) (pieceFn β) := by
      intro α β hne
      have hne' : eIdx α ≠ eIdx β := fun h ↦ hne (eIdx.injective h)
      dsimp only [pieceFn]
      cases hα : eIdx α with
      | inl k₁ =>
        cases hβ : eIdx β with
        | inl k₂ =>
          rw [Set.disjoint_singleton]
          intro heq
          exact hne' (by rw [hα, hβ]; exact congrArg Sum.inl (Subtype.ext heq))
        | inr C₂ =>
          rw [Set.disjoint_singleton_left]
          rintro ⟨x, _, hx⟩; exact x.2 (hx ▸ k₁.2)
      | inr C₁ =>
        cases hβ : eIdx β with
        | inl k₂ =>
          rw [Set.disjoint_singleton_right]
          rintro ⟨x, _, hx⟩; exact x.2 (hx ▸ k₂.2)
        | inr C₂ =>
          rw [Set.disjoint_left]
          rintro v ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, h2⟩
          have hx12 : x₁ = x₂ := Subtype.ext h2.symm
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ hx₂
          exact hne' (by rw [hα, hβ, ← hx₁, hx12, hx₂])
    have hpiece_cover : ⋃ α : Fin m, pieceFn α = Set.univ := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hvK : v ∈ K
      · refine ⟨eIdx.symm (Sum.inl ⟨v, hvK⟩), ?_⟩
        simp [pieceFn]
      · let x : Kc := ⟨v, hvK⟩
        refine ⟨eIdx.symm (Sum.inr (T_rem.connectedComponentMk x)), ?_⟩
        simp only [pieceFn, Equiv.apply_symm_apply]
        exact ⟨x, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
    let Q : SimpleGraph (Fin m) :=
      { Adj := fun α β ↦ α ≠ β ∧ ∃ u ∈ pieceFn α, ∃ v ∈ pieceFn β, G.Adj u v
        symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have hQ_wagner : Q.IsWagnerPlanar :=
      quotGraph_wagnerPlanar_of_partition (P.isTopologicallyPlanar_trapGraph hgen) pieceFn
        (fun α ↦ (hpiece_clean α).isTree.1) hpiece_disj Q fun _ _ ↦ Iff.rfl
    let bPortals : Fin m → Finset (P.ActiveTrap hgen × P.ActiveTrap hgen) := fun α ↦
      Finset.univ.filter fun uv ↦
        P.trapRightAdj hgen uv.1 uv.2 ∧
          ((uv.1 ∈ pieceFn α ∧ uv.2 ∉ pieceFn α) ∨ (uv.2 ∈ pieceFn α ∧ uv.1 ∉ pieceFn α))
    have hbPortals_le : ∀ α : Fin m, (bPortals α).card ≤ 4 := by
      intro α
      rcases hα : eIdx α with k | C
      · have hp_eq : pieceFn α = {k.1} := by simp [pieceFn, hα]
        have heq_f : (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ pieceFn α ∧ p.2 ∉ pieceFn α ∧ G.Adj p.1 p.2) =
            (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ ({k.1} : Set (P.ActiveTrap hgen)) ∧
            p.2 ∉ ({k.1} : Set (P.ActiveTrap hgen)) ∧ G.Adj p.1 p.2) := by
          ext p; simp [hp_eq]
        refine (card_boundaryPortals_le_ordered (pieceFn α)).trans (heq_f ▸ ?_)
        have hsub : (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ ({k.1} : Set (P.ActiveTrap hgen)) ∧
            p.2 ∉ ({k.1} : Set (P.ActiveTrap hgen)) ∧ G.Adj p.1 p.2) ⊆
            (G.neighborFinset k.1).image fun v ↦ (k.1, v) := by
          intro p hp
          obtain ⟨h1, _, hadj⟩ := (Finset.mem_filter.mp hp).2
          have hp1 : p.1 = k.1 := Set.mem_singleton_iff.mp h1
          exact Finset.mem_image.mpr ⟨p.2,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (hp1 ▸ hadj), Prod.ext hp1.symm rfl⟩
        have hnc := P.ncard_neighbors_trapGraph_le_four hgen k.1
        have heq : (G.neighborFinset k.1).card = (G.neighborSet k.1).ncard := by
          rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (heq.symm ▸ hnc))
      · have hp_eq : pieceFn α = compSet C := by simp [pieceFn, hα]
        have heq_f : (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ pieceFn α ∧ p.2 ∉ pieceFn α ∧ G.Adj p.1 p.2) =
            (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ compSet C ∧ p.2 ∉ compSet C ∧ G.Adj p.1 p.2) := by
          ext p; simp [hp_eq]
        refine (card_boundaryPortals_le_ordered (pieceFn α)).trans (heq_f ▸ ?_)
        -- Every `G`-edge leaving `compSet C` is a `T`-edge (since `compSet C ∩ U_ends = ∅`),
        -- so `hK_bdry` gives `≤ 2 ≤ 4`!
        have hconn_C : (T.induce (compSet C)).Connected := by
          have hc := (hpiece_clean α).isTree.1
          have heq_p : pieceFn α = compSet C := by simp [pieceFn, hα]
          rw [heq_p] at hc
          have hind : G.induce (compSet C) = T.induce (compSet C) := by
            ext ⟨u, x, _, rfl⟩ ⟨v, y, _, rfl⟩
            refine ⟨fun huv ↦ ?_, fun huv ↦ hT_le huv⟩
            by_contra hnotT
            have hch : s(x.1, y.1) ∈ chords :=
              Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv,
                fun ht ↦ hnotT (SimpleGraph.mem_edgeFinset.mp ht)⟩
            exact x.2 (hU_sub_K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(x.1, y.1), hch,
              by simp⟩))
          rwa [hind] at hc
        have hdisj_C : ∀ u ∈ compSet C, u ∉ K := by
          rintro u ⟨x, _, rfl⟩; exact x.2
        have hbdry_C : ∀ u ∈ compSet C, ∀ v, T.Adj u v → v ∈ compSet C ∨ v ∈ K := by
          rintro u ⟨x, hx, rfl⟩ v huv
          by_cases hvK : v ∈ K
          · exact Or.inr hvK
          · left
            have hadj_rem : T_rem.Adj x ⟨v, hvK⟩ := huv
            refine ⟨⟨v, hvK⟩, ?_, rfl⟩
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
            rw [← hx]
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_rem.reachable).symm
        have hsub_T : (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ compSet C ∧ p.2 ∉ compSet C ∧ G.Adj p.1 p.2) ⊆
            (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
              p.1 ∈ compSet C ∧ p.2 ∉ compSet C ∧ T.Adj p.1 p.2) := by
          intro p hp
          obtain ⟨h1, h2, hadj⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩
          by_contra hnotT
          have hch : s(p.1, p.2) ∈ chords :=
            Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
              fun ht ↦ hnotT (SimpleGraph.mem_edgeFinset.mp ht)⟩
          exact hdisj_C p.1 h1 (hU_sub_K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(p.1, p.2),
            hch, by simp⟩))
        have hnc_eq : (Finset.univ.filter fun p : P.ActiveTrap hgen × P.ActiveTrap hgen ↦
            p.1 ∈ compSet C ∧ p.2 ∉ compSet C ∧ T.Adj p.1 p.2).card =
            ({p : P.ActiveTrap hgen × P.ActiveTrap hgen |
              p.1 ∈ compSet C ∧ p.2 ∉ compSet C ∧ T.Adj p.1 p.2}).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
        exact (Finset.card_le_card hsub_T).trans
          (hnc_eq ▸ (hK_bdry (compSet C) hconn_C hdisj_C hbdry_C).trans (by norm_num))
    refine ⟨{
      numPieces := m
      numPieces_pos := hm_pos
      numPieces_le := hm_le
      piece := pieceFn
      piece_clean := hpiece_clean
      piece_disjoint := hpiece_disj
      piece_cover := hpiece_cover
      quotGraph := Q
      quotGraph_adj_iff := fun _ _ ↦ Iff.rfl
      quotGraph_wagnerPlanar := hQ_wagner
      boundaryPortals := bPortals
      mem_boundaryPortals_iff := fun α uv ↦ by simp [bPortals]
      card_boundaryPortals_le := hbPortals_le
    }⟩

end PieceDecomp

end Papers.arxiv_2103_05931
