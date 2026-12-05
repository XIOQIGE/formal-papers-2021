module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2106_07523.ConvergingForests

/-!
# Almost Encapsulated Sets and Vertex-Deletion Completeness

Formalizes almost encapsulated subsets (`IsAlmostEncapsulated`), boundary cardinality
characterization, the Key Tree Lemma (`isTree_bidir_induce_compl_of_isAlmostEncapsulated`),
its converse, Proposition 5.3 (`closure_deleteVertices_ancestors`,
`closure_deleteVertices_ancestors_image`, `prop:complete`), and Corollaries 5.5 (`cor:trees3`)
and 5.6 (`cor:trees2`) in Robin J. Evans, *Dependency in DAG models with Hidden Variables*
(`arXiv:2106.07523v1`).
-/

public section

namespace Papers.arxiv_2106_07523

open Function ProbabilityTheory Relation Set SimpleGraph

/-! ### Almost Encapsulated Sets and Vertex-Deletion Completeness -/

/-- A subset `D : Set U` is *almost encapsulated* in `H : MixedGraph U` if every connected
component `K` of `H.bidir.induce D` has a unique bidirected boundary edge to `Dᶜ`. -/
def IsAlmostEncapsulated {U : Type*} (H : MixedGraph U) (D : Set U) : Prop :=
  ∀ K : (H.bidir.induce D).ConnectedComponent,
    ∃! p : {u : D // (H.bidir.induce D).connectedComponentMk u = K} × ↥(Dᶜ),
      H.bidir.Adj p.1.1.1 p.2.1
theorem isAlmostEncapsulated_def {U : Type*} (H : MixedGraph U) (D : Set U) :
    IsAlmostEncapsulated H D = ∀ K : (H.bidir.induce D).ConnectedComponent,
      ∃! p : {u : D // (H.bidir.induce D).connectedComponentMk u = K} × ↥(Dᶜ),
        H.bidir.Adj p.1.1.1 p.2.1 := by rfl
@[simp, grind =] theorem isAlmostEncapsulated_iff {U : Type*} {H : MixedGraph U} {D : Set U} :
    IsAlmostEncapsulated H D ↔ ∀ K : (H.bidir.induce D).ConnectedComponent,
      ∃! p : {u : D // (H.bidir.induce D).connectedComponentMk u = K} × ↥(Dᶜ),
        H.bidir.Adj p.1.1.1 p.2.1 := by rfl

/-- Directed boundary pairs `(u, z) ∈ D × Dᶜ` joined by a bidirected edge in `H`. -/
def bidirBoundary {U : Type*} (H : MixedGraph U) (D : Set U) : Set (U × U) :=
  {p : U × U | p.1 ∈ D ∧ p.2 ∈ Dᶜ ∧ H.bidir.Adj p.1 p.2}
theorem bidirBoundary_def {U : Type*} (H : MixedGraph U) (D : Set U) :
    bidirBoundary H D = {p : U × U | p.1 ∈ D ∧ p.2 ∈ Dᶜ ∧ H.bidir.Adj p.1 p.2} := by rfl
@[simp, grind =] theorem mem_bidirBoundary_iff {U : Type*} {H : MixedGraph U} {D : Set U}
    {p : U × U} : p ∈ bidirBoundary H D ↔ p.1 ∈ D ∧ p.2 ∈ Dᶜ ∧ H.bidir.Adj p.1 p.2 := by rfl

private lemma exists_boundary_of_connected {U : Type*} {H : MixedGraph U} {D : Set U}
    (hconn : H.bidir.Connected) (hDc : Dᶜ.Nonempty)
    (K : (H.bidir.induce D).ConnectedComponent) :
    ∃ p : {u : D // (H.bidir.induce D).connectedComponentMk u = K} × ↥(Dᶜ),
      H.bidir.Adj p.1.1.1 p.2.1 := by
  obtain ⟨u₀, rfl⟩ := Quot.exists_rep K; obtain ⟨z₀, hz₀⟩ := hDc
  obtain ⟨walk⟩ := hconn.preconnected u₀.1 z₀
  have aux : ∀ {x z : U} (w : H.bidir.Walk x z), z ∈ Dᶜ → ∀ (hx : x ∈ D),
      (H.bidir.induce D).connectedComponentMk ⟨x, hx⟩ =
        (H.bidir.induce D).connectedComponentMk u₀ →
      ∃ p : {u : D // (H.bidir.induce D).connectedComponentMk u =
          (H.bidir.induce D).connectedComponentMk u₀} × ↥(Dᶜ), H.bidir.Adj p.1.1.1 p.2.1 := by
    intro x z w hz; induction w with
    | nil => intro hx _; exact (hz hx).elim
    | @cons x y _ hadj _ ih =>
      intro hx hK; by_cases hy : y ∈ D
      · have hadjD : (H.bidir.induce D).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
        exact ih hz hy ((SimpleGraph.ConnectedComponent.eq.mpr hadjD.symm.reachable).trans hK)
      · exact ⟨(⟨⟨x, hx⟩, hK⟩, ⟨y, hy⟩), hadj⟩
  exact aux walk hz₀ u₀.2 rfl

/-- Boundary-cardinality equivalence for `IsAlmostEncapsulated` on finite connected bidirected
graphs. -/
theorem isAlmostEncapsulated_iff_ncard_bidirBoundary_eq {U : Type*} [Finite U]
    {H : MixedGraph U} {D : Set U} (hconn : H.bidir.Connected) (hDc : Dᶜ.Nonempty) :
    IsAlmostEncapsulated H D ↔
      (bidirBoundary H D).ncard = Nat.card (H.bidir.induce D).ConnectedComponent := by
  cases nonempty_fintype U; classical
  let Comp := (H.bidir.induce D).ConnectedComponent
  let fiber : Comp → Finset (U × U) := fun K ↦ Finset.univ.filter fun p ↦
    ∃ hu : p.1 ∈ D, (H.bidir.induce D).connectedComponentMk ⟨p.1, hu⟩ = K ∧
      p.2 ∈ Dᶜ ∧ H.bidir.Adj p.1 p.2
  let bFin : Finset (U × U) := Finset.univ.filter (· ∈ bidirBoundary H D)
  have hpart : bFin = Finset.univ.biUnion fiber := by
    ext ⟨u, z⟩; simp only [bFin, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_bidirBoundary_iff, Finset.mem_biUnion, fiber]
    exact ⟨fun ⟨hu, hz, hadj⟩ ↦ ⟨_, hu, rfl, hz, hadj⟩, fun ⟨_, hu, _, hz, hadj⟩ ↦ ⟨hu, hz, hadj⟩⟩
  have hdisj : ((Finset.univ : Finset Comp) : Set Comp).PairwiseDisjoint fiber := by
    intro K₁ _ K₂ _ hne; change Disjoint (fiber K₁) (fiber K₂); rw [Finset.disjoint_left]
    rintro ⟨u, z⟩ h₁ h₂
    obtain ⟨_, ⟨_, hK₁, -⟩⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, ⟨_, hK₂, -⟩⟩ := Finset.mem_filter.mp h₂
    exact hne (hK₁.symm.trans hK₂)
  have hcoe : (bFin : Set (U × U)) = bidirBoundary H D := by ext; simp [bFin]
  have hncard : (bidirBoundary H D).ncard = ∑ K : Comp, (fiber K).card := by
    rw [← hcoe, Set.ncard_coe_finset, hpart, Finset.card_biUnion hdisj]
  have hge : ∀ K : Comp, 1 ≤ (fiber K).card := fun K ↦ by
    obtain ⟨⟨⟨u, hK⟩, z⟩, hadj⟩ := exists_boundary_of_connected hconn hDc K
    exact Finset.card_pos.mpr ⟨(u.1, z.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hK, z.2, hadj⟩⟩
  have huniq_iff : ∀ K : Comp, (fiber K).card = 1 ↔
      ∃! p : {u : D // (H.bidir.induce D).connectedComponentMk u = K} × ↥(Dᶜ),
        H.bidir.Adj p.1.1.1 p.2.1 := fun K ↦ by
    rw [Finset.card_eq_one]; constructor
    · rintro ⟨⟨u₀, z₀⟩, hs⟩
      have hm₀ : (u₀, z₀) ∈ fiber K := hs ▸ Finset.mem_singleton_self _
      obtain ⟨-, hu₀, hK₀, hz₀, hadj₀⟩ := Finset.mem_filter.mp hm₀
      refine ⟨(⟨⟨u₀, hu₀⟩, hK₀⟩, ⟨z₀, hz₀⟩), hadj₀, fun ⟨⟨u, hK⟩, z⟩ hadj ↦ ?_⟩
      have hm : (u.1, z.1) ∈ fiber K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hK, z.2, hadj⟩
      have heq := Finset.mem_singleton.mp (hs ▸ hm)
      exact Prod.ext (Subtype.ext (Subtype.ext (Prod.mk.inj heq).1))
        (Subtype.ext (Prod.mk.inj heq).2)
    · rintro ⟨⟨⟨u₀, hK₀⟩, z₀⟩, hadj₀, huniq⟩
      refine ⟨(u₀.1, z₀.1), Finset.ext fun ⟨u, z⟩ ↦ ?_⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hu, hK, hz, hadj⟩ ↦
        let heq := huniq (⟨⟨u, hu⟩, hK⟩, ⟨z, hz⟩) hadj
        Prod.ext (congrArg (fun q ↦ q.1.1.1) heq) (congrArg (fun q ↦ q.2.1) heq),
        fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨u₀.2, hK₀, z₀.2, hadj₀⟩⟩
  rw [hncard, Nat.card_eq_fintype_card, isAlmostEncapsulated_iff]; simp_rw [← huniq_iff]
  rw [show Fintype.card Comp = ∑ _K : Comp, 1 by simp]
  refine ⟨fun hall ↦ Finset.sum_congr rfl fun K _ ↦ hall K, fun hsum K ↦ by_contra fun hne ↦ ?_⟩
  have := Finset.sum_lt_sum (fun J _ ↦ hge J)
    ⟨K, Finset.mem_univ K, Nat.lt_of_le_of_ne (hge K) (Ne.symm hne)⟩; omega

private lemma mem_edges_of_isAlmostEncapsulated {U : Type*} {H : MixedGraph U} {D : Set U}
    (henc : IsAlmostEncapsulated H D) {z u b : U} (hz : z ∈ Dᶜ) (hu : u ∈ D) (hb : b ∈ Dᶜ)
    (hzu : H.bidir.Adj z u) : ∀ {u' : U} (hu' : u' ∈ D),
      (H.bidir.induce D).connectedComponentMk ⟨u', hu'⟩ =
        (H.bidir.induce D).connectedComponentMk ⟨u, hu⟩ →
      ∀ (r : H.bidir.Walk u' b), s(z, u) ∈ r.edges
  | _, hu', _, .nil => (hb hu').elim
  | u', hu', hK, @SimpleGraph.Walk.cons _ _ _ w _ hadj rest => by
    by_cases hw : w ∈ D
    · have hadjD : (H.bidir.induce D).Adj ⟨u', hu'⟩ ⟨w, hw⟩ := hadj
      exact List.mem_cons_of_mem _ (mem_edges_of_isAlmostEncapsulated henc hz hu hb hzu hw
        ((SimpleGraph.ConnectedComponent.eq.mpr hadjD.symm.reachable).trans hK) rest)
    · obtain ⟨_, -, huniq⟩ := henc ((H.bidir.induce D).connectedComponentMk ⟨u, hu⟩)
      have heq := (huniq (⟨⟨u', hu'⟩, hK⟩, ⟨w, hw⟩) hadj).trans
        (huniq (⟨⟨u, hu⟩, rfl⟩, ⟨z, hz⟩) hzu.symm).symm
      have hu'u : u' = u := congrArg (fun p ↦ p.1.1.1) heq
      have hwz : w = z := congrArg (fun p ↦ p.2.1) heq
      subst hu'u hwz; simp [Sym2.eq_swap]

lemma isAcyclic_induce_of_isAcyclic {U : Type*} {G : SimpleGraph U} (hG : G.IsAcyclic)
    (S : Set U) : (G.induce S).IsAcyclic := by
  let Hsub : G.Subgraph := (⊤ : G.Subgraph).induce S
  let iso : G.induce S ≃g Hsub.coe :=
    { toFun := fun x ↦ ⟨x.1, by simp [Hsub]⟩, invFun := fun x ↦ ⟨x.1, by simpa [Hsub] using x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; simp [Hsub, Subgraph.induce_adj] }
  exact iso.isAcyclic_iff.mpr (hG.subgraph Hsub)

lemma walk_induce_of_support_subset {U : Type*} {G : SimpleGraph U} {S : Set U} :
    ∀ {a b : U} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ v ∈ p.support, v ∈ S) → (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .refl _
  | _, _, @SimpleGraph.Walk.cons _ _ _ c _ hadj rest, ha, hb, hsupp =>
    let hc := hsupp c (List.mem_cons_of_mem _ rest.start_mem_support)
    (SimpleGraph.Adj.reachable (G := G.induce S) (u := ⟨_, ha⟩) (v := ⟨c, hc⟩) hadj).trans
      (walk_induce_of_support_subset rest hc hb fun v hv ↦ hsupp v (List.mem_cons_of_mem _ hv))

/-- **Key Tree Lemma**: deleting an almost encapsulated set from a bidirected spanning tree
preserves the spanning-tree property on a nonempty complement. -/
theorem isTree_bidir_induce_compl_of_isAlmostEncapsulated {U : Type*} {H : MixedGraph U}
    {D : Set U} (hT : H.bidir.IsTree) (hDc : Dᶜ.Nonempty) (henc : IsAlmostEncapsulated H D) :
    (H.induce Dᶜ).bidir.IsTree := by
  rw [H.bidir_induce]
  refine ⟨{ nonempty := Set.nonempty_coe_sort.mpr hDc, preconnected := fun x y ↦ ?_ },
    isAcyclic_induce_of_isAcyclic hT.isAcyclic Dᶜ⟩
  have hsupp : ∀ {a b : U} (q : H.bidir.Walk a b), q.IsPath → a ∈ Dᶜ → b ∈ Dᶜ →
      ∀ v ∈ q.support, v ∈ Dᶜ := by
    intro a b q hq ha hb; induction q with
    | nil => intro v hv; exact (List.mem_singleton.mp hv) ▸ ha
    | @cons a c b hadj rest ih =>
      have hc : c ∈ Dᶜ := fun hcD ↦ (List.nodup_cons.mp hq.edges_nodup).1
        (mem_edges_of_isAlmostEncapsulated henc ha hcD hb hadj hcD rfl rest)
      exact fun v hv ↦ (List.mem_cons.mp hv).elim (· ▸ ha) (ih hq.of_cons hc hb v)
  exact walk_induce_of_support_subset (hT.uniquePath x.1 y.1) x.2 y.2
    (hsupp _ (hT.uniquePath_isPath x.1 y.1) x.2 y.2)

/-- Converse of the Key Tree Lemma: if `H.bidir` is a tree and `W` is nonempty and connected in
`H.bidir`, then `Wᶜ` is almost encapsulated in `H`. -/
theorem isAlmostEncapsulated_compl_of_isTree_induce {U : Type*} {H : MixedGraph U} {W : Set U}
    (hT : H.bidir.IsTree) (hW : W.Nonempty) (hconnW : (H.induce W).bidir.Connected) :
    IsAlmostEncapsulated H Wᶜ := by
  rw [H.bidir_induce] at hconnW; intro K
  obtain ⟨⟨⟨u₁, hK₁⟩, z₁⟩, hadj₁⟩ :=
    exists_boundary_of_connected hT.connected (by simpa using hW) K
  refine ⟨(⟨u₁, hK₁⟩, z₁), hadj₁, fun ⟨⟨u₂, hK₂⟩, z₂⟩ hadj₂ ↦ ?_⟩
  have hz₁W : z₁.1 ∈ W := not_not.mp z₁.2; have hz₂W : z₂.1 ∈ W := not_not.mp z₂.2
  obtain ⟨q_in, hq_in⟩ := (hconnW.preconnected ⟨z₁.1, hz₁W⟩ ⟨z₂.1, hz₂W⟩).exists_isPath
  let p_in := q_in.map ({ toFun := Subtype.val, map_rel' := id } : H.bidir.induce W →g H.bidir)
  have hsupp_in : ∀ v ∈ p_in.support, v ∈ W := fun v hv ↦ by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ _ ▸ hv); exact w.2
  obtain ⟨q_out, hq_out⟩ :=
    (SimpleGraph.ConnectedComponent.exact (hK₁.trans hK₂.symm)).exists_isPath
  let p_out := q_out.map ({ toFun := Subtype.val, map_rel' := id } : H.bidir.induce Wᶜ →g H.bidir)
  have hsupp_out : ∀ v ∈ p_out.support, v ∈ Wᶜ := fun v hv ↦ by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ _ ▸ hv); exact w.2
  let w₁ : H.bidir.Walk u₁.1 z₂.1 := .cons hadj₁ p_in
  have hw₁ : w₁.IsPath := SimpleGraph.Walk.IsPath.cons (hq_in.map Subtype.val_injective)
    fun h ↦ u₁.2 (hsupp_in u₁.1 h)
  let w₂ : H.bidir.Walk u₁.1 z₂.1 := p_out.concat hadj₂
  have hw₂_rev : w₂.reverse.IsPath := by
    rw [SimpleGraph.Walk.reverse_concat]
    refine SimpleGraph.Walk.IsPath.cons (hq_out.map Subtype.val_injective).reverse fun h ↦ ?_
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h; exact hsupp_out z₂.1 h hz₂W
  have hsupp_eq : w₁.support = w₂.support := congrArg SimpleGraph.Walk.support
    ((hT.uniquePath_eq_of_isPath hw₁).trans
      (hT.uniquePath_eq_of_isPath (by simpa using hw₂_rev.reverse)).symm)
  have hu₂_eq : u₂.1 = u₁.1 := by
    have hm : u₂.1 ∈ w₁.support := hsupp_eq ▸
      (SimpleGraph.Walk.support_concat p_out hadj₂ ▸ List.mem_append_left _ p_out.end_mem_support)
    exact (List.mem_cons.mp hm).elim id fun h ↦ (u₂.2 (hsupp_in u₂.1 h)).elim
  have hz₁_eq : z₁.1 = z₂.1 := by
    have hm : z₁.1 ∈ w₂.support := hsupp_eq ▸ List.mem_cons_of_mem _ p_in.start_mem_support
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    exact hm.elim (fun h ↦ (hsupp_out z₁.1 h hz₁W).elim) id
  exact Prod.ext (Subtype.ext (Subtype.ext hu₂_eq)) (Subtype.ext hz₁_eq.symm)

/-- In a converging forest onto `B`, `H.ancestors A` is disjoint from `B` when `A ⊆ univ \ B`. -/
theorem ancestors_subset_sdiff_of_isConvergingForest {C : Type*} {H : MixedGraph C} {B A : Set C}
    (hF : IsConvergingForest H.dir B) (hA : A ⊆ Set.univ \ B) :
    H.ancestors A ⊆ Set.univ \ B := fun u hu ↦ by
  obtain ⟨a, ha, hua⟩ := H.mem_ancestors_iff.mp hu
  exact ⟨trivial, fun huB ↦ (hA ha).2
    (((Digraph.isSink_iff_outNeighborSet_eq_empty.mpr
      ((isConvergingForest_iff.mp hF).2.1 u huB)).eq_of_reflTransGen hua) ▸ huB)⟩

/-- Deleting an ancestral subset disjoint from `B` preserves the converging forest onto `B`. -/
theorem isConvergingForest_deleteVertices_of_isAncestralSet {C : Type*} {H : MixedGraph C}
    {B D : Set C} (hF : IsConvergingForest H.dir B) (hanc : H.dir.IsAncestralSet D)
    (hDB : D ⊆ Set.univ \ B) :
    IsConvergingForest (H.deleteVertices D).dir (Subtype.val ⁻¹' B) := by
  rw [H.dir_deleteVertices]
  rw [isConvergingForest_iff] at hF ⊢
  refine ⟨hF.1.induce Dᶜ, fun b hb ↦ ?_, fun u hu ↦ ?_, fun u ↦ ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun w hbw ↦ ?_
    have : w.1 ∈ H.dir.outNeighborSet b.1 :=
      Digraph.induce_adj.mp ((H.dir.induce Dᶜ).mem_outNeighborSet_iff.mp hbw)
    rw [hF.2.1 b.1 hb] at this; exact this
  · obtain ⟨w, huw, huniq⟩ := hF.2.2.1 u.1 hu
    exact ⟨⟨w, fun hwD ↦ u.2 (hanc huw hwD)⟩, Digraph.induce_adj.mpr huw,
      fun w' hw' ↦ Subtype.ext (huniq w'.1 (Digraph.induce_adj.mp hw'))⟩
  · obtain ⟨b, hbB, hub⟩ := hF.2.2.2 u.1
    have hbDc : b ∈ Dᶜ := fun hbD ↦ (hDB hbD).2 hbB
    have liftAnc : ∀ {x : C}, ReflTransGen H.dir.Adj x b → ∀ (hx : x ∈ Dᶜ),
        ReflTransGen (H.dir.induce Dᶜ).Adj ⟨x, hx⟩ ⟨b, hbDc⟩ := fun h ↦ by
      induction h using ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | @head x y hxy _ ih =>
        exact fun hx ↦ .head (Digraph.induce_adj.mpr hxy) (ih fun hyD ↦ hx (hanc hxy hyD))
    exact ⟨⟨b, hbDc⟩, hbB, liftAnc hub u.2⟩

/-- **Completeness of Almost-Encapsulated Ancestral Deletion** (Proposition 5.3, `prop:complete`):
removing an almost encapsulated ancestral hull `H.ancestors A` (`A ⊆ univ \ B`) preserves both the
bidirected spanning tree and the converging forest onto `B = univ \ H.parentSet univ`. -/
theorem closure_deleteVertices_ancestors {C : Type*} {H : MixedGraph C} (hT : H.bidir.IsTree)
    (hF : IsConvergingForest H.dir (Set.univ \ H.parentSet Set.univ))
    {A : Set C} (hA : A ⊆ Set.univ \ (Set.univ \ H.parentSet Set.univ))
    (henc : IsAlmostEncapsulated H (H.ancestors A)) :
    let B := Set.univ \ H.parentSet Set.univ
    let H' := H.deleteVertices (H.ancestors A)
    H'.bidir.IsTree ∧ IsConvergingForest H'.dir (Subtype.val ⁻¹' B) ∧
      H'.closure (Subtype.val ⁻¹' B) = Set.univ ∧
      (embedSubgraph H').closure B = H.closure B \ H.ancestors A := by
  intro B H'
  have hDB := ancestors_subset_sdiff_of_isConvergingForest hF hA
  have hBDc : B ⊆ (H.ancestors A)ᶜ := fun _ hb hd ↦ (hDB hd).2 hb
  obtain ⟨u₀⟩ := hT.connected.nonempty
  obtain ⟨b₀, hb₀, -⟩ := (isConvergingForest_iff.mp hF).2.2.2 u₀
  have hT' : H'.bidir.IsTree := by
    change (H.deleteVertices (H.ancestors A)).bidir.IsTree; rw [H.deleteVertices_def]
    exact isTree_bidir_induce_compl_of_isAlmostEncapsulated hT ⟨b₀, hBDc hb₀⟩ henc
  have hF' : IsConvergingForest H'.dir (Subtype.val ⁻¹' B) :=
    isConvergingForest_deleteVertices_of_isAncestralSet hF
      (H.ancestors_def A ▸ H.dir.isAncestralSet_ancestorSet A) hDB
  have hcl' := closure_eq_univ_of_isConvergingForest_of_isTree hF' hT'
  have hclH := closure_eq_univ_of_isConvergingForest_of_isTree hF hT
  refine ⟨hT', hF', hcl', ?_⟩
  rw [closure_embedSubgraph_eq hBDc hcl', hclH]; ext; simp [Set.mem_compl_iff]

/-- Image-set form of Proposition 5.3 (`prop:complete`): the ambient image of
`H'.closure (Subtype.val ⁻¹' B)` in `C` equals `H.closure B \ H.ancestors A`. -/
theorem closure_deleteVertices_ancestors_image {C : Type*} {H : MixedGraph C} (hT : H.bidir.IsTree)
    (hF : IsConvergingForest H.dir (Set.univ \ H.parentSet Set.univ))
    {A : Set C} (hA : A ⊆ Set.univ \ (Set.univ \ H.parentSet Set.univ))
    (henc : IsAlmostEncapsulated H (H.ancestors A)) :
    let B := Set.univ \ H.parentSet Set.univ
    let H' := H.deleteVertices (H.ancestors A)
    Subtype.val '' (H'.closure (Subtype.val ⁻¹' B)) = H.closure B \ H.ancestors A := by
  intro B H'
  obtain ⟨_, _, hcl', _⟩ := closure_deleteVertices_ancestors hT hF hA henc
  rw [hcl', closure_eq_univ_of_isConvergingForest_of_isTree hF hT]
  ext x; simp

/-- **Single-Vertex Almost-Encapsulated Ancestor Deletion** (Corollary 5.5, `cor:trees3`; `a` with
`(H.children a).Nonempty`). -/
theorem closure_deleteVertices_ancestors_singleton {C : Type*} {H : MixedGraph C}
    (hT : H.bidir.IsTree) (hF : IsConvergingForest H.dir (Set.univ \ H.parentSet Set.univ))
    {a : C} (hch : (H.children a).Nonempty) (henc : IsAlmostEncapsulated H (H.ancestors {a})) :
    let B := Set.univ \ H.parentSet Set.univ
    let H' := H.deleteVertices (H.ancestors {a})
    H'.closure (Subtype.val ⁻¹' B) = Set.univ ∧
      (embedSubgraph H').closure B = Set.univ \ H.ancestors {a} := by
  intro B H'
  have ha_notB : a ∉ B := H.mem_compl_parentSet_univ_iff.not.mpr hch.ne_empty
  have hmain := closure_deleteVertices_ancestors hT hF
    (fun x hx ↦ ⟨trivial, (Set.mem_singleton_iff.mp hx) ▸ ha_notB⟩) henc
  exact ⟨hmain.2.2.1, (closure_eq_univ_of_isConvergingForest_of_isTree hF hT) ▸ hmain.2.2.2⟩

/-- In a converging forest onto `B`, a non-root vertex `a ∉ B` is a leaf of the underlying
undirected forest `H.dir.toSimpleGraphInclusive` iff it has no parents
(`H.dir.inNeighborSet a = ∅`). -/
theorem isTerminalVertex_toSimpleGraphInclusive_iff_inNeighborSet_eq_empty {C : Type*}
    {H : MixedGraph C} {B : Set C} (hF : IsConvergingForest H.dir B) {a : C} (haB : a ∉ B) :
    H.dir.toSimpleGraphInclusive.IsTerminalVertex a ↔ H.dir.inNeighborSet a = ∅ := by
  have hF' := isConvergingForest_iff.mp hF
  obtain ⟨c, hac, huniq_c⟩ := hF'.2.2.1 a haB
  have hac_u : H.dir.toSimpleGraphInclusive.Adj a c :=
    ⟨hF'.1.isLoopless.ne_of_adj hac, .inl hac⟩
  refine ⟨fun hleaf ↦ ?_, fun hin ↦ ⟨c, hac_u, ?_⟩⟩
  · obtain ⟨_, -, huniq⟩ := hleaf
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    have hpa : H.dir.Adj p a := H.dir.mem_inNeighborSet_iff.mp hp
    exact hF'.1.isOriented hac (((huniq p ⟨(hF'.1.isLoopless.ne_of_adj hpa).symm, .inr hpa⟩).trans
      (huniq c hac_u).symm) ▸ hpa)
  · rintro u ⟨_, hau | hua⟩
    · exact huniq_c u hau
    · have hp : u ∈ H.dir.inNeighborSet a := H.dir.mem_inNeighborSet_iff.mpr hua
      rw [hin] at hp; exact hp.elim

/-- A non-`B` leaf in `H.dir.toSimpleGraphInclusive` has no parents, so `H.ancestors {a} = {a}`. -/
theorem ancestors_singleton_eq_of_isTerminalVertex_dir {C : Type*} {H : MixedGraph C} {B : Set C}
    (hF : IsConvergingForest H.dir B) {a : C} (haB : a ∉ B)
    (hleaf_dir : H.dir.toSimpleGraphInclusive.IsTerminalVertex a) : H.ancestors {a} = {a} := by
  have hsrc : H.dir.IsSource a := Digraph.isSource_iff_inNeighborSet_eq_empty.mpr
    ((isTerminalVertex_toSimpleGraphInclusive_iff_inNeighborSet_eq_empty hF haB).mp hleaf_dir)
  refine Subset.antisymm (fun u hu ↦ ?_) (H.subset_ancestors {a})
  obtain ⟨v, hv, huv⟩ := H.mem_ancestors_iff.mp hu
  exact Set.mem_singleton_iff.mpr (hsrc.eq_of_reflTransGen ((Set.mem_singleton_iff.mp hv) ▸ huv))

/-- Every leaf `a` of `H.bidir` forms an almost encapsulated singleton `{a}`. -/
theorem isAlmostEncapsulated_singleton_of_isTerminalVertex {C : Type*} {H : MixedGraph C} {a : C}
    (hleaf : H.bidir.IsTerminalVertex a) : IsAlmostEncapsulated H {a} := by
  obtain ⟨w, haw, huniq⟩ := hleaf; intro K; obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep K
  rcases Set.mem_singleton_iff.mp hu with rfl
  refine ⟨(⟨⟨u, rfl⟩, rfl⟩, ⟨w, fun hm ↦ haw.ne (Set.mem_singleton_iff.mp hm).symm⟩), haw,
    fun ⟨⟨⟨v, hv⟩, _⟩, z⟩ hvz ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hv with rfl
  exact Prod.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (huniq z.1 hvz))

/-- **Simultaneous Leaf Deletion** (Corollary 5.6, `cor:trees2`): removing a non-`B` vertex `a` that
is a leaf in both `H.dir.toSimpleGraphInclusive` and `H.bidir` preserves the closure of `B`. -/
theorem closure_deleteVertices_singleton_of_isTerminalVertex {C : Type*} {H : MixedGraph C}
    (hT : H.bidir.IsTree) (hF : IsConvergingForest H.dir (Set.univ \ H.parentSet Set.univ))
    {a : C} (ha : a ∈ Set.univ \ (Set.univ \ H.parentSet Set.univ))
    (hleaf_dir : H.dir.toSimpleGraphInclusive.IsTerminalVertex a)
    (hleaf_bidir : H.bidir.IsTerminalVertex a) :
    let B := Set.univ \ H.parentSet Set.univ
    let H' := H.deleteVertices {a}
    H'.closure (Subtype.val ⁻¹' B) = Set.univ ∧
      (embedSubgraph H').closure B = Set.univ \ {a} := by
  intro B H'; obtain ⟨c, hac, -⟩ := (isConvergingForest_iff.mp hF).2.2.1 a ha.2
  have hanc := ancestors_singleton_eq_of_isTerminalVertex_dir hF ha.2 hleaf_dir
  have henc : IsAlmostEncapsulated H (H.ancestors {a}) := by
    rw [hanc]; exact isAlmostEncapsulated_singleton_of_isTerminalVertex hleaf_bidir
  have hres := closure_deleteVertices_ancestors_singleton hT hF ⟨c, H.mem_children_iff.mpr hac⟩ henc
  dsimp only at hres; rwa [hanc] at hres

/-- **Simultaneous Leaf Deletion (parentless form, Corollary 5.6, `cor:trees2`)**: removing a
non-`B` vertex `a` with no directed parents (`H.dir.inNeighborSet a = ∅`) that is a leaf in
`H.bidir` preserves the closure of `B`. -/
theorem closure_deleteVertices_singleton_of_inNeighborSet_eq_empty {C : Type*} {H : MixedGraph C}
    (hT : H.bidir.IsTree) (hF : IsConvergingForest H.dir (Set.univ \ H.parentSet Set.univ))
    {a : C} (ha : a ∈ Set.univ \ (Set.univ \ H.parentSet Set.univ))
    (hin_empty : H.dir.inNeighborSet a = ∅)
    (hleaf_bidir : H.bidir.IsTerminalVertex a) :
    let B := Set.univ \ H.parentSet Set.univ
    let H' := H.deleteVertices {a}
    H'.closure (Subtype.val ⁻¹' B) = Set.univ ∧
      (embedSubgraph H').closure B = Set.univ \ {a} :=
  closure_deleteVertices_singleton_of_isTerminalVertex hT hF ha
    ((isTerminalVertex_toSimpleGraphInclusive_iff_inNeighborSet_eq_empty hF ha.2).mpr hin_empty)
    hleaf_bidir

end Papers.arxiv_2106_07523
