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
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# General Block Gluing Lemma for Rooted Edge-Treewidth

This module proves the general block-gluing principle used for Theorems 3, 4, 5, 6, and
Corollary 1 of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`):

- `rootedEtw_le_of_forall_isBlock`: if every block `B` of a finite loopless multigraph `G`
  satisfies `∀ x : B, rootedEtw (induce G B) x ≤ M`, then `∀ x, rootedEtw G x ≤ M`.
- `etw_le_of_forall_isBlock`: under the same hypothesis, `etw G ≤ M`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Walk and Induced-Subgraph Helpers -/

section Helpers

/-- Any walk from a vertex inside `A` to a vertex outside `A` crosses an edge leaving `A` whose
far endpoint stays on the walk. -/
lemma walk_exists_exit_edge {V : Type*} {G : SimpleGraph V} {A : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a ∈ A, ∃ b ∉ A, b ∈ p.support ∧ G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ A
    · obtain ⟨a, ha, b, hb, hbs, hab⟩ := ih hy hv
      exact ⟨a, ha, b, hb, List.mem_cons_of_mem x hbs, hab⟩
    · exact ⟨x, hu, y, hy, List.mem_cons_of_mem x rest.start_mem_support, hxy⟩

/-- Transport reachability across equal endpoints. -/
private lemma reachable_of_eq {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h : G.Reachable a' b') : G.Reachable a b := by
  subst ha; subst hb; exact h

/-- Helper: inducing `G` on `Set.univ` is isomorphic to `G`. -/
private def induceUnivIso {V E : Type*} (G : Multigraph V E) :
    Multigraph.Iso (induce G Set.univ) G where
  vertexEquiv := Equiv.Set.univ V
  edgeEquiv :=
    ⟨Subtype.val, fun e ↦ ⟨e, fun _ _ ↦ Set.mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_ends e := by
    change G.ends e.1 = ((induce G Set.univ).ends e).map Subtype.val
    exact (induce_ends_map G Set.univ e).symm

/-- Helper: inducing `induce G S` on `B : Set S` is isomorphic to `induce G (Subtype.val '' B)`. -/
private noncomputable def induceInduceIso {V E : Type*} (G : Multigraph V E) (S : Set V)
    (B : Set S) :
    Multigraph.Iso (induce (induce G S) B) (induce G (Subtype.val '' B)) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact (⟨x.1, x.2, rfl⟩ : ∃ a ∈ B, a.1 = x.1.1).choose_spec.2
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2 }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨e.1.1, fun v hv ↦ by
        have hvS : v ∈ S := e.1.2 v hv
        have hmem : (⟨v, hvS⟩ : S) ∈ (induce G S).ends e.1 := by
          have hm := induce_ends_map G S e.1
          rw [← hm, Sym2.mem_map] at hv
          rcases hv with ⟨x, hx, hxv⟩
          have heq : x = ⟨v, hvS⟩ := Subtype.ext hxv
          exact heq ▸ hx
        exact ⟨⟨v, hvS⟩, e.2 ⟨v, hvS⟩ hmem, rfl⟩⟩
      invFun := fun e ↦
        let heS : ∀ v ∈ G.ends e.1, v ∈ S := fun v hv ↦ by
          rcases e.2 v hv with ⟨x, _, rfl⟩; exact x.2
        ⟨⟨e.1, heS⟩, fun x hx ↦ by
          have hv : x.1 ∈ G.ends e.1 := by
            rw [← induce_ends_map G S ⟨e.1, heS⟩]; exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
          rcases e.2 x.1 hv with ⟨y, hy, hyx⟩
          have heq : y = x := Subtype.ext hyx
          exact heq ▸ hy⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_ends e := by
    apply Sym2.map.injective Subtype.val_injective
    dsimp only
    rw [induce_ends_map, Sym2.map_map]
    change G.ends e.1.1 = Sym2.map (Subtype.val ∘ Subtype.val) ((induce (induce G S) B).ends e)
    rw [← Sym2.map_map, induce_ends_map, induce_ends_map]

/-- Lift a walk in `G.toSimpleGraph.induce U` whose vertices all lie in `S` and satisfy `T`
into `(induce G S).toSimpleGraph.induce T`. -/
private lemma lift_walk_induce {V E : Type*} {G : Multigraph V E} {U S : Set V} {T : Set S}
    {a b : U} (p : (G.toSimpleGraph.induce U).Walk a b)
    (hS : ∀ w ∈ p.support, w.1 ∈ S)
    (hT : ∀ w (hw : w ∈ p.support), (⟨w.1, hS w hw⟩ : S) ∈ T) :
    ((induce G S).toSimpleGraph.induce T).Reachable
      ⟨⟨a.1, hS a p.start_mem_support⟩, hT a p.start_mem_support⟩
      ⟨⟨b.1, hS b p.end_mem_support⟩, hT b p.end_mem_support⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hxS : x.1 ∈ S := hS x (List.mem_cons_self ..)
    have hyS : y.1 ∈ S := hS y (List.mem_cons_of_mem x rest.start_mem_support)
    have hstep : ((induce G S).toSimpleGraph.induce T).Adj
        ⟨⟨x.1, hxS⟩, hT x (List.mem_cons_self ..)⟩
        ⟨⟨y.1, hyS⟩, hT y (List.mem_cons_of_mem x rest.start_mem_support)⟩ := by
      change (induce G S).toSimpleGraph.Adj ⟨x.1, hxS⟩ ⟨y.1, hyS⟩
      rw [induce_toSimpleGraph]
      exact hxy
    exact hstep.reachable.trans
      (ih (fun w hw ↦ hS w (List.mem_cons_of_mem x hw))
        (fun w hw ↦ hT w (List.mem_cons_of_mem x hw)))

end Helpers

/-! ### 2. Disjoint-Union and Cut-Vertex Gluing -/

section GluingSteps

/-- Concatenate layouts `L₁` on `S₁` and `L₂` on `S₂` when `S₁` and `S₂` partition `Set.univ`
with no crossing edges. -/
private lemma rootedEtw_of_disjoint_union {V E : Type*} [Finite V] [Finite E]
    {G : Multigraph V E} {S₁ S₂ : Set V} {M : ℕ}
    (hunion : S₁ ∪ S₂ = Set.univ) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v)
    {x : V} (hx : x ∈ S₁) (hy : S₂.Nonempty)
    (h1 : rootedEtw (induce G S₁) ⟨x, hx⟩ ≤ M)
    (h2 : rootedEtw (induce G S₂) ⟨hy.some, hy.some_mem⟩ ≤ M) :
    rootedEtw G x ≤ M := by
  classical
  rw [rootedEtw_le_iff] at h1 h2 ⊢
  rcases hasRootedEtwLe_iff.mp h1 with ⟨n₁, hn₁, L₁, hL₁0, hcost₁⟩
  rcases hasRootedEtwLe_iff.mp h2 with ⟨n₂, hn₂, L₂, _, hcost₂⟩
  let toV : Fin (n₁ + n₂) → V := fun i ↦
    if h : i.1 < n₁ then (L₁ ⟨i.1, h⟩).1 else (L₂ ⟨i.1 - n₁, by omega⟩).1
  let fromV : V → Fin (n₁ + n₂) := fun v ↦
    if hv : v ∈ S₁ then ⟨(L₁.symm ⟨v, hv⟩).1, by have := (L₁.symm ⟨v, hv⟩).isLt; omega⟩
    else
      have hv2 : v ∈ S₂ := (hunion.symm ▸ Set.mem_univ v).resolve_left hv
      ⟨n₁ + (L₂.symm ⟨v, hv2⟩).1, by have := (L₂.symm ⟨v, hv2⟩).isLt; omega⟩
  have hleft : Function.LeftInverse fromV toV := by
    intro i
    apply Fin.ext
    dsimp only [toV, fromV]
    by_cases hi : i.1 < n₁
    · simp only [hi, ↓reduceDIte, (L₁ ⟨i.1, hi⟩).2]
      rw [show (⟨(L₁ ⟨i.1, hi⟩).1, (L₁ ⟨i.1, hi⟩).2⟩ : S₁) = L₁ ⟨i.1, hi⟩ from rfl,
        Equiv.symm_apply_apply]
    · have hnot1 : (L₂ ⟨i.1 - n₁, by omega⟩).1 ∉ S₁ :=
        Set.disjoint_right.mp hdisj (L₂ ⟨i.1 - n₁, by omega⟩).2
      simp only [hi, ↓reduceDIte, hnot1]
      rw [show (⟨(L₂ ⟨i.1 - n₁, by omega⟩).1, _⟩ : S₂) = L₂ ⟨i.1 - n₁, by omega⟩ from rfl,
        Equiv.symm_apply_apply]
      dsimp only; omega
  have hright : Function.RightInverse fromV toV := by
    intro v
    dsimp only [toV, fromV]
    by_cases hv : v ∈ S₁
    · have hlt : (L₁.symm ⟨v, hv⟩).1 < n₁ := (L₁.symm ⟨v, hv⟩).isLt
      simp only [hv, ↓reduceDIte, hlt, Fin.eta, Equiv.apply_symm_apply]
    · have hv2 : v ∈ S₂ := (hunion.symm ▸ Set.mem_univ v).resolve_left hv
      have hlt : ¬ n₁ + (L₂.symm ⟨v, hv2⟩).1 < n₁ := by omega
      simp only [hv, ↓reduceDIte, hlt, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
  let L : Fin (n₁ + n₂) ≃ V := ⟨toV, fromV, hleft, hright⟩
  have hL0 : L ⟨0, by omega⟩ = x := by
    change toV ⟨0, by omega⟩ = x
    simp only [toV, hn₁, ↓reduceDIte]; exact congrArg Subtype.val hL₁0
  refine hasRootedEtwLe_iff.mpr ⟨n₁ + n₂, by omega, L, hL0, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  by_cases hi : i.1 < n₁
  · let i₁ : Fin n₁ := ⟨i.1, hi⟩
    have hLi : L i = (L₁ i₁).1 := by change toV i = _; simp [toV, hi, i₁]
    have hcomp_eq : layoutComp G L i = Subtype.val '' layoutComp (induce G S₁) L₁ i₁ := by
      ext v
      simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_image]
      constructor
      · rintro ⟨hvS, ⟨p⟩⟩
        have hpath_in : ∀ z ∈ p.support, z.1 ∈ S₁ := by
          have hwalk : ∀ {a b : layoutSuffix L i}
              (q : (G.toSimpleGraph.induce (layoutSuffix L i)).Walk a b),
              a.1 ∈ S₁ → ∀ w ∈ q.support, w.1 ∈ S₁ := by
            intro a b q ha
            induction q with
            | nil => intro w hw; simp only [Walk.support_nil,
              List.mem_singleton] at hw; exact hw ▸ ha
            | @cons x y c hxy rest ih =>
              have hy1 : y.1 ∈ S₁ := by
                rcases hunion.symm ▸ Set.mem_univ y.1 with hy1 | hy2
                · exact hy1
                · exact (hno x.1 ha y.1 hy2 ((Multigraph.toSimpleGraph_adj _).mp hxy)).elim
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hwr
              · exact ha
              · exact ih hy1 w hwr
          exact hwalk p (by dsimp only; rw [hLi]; exact (L₁ i₁).2)
        have hv1 : v ∈ S₁ := hpath_in ⟨v, mem_layoutSuffix_iff.mpr hvS⟩ p.end_mem_support
        have hvi1 : i₁ ≤ L₁.symm ⟨v, hv1⟩ := by
          change i.1 ≤ (L₁.symm ⟨v, hv1⟩).1
          change i.1 ≤ (fromV v).1 at hvS
          simpa [fromV, hv1] using hvS
        refine ⟨⟨v, hv1⟩, ⟨hvi1, ?_⟩, rfl⟩
        have hT : ∀ w (hw : w ∈ p.support), (⟨w.1, hpath_in w hw⟩ : S₁) ∈ layoutSuffix L₁ i₁ := by
          intro w hw
          have hwS : i.1 ≤ (fromV w.1).1 := mem_layoutSuffix_iff.mp w.2
          simp only [fromV, hpath_in w hw, ↓reduceDIte] at hwS
          exact mem_layoutSuffix_iff.mpr hwS
        have hlift := lift_walk_induce p hpath_in hT
        exact reachable_of_eq (Subtype.ext (Subtype.ext hLi.symm)) rfl hlift
      · rintro ⟨⟨v, hv1⟩, ⟨hvi1, ⟨p⟩⟩, rfl⟩
        have hvS : i ≤ L.symm v := by
          change i.1 ≤ (fromV v).1; simp only [fromV, hv1, ↓reduceDIte]; exact hvi1
        refine ⟨hvS, ?_⟩
        let emb : (induce G S₁).toSimpleGraph.induce (layoutSuffix L₁ i₁) →g
            G.toSimpleGraph.induce (layoutSuffix L i) :=
          ⟨fun z ↦ ⟨z.1.1, mem_layoutSuffix_iff.mpr (by
              change i.1 ≤ (fromV z.1.1).1; simp only [fromV, z.1.2, ↓reduceDIte]
              exact mem_layoutSuffix_iff.mp z.2)⟩,
           fun hab ↦ by rw [induce_toSimpleGraph] at hab; exact hab⟩
        exact reachable_of_eq (Subtype.ext hLi) rfl ⟨p.map emb⟩
    rw [hcomp_eq]
    have hcard : (edgeCut G (Subtype.val '' layoutComp (induce G S₁) L₁ i₁)).ncard ≤
        (edgeCut (induce G S₁) (layoutComp (induce G S₁) L₁ i₁)).ncard := by
      let C₁ := layoutComp (induce G S₁) L₁ i₁
      have himg : edgeCut G (Subtype.val '' C₁) ⊆ Subtype.val '' edgeCut (induce G S₁) C₁ := by
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨a, ⟨a₁, ha₁, rfl⟩, b, hb, hlink⟩
        have hb1 : b ∈ S₁ := by
          rcases hunion.symm ▸ Set.mem_univ b with hb1 | hb2
          · exact hb1
          · have hab : G.Adj a₁.1 b := (G.adj_iff).mpr
              ⟨fun h ↦ hb ⟨a₁, ha₁, h⟩, e, hlink.ends_eq⟩
            exact (hno a₁.1 a₁.2 b hb2 hab).elim
        have hmem : ∀ z ∈ G.ends e, z ∈ S₁ := fun z hz ↦ by
          rw [hlink.ends_eq, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact a₁.2
          · exact hb1
        refine ⟨⟨e, hmem⟩, mem_edgeCut_iff.mpr ⟨a₁, ha₁, ⟨b, hb1⟩,
          fun h ↦ hb ⟨⟨b, hb1⟩, h, rfl⟩, (induce_isLink_iff G S₁ _ _ _).mpr hlink⟩, rfl⟩
      exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    exact hcard.trans (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC _ L₁) i₁).trans hcost₁)
  · let i₂ : Fin n₂ := ⟨i.1 - n₁, by omega⟩
    have hLi : L i = (L₂ i₂).1 := by change toV i = _; simp [toV, hi, i₂]
    have hcomp_eq : layoutComp G L i = Subtype.val '' layoutComp (induce G S₂) L₂ i₂ := by
      ext v
      simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_image]
      constructor
      · rintro ⟨hvS, ⟨p⟩⟩
        have hv2 : v ∈ S₂ := by
          by_contra hv2
          have hv1 : v ∈ S₁ := (hunion.symm ▸ Set.mem_univ v).resolve_right hv2
          change i.1 ≤ (fromV v).1 at hvS
          simp only [fromV, hv1, ↓reduceDIte] at hvS
          have := (L₁.symm ⟨v, hv1⟩).isLt; omega
        have hnot1 : v ∉ S₁ := Set.disjoint_right.mp hdisj hv2
        have hvi2 : i₂ ≤ L₂.symm ⟨v, hv2⟩ := by
          change i.1 - n₁ ≤ (L₂.symm ⟨v, hv2⟩).1
          change i.1 ≤ (fromV v).1 at hvS
          simp only [fromV, hnot1, ↓reduceDIte] at hvS; omega
        refine ⟨⟨v, hv2⟩, ⟨hvi2, ?_⟩, rfl⟩
        have hS_in2 : ∀ z : layoutSuffix L i, z.1 ∈ S₂ := fun z ↦ by
          by_contra hz2
          have hz1 : z.1 ∈ S₁ := (hunion.symm ▸ Set.mem_univ z.1).resolve_right hz2
          have hzS : i.1 ≤ (fromV z.1).1 := mem_layoutSuffix_iff.mp z.2
          simp only [fromV, hz1, ↓reduceDIte] at hzS
          have := (L₁.symm ⟨z.1, hz1⟩).isLt; omega
        have hT : ∀ w (_ : w ∈ p.support), (⟨w.1, hS_in2 w⟩ : S₂) ∈ layoutSuffix L₂ i₂ := by
          intro w _
          have hwS : i.1 ≤ (fromV w.1).1 := mem_layoutSuffix_iff.mp w.2
          have hw1 : w.1 ∉ S₁ := Set.disjoint_right.mp hdisj (hS_in2 w)
          simp only [fromV, hw1, ↓reduceDIte] at hwS
          exact mem_layoutSuffix_iff.mpr (show i.1 - n₁ ≤ (L₂.symm ⟨w.1, hS_in2 w⟩).1 by omega)
        exact reachable_of_eq (Subtype.ext (Subtype.ext hLi.symm)) rfl
          (lift_walk_induce p (fun w _ ↦ hS_in2 w) hT)
      · rintro ⟨⟨v, hv2⟩, ⟨hvi2, ⟨p⟩⟩, rfl⟩
        have hnot1 : v ∉ S₁ := Set.disjoint_right.mp hdisj hv2
        have hvS : i ≤ L.symm v := by
          change i.1 ≤ (fromV v).1
          simp only [fromV, hnot1, ↓reduceDIte]
          change i.1 - n₁ ≤ (L₂.symm ⟨v, hv2⟩).1 at hvi2; omega
        refine ⟨hvS, ?_⟩
        let emb : (induce G S₂).toSimpleGraph.induce (layoutSuffix L₂ i₂) →g
            G.toSimpleGraph.induce (layoutSuffix L i) :=
          ⟨fun z ↦ ⟨z.1.1, mem_layoutSuffix_iff.mpr (by
              have hz1 : z.1.1 ∉ S₁ := Set.disjoint_right.mp hdisj z.1.2
              change i.1 ≤ (fromV z.1.1).1; simp only [fromV, hz1, ↓reduceDIte]
              have hle : i.1 - n₁ ≤ (L₂.symm z.1).1 := mem_layoutSuffix_iff.mp z.2
              rw [show (⟨z.1.1, _⟩ : S₂) = z.1 from rfl]; omega)⟩,
           fun hab ↦ by rw [induce_toSimpleGraph] at hab; exact hab⟩
        exact reachable_of_eq (Subtype.ext hLi) rfl ⟨p.map emb⟩
    rw [hcomp_eq]
    have hcard : (edgeCut G (Subtype.val '' layoutComp (induce G S₂) L₂ i₂)).ncard ≤
        (edgeCut (induce G S₂) (layoutComp (induce G S₂) L₂ i₂)).ncard := by
      let C₂ := layoutComp (induce G S₂) L₂ i₂
      have himg : edgeCut G (Subtype.val '' C₂) ⊆ Subtype.val '' edgeCut (induce G S₂) C₂ := by
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨a, ⟨a₂, ha₂, rfl⟩, b, hb, hlink⟩
        have hb2 : b ∈ S₂ := by
          rcases hunion.symm ▸ Set.mem_univ b with hb1 | hb2
          · have hab : G.Adj b a₂.1 := (G.adj_iff).mpr
              ⟨fun h ↦ hb ⟨a₂, ha₂, h.symm⟩, e, hlink.symm.ends_eq⟩
            exact (hno b hb1 a₂.1 a₂.2 hab).elim
          · exact hb2
        have hmem : ∀ z ∈ G.ends e, z ∈ S₂ := fun z hz ↦ by
          rw [hlink.ends_eq, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact a₂.2
          · exact hb2
        refine ⟨⟨e, hmem⟩, mem_edgeCut_iff.mpr ⟨a₂, ha₂, ⟨b, hb2⟩,
          fun h ↦ hb ⟨⟨b, hb2⟩, h, rfl⟩, (induce_isLink_iff G S₂ _ _ _).mpr hlink⟩, rfl⟩
      exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    exact hcard.trans (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC _ L₂) i₂).trans hcost₂)

/-- Glue layouts `L₁` (on `S₁`, starting at `x`) and `L₂` (on `S₂`, starting at the cut vertex `v`)
when `S₁ ∪ S₂ = univ`, `S₁ ∩ S₂ = {v}`, `G[S₂]` is connected, and no edge joins `S₁ \ {v}` to
`S₂ \ {v}`. -/
private lemma rootedEtw_of_cutVertex_split {V E : Type*} [Finite V] [Finite E]
    {G : Multigraph V E} {S₁ S₂ : Set V} {v : V} {M : ℕ}
    (hunion : S₁ ∪ S₂ = Set.univ) (hinter : S₁ ∩ S₂ = {v})
    (hno : ∀ a ∈ S₁, a ≠ v → ∀ b ∈ S₂, b ≠ v → ¬ G.Adj a b)
    (hconn₂ : (G.toSimpleGraph.induce S₂).Connected)
    {x : V} (hx : x ∈ S₁)
    (h1 : rootedEtw (induce G S₁) ⟨x, hx⟩ ≤ M)
    (h2 : rootedEtw (induce G S₂) ⟨v, (hinter.symm ▸ Set.mem_singleton v).2⟩ ≤ M) :
    rootedEtw G x ≤ M := by
  classical
  have hv1 : v ∈ S₁ := (hinter.symm ▸ Set.mem_singleton v).1
  have hv2 : v ∈ S₂ := (hinter.symm ▸ Set.mem_singleton v).2
  rw [rootedEtw_le_iff] at h1 h2 ⊢
  rcases hasRootedEtwLe_iff.mp h1 with ⟨n₁, hn₁, L₁, hL₁0, hcost₁⟩
  rcases hasRootedEtwLe_iff.mp h2 with ⟨n₂, hn₂, L₂, hL₂0, hcost₂⟩
  have hL₂_ne_S₁ : ∀ (k : Fin n₂), 0 < k.1 → (L₂ k).1 ∉ S₁ := fun k hk hmem ↦ by
    have heqv : (L₂ k).1 = v := by
      have : (L₂ k).1 ∈ S₁ ∩ S₂ := ⟨hmem, (L₂ k).2⟩
      rw [hinter] at this; exact this
    have hkeq : k = ⟨0, hn₂⟩ := L₂.injective (Subtype.ext heqv |>.trans hL₂0.symm)
    have h0 := congrArg Fin.val hkeq; dsimp only at h0; omega
  have hS₂_ne0 : ∀ (z : V) (hz : z ∉ S₁) (hz2 : z ∈ S₂), (L₂.symm ⟨z, hz2⟩).1 ≠ 0 := by
    intro z hz hz2 h0
    have hzv : (⟨z, hz2⟩ : S₂) = ⟨v, hv2⟩ := by
      have h1 := congrArg L₂ (Fin.ext h0 : L₂.symm ⟨z, hz2⟩ = ⟨0, hn₂⟩)
      simpa [hL₂0] using h1
    have hzv' : z = v := congrArg Subtype.val hzv
    exact hz (by rw [hzv']; exact hv1)
  let toV : Fin (n₁ + (n₂ - 1)) → V := fun i ↦
    if h : i.1 < n₁ then (L₁ ⟨i.1, h⟩).1 else (L₂ ⟨i.1 - n₁ + 1, by omega⟩).1
  let fromV : V → Fin (n₁ + (n₂ - 1)) := fun z ↦
    if hz : z ∈ S₁ then ⟨(L₁.symm ⟨z, hz⟩).1, by have := (L₁.symm ⟨z, hz⟩).isLt; omega⟩
    else
      have hz2 : z ∈ S₂ := (hunion.symm ▸ Set.mem_univ z).resolve_left hz
      have hne0 := hS₂_ne0 z hz hz2
      ⟨n₁ + ((L₂.symm ⟨z, hz2⟩).1 - 1), by have := (L₂.symm ⟨z, hz2⟩).isLt; omega⟩
  have hleft : Function.LeftInverse fromV toV := by
    intro i
    apply Fin.ext
    dsimp only [toV, fromV]
    by_cases hi : i.1 < n₁
    · simp only [hi, ↓reduceDIte, (L₁ ⟨i.1, hi⟩).2]
      rw [show (⟨(L₁ ⟨i.1, hi⟩).1, (L₁ ⟨i.1, hi⟩).2⟩ : S₁) = L₁ ⟨i.1, hi⟩ from rfl,
        Equiv.symm_apply_apply]
    · have hiLt : i.1 < n₁ + (n₂ - 1) := i.isLt
      have hnot1 := hL₂_ne_S₁ ⟨i.1 - n₁ + 1, by omega⟩ (by dsimp only; omega)
      simp only [hi, ↓reduceDIte, hnot1]
      rw [show (⟨(L₂ ⟨i.1 - n₁ + 1, by omega⟩).1, _⟩ : S₂) = L₂ ⟨i.1 - n₁ + 1, by omega⟩ from rfl,
        Equiv.symm_apply_apply]
      dsimp only; omega
  have hright : Function.RightInverse fromV toV := by
    intro z
    dsimp only [toV, fromV]
    by_cases hz : z ∈ S₁
    · have hlt : (L₁.symm ⟨z, hz⟩).1 < n₁ := (L₁.symm ⟨z, hz⟩).isLt
      simp only [hz, ↓reduceDIte, hlt, Fin.eta, Equiv.apply_symm_apply]
    · have hz2 : z ∈ S₂ := (hunion.symm ▸ Set.mem_univ z).resolve_left hz
      have hne0 := hS₂_ne0 z hz hz2
      have hlt : ¬ n₁ + ((L₂.symm ⟨z, hz2⟩).1 - 1) < n₁ := by omega
      have hidx : (⟨n₁ + ((L₂.symm ⟨z, hz2⟩).1 - 1) - n₁ + 1, by omega⟩ : Fin n₂) =
          L₂.symm ⟨z, hz2⟩ := Fin.ext (by dsimp only; omega)
      simp only [hz, ↓reduceDIte, hlt, hidx, Equiv.apply_symm_apply]
  let L : Fin (n₁ + (n₂ - 1)) ≃ V := ⟨toV, fromV, hleft, hright⟩
  have hL0 : L ⟨0, by omega⟩ = x := by
    change toV ⟨0, by omega⟩ = x
    simp only [toV, hn₁, ↓reduceDIte]; exact congrArg Subtype.val hL₁0
  refine hasRootedEtwLe_iff.mpr ⟨n₁ + (n₂ - 1), by omega, L, hL0, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  by_cases hi : i.1 < n₁
  · let i₁ : Fin n₁ := ⟨i.1, hi⟩
    have hLi : L i = (L₁ i₁).1 := by change toV i = _; simp [toV, hi, i₁]
    let C₁ : Set S₁ := layoutComp (induce G S₁) L₁ i₁
    -- Helper: if a walk `q` in `layoutSuffix L i` starts in `S₁`, has nodup support, and ends at
    -- `v`, then every vertex of `q` lies in `S₁`!
    have hpath_to_v_in1 : ∀ {a b : layoutSuffix L i}
        (q : (G.toSimpleGraph.induce (layoutSuffix L i)).Walk a b),
        q.support.Nodup → a.1 ∈ S₁ → b.1 = v → ∀ w ∈ q.support, w.1 ∈ S₁ := by
      intro a b q hnd ha hb
      induction q with
      | nil => intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha
      | @cons a1 a2 t ha12 rest ih =>
        have ha1_not : a1 ∉ rest.support := (List.nodup_cons.mp hnd).1
        have ha1_ne_v : a1.1 ≠ v := fun h ↦
          ha1_not ((Subtype.ext (h.trans hb.symm) : a1 = t) ▸ rest.end_mem_support)
        have ha2_in1 : a2.1 ∈ S₁ := by
          by_cases ha2v : a2.1 = v
          · exact ha2v ▸ hv1
          · rcases hunion.symm ▸ Set.mem_univ a2.1 with h1 | h2
            · exact h1
            · exact (hno a1.1 ha ha1_ne_v a2.1 h2 ha2v
                ((Multigraph.toSimpleGraph_adj _).mp ha12)).elim
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact ha
        · exact ih (List.nodup_cons.mp hnd).2 ha2_in1 hb w hwr
    -- Helper: if a walk `q` in `layoutSuffix L i` starts in `S₁` and avoids `v`, all of `q` is in
    -- `S₁`!
    have hwalk_no_v_in1 : ∀ {a b : layoutSuffix L i}
        (q : (G.toSimpleGraph.induce (layoutSuffix L i)).Walk a b),
        a.1 ∈ S₁ → (∀ w ∈ q.support, w.1 ≠ v) → ∀ w ∈ q.support, w.1 ∈ S₁ := by
      intro a b q ha hnov
      induction q with
      | nil => intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha
      | @cons a1 a2 t ha12 rest ih =>
        have ha1v : a1.1 ≠ v := hnov a1 (List.mem_cons_self ..)
        have ha2v : a2.1 ≠ v := hnov a2 (List.mem_cons_of_mem a1 rest.start_mem_support)
        have ha2_in1 : a2.1 ∈ S₁ := by
          rcases hunion.symm ▸ Set.mem_univ a2.1 with h1 | h2
          · exact h1
          · exact (hno a1.1 ha ha1v a2.1 h2 ha2v ((Multigraph.toSimpleGraph_adj _).mp ha12)).elim
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact ha
        · exact ih ha2_in1 (fun y hy ↦ hnov y (List.mem_cons_of_mem a1 hy)) w hwr
    -- Helper: any walk `q` in `layoutSuffix L i` whose support stays in `S₁` lifts to `layoutSuffix
    -- L₁ i₁`!
    have hlift_S₁ : ∀ {a b : layoutSuffix L i}
        (q : (G.toSimpleGraph.induce (layoutSuffix L i)).Walk a b)
        (hq : ∀ w ∈ q.support, w.1 ∈ S₁),
        ((induce G S₁).toSimpleGraph.induce (layoutSuffix L₁ i₁)).Reachable
          ⟨⟨a.1, hq a q.start_mem_support⟩, mem_layoutSuffix_iff.mpr (by
            have haS : i.1 ≤ (fromV a.1).1 := mem_layoutSuffix_iff.mp a.2
            change i.1 ≤ (L₁.symm _).1
            simpa [fromV, hq a q.start_mem_support] using haS)⟩
          ⟨⟨b.1, hq b q.end_mem_support⟩, mem_layoutSuffix_iff.mpr (by
            have hbS : i.1 ≤ (fromV b.1).1 := mem_layoutSuffix_iff.mp b.2
            change i.1 ≤ (L₁.symm _).1
            simpa [fromV, hq b q.end_mem_support] using hbS)⟩ := by
      intro a b q hq
      exact lift_walk_induce q hq fun w hw ↦ mem_layoutSuffix_iff.mpr (by
        have hwS : i.1 ≤ (fromV w.1).1 := mem_layoutSuffix_iff.mp w.2
        change i.1 ≤ (L₁.symm _).1
        simpa [fromV, hq w hw] using hwS)
    by_cases hvC₁ : (⟨v, hv1⟩ : S₁) ∈ C₁
    · have hcomp_eq : layoutComp G L i = (Subtype.val '' C₁) ∪ S₂ := by
        ext z
        simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_union, Set.mem_image]
        constructor
        · rintro ⟨hzS, ⟨p⟩⟩
          by_cases hz2 : z ∈ S₂
          · exact Or.inr hz2
          · left
            have hz1 : z ∈ S₁ := (hunion.symm ▸ Set.mem_univ z).resolve_right hz2
            have hz_suf1 : i₁ ≤ L₁.symm ⟨z, hz1⟩ := by
              change i.1 ≤ (fromV z).1 at hzS; change i.1 ≤ (L₁.symm _).1
              simpa [fromV, hz1] using hzS
            refine ⟨⟨z, hz1⟩, mem_layoutComp_iff.mpr ⟨mem_layoutSuffix_iff.mpr hz_suf1, ?_⟩, rfl⟩
            by_cases hvp : ∃ w ∈ p.support, w.1 = v
            · obtain ⟨v_suf, hvp_mem, hv_eq⟩ := hvp
              have hv_rev : v_suf ∈ p.reverse.support := by
                rw [SimpleGraph.Walk.support_reverse]; exact List.mem_reverse.mpr hvp_mem
              let r := (p.reverse.takeUntil v_suf hv_rev).toPath
              have hr_in1 : ∀ w ∈ r.1.support, w.1 ∈ S₁ :=
                hpath_to_v_in1 r.1 r.2.support_nodup hz1 hv_eq
              have hreach_zv :
                  ((induce G S₁).toSimpleGraph.induce (layoutSuffix L₁ i₁)).Reachable
                    ⟨⟨z, hz1⟩, mem_layoutSuffix_iff.mpr hz_suf1⟩
                    ⟨⟨v, hv1⟩, (mem_layoutComp_iff.mp hvC₁).1⟩ :=
                reachable_of_eq rfl (Subtype.ext (Subtype.ext hv_eq.symm)) (hlift_S₁ r.1 hr_in1)
              exact (mem_layoutComp_iff.mp hvC₁).2.trans hreach_zv.symm
            · push Not at hvp
              have hp_in1 : ∀ w ∈ p.support, w.1 ∈ S₁ :=
                hwalk_no_v_in1 p (by dsimp only; rw [hLi]; exact (L₁ i₁).2) hvp
              exact reachable_of_eq (Subtype.ext (Subtype.ext hLi.symm)) rfl (hlift_S₁ p hp_in1)
        · rintro (⟨⟨z, hz1⟩, hzC₁, rfl⟩ | hz2)
          · have hzS : i ≤ L.symm z := by
              change i.1 ≤ (fromV z).1; simp only [fromV, hz1, ↓reduceDIte]
              exact mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hzC₁).1
            refine ⟨hzS, ?_⟩
            obtain ⟨p⟩ := (mem_layoutComp_iff.mp hzC₁).2
            let emb : (induce G S₁).toSimpleGraph.induce (layoutSuffix L₁ i₁) →g
                G.toSimpleGraph.induce (layoutSuffix L i) :=
              ⟨fun w ↦ ⟨w.1.1, mem_layoutSuffix_iff.mpr (by
                  change i.1 ≤ (fromV w.1.1).1; simp only [fromV, w.1.2, ↓reduceDIte]
                  exact mem_layoutSuffix_iff.mp w.2)⟩,
               fun hab ↦ by rw [induce_toSimpleGraph] at hab; exact hab⟩
            exact reachable_of_eq (Subtype.ext hLi) rfl ⟨p.map emb⟩
          · have hS₂_suf : ∀ w : S₂, w.1 ∈ layoutSuffix L i := fun w ↦ by
              rw [mem_layoutSuffix_iff]
              change i.1 ≤ (fromV w.1).1
              by_cases hw1 : w.1 ∈ S₁
              · have hwv : w.1 = v := by
                  have : w.1 ∈ S₁ ∩ S₂ := ⟨hw1, w.2⟩; rw [hinter] at this; exact this
                simp only [fromV, hw1, ↓reduceDIte]
                have h := mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hvC₁).1
                have heq : (⟨w.1, hw1⟩ : S₁) = ⟨v, hv1⟩ := Subtype.ext hwv
                rw [heq]; exact h
              · simp only [fromV, hw1, ↓reduceDIte]; omega
            refine ⟨mem_layoutSuffix_iff.mp (hS₂_suf ⟨z, hz2⟩), ?_⟩
            obtain ⟨p₁⟩ := (mem_layoutComp_iff.mp hvC₁).2
            let emb₁ : (induce G S₁).toSimpleGraph.induce (layoutSuffix L₁ i₁) →g
                G.toSimpleGraph.induce (layoutSuffix L i) :=
              ⟨fun w ↦ ⟨w.1.1, mem_layoutSuffix_iff.mpr (by
                  change i.1 ≤ (fromV w.1.1).1; simp only [fromV, w.1.2, ↓reduceDIte]
                  exact mem_layoutSuffix_iff.mp w.2)⟩,
               fun hab ↦ by rw [induce_toSimpleGraph] at hab; exact hab⟩
            have hreach_v : (G.toSimpleGraph.induce (layoutSuffix L i)).Reachable
                ⟨L i, self_mem_layoutSuffix L i⟩ ⟨v, hS₂_suf ⟨v, hv2⟩⟩ :=
              reachable_of_eq (Subtype.ext hLi) rfl ⟨p₁.map emb₁⟩
            let emb₂ : G.toSimpleGraph.induce S₂ →g G.toSimpleGraph.induce (layoutSuffix L i) :=
              ⟨fun w ↦ ⟨w.1, hS₂_suf w⟩, fun hab ↦ hab⟩
            exact hreach_v.trans ((hconn₂ ⟨v, hv2⟩ ⟨z, hz2⟩).map emb₂)
      rw [hcomp_eq]
      have hcard : (edgeCut G ((Subtype.val '' C₁) ∪ S₂)).ncard ≤
          (edgeCut (induce G S₁) C₁).ncard := by
        have himg : edgeCut G ((Subtype.val '' C₁) ∪ S₂) ⊆
            Subtype.val '' edgeCut (induce G S₁) C₁ := by
          intro e he
          rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
          have hb2 : b ∉ S₂ := fun hb2 ↦ hb (Or.inr hb2)
          have hb1 : b ∈ S₁ := (hunion.symm ▸ Set.mem_univ b).resolve_right hb2
          have hbv : b ≠ v := fun h ↦ hb2 (h ▸ hv2)
          have ha1 : a ∈ S₁ := by
            rcases ha with ⟨a₁, _, rfl⟩ | ha2
            · exact a₁.2
            · by_cases hav : a = v
              · exact hav ▸ hv1
              · have hab : G.Adj b a := (G.adj_iff).mpr
                  ⟨fun h ↦ hb2 (h ▸ ha2), e, hlink.symm.ends_eq⟩
                exact (hno b hb1 hbv a ha2 hav hab).elim
          have haC₁ : (⟨a, ha1⟩ : S₁) ∈ C₁ := by
            rcases ha with ⟨a₁, ha₁C, haeq⟩ | ha2
            · have heq : a₁ = ⟨a, ha1⟩ := Subtype.ext haeq; exact heq ▸ ha₁C
            · have hav : a = v := by
                have : a ∈ S₁ ∩ S₂ := ⟨ha1, ha2⟩; rw [hinter] at this; exact this
              have heq : (⟨v, hv1⟩ : S₁) = ⟨a, ha1⟩ := Subtype.ext hav.symm
              exact heq ▸ hvC₁
          have hmem : ∀ z ∈ G.ends e, z ∈ S₁ := fun z hz ↦ by
            rw [hlink.ends_eq, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact ha1
            · exact hb1
          refine ⟨⟨e, hmem⟩, mem_edgeCut_iff.mpr ⟨⟨a, ha1⟩, haC₁, ⟨b, hb1⟩,
            fun h ↦ hb (Or.inl ⟨⟨b, hb1⟩, h, rfl⟩),
            (induce_isLink_iff G S₁ _ _ _).mpr hlink⟩, rfl⟩
        exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
      exact hcard.trans (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC _ L₁) i₁).trans hcost₁)
    · -- Case 2: `v ∉ C₁`: `layoutComp G L i = Subtype.val '' C₁`!
      have hcomp_eq : layoutComp G L i = Subtype.val '' C₁ := by
        ext z
        simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_image]
        constructor
        · rintro ⟨hzS, ⟨p⟩⟩
          -- `p` cannot visit `v` (otherwise taking a simple path to `v` stays in `S₁` and puts `v ∈
          -- C₁`)!
          have hp_nov : ∀ w ∈ p.support, w.1 ≠ v := by
            intro w hw hwv
            let r := (p.takeUntil w hw).toPath
            have hr_in1 : ∀ u ∈ r.1.support, u.1 ∈ S₁ :=
              hpath_to_v_in1 r.1 r.2.support_nodup (by dsimp only; rw [hLi]; exact (L₁ i₁).2) hwv
            have hreach := hlift_S₁ r.1 hr_in1
            have hv_suf1 : (⟨v, hv1⟩ : S₁) ∈ layoutSuffix L₁ i₁ := by
              have hwS : i.1 ≤ (fromV w.1).1 := mem_layoutSuffix_iff.mp w.2
              simp only [fromV, hr_in1 w r.1.end_mem_support, ↓reduceDIte] at hwS
              have heq : (⟨w.1, hr_in1 w r.1.end_mem_support⟩ : S₁) = ⟨v, hv1⟩ := Subtype.ext hwv
              exact mem_layoutSuffix_iff.mpr (heq ▸ hwS)
            have hv_in : (⟨v, hv1⟩ : S₁) ∈ C₁ := mem_layoutComp_iff.mpr
              ⟨hv_suf1, reachable_of_eq (Subtype.ext (Subtype.ext hLi.symm))
                (Subtype.ext (Subtype.ext hwv.symm)) hreach⟩
            exact hvC₁ hv_in
          have hp_in1 : ∀ w ∈ p.support, w.1 ∈ S₁ :=
            hwalk_no_v_in1 p (by dsimp only; rw [hLi]; exact (L₁ i₁).2) hp_nov
          have hz1 : z ∈ S₁ := hp_in1 ⟨z, mem_layoutSuffix_iff.mpr hzS⟩ p.end_mem_support
          have hz_suf1 : i₁ ≤ L₁.symm ⟨z, hz1⟩ := by
            change i.1 ≤ (fromV z).1 at hzS; change i.1 ≤ (L₁.symm _).1
            simpa [fromV, hz1] using hzS
          exact ⟨⟨z, hz1⟩, mem_layoutComp_iff.mpr ⟨mem_layoutSuffix_iff.mpr hz_suf1,
            reachable_of_eq (Subtype.ext (Subtype.ext hLi.symm)) rfl (hlift_S₁ p hp_in1)⟩, rfl⟩
        · rintro ⟨⟨z, hz1⟩, hzC₁, rfl⟩
          have hzS : i ≤ L.symm z := by
            change i.1 ≤ (fromV z).1; simp only [fromV, hz1, ↓reduceDIte]
            exact mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hzC₁).1
          refine ⟨hzS, ?_⟩
          obtain ⟨p⟩ := (mem_layoutComp_iff.mp hzC₁).2
          let emb : (induce G S₁).toSimpleGraph.induce (layoutSuffix L₁ i₁) →g
              G.toSimpleGraph.induce (layoutSuffix L i) :=
            ⟨fun w ↦ ⟨w.1.1, mem_layoutSuffix_iff.mpr (by
                change i.1 ≤ (fromV w.1.1).1; simp only [fromV, w.1.2, ↓reduceDIte]
                exact mem_layoutSuffix_iff.mp w.2)⟩,
             fun hab ↦ by rw [induce_toSimpleGraph] at hab; exact hab⟩
          exact reachable_of_eq (Subtype.ext hLi) rfl ⟨p.map emb⟩
      rw [hcomp_eq]
      have hcard : (edgeCut G (Subtype.val '' C₁)).ncard ≤ (edgeCut (induce G S₁) C₁).ncard := by
        have himg : edgeCut G (Subtype.val '' C₁) ⊆ Subtype.val '' edgeCut (induce G S₁) C₁ := by
          intro e he
          rcases mem_edgeCut_iff.mp he with ⟨a, ⟨a₁, ha₁, rfl⟩, b, hb, hlink⟩
          have hav : a₁.1 ≠ v := fun h ↦ hvC₁ ((Subtype.ext h : a₁ = ⟨v, hv1⟩) ▸ ha₁)
          have hb1 : b ∈ S₁ := by
            rcases hunion.symm ▸ Set.mem_univ b with hb1 | hb2
            · exact hb1
            · by_cases hbv : b = v
              · exact hbv ▸ hv1
              · have hab : G.Adj a₁.1 b := (G.adj_iff).mpr
                  ⟨fun h ↦ hb ⟨a₁, ha₁, h⟩, e, hlink.ends_eq⟩
                exact (hno a₁.1 a₁.2 hav b hb2 hbv hab).elim
          have hmem : ∀ z ∈ G.ends e, z ∈ S₁ := fun z hz ↦ by
            rw [hlink.ends_eq, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact a₁.2
            · exact hb1
          refine ⟨⟨e, hmem⟩, mem_edgeCut_iff.mpr ⟨a₁, ha₁, ⟨b, hb1⟩,
            fun h ↦ hb ⟨⟨b, hb1⟩, h, rfl⟩, (induce_isLink_iff G S₁ _ _ _).mpr hlink⟩, rfl⟩
        exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
      exact hcard.trans (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC _ L₁) i₁).trans hcost₁)
  · -- `n₁ ≤ i`: `layoutSuffix L i ⊆ S₂ \ {v}`, identical to `layoutComp (induce G S₂) L₂ i₂`!
    let i₂ : Fin n₂ := ⟨i.1 - n₁ + 1, by omega⟩
    have hLi : L i = (L₂ i₂).1 := by change toV i = _; simp [toV, hi, i₂]
    have hcomp_eq : layoutComp G L i = Subtype.val '' layoutComp (induce G S₂) L₂ i₂ := by
      ext z
      simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_image]
      constructor
      · rintro ⟨hzS, ⟨p⟩⟩
        have hz1 : z ∉ S₁ := fun hz1 ↦ by
          change i.1 ≤ (fromV z).1 at hzS; simp only [fromV, hz1, ↓reduceDIte] at hzS
          have := (L₁.symm ⟨z, hz1⟩).isLt; omega
        have hz2 : z ∈ S₂ := (hunion.symm ▸ Set.mem_univ z).resolve_left hz1
        have hzi2 : i₂ ≤ L₂.symm ⟨z, hz2⟩ := by
          have hne0 := hS₂_ne0 z hz1 hz2
          change i.1 ≤ (fromV z).1 at hzS; simp only [fromV, hz1, ↓reduceDIte] at hzS
          change i.1 - n₁ + 1 ≤ (L₂.symm ⟨z, hz2⟩).1; omega
        refine ⟨⟨z, hz2⟩, ⟨hzi2, ?_⟩, rfl⟩
        have hS_in2 : ∀ w : layoutSuffix L i, w.1 ∉ S₁ ∧ w.1 ∈ S₂ := fun w ↦ by
          have hw1 : w.1 ∉ S₁ := fun hw1 ↦ by
            have hwS : i.1 ≤ (fromV w.1).1 := mem_layoutSuffix_iff.mp w.2
            simp only [fromV, hw1, ↓reduceDIte] at hwS
            have := (L₁.symm ⟨w.1, hw1⟩).isLt; omega
          exact ⟨hw1, (hunion.symm ▸ Set.mem_univ w.1).resolve_left hw1⟩
        have hT : ∀ w (_ : w ∈ p.support), (⟨w.1, (hS_in2 w).2⟩ : S₂) ∈ layoutSuffix L₂ i₂ := by
          intro w _
          have hw1 := (hS_in2 w).1
          have hw2 := (hS_in2 w).2
          have hne0 := hS₂_ne0 w.1 hw1 hw2
          have hwS : i.1 ≤ (fromV w.1).1 := mem_layoutSuffix_iff.mp w.2
          simp only [fromV, hw1, ↓reduceDIte] at hwS
          exact mem_layoutSuffix_iff.mpr (show i.1 - n₁ + 1 ≤ (L₂.symm ⟨w.1, hw2⟩).1 by omega)
        exact reachable_of_eq (Subtype.ext (Subtype.ext hLi.symm)) rfl
          (lift_walk_induce p (fun w _ ↦ (hS_in2 w).2) hT)
      · rintro ⟨⟨z, hz2⟩, ⟨hzi2, ⟨p⟩⟩, rfl⟩
        have hz1 : z ∉ S₁ := by
          have hpos : 0 < (L₂.symm ⟨z, hz2⟩).1 := by
            change i.1 - n₁ + 1 ≤ (L₂.symm ⟨z, hz2⟩).1 at hzi2; omega
          have h := hL₂_ne_S₁ (L₂.symm ⟨z, hz2⟩) hpos
          simpa using h
        have hzS : i ≤ L.symm z := by
          change i.1 ≤ (fromV z).1; simp only [fromV, hz1, ↓reduceDIte]
          change i.1 - n₁ + 1 ≤ (L₂.symm ⟨z, hz2⟩).1 at hzi2; omega
        refine ⟨hzS, ?_⟩
        let emb : (induce G S₂).toSimpleGraph.induce (layoutSuffix L₂ i₂) →g
            G.toSimpleGraph.induce (layoutSuffix L i) :=
          ⟨fun w ↦ ⟨w.1.1, mem_layoutSuffix_iff.mpr (by
              have hle : i.1 - n₁ + 1 ≤ (L₂.symm w.1).1 := mem_layoutSuffix_iff.mp w.2
              have hw1 : w.1.1 ∉ S₁ := by
                have h := hL₂_ne_S₁ (L₂.symm w.1) (by omega); simpa using h
              change i.1 ≤ (fromV w.1.1).1; simp only [fromV, hw1, ↓reduceDIte]
              rw [show (⟨w.1.1, _⟩ : S₂) = w.1 from rfl]; omega)⟩,
           fun hab ↦ by rw [induce_toSimpleGraph] at hab; exact hab⟩
        exact reachable_of_eq (Subtype.ext hLi) rfl ⟨p.map emb⟩
    rw [hcomp_eq]
    have hcard : (edgeCut G (Subtype.val '' layoutComp (induce G S₂) L₂ i₂)).ncard ≤
        (edgeCut (induce G S₂) (layoutComp (induce G S₂) L₂ i₂)).ncard := by
      let C₂ := layoutComp (induce G S₂) L₂ i₂
      have himg : edgeCut G (Subtype.val '' C₂) ⊆ Subtype.val '' edgeCut (induce G S₂) C₂ := by
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨a, ⟨a₂, ha₂, rfl⟩, b, hb, hlink⟩
        have ha1 : a₂.1 ∉ S₁ := by
          have hle : i.1 - n₁ + 1 ≤ (L₂.symm a₂).1 :=
            mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp ha₂).1
          have h := hL₂_ne_S₁ (L₂.symm a₂) (by omega); simpa using h
        have hav : a₂.1 ≠ v := fun h ↦ ha1 (h ▸ hv1)
        have hb2 : b ∈ S₂ := by
          rcases hunion.symm ▸ Set.mem_univ b with hb1 | hb2
          · by_cases hbv : b = v
            · exact hbv ▸ hv2
            · have hab : G.Adj b a₂.1 := (G.adj_iff).mpr
                ⟨fun h ↦ hb ⟨a₂, ha₂, h.symm⟩, e, hlink.symm.ends_eq⟩
              exact (hno b hb1 hbv a₂.1 a₂.2 hav hab).elim
          · exact hb2
        have hmem : ∀ z ∈ G.ends e, z ∈ S₂ := fun z hz ↦ by
          rw [hlink.ends_eq, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact a₂.2
          · exact hb2
        refine ⟨⟨e, hmem⟩, mem_edgeCut_iff.mpr ⟨a₂, ha₂, ⟨b, hb2⟩,
          fun h ↦ hb ⟨⟨b, hb2⟩, h, rfl⟩, (induce_isLink_iff G S₂ _ _ _).mpr hlink⟩, rfl⟩
      exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    exact hcard.trans (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC _ L₂) i₂).trans hcost₂)

end GluingSteps

/-! ### 3. General Block Gluing Theorems -/

section MainGluing

/-- **General Block Gluing Lemma**: if every block `B` of a finite loopless multigraph `G`
satisfies `rootedEtw (induce G B) x ≤ M` for every `x ∈ B`, then `rootedEtw G x ≤ M` for every
`x : V`. -/
theorem rootedEtw_le_of_forall_isBlock {V E : Type*} [Finite V] [Finite E]
    {G : Multigraph V E} (hG : G.IsLoopless) {M : ℕ}
    (hB : ∀ B : Set V, G.toSimpleGraph.IsBlock B → ∀ x : B, rootedEtw (induce G B) x ≤ M)
    (x : V) : rootedEtw G x ≤ M := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type _} {F : Type _} [Finite W] [Finite F]
      (H : Multigraph W F), Nat.card W = n → H.IsLoopless →
      (∀ B : Set W, H.toSimpleGraph.IsBlock B → ∀ y : B, rootedEtw (induce H B) y ≤ M) →
      ∀ y : W, rootedEtw H y ≤ M from
    hmain (Nat.card V) G rfl hG hB x
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W F _ _ H hn hH hHB y
    classical
    by_cases hconn : H.toSimpleGraph.Connected
    · by_cases hcut : ∃ v : W, H.toSimpleGraph.IsCutVertex v
      · obtain ⟨v, hv_cut⟩ := hcut
        rcases SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv_cut with
          ⟨u, w, huv, hwv, _, hsep⟩
        let A : Set W := {z : W | z ≠ v ∧ ∃ p : H.toSimpleGraph.Walk u z, v ∉ p.support}
        have huA : u ∈ A := ⟨huv, SimpleGraph.Walk.nil, by simp [huv.symm]⟩
        have hvA : v ∉ A := fun h ↦ h.1 rfl
        have hwA : w ∉ A := fun ⟨_, p, hp⟩ ↦ hp (hsep p)
        let S₁ : Set W := insert v A
        let S₂ : Set W := Aᶜ
        have hunion : S₁ ∪ S₂ = Set.univ := by
          ext z; simp only [S₁, S₂, Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff,
            Set.mem_univ, iff_true]; tauto
        have hinter : S₁ ∩ S₂ = {v} := by
          ext z; simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hzA, hznA⟩
            · rfl
            · exact (hznA hzA).elim
          · rintro rfl; exact ⟨Or.inl rfl, hvA⟩
        have hno : ∀ a ∈ S₁, a ≠ v → ∀ b ∈ S₂, b ≠ v → ¬ H.Adj a b := by
          intro a ha hav b hb hbv hadj
          have haA : a ∈ A := ha.resolve_left hav
          obtain ⟨_, p, hp⟩ := haA
          have hpb : ∃ q : H.toSimpleGraph.Walk u b, v ∉ q.support :=
            ⟨p.concat ((Multigraph.toSimpleGraph_adj _).mpr hadj), by
              rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
              push Not; exact ⟨hp, hbv.symm⟩⟩
          exact hb ⟨hbv, hpb⟩
        have hconn1 : (H.toSimpleGraph.induce S₁).Connected := by
          refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
            ⟨⟨v, Or.inl rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
          by_cases hzv : z = v
          · exact reachable_of_eq rfl (Subtype.ext hzv) (Reachable.refl _)
          · obtain ⟨p⟩ := hconn z v
            let r := p.toPath
            have hr_in1 : ∀ t ∈ r.1.support, t ∈ S₁ := by
              have hstep : ∀ {a b : W} (q : H.toSimpleGraph.Walk a b),
                  q.support.Nodup → a ∈ A → b = v → ∀ t ∈ q.support, t ∈ S₁ := by
                intro a b q hnd ha hb
                induction q with
                | nil =>
                  intro t ht
                  simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ Or.inr ha
                | @cons a1 a2 c ha12 rest ih =>
                  have ha1_not : a1 ∉ rest.support := (List.nodup_cons.mp hnd).1
                  have ha1v : a1 ≠ v := fun h ↦ ha1_not ((h.trans hb.symm) ▸ rest.end_mem_support)
                  intro t ht
                  rcases List.mem_cons.mp ht with rfl | htr
                  · exact Or.inr ha
                  · by_cases ha2v : a2 = v
                    · cases rest with
                      | nil =>
                        have ht2 : t = a2 := by simpa using htr
                        exact ht2 ▸ ha2v ▸ Or.inl rfl
                      | cons _ r1 =>
                        exfalso
                        have hnd2 := (List.nodup_cons.mp hnd).2
                        exact (List.nodup_cons.mp hnd2).1
                          ((ha2v.trans hb.symm) ▸ r1.end_mem_support)
                    · have ha2A : a2 ∈ A := ⟨ha2v, ha.2.choose.concat ha12, by
                        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
                        push Not; exact ⟨ha.2.choose_spec, Ne.symm ha2v⟩⟩
                      exact ih (List.nodup_cons.mp hnd).2 ha2A hb t htr
              exact hstep r.1 r.2.support_nodup (hz.resolve_left hzv) rfl
            exact ⟨(r.1.induce S₁ hr_in1).reverse⟩
        have hconn2 : (H.toSimpleGraph.induce S₂).Connected := by
          refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
            ⟨⟨v, hvA⟩, fun ⟨z, hz⟩ ↦ ?_⟩
          by_cases hzv : z = v
          · exact reachable_of_eq rfl (Subtype.ext hzv) (Reachable.refl _)
          · obtain ⟨p⟩ := hconn z v
            let r := p.toPath
            have hr_in2 : ∀ t ∈ r.1.support, t ∈ S₂ := by
              have hstep : ∀ {a b : W} (q : H.toSimpleGraph.Walk a b),
                  q.support.Nodup → a ∈ S₂ → b = v → ∀ t ∈ q.support, t ∈ S₂ := by
                intro a b q hnd ha hb
                induction q with
                | nil =>
                  intro t ht
                  simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ ha
                | @cons a1 a2 c ha12 rest ih =>
                  have ha1_not : a1 ∉ rest.support := (List.nodup_cons.mp hnd).1
                  have ha1v : a1 ≠ v := fun h ↦ ha1_not ((h.trans hb.symm) ▸ rest.end_mem_support)
                  intro t ht
                  rcases List.mem_cons.mp ht with rfl | htr
                  · exact ha
                  · have ha2_in2 : a2 ∈ S₂ := fun ha2A ↦
                      hno a2 (Or.inr ha2A) ha2A.1 a1 ha ha1v
                        ((Multigraph.toSimpleGraph_adj _).mp ha12.symm)
                    exact ih (List.nodup_cons.mp hnd).2 ha2_in2 hb t htr
              exact hstep r.1 r.2.support_nodup hz rfl
            exact ⟨(r.1.induce S₂ hr_in2).reverse⟩
        have hblock_lift : ∀ (S : Set W) (T : Set W),
            S ∪ T = Set.univ → S ∩ T = {v} →
            (∀ a ∈ S, a ≠ v → ∀ b ∈ T, b ≠ v → ¬ H.Adj a b) →
            (H.toSimpleGraph.induce S).Connected → (∃ z ∈ S, z ≠ v) →
            ∀ B : Set S, (induce H S).toSimpleGraph.IsBlock B →
            ∀ z : B, rootedEtw (induce (induce H S) B) z ≤ M := by
          intro S T hST hSTi hnoST hconnS ⟨z₀, hz₀S, hz₀v⟩ B hBisB z
          let B' : Set W := Subtype.val '' B
          let isoB : (H.toSimpleGraph.induce S).induce B ≃g H.toSimpleGraph.induce B' :=
            { toFun := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
              invFun := fun b ↦ ⟨b.2.choose, b.2.choose_spec.1⟩
              left_inv := fun a ↦ by
                apply Subtype.ext; apply Subtype.ext
                exact (⟨a.1, a.2, rfl⟩ : ∃ x ∈ B, x.1 = a.1.1).choose_spec.2
              right_inv := fun b ↦ Subtype.ext b.2.choose_spec.2
              map_rel_iff' := Iff.rfl }
          have hB'_conn : (H.toSimpleGraph.induce B').Connected := by
            have hBc := hBisB.connected; rw [induce_toSimpleGraph] at hBc
            exact isoB.connected_iff.mp hBc
          have hB'_cut : ∀ a : B', ¬ (H.toSimpleGraph.induce B').IsCutVertex a := by
            intro a ha
            have hBnc := hBisB.not_isCutVertex (isoB.symm a); rw [induce_toSimpleGraph] at hBnc
            exact hBnc ((isoB.isCutVertex_iff (v := isoB.symm a)).mp (by
              rw [isoB.apply_symm_apply]; exact ha))
          obtain ⟨C, hCisB, hB'C⟩ := SimpleGraph.exists_isBlock_superset hB'_conn hB'_cut
          have hCS : C ⊆ S := by
            intro c hcC
            by_contra hcS
            have hcT : c ∈ T := (hST.symm ▸ Set.mem_univ c).resolve_left hcS
            have hcv : c ≠ v := fun h ↦ hcS (h ▸ (hSTi.symm ▸ Set.mem_singleton v).1)
            have hB_nontriv : B.Nontrivial := by
              obtain ⟨b₀, hb₀B⟩ := hBisB.nonempty
              refine hBisB.nontrivial_of_not_isIsolated hb₀B fun hiso ↦ ?_
              have hvS : v ∈ S := (hSTi.symm ▸ Set.mem_singleton v).1
              have hother : ∃ w' : S, w' ≠ b₀ := by
                by_cases h : b₀.1 = v
                · exact ⟨⟨z₀, hz₀S⟩, fun heq ↦ hz₀v (congrArg Subtype.val heq |>.trans h)⟩
                · exact ⟨⟨v, hvS⟩, fun heq ↦ h (congrArg Subtype.val heq).symm⟩
              obtain ⟨w', hw'⟩ := hother
              obtain ⟨p⟩ := hconnS b₀ w'
              cases p with
              | nil => exact hw' rfl
              | @cons _ w1 _ hadj _ =>
                have hadj' : (induce H S).toSimpleGraph.Adj b₀ w1 := by
                  rw [induce_toSimpleGraph]; exact hadj
                exact hiso w1 hadj'
            obtain ⟨a₁, ha₁B, a₂, ha₂B, ha₁₂⟩ := hB_nontriv
            have ha_ex : ∃ a ∈ B', a ≠ v := by
              by_cases h1 : a₁.1 = v
              · exact ⟨a₂.1, ⟨a₂, ha₂B, rfl⟩, fun h2 ↦ ha₁₂ (Subtype.ext (h1.trans h2.symm))⟩
              · exact ⟨a₁.1, ⟨a₁, ha₁B, rfl⟩, h1⟩
            obtain ⟨a, haB', hav⟩ := ha_ex
            have haS : a ∈ S := by rcases haB' with ⟨a', _, rfl⟩; exact a'.2
            have haC : a ∈ C := hB'C haB'
            have hsepC : ∀ p : (H.toSimpleGraph.induce C).Walk ⟨a, haC⟩ ⟨c, hcC⟩,
                ∃ hvC : v ∈ C, (⟨v, hvC⟩ : C) ∈ p.support := fun p ↦ by
              let q := p.map ⟨Subtype.val, fun h ↦ h⟩
              obtain ⟨x1, ⟨hx1S, hx1v⟩, x2, hx2n, hx2s, hx12⟩ :=
                walk_exists_exit_edge (A := S \ {v}) q ⟨haS, hav⟩ (fun h ↦ hcS h.1)
              have hx2v : x2 = v := by
                by_contra hne
                rcases hST.symm ▸ Set.mem_univ x2 with h2S | h2T
                · exact hx2n ⟨h2S, hne⟩
                · exact hnoST x1 hx1S hx1v x2 h2T hne ((Multigraph.toSimpleGraph_adj _).mp hx12)
              rw [SimpleGraph.Walk.support_map] at hx2s
              rcases List.mem_map.mp hx2s with ⟨w', hw's, hw'eq⟩
              have hvC : v ∈ C := hx2v ▸ hw'eq ▸ w'.2
              have heq : w' = ⟨v, hvC⟩ := Subtype.ext (hw'eq.trans hx2v)
              exact ⟨hvC, heq ▸ hw's⟩
            obtain ⟨p₀⟩ := hCisB.connected ⟨a, haC⟩ ⟨c, hcC⟩
            obtain ⟨hvC, _⟩ := hsepC p₀
            have hv_cutC : (H.toSimpleGraph.induce C).IsCutVertex ⟨v, hvC⟩ := by
              rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
              refine ⟨⟨a, haC⟩, ⟨c, hcC⟩, fun h ↦ hav (congrArg Subtype.val h),
                fun h ↦ hcv (congrArg Subtype.val h), hCisB.connected _ _, fun p ↦ ?_⟩
              obtain ⟨_, hpv⟩ := hsepC p; exact hpv
            exact hCisB.not_isCutVertex ⟨v, hvC⟩ hv_cutC
          have hBC_eq : B' = C := by
            let C_sub : Set S := {a : S | a.1 ∈ C}
            let isoC : (H.toSimpleGraph.induce S).induce C_sub ≃g H.toSimpleGraph.induce C :=
              { toFun := fun a ↦ ⟨a.1.1, a.2⟩
                invFun := fun b ↦ ⟨⟨b.1, hCS b.2⟩, b.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            have hBeq := hBisB.eq_of_subset
              (by rw [induce_toSimpleGraph]; exact isoC.connected_iff.mpr hCisB.connected)
              (fun a ha ↦ by
                rw [induce_toSimpleGraph] at ha
                exact hCisB.not_isCutVertex (isoC a) (isoC.isCutVertex_iff.mpr ha))
              (fun a ha ↦ hB'C ⟨a, ha, rfl⟩)
            ext c; exact ⟨fun hc ↦ hB'C hc, fun hc ↦ ⟨⟨c, hCS hc⟩, hBeq.symm ▸ hc, rfl⟩⟩
          rw [← iso_rootedEtw_eq (induceInduceIso H S B) z]
          exact hHB B' (hBC_eq ▸ hCisB) _
        have hcard1 : Nat.card S₁ < n := by
          rw [← hn, Nat.card_coe_set_eq]
          have hss : S₁ ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h ↦
            hwA ((h.symm ▸ Set.mem_univ w).resolve_left hwv)
          simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
        have hcard2 : Nat.card S₂ < n := by
          rw [← hn, Nat.card_coe_set_eq]
          have hss : S₂ ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h ↦
            (h.symm ▸ Set.mem_univ u) huA
          simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
        have hIH1 : ∀ z : S₁, rootedEtw (induce H S₁) z ≤ M :=
          ih (Nat.card S₁) hcard1 (induce H S₁) rfl (induce_isLoopless H S₁ hH)
            (hblock_lift S₁ S₂ hunion hinter hno hconn1 ⟨u, Or.inr huA, huv⟩)
        have hIH2 : ∀ z : S₂, rootedEtw (induce H S₂) z ≤ M :=
          ih (Nat.card S₂) hcard2 (induce H S₂) rfl (induce_isLoopless H S₂ hH)
            (hblock_lift S₂ S₁ (Set.union_comm S₁ S₂ ▸ hunion) (Set.inter_comm S₁ S₂ ▸ hinter)
              (fun a ha hav b hb hbv hadj ↦ hno b hb hbv a ha hav hadj.symm)
              hconn2 ⟨w, hwA, hwv⟩)
        by_cases hy1 : y ∈ S₁
        · exact rootedEtw_of_cutVertex_split hunion hinter hno hconn2 hy1 (hIH1 ⟨y, hy1⟩)
            (hIH2 ⟨v, hvA⟩)
        · have hy2 : y ∈ S₂ := (hunion.symm ▸ Set.mem_univ y).resolve_left hy1
          exact rootedEtw_of_cutVertex_split (Set.union_comm S₁ S₂ ▸ hunion)
            (Set.inter_comm S₁ S₂ ▸ hinter)
            (fun a ha hav b hb hbv hadj ↦ hno b hb hbv a ha hav hadj.symm)
            hconn1 hy2 (hIH2 ⟨y, hy2⟩) (hIH1 ⟨v, Or.inl rfl⟩)
      · push Not at hcut
        have huniv_block : H.toSimpleGraph.IsBlock Set.univ := by
          rw [SimpleGraph.isBlock_iff]
          let isoU : H.toSimpleGraph.induce Set.univ ≃g H.toSimpleGraph :=
            { toEquiv := Equiv.Set.univ W, map_rel_iff' := Iff.rfl }
          refine ⟨isoU.connected_iff.mpr hconn, fun v hv ↦ hcut v.1 (isoU.isCutVertex_iff.mpr hv),
            fun C _ _ hsub ↦ (Set.univ_subset_iff.mp hsub).symm⟩
        have h1 := hHB Set.univ huniv_block ⟨y, Set.mem_univ y⟩
        have h2 := iso_rootedEtw_eq (induceUnivIso H) ⟨y, Set.mem_univ y⟩
        exact h2 ▸ h1
    · let S₁ : Set W := {z : W | H.toSimpleGraph.Reachable y z}
      let S₂ : Set W := S₁ᶜ
      have hy1 : y ∈ S₁ := Reachable.refl y
      have hS₂_ne : S₂.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        apply hconn
        refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨y, fun z ↦ ?_⟩
        by_contra hz
        have : z ∈ S₂ := hz
        rw [hempty] at this; exact this
      have hunion : S₁ ∪ S₂ = Set.univ := Set.union_compl_self S₁
      have hdisj : Disjoint S₁ S₂ := disjoint_compl_right
      have hno : ∀ a ∈ S₁, ∀ b ∈ S₂, ¬ H.Adj a b := fun a ha b hb hadj ↦
        hb (ha.trans ((Multigraph.toSimpleGraph_adj _).mpr hadj).reachable)
      have hblock_comp : ∀ (S : Set W), (∀ a ∈ S, ∀ b ∉ S, ¬ H.Adj a b) →
          ∀ B : Set S, (induce H S).toSimpleGraph.IsBlock B →
          ∀ z : B, rootedEtw (induce (induce H S) B) z ≤ M := by
        intro S hnoS B hBisB z
        let B' : Set W := Subtype.val '' B
        let isoB : (H.toSimpleGraph.induce S).induce B ≃g H.toSimpleGraph.induce B' :=
          { toFun := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
            invFun := fun b ↦ ⟨b.2.choose, b.2.choose_spec.1⟩
            left_inv := fun a ↦ by
              apply Subtype.ext; apply Subtype.ext
              exact (⟨a.1, a.2, rfl⟩ : ∃ x ∈ B, x.1 = a.1.1).choose_spec.2
            right_inv := fun b ↦ Subtype.ext b.2.choose_spec.2
            map_rel_iff' := Iff.rfl }
        have hB'_conn : (H.toSimpleGraph.induce B').Connected := by
          have hBc := hBisB.connected; rw [induce_toSimpleGraph] at hBc
          exact isoB.connected_iff.mp hBc
        have hB'_cut : ∀ a : B', ¬ (H.toSimpleGraph.induce B').IsCutVertex a := by
          intro a ha
          have hBnc := hBisB.not_isCutVertex (isoB.symm a); rw [induce_toSimpleGraph] at hBnc
          exact hBnc ((isoB.isCutVertex_iff (v := isoB.symm a)).mp (by
            rw [isoB.apply_symm_apply]; exact ha))
        obtain ⟨C, hCisB, hB'C⟩ := SimpleGraph.exists_isBlock_superset hB'_conn hB'_cut
        have hCS : C ⊆ S := by
          intro c hcC
          by_contra hcS
          obtain ⟨b₀, hb₀B⟩ := hBisB.nonempty
          obtain ⟨p⟩ := hCisB.connected ⟨b₀.1, hB'C ⟨b₀, hb₀B, rfl⟩⟩ ⟨c, hcC⟩
          obtain ⟨a, haS, b, hbS, _, hab⟩ := walk_exists_exit_edge (p.map ⟨Subtype.val, fun h ↦ h⟩)
            b₀.2 hcS
          exact hnoS a haS b hbS ((Multigraph.toSimpleGraph_adj _).mp hab)
        have hBC_eq : B' = C := by
          let C_sub : Set S := {a : S | a.1 ∈ C}
          let isoC : (H.toSimpleGraph.induce S).induce C_sub ≃g H.toSimpleGraph.induce C :=
            { toFun := fun a ↦ ⟨a.1.1, a.2⟩
              invFun := fun b ↦ ⟨⟨b.1, hCS b.2⟩, b.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          have hBeq := hBisB.eq_of_subset
            (by rw [induce_toSimpleGraph]; exact isoC.connected_iff.mpr hCisB.connected)
            (fun a ha ↦ by
              rw [induce_toSimpleGraph] at ha
              exact hCisB.not_isCutVertex (isoC a) (isoC.isCutVertex_iff.mpr ha))
            (fun a ha ↦ hB'C ⟨a, ha, rfl⟩)
          ext c; exact ⟨fun hc ↦ hB'C hc, fun hc ↦ ⟨⟨c, hCS hc⟩, hBeq.symm ▸ hc, rfl⟩⟩
        rw [← iso_rootedEtw_eq (induceInduceIso H S B) z]
        exact hHB B' (hBC_eq ▸ hCisB) _
      have hcard1 : Nat.card S₁ < n := by
        rw [← hn, Nat.card_coe_set_eq]
        have hss : S₁ ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h ↦
          hS₂_ne.some_mem (h.symm ▸ Set.mem_univ _)
        simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
      have hcard2 : Nat.card S₂ < n := by
        rw [← hn, Nat.card_coe_set_eq]
        have hss : S₂ ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h ↦
          (h.symm ▸ Set.mem_univ y) hy1
        simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
      have h1 := ih (Nat.card S₁) hcard1 (induce H S₁) rfl (induce_isLoopless H S₁ hH)
        (hblock_comp S₁ fun a ha b hb ↦ hno a ha b hb) ⟨y, hy1⟩
      have h2 := ih (Nat.card S₂) hcard2 (induce H S₂) rfl (induce_isLoopless H S₂ hH)
        (hblock_comp S₂ fun a ha b hb hadj ↦ hno b (not_not.mp hb) a ha hadj.symm)
        ⟨hS₂_ne.some, hS₂_ne.some_mem⟩
      exact rootedEtw_of_disjoint_union hunion hdisj hno hy1 hS₂_ne h1 h2

/-- Unrooted corollary of the General Block Gluing Lemma: if every block `B` of `G` satisfies
`∀ x : B, rootedEtw (induce G B) x ≤ M`, then `etw G ≤ M` (including empty graphs). -/
theorem etw_le_of_forall_isBlock {V E : Type*} [Finite V] [Finite E]
    {G : Multigraph V E} (hG : G.IsLoopless) {M : ℕ}
    (hB : ∀ B : Set V, G.toSimpleGraph.IsBlock B → ∀ x : B, rootedEtw (induce G B) x ≤ M) :
    etw G ≤ M := by
  by_cases hV : Nonempty V
  · obtain ⟨x⟩ := hV
    exact (etw_le_rootedEtw G x).trans (rootedEtw_le_of_forall_isBlock hG hB x)
  · rw [etw_le_iff]
    let e : Fin 0 ≃ V :=
      ⟨fun i ↦ i.elim0, fun v ↦ (hV ⟨v⟩).elim, fun i ↦ i.elim0, fun v ↦ (hV ⟨v⟩).elim⟩
    exact hasEtwLe_iff.mpr ⟨0, e, layoutCost_le_iff.mpr fun i ↦ i.elim0⟩

end MainGluing

end Papers.arxiv_2112_07524
