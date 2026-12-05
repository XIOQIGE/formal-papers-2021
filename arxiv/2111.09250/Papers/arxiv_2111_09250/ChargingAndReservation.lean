module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.MiddleIntersections

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Charging Lemma, Excess-Edge Persistence, and Edge Reservation

Combinatorial lemmas from Section 6 (`psdness.tex:254-326, 1947-1954`) and Appendix B
(`appendix-norm-bounds.tex:281-325`) of `arXiv:2111.09250`:

- `exists_bfs_forest_edges`: spanning-forest edge selector on any vertex subset.
- `intersection_charging_lemma` (`lem:intersection-charging`, `psdness.tex:254-326`).
- `excess_edges_stay` (`lem:excess-edges-stay`, `psdness.tex:1947-1954`).
- `middle_reservation_exists` (`prop:middle-reservation`, `appendix-norm-bounds.tex:285-295`).
- `middleIntersection_reservation_exists` (`appendix-norm-bounds.tex:297-302`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph

/-! ### Spanning-forest edge selector -/

/-- Helper: any walk staying in `W` from `a ∉ R` to `b ∈ R` crosses an edge from `W \ R` to `R`. -/
private lemma walk_cross_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W R : Finset V} {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ W)
    (ha : a ∉ R) (hb : b ∈ R) :
    ∃ u ∈ W \ R, ∃ w ∈ R, G.Adj u w := by
  induction p with
  | nil => exact (ha hb).elim
  | @cons a c b hac p' ih =>
    by_cases hc : c ∈ R
    · exact ⟨a, Finset.mem_sdiff.mpr ⟨hp a (SimpleGraph.Walk.start_mem_support _), ha⟩,
        c, hc, hac⟩
    · exact ih (fun x hx ↦ hp x (List.mem_cons_of_mem a hx)) hc hb

/-- Spanning-forest edge selector: if every vertex of `W` reaches `R ⊆ W` via a walk staying in
`W`, then there is a subset `F` of at most `|W \ R|` edges of `G` inside `W` (none wholly inside
`R`) under which every vertex of `W` still reaches `R` staying in `W`. -/
theorem exists_bfs_forest_edges {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (W R : Finset V) (hRW : R ⊆ W)
    (hreach : ∀ v ∈ W, ∃ r ∈ R, ∃ p : G.Walk v r, ∀ x ∈ p.support, x ∈ W) :
    ∃ F : Finset (Sym2 V),
      (∀ e ∈ F, e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ W) ∧ ¬ ∀ x ∈ e, x ∈ R) ∧
      F.card ≤ (W \ R).card ∧
      ∀ v ∈ W, ∃ r ∈ R, ∃ p : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Walk v r,
        ∀ x ∈ p.support, x ∈ W := by
  suffices hmain : ∀ m : ℕ, ∀ R : Finset V, R ⊆ W → (W \ R).card = m →
      (∀ v ∈ W, ∃ r ∈ R, ∃ p : G.Walk v r, ∀ x ∈ p.support, x ∈ W) →
      ∃ F : Finset (Sym2 V),
        (∀ e ∈ F, e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ W) ∧ ¬ ∀ x ∈ e, x ∈ R) ∧
        F.card ≤ (W \ R).card ∧
        ∀ v ∈ W, ∃ r ∈ R, ∃ p : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Walk v r,
          ∀ x ∈ p.support, x ∈ W by
    exact hmain (W \ R).card R hRW rfl hreach
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro R hRW hm hreachR
    by_cases hempty : W \ R = ∅
    · refine ⟨∅, by simp, by simp, fun v hv ↦ ?_⟩
      have hvR : v ∈ R := by
        by_contra hnot
        exact Finset.notMem_empty v (hempty ▸ Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
      exact ⟨v, hvR, SimpleGraph.Walk.nil, fun x hx ↦ by simpa [show x = v by simpa using hx]⟩
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨hv₀W, hv₀notR⟩ := Finset.mem_sdiff.mp hv₀
      obtain ⟨r₀, hr₀, p₀, hp₀⟩ := hreachR v₀ hv₀W
      obtain ⟨u, hu, w, hwR, huw⟩ := walk_cross_edge p₀ hp₀ hv₀notR hr₀
      obtain ⟨huW, hunotR⟩ := Finset.mem_sdiff.mp hu
      let R' : Finset V := insert u R
      have hR'W : R' ⊆ W := Finset.insert_subset huW hRW
      have hsdiff_eq : W \ R = insert u (W \ R') := by
        ext x
        simp only [R', Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · intro ⟨hxW, hxR⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hxW, fun h ↦ h.elim hxu hxR⟩
        · rintro (rfl | ⟨hxW, hxR'⟩)
          · exact ⟨huW, hunotR⟩
          · exact ⟨hxW, fun hxR ↦ hxR' (Or.inr hxR)⟩
      have hunot : u ∉ W \ R' := by simp [R']
      have hcard' : (W \ R').card + 1 = m := by
        rw [← hm, hsdiff_eq, Finset.card_insert_of_notMem hunot]
      have hreachR' : ∀ v ∈ W, ∃ r ∈ R', ∃ p : G.Walk v r, ∀ x ∈ p.support, x ∈ W := by
        intro v hv
        obtain ⟨r, hr, p, hp⟩ := hreachR v hv
        exact ⟨r, Finset.mem_insert_of_mem hr, p, hp⟩
      obtain ⟨F', hF'prop, hF'card, hF'reach⟩ := ih (W \ R').card (by omega) R' hR'W rfl hreachR'
      let F : Finset (Sym2 V) := insert s(u, w) F'
      refine ⟨F, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · refine ⟨huw, ?_, ?_⟩
          · intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact huW
            · exact hRW hwR
          · intro hall
            exact hunotR (hall u (Sym2.mem_mk_left u w))
        · obtain ⟨h1, h2, h3⟩ := hF'prop e he'
          exact ⟨h1, h2, fun hall ↦ h3 fun x hx ↦ Finset.mem_insert_of_mem (hall x hx)⟩
      · calc F.card ≤ F'.card + 1 := Finset.card_insert_le _ _
          _ ≤ (W \ R').card + 1 := Nat.add_le_add_right hF'card 1
          _ = (W \ R).card := by omega
      · intro v hv
        obtain ⟨r', hr', p', hp'⟩ := hF'reach v hv
        let hom : SimpleGraph.fromEdgeSet (F' : Set (Sym2 V)) →g
            SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) :=
          ⟨id, fun ⟨hmem, hne⟩ ↦ ⟨Finset.mem_insert_of_mem hmem, hne⟩⟩
        let pF : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Walk v r' := p'.map hom
        have hpF_W : ∀ x ∈ pF.support, x ∈ W := fun x hx ↦
          hp' x (by simpa [pF, hom, SimpleGraph.Walk.support_map] using hx)
        rcases Finset.mem_insert.mp hr' with hru | hrR
        · have hadjF : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj r' w :=
            hru.symm ▸ ⟨Finset.mem_insert_self _ _, huw.ne⟩
          refine ⟨w, hwR, pF.append (SimpleGraph.Walk.cons hadjF SimpleGraph.Walk.nil), ?_⟩
          intro x hx
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · exact hpF_W x hx1
          · have hx2' : x = w := by simpa using hx2
            exact hx2' ▸ hRW hwR
        · exact ⟨r', hrR, pF, hpF_W⟩

/-! ### Intersection Charging Lemma (`lem:intersection-charging`, `psdness.tex:254-326`) -/

/-- **Lemma (`lem:intersection-charging`, `psdness.tex:254-326`)**:
for any ribbon `R` in which every vertex reaches both `R.A` and `R.B`, any simple linearization
edge subset `E_β ⊆ R.edgeSupport` with phantom edge set `E_ph = R.edgeSupport \ E_β`, and any
vertex separator `S ⊆ R.V` between `R.A` and `R.B` in `R.withEdges E_β`,
`|E_β \ E(S)| + 2 |E_ph| ≥ |R.V \ S| + |I_β|`,
where `I_β = {v ∈ R.V \ (R.A ∪ R.B) | deg_{E_β}(v) = 0}`. -/
theorem intersection_charging_lemma {n : ℕ} (R : Ribbon n)
    (hconn : ∀ v ∈ R.V,
      (∃ u ∈ R.A, R.simpleGraph.Reachable v u) ∧ (∃ w ∈ R.B, R.simpleGraph.Reachable v w))
    {E_β : Finset (NonDiagEdge n)} (hEβ : E_β ⊆ R.edgeSupport)
    {S : Finset (Fin n)} (_hSV : S ⊆ R.V)
    (hSsep : IsVertexSep (R.withEdges E_β hEβ).simpleGraph R.A R.B S) :
    let β := R.withEdges E_β hEβ
    let I_β := @Finset.filter _ (fun v ↦ ∀ u : Fin n, ¬ β.simpleGraph.Adj v u)
      (Classical.decPred _) (R.V \ (R.A ∪ R.B))
    (R.V \ S).card + I_β.card ≤
      (E_β.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).card + 2 * (R.edgeSupport \ E_β).card := by
  classical
  intro β I_β
  have hmemI : ∀ {v}, v ∈ I_β ↔ v ∈ R.V \ (R.A ∪ R.B) ∧ ∀ u : Fin n, ¬ β.simpleGraph.Adj v u :=
    fun {v} ↦ @Finset.mem_filter _ _ (Classical.decPred _) _ v
  let graphOf : Finset (NonDiagEdge n) → SimpleGraph (Fin n) := fun F ↦
    { Adj := fun u v ↦ ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ E_β ∪ F
      symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using he⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  let compOf : Finset (NonDiagEdge n) → Fin n → Finset (Fin n) := fun F v ↦
    R.V.filter fun w ↦ (graphOf F).Reachable v w
  let deficit : Finset (Fin n) → ℕ := fun C ↦
    (if (C ∩ R.A).Nonempty then 0 else 1) + (if (C ∩ R.B).Nonempty then 0 else 1)
  let Inv : Finset (NonDiagEdge n) → Prop := fun F ↦
    ∀ v ∈ R.V,
      let C := compOf F v
      (C \ S).card + (I_β ∩ C).card ≤
        (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ S).card +
          2 * (F.filter fun e ↦ ∀ x ∈ e.1, x ∈ C).card + deficit C
  have hcomp_eq : ∀ {F : Finset (NonDiagEdge n)} {u v : Fin n},
      (graphOf F).Reachable u v → compOf F u = compOf F v := fun {F u v} huv ↦ by
    ext w
    simp only [compOf, Finset.mem_filter]
    exact ⟨fun ⟨hw, huw⟩ ↦ ⟨hw, huv.symm.trans huw⟩, fun ⟨hw, hvw⟩ ↦ ⟨hw, huv.trans hvw⟩⟩
  have hcomp_mem : ∀ {F : Finset (NonDiagEdge n)} {v : Fin n}, v ∈ R.V → v ∈ compOf F v :=
    fun {F v} hv ↦ Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.rfl⟩
  have hbase : Inv ∅ := by
    intro v hvV
    dsimp only
    set C := compOf ∅ v
    have hvC : v ∈ C := hcomp_mem hvV
    have hgraph0 : graphOf ∅ = β.simpleGraph := by
      ext a b
      simp only [graphOf, β, Ribbon.withEdges_E, Ribbon.simpleGraph_adj, Finset.union_empty]
      rfl
    by_cases hsingle : C = {v}
    · by_cases hvI : v ∈ I_β
      · have hnotA : v ∉ R.A := fun ha ↦
          (Finset.mem_sdiff.mp (hmemI.mp hvI).1).2 (Finset.mem_union_left _ ha)
        have hnotB : v ∉ R.B := fun hb ↦
          (Finset.mem_sdiff.mp (hmemI.mp hvI).1).2 (Finset.mem_union_right _ hb)
        have hdef : deficit C = 2 := by
          simp only [deficit, hsingle, Finset.singleton_inter_of_notMem hnotA,
            Finset.singleton_inter_of_notMem hnotB, Finset.not_nonempty_empty, ↓reduceIte]
        have h1 : (C \ S).card ≤ 1 := by
          rw [hsingle]
          exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton v)
        have h2 : (I_β ∩ C).card ≤ 1 := by
          rw [hsingle]
          exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton v)
        omega
      · have hI0 : I_β ∩ C = ∅ := by rw [hsingle, Finset.inter_singleton_of_notMem hvI]
        by_cases hCS : (C \ S).card = 0
        · rw [hCS, hI0, Finset.card_empty]; omega
        · have hvnotS : v ∉ S := fun hvS ↦ hCS (by rw [hsingle]; simp [hvS])
          have hnotBoth : ¬ (v ∈ R.A ∧ v ∈ R.B) := fun ⟨ha, hb⟩ ↦ by
            obtain ⟨x, hx, hxS⟩ := hSsep v ha v hb SimpleGraph.Walk.nil
            exact hvnotS ((by simpa using hx : x = v) ▸ hxS)
          have hdef_ge1 : 1 ≤ deficit C := by
            simp only [deficit, hsingle]
            by_cases ha : v ∈ R.A
            · have hb : v ∉ R.B := fun hb ↦ hnotBoth ⟨ha, hb⟩
              simp [Finset.singleton_inter_of_notMem hb]
            · simp [Finset.singleton_inter_of_notMem ha]
          have h1 : (C \ S).card ≤ 1 := by
            rw [hsingle]
            exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_singleton v)
          rw [hI0, Finset.card_empty]; omega
    · have hC_ge2 : 2 ≤ C.card := by
        have hpos : 0 < C.card := Finset.card_pos.mpr ⟨v, hvC⟩
        by_contra hlt
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
        exact hsingle ((Finset.mem_singleton.mp (hu ▸ hvC)) ▸ hu)
      have hI0 : I_β ∩ C = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxI hxC
        obtain ⟨y, hyC, hyx⟩ := Finset.exists_mem_ne (show 1 < C.card by omega) x
        have hrx : β.simpleGraph.Reachable x y := by
          rw [← hgraph0]
          exact ((Finset.mem_filter.mp hxC).2.symm).trans (Finset.mem_filter.mp hyC).2
        refine hrx.elim fun w ↦ ?_
        cases w with
        | nil => exact hyx rfl
        | @cons _ z _ hxz _ => exact (hmemI.mp hxI).2 z hxz
      have hbfs_C : ∀ (Roots : Finset (Fin n)), Roots ⊆ C → Roots.Nonempty →
          (C \ Roots).card ≤
            (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ Roots).card := by
        intro Roots hRC hRne
        let G_C : SimpleGraph C :=
          { Adj := fun a b ↦ β.simpleGraph.Adj a.1 b.1
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
        let Roots_C : Finset C := Finset.univ.filter fun a : C ↦ a.1 ∈ Roots
        have hreach_C : ∀ a : C, a ∉ Roots_C → ∃ r ∈ Roots_C, G_C.Reachable a r := by
          intro a _
          obtain ⟨r0, hr0⟩ := hRne
          have har : β.simpleGraph.Reachable a.1 r0 := by
            rw [← hgraph0]
            exact ((Finset.mem_filter.mp a.2).2.symm).trans (Finset.mem_filter.mp (hRC hr0)).2
          refine ⟨⟨r0, hRC hr0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩, ?_⟩
          refine har.elim fun w ↦ ?_
          have hlift_C : ∀ {x y : Fin n} (p : β.simpleGraph.Walk x y) (hx : x ∈ C) (hy : y ∈ C),
              G_C.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y p
            induction p with
            | nil => intro hx hy; exact SimpleGraph.Reachable.rfl
            | @cons x z y hxz _ ih =>
              intro hx hy
              have hxzE : ⟨s(x, z), Sym2.mk_isDiag_iff.not.mpr (Ribbon.simpleGraph_adj.mp hxz).1⟩ ∈
                  E_β := by
                have := (Ribbon.simpleGraph_adj.mp hxz).2
                simpa [β] using this
              have hzV : z ∈ R.V :=
                R.hE _ (Multiset.mem_toFinset.mp (hEβ hxzE)) z (Sym2.mem_mk_right x z)
              have hzC : z ∈ C := Finset.mem_filter.mpr
                ⟨hzV, (Finset.mem_filter.mp hx).2.trans (hgraph0 ▸ hxz.reachable)⟩
              exact (SimpleGraph.Adj.reachable (G := G_C) hxz).trans (ih hzC hy)
          exact hlift_C w a.2 (hRC hr0)
        have h1 := card_edges_outside_ge_card_compl G_C Roots_C hreach_C
        have hcard_lhs : (C \ Roots).card = (Finset.univ \ Roots_C).card := by
          refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_sdiff.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, Roots_C, Finset.mem_filter, true_and]
            exact (Finset.mem_sdiff.mp hx).2
          · intro x₁ _ x₂ _ hEq; exact congrArg Subtype.val hEq
          · intro a ha
            simp only [Finset.mem_sdiff, Finset.mem_univ, Roots_C, Finset.mem_filter,
              true_and] at ha
            exact ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩, rfl⟩
        rw [hcard_lhs]
        refine h1.trans ?_
        have hsub_img : (edgesOutside G_C Roots_C).image (Sym2.map Subtype.val) ⊆
            (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ Roots).image Subtype.val := by
          intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          obtain ⟨hedg, hnot⟩ := mem_edgesOutside.mp he'
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : β.simpleGraph.Adj a.1 b.1 := hedg
            obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hab
            have hmemE : ⟨s(a.1, b.1), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E_β := by
              simpa [β] using hmem
            refine Finset.mem_image.mpr ⟨⟨s(a.1, b.1), Sym2.mk_isDiag_iff.not.mpr hne⟩, ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨hmemE, ?_, ?_⟩
            · intro x hx
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact a.2
              · exact b.2
            · intro hall
              apply hnot
              intro z hz
              simp only [Roots_C, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact hall _ (Sym2.mem_mk_left _ _)
              · exact hall _ (Sym2.mem_mk_right _ _)
        calc (edgesOutside G_C Roots_C).card
            = ((edgesOutside G_C Roots_C).image (Sym2.map Subtype.val)).card :=
              (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
          _ ≤ ((E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ Roots).image
                Subtype.val).card := Finset.card_le_card hsub_img
          _ ≤ _ := Finset.card_image_le
      by_cases hCSne : (C ∩ S).Nonempty
      · have hle := hbfs_C (C ∩ S) Finset.inter_subset_left hCSne
        have hCsdiff : C \ (C ∩ S) = C \ S := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hfilt : (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ C ∩ S) =
            (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ S) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨he, hC, hnot⟩ ↦ ⟨he, hC, fun hS ↦ hnot fun x hx ↦ ⟨hC x hx, hS x hx⟩⟩,
            fun ⟨he, hC, hnot⟩ ↦ ⟨he, hC, fun hCS ↦ hnot fun x hx ↦ (hCS x hx).2⟩⟩
        rw [hCsdiff, hfilt] at hle
        rw [hI0, Finset.card_empty]
        omega
      · have hCSempty : C ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCSne
        have hnotBoth : ¬ ((C ∩ R.A).Nonempty ∧ (C ∩ R.B).Nonempty) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          obtain ⟨haC, haA⟩ := Finset.mem_inter.mp ha
          obtain ⟨hbC, hbB⟩ := Finset.mem_inter.mp hb
          have hab : β.simpleGraph.Reachable a b := by
            rw [← hgraph0]
            exact ((Finset.mem_filter.mp haC).2.symm).trans (Finset.mem_filter.mp hbC).2
          refine hab.elim fun w ↦ ?_
          obtain ⟨x, hx, hxS⟩ := hSsep a haA b hbB w
          have hxC : x ∈ C := by
            have hax : β.simpleGraph.Reachable a x := ⟨w.takeUntil x hx⟩
            have hxV : x ∈ R.V := by
              have hwV : ∀ z ∈ w.support, z ∈ R.V :=
                Ribbon.walk_mem_V β (R.hA haA) w
              exact hwV x hx
            exact Finset.mem_filter.mpr
              ⟨hxV, (Finset.mem_filter.mp haC).2.trans (hgraph0 ▸ hax)⟩
          exact Finset.notMem_empty x (hCSempty ▸ Finset.mem_inter.mpr ⟨hxC, hxS⟩)
        have hdef_ge1 : 1 ≤ deficit C := by
          simp only [deficit]
          by_cases hA : (C ∩ R.A).Nonempty
          · have hB : ¬ (C ∩ R.B).Nonempty := fun hB ↦ hnotBoth ⟨hA, hB⟩
            simp [hA, hB]
          · simp [hA]
        have hle := hbfs_C {v} (Finset.singleton_subset_iff.mpr hvC) (Finset.singleton_nonempty v)
        have hCsdiff_v : (C \ {v}).card + 1 = C.card := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvC)
          rw [Finset.card_singleton] at h
          exact h
        have hCS_eq : C \ S = C := by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
          exact hCSempty
        have hfilt_sub : (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ ({v} : Finset _))
            ⊆ (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ S) := by
          intro e he
          obtain ⟨heβ, hC, _⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨heβ, hC, fun hallS ↦ ?_⟩
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ x y =>
            have hxC : x ∈ C := hC x (Sym2.mem_mk_left x y)
            have hxS : x ∈ S := hallS x (Sym2.mem_mk_left x y)
            exact Finset.notMem_empty x (hCSempty ▸ Finset.mem_inter.mpr ⟨hxC, hxS⟩)
        have hle' := hle.trans (Finset.card_le_card hfilt_sub)
        rw [hCS_eq, hI0, Finset.card_empty]
        omega
  -- Inductive step on `F ⊆ R.edgeSupport \ E_β`
  have hind : ∀ F : Finset (NonDiagEdge n), F ⊆ R.edgeSupport \ E_β → Inv F := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact hbase
    | @insert e₀ F he₀not ih =>
      intro hFsub
      have hFsub' : F ⊆ R.edgeSupport \ E_β :=
        (Finset.subset_insert e₀ F).trans hFsub
      have hInvF : Inv F := ih hFsub'
      have he₀mem : e₀ ∈ R.edgeSupport \ E_β := hFsub (Finset.mem_insert_self e₀ F)
      have he₀R : e₀ ∈ R.E := Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp he₀mem).1
      rcases e₀ with ⟨s₀, hs₀⟩
      induction s₀ using Sym2.ind with
      | _ a b =>
        set e₀' : NonDiagEdge n := ⟨s(a, b), hs₀⟩
        have hab_ne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs₀
        have haV : a ∈ R.V := R.hE e₀' he₀R a (Sym2.mem_mk_left a b)
        have hbV : b ∈ R.V := R.hE e₀' he₀R b (Sym2.mem_mk_right a b)
        have hadj_step : ∀ x y : Fin n, (graphOf (insert e₀' F)).Adj x y ↔
            (graphOf F).Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          intro x y
          simp only [graphOf, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨hxy, hE | heq | hF⟩
            · exact Or.inl ⟨hxy, Or.inl hE⟩
            · have : s(x, y) = s(a, b) := congrArg Subtype.val heq
              exact Or.inr (Sym2.eq_iff.mp this)
            · exact Or.inl ⟨hxy, Or.inr hF⟩
          · rintro (⟨hxy, hE | hF⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hxy, Or.inl hE⟩
            · exact ⟨hxy, Or.inr (Or.inr hF)⟩
            · exact ⟨hab_ne, Or.inr (Or.inl rfl)⟩
            · exact ⟨hab_ne.symm, Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))⟩
        have hreach_mono : ∀ {x y : Fin n}, (graphOf F).Reachable x y →
            (graphOf (insert e₀' F)).Reachable x y :=
          SimpleGraph.Reachable.mono (fun x y h ↦ (hadj_step x y).mpr (Or.inl h))
        have hreach_char : ∀ {x y : Fin n}, (graphOf (insert e₀' F)).Reachable x y ↔
            (graphOf F).Reachable x y ∨
              ((graphOf F).Reachable x a ∧ (graphOf F).Reachable b y) ∨
              ((graphOf F).Reachable x b ∧ (graphOf F).Reachable a y) := by
          intro x y
          constructor
          · intro hr
            refine hr.elim fun w ↦ ?_
            have haux : ∀ {u v : Fin n} (p : (graphOf (insert e₀' F)).Walk u v),
                (graphOf F).Reachable u v ∨
                  ((graphOf F).Reachable u a ∧ (graphOf F).Reachable b v) ∨
                  ((graphOf F).Reachable u b ∧ (graphOf F).Reachable a v) := by
              intro u v p
              induction p with
              | nil => exact Or.inl SimpleGraph.Reachable.rfl
              | @cons u z v huz _ ihp =>
                rcases (hadj_step u z).mp huz with hFuz | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases ihp with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl (hFuz.reachable.trans h1)
                  · exact Or.inr (Or.inl ⟨hFuz.reachable.trans h1, h2⟩)
                  · exact Or.inr (Or.inr ⟨hFuz.reachable.trans h1, h2⟩)
                · rcases ihp with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h1⟩)
                  · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h2⟩)
                  · exact Or.inl h2
                · rcases ihp with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h1⟩)
                  · exact Or.inl h2
                  · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h2⟩)
            exact haux w
          · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hreach_mono h1
            · exact (hreach_mono h1).trans
                (((hadj_step a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))).reachable.trans
                  (hreach_mono h2))
            · exact (hreach_mono h1).trans
                (((hadj_step b a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))).reachable.trans
                  (hreach_mono h2))
        by_cases hab_reach : (graphOf F).Reachable a b
        · -- Same component: components unchanged, `F` only grows
          intro v hvV
          have hcomp_same : compOf (insert e₀' F) v = compOf F v := by
            ext w
            simp only [compOf, Finset.mem_filter, hreach_char]
            exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, by
              rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h1
              · exact h1.trans (hab_reach.trans h2)
              · exact h1.trans (hab_reach.symm.trans h2)⟩,
              fun ⟨hw, h⟩ ↦ ⟨hw, Or.inl h⟩⟩
          rw [hcomp_same]
          have hle_F : (F.filter fun e ↦ ∀ x ∈ e.1, x ∈ compOf F v).card ≤
              ((insert e₀' F).filter fun e ↦ ∀ x ∈ e.1, x ∈ compOf F v).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀' F))
          have hv_inv := hInvF v hvV
          omega
        · -- Distinct components `C_a` and `C_b` merge into `C_a ∪ C_b`
          set Ca := compOf F a
          set Cb := compOf F b
          have hdisj_ab : Disjoint Ca Cb := by
            rw [Finset.disjoint_left]
            intro x hxa hxb
            exact hab_reach ((Finset.mem_filter.mp hxa).2.trans (Finset.mem_filter.mp hxb).2.symm)
          intro v hvV
          by_cases hv_ab : v ∈ Ca ∪ Cb
          · have hcomp_union : compOf (insert e₀' F) v = Ca ∪ Cb := by
              ext w
              simp only [compOf, Ca, Cb, Finset.mem_union, Finset.mem_filter, hreach_char]
              rcases Finset.mem_union.mp hv_ab with hva | hvb
              · have hrv : (graphOf F).Reachable a v := (Finset.mem_filter.mp hva).2
                constructor
                · rintro ⟨hwV, h1 | ⟨_, h2⟩ | ⟨_, h2⟩⟩
                  · exact Or.inl ⟨hwV, hrv.trans h1⟩
                  · exact Or.inr ⟨hwV, h2⟩
                  · exact Or.inl ⟨hwV, h2⟩
                · rintro (⟨hwV, haw⟩ | ⟨hwV, hbw⟩)
                  · exact ⟨hwV, Or.inl (hrv.symm.trans haw)⟩
                  · exact ⟨hwV, Or.inr (Or.inl ⟨hrv.symm, hbw⟩)⟩
              · have hrv : (graphOf F).Reachable b v := (Finset.mem_filter.mp hvb).2
                constructor
                · rintro ⟨hwV, h1 | ⟨_, h2⟩ | ⟨_, h2⟩⟩
                  · exact Or.inr ⟨hwV, hrv.trans h1⟩
                  · exact Or.inr ⟨hwV, h2⟩
                  · exact Or.inl ⟨hwV, h2⟩
                · rintro (⟨hwV, haw⟩ | ⟨hwV, hbw⟩)
                  · exact ⟨hwV, Or.inr (Or.inr ⟨hrv.symm, haw⟩)⟩
                  · exact ⟨hwV, Or.inl (hrv.symm.trans hbw)⟩
            rw [hcomp_union]
            have hCS_add : ((Ca ∪ Cb) \ S).card = (Ca \ S).card + (Cb \ S).card := by
              rw [Finset.union_sdiff_distrib]
              exact Finset.card_union_of_disjoint
                (hdisj_ab.mono Finset.sdiff_subset Finset.sdiff_subset)
            have hI_add : (I_β ∩ (Ca ∪ Cb)).card = (I_β ∩ Ca).card + (I_β ∩ Cb).card := by
              rw [Finset.inter_union_distrib_left]
              exact Finset.card_union_of_disjoint
                (hdisj_ab.mono Finset.inter_subset_right Finset.inter_subset_right)
            have hEβ_add :
                (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ Ca) ∧ ¬ ∀ x ∈ e.1, x ∈ S).card +
                (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ Cb) ∧ ¬ ∀ x ∈ e.1, x ∈ S).card ≤
                (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ Ca ∪ Cb) ∧ ¬ ∀ x ∈ e.1, x ∈ S).card := by
              have hdisjE : Disjoint
                  (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ Ca) ∧ ¬ ∀ x ∈ e.1, x ∈ S)
                  (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ Cb) ∧ ¬ ∀ x ∈ e.1, x ∈ S) := by
                rw [Finset.disjoint_left]
                intro e hea heb
                rcases e with ⟨s, hs⟩
                induction s using Sym2.ind with
                | _ x y =>
                  exact Finset.disjoint_left.mp hdisj_ab
                    ((Finset.mem_filter.mp hea).2.1 x (Sym2.mem_mk_left x y))
                    ((Finset.mem_filter.mp heb).2.1 x (Sym2.mem_mk_left x y))
              rw [← Finset.card_union_of_disjoint hdisjE]
              refine Finset.card_le_card fun e he ↦ ?_
              rcases Finset.mem_union.mp he with hea | heb
              · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hea
                exact Finset.mem_filter.mpr ⟨h1, fun x hx ↦ Finset.mem_union_left _ (h2 x hx), h3⟩
              · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp heb
                exact Finset.mem_filter.mpr ⟨h1, fun x hx ↦ Finset.mem_union_right _ (h2 x hx), h3⟩
            have hF_add :
                (F.filter fun e ↦ ∀ x ∈ e.1, x ∈ Ca).card +
                (F.filter fun e ↦ ∀ x ∈ e.1, x ∈ Cb).card + 1 ≤
                ((insert e₀' F).filter fun e ↦ ∀ x ∈ e.1, x ∈ Ca ∪ Cb).card := by
              set Fa := F.filter fun e ↦ ∀ x ∈ e.1, x ∈ Ca
              set Fb := F.filter fun e ↦ ∀ x ∈ e.1, x ∈ Cb
              have hdisjF : Disjoint Fa Fb := by
                rw [Finset.disjoint_left]
                intro e hea heb
                rcases e with ⟨s, hs⟩
                induction s using Sym2.ind with
                | _ x y =>
                  exact Finset.disjoint_left.mp hdisj_ab
                    ((Finset.mem_filter.mp hea).2 x (Sym2.mem_mk_left x y))
                    ((Finset.mem_filter.mp heb).2 x (Sym2.mem_mk_left x y))
              have he₀_not_union : e₀' ∉ Fa ∪ Fb := by
                intro h
                rcases Finset.mem_union.mp h with ha' | hb'
                · exact he₀not (Finset.mem_filter.mp ha').1
                · exact he₀not (Finset.mem_filter.mp hb').1
              have hsubF : insert e₀' (Fa ∪ Fb) ⊆
                  (insert e₀' F).filter fun e ↦ ∀ x ∈ e.1, x ∈ Ca ∪ Cb := by
                intro e he
                rcases Finset.mem_insert.mp he with rfl | heU
                · refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
                  rcases Sym2.mem_iff.mp hx with rfl | rfl
                  · exact Finset.mem_union_left _ (hcomp_mem haV)
                  · exact Finset.mem_union_right _ (hcomp_mem hbV)
                · rcases Finset.mem_union.mp heU with ha' | hb'
                  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha'
                    exact Finset.mem_filter.mpr
                      ⟨Finset.mem_insert_of_mem h1, fun x hx ↦ Finset.mem_union_left _ (h2 x hx)⟩
                  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb'
                    exact Finset.mem_filter.mpr
                      ⟨Finset.mem_insert_of_mem h1, fun x hx ↦ Finset.mem_union_right _ (h2 x hx)⟩
              have hc := Finset.card_le_card hsubF
              rw [Finset.card_insert_of_notMem he₀_not_union,
                Finset.card_union_of_disjoint hdisjF] at hc
              omega
            have hdef_sub : deficit Ca + deficit Cb ≤ deficit (Ca ∪ Cb) + 2 := by
              have hstep_set : ∀ T : Finset (Fin n),
                  (if (Ca ∩ T).Nonempty then 0 else 1) + (if (Cb ∩ T).Nonempty then 0 else 1) ≤
                  (if ((Ca ∪ Cb) ∩ T).Nonempty then 0 else 1) + 1 := by
                intro T
                simp only [Finset.union_inter_distrib_right, Finset.union_nonempty]
                by_cases h1 : (Ca ∩ T).Nonempty <;> by_cases h2 : (Cb ∩ T).Nonempty <;>
                  simp [h1, h2]
              have hA := hstep_set R.A
              have hB := hstep_set R.B
              simp only [deficit]
              omega
            have hIa := hInvF a haV
            have hIb := hInvF b hbV
            dsimp only at hIa hIb ⊢
            rw [hCS_add, hI_add]
            dsimp only [Ca, Cb] at hEβ_add hF_add hdef_sub ⊢
            omega
          · -- Vertex `v ∉ Ca ∪ Cb`: component unchanged!
            have hcomp_same : compOf (insert e₀' F) v = compOf F v := by
              ext w
              simp only [compOf, Finset.mem_filter, hreach_char]
              constructor
              · rintro ⟨hwV, h1 | ⟨h1, _⟩ | ⟨h1, _⟩⟩
                · exact ⟨hwV, h1⟩
                · exact (hv_ab (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hvV, h1.symm⟩))).elim
                · exact (hv_ab (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hvV, h1.symm⟩))).elim
              · exact fun ⟨hwV, h1⟩ ↦ ⟨hwV, Or.inl h1⟩
            rw [hcomp_same]
            have hle_F : (F.filter fun e ↦ ∀ x ∈ e.1, x ∈ compOf F v).card ≤
                ((insert e₀' F).filter fun e ↦ ∀ x ∈ e.1, x ∈ compOf F v).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀' F))
            have hv_inv := hInvF v hvV
            omega
  -- Instantiate at `F_all = R.edgeSupport \ E_β` and sum over connected components of `R`
  set F_all := R.edgeSupport \ E_β
  have hInvAll : Inv F_all := hind F_all (Finset.Subset.refl _)
  have hgraph_full : graphOf F_all = R.simpleGraph := by
    ext x y
    simp only [graphOf, Ribbon.simpleGraph_adj]
    have hU : E_β ∪ F_all = R.edgeSupport := Finset.union_sdiff_of_subset hEβ
    rw [hU]
    simp [Ribbon.edgeSupport_eq]
  have hdef_zero : ∀ v ∈ R.V, deficit (compOf F_all v) = 0 := by
    intro v hvV
    obtain ⟨⟨u, huA, hvu⟩, ⟨w, hwB, hvw⟩⟩ := hconn v hvV
    have hA : (compOf F_all v ∩ R.A).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨R.hA huA, hgraph_full.symm ▸ hvu⟩, huA⟩⟩
    have hB : (compOf F_all v ∩ R.B).Nonempty :=
      ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨R.hB hwB, hgraph_full.symm ▸ hvw⟩, hwB⟩⟩
    simp [deficit, hA, hB]
  let Comps : Finset (Finset (Fin n)) := R.V.image (compOf F_all)
  have hComps_disj : (Comps : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC₂
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (hcomp_eq ((Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hx2).2.symm))
  have hComps_cover : Comps.biUnion id = R.V := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Comps, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_filter.mp hx).1
    · intro hxV; exact ⟨compOf F_all x, ⟨x, hxV, rfl⟩, hcomp_mem hxV⟩
  have hsum_step : ∀ C ∈ Comps,
      (C \ S).card + (I_β ∩ C).card ≤
        (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ S).card +
          2 * (F_all.filter fun e ↦ ∀ x ∈ e.1, x ∈ C).card := by
    intro C hC
    obtain ⟨v, hvV, rfl⟩ := Finset.mem_image.mp hC
    have h := hInvAll v hvV
    dsimp only at h
    rw [hdef_zero v hvV, add_zero] at h
    exact h
  have hsum_all := Finset.sum_le_sum hsum_step
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hLHS1 : ∑ C ∈ Comps, (C \ S).card = (R.V \ S).card := by
    have hpd : (Comps : Set (Finset (Fin n))).PairwiseDisjoint (fun C ↦ C \ S) :=
      fun C₁ h₁ C₂ h₂ hne ↦
        (hComps_disj h₁ h₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [← Finset.card_biUnion hpd]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, ← hComps_cover, id_eq]
    exact ⟨fun ⟨C, hC, hxC, hxS⟩ ↦ ⟨⟨C, hC, hxC⟩, hxS⟩,
      fun ⟨⟨C, hC, hxC⟩, hxS⟩ ↦ ⟨C, hC, hxC, hxS⟩⟩
  have hLHS2 : ∑ C ∈ Comps, (I_β ∩ C).card = I_β.card := by
    have hpd : (Comps : Set (Finset (Fin n))).PairwiseDisjoint (fun C ↦ I_β ∩ C) :=
      fun C₁ h₁ C₂ h₂ hne ↦
        (hComps_disj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hpd]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hxI, _⟩; exact hxI
    · intro hxI
      have hxV : x ∈ R.V := (Finset.mem_sdiff.mp (hmemI.mp hxI).1).1
      rw [← hComps_cover] at hxV
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hxV
      exact ⟨C, hC, hxI, hxC⟩
  have hRHS1 : ∑ C ∈ Comps, (E_β.filter fun e ↦ (∀ x ∈ e.1, x ∈ C) ∧ ¬ ∀ x ∈ e.1, x ∈ S).card ≤
      (E_β.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨_, _, heC⟩ := Finset.mem_biUnion.mp he
      obtain ⟨heβ, _, hnotS⟩ := Finset.mem_filter.mp heC
      exact Finset.mem_filter.mpr ⟨heβ, hnotS⟩
    · intro C₁ h₁ C₂ h₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp (hComps_disj h₁ h₂ hne)
          ((Finset.mem_filter.mp he1).2.1 x (Sym2.mem_mk_left x y))
          ((Finset.mem_filter.mp he2).2.1 x (Sym2.mem_mk_left x y))
  have hRHS2 : ∑ C ∈ Comps, (F_all.filter fun e ↦ ∀ x ∈ e.1, x ∈ C).card ≤ F_all.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨_, _, heC⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp heC).1
    · intro C₁ h₁ C₂ h₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp (hComps_disj h₁ h₂ hne)
          ((Finset.mem_filter.mp he1).2 x (Sym2.mem_mk_left x y))
          ((Finset.mem_filter.mp he2).2 x (Sym2.mem_mk_left x y))
  omega

/-! ### Excess-Edge Persistence (`lem:excess-edges-stay`, `psdness.tex:1947-1954`) -/

/-- **Lemma (`lem:excess-edges-stay`, `psdness.tex:1947-1954`)**:
if a ribbon `T_P` has every vertex connected to `T_P.A ∪ T_P.B`, and contains a subgraph `(V₀, E₀)`
with `E₀ ⊆ T_P.edgeSupport`, then deleting a spanning forest of `(V₀, E₀)` preserves boundary
connectivity of `T_P`, giving `|E_unique(T_P)| - |V(T_P)| ≥ |E₀| - |V₀| - |T_P.A ∪ T_P.B|`. -/
theorem excess_edges_stay {n : ℕ} (T_P : Ribbon n)
    (hconn : ∀ v ∈ T_P.V, ∃ b ∈ T_P.A ∪ T_P.B, T_P.simpleGraph.Reachable v b)
    {V₀ : Finset (Fin n)} {E₀ : Finset (NonDiagEdge n)}
    (hE₀sub : E₀ ⊆ T_P.edgeSupport)
    (hE₀V : ∀ e ∈ E₀, ∀ x ∈ e.1, x ∈ V₀) :
    E₀.card + T_P.V.card ≤ T_P.edgeSupport.card + V₀.card + (T_P.A ∪ T_P.B).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hV : T_P.V = ∅ := Finset.eq_empty_of_isEmpty _
    have hE : E₀ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hV, hE]
  have _ : NeZero n := ⟨hn.ne'⟩
  -- Graph `G₀` formed by `E₀`
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ E₀
      symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using he⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  -- One root per connected component of `G₀` inside `V₀`
  let comp₀ : Fin n → Finset (Fin n) := fun v ↦ V₀.filter (G₀.Reachable v)
  let Comps₀ : Finset (Finset (Fin n)) := V₀.image comp₀
  have hcomp₀_ne : ∀ C ∈ Comps₀, C.Nonempty := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.rfl⟩⟩
  let rep : Finset (Fin n) → Fin n := fun C ↦
    if h : C.Nonempty then Classical.choose h else 0
  have hrep_mem : ∀ C ∈ Comps₀, rep C ∈ C := fun C hC ↦ by
    simp only [rep, hcomp₀_ne C hC, ↓reduceDIte]
    exact Classical.choose_spec (hcomp₀_ne C hC)
  let R₀ : Finset (Fin n) := Comps₀.image rep
  have hR₀V : R₀ ⊆ V₀ := by
    intro r hr
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.mem_filter.mp (hrep_mem _ hC)).1
  have hwalk₀_in_V₀ : ∀ {a b : Fin n} (p : G₀.Walk a b), a ∈ V₀ → ∀ x ∈ p.support, x ∈ V₀ := by
    intro a b p
    induction p with
    | @nil u => intro hu x hx; simpa [show x = u by simpa using hx] using hu
    | @cons a c b hac _ ih =>
      intro ha x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih (hE₀V _ hac.2 c (Sym2.mem_mk_right a c)) x hx
  have hreach₀ : ∀ v ∈ V₀, ∃ r ∈ R₀, ∃ p : G₀.Walk v r, ∀ x ∈ p.support, x ∈ V₀ := by
    intro v hv
    have hCv : comp₀ v ∈ Comps₀ := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hr_mem : rep (comp₀ v) ∈ comp₀ v := hrep_mem _ hCv
    have hvr : G₀.Reachable v (rep (comp₀ v)) := (Finset.mem_filter.mp hr_mem).2
    refine ⟨rep (comp₀ v), Finset.mem_image.mpr ⟨comp₀ v, hCv, rfl⟩, ?_⟩
    exact hvr.elim fun p ↦ ⟨p, hwalk₀_in_V₀ p hv⟩
  obtain ⟨F₀, hF₀prop, hF₀card, hF₀reach⟩ := exists_bfs_forest_edges G₀ V₀ R₀ hR₀V hreach₀
  -- Map `F₀` to `F₀_nd ⊆ E₀`
  let F₀_nd : Finset (NonDiagEdge n) := E₀.filter fun e ↦ e.1 ∈ F₀
  have hF₀_nd_sub : F₀_nd ⊆ E₀ := Finset.filter_subset _ _
  have hF₀_nd_card : F₀_nd.card ≤ V₀.card := by
    have hinj : F₀_nd.card ≤ F₀.card := by
      have hsub : F₀_nd.image Subtype.val ⊆ F₀ := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      calc F₀_nd.card = (F₀_nd.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ F₀.card := Finset.card_le_card hsub
    exact hinj.trans (hF₀card.trans (Finset.card_le_card Finset.sdiff_subset))
  -- Delete `X = E₀ \ F₀_nd` from `T_P.edgeSupport`
  let X : Finset (NonDiagEdge n) := E₀ \ F₀_nd
  have hXsub : X ⊆ T_P.edgeSupport := Finset.sdiff_subset.trans hE₀sub
  let E' : Finset (NonDiagEdge n) := T_P.edgeSupport \ X
  have hE'sub : E' ⊆ T_P.edgeSupport := Finset.sdiff_subset
  let T' := T_P.withEdges E' hE'sub
  -- Every edge in `F₀` is an edge of `T'`
  have hF₀_in_T' : ∀ {x y : Fin n},
      (SimpleGraph.fromEdgeSet (F₀ : Set (Sym2 (Fin n)))).Adj x y → T'.simpleGraph.Adj x y := by
    intro x y ⟨hmem, hne⟩
    have hadj₀ : G₀.Adj x y := (hF₀prop s(x, y) hmem).1
    have he₀ : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E₀ := hadj₀.2
    have heF : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ F₀_nd :=
      Finset.mem_filter.mpr ⟨he₀, hmem⟩
    have heE' : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E' :=
      Finset.mem_sdiff.mpr ⟨hE₀sub he₀, fun hX ↦ (Finset.mem_sdiff.mp hX).2 heF⟩
    rw [Ribbon.simpleGraph_adj]
    exact ⟨hne, by simpa [T'] using heE'⟩
  -- Every `G₀`-adjacent pair stays reachable in `T'` (via `rep (comp₀ x)`!)
  have hG₀_reach_T' : ∀ {x y : Fin n}, G₀.Adj x y → T'.simpleGraph.Reachable x y := by
    intro x y hxy
    have hxV : x ∈ V₀ := hE₀V _ hxy.2 x (Sym2.mem_mk_left x y)
    have hyV : y ∈ V₀ := hE₀V _ hxy.2 y (Sym2.mem_mk_right x y)
    obtain ⟨rx, hrxR, px, _⟩ := hF₀reach x hxV
    obtain ⟨ry, hryR, py, _⟩ := hF₀reach y hyV
    -- Both `rx` and `ry` lie in `R₀ ∩ comp₀ x`, which has only `rep (comp₀ x)`!
    have hF₀_le_G₀ : ∀ {u v : Fin n},
        (SimpleGraph.fromEdgeSet (F₀ : Set (Sym2 (Fin n)))).Adj u v → G₀.Adj u v :=
      fun h ↦ (hF₀prop _ h.1).1
    have hcomp_eq : ∀ {u v : Fin n}, G₀.Reachable u v → comp₀ u = comp₀ v := fun huv ↦ by
      ext z; simp only [comp₀, Finset.mem_filter]
      exact ⟨fun ⟨hz, huz⟩ ↦ ⟨hz, huv.symm.trans huz⟩, fun ⟨hz, hvz⟩ ↦ ⟨hz, huv.trans hvz⟩⟩
    have hrx_eq : rx = rep (comp₀ x) := by
      obtain ⟨Cx, hCx, rfl⟩ := Finset.mem_image.mp hrxR
      obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp hCx
      have h1 : G₀.Reachable x (rep (comp₀ ux)) :=
        SimpleGraph.Reachable.mono (fun _ _ h ↦ hF₀_le_G₀ h) ⟨px⟩
      have h2 : G₀.Reachable ux (rep (comp₀ ux)) :=
        (Finset.mem_filter.mp (hrep_mem _ hCx)).2
      rw [hcomp_eq (h1.trans h2.symm)]
    have hry_eq : ry = rep (comp₀ x) := by
      obtain ⟨Cy, hCy, rfl⟩ := Finset.mem_image.mp hryR
      obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.mp hCy
      have h1 : G₀.Reachable y (rep (comp₀ uy)) :=
        SimpleGraph.Reachable.mono (fun _ _ h ↦ hF₀_le_G₀ h) ⟨py⟩
      have h2 : G₀.Reachable uy (rep (comp₀ uy)) :=
        (Finset.mem_filter.mp (hrep_mem _ hCy)).2
      rw [hcomp_eq (hxy.reachable.trans (h1.trans h2.symm))]
    have hpxT : T'.simpleGraph.Reachable x rx :=
      SimpleGraph.Reachable.mono (fun _ _ h ↦ hF₀_in_T' h) ⟨px⟩
    have hpyT : T'.simpleGraph.Reachable y ry :=
      SimpleGraph.Reachable.mono (fun _ _ h ↦ hF₀_in_T' h) ⟨py⟩
    exact hpxT.trans ((hrx_eq.trans hry_eq.symm) ▸ hpyT.symm)
  -- Hence every edge of `T_P` stays reachable in `T'`, so every `v ∈ T_P.V` reaches `T_P.A ∪
  -- T_P.B`!
  have hreach_T' : ∀ {x y : Fin n}, T_P.simpleGraph.Reachable x y →
    T'.simpleGraph.Reachable x y := by
    intro x y hr
    refine hr.elim fun w ↦ ?_
    clear hr
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hab _ ih =>
      have hab' : T'.simpleGraph.Reachable a b := by
        obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hab
        let e : NonDiagEdge n := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
        by_cases heX : e ∈ X
        · exact hG₀_reach_T' ⟨hne, (Finset.mem_sdiff.mp heX).1⟩
        · have heE' : e ∈ E' :=
            Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr hmem, heX⟩
          exact (Ribbon.simpleGraph_adj.mpr ⟨hne, by simpa [T'
            ] using heE'⟩).reachable
      exact hab'.trans ih
  -- Apply `card_edges_outside_ge_card_compl` on `T'` induced on `T_P.V` with `S = T_P.A ∪ T_P.B`
  let G_V : SimpleGraph T_P.V :=
    { Adj := fun a b ↦ T'.simpleGraph.Adj a.1 b.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
  let S_V : Finset T_P.V := Finset.univ.filter fun a : T_P.V ↦ a.1 ∈ T_P.A ∪ T_P.B
  have hreach_V : ∀ a : T_P.V, a ∉ S_V → ∃ s ∈ S_V, G_V.Reachable a s := by
    intro a _
    obtain ⟨b, hb, hab⟩ := hconn a.1 a.2
    have hbV : b ∈ T_P.V := (Finset.mem_union.mp hb).elim (fun h ↦ T_P.hA h) (fun h ↦ T_P.hB h)
    refine ⟨⟨b, hbV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
    refine (hreach_T' hab).elim fun w ↦ ?_
    have hlift : ∀ {u v : Fin n} (p : T'.simpleGraph.Walk u v) (hu : u ∈ T_P.V) (hv : v ∈ T_P.V),
        G_V.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v p
      induction p with
      | nil => intro _ _; exact SimpleGraph.Reachable.rfl
      | @cons u z v huz _ ih =>
        intro hu hv
        have hzV : z ∈ T_P.V := T'.hE _ (Ribbon.simpleGraph_adj.mp huz).2 z (Sym2.mem_mk_right u z)
        exact (SimpleGraph.Adj.reachable (G := G_V) huz).trans (ih hzV hv)
    exact hlift w a.2 hbV
  have hbfs := card_edges_outside_ge_card_compl G_V S_V hreach_V
  have hcompl_card : (T_P.V \ (T_P.A ∪ T_P.B)).card = (Finset.univ \ S_V).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_sdiff.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, S_V, Finset.mem_filter, true_and]
      exact (Finset.mem_sdiff.mp hx).2
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, S_V, Finset.mem_filter, true_and] at ha
      exact ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩, rfl⟩
  have hE'_ge : (T_P.V \ (T_P.A ∪ T_P.B)).card ≤ E'.card := by
    rw [hcompl_card]
    refine hbfs.trans ?_
    have hsub : (edgesOutside G_V S_V).image (Sym2.map Subtype.val) ⊆ E'.image Subtype.val := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hedg, _⟩ := mem_edgesOutside.mp he'
      induction e' using Sym2.ind with
      | _ a b =>
        obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hedg
        exact Finset.mem_image.mpr
          ⟨⟨s(a.1, b.1), Sym2.mk_isDiag_iff.not.mpr hne⟩, by simpa [T'
            ] using hmem,
            rfl⟩
    calc (edgesOutside G_V S_V).card
        = ((edgesOutside G_V S_V).image (Sym2.map Subtype.val)).card :=
          (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ (E'.image Subtype.val).card := Finset.card_le_card hsub
      _ ≤ E'.card := Finset.card_image_le
  have hAB_sub : T_P.A ∪ T_P.B ⊆ T_P.V := Finset.union_subset T_P.hA T_P.hB
  have hV_split : (T_P.V \ (T_P.A ∪ T_P.B)).card + (T_P.A ∪ T_P.B).card = T_P.V.card :=
    Finset.card_sdiff_add_card_eq_card hAB_sub
  have hE_split : E'.card + X.card = T_P.edgeSupport.card :=
    Finset.card_sdiff_add_card_eq_card hXsub
  have hE₀_split : X.card + F₀_nd.card = E₀.card :=
    Finset.card_sdiff_add_card_eq_card hF₀_nd_sub
  omega

/-- Corollary (`lem:excess-edges-stay`, parameterized form): if `|E₀| ≥ |V₀| + C * D_SoS` and
`|T_P.A| ≤ D_SoS`, `|T_P.B| ≤ D_SoS`, then `|E_unique(T_P)| + 2 * D_SoS ≥ |V(T_P)| + C * D_SoS`. -/
theorem excess_edges_stay_param {n C D_SoS : ℕ} (T_P : Ribbon n)
    (hconn : ∀ v ∈ T_P.V, ∃ b ∈ T_P.A ∪ T_P.B, T_P.simpleGraph.Reachable v b)
    (hA : T_P.A.card ≤ D_SoS) (hB : T_P.B.card ≤ D_SoS)
    {V₀ : Finset (Fin n)} {E₀ : Finset (NonDiagEdge n)}
    (hE₀sub : E₀ ⊆ T_P.edgeSupport) (hE₀V : ∀ e ∈ E₀, ∀ x ∈ e.1, x ∈ V₀)
    (hexcess : V₀.card + C * D_SoS ≤ E₀.card) :
    T_P.V.card + C * D_SoS ≤ T_P.edgeSupport.card + 2 * D_SoS := by
  have h1 := excess_edges_stay T_P hconn hE₀sub hE₀V
  have h2 : (T_P.A ∪ T_P.B).card ≤ T_P.A.card + T_P.B.card := Finset.card_union_le _ _
  omega

/-! ### Edge Reservation (`prop:middle-reservation`, `lem:conditioning_left`, Appendix B) -/

/-- Edges along a walk in a ribbon `R`. -/
@[expose]
noncomputable def walkEdges {n : ℕ} (R : Ribbon n) :
    ∀ {u v : Fin n}, R.simpleGraph.Walk u v → Finset (NonDiagEdge n)
  | _, _, .nil => ∅
  | u, _, .cons hab p => by
    classical
    exact insert ⟨s(u, _), Sym2.mk_isDiag_iff.not.mpr (Ribbon.simpleGraph_adj.mp hab).1⟩
      (walkEdges R p)

/-- `walkEdges` of the empty walk is `∅`. -/
@[simp] theorem walkEdges_nil {n : ℕ} (R : Ribbon n) (u : Fin n) :
    walkEdges R (.nil : R.simpleGraph.Walk u u) = ∅ := rfl

/-- `walkEdges` on a `cons` walk inserts the first edge. -/
@[simp] theorem walkEdges_cons {n : ℕ} (R : Ribbon n) {u v w : Fin n}
    (hab : R.simpleGraph.Adj u v) (p : R.simpleGraph.Walk v w) :
    walkEdges R (.cons hab p) =
      insert ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr (Ribbon.simpleGraph_adj.mp hab).1⟩
        (walkEdges R p) := rfl

/-- Walk edges lie in `R.edgeSupport`. -/
theorem walkEdges_subset {n : ℕ} (R : Ribbon n) {u v : Fin n} (p : R.simpleGraph.Walk u v) :
    walkEdges R p ⊆ R.edgeSupport := by
  classical
  induction p with
  | nil => exact Finset.empty_subset _
  | @cons a b c hab p' ih =>
    exact Finset.insert_subset (Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hab).2) ih

/-- Number of walk edges is at most support length minus one. -/
theorem walkEdges_card_le {n : ℕ} (R : Ribbon n) {u v : Fin n} (p : R.simpleGraph.Walk u v) :
    (walkEdges R p).card + 1 ≤ p.support.length := by
  classical
  induction p with
  | nil => simp [walkEdges]
  | @cons a b c hab p' ih =>
    simp only [walkEdges, SimpleGraph.Walk.support_cons, List.length_cons]
    have h1 := Finset.card_insert_le
      (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr (Ribbon.simpleGraph_adj.mp hab).1⟩ : NonDiagEdge n)
      (walkEdges R p')
    omega

/-- Lifting a walk to `R.withEdges` when all its edges are retained. -/
theorem walk_lift_withEdges {n : ℕ} (R : Ribbon n) {E' : Finset (NonDiagEdge n)}
    (hE' : E' ⊆ R.edgeSupport) {u v : Fin n} (p : R.simpleGraph.Walk u v)
    (hsub : walkEdges R p ⊆ E') :
    ∃ p' : (R.withEdges E' hE').simpleGraph.Walk u v, p'.support = p.support := by
  classical
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hab p' ih =>
    have he : ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr (Ribbon.simpleGraph_adj.mp hab).1⟩ ∈ E' :=
      hsub (Finset.mem_insert_self _ _)
    have hadj' : (R.withEdges E' hE').simpleGraph.Adj a b := by
      rw [Ribbon.simpleGraph_adj]
      exact ⟨(Ribbon.simpleGraph_adj.mp hab).1, by simpa using he⟩
    obtain ⟨q, hq⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    exact ⟨SimpleGraph.Walk.cons hadj' q, by simp [hq]⟩

/-- **Proposition (`prop:middle-reservation`, `appendix-norm-bounds.tex:285-295`)**:
for any ribbon `T` in which every vertex reaches `T.A ∪ T.B`, there is a reserved edge subset
`E_res ⊆ T.edgeSupport` of size at most `|T.V \ (T.A ∩ T.B)|` such that keeping any superset
`E_res ⊆ E' ⊆ T.edgeSupport` preserves boundary connectivity and `mvsCard` (and hence `IsMiddle`
whenever `T.IsMiddle`). -/
theorem middle_reservation_exists {n : ℕ} (T : Ribbon n)
    (hconn : ∀ v ∈ T.V, ∃ b ∈ T.A ∪ T.B, T.simpleGraph.Reachable v b) :
    ∃ E_res : Finset (NonDiagEdge n), E_res ⊆ T.edgeSupport ∧
      E_res.card ≤ (T.V \ (T.A ∩ T.B)).card ∧
      ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ T.edgeSupport), E_res ⊆ E' →
        (∀ v ∈ T.V, ∃ b ∈ T.A ∪ T.B, (T.withEdges E' hE').simpleGraph.Reachable v b) ∧
        mvsCard (T.withEdges E' hE').simpleGraph T.A T.B = mvsCard T.simpleGraph T.A T.B ∧
        (T.IsMiddle → (T.withEdges E' hE').IsMiddle) := by
  classical
  set k := mvsCard T.simpleGraph T.A T.B
  obtain ⟨a₀, b₀, P₀, ha₀, hb₀, hpath₀, hint₀, hdisj₀⟩ := mvsCard_eq_menger T.simpleGraph T.A T.B
  -- Trim any path whose endpoint lies in `T.A ∩ T.B` to `Walk.nil`
  have htrim : ∀ i : Fin k, ∃ a' : Fin n, ∃ b' : Fin n, ∃ p : T.simpleGraph.Walk a' b',
      a' ∈ T.A ∧ b' ∈ T.B ∧
      (∀ x ∈ p.support, x ∈ (P₀ i).support) ∧
      (walkEdges T p).card ≤ (p.support.toFinset \ (T.A ∩ T.B)).card := by
    intro i
    by_cases h1 : b₀ i ∈ T.A
    · refine ⟨b₀ i, b₀ i, SimpleGraph.Walk.nil, h1, hb₀ i, ?_, ?_⟩
      · intro x hx
        have : x = b₀ i := by simpa using hx
        exact this ▸ (P₀ i).end_mem_support
      · simp [walkEdges]
    · by_cases h2 : a₀ i ∈ T.B
      · refine ⟨a₀ i, a₀ i, SimpleGraph.Walk.nil, ha₀ i, h2, ?_, ?_⟩
        · intro x hx
          have : x = a₀ i := by simpa using hx
          exact this ▸ (P₀ i).start_mem_support
        · simp [walkEdges]
      · refine ⟨a₀ i, b₀ i, P₀ i, ha₀ i, hb₀ i, fun _ h ↦ h, ?_⟩
        have hdisj_AB : Disjoint (P₀ i).support.toFinset (T.A ∩ T.B) := by
          rw [Finset.disjoint_left]
          intro x hx hxAB
          have hx' := List.mem_toFinset.mp hx
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
          by_cases hxa : x = a₀ i
          · exact h2 (hxa ▸ hxB)
          · by_cases hxb : x = b₀ i
            · exact h1 (hxb ▸ hxA)
            · exact (hint₀ i x hx' hxa hxb).1 hxA
        have h1' : (walkEdges T (P₀ i)).card ≤ (P₀ i).support.toFinset.card := by
          have hlen := walkEdges_card_le T (P₀ i)
          have hnd : (P₀ i).support.toFinset.card = (P₀ i).support.length :=
            List.toFinset_card_of_nodup (hpath₀ i).support_nodup
          omega
        rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj_AB]
        exact h1'
  let a : Fin k → Fin n := fun i ↦ Classical.choose (htrim i)
  let b : Fin k → Fin n := fun i ↦ Classical.choose (Classical.choose_spec (htrim i))
  let P : ∀ i : Fin k, T.simpleGraph.Walk (a i) (b i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (htrim i)))
  have hPspec : ∀ i, a i ∈ T.A ∧ b i ∈ T.B ∧
      (∀ x ∈ (P i).support, x ∈ (P₀ i).support) ∧
      (walkEdges T (P i)).card ≤ ((P i).support.toFinset \ (T.A ∩ T.B)).card :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htrim i)))
  have ha : ∀ i, a i ∈ T.A := fun i ↦ (hPspec i).1
  have hb : ∀ i, b i ∈ T.B := fun i ↦ (hPspec i).2.1
  have hP_sub_P₀ : ∀ i x, x ∈ (P i).support → x ∈ (P₀ i).support := fun i ↦ (hPspec i).2.2.1
  have hP_disj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := fun i j hij ↦
    List.disjoint_left.mpr fun x hxi hxj ↦
      List.disjoint_left.mp (hdisj₀ hij) (hP_sub_P₀ i x hxi) (hP_sub_P₀ j x hxj)
  have hP_edges_card : ∀ i,
      (walkEdges T (P i)).card ≤ ((P i).support.toFinset \ (T.A ∩ T.B)).card :=
    fun i ↦ (hPspec i).2.2.2
  let E₁ : Finset (NonDiagEdge n) := Finset.univ.biUnion fun i : Fin k ↦ walkEdges T (P i)
  let VP : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k ↦ (P i).support.toFinset
  have hE₁sub : E₁ ⊆ T.edgeSupport := Finset.biUnion_subset.mpr fun i _ ↦ walkEdges_subset T (P i)
  have hVP_sub : VP ⊆ T.V := Finset.biUnion_subset.mpr fun i _ x hx ↦
    Ribbon.walk_mem_V T (T.hA (ha i)) (P i) x (List.mem_toFinset.mp hx)
  have hE₁card : E₁.card ≤ (VP \ (T.A ∩ T.B)).card := by
    calc E₁.card ≤ ∑ i : Fin k, (walkEdges T (P i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, ((P i).support.toFinset \ (T.A ∩ T.B)).card :=
            Finset.sum_le_sum fun i _ ↦ hP_edges_card i
      _ = (Finset.univ.biUnion fun i : Fin k ↦ (P i).support.toFinset \ (T.A ∩ T.B)).card := by
            symm
            refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            exact List.disjoint_left.mp (hP_disj hij)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxi).1)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxj).1)
      _ = (VP \ (T.A ∩ T.B)).card := by
            congr 1; ext x
            simp only [VP, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hx, hnot⟩ ↦ ⟨⟨i, hx⟩, hnot⟩, fun ⟨⟨i, hx⟩, hnot⟩ ↦ ⟨i, hx, hnot⟩⟩
  -- Spanning forest `E₂` from `T.V` to `R_root = VP ∪ (T.A ∪ T.B)`
  let R_root : Finset (Fin n) := VP ∪ (T.A ∪ T.B)
  have hR_root_sub : R_root ⊆ T.V := Finset.union_subset hVP_sub (Finset.union_subset T.hA T.hB)
  have hreach_root : ∀ v ∈ T.V, ∃ r ∈ R_root, ∃ p : T.simpleGraph.Walk v r,
      ∀ x ∈ p.support, x ∈ T.V := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := hconn v hv
    exact ⟨r, Finset.mem_union_right _ hr,
      hvr.elim fun p ↦ ⟨p, Ribbon.walk_mem_V T hv p⟩⟩
  obtain ⟨F₂, hF₂prop, hF₂card, hF₂reach⟩ :=
    exists_bfs_forest_edges T.simpleGraph T.V R_root hR_root_sub hreach_root
  let E₂ : Finset (NonDiagEdge n) := T.edgeSupport.filter fun e ↦ e.1 ∈ F₂
  have hE₂sub : E₂ ⊆ T.edgeSupport := Finset.filter_subset _ _
  have hE₂card : E₂.card ≤ (T.V \ R_root).card := by
    have hinj : E₂.card ≤ F₂.card := by
      have hsub : E₂.image Subtype.val ⊆ F₂ := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      calc E₂.card = (E₂.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ F₂.card := Finset.card_le_card hsub
    exact hinj.trans hF₂card
  refine ⟨E₁ ∪ E₂, Finset.union_subset hE₁sub hE₂sub, ?_, ?_⟩
  · have hdisj_sets : Disjoint (VP \ (T.A ∩ T.B)) (T.V \ R_root) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx1).1)
    have hunion_sub : (VP \ (T.A ∩ T.B)) ∪ (T.V \ R_root) ⊆ T.V \ (T.A ∩ T.B) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_sdiff.mpr ⟨hVP_sub (Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h1).2⟩
      · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h2).1, fun hxAB ↦ ?_⟩
        exact (Finset.mem_sdiff.mp h2).2
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mp hxAB).1))
    calc (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := Finset.card_union_le _ _
      _ ≤ (VP \ (T.A ∩ T.B)).card + (T.V \ R_root).card := Nat.add_le_add hE₁card hE₂card
      _ = ((VP \ (T.A ∩ T.B)) ∪ (T.V \ R_root)).card :=
            (Finset.card_union_of_disjoint hdisj_sets).symm
      _ ≤ (T.V \ (T.A ∩ T.B)).card := Finset.card_le_card hunion_sub
  · intro E' hE' hsub
    let T' := T.withEdges E' hE'
    have hE₁' : E₁ ⊆ E' := Finset.subset_union_left.trans hsub
    have hE₂' : E₂ ⊆ E' := Finset.subset_union_right.trans hsub
    have hT'_le_T : ∀ {x y : Fin n}, T'.simpleGraph.Adj x y → T.simpleGraph.Adj x y := by
      intro x y h
      rw [Ribbon.simpleGraph_adj] at h ⊢
      exact ⟨h.1, Multiset.mem_toFinset.mp (hE' (by simpa [T'] using h.2))⟩
    have hP_lift : ∀ i, ∃ q : T'.simpleGraph.Walk (a i) (b i), q.support = (P i).support :=
      fun i ↦ walk_lift_withEdges T hE' (P i)
        ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)).trans hE₁')
    have hF₂_in_T' : ∀ {x y : Fin n},
        (SimpleGraph.fromEdgeSet (F₂ : Set (Sym2 (Fin n)))).Adj x y → T'.simpleGraph.Adj x y := by
      intro x y ⟨hmem, hne⟩
      have hadjT : T.simpleGraph.Adj x y := (hF₂prop s(x, y) hmem).1
      have heT : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ T.edgeSupport :=
        Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadjT).2
      have heE' : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E' :=
        hE₂' (Finset.mem_filter.mpr ⟨heT, hmem⟩)
      rw [Ribbon.simpleGraph_adj]
      exact ⟨hne, by simpa [T'] using heE'⟩
    have hmvs_eq : mvsCard T'.simpleGraph T.A T.B = k := by
      apply le_antisymm
      · obtain ⟨S, hSsep, hScard⟩ := exists_mvs T.simpleGraph T.A T.B
        have hSsep' : IsVertexSep T'.simpleGraph T.A T.B S := fun u hu w hw p ↦ by
          obtain ⟨x, hx, hxS⟩ := hSsep u hu w hw (p.map ⟨id, fun h ↦ hT'_le_T h⟩)
          exact ⟨x, by simpa [SimpleGraph.Walk.support_map] using hx, hxS⟩
        exact (mvsCard_le_card hSsep').trans_eq hScard
      · obtain ⟨S, hSsep, hScard⟩ := exists_mvs T'.simpleGraph T.A T.B
        let Q : ∀ i : Fin k, T'.simpleGraph.Walk (a i) (b i) := fun i ↦
          Classical.choose (hP_lift i)
        have hQ_supp : ∀ i, (Q i).support = (P i).support := fun i ↦
          Classical.choose_spec (hP_lift i)
        have hQ_disj : Pairwise fun i j ↦ (Q i).support.Disjoint (Q j).support := fun i j hij ↦ by
          dsimp only; rw [hQ_supp i, hQ_supp j]; exact hP_disj hij
        have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support ha hb hQ_disj hSsep
        simpa [hScard] using hle
    refine ⟨?_, hmvs_eq, ?_⟩
    · intro v hv
      obtain ⟨r, hr, p₂, _⟩ := hF₂reach v hv
      have hvr : T'.simpleGraph.Reachable v r :=
        SimpleGraph.Reachable.mono (fun _ _ h ↦ hF₂_in_T' h) ⟨p₂⟩
      rcases Finset.mem_union.mp hr with hrP | hrAB
      · obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hrP
        obtain ⟨q, hq⟩ := hP_lift i
        have hrq : r ∈ q.support := hq ▸ List.mem_toFinset.mp hri
        exact ⟨b i, Finset.mem_union_right _ (hb i), hvr.trans ⟨q.dropUntil r hrq⟩⟩
      · exact ⟨r, hrAB, hvr⟩
    · intro hmid
      have hAcard : T.A.card = k := hmid.1.1.2
      have hBcard : T.B.card = k := hmid.2.1.2.trans (mvsCard_comm _ _ _)
      have hA_eq : T'.A = T.A := rfl
      have hB_eq : T'.B = T.B := rfl
      refine ⟨⟨⟨isVertexSep_left _ _ _, ?_⟩, fun _ _ ↦ isVertexSep_left _ _ _⟩,
        ⟨⟨isVertexSep_left _ _ _, ?_⟩, fun _ _ ↦ isVertexSep_left _ _ _⟩⟩
      · change T'.A.card = mvsCard T'.simpleGraph T'.A T'.B
        rw [hA_eq, hB_eq, hmvs_eq, hAcard]
      · change T'.B.card = mvsCard T'.simpleGraph T'.B T'.A
        rw [hA_eq, hB_eq, mvsCard_comm, hmvs_eq, hBcard]

/-- **Proposition (`appendix-norm-bounds.tex:297-302`)**:
for a middle intersection `(G, T, G')`, we can reserve at most `|G.V \ (G.A ∩ G.B)|` edges of `G`
so that deleting any subset of unreserved edges of `G` preserves `mvsCard` between `G.A` and
`G.B ∪ leftIntersectVerts G T G'` (and preserves `IsMiddleIntersectionRibbon` whenever `G.A` is
the LMVS between `G.A` and `G.B ∪ leftIntersectVerts G T G'`). -/
theorem middleIntersection_reservation_exists {n : ℕ} {G T G' : Ribbon n}
    (hmid : IsMiddleIntersectionRibbon G T G') :
    ∃ E_res : Finset (NonDiagEdge n), E_res ⊆ G.edgeSupport ∧
      E_res.card ≤ (G.V \ (G.A ∩ G.B)).card ∧
      ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ G.edgeSupport), E_res ⊆ E' →
        let G₁ := G.withEdges E' hE'
        mvsCard G₁.simpleGraph G₁.A (G₁.B ∪ leftIntersectVerts G₁ T G') =
          mvsCard G.simpleGraph G.A (G.B ∪ leftIntersectVerts G T G') ∧
        ((∀ S ⊆ G.V, IsMinVertexSep G.simpleGraph G.A (G.B ∪ leftIntersectVerts G T G') S →
          S = G.A) →
        IsLeftmostMVS G₁.simpleGraph G₁.A (G₁.B ∪ leftIntersectVerts G₁ T G') G₁.A) := by
  classical
  let Target : Finset (Fin n) := G.B ∪ leftIntersectVerts G T G'
  set k := mvsCard G.simpleGraph G.A Target
  obtain ⟨a₀, b₀, P₀, ha₀, hb₀, hpath₀, hint₀, hdisj₀⟩ :=
    mvsCard_eq_menger G.simpleGraph G.A Target
  have htrim : ∀ i : Fin k, ∃ a' : Fin n, ∃ b' : Fin n, ∃ p : G.simpleGraph.Walk a' b',
      a' ∈ G.A ∧ b' ∈ Target ∧
      (∀ x ∈ p.support, x ∈ (P₀ i).support) ∧
      (walkEdges G p).card ≤ (p.support.toFinset \ (G.A ∩ G.B)).card := by
    intro i
    by_cases h1 : b₀ i ∈ G.A
    · refine ⟨b₀ i, b₀ i, SimpleGraph.Walk.nil, h1, hb₀ i, ?_, ?_⟩
      · intro x hx
        have : x = b₀ i := by simpa using hx
        exact this ▸ (P₀ i).end_mem_support
      · simp [walkEdges]
    · by_cases h2 : a₀ i ∈ Target
      · refine ⟨a₀ i, a₀ i, SimpleGraph.Walk.nil, ha₀ i, h2, ?_, ?_⟩
        · intro x hx
          have : x = a₀ i := by simpa using hx
          exact this ▸ (P₀ i).start_mem_support
        · simp [walkEdges]
      · refine ⟨a₀ i, b₀ i, P₀ i, ha₀ i, hb₀ i, fun _ h ↦ h, ?_⟩
        have hdisj_AB : Disjoint (P₀ i).support.toFinset (G.A ∩ G.B) := by
          rw [Finset.disjoint_left]
          intro x hx hxAB
          have hx' := List.mem_toFinset.mp hx
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
          by_cases hxa : x = a₀ i
          · exact h2 (hxa ▸ Finset.mem_union_left _ hxB)
          · by_cases hxb : x = b₀ i
            · exact h1 (hxb ▸ hxA)
            · exact (hint₀ i x hx' hxa hxb).1 hxA
        have h1' : (walkEdges G (P₀ i)).card ≤ (P₀ i).support.toFinset.card := by
          have hlen := walkEdges_card_le G (P₀ i)
          have hnd : (P₀ i).support.toFinset.card = (P₀ i).support.length :=
            List.toFinset_card_of_nodup (hpath₀ i).support_nodup
          omega
        rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj_AB]
        exact h1'
  let a : Fin k → Fin n := fun i ↦ Classical.choose (htrim i)
  let b : Fin k → Fin n := fun i ↦ Classical.choose (Classical.choose_spec (htrim i))
  let P : ∀ i : Fin k, G.simpleGraph.Walk (a i) (b i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (htrim i)))
  have hPspec : ∀ i, a i ∈ G.A ∧ b i ∈ Target ∧
      (∀ x ∈ (P i).support, x ∈ (P₀ i).support) ∧
      (walkEdges G (P i)).card ≤ ((P i).support.toFinset \ (G.A ∩ G.B)).card :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htrim i)))
  have ha : ∀ i, a i ∈ G.A := fun i ↦ (hPspec i).1
  have hb : ∀ i, b i ∈ Target := fun i ↦ (hPspec i).2.1
  have hP_sub_P₀ : ∀ i x, x ∈ (P i).support → x ∈ (P₀ i).support := fun i ↦ (hPspec i).2.2.1
  have hP_disj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := fun i j hij ↦
    List.disjoint_left.mpr fun x hxi hxj ↦
      List.disjoint_left.mp (hdisj₀ hij) (hP_sub_P₀ i x hxi) (hP_sub_P₀ j x hxj)
  have hP_edges_card : ∀ i,
      (walkEdges G (P i)).card ≤ ((P i).support.toFinset \ (G.A ∩ G.B)).card :=
    fun i ↦ (hPspec i).2.2.2
  let E_res : Finset (NonDiagEdge n) := Finset.univ.biUnion fun i : Fin k ↦ walkEdges G (P i)
  refine ⟨E_res, Finset.biUnion_subset.mpr fun i _ ↦ walkEdges_subset G (P i), ?_, ?_⟩
  · calc E_res.card ≤ ∑ i : Fin k, (walkEdges G (P i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, ((P i).support.toFinset \ (G.A ∩ G.B)).card :=
            Finset.sum_le_sum fun i _ ↦ hP_edges_card i
      _ = (Finset.univ.biUnion fun i : Fin k ↦ (P i).support.toFinset \ (G.A ∩ G.B)).card := by
            symm
            refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            exact List.disjoint_left.mp (hP_disj hij)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxi).1)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxj).1)
      _ ≤ (G.V \ (G.A ∩ G.B)).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨hxP, hnotAB⟩ := Finset.mem_sdiff.mp hxi
            exact Finset.mem_sdiff.mpr
              ⟨Ribbon.walk_mem_V G (G.hA (ha i)) (P i) x (List.mem_toFinset.mp hxP), hnotAB⟩
  · intro E' hE' hsub G₁
    have hTarget_eq : G₁.B ∪ leftIntersectVerts G₁ T G' = Target := rfl
    have hA_eq : G₁.A = G.A := rfl
    have hG₁_le_G : ∀ {x y : Fin n}, G₁.simpleGraph.Adj x y → G.simpleGraph.Adj x y := by
      intro x y h
      rw [Ribbon.simpleGraph_adj] at h ⊢
      exact ⟨h.1, Multiset.mem_toFinset.mp (hE' (by simpa [G₁] using h.2))⟩
    have hmvs_eq : mvsCard G₁.simpleGraph G₁.A (G₁.B ∪ leftIntersectVerts G₁ T G') = k := by
      rw [hTarget_eq, hA_eq]
      apply le_antisymm
      · obtain ⟨S, hSsep, hScard⟩ := exists_mvs G.simpleGraph G.A Target
        have hSsep' : IsVertexSep G₁.simpleGraph G.A Target S := fun u hu w hw p ↦ by
          obtain ⟨x, hx, hxS⟩ := hSsep u hu w hw (p.map ⟨id, fun h ↦ hG₁_le_G h⟩)
          exact ⟨x, by simpa [SimpleGraph.Walk.support_map] using hx, hxS⟩
        exact (mvsCard_le_card hSsep').trans_eq hScard
      · obtain ⟨S, hSsep, hScard⟩ := exists_mvs G₁.simpleGraph G.A Target
        have hP_lift : ∀ i, ∃ q : G₁.simpleGraph.Walk (a i) (b i), q.support = (P i).support :=
          fun i ↦ walk_lift_withEdges G hE' (P i)
            ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)).trans hsub)
        let Q : ∀ i : Fin k, G₁.simpleGraph.Walk (a i) (b i) := fun i ↦
          Classical.choose (hP_lift i)
        have hQ_supp : ∀ i, (Q i).support = (P i).support := fun i ↦
          Classical.choose_spec (hP_lift i)
        have hQ_disj : Pairwise fun i j ↦ (Q i).support.Disjoint (Q j).support := fun i j hij ↦ by
          dsimp only; rw [hQ_supp i, hQ_supp j]; exact hP_disj hij
        have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support ha hb hQ_disj hSsep
        simpa [hScard] using hle
    refine ⟨hmvs_eq, fun huniq ↦ ?_⟩
    have hA_card : G.A.card = k := by
      obtain ⟨S, hS⟩ := exists_mvs G.simpleGraph G.A Target
      have hSV : S ⊆ G.V := by
        have hsub' : S ∩ G.V ⊆ S := Finset.inter_subset_left
        have hsep' : IsVertexSep G.simpleGraph G.A Target (S ∩ G.V) := fun u hu w hw p ↦ by
          obtain ⟨x, hx, hxS⟩ := hS.1 u hu w hw p
          exact ⟨x, hx, Finset.mem_inter.mpr ⟨hxS, Ribbon.walk_mem_V G (G.hA hu) p x hx⟩⟩
        have hEq : S ∩ G.V = S :=
          Finset.eq_of_subset_of_card_le hsub' (by rw [hS.2]; exact mvsCard_le_card hsep')
        intro x hx; rw [← hEq] at hx; exact (Finset.mem_inter.mp hx).2
      have hSA := huniq S hSV hS
      exact hSA ▸ hS.2
    have _ := hmid.1
    refine ⟨⟨isVertexSep_left _ _ _, ?_⟩, fun _ _ ↦ isVertexSep_left _ _ _⟩
    rw [hmvs_eq, hA_eq, hA_card]


end Papers.arxiv_2111_09250
