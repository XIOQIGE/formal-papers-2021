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

public import Papers.arxiv_2111_09250.AugChainAlgebra

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Generalized Active-Linearization Tradeoff and Excess-Edge Charging

Combinatorial inequalities for active linearizations of iterated middle-intersection chains
(`lem:intersection-tradeoff-lemma`, `lem:intersection-charging`, `lem:excess-edges-stay`):

- `graphOfEdgeSet`, `isolatedVertsOfEdgeSet`: simple graph and isolated interior vertices for an
  arbitrary edge subset `E ⊆ R.edgeSupport`.
- `intersection_tradeoff_step_edges`: generalized one-step Menger tradeoff for arbitrary edge
  subsets `(E_TP, E_T)` preserving unique-factor edges.
- `TouchesTwoChainFactors`, `activeLin_drop_touchesTwo`, `aug_chain_tradeoff_lin_nat`,
  `aug_chain_connected`: active-linearization Menger tradeoff and boundary connectivity along
  arbitrary depth-`j` middle-intersection chains.
- `excess_charging_lin`: combined spanning-forest deletion + `intersection_charging_lemma` showing
  `|R.V| + |I_lin| + |E₀| ≤ |E_lin| + 2 |R.edgeSupport \ E_lin| + |V₀| + |R.A|`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Generalized Menger Tradeoff for Arbitrary Active Linearizations -/

/-- Simple graph on `Fin n` induced by a subset `E` of non-diagonal edges. -/
@[expose, simps]
def graphOfEdgeSet {n : ℕ} (E : Finset (NonDiagEdge n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ E
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Interior vertices `R.V \ (R.A ∪ R.B)` isolated in `graphOfEdgeSet E`. -/
@[expose]
noncomputable def isolatedVertsOfEdgeSet {n : ℕ} (R : Ribbon n) (E : Finset (NonDiagEdge n)) :
    Finset (Fin n) := by
  classical
  exact (R.V \ (R.A ∪ R.B)).filter fun v ↦ ∀ u : Fin n, ¬ (graphOfEdgeSet E).Adj v u

/-- Membership characterization for `isolatedVertsOfEdgeSet`. -/
theorem mem_isolatedVertsOfEdgeSet {n : ℕ} {R : Ribbon n} {E : Finset (NonDiagEdge n)}
    {v : Fin n} :
    v ∈ isolatedVertsOfEdgeSet R E ↔
      v ∈ R.V ∧ v ∉ R.A ∧ v ∉ R.B ∧ ∀ u : Fin n, ¬ (graphOfEdgeSet E).Adj v u := by
  classical
  simp [isolatedVertsOfEdgeSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- **Generalized one-step Menger tradeoff (`lem:intersection-tradeoff-lemma`)** for arbitrary edge
subsets `(E_TP, E_T)` satisfying the three preservation conditions (`hG_keep`, `hG'_keep`,
`hT_keep`). -/
theorem intersection_tradeoff_step_edges {n : ℕ} {G T G' : Ribbon n}
    (hmid : IsMiddleIntersectionRibbon G T G')
    {E_TP : Finset (NonDiagEdge n)} (hETP : E_TP ⊆ (middleIntersectionRibbon G T G' hmid.2.2.1
      hmid.2.2.2.1).edgeSupport)
    {E_T : Finset (NonDiagEdge n)} (hET : E_T ⊆ T.edgeSupport)
    (hG_keep : ∀ e ∈ G.edgeSupport, (∃ u ∈ e.1, u ∉ T.V ∧ u ∉ G'.V) → e ∈ E_TP)
    (hG'_keep : ∀ e ∈ G'.edgeSupport, (∃ u ∈ e.1, u ∉ G.V ∧ u ∉ T.V) → e ∈ E_TP)
    (hT_keep : ∀ e ∈ E_T, ¬ (∀ x ∈ e.1, x ∈ G.V) → ¬ (∀ x ∈ e.1, x ∈ G'.V) → e ∈ E_TP) :
    let TP := middleIntersectionRibbon G T G' hmid.2.2.1 hmid.2.2.2.1
    TP.V.card + (isolatedVertsOfEdgeSet TP E_TP).card + G.A.card + G'.A.card +
        mvsCard (graphOfEdgeSet E_T) T.A T.B ≤
      G.V.card + T.V.card + G'.V.card + (isolatedVertsOfEdgeSet T E_T).card +
        mvsCard (graphOfEdgeSet E_TP) TP.A TP.B := by
  classical
  intro TP
  rcases hmid with ⟨hG, hG', h1, h2, hGmvs, hG'mvs, _⟩
  let B₁ := G.B ∪ leftIntersectVerts G T G'
  let B₃ := G'.B ∪ rightIntersectVerts G T G'
  have hB1_eq : B₁ = G.V ∩ (T.V ∪ G'.V) := by
    ext x
    simp only [B₁, leftIntersectVerts_eq, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨⟨hxG, _⟩, hxTG'⟩)
      · exact ⟨G.hB hxB, Or.inl (T.hA (h1 ▸ hxB))⟩
      · exact ⟨hxG, hxTG'⟩
    · rintro ⟨hxG, hxTG'⟩
      by_cases hxB : x ∈ G.B
      · exact Or.inl hxB
      · exact Or.inr ⟨⟨hxG, hxB⟩, hxTG'⟩
  have hB3_eq : B₃ = G'.V ∩ (G.V ∪ T.V) := by
    ext x
    simp only [B₃, rightIntersectVerts_eq, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨⟨hxG', _⟩, hxGT⟩)
      · exact ⟨G'.hB hxB, Or.inr (T.hB (h2.symm ▸ hxB))⟩
      · exact ⟨hxG', hxGT⟩
    · rintro ⟨hxG', hxGT⟩
      by_cases hxB : x ∈ G'.B
      · exact Or.inl hxB
      · exact Or.inr ⟨⟨hxG', hxB⟩, hxGT⟩
  have hwalk_V : ∀ {R : Ribbon n} {E : Finset (NonDiagEdge n)} (_hE : E ⊆ R.edgeSupport)
      {a b : Fin n}, a ∈ R.V → ∀ (w : (graphOfEdgeSet E).Walk a b),
      ∀ x ∈ w.support, x ∈ R.V := by
    intro R E hE a b ha w x hx
    let hom : graphOfEdgeSet E →g R.simpleGraph :=
      ⟨id, fun {u v} huv ↦
        Ribbon.simpleGraph_adj.mpr ⟨huv.1, Multiset.mem_toFinset.mp (hE huv.2)⟩⟩
    exact R.walk_mem_V ha (w.map hom) x
      (by simpa [hom, SimpleGraph.Walk.support_map] using hx)
  obtain ⟨a₁, b₁, P₁, ha₁, hb₁, _, _, hdisj₁⟩ := mvsCard_eq_menger G.simpleGraph G.A B₁
  obtain ⟨a₂, b₂, P₂, ha₂, hb₂, _, _, hdisj₂⟩ := mvsCard_eq_menger (graphOfEdgeSet E_T) T.A T.B
  obtain ⟨a₃, b₃, P₃, ha₃, hb₃, _, _, hdisj₃⟩ := mvsCard_eq_menger G'.simpleGraph G'.A B₃
  have hcard1 : mvsCard G.simpleGraph G.A B₁ = G.A.card := hGmvs.2.symm
  have hcard3 : mvsCard G'.simpleGraph G'.A B₃ = G'.A.card := hG'mvs.2.symm
  have hG_lift : ∀ {u v : Fin n} (w : G.simpleGraph.Walk u v),
      (∀ z ∈ w.support.dropLast, z ∉ B₁) →
      ∃ w' : (graphOfEdgeSet E_TP).Walk u v, w'.support = w.support := by
    intro u v w hw
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u y z huy w' ih =>
      have hu_notB1 : u ∉ B₁ := hw u (by
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w')]
        exact List.mem_cons_self)
      have hu_notTG' : u ∉ T.V ∪ G'.V := fun huTG' ↦
        hu_notB1 (hB1_eq ▸ Finset.mem_inter.mpr
          ⟨G.hE _ (Ribbon.simpleGraph_adj.mp huy).2 u (Sym2.mem_mk_left u y), huTG'⟩)
      obtain ⟨hne, hmemG⟩ := Ribbon.simpleGraph_adj.mp huy
      have huy_TP : (graphOfEdgeSet E_TP).Adj u y :=
        ⟨hne, hG_keep _ (Multiset.mem_toFinset.mpr hmemG)
        ⟨u, Sym2.mem_mk_left u y, fun hT ↦ hu_notTG' (Finset.mem_union_left _ hT),
          fun hG' ↦ hu_notTG' (Finset.mem_union_right _ hG')⟩⟩
      have hw'_dl : ∀ x ∈ w'.support.dropLast, x ∉ B₁ := fun x hx ↦ hw x (by
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w')]
        exact List.mem_cons_of_mem u hx)
      obtain ⟨q', hq'⟩ := ih hw'_dl
      exact ⟨SimpleGraph.Walk.cons huy_TP q', by simp [hq']⟩
  have hG'_lift : ∀ {u v : Fin n} (w : G'.simpleGraph.Walk u v),
      (∀ z ∈ w.support.dropLast, z ∉ B₃) →
      ∃ w' : (graphOfEdgeSet E_TP).Walk u v, w'.support = w.support := by
    intro u v w hw
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u y z huy w' ih =>
      have hu_notB3 : u ∉ B₃ := hw u (by
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w')]
        exact List.mem_cons_self)
      have hu_notGT : u ∉ G.V ∪ T.V := fun huGT ↦
        hu_notB3 (hB3_eq ▸ Finset.mem_inter.mpr
          ⟨G'.hE _ (Ribbon.simpleGraph_adj.mp huy).2 u (Sym2.mem_mk_left u y), huGT⟩)
      obtain ⟨hne, hmemG'⟩ := Ribbon.simpleGraph_adj.mp huy
      have huy_TP : (graphOfEdgeSet E_TP).Adj u y := ⟨hne, hG'_keep _
        (Multiset.mem_toFinset.mpr hmemG')
        ⟨u, Sym2.mem_mk_left u y, fun hG ↦ hu_notGT (Finset.mem_union_left _ hG),
          fun hT ↦ hu_notGT (Finset.mem_union_right _ hT)⟩⟩
      have hw'_dl : ∀ x ∈ w'.support.dropLast, x ∉ B₃ := fun x hx ↦ hw x (by
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w')]
        exact List.mem_cons_of_mem u hx)
      obtain ⟨q', hq'⟩ := ih hw'_dl
      exact ⟨SimpleGraph.Walk.cons huy_TP q', by simp [hq']⟩
  have hP1_lift : ∀ i, ∃ b₁' ∈ B₁, ∃ w₁ : (graphOfEdgeSet E_TP).Walk (a₁ i) b₁',
      ∀ v ∈ w₁.support, v ∈ (P₁ i).support := fun i ↦ by
    obtain ⟨s, hsB1, p, _, hp_av, hp_sub, _⟩ :=
      walk_first_hit (P₁ i) ⟨b₁ i, (P₁ i).end_mem_support, hb₁ i⟩
    set q := p.toPath.1
    have hq_dl : ∀ z ∈ q.support.dropLast, z ∉ B₁ := fun z hz ↦ by
      have hzp : z ∈ p.support :=
        SimpleGraph.Walk.support_toPath_subset_support p (List.dropLast_subset _ hz)
      have hzs : z ≠ s := by
        intro hEq; subst hEq
        have hnd := p.toPath.2.support_nodup
        have hne := SimpleGraph.Walk.support_ne_nil q
        have hsplit : q.support = q.support.dropLast ++ [q.support.getLast hne] :=
          (List.dropLast_append_getLast hne).symm
        have hlast : q.support.getLast hne = z := SimpleGraph.Walk.getLast_support q
        rw [hsplit, hlast, List.nodup_append] at hnd
        exact hnd.2.2 z hz z (List.mem_singleton_self z) rfl
      exact hp_av z hzp hzs
    obtain ⟨w₁, hw₁⟩ := hG_lift q hq_dl
    exact ⟨s, hsB1, w₁, fun v hv ↦
      hp_sub v (SimpleGraph.Walk.support_toPath_subset_support p (hw₁ ▸ hv))⟩
  have hP3_lift : ∀ i, ∃ b₃' ∈ B₃, ∃ w₃ : (graphOfEdgeSet E_TP).Walk (a₃ i) b₃',
      ∀ v ∈ w₃.support, v ∈ (P₃ i).support := fun i ↦ by
    obtain ⟨s, hsB3, p, _, hp_av, hp_sub, _⟩ :=
      walk_first_hit (P₃ i) ⟨b₃ i, (P₃ i).end_mem_support, hb₃ i⟩
    set q := p.toPath.1
    have hq_dl : ∀ z ∈ q.support.dropLast, z ∉ B₃ := fun z hz ↦ by
      have hzp : z ∈ p.support :=
        SimpleGraph.Walk.support_toPath_subset_support p (List.dropLast_subset _ hz)
      have hzs : z ≠ s := by
        intro hEq; subst hEq
        have hnd := p.toPath.2.support_nodup
        have hne := SimpleGraph.Walk.support_ne_nil q
        have hsplit : q.support = q.support.dropLast ++ [q.support.getLast hne] :=
          (List.dropLast_append_getLast hne).symm
        have hlast : q.support.getLast hne = z := SimpleGraph.Walk.getLast_support q
        rw [hsplit, hlast, List.nodup_append] at hnd
        exact hnd.2.2 z hz z (List.mem_singleton_self z) rfl
      exact hp_av z hzp hzs
    obtain ⟨w₃, hw₃⟩ := hG'_lift q hq_dl
    exact ⟨s, hsB3, w₃, fun v hv ↦
      hp_sub v (SimpleGraph.Walk.support_toPath_subset_support p (hw₃ ▸ hv))⟩
  choose b₁' hb₁' W₁ hW₁_sub using hP1_lift
  choose b₃' hb₃' W₃ hW₃_sub using hP3_lift
  obtain ⟨SP, hSPmvs⟩ := exists_mvs (graphOfEdgeSet E_TP) TP.A TP.B
  have hSP_V : SP ⊆ TP.V := by
    have hsep : IsVertexSep (graphOfEdgeSet E_TP) TP.A TP.B (SP ∩ TP.V) := fun a ha b hb w ↦ by
      obtain ⟨x, hx, hxS⟩ := hSPmvs.1 a ha b hb w
      exact ⟨x, hx, Finset.mem_inter.mpr ⟨hxS, hwalk_V hETP (TP.hA ha) w x hx⟩⟩
    have hEq : SP ∩ TP.V = SP := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hSPmvs.2]; exact mvsCard_le_card hsep)
    intro x hx; rw [← hEq] at hx; exact (Finset.mem_inter.mp hx).2
  let IP := isolatedVertsOfEdgeSet TP E_TP
  let IT := isolatedVertsOfEdgeSet T E_T
  have hSP_disj_IP : Disjoint SP IP := by
    rw [Finset.disjoint_left]
    intro w hwS hwI
    obtain ⟨_, hnotA, hnotB, hiso⟩ := mem_isolatedVertsOfEdgeSet.mp hwI
    have hsep : IsVertexSep (graphOfEdgeSet E_TP) TP.A TP.B (SP.erase w) := by
      intro a ha b hb walk
      obtain ⟨x, hx, hxS⟩ := hSPmvs.1 a ha b hb walk
      refine ⟨x, hx, Finset.mem_erase.mpr ⟨fun hxw ↦ ?_, hxS⟩⟩
      subst hxw
      cases walk with
      | nil => exact hnotA ((by simpa using hx : x = a) ▸ ha)
      | @cons _ y _ hay w' =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hiso y hay
        · have hno_step : ∀ {u v : Fin n} (p : (graphOfEdgeSet E_TP).Walk u v),
              x ∈ p.support → u = x ∧ v = x := by
            intro u v p
            induction p with
            | @nil u =>
              intro h
              have hxEq : x = u := by simpa using h
              exact ⟨hxEq.symm, hxEq.symm⟩
            | @cons u z v huz p' ih =>
              intro h
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h
              rcases h with rfl | h'
              · exact (hiso z huz).elim
              · exact (hiso u ((ih h').1 ▸ huz.symm)).elim
          exact hnotB ((hno_step w' hx').2 ▸ hb)
    have hle := mvsCard_le_card hsep
    rw [Finset.card_erase_of_mem hwS, ← hSPmvs.2] at hle
    have hpos : 0 < SP.card := Finset.card_pos.mpr ⟨w, hwS⟩
    omega
  let LP := reachableAvoiding (graphOfEdgeSet E_TP) TP.A SP
  let RP := reachableAvoiding (graphOfEdgeSet E_TP) TP.B SP
  have hLP_disj_RP : Disjoint LP RP := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    obtain ⟨a, ha, wa, hwa⟩ := mem_reachableAvoiding.mp hvL
    obtain ⟨b, hb, wb, hwb⟩ := mem_reachableAvoiding.mp hvR
    obtain ⟨x, hx, hxS⟩ := hSPmvs.1 a ha b hb (wa.append wb.reverse)
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact hwa x hx1 hxS
    · have hx2' : x ∈ wb.reverse.support := List.mem_of_mem_tail hx2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2'
      exact hwb x hx2' hxS
  have hIP_disj_LP : Disjoint IP LP := by
    rw [Finset.disjoint_left]
    intro v hvI hvL
    obtain ⟨_, hnotA, _, hiso⟩ := mem_isolatedVertsOfEdgeSet.mp hvI
    obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp hvL
    cases hw : w.reverse with
    | nil => exact hnotA ha
    | @cons _ y _ hvy _ => exact hiso y hvy
  have hIP_disj_RP : Disjoint IP RP := by
    rw [Finset.disjoint_left]
    intro v hvI hvR
    obtain ⟨_, _, hnotB, hiso⟩ := mem_isolatedVertsOfEdgeSet.mp hvI
    obtain ⟨b, hb, w, _⟩ := mem_reachableAvoiding.mp hvR
    cases hw : w.reverse with
    | nil => exact hnotB hb
    | @cons _ y _ hvy _ => exact hiso y hvy
  let mG : Fin n → ℕ := fun w ↦ if w ∈ G.V then 1 else 0
  let mT : Fin n → ℕ := fun w ↦ if w ∈ T.V then 1 else 0
  let mG' : Fin n → ℕ := fun w ↦ if w ∈ G'.V then 1 else 0
  let M : Fin n → ℕ := fun w ↦ mG w + mT w + mG' w
  have hIP_M1_mem_IT : ∀ w ∈ IP, M w = 1 → w ∈ IT := by
    intro w hwI hM1
    obtain ⟨hwV, hnotGA, hnotG'A, hiso⟩ := mem_isolatedVertsOfEdgeSet.mp hwI
    have hnotG : w ∉ G.V := by
      intro hwG
      have hnotT : w ∉ T.V :=
        fun h ↦ by simp only [M, mG, mT, mG', hwG, h, ↓reduceIte] at hM1; omega
      have hnotG' : w ∉ G'.V :=
        fun h ↦ by simp only [M, mG, mT, mG', hwG, h, ↓reduceIte] at hM1; omega
      have hnotGB : w ∉ G.B := fun hwB ↦ hnotT (T.hA (h1 ▸ hwB))
      obtain ⟨a, ha, wa, _⟩ := mem_reachableAvoiding.mp (hG.2.2.2 w hwG hnotGB)
      cases hwr : wa.reverse with
      | nil => exact hnotGA ha
      | @cons _ y _ hwy _ =>
        obtain ⟨hne, hmemG⟩ := Ribbon.simpleGraph_adj.mp hwy
        exact hiso y ⟨hne, hG_keep _ (Multiset.mem_toFinset.mpr hmemG)
          ⟨w, Sym2.mem_mk_left w y, hnotT, hnotG'⟩⟩
    have hnotG' : w ∉ G'.V := by
      intro hwG'
      have hnotT : w ∉ T.V :=
        fun h ↦ by simp only [M, mG, mT, mG', hwG', h, ↓reduceIte] at hM1; omega
      have hnotG'B : w ∉ G'.B := fun hwB ↦ hnotT (T.hB (h2.symm ▸ hwB))
      obtain ⟨a, ha, wa, _⟩ := mem_reachableAvoiding.mp (hG'.2.2.2 w hwG' hnotG'B)
      cases hwr : wa.reverse with
      | nil => exact hnotG'A ha
      | @cons _ y _ hwy _ =>
        obtain ⟨hne, hmemG'⟩ := Ribbon.simpleGraph_adj.mp hwy
        exact hiso y ⟨hne, hG'_keep _ (Multiset.mem_toFinset.mpr hmemG')
          ⟨w, Sym2.mem_mk_left w y, hnotG, hnotT⟩⟩
    have hwT : w ∈ T.V := by
      dsimp only [TP] at hwV
      rw [middleIntersectionRibbon_V, Finset.mem_union, Finset.mem_union] at hwV
      rcases hwV with (h | h) | h
      · exact (hnotG h).elim
      · exact h
      · exact (hnotG' h).elim
    refine mem_isolatedVertsOfEdgeSet.mpr
      ⟨hwT, fun hTA ↦ hnotG (G.hB (h1 ▸ hTA)), fun hTB ↦ hnotG' (G'.hB (h2 ▸ hTB)), fun u hu ↦ ?_⟩
    obtain ⟨hne, heT⟩ := hu
    exact hiso u ⟨hne, hT_keep _ heT (fun h ↦ hnotG (h w (Sym2.mem_mk_left w u)))
      (fun h ↦ hnotG' (h w (Sym2.mem_mk_left w u)))⟩
  have hc1_ex : ∀ i, ∃ w ∈ (P₁ i).support, w ∈ SP ∨ (w ∈ LP ∧ w ∈ B₁) := fun i ↦ by
    by_cases hhit : ∃ x ∈ (W₁ i).support, x ∈ SP
    · obtain ⟨x, hx, hxS⟩ := hhit; exact ⟨x, hW₁_sub i x hx, Or.inl hxS⟩
    · push Not at hhit
      exact ⟨b₁' i, hW₁_sub i (b₁' i) (W₁ i).end_mem_support,
        Or.inr ⟨mem_reachableAvoiding.mpr ⟨a₁ i, ha₁ i, W₁ i, hhit⟩, hb₁' i⟩⟩
  have hc3_ex : ∀ i, ∃ w ∈ (P₃ i).support, w ∈ SP ∨ (w ∈ RP ∧ w ∈ B₃) := fun i ↦ by
    by_cases hhit : ∃ x ∈ (W₃ i).support, x ∈ SP
    · obtain ⟨x, hx, hxS⟩ := hhit; exact ⟨x, hW₃_sub i x hx, Or.inl hxS⟩
    · push Not at hhit
      exact ⟨b₃' i, hW₃_sub i (b₃' i) (W₃ i).end_mem_support,
        Or.inr ⟨mem_reachableAvoiding.mpr ⟨a₃ i, ha₃ i, W₃ i, hhit⟩, hb₃' i⟩⟩
  let HasSlot2 : Fin n → Prop := fun w ↦
    w ∈ SP ∨ (w ∈ LP ∧ w ∈ G'.V) ∨ (w ∈ RP ∧ w ∈ G.V) ∨
    (w ∉ SP ∧ w ∉ LP ∧ w ∉ RP ∧ w ∉ IP ∧ 2 ≤ M w) ∨ (w ∈ IP ∧ M w = 3)
  have hc2_ex : ∀ j, ∃ w ∈ (P₂ j).support, HasSlot2 w := by
    intro j; by_contra hno; push Not at hno
    let isBlue : Fin n → Prop := fun w ↦ w ∈ LP ∨ (w ∈ IP ∧ w ∈ G.V)
    have hblue_start : isBlue (a₂ j) := by
      have haG : a₂ j ∈ G.V := G.hB (h1 ▸ ha₂ j)
      have haT : a₂ j ∈ T.V := T.hA (ha₂ j)
      have hM2 : 2 ≤ M (a₂ j) := by simp only [M, mG, mT, mG', haG, haT, ↓reduceIte]; omega
      have hns := hno (a₂ j) (P₂ j).start_mem_support
      simp only [HasSlot2, not_or, not_and] at hns
      by_cases hL : a₂ j ∈ LP
      · exact Or.inl hL
      · by_cases hI : a₂ j ∈ IP
        · exact Or.inr ⟨hI, haG⟩
        · exact (hns.2.2.2.1 hns.1 hL (fun h ↦ hns.2.2.1 h haG) hI hM2).elim
    have hnot_blue_end : ¬ isBlue (b₂ j) := by
      have hbG' : b₂ j ∈ G'.V := G'.hB (h2 ▸ hb₂ j)
      have hbT : b₂ j ∈ T.V := T.hB (hb₂ j)
      have hns := hno (b₂ j) (P₂ j).end_mem_support
      simp only [HasSlot2, not_or, not_and] at hns
      rintro (hL | ⟨hI, hG⟩)
      · exact hns.2.1 hL hbG'
      · exact hns.2.2.2.2 hI (by simp only [M, mG, mT, mG', hG, hbT, hbG', ↓reduceIte])
    have hstep : ∀ {u v : Fin n} (w : (graphOfEdgeSet E_T).Walk u v),
        (∀ x ∈ w.support, x ∈ (P₂ j).support) → isBlue u → ¬ isBlue v → False := by
      intro u v w hw hbu hnbv
      induction w with
      | nil => exact hnbv hbu
      | @cons u y z huy _ ih =>
        by_cases hby : isBlue y
        · exact ih (fun x hx ↦ hw x (List.mem_cons_of_mem u hx)) hby hnbv
        · have hu_supp : u ∈ (P₂ j).support := hw u (SimpleGraph.Walk.start_mem_support _)
          have hy_supp : y ∈ (P₂ j).support := hw y (by simp [SimpleGraph.Walk.support_cons])
          have hns_u := hno u hu_supp
          have hns_y := hno y hy_supp
          simp only [HasSlot2, not_or, not_and] at hns_u hns_y
          have huT : u ∈ T.V := hwalk_V hET (T.hA (ha₂ j)) (P₂ j) u hu_supp
          have hyT : y ∈ T.V := hwalk_V hET (T.hA (ha₂ j)) (P₂ j) y hy_supp
          have hu_notG' : u ∉ G'.V := by
            rcases hbu with huL | ⟨huI, huG⟩
            · exact fun h ↦ hns_u.2.1 huL h
            · intro hG'
              exact hns_u.2.2.2.2 huI (by simp only [M, mG, mT, mG', huG, huT, hG', ↓reduceIte])
          have hy_notG : y ∉ G.V := by
            intro hyG
            by_cases hyL : y ∈ LP
            · exact hby (Or.inl hyL)
            · by_cases hyR : y ∈ RP
              · exact hns_y.2.2.1 hyR hyG
              · by_cases hyI : y ∈ IP
                · exact hby (Or.inr ⟨hyI, hyG⟩)
                · exact hns_y.2.2.2.1 hns_y.1 hyL hyR hyI
                    (by simp only [M, mG, mT, mG', hyG, hyT, ↓reduceIte]; omega)
          obtain ⟨hne, heT⟩ := huy
          have huy_TP : (graphOfEdgeSet E_TP).Adj u y := ⟨hne, hT_keep _ heT
            (fun h ↦ hy_notG (h y (Sym2.mem_mk_right u y)))
            (fun h ↦ hu_notG' (h u (Sym2.mem_mk_left u y)))⟩
          rcases hbu with huL | ⟨huI, _⟩
          · exact hby (Or.inl (mem_reachableAvoiding_of_adj huL huy_TP hns_y.1))
          · exact (mem_isolatedVertsOfEdgeSet.mp huI).2.2.2 y huy_TP
    exact hstep (P₂ j) (fun _ h ↦ h) hblue_start hnot_blue_end
  choose c₁ hc₁_mem hc₁_prop using hc1_ex
  choose c₂ hc₂_mem hc₂_prop using hc2_ex
  choose c₃ hc₃_mem hc₃_prop using hc3_ex
  have hc₁_inj : Function.Injective c₁ := fun i₁ i₂ hEq ↦ by
    by_contra hne; exact List.disjoint_left.mp (hdisj₁ hne) (hc₁_mem i₁) (hEq ▸ hc₁_mem i₂)
  have hc₂_inj : Function.Injective c₂ := fun i₁ i₂ hEq ↦ by
    by_contra hne; exact List.disjoint_left.mp (hdisj₂ hne) (hc₂_mem i₁) (hEq ▸ hc₂_mem i₂)
  have hc₃_inj : Function.Injective c₃ := fun i₁ i₂ hEq ↦ by
    by_contra hne; exact List.disjoint_left.mp (hdisj₃ hne) (hc₃_mem i₁) (hEq ▸ hc₃_mem i₂)
  let img1 := Finset.univ.image c₁
  let img2 := Finset.univ.image c₂
  let img3 := Finset.univ.image c₃
  have himg1_sub : img1 ⊆ TP.V := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (G.walk_mem_V (G.hA (ha₁ i)) (P₁ i) (c₁ i) (hc₁_mem i)))
  have himg2_sub : img2 ⊆ TP.V := fun w hw ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (hwalk_V hET (T.hA (ha₂ j)) (P₂ j) (c₂ j) (hc₂_mem j)))
  have himg3_sub : img3 ⊆ TP.V := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_right _ (G'.walk_mem_V (G'.hA (ha₃ i)) (P₃ i) (c₃ i) (hc₃_mem i))
  have hIP_sub : IP ⊆ TP.V := fun w hw ↦ (mem_isolatedVertsOfEdgeSet.mp hw).1
  have hIT_sub : IT ⊆ TP.V := fun w hw ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_isolatedVertsOfEdgeSet.mp hw).1)
  have hpt : ∀ w ∈ TP.V,
      (if w ∈ img1 then 1 else 0) + (if w ∈ img2 then 1 else 0) +
        (if w ∈ img3 then 1 else 0) + (if w ∈ IP then 1 else 0) ≤
      (M w - 1) + (if w ∈ SP then 1 else 0) + (if w ∈ IT then 1 else 0) := by
    intro w hwV
    have hM_ge1 : 1 ≤ M w := by
      dsimp only [TP] at hwV
      rw [middleIntersectionRibbon_V, Finset.mem_union, Finset.mem_union] at hwV
      rcases hwV with (h | h) | h <;> simp only [M, mG, mT, mG', h, ↓reduceIte] <;> omega
    have h1_memG : w ∈ img1 → w ∈ G.V := fun hw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact G.walk_mem_V (G.hA (ha₁ i)) (P₁ i) (c₁ i) (hc₁_mem i)
    have h2_memT : w ∈ img2 → w ∈ T.V := fun hw ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact hwalk_V hET (T.hA (ha₂ j)) (P₂ j) (c₂ j) (hc₂_mem j)
    have h3_memG' : w ∈ img3 → w ∈ G'.V := fun hw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact G'.walk_mem_V (G'.hA (ha₃ i)) (P₃ i) (c₃ i) (hc₃_mem i)
    by_cases hwSP : w ∈ SP
    · have hnotI : w ∉ IP := Finset.disjoint_left.mp hSP_disj_IP hwSP
      have h1_le : (if w ∈ img1 then 1 else 0) ≤ mG w := by
        split_ifs with h1 <;> [simp [mG, h1_memG h1]; exact Nat.zero_le _]
      have h2_le : (if w ∈ img2 then 1 else 0) ≤ mT w := by
        split_ifs with h2 <;> [simp [mT, h2_memT h2]; exact Nat.zero_le _]
      have h3_le : (if w ∈ img3 then 1 else 0) ≤ mG' w := by
        split_ifs with h3 <;> [simp [mG', h3_memG' h3]; exact Nat.zero_le _]
      simp only [hwSP, hnotI, ↓reduceIte, add_zero]
      have : M w = mG w + mT w + mG' w := rfl
      omega
    · by_cases hwLP : w ∈ LP
      · have hnotRP : w ∉ RP := Finset.disjoint_left.mp hLP_disj_RP hwLP
        have hnotIP : w ∉ IP := fun h ↦ Finset.disjoint_left.mp hIP_disj_LP h hwLP
        have hnot3 : w ∉ img3 := fun h3 ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3
          exact (hc₃_prop i).elim hwSP (fun h ↦ hnotRP h.1)
        have h1_M : w ∈ img1 → 2 ≤ M w := fun h1w ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1w
          rcases hc₁_prop i with hS | ⟨_, hB⟩
          · exact (hwSP hS).elim
          · rw [hB1_eq, Finset.mem_inter, Finset.mem_union] at hB
            rcases hB.2 with hT | hG'
            · simp only [M, mG, mT, mG', hB.1, hT, ↓reduceIte]; omega
            · simp only [M, mG, mT, mG', hB.1, hG', ↓reduceIte]; omega
        have h2_G' : w ∈ img2 → w ∈ G'.V := fun h2w ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2w
          rcases hc₂_prop j with hS | ⟨_, hG'⟩ | ⟨hR, _⟩ | ⟨_, hnotL, _⟩ | ⟨hI, _⟩
          · exact (hwSP hS).elim
          · exact hG'
          · exact (hnotRP hR).elim
          · exact (hnotL hwLP).elim
          · exact (hnotIP hI).elim
        simp only [hwSP, hnotIP, hnot3, ↓reduceIte, add_zero]
        by_cases h1w : w ∈ img1 <;> by_cases h2w : w ∈ img2
        · have hM3 : M w = 3 := by
            simp only [M, mG, mT, mG', h1_memG h1w, h2_memT h2w, h2_G' h2w, ↓reduceIte]
          simp only [h1w, h2w, ↓reduceIte]; omega
        · have hM2 := h1_M h1w; simp only [h1w, h2w, ↓reduceIte]; omega
        · have hM2 : 2 ≤ M w := by
            simp only [M, mG, mT, mG', h2_memT h2w, h2_G' h2w, ↓reduceIte]; omega
          simp only [h1w, h2w, ↓reduceIte]; omega
        · simp only [h1w, h2w, ↓reduceIte]; omega
      · by_cases hwRP : w ∈ RP
        · have hnotIP : w ∉ IP := fun h ↦ Finset.disjoint_left.mp hIP_disj_RP h hwRP
          have hnot1 : w ∉ img1 := fun h1w ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1w
            exact (hc₁_prop i).elim hwSP (fun h ↦ hwLP h.1)
          have h3_M : w ∈ img3 → 2 ≤ M w := fun h3w ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3w
            rcases hc₃_prop i with hS | ⟨_, hB⟩
            · exact (hwSP hS).elim
            · rw [hB3_eq, Finset.mem_inter, Finset.mem_union] at hB
              rcases hB.2 with hG | hT
              · simp only [M, mG, mT, mG', hB.1, hG, ↓reduceIte]; omega
              · simp only [M, mG, mT, mG', hB.1, hT, ↓reduceIte]; omega
          have h2_G : w ∈ img2 → w ∈ G.V := fun h2w ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2w
            rcases hc₂_prop j with hS | ⟨hL, _⟩ | ⟨_, hG⟩ | ⟨_, _, hnotR, _⟩ | ⟨hI, _⟩
            · exact (hwSP hS).elim
            · exact (hwLP hL).elim
            · exact hG
            · exact (hnotR hwRP).elim
            · exact (hnotIP hI).elim
          simp only [hwSP, hnotIP, hnot1, ↓reduceIte, zero_add, add_zero]
          by_cases h2w : w ∈ img2 <;> by_cases h3w : w ∈ img3
          · have hM3 : M w = 3 := by
              simp only [M, mG, mT, mG', h2_G h2w, h2_memT h2w, h3_memG' h3w, ↓reduceIte]
            simp only [h2w, h3w, ↓reduceIte]; omega
          · have hM2 : 2 ≤ M w := by
              simp only [M, mG, mT, mG', h2_G h2w, h2_memT h2w, ↓reduceIte]; omega
            simp only [h2w, h3w, ↓reduceIte]; omega
          · have hM2 := h3_M h3w; simp only [h2w, h3w, ↓reduceIte]; omega
          · simp only [h2w, h3w, ↓reduceIte]; omega
        · have hnot1 : w ∉ img1 := fun h1w ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1w
            exact (hc₁_prop i).elim hwSP (fun h ↦ hwLP h.1)
          have hnot3 : w ∉ img3 := fun h3w ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3w
            exact (hc₃_prop i).elim hwSP (fun h ↦ hwRP h.1)
          by_cases hwIP : w ∈ IP
          · simp only [hwSP, hnot1, hnot3, hwIP, ↓reduceIte, zero_add, add_zero]
            by_cases h2w : w ∈ img2
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2w
              have hM3 : M (c₂ j) = 3 := by
                rcases hc₂_prop j with hS | ⟨hL, _⟩ | ⟨hR, _⟩ | ⟨_, _, _, hnotI, _⟩ | ⟨_, hM3⟩
                · exact (hwSP hS).elim
                · exact (hwLP hL).elim
                · exact (hwRP hR).elim
                · exact (hnotI hwIP).elim
                · exact hM3
              simp only [h2w, ↓reduceIte]; omega
            · simp only [h2w, ↓reduceIte, zero_add]
              by_cases hM1 : M w = 1
              · have hwIT : w ∈ IT := hIP_M1_mem_IT w hwIP hM1
                simp only [hwIT, ↓reduceIte]; omega
              · omega
          · simp only [hwSP, hnot1, hnot3, hwIP, ↓reduceIte, zero_add, add_zero]
            by_cases h2w : w ∈ img2
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2w
              have hM2 : 2 ≤ M (c₂ j) := by
                rcases hc₂_prop j with hS | ⟨hL, _⟩ | ⟨hR, _⟩ | ⟨_, _, _, _, hM2⟩ | ⟨hI, _⟩
                · exact (hwSP hS).elim
                · exact (hwLP hL).elim
                · exact (hwRP hR).elim
                · exact hM2
                · exact (hwIP hI).elim
              simp only [h2w, ↓reduceIte]; omega
            · simp only [h2w, ↓reduceIte]; omega
  have hsum := Finset.sum_le_sum hpt
  have hcard_sum : ∀ S : Finset (Fin n), S ⊆ TP.V →
      (∑ w ∈ TP.V, if w ∈ S then (1 : ℕ) else 0) = S.card := fun S hS ↦ by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  have hM_sum : ∑ w ∈ TP.V, (M w - 1) + TP.V.card = G.V.card + T.V.card + G'.V.card := by
    have hM_ge : ∀ w ∈ TP.V, 1 ≤ M w := fun w hwV ↦ by
      dsimp only [TP] at hwV
      rw [middleIntersectionRibbon_V, Finset.mem_union, Finset.mem_union] at hwV
      rcases hwV with (h | h) | h <;> simp only [M, mG, mT, mG', h, ↓reduceIte] <;> omega
    have h1s : ∑ w ∈ TP.V, (M w - 1) + ∑ _w ∈ TP.V, 1 = ∑ w ∈ TP.V, M w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw ↦ Nat.sub_add_cancel (hM_ge w hw)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1s
    rw [h1s]
    have hG_sub : G.V ⊆ TP.V := fun w hw ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hw)
    have hT_sub : T.V ⊆ TP.V := fun w hw ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hw)
    have hG'_sub : G'.V ⊆ TP.V := fun w hw ↦ Finset.mem_union_right _ hw
    simp only [M, Finset.sum_add_distrib, mG, mT, mG',
      hcard_sum G.V hG_sub, hcard_sum T.V hT_sub, hcard_sum G'.V hG'_sub]
  simp only [Finset.sum_add_distrib, hcard_sum img1 himg1_sub, hcard_sum img2 himg2_sub,
    hcard_sum img3 himg3_sub, hcard_sum IP hIP_sub, hcard_sum SP hSP_V,
    hcard_sum IT hIT_sub] at hsum
  have himg1_card : img1.card = G.A.card := by
    rw [Finset.card_image_of_injective _ hc₁_inj, Finset.card_univ, Fintype.card_fin, hcard1]
  have himg2_card : img2.card = mvsCard (graphOfEdgeSet E_T) T.A T.B := by
    rw [Finset.card_image_of_injective _ hc₂_inj, Finset.card_univ, Fintype.card_fin]
  have himg3_card : img3.card = G'.A.card := by
    rw [Finset.card_image_of_injective _ hc₃_inj, Finset.card_univ, Fintype.card_fin, hcard3]
  have hSP_card : SP.card = mvsCard (graphOfEdgeSet E_TP) TP.A TP.B := hSPmvs.2
  dsimp only [IP, IT] at hsum
  omega

/-- Inductive predicate stating that an edge `e` has all its endpoints shared by two distinct
factors in the chain `(ps, U)`. -/
def TouchesTwoChainFactors {n : ℕ} :
    List (Ribbon n × Ribbon n) → AugRibbon n → NonDiagEdge n → Prop
  | [], _, _ => False
  | (G₀, G'₀) :: rest, U, e =>
      let T := augChainOfSk rest U
      (∀ x ∈ e.1, x ∈ G₀.V ∧ x ∈ T.V) ∨
      (∀ x ∈ e.1, x ∈ G₀.V ∧ x ∈ G'₀.V) ∨
      (∀ x ∈ e.1, x ∈ T.V ∧ x ∈ G'₀.V) ∨
      TouchesTwoChainFactors rest U e

/-- Every edge of `augChainOfSk ps U` that has multiplicity `≥ 2`, or lies in `F_miss`, or lies in
some `Q ∈ Q_quasi`, touches two distinct factors of `(ps, U)`. -/
theorem activeLin_drop_touchesTwo {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      U ∈ permMiddleOfMidSet T₀ →
      let R := augChainOfSk ps U
      ∀ e ∈ R.toRibbon.edgeSupport,
        (2 ≤ R.E.count e ∨ e ∈ R.F_miss ∨ ∃ Q ∈ R.Q_quasi, e ∈ Q) →
        TouchesTwoChainFactors ps U e
  | 0, ps, T₀, U, hval, hU, e, he, hdrop => by
      classical
      obtain ⟨rfl, hT₀v, _⟩ := hval
      have hT₀sk := (Finset.mem_filter.mp hT₀v).2.2
      have hUprop := (mem_permMiddleOfMidSet_props hT₀sk hU).1
      have hUperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hU
      have heE : e ∈ U.E := Multiset.mem_toFinset.mp he
      rcases hdrop with hc2 | hF | ⟨Q, hQ, heQ⟩
      · change 2 ≤ U.E.count e at hc2
        have hc1 : U.E.count e = 1 :=
          Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hUprop) heE
        omega
      · exact hUperm.2.2.2.1 e hF heE
      · exact hUperm.2.2.2.2 Q hQ e heQ heE
  | j + 1, ps, T₀, U, hval, hU, e, he, hdrop => by
      classical
      obtain ⟨G₀, G'₀, rest, rfl, hrest, hG₀, hG'₀, _, _, _, _, _⟩ := hval
      have hG₀sk := (Finset.mem_filter.mp hG₀).2
      have hG'₀sk := (Finset.mem_filter.mp hG'₀).2
      have hG₀p := augLeftOfMid_isPermissible
        (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).2 hG₀sk
      have hG'₀p := augLeftOfMid_isPermissible
        (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).2 hG'₀sk
      set T := augChainOfSk rest U
      have hV_G : ∀ {e' : NonDiagEdge n},
          (e' ∈ G₀.E ∨ e' ∈ (augLeftOfMid G₀).F_miss ∨ ∃ Q ∈ (augLeftOfMid G₀).Q_quasi, e' ∈ Q) →
          ∀ x ∈ e'.1, x ∈ G₀.V := fun h x hx ↦ by
        rcases h with h1 | h2 | ⟨Q, hQ, heQ⟩
        · exact G₀.hE _ h1 x hx
        · exact (augLeftOfMid G₀).hF _ h2 x hx
        · exact (augLeftOfMid G₀).hQ Q hQ _ heQ x hx
      have hV_G' : ∀ {e' : NonDiagEdge n},
          (e' ∈ G'₀.E ∨ e' ∈ (augLeftOfMid G'₀).F_miss ∨ ∃ Q ∈ (augLeftOfMid G'₀).Q_quasi, e' ∈ Q) →
          ∀ x ∈ e'.1, x ∈ G'₀.V := fun h x hx ↦ by
        rcases h with h1 | h2 | ⟨Q, hQ, heQ⟩
        · exact G'₀.hE _ h1 x hx
        · exact (augLeftOfMid G'₀).hF _ h2 x hx
        · exact (augLeftOfMid G'₀).hQ Q hQ _ heQ x hx
      have hV_T : ∀ {e' : NonDiagEdge n},
          (e' ∈ T.E ∨ e' ∈ T.F_miss ∨ ∃ Q ∈ T.Q_quasi, e' ∈ Q) →
          ∀ x ∈ e'.1, x ∈ T.V := fun h x hx ↦ by
        rcases h with h1 | h2 | ⟨Q, hQ, heQ⟩
        · exact T.hE _ h1 x hx
        · exact T.hF _ h2 x hx
        · exact T.hQ Q hQ _ heQ x hx
      have heE : e ∈ G₀.E ∨ e ∈ T.E ∨ e ∈ G'₀.E := by
        have hm := Multiset.mem_toFinset.mp he
        change e ∈ G₀.E + T.E + G'₀.E at hm
        rcases Multiset.mem_add.mp hm with h12 | h3
        · rcases Multiset.mem_add.mp h12 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      have hdrop_split : (e ∈ G₀.E ∧ (e ∈ T.E ∨ e ∈ G'₀.E)) ∨
          (e ∈ T.E ∧ (e ∈ G₀.E ∨ e ∈ G'₀.E)) ∨
          (e ∈ G'₀.E ∧ (e ∈ G₀.E ∨ e ∈ T.E)) ∨
          (e ∈ T.E ∧ (2 ≤ T.E.count e ∨ e ∈ T.F_miss ∨ ∃ Q ∈ T.Q_quasi, e ∈ Q)) ∨
          (e ∈ (augLeftOfMid G₀).F_miss ∨ ∃ Q ∈ (augLeftOfMid G₀).Q_quasi, e ∈ Q) ∨
          (e ∈ T.F_miss ∨ ∃ Q ∈ T.Q_quasi, e ∈ Q) ∨
          (e ∈ (augLeftOfMid G'₀).F_miss ∨ ∃ Q ∈ (augLeftOfMid G'₀).Q_quasi, e ∈ Q) := by
        rcases hdrop with hc2 | hF | ⟨Q, hQ, heQ⟩
        · change 2 ≤ (G₀.E + T.E + G'₀.E).count e at hc2
          rw [Multiset.count_add, Multiset.count_add] at hc2
          have hG1 : G₀.E.count e ≤ 1 := by
            by_cases h : e ∈ G₀.E
            · rw [Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hG₀sk.1) h]
            · rw [Multiset.count_eq_zero.mpr h]; exact Nat.zero_le _
          have hG'1 : G'₀.E.count e ≤ 1 := by
            by_cases h : e ∈ G'₀.E
            · rw [Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hG'₀sk.1) h]
            · rw [Multiset.count_eq_zero.mpr h]; exact Nat.zero_le _
          by_cases hT2 : 2 ≤ T.E.count e
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Multiset.count_pos.mp (by omega), Or.inl hT2⟩)))
          · by_cases hGm : e ∈ G₀.E
            · have hpos : 0 < T.E.count e ∨ 0 < G'₀.E.count e := by omega
              exact Or.inl ⟨hGm, hpos.imp Multiset.count_pos.mp Multiset.count_pos.mp⟩
            · have hGc0 : G₀.E.count e = 0 := Multiset.count_eq_zero.mpr hGm
              have hTpos : 0 < T.E.count e := by omega
              have hG'pos : 0 < G'₀.E.count e := by omega
              exact Or.inr (Or.inl ⟨Multiset.count_pos.mp hTpos,
                Or.inr (Multiset.count_pos.mp hG'pos)⟩)
        · change e ∈ (augLeftOfMid G₀).F_miss ∪ T.F_miss ∪ (augLeftOfMid G'₀).F_miss at hF
          rcases Finset.mem_union.mp hF with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h1)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h2))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
        · change Q ∈ (augLeftOfMid G₀).Q_quasi + T.Q_quasi + (augLeftOfMid G'₀).Q_quasi at hQ
          rcases Multiset.mem_add.mp hQ with h12 | h3
          · rcases Multiset.mem_add.mp h12 with h1 | h2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨Q, h1, heQ⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨Q, h2, heQ⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Q, h3, heQ⟩))))))
      rcases hdrop_split with ⟨h1, h2 | h3⟩ | ⟨h2, h1 | h3⟩ | ⟨h3, h1 | h2⟩ | ⟨h2, hT⟩ | hG_ind |
          hT_ind | hG'_ind
      · exact Or.inl fun x hx ↦ ⟨G₀.hE _ h1 x hx, T.hE _ h2 x hx⟩
      · exact Or.inr (Or.inl fun x hx ↦ ⟨G₀.hE _ h1 x hx, G'₀.hE _ h3 x hx⟩)
      · exact Or.inl fun x hx ↦ ⟨G₀.hE _ h1 x hx, T.hE _ h2 x hx⟩
      · exact Or.inr (Or.inr (Or.inl fun x hx ↦ ⟨T.hE _ h2 x hx, G'₀.hE _ h3 x hx⟩))
      · exact Or.inr (Or.inl fun x hx ↦ ⟨G₀.hE _ h1 x hx, G'₀.hE _ h3 x hx⟩)
      · exact Or.inr (Or.inr (Or.inl fun x hx ↦ ⟨T.hE _ h2 x hx, G'₀.hE _ h3 x hx⟩))
      · exact Or.inr (Or.inr (Or.inr (activeLin_drop_touchesTwo hrest hU e
          (Multiset.mem_toFinset.mpr h2) hT)))
      · rcases heE with h1 | h2 | h3
        · rcases hG_ind with hF | ⟨Q, hQ, heQ⟩
          · exact (hG₀p.2.2.2.1 e hF h1).elim
          · exact (hG₀p.2.2.2.2 Q hQ e heQ h1).elim
        · exact Or.inl fun x hx ↦ ⟨hV_G (Or.inr hG_ind) x hx, T.hE _ h2 x hx⟩
        · exact Or.inr (Or.inl fun x hx ↦ ⟨hV_G (Or.inr hG_ind) x hx, G'₀.hE _ h3 x hx⟩)
      · rcases heE with h1 | h2 | h3
        · exact Or.inl fun x hx ↦ ⟨G₀.hE _ h1 x hx, hV_T (Or.inr hT_ind) x hx⟩
        · exact Or.inr (Or.inr (Or.inr (activeLin_drop_touchesTwo hrest hU e
            (Multiset.mem_toFinset.mpr h2) (Or.inr hT_ind))))
        · exact Or.inr (Or.inr (Or.inl fun x hx ↦ ⟨hV_T (Or.inr hT_ind) x hx, G'₀.hE _ h3 x hx⟩))
      · rcases heE with h1 | h2 | h3
        · exact Or.inr (Or.inl fun x hx ↦ ⟨G₀.hE _ h1 x hx, hV_G' (Or.inr hG'_ind) x hx⟩)
        · exact Or.inr (Or.inr (Or.inl fun x hx ↦ ⟨T.hE _ h2 x hx, hV_G' (Or.inr hG'_ind) x hx⟩))
        · rcases hG'_ind with hF | ⟨Q, hQ, heQ⟩
          · exact (hG'₀p.2.2.2.1 e hF h3).elim
          · exact (hG'₀p.2.2.2.2 Q hQ e heQ h3).elim

/-- **Iterated active-linearization Menger tradeoff** along any valid chain `(ps, T₀)` and middle
`U ∈ permMiddleOfMidSet T₀`. -/
theorem aug_chain_tradeoff_lin_nat {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      U ∈ permMiddleOfMidSet T₀ →
      let R := (augChainOfSk ps U).toRibbon
      ∀ {E_lin : Finset (NonDiagEdge n)} (_hE : E_lin ⊆ R.edgeSupport),
        (∀ e ∈ R.edgeSupport \ E_lin, TouchesTwoChainFactors ps U e) →
        R.V.card + (isolatedVertsOfEdgeSet R E_lin).card + chainPairBdSum ps + T₀.A.card ≤
          T₀.V.card + chainPairVertSum ps + mvsCard (graphOfEdgeSet E_lin) R.A R.B
  | 0, ps, T₀, U, hval, hU, E_lin, hE, hdrop => by
      classical
      obtain ⟨rfl, hT₀v, _⟩ := hval
      obtain ⟨_, hT₀mid, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
      obtain ⟨_, hsk, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hU
      have hUperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hU
      have hUmid : U.toRibbon.IsMiddle := (Ribbon.isMiddle_iff_midSkeleton _).mpr (hsk ▸ hT₀mid)
      have hE_eq : E_lin = U.toRibbon.edgeSupport := Finset.Subset.antisymm hE fun e he ↦ by
        by_contra hnot
        exact hdrop e (Finset.mem_sdiff.mpr ⟨he, hnot⟩)
      have hG_eq : graphOfEdgeSet E_lin = U.toRibbon.simpleGraph := by
        ext x y
        simp only [graphOfEdgeSet, Ribbon.simpleGraph_adj, hE_eq, Ribbon.edgeSupport_eq,
          Multiset.mem_toFinset]
      have hI0 : isolatedVertsOfEdgeSet U.toRibbon E_lin = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hv
        obtain ⟨hvV, hnotA, hnotB, hiso⟩ := mem_isolatedVertsOfEdgeSet.mp hv
        obtain ⟨u, hu, hvu⟩ := hUperm.1 v hvV
        refine hvu.elim fun w ↦ ?_
        cases w with
        | nil => rcases Finset.mem_union.mp hu with h | h <;> [exact hnotA h; exact hnotB h]
        | @cons _ y _ hvy _ => exact hiso y (hG_eq.symm ▸ hvy)
      have hmvs : mvsCard (graphOfEdgeSet E_lin) U.toRibbon.A U.toRibbon.B = U.toRibbon.A.card := by
        rw [hG_eq]; exact hUmid.1.1.2.symm
      have hUV : U.toRibbon.V = T₀.V := by
        simpa using congrArg Ribbon.V hsk
      have hUA : U.toRibbon.A = T₀.A := by
        simpa using congrArg Ribbon.A hsk
      change U.toRibbon.V.card + (isolatedVertsOfEdgeSet U.toRibbon E_lin).card +
          chainPairBdSum [] + T₀.A.card ≤
        T₀.V.card + chainPairVertSum [] + mvsCard (graphOfEdgeSet E_lin) U.toRibbon.A U.toRibbon.B
      rw [hI0, Finset.card_empty, hmvs, hUV, hUA]
      simp
  | j + 1, ps, T₀, U, hval, hU, E_lin, hE, hdrop => by
      classical
      obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid_sk, _, _, _, _⟩ := hval
      have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      set T_aug := augChainOfSk rest U
      have hvab := augChainOfSk_vab rest (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
        (congrArg Ribbon.B hsk)
      have hmid_U : IsMiddleIntersectionRibbon G₀ T_aug.toRibbon G'₀ := by
        have hV : T_aug.toRibbon.V = (chainRibbon rest T₀).V := hvab.1
        have hA : T_aug.toRibbon.A = (chainRibbon rest T₀).A := hvab.2.1
        have hB : T_aug.toRibbon.B = (chainRibbon rest T₀).B := hvab.2.2
        rcases hmid_sk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hIL : leftIntersectVerts G₀ T_aug.toRibbon G'₀ =
            leftIntersectVerts G₀ (chainRibbon rest T₀) G'₀ := by
          rw [leftIntersectVerts_eq, leftIntersectVerts_eq, hV]
        have hIR : rightIntersectVerts G₀ T_aug.toRibbon G'₀ =
            rightIntersectVerts G₀ (chainRibbon rest T₀) G'₀ := by
          rw [rightIntersectVerts_eq, rightIntersectVerts_eq, hV]
        exact ⟨h1, h2, h3.trans hA.symm, hB.trans h4, hIL ▸ h5, hIR ▸ h6, hIL ▸ hIR ▸ h7⟩
      have hTP_eq : (augChainOfSk ((G₀, G'₀) :: rest) U).toRibbon =
          middleIntersectionRibbon G₀ T_aug.toRibbon G'₀ hmid_U.2.2.1 hmid_U.2.2.2.1 := by
        apply Ribbon.ext <;> rfl
      let E_T : Finset (NonDiagEdge n) := T_aug.toRibbon.edgeSupport.filter fun e ↦
        e ∈ E_lin ∨ (∀ x ∈ e.1, x ∈ G₀.V) ∨ (∀ x ∈ e.1, x ∈ G'₀.V)
      have hET_sub : E_T ⊆ T_aug.toRibbon.edgeSupport := Finset.filter_subset _ _
      have htouch_sub : ∀ (qs : List (Ribbon n × Ribbon n)) (e : NonDiagEdge n),
          TouchesTwoChainFactors qs U e → ∀ x ∈ e.1, x ∈ (augChainOfSk qs U).V := by
        intro qs
        induction qs with
        | nil => intro _ h; exact h.elim
        | cons q rs ih =>
          intro e ht x hx
          rcases ht with h1 | h2 | h3 | h4
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h1 x hx).1)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h2 x hx).1)
          · exact Finset.mem_union_right _ (h3 x hx).2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ih e h4 x hx))
      have hG_keep : ∀ e ∈ G₀.edgeSupport, (∃ u ∈ e.1, u ∉ T_aug.toRibbon.V ∧ u ∉ G'₀.V) →
          e ∈ E_lin := by
        intro e heG ⟨u, hue, huT, huG'⟩
        by_contra hnot
        have heTP : e ∈ (augChainOfSk ((G₀, G'₀) :: rest) U).toRibbon.edgeSupport := by
          simp only [Ribbon.edgeSupport_eq, Multiset.mem_toFinset] at heG ⊢
          change e ∈ G₀.E + T_aug.E + G'₀.E
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl heG)))
        rcases hdrop e (Finset.mem_sdiff.mpr ⟨heTP, hnot⟩) with h1 | h2 | h3 | h4
        · exact huT (h1 u hue).2
        · exact huG' (h2 u hue).2
        · exact huG' (h3 u hue).2
        · exact huT (htouch_sub rest e h4 u hue)
      have hG'_keep : ∀ e ∈ G'₀.edgeSupport, (∃ u ∈ e.1, u ∉ G₀.V ∧ u ∉ T_aug.toRibbon.V) →
          e ∈ E_lin := by
        intro e heG' ⟨u, hue, huG, huT⟩
        by_contra hnot
        have heTP : e ∈ (augChainOfSk ((G₀, G'₀) :: rest) U).toRibbon.edgeSupport := by
          simp only [Ribbon.edgeSupport_eq, Multiset.mem_toFinset] at heG' ⊢
          change e ∈ G₀.E + T_aug.E + G'₀.E
          exact Multiset.mem_add.mpr (Or.inr heG')
        rcases hdrop e (Finset.mem_sdiff.mpr ⟨heTP, hnot⟩) with h1 | h2 | h3 | h4
        · exact huG (h1 u hue).1
        · exact huG (h2 u hue).1
        · exact huT (h3 u hue).1
        · exact huT (htouch_sub rest e h4 u hue)
      have hT_keep : ∀ e ∈ E_T, ¬ (∀ x ∈ e.1, x ∈ G₀.V) → ¬ (∀ x ∈ e.1, x ∈ G'₀.V) →
          e ∈ E_lin := fun e he h1 h2 ↦ by
        rcases (Finset.mem_filter.mp he).2 with hE | hG | hG'
        · exact hE
        · exact (h1 hG).elim
        · exact (h2 hG').elim
      have hdrop_T : ∀ e ∈ T_aug.toRibbon.edgeSupport \ E_T, TouchesTwoChainFactors rest U e := by
        intro e he
        obtain ⟨heT, hnotET⟩ := Finset.mem_sdiff.mp he
        have hnot3 : ¬ (e ∈ E_lin ∨ (∀ x ∈ e.1, x ∈ G₀.V) ∨ (∀ x ∈ e.1, x ∈ G'₀.V)) :=
          fun h ↦ hnotET (Finset.mem_filter.mpr ⟨heT, h⟩)
        push Not at hnot3
        have heTP : e ∈ (augChainOfSk ((G₀, G'₀) :: rest) U).toRibbon.edgeSupport := by
          simp only [Ribbon.edgeSupport_eq, Multiset.mem_toFinset] at heT ⊢
          change e ∈ G₀.E + T_aug.E + G'₀.E
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr heT)))
        rcases hdrop e (Finset.mem_sdiff.mpr ⟨heTP, hnot3.1⟩) with h1 | h2 | h3 | h4
        · obtain ⟨x, hxe, hxnot⟩ := hnot3.2.1; exact (hxnot (h1 x hxe).1).elim
        · obtain ⟨x, hxe, hxnot⟩ := hnot3.2.1; exact (hxnot (h2 x hxe).1).elim
        · obtain ⟨x, hxe, hxnot⟩ := hnot3.2.2; exact (hxnot (h3 x hxe).2).elim
        · exact h4
      have hstep := intersection_tradeoff_step_edges hmid_U (hTP_eq ▸ hE) hET_sub hG_keep hG'_keep
        hT_keep
      have hih := aug_chain_tradeoff_lin_nat hrest hU hET_sub hdrop_T
      dsimp only [T_aug] at hstep hih
      rw [← hTP_eq] at hstep
      simp only [chainPairBdSum_cons,
        chainPairVertSum_cons] at hih ⊢
      omega

/-- Every vertex of `(augChainOfSk ps U).toRibbon` reaches both its left and right boundaries
whenever `IsValidMidIntChainSk` and `U ∈ permMiddleOfMidSet T₀`. -/
theorem aug_chain_connected {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      U ∈ permMiddleOfMidSet T₀ →
      ∀ v ∈ (augChainOfSk ps U).toRibbon.V,
        (∃ u ∈ (augChainOfSk ps U).toRibbon.A,
          (augChainOfSk ps U).toRibbon.simpleGraph.Reachable v u) ∧
        (∃ w ∈ (augChainOfSk ps U).toRibbon.B,
          (augChainOfSk ps U).toRibbon.simpleGraph.Reachable v w)
  | 0, ps, T₀, U, hval, hU => by
      classical
      obtain ⟨rfl, hT₀v, _⟩ := hval
      obtain ⟨_, hT₀mid, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
      obtain ⟨_, hsk, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hU
      have hUperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hU
      have hUmid : U.toRibbon.IsMiddle := (Ribbon.isMiddle_iff_midSkeleton _).mpr (hsk ▸ hT₀mid)
      intro v hv
      have hreach_A_B : ∀ a ∈ U.toRibbon.A,
          ∃ b ∈ U.toRibbon.B, U.toRibbon.simpleGraph.Reachable a b := by
        intro a ha
        by_contra hno; push Not at hno
        have hsep : IsVertexSep U.toRibbon.simpleGraph U.toRibbon.A U.toRibbon.B
            (U.toRibbon.A.erase a) := by
          intro x hx y hy w
          by_cases hxa : x = a
          · subst hxa; exact (hno y hy ⟨w⟩).elim
          · exact ⟨x, w.start_mem_support, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        have hle := mvsCard_le_card hsep
        rw [Finset.card_erase_of_mem ha, ← hUmid.1.1.2] at hle
        have hpos : 0 < U.toRibbon.A.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hreach_B_A : ∀ b ∈ U.toRibbon.B,
          ∃ a ∈ U.toRibbon.A, U.toRibbon.simpleGraph.Reachable b a := by
        intro b hb
        by_contra hno; push Not at hno
        have hsep : IsVertexSep U.toRibbon.simpleGraph U.toRibbon.A U.toRibbon.B
            (U.toRibbon.B.erase b) := by
          intro x hx y hy w
          by_cases hyb : y = b
          · subst hyb; exact (hno x hx ⟨w.reverse⟩).elim
          · exact ⟨y, w.end_mem_support, Finset.mem_erase.mpr ⟨hyb, hy⟩⟩
        have hle := mvsCard_le_card hsep
        rw [Finset.card_erase_of_mem hb, mvsCard_comm, ← hUmid.2.1.2] at hle
        have hpos : 0 < U.toRibbon.B.card := Finset.card_pos.mpr ⟨b, hb⟩
        omega
      obtain ⟨u, hu, hvu⟩ := hUperm.1 v hv
      rcases Finset.mem_union.mp hu with huA | huB
      · obtain ⟨b, hb, hub⟩ := hreach_A_B u huA
        exact ⟨⟨u, huA, hvu⟩, ⟨b, hb, hvu.trans hub⟩⟩
      · obtain ⟨a, ha, hua⟩ := hreach_B_A u huB
        exact ⟨⟨a, ha, hvu.trans hua⟩, ⟨u, huB, hvu⟩⟩
  | j + 1, ps, T₀, U, hval, hU => by
      obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid_sk, _, _, _, _⟩ := hval
      have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      set T_aug := augChainOfSk rest U
      have hvab := augChainOfSk_vab rest (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
        (congrArg Ribbon.B hsk)
      have hmid_U : IsMiddleIntersectionRibbon G₀ T_aug.toRibbon G'₀ := by
        have hV : T_aug.toRibbon.V = (chainRibbon rest T₀).V := hvab.1
        have hA : T_aug.toRibbon.A = (chainRibbon rest T₀).A := hvab.2.1
        have hB : T_aug.toRibbon.B = (chainRibbon rest T₀).B := hvab.2.2
        rcases hmid_sk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hIL : leftIntersectVerts G₀ T_aug.toRibbon G'₀ =
            leftIntersectVerts G₀ (chainRibbon rest T₀) G'₀ := by
          rw [leftIntersectVerts_eq, leftIntersectVerts_eq, hV]
        have hIR : rightIntersectVerts G₀ T_aug.toRibbon G'₀ =
            rightIntersectVerts G₀ (chainRibbon rest T₀) G'₀ := by
          rw [rightIntersectVerts_eq, rightIntersectVerts_eq, hV]
        exact ⟨h1, h2, h3.trans hA.symm, hB.trans h4, hIL ▸ h5, hIR ▸ h6, hIL ▸ hIR ▸ h7⟩
      have hTP_eq : (augChainOfSk ((G₀, G'₀) :: rest) U).toRibbon =
          middleIntersectionRibbon G₀ T_aug.toRibbon G'₀ hmid_U.2.2.1 hmid_U.2.2.2.1 := by
        apply Ribbon.ext <;> rfl
      rw [hTP_eq]
      exact middleIntersection_connected hmid_U (aug_chain_connected hrest hU)

/-! ### Combined Excess-Edge + Charging Lower Bound (`excess_charging_lin`) -/

/-- **Combined spanning-forest deletion + `intersection_charging_lemma`**:
for any boundary-connected ribbon `R` (every vertex reaches both `R.A` and `R.B`), any subgraph
`(V₀, E₀)` with `E₀ ⊆ R.edgeSupport` and endpoints in `V₀`, and any linearization edge subset
`E_lin ⊆ R.edgeSupport`,
`|R.V| + |I_lin| + |E₀| ≤ |E_lin| + 2 * |R.edgeSupport \ E_lin| + |V₀| + |R.A|`. -/
theorem excess_charging_lin {n : ℕ} (R : Ribbon n)
    (hconn : ∀ v ∈ R.V,
      (∃ u ∈ R.A, R.simpleGraph.Reachable v u) ∧ (∃ w ∈ R.B, R.simpleGraph.Reachable v w))
    {V₀ : Finset (Fin n)} {E₀ : Finset (NonDiagEdge n)}
    (hE₀sub : E₀ ⊆ R.edgeSupport) (hE₀V : ∀ e ∈ E₀, ∀ x ∈ e.1, x ∈ V₀)
    {E_lin : Finset (NonDiagEdge n)} (hElin : E_lin ⊆ R.edgeSupport) :
    R.V.card + (isolatedVertsOfEdgeSet R E_lin).card + E₀.card ≤
      E_lin.card + 2 * (R.edgeSupport \ E_lin).card + V₀.card + R.A.card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hV : R.V = ∅ := Finset.eq_empty_of_isEmpty _
    have hE : E₀ = ∅ := Finset.eq_empty_of_isEmpty _
    have hI : isolatedVertsOfEdgeSet R E_lin = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hV, hE, hI]
  have _ : NeZero n := ⟨hn.ne'⟩
  let G₀ : SimpleGraph (Fin n) := graphOfEdgeSet E₀
  let comp₀ : Fin n → Finset (Fin n) := fun v ↦ V₀.filter (G₀.Reachable v)
  let Comps₀ : Finset (Finset (Fin n)) := V₀.image comp₀
  have hcomp₀_ne : ∀ C ∈ Comps₀, C.Nonempty := fun C hC ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.rfl⟩⟩
  let rep : Finset (Fin n) → Fin n := fun C ↦ if h : C.Nonempty then Classical.choose h else 0
  have hrep_mem : ∀ C ∈ Comps₀, rep C ∈ C := fun C hC ↦ by
    simp only [rep, hcomp₀_ne C hC, ↓reduceDIte]
    exact Classical.choose_spec (hcomp₀_ne C hC)
  let R₀ : Finset (Fin n) := Comps₀.image rep
  have hR₀V : R₀ ⊆ V₀ := fun r hr ↦ by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.mem_filter.mp (hrep_mem _ hC)).1
  have hreach₀ : ∀ v ∈ V₀, ∃ r ∈ R₀, ∃ p : G₀.Walk v r, ∀ x ∈ p.support, x ∈ V₀ := by
    intro v hv
    have hC : comp₀ v ∈ Comps₀ := Finset.mem_image_of_mem _ hv
    have hrC : rep (comp₀ v) ∈ comp₀ v := hrep_mem _ hC
    refine ⟨rep (comp₀ v), Finset.mem_image_of_mem _ hC, ?_⟩
    obtain ⟨p⟩ := (Finset.mem_filter.mp hrC).2
    refine ⟨p, fun x hx ↦ ?_⟩
    have hstep : ∀ {a b : Fin n} (q : G₀.Walk a b), a ∈ V₀ → ∀ y ∈ q.support, y ∈ V₀ := by
      intro a b q
      induction q with
      | @nil a => intro ha y hy; exact (by simpa using hy : y = a) ▸ ha
      | @cons a c b hac q' ih =>
        intro ha y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact ih (hE₀V _ hac.2 c (Sym2.mem_mk_right a c)) y hy'
    exact hstep p hv x hx
  obtain ⟨F₀, hF₀prop, hF₀card, hF₀reach⟩ := exists_bfs_forest_edges G₀ V₀ R₀ hR₀V hreach₀
  let F₀_nd : Finset (NonDiagEdge n) := E₀.filter fun e ↦ e.1 ∈ F₀
  have hF₀_sub : F₀_nd ⊆ E₀ := Finset.filter_subset _ _
  have hF₀_card_le : F₀_nd.card ≤ V₀.card := by
    have hinj : Finset.image (fun e : NonDiagEdge n ↦ e.1) F₀_nd ⊆ F₀ := fun s hs ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_filter.mp he).2
    calc F₀_nd.card = (F₀_nd.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ F₀.card := Finset.card_le_card hinj
      _ ≤ (V₀ \ R₀).card := hF₀card
      _ ≤ V₀.card := Finset.card_le_card Finset.sdiff_subset
  let E_ex : Finset (NonDiagEdge n) := E₀ \ F₀_nd
  have hEex_sub : E_ex ⊆ R.edgeSupport := Finset.sdiff_subset.trans hE₀sub
  have hEex_card : E₀.card ≤ E_ex.card + V₀.card := by
    have h : E_ex.card + F₀_nd.card = E₀.card := Finset.card_sdiff_add_card_eq_card hF₀_sub
    omega
  let R' := R.withEdges (R.edgeSupport \ E_ex) Finset.sdiff_subset
  have hF₀_in_R' : ∀ {a b : Fin n}, (SimpleGraph.fromEdgeSet (F₀ : Set (Sym2 (Fin n)))).Adj a b →
      R'.simpleGraph.Adj a b := by
    intro a b ⟨hmem, hne⟩
    have hG₀ab : G₀.Adj a b := (hF₀prop _ hmem).1
    refine Ribbon.simpleGraph_adj.mpr ⟨hne, ?_⟩
    simp only [R', Ribbon.withEdges_E,
      Finset.mem_val, Finset.mem_sdiff]
    refine ⟨hE₀sub hG₀ab.2, fun hEx ↦ (Finset.mem_sdiff.mp hEx).2
      (Finset.mem_filter.mpr ⟨hG₀ab.2, hmem⟩)⟩
  have hstep_R' : ∀ {a b : Fin n}, R.simpleGraph.Adj a b → R'.simpleGraph.Reachable a b := by
    intro a b hab
    obtain ⟨hne, heR⟩ := Ribbon.simpleGraph_adj.mp hab
    let e : NonDiagEdge n := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    by_cases heEx : e ∈ E_ex
    · have heE₀ : e ∈ E₀ := (Finset.mem_sdiff.mp heEx).1
      have haV₀ : a ∈ V₀ := hE₀V e heE₀ a (Sym2.mem_mk_left a b)
      have hbV₀ : b ∈ V₀ := hE₀V e heE₀ b (Sym2.mem_mk_right a b)
      obtain ⟨ra, hra, pa, _⟩ := hF₀reach a haV₀
      obtain ⟨rb, hrb, pb, _⟩ := hF₀reach b hbV₀
      let homG₀ : SimpleGraph.fromEdgeSet (F₀ : Set (Sym2 (Fin n))) →g G₀ :=
        ⟨id, fun {x y} h ↦ (hF₀prop _ h.1).1⟩
      have hG₀_pa : G₀.Reachable a ra := ⟨pa.map homG₀⟩
      have hG₀_pb : G₀.Reachable b rb := ⟨pb.map homG₀⟩
      have hG₀_ab : G₀.Adj a b := ⟨hne, heE₀⟩
      have hrarb : ra = rb := by
        obtain ⟨Ca, hCa, rfl⟩ := Finset.mem_image.mp hra
        obtain ⟨Cb, hCb, rfl⟩ := Finset.mem_image.mp hrb
        have hEqC : Ca = Cb := by
          obtain ⟨va, _, rfl⟩ := Finset.mem_image.mp hCa
          obtain ⟨vb, _, rfl⟩ := Finset.mem_image.mp hCb
          have hra_va : G₀.Reachable va (rep (comp₀ va)) :=
            (Finset.mem_filter.mp (hrep_mem _ hCa)).2
          have hrb_vb : G₀.Reachable vb (rep (comp₀ vb)) :=
            (Finset.mem_filter.mp (hrep_mem _ hCb)).2
          have hvab : G₀.Reachable va vb :=
            hra_va.trans (hG₀_pa.symm.trans (hG₀_ab.reachable.trans (hG₀_pb.trans hrb_vb.symm)))
          ext z; simp only [comp₀, Finset.mem_filter]
          exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, hvab.symm.trans h⟩, fun ⟨hz, h⟩ ↦ ⟨hz, hvab.trans h⟩⟩
        rw [hEqC]
      let homR' : SimpleGraph.fromEdgeSet (F₀ : Set (Sym2 (Fin n))) →g R'.simpleGraph :=
        ⟨id, fun {x y} h ↦ hF₀_in_R' h⟩
      have hpa' : R'.simpleGraph.Reachable a ra := ⟨pa.map homR'⟩
      have hpb' : R'.simpleGraph.Reachable b rb := ⟨pb.map homR'⟩
      exact hpa'.trans ((hrarb ▸ hpb').symm)
    · exact SimpleGraph.Adj.reachable (Ribbon.simpleGraph_adj.mpr ⟨hne, by
        simp only [R', Ribbon.withEdges_E,
          Finset.mem_val, Finset.mem_sdiff]
        exact ⟨Multiset.mem_toFinset.mpr heR, heEx⟩⟩)
  have hwalk_R' : ∀ {a b : Fin n}, R.simpleGraph.Walk a b → R'.simpleGraph.Reachable a b := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons x y z hxy _ ih => exact (hstep_R' hxy).trans ih
  have hreach_R' : ∀ {a b : Fin n}, R.simpleGraph.Reachable a b → R'.simpleGraph.Reachable a b :=
    fun hr ↦ hr.elim hwalk_R'
  have hconn' : ∀ v ∈ R'.V,
      (∃ u ∈ R'.A, R'.simpleGraph.Reachable v u) ∧ (∃ w ∈ R'.B, R'.simpleGraph.Reachable v w) :=
    fun v hv ↦ by
      obtain ⟨⟨u, hu, hvu⟩, ⟨w, hw, hvw⟩⟩ := hconn v hv
      exact ⟨⟨u, hu, hreach_R' hvu⟩, ⟨w, hw, hreach_R' hvw⟩⟩
  let E'_lin : Finset (NonDiagEdge n) := E_lin \ E_ex
  have hR'_supp : R'.edgeSupport = R.edgeSupport \ E_ex := by
    ext e
    simp only [R', Ribbon.withEdges_E,
      Ribbon.edgeSupport_eq, Multiset.mem_toFinset, Finset.mem_val]
  have hE'lin_sub : E'_lin ⊆ R'.edgeSupport := by
    rw [hR'_supp]; exact Finset.sdiff_subset_sdiff hElin (Finset.Subset.refl _)
  have hch := intersection_charging_lemma R' hconn' hE'lin_sub R.hA (isVertexSep_left _ _ _)
  dsimp only at hch
  have hI_le : (isolatedVertsOfEdgeSet R E_lin).card ≤
      (@Finset.filter _
        (fun v ↦ ∀ u : Fin n, ¬ (R'.withEdges E'_lin hE'lin_sub).simpleGraph.Adj v u)
        (Classical.decPred _) (R'.V \ (R'.A ∪ R'.B))).card := by
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨hvV, hnotA, hnotB, hiso⟩ := mem_isolatedVertsOfEdgeSet.mp hv
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_sdiff.mpr ⟨hvV, fun h ↦
        (Finset.mem_union.mp h).elim hnotA hnotB⟩, fun u hu ↦ ?_⟩
    obtain ⟨hne, hmem⟩ := Ribbon.simpleGraph_adj.mp hu
    have heE' : ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E'_lin := by
      simpa using hmem
    exact hiso u ⟨hne, (Finset.mem_sdiff.mp heE').1⟩
  have hE'filt_le : (E'_lin.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ R.A).card ≤ E'_lin.card :=
    Finset.card_filter_le _ _
  have hph_eq : R'.edgeSupport \ E'_lin = (R.edgeSupport \ E_lin) \ E_ex := by
    rw [hR'_supp]
    ext e; simp only [E'_lin, Finset.mem_sdiff]; tauto
  have hElin_split : E'_lin.card + (E_lin ∩ E_ex).card = E_lin.card :=
    Finset.card_sdiff_add_card_inter E_lin E_ex
  have hph_split : ((R.edgeSupport \ E_lin) \ E_ex).card + ((R.edgeSupport \ E_lin) ∩ E_ex).card =
      (R.edgeSupport \ E_lin).card := Finset.card_sdiff_add_card_inter _ _
  have hEex_split : (E_lin ∩ E_ex).card + ((R.edgeSupport \ E_lin) ∩ E_ex).card = E_ex.card := by
    have hdisj : Disjoint (E_lin ∩ E_ex) ((R.edgeSupport \ E_lin) ∩ E_ex) :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hL : e ∈ E_lin
      · exact Or.inl ⟨hL, h⟩
      · exact Or.inr ⟨⟨hEex_sub h, hL⟩, h⟩
  have hVA : (R.V \ R.A).card + R.A.card = R.V.card := Finset.card_sdiff_add_card_eq_card R.hA
  rw [hph_eq] at hch
  change (R.V \ R.A).card + _ ≤
    (E'_lin.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ R.A).card + 2 * ((R.edgeSupport \ E_lin) \ E_ex).card
    at hch
  omega

end Papers.arxiv_2111_09250
