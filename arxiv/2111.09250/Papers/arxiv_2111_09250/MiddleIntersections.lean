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

public import Papers.arxiv_2111_09250.RibbonFactoring

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Middle Intersections and the Intersection Tradeoff Lemma

Middle intersection patterns, connectivity, and the intersection tradeoff lemma from Section 6
(`psdness.tex:148-250`) of `arXiv:2111.09250`:

- `leftIntersectVerts`, `rightIntersectVerts`, `IsMiddleIntersectionRibbon`,
  `IsIteratedMiddleIntersection`: middle intersection patterns (`def:middle-intersection`,
  `rmk:middle-intersections`).
- `middleIntersection_connected` (`prop:intersection-connectivity`).
- `Ribbon.simpleMinGraph`, `Ribbon.isolatedMinVerts`, `intersection_tradeoff_step`,
  `intersection_tradeoff_lemma` (`lem:intersection-tradeoff-lemma`, `psdness.tex:239-250`) and
  its multi-step telescoped form `iterated_intersection_tradeoff`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph

/-! ### Middle intersections and connectivity (`def:middle-intersection`,
  `prop:intersection-connectivity`) -/

/-- Non-boundary vertices of `G` intersecting `T` or `G'`. -/
@[expose]
def leftIntersectVerts {n : ℕ} (G T G' : Ribbon n) : Finset (Fin n) :=
  (G.V \ G.B) ∩ (T.V ∪ G'.V)

/-- Set formula for `leftIntersectVerts`. -/
theorem leftIntersectVerts_eq {n : ℕ} (G T G' : Ribbon n) :
    leftIntersectVerts G T G' = (G.V \ G.B) ∩ (T.V ∪ G'.V) := rfl

/-- Non-boundary vertices of `G'` intersecting `G` or `T`. -/
@[expose]
def rightIntersectVerts {n : ℕ} (G T G' : Ribbon n) : Finset (Fin n) :=
  (G'.V \ G'.B) ∩ (G.V ∪ T.V)

/-- Set formula for `rightIntersectVerts`. -/
theorem rightIntersectVerts_eq {n : ℕ} (G T G' : Ribbon n) :
    rightIntersectVerts G T G' = (G'.V \ G'.B) ∩ (G.V ∪ T.V) := rfl

/-- A composable triple `(G, T, G'ᵀ)` is properly composable iff both intersection vertex sets are
empty. -/
theorem properlyComposable_triple_iff {n : ℕ} (G T G' : Ribbon n) (h1 : G.B = T.A)
    (h2 : T.B = G'.B) :
    (G.ProperlyComposable T ∧ (G.comp T h1).ProperlyComposable G'.transpose) ↔
      leftIntersectVerts G T G' = ∅ ∧ rightIntersectVerts G T G' = ∅ := by
  constructor
  · rintro ⟨⟨_, hGT⟩, ⟨_, hGTR'⟩⟩
    have hR' : (G.V ∪ T.V) ∩ G'.V = G'.B := by
      simpa [h2] using hGTR'
    constructor
    · ext x
      simp only [leftIntersectVerts, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hxG, hxnotB⟩ (hxT | hxG')
      · exact hxnotB (hGT ▸ Finset.mem_inter.mpr ⟨hxG, hxT⟩)
      · have hxG'B : x ∈ G'.B := hR' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxG, hxG'⟩
        have hxT : x ∈ T.V := T.hB (h2.symm ▸ hxG'B)
        exact hxnotB (hGT ▸ Finset.mem_inter.mpr ⟨hxG, hxT⟩)
    · ext x
      simp only [rightIntersectVerts, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hxG', hxnotB⟩ hxGT
      exact hxnotB (hR' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union.mpr hxGT, hxG'⟩)
  · rintro ⟨hL, hR⟩
    refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
    · ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hxG, hxT⟩
        by_contra hxnotB
        have : x ∈ leftIntersectVerts G T G' :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxG, hxnotB⟩, Finset.mem_union_left _ hxT⟩
        rw [hL] at this; exact Finset.notMem_empty x this
      · intro hxB; exact ⟨G.hB hxB, T.hA (h1 ▸ hxB)⟩
    · simp only [Ribbon.comp_V, Ribbon.comp_B, Ribbon.transpose_V,
      h2]
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxGT, hxG'⟩
        by_contra hxnotB
        have : x ∈ rightIntersectVerts G T G' :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxG', hxnotB⟩, Finset.mem_union.mpr hxGT⟩
        rw [hR] at this; exact Finset.notMem_empty x this
      · intro hxB; exact ⟨Or.inr (T.hB (h2.symm ▸ hxB)), G'.hB hxB⟩

/-- **Definition (`def:middle-intersection`, `psdness.tex:154-164`)**:
ribbon triple `(G, T, G')` forms a middle intersection iff `G, G'` are left ribbons,
`G.B = T.A`, `T.B = G'.B`, `G.A` is an MVS in `G` between `G.A` and `G.B ∪ leftIntersectVerts`,
`G'.A` is an MVS in `G'` between `G'.A` and `G'.B ∪ rightIntersectVerts`, and at least one
nontrivial intersection occurs. -/
@[expose]
def IsMiddleIntersectionRibbon {n : ℕ} (G T G' : Ribbon n) : Prop :=
  G.IsLeft ∧ G'.IsLeft ∧ G.B = T.A ∧ T.B = G'.B ∧
  IsMinVertexSep G.simpleGraph G.A (G.B ∪ leftIntersectVerts G T G') G.A ∧
  IsMinVertexSep G'.simpleGraph G'.A (G'.B ∪ rightIntersectVerts G T G') G'.A ∧
  ((leftIntersectVerts G T G').Nonempty ∨ (rightIntersectVerts G T G').Nonempty)

/-- Characterization of `IsMiddleIntersectionRibbon`. -/
theorem isMiddleIntersectionRibbon_iff {n : ℕ} (G T G' : Ribbon n) :
    IsMiddleIntersectionRibbon G T G' ↔
      G.IsLeft ∧ G'.IsLeft ∧ G.B = T.A ∧ T.B = G'.B ∧
      IsMinVertexSep G.simpleGraph G.A (G.B ∪ leftIntersectVerts G T G') G.A ∧
      IsMinVertexSep G'.simpleGraph G'.A (G'.B ∪ rightIntersectVerts G T G') G'.A ∧
      ((leftIntersectVerts G T G').Nonempty ∨ (rightIntersectVerts G T G').Nonempty) := Iff.rfl

/-- Resulting ribbon `T_P = G ∘ T ∘ G'ᵀ` of a middle intersection step. -/
@[expose]
def middleIntersectionRibbon {n : ℕ} (G T G' : Ribbon n) (h1 : G.B = T.A) (h2 : T.B = G'.B) :
    Ribbon n :=
  (G.comp T h1).comp G'.transpose h2

/-- Composition formula for `middleIntersectionRibbon`. -/
theorem middleIntersectionRibbon_eq {n : ℕ} (G T G' : Ribbon n)
    (h1 : G.B = T.A) (h2 : T.B = G'.B) :
    middleIntersectionRibbon G T G' h1 h2 = (G.comp T h1).comp G'.transpose h2 := rfl

/-- Vertex set of `middleIntersectionRibbon`. -/
theorem middleIntersectionRibbon_V {n : ℕ} (G T G' : Ribbon n) (h1 : G.B = T.A) (h2 : T.B = G'.B) :
    (middleIntersectionRibbon G T G' h1 h2).V = G.V ∪ T.V ∪ G'.V := rfl

/-- Edge multiset of `middleIntersectionRibbon`. -/
theorem middleIntersectionRibbon_E {n : ℕ} (G T G' : Ribbon n) (h1 : G.B = T.A) (h2 : T.B = G'.B) :
    (middleIntersectionRibbon G T G' h1 h2).E = G.E + T.E + G'.E := rfl

/-- Left boundary of `middleIntersectionRibbon`. -/
theorem middleIntersectionRibbon_A {n : ℕ} (G T G' : Ribbon n) (h1 : G.B = T.A) (h2 : T.B = G'.B) :
    (middleIntersectionRibbon G T G' h1 h2).A = G.A := rfl

/-- Right boundary of `middleIntersectionRibbon`. -/
theorem middleIntersectionRibbon_B {n : ℕ} (G T G' : Ribbon n) (h1 : G.B = T.A) (h2 : T.B = G'.B) :
    (middleIntersectionRibbon G T G' h1 h2).B = G'.A := rfl

/-- **Proposition (`prop:intersection-connectivity`, `psdness.tex:179-203`)**:
if `(G, T, G')` is a middle intersection and every vertex of `T` has paths in `T` to both `T.A`
and `T.B`, then every vertex of `T_P = G ∘ T ∘ G'ᵀ` has paths in `T_P` to both `T_P.A` and
`T_P.B`. -/
theorem middleIntersection_connected {n : ℕ} {G T G' : Ribbon n}
    (hmid : IsMiddleIntersectionRibbon G T G')
    (hTconn : ∀ v ∈ T.V,
      (∃ u ∈ T.A, T.simpleGraph.Reachable v u) ∧ (∃ w ∈ T.B, T.simpleGraph.Reachable v w)) :
    let TP := middleIntersectionRibbon G T G' hmid.2.2.1 hmid.2.2.2.1
    ∀ v ∈ TP.V,
      (∃ u ∈ TP.A, TP.simpleGraph.Reachable v u) ∧ (∃ w ∈ TP.B, TP.simpleGraph.Reachable v w) := by
  intro TP
  rcases hmid with ⟨hG, hG', h1, h2, hGmvs, hG'mvs, _⟩
  have hG_reach : ∀ {x y}, G.simpleGraph.Reachable x y → TP.simpleGraph.Reachable x y := fun hr ↦
    hr.mono' fun a b hab ↦ Ribbon.simpleGraph_adj.mpr
      ⟨(Ribbon.simpleGraph_adj.mp hab).1, by
        simp only [TP, middleIntersectionRibbon_E, Multiset.mem_add]
        exact Or.inl (Or.inl (Ribbon.simpleGraph_adj.mp hab).2)⟩
  have hT_reach : ∀ {x y}, T.simpleGraph.Reachable x y → TP.simpleGraph.Reachable x y := fun hr ↦
    hr.mono' fun a b hab ↦ Ribbon.simpleGraph_adj.mpr
      ⟨(Ribbon.simpleGraph_adj.mp hab).1, by
        simp only [TP, middleIntersectionRibbon_E, Multiset.mem_add]
        exact Or.inl (Or.inr (Ribbon.simpleGraph_adj.mp hab).2)⟩
  have hG'_reach : ∀ {x y}, G'.simpleGraph.Reachable x y → TP.simpleGraph.Reachable x y := fun hr ↦
    hr.mono' fun a b hab ↦ Ribbon.simpleGraph_adj.mpr
      ⟨(Ribbon.simpleGraph_adj.mp hab).1, by
        simp only [TP, middleIntersectionRibbon_E, Multiset.mem_add]
        exact Or.inr (Ribbon.simpleGraph_adj.mp hab).2⟩
  -- Every vertex in a left ribbon `L` reaches `L.A`
  have hleft_to_A : ∀ {L : Ribbon n}, L.IsLeft →
      ∀ v ∈ L.V, ∃ u ∈ L.A, L.simpleGraph.Reachable v u := by
    intro L hL v hvV
    by_cases hvB : v ∈ L.B
    · have hfr := leftFrontier_eq_self_of_isMVS ((hL.2.1 L.B L.hB).mpr rfl)
      rw [← hfr] at hvB
      obtain ⟨_, a, ha, w, _⟩ := mem_leftFrontier.mp hvB
      exact ⟨a, ha, ⟨w.reverse⟩⟩
    · obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hvV hvB)
      exact ⟨a, ha, ⟨w.reverse⟩⟩
  -- Every vertex in `T` reaches both `TP.A = G.A` and `TP.B = G'.A`
  have hT_both : ∀ v ∈ T.V,
      (∃ u ∈ G.A, TP.simpleGraph.Reachable v u) ∧ (∃ w ∈ G'.A, TP.simpleGraph.Reachable v w) := by
    intro v hv
    obtain ⟨⟨a, haT, hva⟩, ⟨b, hbT, hvb⟩⟩ := hTconn v hv
    obtain ⟨u, huG, hau⟩ := hleft_to_A hG a (G.hB (h1.symm ▸ haT))
    obtain ⟨w, hwG', hbw⟩ := hleft_to_A hG' b (G'.hB (h2 ▸ hbT))
    exact ⟨⟨u, huG, (hT_reach hva).trans (hG_reach hau)⟩,
      ⟨w, hwG', (hT_reach hvb).trans (hG'_reach hbw)⟩⟩
  -- Every `u ∈ G.A` reaches `G.B ∪ leftIntersectVerts G T G'` in `G` (else `G.A.erase u` is smaller
  -- MVS)
  have hGA_to_int : ∀ u ∈ G.A, ∃ z ∈ G.B ∪ leftIntersectVerts G T G',
    G.simpleGraph.Reachable u z := by
    intro u hu
    by_contra hno; push Not at hno
    have hsep : IsVertexSep G.simpleGraph G.A (G.B ∪ leftIntersectVerts G T G') (G.A.erase u) := by
      intro a ha b hb w
      by_cases hau : a = u
      · subst hau; exact (hno b hb ⟨w⟩).elim
      · exact ⟨a, w.start_mem_support, Finset.mem_erase.mpr ⟨hau, ha⟩⟩
    have hle := mvsCard_le_card hsep
    rw [Finset.card_erase_of_mem hu, ← hGmvs.2] at hle
    have hpos : 0 < G.A.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hG'A_to_int : ∀ u ∈ G'.A, ∃ z ∈ G'.B ∪ rightIntersectVerts G T G',
      G'.simpleGraph.Reachable u z := by
    intro u hu
    by_contra hno; push Not at hno
    have hsep : IsVertexSep G'.simpleGraph G'.A (G'.B ∪ rightIntersectVerts G T G')
        (G'.A.erase u) := by
      intro a ha b hb w
      by_cases hau : a = u
      · subst hau; exact (hno b hb ⟨w⟩).elim
      · exact ⟨a, w.start_mem_support, Finset.mem_erase.mpr ⟨hau, ha⟩⟩
    have hle := mvsCard_le_card hsep
    rw [Finset.card_erase_of_mem hu, ← hG'mvs.2] at hle
    have hpos : 0 < G'.A.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  -- Every `v ∈ G.V` reaches `G'.A`
  have hG_to_G'A : ∀ v ∈ G.V, ∃ w ∈ G'.A, TP.simpleGraph.Reachable v w := by
    intro v hvG
    obtain ⟨u, huA, hvu⟩ := hleft_to_A hG v hvG
    obtain ⟨z, hz, huz⟩ := hGA_to_int u huA
    have hzv : TP.simpleGraph.Reachable v z := hG_reach (hvu.trans huz)
    rcases Finset.mem_union.mp hz with hzB | hzI
    · obtain ⟨w, hw, hzw⟩ := (hT_both z (T.hA (h1 ▸ hzB))).2
      exact ⟨w, hw, hzv.trans hzw⟩
    · rcases Finset.mem_union.mp (Finset.mem_inter.mp hzI).2 with hzT | hzG'
      · obtain ⟨w, hw, hzw⟩ := (hT_both z hzT).2
        exact ⟨w, hw, hzv.trans hzw⟩
      · obtain ⟨w, hw, hzw⟩ := hleft_to_A hG' z hzG'
        exact ⟨w, hw, hzv.trans (hG'_reach hzw)⟩
  -- Every `v ∈ G'.V` reaches `G.A`
  have hG'_to_GA : ∀ v ∈ G'.V, ∃ u ∈ G.A, TP.simpleGraph.Reachable v u := by
    intro v hvG'
    obtain ⟨u, huA, hvu⟩ := hleft_to_A hG' v hvG'
    obtain ⟨z, hz, huz⟩ := hG'A_to_int u huA
    have hzv : TP.simpleGraph.Reachable v z := hG'_reach (hvu.trans huz)
    rcases Finset.mem_union.mp hz with hzB | hzI
    · obtain ⟨w, hw, hzw⟩ := (hT_both z (T.hB (h2.symm ▸ hzB))).1
      exact ⟨w, hw, hzv.trans hzw⟩
    · rcases Finset.mem_union.mp (Finset.mem_inter.mp hzI).2 with hzG | hzT
      · obtain ⟨w, hw, hzw⟩ := hleft_to_A hG z hzG
        exact ⟨w, hw, hzv.trans (hG_reach hzw)⟩
      · obtain ⟨w, hw, hzw⟩ := (hT_both z hzT).1
        exact ⟨w, hw, hzv.trans hzw⟩
  intro v hv
  simp only [TP, middleIntersectionRibbon_V, middleIntersectionRibbon_A,
    middleIntersectionRibbon_B, Finset.mem_union] at hv ⊢
  rcases hv with (hvG | hvT) | hvG'
  · obtain ⟨u, hu, hvu⟩ := hleft_to_A hG v hvG
    exact ⟨⟨u, hu, hG_reach hvu⟩, hG_to_G'A v hvG⟩
  · exact hT_both v hvT
  · obtain ⟨w, hw, hvw⟩ := hleft_to_A hG' v hvG'
    exact ⟨hG'_to_GA v hvG', ⟨w, hw, hG'_reach hvw⟩⟩

/-! ### Multi-edge-deleted graph and Intersection Tradeoff (`lem:intersection-tradeoff-lemma`) -/

namespace Ribbon

/-- Simple graph obtained from `R` by deleting all multi-edges (`R.E.count e = 1`),
as in `lem:intersection-tradeoff-lemma` (`psdness.tex:245`). -/
def simpleMinGraph {n : ℕ} (R : Ribbon n) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, R.E.count ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = 1
  symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hc⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization for `simpleMinGraph`. -/
@[simp]
theorem simpleMinGraph_adj {n : ℕ} {R : Ribbon n} {u v : Fin n} :
    R.simpleMinGraph.Adj u v ↔
      ∃ h : u ≠ v, R.E.count ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = 1 :=
  Iff.rfl

/-- `simpleMinGraph` is a subgraph of `simpleGraph`. -/
theorem simpleMinGraph_le_simpleGraph {n : ℕ} (R : Ribbon n) {u v : Fin n}
    (h : R.simpleMinGraph.Adj u v) : R.simpleGraph.Adj u v := by
  obtain ⟨hne, hc⟩ := simpleMinGraph_adj.mp h
  exact simpleGraph_adj.mpr ⟨hne, Multiset.count_pos.mp (by omega)⟩

/-- For a proper ribbon, `simpleMinGraph = simpleGraph`. -/
theorem simpleMinGraph_eq_of_isProper {n : ℕ} {R : Ribbon n} (hprop : R.IsProper) :
    R.simpleMinGraph = R.simpleGraph := by
  ext u v
  simp only [simpleMinGraph_adj, simpleGraph_adj]
  constructor
  · rintro ⟨h, hc⟩; exact ⟨h, Multiset.count_pos.mp (by omega)⟩
  · rintro ⟨h, hmem⟩; exact ⟨h, Multiset.count_eq_one_of_mem (isProper_iff.mp hprop) hmem⟩

/-- Set `I_{R, min}` of interior vertices `R.V \ (R.A ∪ R.B)` that are isolated in
`R.simpleMinGraph` (`psdness.tex:245`). -/
noncomputable def isolatedMinVerts {n : ℕ} (R : Ribbon n) : Finset (Fin n) := by
  classical
  exact (R.V \ (R.A ∪ R.B)).filter fun v ↦ ∀ u : Fin n, ¬ R.simpleMinGraph.Adj v u

/-- Membership characterization for `isolatedMinVerts`. -/
theorem mem_isolatedMinVerts {n : ℕ} {R : Ribbon n} {v : Fin n} :
    v ∈ R.isolatedMinVerts ↔
      v ∈ R.V ∧ v ∉ R.A ∧ v ∉ R.B ∧ ∀ u : Fin n, ¬ R.simpleMinGraph.Adj v u := by
  classical
  simp [isolatedMinVerts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Every walk in `R.simpleMinGraph` starting inside `R.V` stays inside `R.V`. -/
theorem walk_min_mem_V {n : ℕ} (R : Ribbon n) {a b : Fin n} (ha : a ∈ R.V)
    (w : R.simpleMinGraph.Walk a b) : ∀ x ∈ w.support, x ∈ R.V :=
  fun x hx ↦ walk_mem_V R ha (w.map ⟨id, fun h ↦ R.simpleMinGraph_le_simpleGraph h⟩) x
    (by simpa [SimpleGraph.Walk.support_map] using hx)

/-- Every MVS of `R.simpleMinGraph` between `R.A` and `R.B` is a subset of `R.V`. -/
theorem mvs_min_subset_V {n : ℕ} (R : Ribbon n) {S : Finset (Fin n)}
    (hS : IsMinVertexSep R.simpleMinGraph R.A R.B S) : S ⊆ R.V := by
  have hsub : S ∩ R.V ⊆ S := Finset.inter_subset_left
  have hsep : IsVertexSep R.simpleMinGraph R.A R.B (S ∩ R.V) := by
    intro a ha b hb w
    obtain ⟨x, hx, hxS⟩ := hS.1 a ha b hb w
    exact ⟨x, hx, Finset.mem_inter.mpr ⟨hxS, R.walk_min_mem_V (R.hA ha) w x hx⟩⟩
  have hEq : S ∩ R.V = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hS.2]; exact mvsCard_le_card hsep)
  intro x hx; rw [← hEq] at hx; exact (Finset.mem_inter.mp hx).2

/-- Every MVS of `R.simpleMinGraph` between `R.A` and `R.B` is disjoint from
`R.isolatedMinVerts`. -/
theorem mvs_min_disjoint_isolated {n : ℕ} (R : Ribbon n) {S : Finset (Fin n)}
    (hS : IsMinVertexSep R.simpleMinGraph R.A R.B S) : Disjoint S R.isolatedMinVerts := by
  rw [Finset.disjoint_left]
  intro w hwS hwI
  obtain ⟨_, hnotA, hnotB, hiso⟩ := mem_isolatedMinVerts.mp hwI
  have hsep : IsVertexSep R.simpleMinGraph R.A R.B (S.erase w) := by
    intro a ha b hb walk
    obtain ⟨x, hx, hxS⟩ := hS.1 a ha b hb walk
    refine ⟨x, hx, Finset.mem_erase.mpr ⟨fun hxw ↦ ?_, hxS⟩⟩
    subst hxw
    cases walk with
    | nil =>
      have : x = a := by simpa using hx
      exact hnotA (this ▸ ha)
    | @cons _ y _ hay w' =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hiso y hay
      · -- `x` appears on `w'`; since `x` has no neighbors, `w'` cannot step into or out of `x`!
        have hno_step : ∀ {u v : Fin n} (p : R.simpleMinGraph.Walk u v),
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
            · have ⟨hzx, _⟩ := ih h'
              exact (hiso u (hzx ▸ huz.symm)).elim
        exact hnotB ((hno_step w' hx').2 ▸ hb)
  have hle := mvsCard_le_card hsep
  rw [Finset.card_erase_of_mem hwS, ← hS.2] at hle
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w, hwS⟩
  omega

/-- For any linearization `S ⊆ R.edgeSupport` whose phantom edges all have multiplicity `≥ 2`,
`R.simpleMinGraph` is a subgraph of `(R.withEdges S hS).simpleGraph`. -/
theorem simpleMinGraph_le_linearization {n : ℕ} {R : Ribbon n} {E' : Finset (NonDiagEdge n)}
    (hE' : E' ⊆ R.edgeSupport) (hph : ∀ e ∈ R.edgeSupport \ E', 2 ≤ R.E.count e)
    {u v : Fin n} (h : R.simpleMinGraph.Adj u v) : (R.withEdges E' hE').simpleGraph.Adj u v := by
  obtain ⟨hne, hc⟩ := simpleMinGraph_adj.mp h
  refine simpleGraph_adj.mpr ⟨hne, ?_⟩
  let e : NonDiagEdge n := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩
  have hc' : R.E.count e = 1 := hc
  have heSup : e ∈ R.edgeSupport :=
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hc'.symm ▸ Nat.one_pos))
  by_contra hnot
  have h2 := hph e (Finset.mem_sdiff.mpr ⟨heSup, hnot⟩)
  omega

end Ribbon

/-- **One-step General Intersection Tradeoff Lemma (`lem:intersection-tradeoff-lemma`,
`psdness.tex:239-250`)**: for any left ribbons `G, G'` and arbitrary ribbon `T` forming a middle
intersection `T_P = G ∘ T ∘ G'ᵀ`,
`|V(T_P)| + |I_{T_P, min}| + |A_G| + |A_{G'}| + |S_{T, min}| ≤`
`|V(G)| + |V(T)| + |V(G')| + |I_{T, min}| + |S_{T_P, min}|`.
This general form telescopes cleanly across arbitrary recursive depth `k`
(`rmk:middle-intersections`). -/
theorem intersection_tradeoff_step {n : ℕ} {G T G' : Ribbon n}
    (hmid : IsMiddleIntersectionRibbon G T G') :
    let TP := middleIntersectionRibbon G T G' hmid.2.2.1 hmid.2.2.2.1
    TP.V.card + TP.isolatedMinVerts.card + G.A.card + G'.A.card +
        mvsCard T.simpleMinGraph T.A T.B ≤
      G.V.card + T.V.card + G'.V.card + T.isolatedMinVerts.card +
        mvsCard TP.simpleMinGraph TP.A TP.B := by
  classical
  intro TP
  rcases hmid with ⟨hG, hG', h1, h2, hGmvs, hG'mvs, _⟩
  let B₁ := G.B ∪ leftIntersectVerts G T G'
  let B₃ := G'.B ∪ rightIntersectVerts G T G'
  have hB1_eq : B₁ = G.V ∩ (T.V ∪ G'.V) := by
    ext x
    simp only [B₁, leftIntersectVerts, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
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
    simp only [B₃, rightIntersectVerts, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨⟨hxG', _⟩, hxGT⟩)
      · exact ⟨G'.hB hxB, Or.inr (T.hB (h2.symm ▸ hxB))⟩
      · exact ⟨hxG', hxGT⟩
    · rintro ⟨hxG', hxGT⟩
      by_cases hxB : x ∈ G'.B
      · exact Or.inl hxB
      · exact Or.inr ⟨⟨hxG', hxB⟩, hxGT⟩
  -- Shortened Menger paths `P₁` in `G` from `G.A` to `B₁`, `P₂` in `T.simpleMinGraph`, `P₃` in `G'`
  obtain ⟨a₁, b₁, P₁, ha₁, hb₁, _, hint₁, hdisj₁⟩ := mvsCard_eq_menger G.simpleGraph G.A B₁
  obtain ⟨a₂, b₂, P₂, ha₂, hb₂, _, _, hdisj₂⟩ := mvsCard_eq_menger T.simpleMinGraph T.A T.B
  obtain ⟨a₃, b₃, P₃, ha₃, hb₃, _, hint₃, hdisj₃⟩ := mvsCard_eq_menger G'.simpleGraph G'.A B₃
  have hcard1 : mvsCard G.simpleGraph G.A B₁ = G.A.card := hGmvs.2.symm
  have hcard3 : mvsCard G'.simpleGraph G'.A B₃ = G'.A.card := hG'mvs.2.symm
  -- Helper: lift any walk in `G` whose non-final vertices avoid `B₁` into `TP.simpleMinGraph`
  have hG_lift : ∀ {u v : Fin n} (w : G.simpleGraph.Walk u v),
      (∀ z ∈ w.support.dropLast, z ∉ B₁) →
      ∃ w' : TP.simpleMinGraph.Walk u v, w'.support = w.support := by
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
      have huy_min : TP.simpleMinGraph.Adj u y := by
        obtain ⟨hne, hmemG⟩ := Ribbon.simpleGraph_adj.mp huy
        refine Ribbon.simpleMinGraph_adj.mpr ⟨hne, ?_⟩
        let e : NonDiagEdge n := ⟨s(u, y), Sym2.mk_isDiag_iff.not.mpr hne⟩
        have hcG : G.E.count e = 1 :=
          Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hG.1) hmemG
        have hcT : T.E.count e = 0 := Multiset.count_eq_zero.mpr fun hT ↦
          hu_notTG' (Finset.mem_union_left _ (T.hE e hT u (Sym2.mem_mk_left u y)))
        have hcG' : G'.E.count e = 0 := Multiset.count_eq_zero.mpr fun hG'e ↦
          hu_notTG' (Finset.mem_union_right _ (G'.hE e hG'e u (Sym2.mem_mk_left u y)))
        simp only [TP, middleIntersectionRibbon_E, Multiset.count_add]
        dsimp only [e] at hcG hcT hcG'
        omega
      have hw'_dl : ∀ x ∈ w'.support.dropLast, x ∉ B₁ := fun x hx ↦ hw x (by
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w')]
        exact List.mem_cons_of_mem u hx)
      obtain ⟨q', hq'⟩ := ih hw'_dl
      exact ⟨SimpleGraph.Walk.cons huy_min q', by simp [hq']⟩
  -- Symmetric helper for `G'` avoiding `B₃`
  have hG'_lift : ∀ {u v : Fin n} (w : G'.simpleGraph.Walk u v),
      (∀ z ∈ w.support.dropLast, z ∉ B₃) →
      ∃ w' : TP.simpleMinGraph.Walk u v, w'.support = w.support := by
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
      have huy_min : TP.simpleMinGraph.Adj u y := by
        obtain ⟨hne, hmemG'⟩ := Ribbon.simpleGraph_adj.mp huy
        refine Ribbon.simpleMinGraph_adj.mpr ⟨hne, ?_⟩
        let e : NonDiagEdge n := ⟨s(u, y), Sym2.mk_isDiag_iff.not.mpr hne⟩
        have hcG' : G'.E.count e = 1 :=
          Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hG'.1) hmemG'
        have hcG : G.E.count e = 0 := Multiset.count_eq_zero.mpr fun hGe ↦
          hu_notGT (Finset.mem_union_left _ (G.hE e hGe u (Sym2.mem_mk_left u y)))
        have hcT : T.E.count e = 0 := Multiset.count_eq_zero.mpr fun hTe ↦
          hu_notGT (Finset.mem_union_right _ (T.hE e hTe u (Sym2.mem_mk_left u y)))
        simp only [TP, middleIntersectionRibbon_E, Multiset.count_add]
        dsimp only [e] at hcG hcT hcG'
        omega
      have hw'_dl : ∀ x ∈ w'.support.dropLast, x ∉ B₃ := fun x hx ↦ hw x (by
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w')]
        exact List.mem_cons_of_mem u hx)
      obtain ⟨q', hq'⟩ := ih hw'_dl
      exact ⟨SimpleGraph.Walk.cons huy_min q', by simp [hq']⟩
  -- Lift each shortened path in `P₁` and `P₃` into `TP.simpleMinGraph`
  have hP1_lift : ∀ i, ∃ b₁' ∈ B₁, ∃ w₁ : TP.simpleMinGraph.Walk (a₁ i) b₁',
      ∀ v ∈ w₁.support, v ∈ (P₁ i).support := by
    intro i
    have hhit : ∃ v ∈ (P₁ i).support, v ∈ B₁ := ⟨b₁ i, (P₁ i).end_mem_support, hb₁ i⟩
    obtain ⟨s, hsB1, p, _, hp_av, hp_sub, _⟩ := walk_first_hit (P₁ i) hhit
    set q := p.toPath.1
    have hq_dl : ∀ z ∈ q.support.dropLast, z ∉ B₁ := by
      intro z hz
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
  have hP3_lift : ∀ i, ∃ b₃' ∈ B₃, ∃ w₃ : TP.simpleMinGraph.Walk (a₃ i) b₃',
      ∀ v ∈ w₃.support, v ∈ (P₃ i).support := by
    intro i
    have hhit : ∃ v ∈ (P₃ i).support, v ∈ B₃ := ⟨b₃ i, (P₃ i).end_mem_support, hb₃ i⟩
    obtain ⟨s, hsB3, p, _, hp_av, hp_sub, _⟩ := walk_first_hit (P₃ i) hhit
    set q := p.toPath.1
    have hq_dl : ∀ z ∈ q.support.dropLast, z ∉ B₃ := by
      intro z hz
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
  -- Pick MVS `SP` of `TP.simpleMinGraph` between `G.A` and `G'.A`
  obtain ⟨SP, hSPmvs⟩ := exists_mvs TP.simpleMinGraph TP.A TP.B
  have hSP_V : SP ⊆ TP.V := TP.mvs_min_subset_V hSPmvs
  have hSP_disj_IP : Disjoint SP TP.isolatedMinVerts := TP.mvs_min_disjoint_isolated hSPmvs
  let LP := reachableAvoiding TP.simpleMinGraph TP.A SP
  let RP := reachableAvoiding TP.simpleMinGraph TP.B SP
  let IP := TP.isolatedMinVerts
  let IT := T.isolatedMinVerts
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
    obtain ⟨_, hnotA, _, hiso⟩ := Ribbon.mem_isolatedMinVerts.mp hvI
    obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp hvL
    cases hw : w.reverse with
    | nil => exact hnotA ha
    | @cons _ y _ hvy _ => exact hiso y hvy
  have hIP_disj_RP : Disjoint IP RP := by
    rw [Finset.disjoint_left]
    intro v hvI hvR
    obtain ⟨_, _, hnotB, hiso⟩ := Ribbon.mem_isolatedMinVerts.mp hvI
    obtain ⟨b, hb, w, _⟩ := mem_reachableAvoiding.mp hvR
    cases hw : w.reverse with
    | nil => exact hnotB hb
    | @cons _ y _ hvy _ => exact hiso y hvy
  -- Multiplicity `M(w) = 1_{w ∈ G.V} + 1_{w ∈ T.V} + 1_{w ∈ G'.V}`
  let mG : Fin n → ℕ := fun w ↦ if w ∈ G.V then 1 else 0
  let mT : Fin n → ℕ := fun w ↦ if w ∈ T.V then 1 else 0
  let mG' : Fin n → ℕ := fun w ↦ if w ∈ G'.V then 1 else 0
  let M : Fin n → ℕ := fun w ↦ mG w + mT w + mG' w
  -- Every `w ∈ IP` with `M w = 1` lies in `IT`!
  have hIP_M1_mem_IT : ∀ w ∈ IP, M w = 1 → w ∈ IT := by
    intro w hwI hM1
    obtain ⟨hwV, hnotGA, hnotG'A, hiso⟩ := Ribbon.mem_isolatedMinVerts.mp hwI
    have hnotG : w ∉ G.V := by
      intro hwG
      have hnotT : w ∉ T.V := by
        intro hwT; simp only [M, mG, mT, mG', hwG, hwT, ↓reduceIte] at hM1; omega
      have hnotG' : w ∉ G'.V := by
        intro hwG'; simp only [M, mG, mT, mG', hwG, hwG', ↓reduceIte] at hM1; omega
      have hnotGB : w ∉ G.B := fun hwB ↦ hnotT (T.hA (h1 ▸ hwB))
      obtain ⟨a, ha, wa, _⟩ := mem_reachableAvoiding.mp (hG.2.2.2 w hwG hnotGB)
      cases hwr : wa.reverse with
      | nil => exact hnotGA ha
      | @cons _ y _ hwy _ =>
        obtain ⟨hne, hmemG⟩ := Ribbon.simpleGraph_adj.mp hwy
        let e : NonDiagEdge n := ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr hne⟩
        have hcG : G.E.count e = 1 :=
          Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hG.1) hmemG
        have hcT : T.E.count e = 0 := Multiset.count_eq_zero.mpr fun hTe ↦
          hnotT (T.hE e hTe w (Sym2.mem_mk_left w y))
        have hcG' : G'.E.count e = 0 := Multiset.count_eq_zero.mpr fun hG'e ↦
          hnotG' (G'.hE e hG'e w (Sym2.mem_mk_left w y))
        exact hiso y (Ribbon.simpleMinGraph_adj.mpr ⟨hne, by
          simp only [TP, middleIntersectionRibbon_E, Multiset.count_add]
          dsimp only [e] at hcG hcT hcG'; omega⟩)
    have hnotG' : w ∉ G'.V := by
      intro hwG'
      have hnotT : w ∉ T.V := by
        intro hwT; simp only [M, mG, mT, mG', hwG', hwT, ↓reduceIte] at hM1; omega
      have hnotG'B : w ∉ G'.B := fun hwB ↦ hnotT (T.hB (h2.symm ▸ hwB))
      obtain ⟨a, ha, wa, _⟩ := mem_reachableAvoiding.mp (hG'.2.2.2 w hwG' hnotG'B)
      cases hwr : wa.reverse with
      | nil => exact hnotG'A ha
      | @cons _ y _ hwy _ =>
        obtain ⟨hne, hmemG'⟩ := Ribbon.simpleGraph_adj.mp hwy
        let e : NonDiagEdge n := ⟨s(w, y), Sym2.mk_isDiag_iff.not.mpr hne⟩
        have hcG' : G'.E.count e = 1 :=
          Multiset.count_eq_one_of_mem (Ribbon.isProper_iff.mp hG'.1) hmemG'
        have hcG : G.E.count e = 0 := Multiset.count_eq_zero.mpr fun hGe ↦
          hnotG (G.hE e hGe w (Sym2.mem_mk_left w y))
        have hcT : T.E.count e = 0 := Multiset.count_eq_zero.mpr fun hTe ↦
          hnotT (T.hE e hTe w (Sym2.mem_mk_left w y))
        exact hiso y (Ribbon.simpleMinGraph_adj.mpr ⟨hne, by
          simp only [TP, middleIntersectionRibbon_E, Multiset.count_add]
          dsimp only [e] at hcG hcT hcG'; omega⟩)
    have hwT : w ∈ T.V := by
      simp only [TP, middleIntersectionRibbon_V, Finset.mem_union] at hwV
      rcases hwV with (h | h) | h
      · exact (hnotG h).elim
      · exact h
      · exact (hnotG' h).elim
    refine Ribbon.mem_isolatedMinVerts.mpr
      ⟨hwT, fun hTA ↦ hnotG (G.hB (h1 ▸ hTA)), fun hTB ↦ hnotG' (G'.hB (h2 ▸ hTB)), fun u hu ↦ ?_⟩
    obtain ⟨hne, hcT⟩ := Ribbon.simpleMinGraph_adj.mp hu
    let e : NonDiagEdge n := ⟨s(w, u), Sym2.mk_isDiag_iff.not.mpr hne⟩
    have hcG : G.E.count e = 0 := Multiset.count_eq_zero.mpr fun hGe ↦
      hnotG (G.hE e hGe w (Sym2.mem_mk_left w u))
    have hcG' : G'.E.count e = 0 := Multiset.count_eq_zero.mpr fun hG'e ↦
      hnotG' (G'.hE e hG'e w (Sym2.mem_mk_left w u))
    exact hiso u (Ribbon.simpleMinGraph_adj.mpr ⟨hne, by
      simp only [TP, middleIntersectionRibbon_E, Multiset.count_add]
      dsimp only [e] at hcG hcG'; omega⟩)
  -- Charge each `i` of `P₁` to a vertex `c₁ i ∈ (P₁ i).support`: in `SP` or in `LP ∩ B₁`
  have hc1_ex : ∀ i, ∃ w ∈ (P₁ i).support, w ∈ SP ∨ (w ∈ LP ∧ w ∈ B₁) := by
    intro i
    by_cases hhit : ∃ x ∈ (W₁ i).support, x ∈ SP
    · obtain ⟨x, hx, hxS⟩ := hhit
      exact ⟨x, hW₁_sub i x hx, Or.inl hxS⟩
    · push Not at hhit
      refine ⟨b₁' i, hW₁_sub i (b₁' i) (W₁ i).end_mem_support, Or.inr ⟨?_, hb₁' i⟩⟩
      exact mem_reachableAvoiding.mpr ⟨a₁ i, ha₁ i, W₁ i, hhit⟩
  -- Charge each `i` of `P₃` to a vertex `c₃ i ∈ (P₃ i).support`: in `SP` or in `RP ∩ B₃`
  have hc3_ex : ∀ i, ∃ w ∈ (P₃ i).support, w ∈ SP ∨ (w ∈ RP ∧ w ∈ B₃) := by
    intro i
    by_cases hhit : ∃ x ∈ (W₃ i).support, x ∈ SP
    · obtain ⟨x, hx, hxS⟩ := hhit
      exact ⟨x, hW₃_sub i x hx, Or.inl hxS⟩
    · push Not at hhit
      refine ⟨b₃' i, hW₃_sub i (b₃' i) (W₃ i).end_mem_support, Or.inr ⟨?_, hb₃' i⟩⟩
      exact mem_reachableAvoiding.mpr ⟨a₃ i, ha₃ i, W₃ i, hhit⟩
  -- Free-slot predicate for `P₂` (BLUE/RED/WHITE argument!)
  let HasSlot2 : Fin n → Prop := fun w ↦
    w ∈ SP ∨
    (w ∈ LP ∧ w ∈ G'.V) ∨
    (w ∈ RP ∧ w ∈ G.V) ∨
    (w ∉ SP ∧ w ∉ LP ∧ w ∉ RP ∧ w ∉ IP ∧ 2 ≤ M w) ∨
    (w ∈ IP ∧ M w = 3)
  have hc2_ex : ∀ j, ∃ w ∈ (P₂ j).support, HasSlot2 w := by
    intro j
    by_contra hno
    push Not at hno
    let isBlue : Fin n → Prop := fun w ↦ w ∈ LP ∨ (w ∈ IP ∧ w ∈ G.V)
    have hblue_start : isBlue (a₂ j) := by
      have haG : a₂ j ∈ G.V := G.hB (h1 ▸ ha₂ j)
      have haT : a₂ j ∈ T.V := T.hA (ha₂ j)
      have hM2 : 2 ≤ M (a₂ j) := by simp only [M, mG, mT, mG', haG, haT, ↓reduceIte]; omega
      have hns := hno (a₂ j) (P₂ j).start_mem_support
      simp only [HasSlot2, not_or, not_and] at hns
      have hnotSP : a₂ j ∉ SP := hns.1
      have hnotRP : a₂ j ∉ RP := fun h ↦ hns.2.2.1 h haG
      by_cases hL : a₂ j ∈ LP
      · exact Or.inl hL
      · by_cases hI : a₂ j ∈ IP
        · exact Or.inr ⟨hI, haG⟩
        · exact (hns.2.2.2.1 hnotSP hL hnotRP hI hM2).elim
    have hnot_blue_end : ¬ isBlue (b₂ j) := by
      have hbG' : b₂ j ∈ G'.V := G'.hB (h2 ▸ hb₂ j)
      have hbT : b₂ j ∈ T.V := T.hB (hb₂ j)
      have hns := hno (b₂ j) (P₂ j).end_mem_support
      simp only [HasSlot2, not_or, not_and] at hns
      rintro (hL | ⟨hI, hG⟩)
      · exact hns.2.1 hL hbG'
      · have hM3 : M (b₂ j) = 3 := by
          simp only [M, mG, mT, mG', hG, hbT, hbG', ↓reduceIte]
        exact hns.2.2.2.2 hI hM3
    -- Walk along `P₂ j` to find a step from `isBlue u` to `¬ isBlue v`
    have hstep : ∀ {u v : Fin n} (w : T.simpleMinGraph.Walk u v),
        (∀ x ∈ w.support, x ∈ (P₂ j).support) → isBlue u → ¬ isBlue v → False := by
      intro u v w hw hbu hnbv
      induction w with
      | nil => exact hnbv hbu
      | @cons u y z huy w' ih =>
        by_cases hby : isBlue y
        · exact ih (fun x hx ↦ hw x (List.mem_cons_of_mem u hx)) hby hnbv
        · -- Step `u → y` in `T.simpleMinGraph` with `isBlue u` and `¬ isBlue y`!
          have hu_supp : u ∈ (P₂ j).support := hw u (SimpleGraph.Walk.start_mem_support _)
          have hy_supp : y ∈ (P₂ j).support := hw y (by simp [SimpleGraph.Walk.support_cons])
          have hns_u := hno u hu_supp
          have hns_y := hno y hy_supp
          simp only [HasSlot2, not_or, not_and] at hns_u hns_y
          have huT : u ∈ T.V := T.walk_min_mem_V (T.hA (ha₂ j)) (P₂ j) u hu_supp
          have hyT : y ∈ T.V := T.walk_min_mem_V (T.hA (ha₂ j)) (P₂ j) y hy_supp
          -- `u` is BLUE ⇒ `u ∉ G'.V`
          have hu_notG' : u ∉ G'.V := by
            rcases hbu with huL | ⟨huI, huG⟩
            · exact fun h ↦ hns_u.2.1 huL h
            · intro hG'
              have hM3 : M u = 3 := by simp only [M, mG, mT, mG', huG, huT, hG', ↓reduceIte]
              exact hns_u.2.2.2.2 huI hM3
          -- `y` is NOT BLUE ⇒ `y ∉ G.V`
          have hy_notG : y ∉ G.V := by
            intro hyG
            by_cases hyL : y ∈ LP
            · exact hby (Or.inl hyL)
            · by_cases hyR : y ∈ RP
              · exact hns_y.2.2.1 hyR hyG
              · by_cases hyI : y ∈ IP
                · exact hby (Or.inr ⟨hyI, hyG⟩)
                · have hM2 : 2 ≤ M y := by
                    simp only [M, mG, mT, mG', hyG, hyT, ↓reduceIte]; omega
                  exact hns_y.2.2.2.1 hns_y.1 hyL hyR hyI hM2
          -- Edge `{u, y}` has `T.E.count = 1`, `G.E.count = 0`, `G'.E.count = 0` ⇒ edge in
          -- `TP.simpleMinGraph`!
          obtain ⟨hne, hcT⟩ := Ribbon.simpleMinGraph_adj.mp huy
          let e : NonDiagEdge n := ⟨s(u, y), Sym2.mk_isDiag_iff.not.mpr hne⟩
          have hcG : G.E.count e = 0 := Multiset.count_eq_zero.mpr fun hGe ↦
            hy_notG (G.hE e hGe y (Sym2.mem_mk_right u y))
          have hcG' : G'.E.count e = 0 := Multiset.count_eq_zero.mpr fun hG'e ↦
            hu_notG' (G'.hE e hG'e u (Sym2.mem_mk_left u y))
          have huy_TP : TP.simpleMinGraph.Adj u y := Ribbon.simpleMinGraph_adj.mpr ⟨hne, by
            simp only [TP, middleIntersectionRibbon_E, Multiset.count_add]
            dsimp only [e] at hcG hcG'; omega⟩
          rcases hbu with huL | ⟨huI, _⟩
          · exact hby (Or.inl (mem_reachableAvoiding_of_adj huL huy_TP hns_y.1))
          · exact (Ribbon.mem_isolatedMinVerts.mp huI).2.2.2 y huy_TP
    exact hstep (P₂ j) (fun _ h ↦ h) hblue_start hnot_blue_end
  choose c₁ hc₁_mem hc₁_prop using hc1_ex
  choose c₂ hc₂_mem hc₂_prop using hc2_ex
  choose c₃ hc₃_mem hc₃_prop using hc3_ex
  -- Injectivity of `c₁`, `c₂`, `c₃` from pairwise disjointness of `P₁`, `P₂`, `P₃`
  have hc₁_inj : Function.Injective c₁ := by
    intro i₁ i₂ hEq
    by_contra hne
    exact List.disjoint_left.mp (hdisj₁ hne) (hc₁_mem i₁) (hEq ▸ hc₁_mem i₂)
  have hc₂_inj : Function.Injective c₂ := by
    intro i₁ i₂ hEq
    by_contra hne
    exact List.disjoint_left.mp (hdisj₂ hne) (hc₂_mem i₁) (hEq ▸ hc₂_mem i₂)
  have hc₃_inj : Function.Injective c₃ := by
    intro i₁ i₂ hEq
    by_contra hne
    exact List.disjoint_left.mp (hdisj₃ hne) (hc₃_mem i₁) (hEq ▸ hc₃_mem i₂)
  -- Vertex-wise capacity bound for every `w ∈ TP.V`!
  let img1 : Finset (Fin n) := Finset.univ.image c₁
  let img2 : Finset (Fin n) := Finset.univ.image c₂
  let img3 : Finset (Fin n) := Finset.univ.image c₃
  have himg1_sub : img1 ⊆ TP.V := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (G.walk_mem_V (G.hA (ha₁ i)) (P₁ i) (c₁ i) (hc₁_mem i)))
  have himg2_sub : img2 ⊆ TP.V := fun w hw ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (T.walk_min_mem_V (T.hA (ha₂ j)) (P₂ j) (c₂ j) (hc₂_mem j)))
  have himg3_sub : img3 ⊆ TP.V := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_right _ (G'.walk_mem_V (G'.hA (ha₃ i)) (P₃ i) (c₃ i) (hc₃_mem i))
  have hIP_sub : IP ⊆ TP.V := fun w hw ↦ (Ribbon.mem_isolatedMinVerts.mp hw).1
  have hIT_sub : IT ⊆ TP.V := fun w hw ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Ribbon.mem_isolatedMinVerts.mp hw).1)
  have hpt : ∀ w ∈ TP.V,
      (if w ∈ img1 then 1 else 0) + (if w ∈ img2 then 1 else 0) +
        (if w ∈ img3 then 1 else 0) + (if w ∈ IP then 1 else 0) ≤
      (M w - 1) + (if w ∈ SP then 1 else 0) + (if w ∈ IT then 1 else 0) := by
    intro w hwV
    have hM_ge1 : 1 ≤ M w := by
      simp only [TP, middleIntersectionRibbon_V, Finset.mem_union] at hwV
      rcases hwV with (h | h) | h <;> simp only [M, mG, mT, mG', h, ↓reduceIte] <;> omega
    have h1_memG : w ∈ img1 → w ∈ G.V := fun hw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact G.walk_mem_V (G.hA (ha₁ i)) (P₁ i) (c₁ i) (hc₁_mem i)
    have h2_memT : w ∈ img2 → w ∈ T.V := fun hw ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact T.walk_min_mem_V (T.hA (ha₂ j)) (P₂ j) (c₂ j) (hc₂_mem j)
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
        have hnot3 : w ∉ img3 := by
          intro h3
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3
          rcases hc₃_prop i with hS | ⟨hR, _⟩
          · exact hwSP hS
          · exact hnotRP hR
        have h1_M : w ∈ img1 → 2 ≤ M w := by
          intro h1w
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1w
          rcases hc₁_prop i with hS | ⟨_, hB⟩
          · exact (hwSP hS).elim
          · rw [hB1_eq, Finset.mem_inter, Finset.mem_union] at hB
            rcases hB.2 with hT | hG'
            · simp only [M, mG, mT, mG', hB.1, hT, ↓reduceIte]; omega
            · simp only [M, mG, mT, mG', hB.1, hG', ↓reduceIte]; omega
        have h2_G' : w ∈ img2 → w ∈ G'.V := by
          intro h2w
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
        · have hM2 := h1_M h1w
          simp only [h1w, h2w, ↓reduceIte]; omega
        · have hM2 : 2 ≤ M w := by
            simp only [M, mG, mT, mG', h2_memT h2w, h2_G' h2w, ↓reduceIte]; omega
          simp only [h1w, h2w, ↓reduceIte]; omega
        · simp only [h1w, h2w, ↓reduceIte]; omega
      · by_cases hwRP : w ∈ RP
        · have hnotIP : w ∉ IP := fun h ↦ Finset.disjoint_left.mp hIP_disj_RP h hwRP
          have hnot1 : w ∉ img1 := by
            intro h1w
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1w
            rcases hc₁_prop i with hS | ⟨hL, _⟩
            · exact hwSP hS
            · exact hwLP hL
          have h3_M : w ∈ img3 → 2 ≤ M w := by
            intro h3w
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3w
            rcases hc₃_prop i with hS | ⟨_, hB⟩
            · exact (hwSP hS).elim
            · rw [hB3_eq, Finset.mem_inter, Finset.mem_union] at hB
              rcases hB.2 with hG | hT
              · simp only [M, mG, mT, mG', hB.1, hG, ↓reduceIte]; omega
              · simp only [M, mG, mT, mG', hB.1, hT, ↓reduceIte]; omega
          have h2_G : w ∈ img2 → w ∈ G.V := by
            intro h2w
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
          · have hM2 := h3_M h3w
            simp only [h2w, h3w, ↓reduceIte]; omega
          · simp only [h2w, h3w, ↓reduceIte]; omega
        · -- `w ∈ M_P = TP.V \ (SP ∪ LP ∪ RP)`: neither `img1` nor `img3` hits `w`!
          have hnot1 : w ∉ img1 := by
            intro h1w; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1w
            exact (hc₁_prop i).elim hwSP (fun h ↦ hwLP h.1)
          have hnot3 : w ∉ img3 := by
            intro h3w; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3w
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
  -- Sum the vertex-wise inequality over `w ∈ TP.V`!
  have hsum := Finset.sum_le_sum hpt
  have hcard_sum : ∀ S : Finset (Fin n), S ⊆ TP.V →
      (∑ w ∈ TP.V, if w ∈ S then (1 : ℕ) else 0) = S.card := fun S hS ↦ by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  have hM_sum : ∑ w ∈ TP.V, (M w - 1) + TP.V.card = G.V.card + T.V.card + G'.V.card := by
    have hM_ge : ∀ w ∈ TP.V, 1 ≤ M w := fun w hwV ↦ by
      simp only [TP, middleIntersectionRibbon_V, Finset.mem_union] at hwV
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
  have himg2_card : img2.card = mvsCard T.simpleMinGraph T.A T.B := by
    rw [Finset.card_image_of_injective _ hc₂_inj, Finset.card_univ, Fintype.card_fin]
  have himg3_card : img3.card = G'.A.card := by
    rw [Finset.card_image_of_injective _ hc₃_inj, Finset.card_univ, Fintype.card_fin, hcard3]
  have hSP_card : SP.card = mvsCard TP.simpleMinGraph TP.A TP.B := hSPmvs.2
  have hIP_eq : IP.card = TP.isolatedMinVerts.card := rfl
  have hIT_eq : IT.card = T.isolatedMinVerts.card := rfl
  omega

/-- **Lemma (`lem:intersection-tradeoff-lemma`, `psdness.tex:239-250`)**:
when `T` is a proper middle ribbon in which every vertex reaches `T.A ∪ T.B`,
`I_{T, min} = ∅` and `|S_{T, min}| = |T.A| = |T.B|`, yielding the exact inequality
`2 * (|V(T_P)| + |I_{T_P, min}| - |S_{T_P, min}|) ≤
  2 * (|V(G)| - |A_G|) + 2 * (|V(G')| - |A_{G'}|) + 2 * |V(T)| - |A_T| - |B_T|`. -/
theorem intersection_tradeoff_lemma {n : ℕ} {G T G' : Ribbon n}
    (hmid : IsMiddleIntersectionRibbon G T G') (hTprop : T.IsProper) (hTmid : T.IsMiddle)
    (hTconn : ∀ v ∈ T.V, ∃ u ∈ T.A ∪ T.B, T.simpleGraph.Reachable v u) :
    let TP := middleIntersectionRibbon G T G' hmid.2.2.1 hmid.2.2.2.1
    2 * (TP.V.card + TP.isolatedMinVerts.card) + T.A.card + T.B.card +
        2 * G.A.card + 2 * G'.A.card ≤
      2 * (G.V.card + T.V.card + G'.V.card) + 2 * mvsCard TP.simpleMinGraph TP.A TP.B := by
  intro TP
  have hstep := intersection_tradeoff_step hmid
  have hIT0 : T.isolatedMinVerts = ∅ := by
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    obtain ⟨hvV, hnotA, hnotB, hiso⟩ := Ribbon.mem_isolatedMinVerts.mp hv
    obtain ⟨u, hu, hvu⟩ := hTconn v hvV
    refine hvu.elim fun w ↦ ?_
    cases w with
    | nil =>
      rcases Finset.mem_union.mp hu with h | h
      · exact hnotA h
      · exact hnotB h
    | @cons _ y _ hvy _ =>
      rw [← Ribbon.simpleMinGraph_eq_of_isProper hTprop] at hvy
      exact hiso y hvy
  have hmvsT : mvsCard T.simpleMinGraph T.A T.B = T.A.card := by
    rw [Ribbon.simpleMinGraph_eq_of_isProper hTprop, ← hTmid.1.1.2]
  have hTAB : T.A.card = T.B.card := by
    rw [hTmid.1.1.2, hTmid.2.1.2, mvsCard_comm]
  rw [hIT0, Finset.card_empty, hmvsT] at hstep
  dsimp only [TP]
  omega

/-! ### Iterated middle intersections (`rmk:middle-intersections`) and telescoped tradeoff -/

/-- Recursive chain of `k` middle intersection steps `G_k, …, G_1, T₀, G'_1, …, G'_k`
producing `TP` (`rmk:middle-intersections`, `psdness.tex:169-176`). -/
inductive MiddleIntChain {n : ℕ} (T₀ : Ribbon n) : ℕ → Ribbon n → Type where
  | base : MiddleIntChain T₀ 0 T₀
  | step {k : ℕ} {T : Ribbon n} (prev : MiddleIntChain T₀ k T) (G G' : Ribbon n)
      (hmid : IsMiddleIntersectionRibbon G T G') :
      MiddleIntChain T₀ (k + 1) (middleIntersectionRibbon G T G' hmid.2.2.1 hmid.2.2.2.1)

namespace MiddleIntChain

/-- Sum of `|V(G_i)| + |V(G'_i)|` across all `k` steps of the chain. -/
def leftRightVertSum {n : ℕ} {T₀ : Ribbon n} :
    {k : ℕ} → {TP : Ribbon n} → MiddleIntChain T₀ k TP → ℕ
  | _, _, base => 0
  | _, _, step prev G G' _ => prev.leftRightVertSum + G.V.card + G'.V.card

/-- Sum of `|A_{G_i}| + |A_{G'_i}|` across all `k` steps of the chain. -/
def leftRightBdSum {n : ℕ} {T₀ : Ribbon n} :
    {k : ℕ} → {TP : Ribbon n} → MiddleIntChain T₀ k TP → ℕ
  | _, _, base => 0
  | _, _, step prev G G' _ => prev.leftRightBdSum + G.A.card + G'.A.card

/-- Total vertex count `|V(G_k ⊙ … ⊙ T₀ ⊙ … ⊙ G'_kᵀ)|` of the uncollapsed proper composition. -/
def properCompVerts {n : ℕ} {T₀ : Ribbon n} :
    {k : ℕ} → {TP : Ribbon n} → MiddleIntChain T₀ k TP → ℕ
  | _, _, base => T₀.V.card
  | _, _, step prev G G' _ =>
      prev.properCompVerts + (G.V.card - G.B.card) + (G'.V.card - G'.B.card)

/-- Iterated connectivity (`prop:intersection-connectivity` across depth `k`). -/
theorem connected {n : ℕ} {T₀ TP : Ribbon n} {k : ℕ} (c : MiddleIntChain T₀ k TP)
    (hT₀ : ∀ v ∈ T₀.V,
      (∃ u ∈ T₀.A, T₀.simpleGraph.Reachable v u) ∧ (∃ w ∈ T₀.B, T₀.simpleGraph.Reachable v w)) :
    ∀ v ∈ TP.V,
      (∃ u ∈ TP.A, TP.simpleGraph.Reachable v u) ∧
      (∃ w ∈ TP.B, TP.simpleGraph.Reachable v w) := by
  induction c with
  | base => exact hT₀
  | step prev G G' hmid ih =>
    exact middleIntersection_connected hmid ih

/-- **Telescoped Multi-Step Intersection Tradeoff (`psdness.tex:238, 1703-1705`)**:
for any iterated middle intersection chain `c` of depth `k` starting from `T₀` and ending at `TP`,
`|V(TP)| + |I_{TP, min}| + leftRightBdSum c + |S_{T₀, min}| ≤
  T₀.V.card + leftRightVertSum c + |I_{T₀, min}| + |S_{TP, min}|`. -/
theorem tradeoff {n : ℕ} {T₀ TP : Ribbon n} {k : ℕ} (c : MiddleIntChain T₀ k TP) :
    TP.V.card + TP.isolatedMinVerts.card + c.leftRightBdSum +
        mvsCard T₀.simpleMinGraph T₀.A T₀.B ≤
      T₀.V.card + c.leftRightVertSum + T₀.isolatedMinVerts.card +
        mvsCard TP.simpleMinGraph TP.A TP.B := by
  induction c with
  | base =>
    simp [leftRightBdSum, leftRightVertSum]
  | step prev G G' hmid ih =>
    have hstep := intersection_tradeoff_step hmid
    simp only [leftRightBdSum, leftRightVertSum] at hstep ⊢
    omega

end MiddleIntChain

end Papers.arxiv_2111_09250
