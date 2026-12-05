module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Papers.arxiv_2110_04985.EdgeReplaceable
public import Papers.arxiv_2110_04985.VertexReplaceable

import Papers.arxiv_2110_04985.PlanarBridgeCut

/-!
# Erratum #1: Counterexamples to Forward Planarity of Cubic Compositions

Formalizes explicit connected `3`-regular counterexamples refuting the unguarded forward planarity
claim in Section 2 Remark (L159) of `CospecpaperCambridge_revised3.tex` (`arXiv:2110.04985v1`)
for both vertex compositions (`exists_not_planar_left_vertexComp_planar`) and edge compositions
(`exists_not_planar_left_edgeComp_planar`), under standard Lean axioms.

## Main declarations

* `exists_not_planar_left_vertexComp_planar`: `G = K_{3,3}` (non-planar) and a `16`-vertex planar
  cubic graph `H` with cut-vertex `0` yield a connected `3`-regular planar `vertexComp G H u v f`.
* `exists_not_planar_left_edgeComp_planar`: `G = K_{3,3}` (non-planar) and a `10`-vertex planar
  cubic graph `H` with bridge `s(0, 5)` yield a connected `3`-regular planar `edgeComp G H e₁ e₂ f`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 2 Remark (L159); see `README.md#formalization-notes` (Erratum #1).

## Formalization Notes

Erratum #1 (Section 2, L159): proves connected `3`-regular planar-composition counterexamples
whose left factor `K₃,₃` is non-planar when `H \ {v}` is disconnected or `e₂` is a bridge.
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

section PlanarityErratum

private lemma k33_adj_inl_inr (i j : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) := Or.inl ⟨rfl, rfl⟩

private lemma k33_adj_inr_inl (j i : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr j) (.inl i) := Or.inr ⟨rfl, rfl⟩

private def gadgetBlockAdj (a b : ℕ) : Bool :=
  (a == 0 && (b == 1 || b == 4)) || (a == 1 && (b == 0 || b == 2 || b == 3)) ||
  (a == 2 && (b == 1 || b == 3 || b == 4)) || (a == 3 && (b == 1 || b == 2 || b == 4)) ||
  (a == 4 && (b == 0 || b == 2 || b == 3))

private def bridgeVertAdj (x y : Fin 16) : Bool :=
  (x == 0 && (y == 1 || y == 6 || y == 11)) || (y == 0 && (x == 1 || x == 6 || x == 11)) ||
  (1 ≤ x.1 && x.1 ≤ 5 && 1 ≤ y.1 && y.1 ≤ 5 && gadgetBlockAdj (x.1 - 1) (y.1 - 1)) ||
  (6 ≤ x.1 && x.1 ≤ 10 && 6 ≤ y.1 && y.1 ≤ 10 && gadgetBlockAdj (x.1 - 6) (y.1 - 6)) ||
  (11 ≤ x.1 && x.1 ≤ 15 && 11 ≤ y.1 && y.1 ≤ 15 && gadgetBlockAdj (x.1 - 11) (y.1 - 11))

private def bridgeVertGraph : SimpleGraph (Fin 16) where
  Adj x y := bridgeVertAdj x y = true
  symm := ⟨fun x y ↦ by revert x y; decide⟩
  loopless := ⟨fun x ↦ by revert x; decide⟩

private instance instDecidableRelBridgeVertGraphAdj : DecidableRel bridgeVertGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (bridgeVertAdj x y = true))

private def bridgeVertPart (x : Fin 16) : Fin 4 :=
  if x = 0 then 0 else if x.1 ≤ 5 then 1 else if x.1 ≤ 10 then 2 else 3

private def bridgeEdgeAdj (x y : Fin 10) : Bool :=
  (x == 0 && y == 5) || (x == 5 && y == 0) ||
  (x.1 < 5 && y.1 < 5 && gadgetBlockAdj x.1 y.1) ||
  (5 ≤ x.1 && 5 ≤ y.1 && gadgetBlockAdj (x.1 - 5) (y.1 - 5))

private def bridgeEdgeGraph : SimpleGraph (Fin 10) where
  Adj x y := bridgeEdgeAdj x y = true
  symm := ⟨fun x y ↦ by revert x y; decide⟩
  loopless := ⟨fun x ↦ by revert x; decide⟩

private instance instDecidableRelBridgeEdgeGraphAdj : DecidableRel bridgeEdgeGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (bridgeEdgeAdj x y = true))

private def bridgeEdgePart (x : Fin 10) : Fin 2 := if x.1 < 5 then 0 else 1

private lemma k33_isRegularOfDegree_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  rintro (i | j)
  · revert i; decide
  · revert j; decide

private lemma k33_connected : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  have hbase : ∀ x : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable (.inl 0) x := by
    rintro (i | j)
    · exact (Adj.reachable (k33_adj_inl_inr 0 0)).trans (Adj.reachable (k33_adj_inr_inl 0 i))
    · exact Adj.reachable (k33_adj_inl_inr 0 j)
  exact Connected.mk fun x y ↦ (hbase x).symm.trans (hbase y)

private lemma bridgeVertGraph_connected : bridgeVertGraph.Connected := by
  have hstep : ∀ {a b : Fin 16}, bridgeVertGraph.Reachable 0 a →
      bridgeVertGraph.Adj a b → bridgeVertGraph.Reachable 0 b := fun r h ↦ r.trans h.reachable
  have h1 : bridgeVertGraph.Reachable 0 1 := Adj.reachable (by decide)
  have h2 : bridgeVertGraph.Reachable 0 2 := hstep h1 (by decide)
  have h6 : bridgeVertGraph.Reachable 0 6 := Adj.reachable (by decide)
  have h7 : bridgeVertGraph.Reachable 0 7 := hstep h6 (by decide)
  have h11 : bridgeVertGraph.Reachable 0 11 := Adj.reachable (by decide)
  have h12 : bridgeVertGraph.Reachable 0 12 := hstep h11 (by decide)
  have hbase : ∀ x : Fin 16, bridgeVertGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact .refl _
    · exact h1
    · exact h2
    · exact hstep h2 (by decide)
    · exact hstep h2 (by decide)
    · exact hstep h1 (by decide)
    · exact h6
    · exact h7
    · exact hstep h7 (by decide)
    · exact hstep h7 (by decide)
    · exact hstep h6 (by decide)
    · exact h11
    · exact h12
    · exact hstep h12 (by decide)
    · exact hstep h12 (by decide)
    · exact hstep h11 (by decide)
  exact Connected.mk fun x y ↦ (hbase x).symm.trans (hbase y)

private lemma bridgeEdgeGraph_connected : bridgeEdgeGraph.Connected := by
  have hstep : ∀ {a b : Fin 10}, bridgeEdgeGraph.Reachable 0 a →
      bridgeEdgeGraph.Adj a b → bridgeEdgeGraph.Reachable 0 b := fun r h ↦ r.trans h.reachable
  have h1 : bridgeEdgeGraph.Reachable 0 1 := Adj.reachable (by decide)
  have h5 : bridgeEdgeGraph.Reachable 0 5 := Adj.reachable (by decide)
  have h6 : bridgeEdgeGraph.Reachable 0 6 := hstep h5 (by decide)
  have hbase : ∀ x : Fin 10, bridgeEdgeGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact .refl _
    · exact h1
    · exact hstep h1 (by decide)
    · exact hstep h1 (by decide)
    · exact Adj.reachable (by decide)
    · exact h5
    · exact h6
    · exact hstep h6 (by decide)
    · exact hstep h6 (by decide)
    · exact hstep h5 (by decide)
  exact Connected.mk fun x y ↦ (hbase x).symm.trans (hbase y)

private lemma bridgeVertGraph_isTopologicallyPlanar : bridgeVertGraph.IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_bridge_partition (fun x ↦ by revert x; decide) bridgeVertPart
    (fun {x y} hxy hne ↦ by
      have hpair : s(x, y) = s((0 : Fin 16), 1) ∨ s(x, y) = s(0, 6) ∨ s(x, y) = s(0, 11) := by
        revert x y hxy hne; decide
      rcases hpair with h | h | h <;> rw [h]
      · exact isBridge_of_cut (fun z : Fin 16 ↦ decide (1 ≤ z.1 ∧ z.1 ≤ 5))
          (by decide) (by decide)
      · exact isBridge_of_cut (fun z : Fin 16 ↦ decide (6 ≤ z.1 ∧ z.1 ≤ 10))
          (by decide) (by decide)
      · exact isBridge_of_cut (fun z : Fin 16 ↦ decide (11 ≤ z.1 ∧ z.1 ≤ 15))
          (by decide) (by decide))
    (by intro i; revert i; decide)

private lemma bridgeEdgeGraph_isTopologicallyPlanar : bridgeEdgeGraph.IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_bridge_partition (fun x ↦ by revert x; decide) bridgeEdgePart
    (fun {x y} hxy hne ↦ by
      have hpair : s(x, y) = s((0 : Fin 10), 5) := by revert x y hxy hne; decide
      rw [hpair]; exact isBridge_of_cut (fun z : Fin 10 ↦ decide (z.1 < 5))
        (by decide) (by decide))
    (by intro i; revert i; decide)

private def bridgeVertNeighborEquiv :
    (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inl 0) ≃
      bridgeVertGraph.neighborSet 0 where
  toFun := fun ⟨x, hx⟩ ↦ match x with
    | .inr 0 => ⟨1, by decide⟩
    | .inr 1 => ⟨6, by decide⟩
    | .inr 2 => ⟨11, by decide⟩
    | .inl _ => absurd hx (by simp)
  invFun := fun ⟨y, hy⟩ ↦
    if h1 : y = 1 then ⟨.inr 0, Or.inl ⟨rfl, rfl⟩⟩
    else if h6 : y = 6 then ⟨.inr 1, Or.inl ⟨rfl, rfl⟩⟩
    else if h11 : y = 11 then ⟨.inr 2, Or.inl ⟨rfl, rfl⟩⟩
    else absurd hy (by
      have h : ∀ z : Fin 16, bridgeVertGraph.Adj 0 z → z = 1 ∨ z = 6 ∨ z = 11 := by decide
      intro hy'; rcases h y hy' with rfl | rfl | rfl
      exacts [h1 rfl, h6 rfl, h11 rfl])
  left_inv := by
    rintro ⟨(i | j), hx⟩
    · exact absurd hx (by simp)
    · fin_cases j <;> rfl
  right_inv := by
    rintro ⟨y, hy⟩
    have h : ∀ z : Fin 16, bridgeVertGraph.Adj 0 z → z = 1 ∨ z = 6 ∨ z = 11 := by decide
    rcases h y hy with rfl | rfl | rfl <;> rfl

/-- **Erratum #1 disproof (vertex composition)**: there exist finite connected `3`-regular graphs
`G` and `H` (namely $G = K_{3,3}$ and a `16`-vertex `3`-regular planar graph `H` whose vertex `0`
is a cut-vertex incident to three bridges) such that `H` and `vertexComp G H u v f` are both
connected, `3`-regular, and planar, yet `G` is not planar. This refutes the forward planarity
claim in Remark L159 when `H \ {v}` is disconnected. -/
theorem exists_not_planar_left_vertexComp_planar :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (H : SimpleGraph (Fin 16))
      (u : Fin 3 ⊕ Fin 3) (v : Fin 16) (f : G.neighborSet u ≃ H.neighborSet v),
      G.Connected ∧ H.Connected ∧ (vertexComp G H u v f).Connected ∧
      (∀ [DecidableRel G.Adj], G.IsRegularOfDegree 3) ∧
      (∀ [DecidableRel H.Adj], H.IsRegularOfDegree 3) ∧
      (∀ [DecidableRel (vertexComp G H u v f).Adj], (vertexComp G H u v f).IsRegularOfDegree 3) ∧
      H.IsTopologicallyPlanar ∧ (vertexComp G H u v f).IsTopologicallyPlanar ∧
      ¬ G.IsTopologicallyPlanar := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let H := bridgeVertGraph
  let u : Fin 3 ⊕ Fin 3 := .inl 0; let v : Fin 16 := 0
  let f := bridgeVertNeighborEquiv
  have hG_pre : (G.induce ({u} : Set (Fin 3 ⊕ Fin 3))ᶜ).Preconnected := by
    have hbase : ∀ x : ↥({u} : Set (Fin 3 ⊕ Fin 3))ᶜ,
        (G.induce ({u} : Set (Fin 3 ⊕ Fin 3))ᶜ).Reachable ⟨.inl 1, by decide⟩ x := by
      rintro ⟨(i | j), hx⟩
      · fin_cases i
        · exact (hx rfl).elim
        · exact .refl _
        · exact (Adj.reachable (show (G.induce _).Adj ⟨.inl 1, by decide⟩ ⟨.inr 0, by decide⟩ from
            k33_adj_inl_inr 1 0)).trans (Adj.reachable (show (G.induce _).Adj ⟨.inr 0, by decide⟩
            ⟨.inl 2, by decide⟩ from k33_adj_inr_inl 0 2))
      · exact Adj.reachable (k33_adj_inl_inr 1 j)
    exact fun x y ↦ (hbase x).symm.trans (hbase y)
  have hH_reg : H.IsRegularOfDegree 3 := fun x ↦ by revert x; decide
  have hcomp_reg := isRegularOfDegree_vertexComp k33_isRegularOfDegree_three hH_reg u v f
  let partJ : ↥({u} : Set (Fin 3 ⊕ Fin 3))ᶜ ⊕ ↥({v} : Set (Fin 16))ᶜ → Fin 4 :=
    Sum.elim (fun _ ↦ 0) (fun y ↦ bridgeVertPart y.1)
  have hcomp_planar : (vertexComp G H u v f).IsTopologicallyPlanar := by
    let J := vertexComp G H u v f
    have hbr_edge : ∀ (j : Fin 3) (y₀ : Fin 16) (hy₀ : y₀ ≠ 0) (k : Fin 4),
        (∀ x : ↥({u} : Set (Fin 3 ⊕ Fin 3))ᶜ, ∀ y : ↥({v} : Set (Fin 16))ᶜ,
          J.Adj (.inl x) (.inr y) → bridgeVertPart y.1 = k → x.1 = .inr j ∧ y.1 = y₀) →
        bridgeVertPart y₀ = k → k ≠ 0 →
        J.IsBridge s(.inl ⟨.inr j, by simp [u]⟩, .inr ⟨y₀, hy₀⟩) := by
      intro j y₀ hy₀ k huniq hk hk0
      refine isBridge_of_cut (fun z ↦ decide (partJ z = k)) ?_
        (by simp [partJ, hk, hk0.symm])
      rintro (a | b) (a' | b') hpq hneq
      · exact absurd rfl hneq
      · have hpk : bridgeVertPart b'.1 = k := by
          have hfalse : decide ((0 : Fin 4) = k) = false := decide_eq_false hk0.symm
          have h0 : partJ (.inl a) = 0 := rfl
          have hne' : decide (partJ (.inl a) = k) ≠ decide (partJ (.inr b') = k) := hneq
          rw [h0, hfalse] at hne'
          exact of_decide_eq_true (Bool.eq_true_of_not_eq_false (Ne.symm hne'))
        obtain ⟨ha, hb⟩ := huniq a b' hpq hpk
        have ha' : a = ⟨.inr j, by simp [u]⟩ := Subtype.ext ha
        have hb' : b' = ⟨y₀, hy₀⟩ := Subtype.ext hb
        rw [ha', hb']
      · have hpk : bridgeVertPart b.1 = k := by
          have hfalse : decide ((0 : Fin 4) = k) = false := decide_eq_false hk0.symm
          have h0 : partJ (.inr b) = bridgeVertPart b.1 := rfl
          have h1 : partJ (.inl a') = 0 := rfl
          have hne' : decide (partJ (.inr b) = k) ≠ decide (partJ (.inl a') = k) := hneq
          rw [h0, h1, hfalse] at hne'
          exact of_decide_eq_true (Bool.eq_true_of_not_eq_false hne')
        obtain ⟨ha, hb⟩ := huniq a' b hpq.symm hpk
        have ha' : a' = ⟨.inr j, by simp [u]⟩ := Subtype.ext ha
        have hb' : b = ⟨y₀, hy₀⟩ := Subtype.ext hb
        rw [ha', hb', Sym2.eq_swap]
      · exfalso
        have hsame : bridgeVertPart b.1 = bridgeVertPart b'.1 := by
          rcases b with ⟨b, hb⟩; rcases b' with ⟨b', hb'⟩
          clear * - hpq hb hb'; revert b b' hpq hb hb'; decide
        exact hneq (congrArg (fun t ↦ decide (t = k)) hsame)
    have hbr_cross : ∀ (x : ↥({u} : Set (Fin 3 ⊕ Fin 3))ᶜ) (y : ↥({v} : Set (Fin 16))ᶜ),
        J.Adj (.inl x) (.inr y) →
        (x.1 = .inr 0 ∧ y.1 = 1) ∨ (x.1 = .inr 1 ∧ y.1 = 6) ∨ (x.1 = .inr 2 ∧ y.1 = 11) := by
      rintro ⟨(i | j), hx⟩ ⟨y, hy⟩ ⟨hG_a, hfa⟩
      · exact absurd hG_a (by simp [G, u])
      · fin_cases j <;> [left; (right; left); (right; right)] <;>
          exact ⟨rfl, hfa.symm⟩
    have hbr1 : J.IsBridge s(.inl ⟨.inr 0, by simp [u]⟩, .inr ⟨1, by decide⟩) :=
      hbr_edge 0 1 (by decide) 1 (fun x y hxy hpy ↦ by
        rcases hbr_cross x y hxy with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨h1, h2⟩
        · rw [h2] at hpy; exact absurd hpy (by decide)
        · rw [h2] at hpy; exact absurd hpy (by decide)) (by decide) (by decide)
    have hbr2 : J.IsBridge s(.inl ⟨.inr 1, by simp [u]⟩, .inr ⟨6, by decide⟩) :=
      hbr_edge 1 6 (by decide) 2 (fun x y hxy hpy ↦ by
        rcases hbr_cross x y hxy with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · rw [h2] at hpy; exact absurd hpy (by decide)
        · exact ⟨h1, h2⟩
        · rw [h2] at hpy; exact absurd hpy (by decide)) (by decide) (by decide)
    have hbr3 : J.IsBridge s(.inl ⟨.inr 2, by simp [u]⟩, .inr ⟨11, by decide⟩) :=
      hbr_edge 2 11 (by decide) 3 (fun x y hxy hpy ↦ by
        rcases hbr_cross x y hxy with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
        · rw [h2] at hpy; exact absurd hpy (by decide)
        · rw [h2] at hpy; exact absurd hpy (by decide)
        · exact ⟨h1, h2⟩) (by decide) (by decide)
    have hbrJ : ∀ ⦃a b⦄, J.Adj a b → partJ a ≠ partJ b → J.IsBridge s(a, b) := by
      rintro (x | y) (x' | y') hab hne
      · simp [partJ] at hne
      · rcases hbr_cross x y' hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · convert hbr1
        · convert hbr2
        · convert hbr3
      · rcases hbr_cross x' y hab.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Sym2.eq_swap]; convert hbr1
        · rw [Sym2.eq_swap]; convert hbr2
        · rw [Sym2.eq_swap]; convert hbr3
      · exfalso; rcases y with ⟨y, hy⟩; rcases y' with ⟨y', hy'⟩
        have hsame : bridgeVertPart y = bridgeVertPart y' := by
          clear * - hab hy hy'; revert y y' hab hy hy'; decide
        exact hne hsame
    have hcardJ : ∀ i : Fin 4,
        (J.edgeFinset.filter (fun e ↦ ∀ z ∈ e, partJ z = i)).card ≤ 8 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have hsub : J.edgeFinset.filter (fun e ↦ ∀ z ∈ e, partJ z = 0) ⊆
            (Finset.univ.image fun p : Fin 2 × Fin 3 ↦
              s((Sum.inl ⟨.inl p.1.succ, by simp [u]⟩ : ↥({u} : Set _)ᶜ ⊕ ↥({v} : Set _)ᶜ),
                .inl ⟨.inr p.2, by simp [u]⟩)) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heJ, hpart⟩
          induction e using Sym2.ind with | h p q =>
          have hp0 := hpart p (Sym2.mem_mk_left _ _); have hq0 := hpart q (Sym2.mem_mk_right _ _)
          rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hadj : G.Adj p q := J.mem_edgeFinset.mp heJ
            rcases p with i | j <;> rcases q with i' | j'
            · simp [G] at hadj
            · fin_cases i
              · exact (hp rfl).elim
              · exact Finset.mem_image.mpr ⟨(0, j'), Finset.mem_univ _, rfl⟩
              · exact Finset.mem_image.mpr ⟨(1, j'), Finset.mem_univ _, rfl⟩
            · fin_cases i'
              · exact (hq rfl).elim
              · exact Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, Sym2.eq_swap⟩
              · exact Finset.mem_image.mpr ⟨(1, j), Finset.mem_univ _, Sym2.eq_swap⟩
            · simp [G] at hadj
          · exact absurd hq0 (by clear * - q hq; revert q hq; decide)
          · exact absurd hp0 (by clear * - p hp; revert p hp; decide)
          · exact absurd hp0 (by clear * - p hp; revert p hp; decide)
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))
      · let emb : Sym2 (Fin 16) →
            Sym2 (↥({u} : Set (Fin 3 ⊕ Fin 3))ᶜ ⊕ ↥({v} : Set (Fin 16))ᶜ) :=
          Sym2.map fun y ↦ if hy : y = v then .inl ⟨.inl 1, by decide⟩ else .inr ⟨y, hy⟩
        have hsub : J.edgeFinset.filter (fun e ↦ ∀ z ∈ e, partJ z = i) ⊆
            (H.edgeFinset.filter (fun e ↦ ∀ z ∈ e, bridgeVertPart z = i)).image emb := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heJ, hpart⟩
          induction e using Sym2.ind with | h p q =>
          have hp := hpart p (Sym2.mem_mk_left _ _); have hq := hpart q (Sym2.mem_mk_right _ _)
          rcases p with x | ⟨y, hy⟩ <;> rcases q with x' | ⟨y', hy'⟩
          · exact absurd hp.symm hi0
          · exact absurd hp.symm hi0
          · exact absurd hq.symm hi0
          · refine Finset.mem_image.mpr ⟨s(y, y'), Finset.mem_filter.mpr
              ⟨H.mem_edgeFinset.mpr (J.mem_edgeFinset.mp heJ), fun z hz ↦ ?_⟩, ?_⟩
            · rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hp, hq]
            · change s(if h : y = v then _ else _, if h : y' = v then _ else _) = _
              have hy_ne : y ≠ v := hy; have hy'_ne : y' ≠ v := hy'
              rw [dite_eq_right hy_ne, dite_eq_right hy'_ne]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
          (by clear * - i; revert i; decide))
    exact isTopologicallyPlanar_of_bridge_partition (fun z ↦ (hcomp_reg.degree_eq z).le)
      partJ hbrJ hcardJ
  refine ⟨G, H, u, v, f, k33_connected, bridgeVertGraph_connected,
    vertexComp_connected_of_preconnected_left u v hG_pre bridgeVertGraph_connected f
      ⟨1, by decide⟩,
    ?_, ?_, ?_, bridgeVertGraph_isTopologicallyPlanar, hcomp_planar,
    not_isTopologicallyPlanar_completeBipartiteGraph_fin3⟩
  · intro _; convert k33_isRegularOfDegree_three
  · intro _; convert hH_reg
  · intro _; convert hcomp_reg

/-- **Erratum #1 disproof (edge composition)**: there exist finite connected `3`-regular graphs
`G` and `H` (namely $G = K_{3,3}$ and a `10`-vertex `3`-regular planar graph `H` with bridge
`e₂ = s(0, 5)`) such that `H` and `edgeComp G H e₁ e₂ f` are both connected, `3`-regular, and
planar, yet `G` is not planar. This refutes the forward planarity claim in Remark L159 when `e₂`
is a bridge of `H`. -/
theorem exists_not_planar_left_edgeComp_planar :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (H : SimpleGraph (Fin 10))
      (e₁ : Sym2 (Fin 3 ⊕ Fin 3)) (e₂ : Sym2 (Fin 10))
      (_ : e₁ ∈ G.edgeSet) (_ : e₂ ∈ H.edgeSet)
      (f : (e₁ : Set (Fin 3 ⊕ Fin 3)) ≃ (e₂ : Set (Fin 10))),
      G.Connected ∧ H.Connected ∧ (edgeComp G H e₁ e₂ f).Connected ∧
      (∀ [DecidableRel G.Adj], G.IsRegularOfDegree 3) ∧
      (∀ [DecidableRel H.Adj], H.IsRegularOfDegree 3) ∧
      (∀ [DecidableRel (edgeComp G H e₁ e₂ f).Adj], (edgeComp G H e₁ e₂ f).IsRegularOfDegree 3) ∧
      H.IsTopologicallyPlanar ∧ (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar ∧
      ¬ G.IsTopologicallyPlanar := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let H := bridgeEdgeGraph
  let e₁ : Sym2 (Fin 3 ⊕ Fin 3) := s(.inl 0, .inr 0)
  let e₂ : Sym2 (Fin 10) := s(0, 5)
  have he₁ : e₁ ∈ G.edgeSet := Or.inl ⟨rfl, rfl⟩
  have he₂ : e₂ ∈ H.edgeSet := by decide
  let f : (e₁ : Set (Fin 3 ⊕ Fin 3)) ≃ (e₂ : Set (Fin 10)) :=
    { toFun := fun ⟨x, _⟩ ↦
        if x = .inl 0 then ⟨0, Sym2.mem_mk_left 0 5⟩ else ⟨5, Sym2.mem_mk_right 0 5⟩
      invFun := fun ⟨y, _⟩ ↦
        if y = 0 then ⟨.inl 0, Sym2.mem_mk_left _ _⟩ else ⟨.inr 0, Sym2.mem_mk_right _ _⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases (by simpa [e₁] using hx : x = .inl 0 ∨ x = .inr 0) with rfl | rfl <;> simp
      right_inv := by
        rintro ⟨y, hy⟩
        rcases (by simpa [e₂] using hy : y = 0 ∨ y = 5) with rfl | rfl <;> simp }
  have hnot_br_e₁ : ¬ G.IsBridge e₁ := by
    rw [isBridge_iff, not_not]
    exact (Adj.reachable (show (G.deleteEdges {e₁}).Adj (.inl 0) (.inr 1) from
      ⟨k33_adj_inl_inr 0 1, by simp [e₁]⟩)).trans
      ((Adj.reachable (show (G.deleteEdges {e₁}).Adj (.inr 1) (.inl 1) from
        ⟨k33_adj_inr_inl 1 1, by simp [e₁]⟩)).trans
        (Adj.reachable (show (G.deleteEdges {e₁}).Adj (.inl 1) (.inr 0) from
          ⟨k33_adj_inl_inr 1 0, by simp [e₁]⟩)))
  have hH_reg : H.IsRegularOfDegree 3 := fun x ↦ by revert x; decide
  have hcomp_reg := isRegularOfDegree_edgeComp k33_isRegularOfDegree_three hH_reg he₁ he₂ f
  let partJ : (Fin 3 ⊕ Fin 3) ⊕ Fin 10 → Fin 3 :=
    Sum.elim (fun _ ↦ 0) (fun y ↦ if y.1 < 5 then 1 else 2)
  have hcomp_planar : (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar := by
    let J := edgeComp G H e₁ e₂ f
    have hbrJ : ∀ ⦃a b⦄, J.Adj a b → partJ a ≠ partJ b → J.IsBridge s(a, b) := by
      intro a b hab hne
      have hcut1 : J.IsBridge s(.inl (.inl 0), .inr (0 : Fin 10)) :=
        isBridge_of_cut (fun z ↦ decide (partJ z = 1)) (by
          rintro (x | y) (x' | y') hpq hneq
          · simp [partJ] at hneq
          · rcases hpq with ⟨hx, rfl⟩
            rcases (by simpa [e₁] using hx : x = .inl 0 ∨ x = .inr 0) with rfl | rfl
            · rfl
            · simp [partJ, f] at hneq
          · rcases hpq with ⟨hx, rfl⟩
            rcases (by simpa [e₁] using hx : x' = .inl 0 ∨ x' = .inr 0) with rfl | rfl
            · exact Sym2.eq_swap
            · simp [partJ, f] at hneq
          · exfalso; have : partJ (.inr y) = partJ (.inr y') := by
              dsimp [partJ]; rcases hpq with ⟨h1, h2⟩; clear * - h1 h2; revert y y' h1 h2; decide
            rw [this] at hneq; exact hneq rfl) (by decide)
      have hcut2 : J.IsBridge s(.inl (.inr 0), .inr (5 : Fin 10)) :=
        isBridge_of_cut (fun z ↦ decide (partJ z = 2)) (by
          rintro (x | y) (x' | y') hpq hneq
          · simp [partJ] at hneq
          · rcases hpq with ⟨hx, rfl⟩
            rcases (by simpa [e₁] using hx : x = .inl 0 ∨ x = .inr 0) with rfl | rfl
            · simp [partJ, f] at hneq
            · rfl
          · rcases hpq with ⟨hx, rfl⟩
            rcases (by simpa [e₁] using hx : x' = .inl 0 ∨ x' = .inr 0) with rfl | rfl
            · simp [partJ, f] at hneq
            · exact Sym2.eq_swap
          · exfalso; have : partJ (.inr y) = partJ (.inr y') := by
              dsimp [partJ]; rcases hpq with ⟨h1, h2⟩; clear * - h1 h2; revert y y' h1 h2; decide
            rw [this] at hneq; exact hneq rfl) (by decide)
      rcases a with x | y <;> rcases b with x' | y'
      · simp [partJ] at hne
      · rcases hab with ⟨hx, rfl⟩
        rcases (by simpa [e₁] using hx : x = .inl 0 ∨ x = .inr 0) with rfl | rfl
        · simpa [f] using hcut1
        · simpa [f] using hcut2
      · rcases hab with ⟨hx, rfl⟩
        rcases (by simpa [e₁] using hx : x' = .inl 0 ∨ x' = .inr 0) with rfl | rfl
        · rw [Sym2.eq_swap]; simpa [f] using hcut1
        · rw [Sym2.eq_swap]; simpa [f] using hcut2
      · exfalso; have : partJ (.inr y) = partJ (.inr y') := by
          dsimp [partJ]; rcases hab with ⟨h1, h2⟩; clear * - h1 h2; revert y y' h1 h2; decide
        exact hne this
    have hcardJ : ∀ i : Fin 3,
        (J.edgeFinset.filter (fun e ↦ ∀ z ∈ e, partJ z = i)).card ≤ 8 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have hsub : J.edgeFinset.filter (fun e ↦ ∀ z ∈ e, partJ z = 0) ⊆
            ((Finset.univ.erase ((0 : Fin 3), (0 : Fin 3))).image fun p : Fin 3 × Fin 3 ↦
              s((Sum.inl (.inl p.1) : (Fin 3 ⊕ Fin 3) ⊕ Fin 10), .inl (.inr p.2))) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heJ, hpart⟩
          induction e using Sym2.ind with | h p q =>
          have hp0 := hpart p (Sym2.mem_mk_left _ _); have hq0 := hpart q (Sym2.mem_mk_right _ _)
          rcases p with x | y <;> rcases q with x' | y'
          · rcases (J.mem_edgeFinset.mp heJ : G.Adj x x' ∧ s(x, x') ≠ e₁) with ⟨hadj, hne⟩
            rcases x with i | j <;> rcases x' with i' | j'
            · simp [G] at hadj
            · exact Finset.mem_image.mpr ⟨(i, j'), Finset.mem_erase.mpr
                ⟨fun h ↦ hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl), Finset.mem_univ _⟩,
                rfl⟩
            · exact Finset.mem_image.mpr ⟨(i', j), Finset.mem_erase.mpr
                ⟨fun h ↦ hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Sym2.eq_swap),
                  Finset.mem_univ _⟩, Sym2.eq_swap⟩
            · simp [G] at hadj
          · dsimp [partJ] at hq0; split_ifs at hq0 <;> cases hq0
          · dsimp [partJ] at hp0; split_ifs at hp0 <;> cases hp0
          · dsimp [partJ] at hp0; split_ifs at hp0 <;> cases hp0
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))
      · let j₀ : Fin 2 := if i = 1 then 0 else 1
        let emb : Sym2 (Fin 10) → Sym2 ((Fin 3 ⊕ Fin 3) ⊕ Fin 10) := Sym2.map Sum.inr
        have hsub : J.edgeFinset.filter (fun e ↦ ∀ z ∈ e, partJ z = i) ⊆
            (H.edgeFinset.filter (fun e ↦ ∀ z ∈ e, bridgeEdgePart z = j₀)).image emb := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heJ, hpart⟩
          induction e using Sym2.ind with | h p q =>
          have hp := hpart p (Sym2.mem_mk_left _ _); have hq := hpart q (Sym2.mem_mk_right _ _)
          rcases p with x | y <;> rcases q with x' | y'
          · exact absurd hp.symm hi0
          · exact absurd hp.symm hi0
          · exact absurd hq.symm hi0
          · refine Finset.mem_image.mpr ⟨s(y, y'), Finset.mem_filter.mpr
              ⟨H.mem_edgeFinset.mpr (J.mem_edgeFinset.mp heJ).1, fun z hz ↦ ?_⟩, rfl⟩
            have hconv : ∀ w : Fin 10, partJ (.inr w) = i → bridgeEdgePart w = j₀ := fun w hw ↦ by
              dsimp [partJ, j₀] at hw ⊢
              clear * - i hi0 w hw; revert i hi0 w hw; decide
            rcases Sym2.mem_iff.mp hz with hzy | hzy'
            · exact hconv z (hzy ▸ hp)
            · exact hconv z (hzy' ▸ hq)
        have hbd : ∀ k : Fin 2,
            (bridgeEdgeGraph.edgeFinset.filter (fun e ↦ ∀ z ∈ e, bridgeEdgePart z = k)).card ≤ 8 :=
          fun k ↦ by revert k; decide
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hbd j₀))
    exact isTopologicallyPlanar_of_bridge_partition (fun z ↦ (hcomp_reg.degree_eq z).le)
      partJ hbrJ hcardJ
  refine ⟨G, H, e₁, e₂, he₁, he₂, f, k33_connected, bridgeEdgeGraph_connected,
    edgeComp_connected_of_not_isBridge_left k33_connected
      bridgeEdgeGraph_connected hnot_br_e₁ e₂ f,
    ?_, ?_, ?_, bridgeEdgeGraph_isTopologicallyPlanar, hcomp_planar,
    not_isTopologicallyPlanar_completeBipartiteGraph_fin3⟩
  · intro _; convert k33_isRegularOfDegree_three
  · intro _; convert hH_reg
  · intro _; convert hcomp_reg

end PlanarityErratum

end Papers.arxiv_2110_04985
