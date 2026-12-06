module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Duffy, Todd Mullen, "An
   Analogue of Quasi-Transitivity for Edge-Coloured Graphs", arXiv:2105.08676,
   https://arxiv.org/abs/2105.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08676.QuasiTransitiveOrientation

/-!
# Partial Quasi-Transitive Orientations and Uniquely Orientable Graphs

This module formalizes under standard Lean axioms Section 4 (lines 1259–1436) of Christopher
Duffy and Todd Mullen, *An Analogue of Quasi-Transitivity for Edge-Coloured Graphs*
(`arXiv:2105.08676v1`): the ambient-`G` forced partial quasi-transitive orientation
`\Gamma_{\overrightarrow{uv}}`, a verified discrepancy under the literal maximum-edge
uniquely quasi-transitively orientable subgraph reading on line 1274, the orientation-forcing
edge relation `\mathcal{O}_G` and its identity with `\mathcal{C}_G`, unique quasi-transitive
orientability of each class subgraph `G[S_e]`, exact counting `2 ^ k` of quasi-transitive
orientations, equivalence between unique quasi-transitive orientability and non-existence of a
proper quasi-transitive `2`-edge-colouring, and the concrete six-vertex witness from Figure 9.

## Main declarations

- `IsLiteralPartialQTOrientation`, `exists_counterexample_literal_thm_uniquePQTOGUV`
- `forcedPartialQTOrientation`, `orientByFun`, `quasiTransitiveOrientationEquivFun`,
  `forcedPartialQTOrientation_adj_iff_mem_minClosedEdges`,
  `forcedPartialQTOrientation_edgeSet_eq_minClosedEdges`,
  `isQuasiTransitiveOrientationOf_forcedPartialQTOrientation`
- `OrientationSameRel`, `OrientationEquivClass`, `orientationSameRel_iff_colorSameRel`,
  `orientationEquivClassEquivColorEquivClass`,
  `card_orientationEquivClass_eq_card_colorEquivClass`
- `sameEdgeClass_trans_of_transitiveOrientation`,
  `isUniquelyQTOrientable_edgeSubgraph_minClosedEdges`,
  `isUniquelyQTOrientable_edgeSubgraph_orientationClass`,
  `exists_graph_card_orientationEquivClass_eq`,
  `card_quasiTransitiveOrientation_eq_two_pow`,
  `card_quasiTransitiveOrientation_eq_two_pow_orientationEquivClass`,
  `isUniquelyQTOrientable_iff_card_colorEquivClass_eq_one`,
  `exists_counterexample_literal_uniquelyQTOrientable_bot`,
  `isUniquelyQTOrientable_iff_not_isProperlyQTColorable`,
  `isUniquelyQTOrientable_iff_forall_isTrivialColoring`
- `figQTExampleOrientDigraph`, `figQTExampleGraph`, `figQTExampleGraph_eq_figQT2ECLeftGraph`,
  `figQTExampleOrient`, `isComparabilityGraph_figQTExampleGraph`,
  `card_colorEquivClass_figQTExampleGraph`, `card_orientationEquivClass_figQTExampleGraph`,
  `forcedPartialQTOrientation_figQTExampleGraph_v1v2_adj`,
  `arcCount_forcedPartialQTOrientation_figQTExampleGraph_v1v2`

## Source correspondence

Corresponds to `QT2EC_Publication_ArXiV_May_18,_2021.tex`:
- Section 4, lines 1273–1384 (Theorem 4.1):
  `IsLiteralPartialQTOrientation`, `exists_counterexample_literal_thm_uniquePQTOGUV`,
  `forcedPartialQTOrientation`, `forcedPartialQTOrientation_adj_iff_mem_minClosedEdges`,
  `forcedPartialQTOrientation_edgeSet_eq_minClosedEdges`,
  `isQuasiTransitiveOrientationOf_forcedPartialQTOrientation`, `OrientationSameRel`,
  `OrientationEquivClass`, `orientationSameRel_iff_colorSameRel`.
- Section 4, lines 1386–1435 (Corollaries 4.2, 4.3, Theorem 4.4, Corollary 4.5, and
  Theorem 4.6): `sameEdgeClass_trans_of_transitiveOrientation`,
  `isUniquelyQTOrientable_edgeSubgraph_minClosedEdges`,
  `isUniquelyQTOrientable_edgeSubgraph_orientationClass`,
  `exists_graph_card_orientationEquivClass_eq`, `card_quasiTransitiveOrientation_eq_two_pow`,
  `card_quasiTransitiveOrientation_eq_two_pow_orientationEquivClass`,
  `isUniquelyQTOrientable_iff_card_colorEquivClass_eq_one`,
  `exists_counterexample_literal_uniquelyQTOrientable_bot`,
  `isUniquelyQTOrientable_iff_not_isProperlyQTColorable`,
  `isUniquelyQTOrientable_iff_forall_isTrivialColoring`.
- Section 4, lines 1275–1354 & 1422 (Figure 9): `figQTExampleOrientDigraph`,
  `figQTExampleGraph`, `figQTExampleGraph_eq_figQT2ECLeftGraph`, `figQTExampleOrient`,
  `isComparabilityGraph_figQTExampleGraph`, `card_colorEquivClass_figQTExampleGraph`,
  `card_orientationEquivClass_figQTExampleGraph`,
  `forcedPartialQTOrientation_figQTExampleGraph_v1v2_adj`,
  `arcCount_forcedPartialQTOrientation_figQTExampleGraph_v1v2`.

## Formalization Notes

See `README.md#formalization-notes` for:
- the verified discrepancy on the literal subgraph definition of partial quasi-transitive
  orientations (Theorem 4.1, `QT2EC_Publication_ArXiV_May_18,_2021.tex`, line 1274 and
  lines 1357–1364), witnessed on `K₃` by `exists_counterexample_literal_thm_uniquePQTOGUV` and
  resolved by `forcedPartialQTOrientation`;
- the omitted non-empty edge-set hypothesis `G ≠ ⊥` in Corollary 4.5 and Theorem 4.6
  (`QT2EC_Publication_ArXiV_May_18,_2021.tex`, lines 1417–1419 and 1433–1435), witnessed on
  `⊥ : SimpleGraph (Fin 2)` by `exists_counterexample_literal_uniquelyQTOrientable_bot`.
-/

public section

open Function

namespace Papers.arxiv_2105_08676

/-! ### 1. Partial Quasi-Transitive Orientations, Discrepancy Check, and Relation `\mathcal{O}_G` -/

section PartialQTOrientations

variable {V : Type*}

/-- Literal subgraph reading of Duffy–Mullen's partial quasi-transitive orientation generated by
`(u, v)`: a maximum-edge uniquely quasi-transitively orientable spanning subgraph `H ≤ G` paired
with a quasi-transitive orientation `D` of `H` containing `(u, v)`. -/
@[expose] def IsLiteralPartialQTOrientation (G : SimpleGraph V) (u v : V)
    (H : SimpleGraph V) (D : Digraph V) : Prop :=
  H ≤ G ∧ IsUniquelyQTOrientable H ∧ IsQuasiTransitiveOrientationOf D H ∧ D.Adj u v ∧
    ∀ H' : SimpleGraph V, ∀ D' : Digraph V,
      H' ≤ G → IsUniquelyQTOrientable H' → IsQuasiTransitiveOrientationOf D' H' → D'.Adj u v →
        H'.edgeSet.ncard ≤ H.edgeSet.ncard
/-- Definitional unfolding of `IsLiteralPartialQTOrientation`. -/
lemma isLiteralPartialQTOrientation_def (G : SimpleGraph V) (u v : V)
    (H : SimpleGraph V) (D : Digraph V) :
    IsLiteralPartialQTOrientation G u v H D =
      (H ≤ G ∧ IsUniquelyQTOrientable H ∧ IsQuasiTransitiveOrientationOf D H ∧ D.Adj u v ∧
        ∀ H' : SimpleGraph V, ∀ D' : Digraph V,
          H' ≤ G → IsUniquelyQTOrientable H' → IsQuasiTransitiveOrientationOf D' H' →
            D'.Adj u v → H'.edgeSet.ncard ≤ H.edgeSet.ncard) := rfl
/-- Logical characterization of `IsLiteralPartialQTOrientation`. -/
@[grind =] theorem isLiteralPartialQTOrientation_iff {G : SimpleGraph V} {u v : V}
    {H : SimpleGraph V} {D : Digraph V} :
    IsLiteralPartialQTOrientation G u v H D ↔
      H ≤ G ∧ IsUniquelyQTOrientable H ∧ IsQuasiTransitiveOrientationOf D H ∧ D.Adj u v ∧
        ∀ H' : SimpleGraph V, ∀ D' : Digraph V,
          H' ≤ G → IsUniquelyQTOrientable H' → IsQuasiTransitiveOrientationOf D' H' →
            D'.Adj u v → H'.edgeSet.ncard ≤ H.edgeSet.ncard := .rfl

/-- Verified source discrepancy on the literal maximum-edge subgraph definition: on `K₃`
(`⊤ : SimpleGraph (Fin 3)`), the equivalence class `S_{01}` has cardinality `1`, whereas every
literal maximum-edge uniquely quasi-transitively orientable subgraph containing `(0, 1)` has `2`
edges (and two distinct `2`-edge subgraphs attain the maximum). -/
theorem exists_counterexample_literal_thm_uniquePQTOGUV :
    ∃ (G : SimpleGraph (Fin 3)) (u v : Fin 3) (huv : G.Adj u v),
      G.IsComparabilityGraph ∧
      (∀ H D, IsLiteralPartialQTOrientation G u v H D →
        (minClosedEdges G ⟨s(u, v), huv⟩).ncard < H.edgeSet.ncard) ∧
      ∃ H₁ D₁ H₂ D₂, H₁ ≠ H₂ ∧
        IsLiteralPartialQTOrientation G u v H₁ D₁ ∧
        IsLiteralPartialQTOrientation G u v H₂ D₂ := by
  let G : SimpleGraph (Fin 3) := ⊤; have huv : G.Adj 0 1 := by decide
  let T₀ : G.TransitiveOrientation :=
    ⟨⟨fun a b ↦ a < b⟩, ⟨fun _ _ h1 h2 ↦ lt_asymm h1 h2, by
      ext a b; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G,
        SimpleGraph.top_adj]; exact ⟨fun ⟨hne, _⟩ ↦ hne, fun hne ↦ ⟨hne, ne_iff_lt_or_gt.mp hne⟩⟩⟩,
      fun _ _ _ h1 h2 ↦ lt_trans h1 h2⟩
  have hS_eq : minClosedEdges G ⟨s(0, 1), huv⟩ = {⟨s(0, 1), huv⟩} :=
    Set.Subset.antisymm (minClosedEdges_subset ⟨rfl, fun d hd s hs hp3 ↦ by
      obtain ⟨x, _, _, hxz, hnadj, _, _, _, _⟩ := hp3; exact hnadj (by simp [G, hxz])⟩)
      (by simpa only [Set.singleton_subset_iff] using self_mem_minClosedEdges ⟨s(0, 1), huv⟩)
  have hS_card : (minClosedEdges G ⟨s(0, 1), huv⟩).ncard = 1 := by rw [hS_eq, Set.ncard_singleton]
  have hnot_top : ¬ IsUniquelyQTOrientable G := fun huniq ↦ by
    let Q₁ : QuasiTransitiveOrientation G := QuasiTransitiveOrientation.ofTransitiveOrientation T₀
    let D₃ : Digraph (Fin 3) := ⟨fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)⟩
    have hD₃ : IsQuasiTransitiveOrientationOf D₃ G :=
      ⟨⟨fun a b h1 h2 ↦ by revert h1 h2; fin_cases a <;> fin_cases b <;> decide, by
        ext a b; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        fin_cases a <;> fin_cases b <;> decide⟩,
        fun x y z hxy hyz ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [D₃, G]⟩
    let Q₃ := (QuasiTransitiveOrientation.equivSubtype G).symm ⟨D₃, hD₃⟩
    let f : Fin 3 → QuasiTransitiveOrientation G := ![Q₁, Q₁.reverse, Q₃]
    have hinj : Injective f := fun i j hij ↦ by
      have h01 := congrArg (fun q : QuasiTransitiveOrientation G ↦ q.toDigraph.Adj 0 1) hij
      have h02 := congrArg (fun q : QuasiTransitiveOrientation G ↦ q.toDigraph.Adj 0 2) hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso; dsimp [f, Q₁, Q₃, T₀, D₃] at h01
           simp only [Digraph.reverse_adj] at h01; revert h01; decide)
        | (exfalso; dsimp [f, Q₁, Q₃, T₀, D₃] at h02; revert h02; decide)
    have hle : 3 ≤ Fintype.card (QuasiTransitiveOrientation G) := by
      simpa using Fintype.card_le_of_injective f hinj
    rw [isUniquelyQTOrientable_iff, Nat.card_eq_fintype_card] at huniq; omega
  let mkP3 : Fin 3 → SimpleGraph (Fin 3) := fun a ↦
    { Adj := fun x y ↦ x ≠ y ∧ (x = a ∨ y = a)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let H₁ := mkP3 1; let H₂ := mkP3 0
  let D₁ : Digraph (Fin 3) := ⟨fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 1)⟩
  let D₂ : Digraph (Fin 3) := ⟨fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)⟩
  have hD₁ : IsQuasiTransitiveOrientationOf D₁ H₁ :=
    ⟨⟨fun a b h1 h2 ↦ by revert h1 h2; fin_cases a <;> fin_cases b <;> decide, by
      ext a b; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      fin_cases a <;> fin_cases b <;> simp [D₁, H₁, mkP3]⟩,
      fun x y z hxy hyz ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [D₁]⟩
  have hD₂ : IsQuasiTransitiveOrientationOf D₂ H₂ :=
    ⟨⟨fun a b h1 h2 ↦ by revert h1 h2; fin_cases a <;> fin_cases b <;> decide, by
      ext a b; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      fin_cases a <;> fin_cases b <;> simp [D₂, H₂, mkP3]⟩,
      fun x y z hxy hyz ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [D₂]⟩
  have hU_mk : ∀ c a b : Fin 3, c ≠ a → c ≠ b → a ≠ b →
      ∀ D, IsQuasiTransitiveOrientationOf D (mkP3 c) → IsUniquelyQTOrientable (mkP3 c) := by
    intro c a b hca hcb hab D hD
    let eca : (mkP3 c).edgeSet := ⟨s(c, a), ⟨hca, Or.inl rfl⟩⟩
    let ecb : (mkP3 c).edgeSet := ⟨s(c, b), ⟨hcb, Or.inl rfl⟩⟩
    have hp3 : (mkP3 c).ForcingAdj ⟨s(a, c), ⟨hca.symm, Or.inr rfl⟩⟩ ecb :=
      SimpleGraph.forcingAdj_of_p3 (⟨hca.symm, Or.inr rfl⟩ : (mkP3 c).Adj a c)
        (⟨hcb, Or.inl rfl⟩ : (mkP3 c).Adj c b) fun ⟨_, hc⟩ ↦ hc.elim hca.symm hcb.symm
    have hsame : (mkP3 c).SameEdgeClass eca ecb :=
      ((Subtype.ext Sym2.eq_swap : (⟨s(a, c), _⟩ : (mkP3 c).edgeSet) = eca) ▸ hp3).sameEdgeClass
    refine QuasiTransitiveOrientation.card_eq_two_of_forall_sameEdgeClass (fun e f ↦ ?_)
      (fun hbot ↦ by have h0 : (mkP3 c).Adj c a := ⟨hca, Or.inl rfl⟩; rw [hbot] at h0; exact h0)
      ((QuasiTransitiveOrientation.equivSubtype (mkP3 c)).symm ⟨D, hD⟩)
    have h3 : ∀ z : Fin 3, z = c ∨ z = a ∨ z = b := fun z ↦ by
      have h1 := Fin.val_ne_of_ne hca; have h2 := Fin.val_ne_of_ne hcb
      have h3 := Fin.val_ne_of_ne hab; simp only [Fin.ext_iff]; omega
    suffices h2 : ∀ g : (mkP3 c).edgeSet, g = eca ∨ g = ecb by
      rcases h2 e with rfl | rfl <;> rcases h2 f with rfl | rfl
      exacts [(mkP3 c).sameEdgeClass_refl _, hsame, (mkP3 c).sameEdgeClass_symm hsame,
        (mkP3 c).sameEdgeClass_refl _]
    rintro ⟨z, hz⟩; induction z using Sym2.ind with | _ x y =>
    rcases hz with ⟨hxy, rfl | rfl⟩
    · rcases h3 y with rfl | rfl | rfl
      exacts [(hxy rfl).elim, Or.inl (Subtype.ext rfl), Or.inr (Subtype.ext rfl)]
    · rcases h3 x with rfl | rfl | rfl
      exacts [(hxy rfl).elim, Or.inl (Subtype.ext Sym2.eq_swap), Or.inr (Subtype.ext Sym2.eq_swap)]
  have hU₁ := hU_mk 1 0 2 (by decide) (by decide) (by decide) D₁ hD₁
  have hU₂ := hU_mk 0 1 2 (by decide) (by decide) (by decide) D₂ hD₂
  have hcard_top : G.edgeSet.ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card', show G.edgeSet.toFinset = {s(0, 1), s(0, 2), s(1, 2)} by
      ext z; induction z using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [G, Sym2.eq_swap]]
    decide
  have hmax_le : ∀ H' : SimpleGraph (Fin 3), H' ≤ G → IsUniquelyQTOrientable H' →
      H'.edgeSet.ncard ≤ 2 := fun H' hle hU ↦ by
    have hsub : H'.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_subset_edgeSet.mpr hle
    have hle3 : H'.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub G.edgeSet.toFinite
    rw [hcard_top] at hle3; by_contra hgt
    exact hnot_top (SimpleGraph.edgeSet_inj.mp
      (Set.eq_of_subset_of_ncard_le hsub (by omega : G.edgeSet.ncard ≤ H'.edgeSet.ncard)
        G.edgeSet.toFinite) ▸ hU)
  have hcard_H₁ : H₁.edgeSet.ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', show H₁.edgeSet.toFinset = {s(0, 1), s(1, 2)} by
      ext z; induction z using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [H₁, mkP3, Sym2.eq_swap]]
    decide
  have hcard_H₂ : H₂.edgeSet.ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', show H₂.edgeSet.toFinset = {s(0, 1), s(0, 2)} by
      ext z; induction z using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [H₂, mkP3, Sym2.eq_swap]]
    decide
  refine ⟨G, 0, 1, huv, ⟨T₀⟩, fun H D hlit ↦ ?_, H₁, D₁, H₂, D₂, ?_, ?_, ?_⟩
  · have h2 : 2 ≤ H.edgeSet.ncard :=
      hcard_H₁ ▸ hlit.2.2.2.2 H₁ D₁ (fun _ _ ⟨h, _⟩ ↦ h) hU₁ hD₁ (by simp [D₁])
    omega
  · intro heq; have h12 : H₁.Adj 1 2 := by simp [H₁, mkP3]
    rw [heq] at h12; simp [H₂, mkP3] at h12
  · exact ⟨fun _ _ ⟨h, _⟩ ↦ h, hU₁, hD₁, by simp [D₁],
      fun H' _ hle hU _ _ ↦ hcard_H₁ ▸ hmax_le H' hle hU⟩
  · exact ⟨fun _ _ ⟨h, _⟩ ↦ h, hU₂, hD₂, by simp [D₂],
      fun H' _ hle hU _ _ ↦ hcard_H₂ ▸ hmax_le H' hle hU⟩

/-- The ambient-`G` forced partial quasi-transitive orientation `\Gamma_{\overrightarrow{uv}}`
generated by an arc `(u, v)` (`G.Adj u v`): all arcs `(a, b)` of `G` that must be directed from
`a` to `b` in every quasi-transitive orientation of `G` containing `(u, v)`. -/
@[expose] def forcedPartialQTOrientation (G : SimpleGraph V) (u v : V) (_ : G.Adj u v) :
    Digraph V where
  Adj a b := G.Adj a b ∧
    ∀ D : QuasiTransitiveOrientation G, D.toDigraph.Adj u v → D.toDigraph.Adj a b
/-- Definitional unfolding of `forcedPartialQTOrientation`. -/
lemma forcedPartialQTOrientation_def (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) :
    forcedPartialQTOrientation G u v huv = ⟨fun a b ↦ G.Adj a b ∧
      ∀ D : QuasiTransitiveOrientation G, D.toDigraph.Adj u v → D.toDigraph.Adj a b⟩ := rfl
/-- Adjacency characterization in `forcedPartialQTOrientation`. -/
@[simp, grind =] theorem forcedPartialQTOrientation_adj {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) :
    (forcedPartialQTOrientation G u v huv).Adj a b ↔
      G.Adj a b ∧ ∀ D : QuasiTransitiveOrientation G, D.toDigraph.Adj u v → D.toDigraph.Adj a b :=
  .rfl

/-- Reversing the generating arc `(u, v)` reverses `forcedPartialQTOrientation`. -/
theorem forcedPartialQTOrientation_reverse {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    forcedPartialQTOrientation G v u huv.symm =
      (forcedPartialQTOrientation G u v huv).reverse := by
  ext a b; simp only [forcedPartialQTOrientation_adj, Digraph.reverse_adj, G.adj_comm a b]
  exact and_congr_right fun _ ↦ ⟨fun h D hDuv ↦ h D.reverse (by simpa using hDuv),
    fun h D hDvu ↦ h D.reverse (by simpa using hDvu)⟩

/-- Flipping a transitive orientation `ρ` on each `\mathcal{C}_G`-equivalence class independently
according to `φ : ColorEquivClass G → Bool` always yields a quasi-transitive orientation of `G`. -/
@[expose] def orientByFun (G : SimpleGraph V) (ρ : G.TransitiveOrientation)
    (φ : ColorEquivClass G → Bool) : QuasiTransitiveOrientation G where
  toDigraph := ⟨fun x y ↦ ∃ h : G.Adj x y,
    if φ (Quotient.mk (colorSameSetoid G) ⟨s(x, y), h⟩) then ρ.toDigraph.Adj x y
    else ρ.toDigraph.Adj y x⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨hxy, h1⟩ ⟨hyx, h2⟩
      have he : (⟨s(y, x), hyx⟩ : G.edgeSet) = ⟨s(x, y), hxy⟩ := Subtype.ext Sym2.eq_swap
      rw [he] at h2; split_ifs at h1 h2; exacts [ρ.not_adj_symm h1 h2, ρ.not_adj_symm h2 h1]
    · ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      refine ⟨fun h ↦ h.elim (fun ⟨hxy, _⟩ ↦ hxy) (fun ⟨hyx, _⟩ ↦ hyx.symm), fun hxy ↦ ?_⟩
      have he : (⟨s(y, x), hxy.symm⟩ : G.edgeSet) = ⟨s(x, y), hxy⟩ := Subtype.ext Sym2.eq_swap
      cases hval : φ (Quotient.mk (colorSameSetoid G) ⟨s(x, y), hxy⟩) <;>
        rcases ρ.isOrientationOf.adj_or_adj_of_adj hxy with h1 | h2
      · exact Or.inr ⟨hxy.symm, by rw [he, hval]; simpa using h1⟩
      · exact Or.inl ⟨hxy, by rw [hval]; simpa using h2⟩
      · exact Or.inl ⟨hxy, by rw [hval]; simpa using h1⟩
      · exact Or.inr ⟨hxy.symm, by rw [he, hval]; simpa using h2⟩
  isQuasiTransitive := by
    intro x y z ⟨hxy, h1⟩ ⟨hyz, h2⟩
    have hxz : G.Adj x z := by
      by_cases hsame : minClosedEdges G ⟨s(x, y), hxy⟩ = minClosedEdges G ⟨s(y, z), hyz⟩
      · have hrel : ColorSameRel G ⟨s(x, y), hxy⟩ ⟨s(y, z), hyz⟩ :=
          colorSameRel_iff_mem_minClosedEdges.mpr (hsame ▸ self_mem_minClosedEdges _)
        rw [← Quotient.sound hrel] at h2; split_ifs at h1 h2
        · exact ρ.adj_of_toDigraph_adj (ρ.trans h1 h2)
        · exact (ρ.adj_of_toDigraph_adj (ρ.trans h2 h1)).symm
      · exact adj_of_minClosedEdges_ne hxy hyz hsame
    have he : (⟨s(z, x), hxz.symm⟩ : G.edgeSet) = ⟨s(x, z), hxz⟩ := Subtype.ext Sym2.eq_swap
    rcases ρ.isOrientationOf.adj_or_adj_of_adj hxz with hρ | hρ <;>
      cases hval : φ (Quotient.mk (colorSameSetoid G) ⟨s(x, z), hxz⟩)
    · exact Or.inr ⟨hxz.symm, by rw [he, hval]; simpa using hρ⟩
    · exact Or.inl ⟨hxz, by rw [hval]; simpa using hρ⟩
    · exact Or.inl ⟨hxz, by rw [hval]; simpa using hρ⟩
    · exact Or.inr ⟨hxz.symm, by rw [he, hval]; simpa using hρ⟩

/-- Canonical equivalence between `QuasiTransitiveOrientation G` and `ColorEquivClass G → Bool`
relative to any reference transitive orientation `ρ`. -/
@[expose] noncomputable def quasiTransitiveOrientationEquivFun (G : SimpleGraph V)
    (ρ : G.TransitiveOrientation) :
    QuasiTransitiveOrientation G ≃ (ColorEquivClass G → Bool) where
  toFun D := Quotient.lift (fun e : G.edgeSet ↦
    @decide (D.toDigraph.AgreesOnEdge ρ.toDigraph e.1) (Classical.propDecidable _))
    fun e f hrel ↦ decide_eq_decide.mpr (D.agreesOnEdge_iff_of_sameEdgeClass
      (QuasiTransitiveOrientation.ofTransitiveOrientation ρ)
      (colorSameRel_iff_sameEdgeClass.mp hrel))
  invFun φ := orientByFun G ρ φ
  left_inv D := by
    classical
    ext x y; constructor
    · rintro ⟨hxy, h⟩; dsimp only at h; split_ifs at h with hdec
      · exact ((D.isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf hxy).mp
          (of_decide_eq_true hdec)).mpr h
      · rcases D.isOrientationOf.adj_or_adj_of_adj hxy with hD | hD
        · exact hD
        · exfalso; apply fun hagr ↦ hdec (decide_eq_true hagr)
          rw [D.isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf hxy]
          exact ⟨fun hD' ↦ absurd hD' (D.not_adj_symm hD), fun hρ ↦ absurd h (ρ.not_adj_symm hρ)⟩
    · intro hDxy; have hxy : G.Adj x y := D.adj_of_toDigraph_adj hDxy
      refine ⟨hxy, ?_⟩; dsimp only; split_ifs with hdec
      · exact ((D.isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf hxy).mp
          (of_decide_eq_true hdec)).mp hDxy
      · rcases ρ.isOrientationOf.adj_or_adj_of_adj hxy with hρ | hρ
        · exfalso; apply fun hagr ↦ hdec (decide_eq_true hagr)
          rw [D.isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf hxy]
          exact ⟨fun _ ↦ hρ, fun _ ↦ hDxy⟩
        · exact hρ
  right_inv φ := by
    classical
    funext q; induction q using Quotient.inductionOn with | h e =>
    rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := hz
    change @decide ((orientByFun G ρ φ).toDigraph.AgreesOnEdge ρ.toDigraph s(x, y))
        (Classical.propDecidable _) = φ (Quotient.mk (colorSameSetoid G) ⟨s(x, y), hxy⟩)
    cases hval : φ (Quotient.mk (colorSameSetoid G) ⟨s(x, y), hxy⟩)
    · refine decide_eq_false fun hagr ↦ ?_
      have hiff := ((orientByFun G ρ φ).isOrientationOf.agreesOnEdge_mk_iff
        ρ.isOrientationOf hxy).mp hagr
      rcases ρ.isOrientationOf.adj_or_adj_of_adj hxy with hρ | hρ
      · exact ρ.not_adj_symm hρ (by simpa [orientByFun, hval] using (hiff.mpr hρ).2)
      · exact ρ.not_adj_symm hρ
          (by simpa [orientByFun, hval] using hiff.mp ⟨hxy, by simp [hval, hρ]⟩)
    · refine decide_eq_true ?_
      rw [(orientByFun G ρ φ).isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf hxy]
      simp [orientByFun, hval, hxy]

/-- Forward evaluation of `quasiTransitiveOrientationEquivFun` on a quotient class. -/
@[simp, grind =] theorem quasiTransitiveOrientationEquivFun_apply_mk (G : SimpleGraph V)
    (ρ : G.TransitiveOrientation) (D : QuasiTransitiveOrientation G) (e : G.edgeSet) :
    quasiTransitiveOrientationEquivFun G ρ D (Quotient.mk (colorSameSetoid G) e) =
      @decide (D.toDigraph.AgreesOnEdge ρ.toDigraph e.1) (Classical.propDecidable _) := rfl
/-- Inverse evaluation of `quasiTransitiveOrientationEquivFun` equals `orientByFun`. -/
@[simp, grind =] theorem quasiTransitiveOrientationEquivFun_symm_apply (G : SimpleGraph V)
    (ρ : G.TransitiveOrientation) (φ : ColorEquivClass G → Bool) :
    (quasiTransitiveOrientationEquivFun G ρ).symm φ = orientByFun G ρ φ := rfl

private lemma exists_transitiveOrientation_adj {V : Type*} {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) {u v : V} (huv : G.Adj u v) :
    ∃ ρ : G.TransitiveOrientation, ρ.toDigraph.Adj u v := by
  classical obtain ⟨ρ⟩ := hG
  by_cases h : ρ.toDigraph.Adj u v
  · exact ⟨ρ, h⟩
  · exact ⟨ρ.reverse, (ρ.isOrientationOf.adj_or_adj_of_adj huv).resolve_left h⟩

/-- In a comparability graph `G` with a transitive orientation `ρ` containing `(u, v)`, an arc
`(a, b)` belongs to `\Gamma_{\overrightarrow{uv}}` iff `s(a, b) ∈ S_{uv}` and
`ρ.toDigraph.Adj a b`. -/
theorem forcedPartialQTOrientation_adj_iff_mem_minClosedEdges {G : SimpleGraph V}
    (ρ : G.TransitiveOrientation) {u v a b : V} (huv : G.Adj u v)
    (hρuv : ρ.toDigraph.Adj u v) :
    (forcedPartialQTOrientation G u v huv).Adj a b ↔
      ∃ hab : G.Adj a b, ⟨s(a, b), hab⟩ ∈ minClosedEdges G ⟨s(u, v), huv⟩ ∧
        ρ.toDigraph.Adj a b := by
  classical
  constructor
  · rintro ⟨hab, hall⟩
    have hρab : ρ.toDigraph.Adj a b :=
      hall (QuasiTransitiveOrientation.ofTransitiveOrientation ρ) hρuv
    refine ⟨hab, ?_, hρab⟩; by_contra hnot
    let φ : ColorEquivClass G → Bool := fun q ↦
      decide (q = Quotient.mk (colorSameSetoid G) ⟨s(u, v), huv⟩)
    let D := orientByFun G ρ φ
    have hDuv : D.toDigraph.Adj u v := by
      refine ⟨huv, ?_⟩
      split_ifs with h'
      · exact hρuv
      · exact (h' (decide_eq_true rfl)).elim
    have hDab : D.toDigraph.Adj a b := hall D hDuv
    have hne : Quotient.mk (colorSameSetoid G) ⟨s(a, b), hab⟩ ≠
        Quotient.mk (colorSameSetoid G) ⟨s(u, v), huv⟩ := fun heq ↦
      hnot (colorSameRel_iff_mem_minClosedEdges.mp (colorSameRel_symm (Quotient.exact heq)))
    have hφab : φ (Quotient.mk (colorSameSetoid G) ⟨s(a, b), hab⟩) = false := decide_eq_false hne
    exact ρ.not_adj_symm hρab (by simpa [D, orientByFun, hφab] using hDab.2)
  · rintro ⟨hab, hmem, hρab⟩; refine ⟨hab, fun D hDuv ↦ ?_⟩
    have hagr_uv : D.toDigraph.AgreesOnEdge ρ.toDigraph s(u, v) :=
      (D.isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf huv).mpr ⟨fun _ ↦ hρuv, fun _ ↦ hDuv⟩
    have hagr_ab : D.toDigraph.AgreesOnEdge ρ.toDigraph s(a, b) :=
      (D.agreesOnEdge_iff_of_sameEdgeClass (QuasiTransitiveOrientation.ofTransitiveOrientation ρ)
        (mem_minClosedEdges_iff_sameEdgeClass.mp hmem)).mp hagr_uv
    exact ((D.isOrientationOf.agreesOnEdge_mk_iff ρ.isOrientationOf hab).mp hagr_ab).mpr hρab

/-- In a comparability graph `G`, the undirected edge set of `\Gamma_{\overrightarrow{uv}}` is
precisely the equivalence class `S_{uv}` of `\mathcal{C}_G`. -/
theorem forcedPartialQTOrientation_edgeSet_eq_minClosedEdges {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) {u v : V} (huv : G.Adj u v) :
    (forcedPartialQTOrientation G u v huv).toSimpleGraphInclusive.edgeSet =
      Subtype.val '' (minClosedEdges G ⟨s(u, v), huv⟩ : Set G.edgeSet) := by
  obtain ⟨ρ, hρuv⟩ := exists_transitiveOrientation_adj hG huv
  ext z; induction z using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨_, h | h⟩
    · obtain ⟨hab, hmem, _⟩ :=
        (forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mp h
      exact ⟨s(a, b), hab, hmem, rfl⟩
    · obtain ⟨hba, hmem, _⟩ :=
        (forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mp h
      exact ⟨s(b, a), hba, hmem, Sym2.eq_swap⟩
  · rintro ⟨e, heG, hmem, heq⟩
    have hab : G.Adj a b := by simpa [heq] using heG
    refine ⟨hab.ne, ?_⟩
    rcases ρ.isOrientationOf.adj_or_adj_of_adj hab with hρab | hρba
    · exact Or.inl ((forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mpr
        ⟨hab, by convert hmem using 1; exact Subtype.ext heq.symm, hρab⟩)
    · exact Or.inr ((forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mpr
        ⟨hab.symm, by convert hmem using 1; exact Subtype.ext (Sym2.eq_swap.trans heq.symm), hρba⟩)

/-- The orientation-forcing edge relation `\mathcal{O}_G`: two edges `e` and `f` of `G` are
related when some orientation choice of `e` and some orientation choice of `f` generate identical
forced partial quasi-transitive orientations in `G`. -/
@[expose] def OrientationSameRel (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∃ (u v x y : V) (huv : G.Adj u v) (hxy : G.Adj x y),
    e = ⟨s(u, v), huv⟩ ∧ f = ⟨s(x, y), hxy⟩ ∧
      forcedPartialQTOrientation G u v huv = forcedPartialQTOrientation G x y hxy
/-- Definitional unfolding of `OrientationSameRel`. -/
lemma orientationSameRel_def (G : SimpleGraph V) (e f : G.edgeSet) :
    OrientationSameRel G e f =
      (∃ (u v x y : V) (huv : G.Adj u v) (hxy : G.Adj x y),
        e = ⟨s(u, v), huv⟩ ∧ f = ⟨s(x, y), hxy⟩ ∧
          forcedPartialQTOrientation G u v huv = forcedPartialQTOrientation G x y hxy) := rfl
/-- Logical characterization of `OrientationSameRel`. -/
@[grind =] theorem orientationSameRel_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    OrientationSameRel G e f ↔
      ∃ (u v x y : V) (huv : G.Adj u v) (hxy : G.Adj x y),
        e = ⟨s(u, v), huv⟩ ∧ f = ⟨s(x, y), hxy⟩ ∧
          forcedPartialQTOrientation G u v huv = forcedPartialQTOrientation G x y hxy := .rfl

/-- Explicit four-case disjunction for `OrientationSameRel` on representatives `u ~ v` and
`x ~ y`. -/
theorem orientationSameRel_mk_iff {G : SimpleGraph V} {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) :
    OrientationSameRel G ⟨s(u, v), huv⟩ ⟨s(x, y), hxy⟩ ↔
      forcedPartialQTOrientation G u v huv = forcedPartialQTOrientation G x y hxy ∨
      forcedPartialQTOrientation G u v huv = forcedPartialQTOrientation G y x hxy.symm ∨
      forcedPartialQTOrientation G v u huv.symm = forcedPartialQTOrientation G x y hxy ∨
      forcedPartialQTOrientation G v u huv.symm = forcedPartialQTOrientation G y x hxy.symm := by
  constructor
  · rintro ⟨u', v', x', y', huv', hxy', he1, he2, heq⟩
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp (congrArg Subtype.val he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl heq, Or.inr (Or.inl heq), Or.inr (Or.inr (Or.inl heq)),
      Or.inr (Or.inr (Or.inr heq))]
  · rintro (h | h | h | h)
    exacts [⟨u, v, x, y, huv, hxy, rfl, rfl, h⟩,
      ⟨u, v, y, x, huv, hxy.symm, rfl, Subtype.ext Sym2.eq_swap, h⟩,
      ⟨v, u, x, y, huv.symm, hxy, Subtype.ext Sym2.eq_swap, rfl, h⟩,
      ⟨v, u, y, x, huv.symm, hxy.symm, Subtype.ext Sym2.eq_swap, Subtype.ext Sym2.eq_swap, h⟩]

/-- On any comparability graph `G`, `\mathcal{O}_G` coincides with `\mathcal{C}_G`. -/
theorem orientationSameRel_iff_colorSameRel {G : SimpleGraph V} (hG : G.IsComparabilityGraph)
    {e f : G.edgeSet} : OrientationSameRel G e f ↔ ColorSameRel G e f := by
  constructor
  · rintro ⟨u, v, x, y, huv, hxy, rfl, rfl, heq⟩
    have hset : (forcedPartialQTOrientation G u v huv).toSimpleGraphInclusive.edgeSet =
        (forcedPartialQTOrientation G x y hxy).toSimpleGraphInclusive.edgeSet := by rw [heq]
    rw [forcedPartialQTOrientation_edgeSet_eq_minClosedEdges hG huv,
      forcedPartialQTOrientation_edgeSet_eq_minClosedEdges hG hxy] at hset
    have hx : s(x, y) ∈ Subtype.val '' (minClosedEdges G ⟨s(x, y), hxy⟩ : Set G.edgeSet) :=
      ⟨⟨s(x, y), hxy⟩, self_mem_minClosedEdges _, rfl⟩
    rw [← hset] at hx; obtain ⟨d, hd, hde⟩ := hx
    exact colorSameRel_iff_mem_minClosedEdges.mpr
      (by convert hd using 1; exact Subtype.ext hde.symm)
  · intro hrel
    rcases e with ⟨ze, hze⟩; induction ze using Sym2.ind with | _ u v =>
    rcases f with ⟨zf, hzf⟩; induction zf using Sym2.ind with | _ x y =>
    obtain ⟨ρ, hρuv⟩ := exists_transitiveOrientation_adj hG hze
    have hmin_eq : minClosedEdges G ⟨s(u, v), hze⟩ = minClosedEdges G ⟨s(x, y), hzf⟩ :=
      (minClosedEdges_eq_iff_mem.mpr (colorSameRel_iff_mem_minClosedEdges.mp hrel)).symm
    rcases ρ.isOrientationOf.adj_or_adj_of_adj hzf with hρxy | hρyx
    · refine ⟨u, v, x, y, hze, hzf, rfl, rfl, ?_⟩
      ext a b; simp only [forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ hze hρuv,
        forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ hzf hρxy, hmin_eq]
    · refine ⟨u, v, y, x, hze, hzf.symm, rfl, Subtype.ext Sym2.eq_swap, ?_⟩
      ext a b
      have hswap : minClosedEdges G ⟨s(u, v), hze⟩ = minClosedEdges G ⟨s(y, x), hzf.symm⟩ := by
        convert hmin_eq using 2; exact Subtype.ext Sym2.eq_swap
      simp only [forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ hze hρuv,
        forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ hzf.symm hρyx, hswap]

/-- For every simple graph `G`, `OrientationSameRel G` is an equivalence relation on `G.edgeSet`. -/
theorem equivalence_orientationSameRel (G : SimpleGraph V) :
    Equivalence (OrientationSameRel G) := by
  by_cases hG : G.IsComparabilityGraph
  · exact ⟨fun e ↦ (orientationSameRel_iff_colorSameRel hG).mpr (colorSameRel_refl G e),
      fun h ↦ (orientationSameRel_iff_colorSameRel hG).mpr
        (colorSameRel_symm ((orientationSameRel_iff_colorSameRel hG).mp h)),
      fun h₁ h₂ ↦ (orientationSameRel_iff_colorSameRel hG).mpr
        (colorSameRel_trans ((orientationSameRel_iff_colorSameRel hG).mp h₁)
          ((orientationSameRel_iff_colorSameRel hG).mp h₂))⟩
  · have hemp : IsEmpty (QuasiTransitiveOrientation G) :=
      not_nonempty_iff.mp fun hqt ↦ hG (ghouilaHouri.mp hqt)
    have hall : ∀ e f : G.edgeSet, OrientationSameRel G e f := fun ⟨ze, hze⟩ ⟨zf, hzf⟩ ↦ by
      induction ze using Sym2.ind with | _ u v =>
      induction zf using Sym2.ind with | _ x y =>
      refine ⟨u, v, x, y, hze, hzf, rfl, rfl, ?_⟩
      ext a b; change (G.Adj a b ∧ _) ↔ (G.Adj a b ∧ _)
      exact and_congr_right fun _ ↦
        ⟨fun _ D _ ↦ (hemp.false D).elim, fun _ D _ ↦ (hemp.false D).elim⟩
    exact ⟨fun e ↦ hall e e, fun _ ↦ hall _ _, fun _ _ ↦ hall _ _⟩

/-- Setoid on `G.edgeSet` induced by `OrientationSameRel G`. -/
@[expose] def orientationSameSetoid (G : SimpleGraph V) : Setoid G.edgeSet :=
  ⟨OrientationSameRel G, equivalence_orientationSameRel G⟩
/-- Relation unfolding for `orientationSameSetoid G`. -/
@[simp] theorem orientationSameSetoid_r (G : SimpleGraph V) (e f : G.edgeSet) :
    (orientationSameSetoid G).r e f ↔ OrientationSameRel G e f := .rfl
/-- Quotient type of `\mathcal{O}_G`-equivalence classes of edges of `G`. -/
@[expose] def OrientationEquivClass (G : SimpleGraph V) : Type _ :=
  Quotient (orientationSameSetoid G)
/-- `Finite` instance for `OrientationEquivClass G` on a finite vertex type. -/
instance instFiniteOrientationEquivClass [Finite V] (G : SimpleGraph V) :
    Finite (OrientationEquivClass G) := by
  cases nonempty_fintype V; classical exact Quotient.finite (orientationSameSetoid G)
/-- `Fintype` instance for `OrientationEquivClass G` on a `Fintype` vertex type. -/
noncomputable instance instFintypeOrientationEquivClass [Fintype V] (G : SimpleGraph V) :
    Fintype (OrientationEquivClass G) := Fintype.ofFinite (OrientationEquivClass G)

/-- On any comparability graph `G`, `\mathcal{O}_G` and `\mathcal{C}_G` induce canonically
bijective equivalence-class quotients. -/
@[expose] def orientationEquivClassEquivColorEquivClass {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) : OrientationEquivClass G ≃ ColorEquivClass G :=
  Quotient.congr (Equiv.refl G.edgeSet) fun _ _ ↦ orientationSameRel_iff_colorSameRel hG
/-- Quotient map evaluation for `orientationEquivClassEquivColorEquivClass`. -/
@[simp] theorem orientationEquivClassEquivColorEquivClass_mk {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) (e : G.edgeSet) :
    orientationEquivClassEquivColorEquivClass hG (Quotient.mk (orientationSameSetoid G) e) =
      Quotient.mk (colorSameSetoid G) e := rfl
/-- On any comparability graph `G`, `OrientationEquivClass G` and `ColorEquivClass G` have equal
cardinality. -/
theorem card_orientationEquivClass_eq_card_colorEquivClass {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) :
    Nat.card (OrientationEquivClass G) = Nat.card (ColorEquivClass G) :=
  Nat.card_congr (orientationEquivClassEquivColorEquivClass hG)

end PartialQTOrientations

/-! ### 2. Subgraph Orientability, Exact Counting, and Equivalence with Colourability -/

section UniquelyOrientable

variable {V : Type*}

private def ArcForcing {V : Type*} (G : SimpleGraph V) (ρ : G.TransitiveOrientation)
    (p q : V × V) : Prop :=
  ρ.toDigraph.Adj p.1 p.2 ∧ ρ.toDigraph.Adj q.1 q.2 ∧
    ((p.1 = q.1 ∧ p.2 ≠ q.2 ∧ ¬ G.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ p.1 ≠ q.1 ∧ ¬ G.Adj p.1 q.1))

private inductive ArcForcingN {V : Type*} (G : SimpleGraph V) (ρ : G.TransitiveOrientation) :
    ℕ → V × V → V × V → Prop
  | zero (p : V × V) : ArcForcingN G ρ 0 p p
  | succ {n : ℕ} {p m q : V × V} :
      ArcForcing G ρ p m → ArcForcingN G ρ n m q → ArcForcingN G ρ (n + 1) p q

private lemma arcForcing_symm {V : Type*} {G : SimpleGraph V} {ρ : G.TransitiveOrientation}
    {p q : V × V} (h : ArcForcing G ρ p q) : ArcForcing G ρ q p :=
  ⟨h.2.1, h.1, h.2.2.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, fun ha ↦ h3 ha.symm⟩)
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, fun ha ↦ h3 ha.symm⟩⟩

private lemma arcForcingN_trans {V : Type*} {G : SimpleGraph V} {ρ : G.TransitiveOrientation} :
    ∀ {n₁ n₂ : ℕ} {p m q : V × V},
      ArcForcingN G ρ n₁ p m → ArcForcingN G ρ n₂ m q → ArcForcingN G ρ (n₁ + n₂) p q
  | 0, _, _, _, _, .zero _, h2 => by simpa using h2
  | n₁ + 1, n₂, p, _, q, .succ hp hm, h2 => by
    simpa [Nat.succ_add] using ArcForcingN.succ hp (arcForcingN_trans hm h2)

private lemma arcForcingN_symm {V : Type*} {G : SimpleGraph V} {ρ : G.TransitiveOrientation} :
    ∀ {n : ℕ} {p q : V × V}, ArcForcingN G ρ n p q → ArcForcingN G ρ n q p
  | 0, _, _, .zero _ => .zero _
  | n + 1, _, _, .succ hp hm => by
    simpa [Nat.add_comm] using arcForcingN_trans (arcForcingN_symm hm)
      (.succ (arcForcing_symm hp) (.zero _))

private lemma arcForcing_sound {V : Type*} {G : SimpleGraph V} {ρ : G.TransitiveOrientation}
    {p q : V × V} (h : ArcForcing G ρ p q) :
    G.SameEdgeClass ⟨s(p.1, p.2), ρ.adj_of_toDigraph_adj h.1⟩
      ⟨s(q.1, q.2), ρ.adj_of_toDigraph_adj h.2.1⟩ := by
  rcases h.2.2 with ⟨h1, _, h3⟩ | ⟨h2, _, h3⟩
  · have hp3 := SimpleGraph.forcingAdj_of_p3 (ρ.adj_of_toDigraph_adj h.1).symm
      (by simpa [h1] using ρ.adj_of_toDigraph_adj h.2.1) h3
    exact (by convert hp3.sameEdgeClass using 1 <;> [exact Subtype.ext Sym2.eq_swap;
      exact Subtype.ext (by simp [h1])])
  · have hp3 := SimpleGraph.forcingAdj_of_p3 (ρ.adj_of_toDigraph_adj h.1)
      (by simpa [h2] using (ρ.adj_of_toDigraph_adj h.2.1).symm) h3
    exact (by convert hp3.sameEdgeClass using 2; exact Subtype.ext (by simp [h2, Sym2.eq_swap]))

private lemma arcForcingN_sound {V : Type*} {G : SimpleGraph V} {ρ : G.TransitiveOrientation} :
    ∀ {n : ℕ} {p q : V × V}, ArcForcingN G ρ n p q → ∀ hp hq,
      G.SameEdgeClass ⟨s(p.1, p.2), hp⟩ ⟨s(q.1, q.2), hq⟩
  | 0, _, _, .zero _, _, _ => G.sameEdgeClass_refl _
  | _ + 1, _, _, .succ h1 h2, _, _ =>
    G.sameEdgeClass_trans (arcForcing_sound h1) (arcForcingN_sound h2 _ _)

private lemma arcForcingN_of_sameEdgeClass {V : Type*} {G : SimpleGraph V}
    (ρ : G.TransitiveOrientation) {e₁ e₂ : G.edgeSet} (h : G.SameEdgeClass e₁ e₂) :
    ∀ {u₁ v₁ u₂ v₂ : V}, e₁.1 = s(u₁, v₁) → e₂.1 = s(u₂, v₂) →
      ρ.toDigraph.Adj u₁ v₁ → ρ.toDigraph.Adj u₂ v₂ → ∃ n, ArcForcingN G ρ n (u₁, v₁) (u₂, v₂) := by
  induction h with
  | rel e f hef =>
    intro u₁ v₁ u₂ v₂ he₁ he₂ ha₁ ha₂
    rcases hef with rfl | ⟨a, b, c, hab, hbc, hac, he, hf⟩
    · rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, .zero _⟩
      · exact (ρ.not_adj_symm ha₁ ha₂).elim
    · rw [he] at he₁; rw [hf] at he₂
      by_cases hac_eq : a = c
      · subst hac_eq
        rcases Sym2.eq_iff.mp (he₁.symm.trans (Sym2.eq_swap.trans he₂)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, .zero _⟩
        · exact (ρ.not_adj_symm ha₁ ha₂).elim
      · refine ⟨1, .succ ?_ (.zero _)⟩
        rcases Sym2.eq_iff.mp he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hac (ρ.adj_of_toDigraph_adj (ρ.trans ha₁ ha₂))).elim
        · exact ⟨ha₁, ha₂, Or.inr ⟨rfl, hac_eq, hac⟩⟩
        · exact ⟨ha₁, ha₂, Or.inl ⟨rfl, hac_eq, hac⟩⟩
        · exact (hac (ρ.adj_of_toDigraph_adj (ρ.trans ha₂ ha₁)).symm).elim
  | refl e =>
    intro u₁ v₁ u₂ v₂ he₁ he₂ ha₁ ha₂
    rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, .zero _⟩
    · exact (ρ.not_adj_symm ha₁ ha₂).elim
  | symm _ _ _ ih =>
    intro u₁ v₁ u₂ v₂ he₁ he₂ ha₁ ha₂
    obtain ⟨n, hn⟩ := ih he₂ he₁ ha₂ ha₁; exact ⟨n, arcForcingN_symm hn⟩
  | @trans _ e _ _ _ ih₁ ih₂ =>
    intro u₁ v₁ u₂ v₂ he₁ he₂ ha₁ ha₂
    rcases e with ⟨ze, hze⟩; induction ze using Sym2.ind with | _ x y =>
    rcases ρ.isOrientationOf.adj_or_adj_of_adj hze with hρxy | hρyx
    · obtain ⟨n₁, hn₁⟩ := ih₁ he₁ rfl ha₁ hρxy
      obtain ⟨n₂, hn₂⟩ := ih₂ rfl he₂ hρxy ha₂
      exact ⟨n₁ + n₂, arcForcingN_trans hn₁ hn₂⟩
    · obtain ⟨n₁, hn₁⟩ := ih₁ he₁ Sym2.eq_swap ha₁ hρyx
      obtain ⟨n₂, hn₂⟩ := ih₂ Sym2.eq_swap he₂ hρyx ha₂
      exact ⟨n₁ + n₂, arcForcingN_trans hn₁ hn₂⟩

private lemma arcForcingN_triangle_aux {V : Type*} {G : SimpleGraph V}
    {ρ : G.TransitiveOrientation} :
    ∀ n : ℕ, ∀ u u' v' v : V,
      ArcForcingN G ρ n (u, u') (v', v) →
      ρ.toDigraph.Adj u v → ρ.toDigraph.Adj u' v → ρ.toDigraph.Adj v' v →
      ∃ m, ArcForcingN G ρ m (u, u') (u, v)
  | 0, _, _, _, _, h0, _, hu'v, _ => by cases h0; exact (ρ.not_adj_symm hu'v hu'v).elim
  | n + 1, u, u', v', v, .succ (m := ⟨x, y⟩) hstep hrest, huv, hu'v, hv'v => by
    rcases hstep with ⟨hx, hxy, ⟨rfl, hne, hnu'y⟩ | ⟨rfl, hne, hnux⟩⟩
    · have hstep' : ArcForcing G ρ (u, u') (u, y) := ⟨hx, hxy, Or.inl ⟨rfl, hne, hnu'y⟩⟩
      by_cases hyv : y = v
      · subst hyv; exact ⟨1, .succ hstep' (.zero _)⟩
      · by_cases hadj : G.Adj y v
        · rcases ρ.isOrientationOf.adj_or_adj_of_adj hadj with hy_v | hv_y
          · obtain ⟨k, hk⟩ := arcForcingN_triangle_aux n u y v' v hrest huv hy_v hv'v
            exact ⟨k + 1, .succ hstep' hk⟩
          · exact (hnu'y (ρ.adj_of_toDigraph_adj (ρ.trans hu'v hv_y))).elim
        · have h2 : ArcForcing G ρ (u, y) (u, v) := ⟨hxy, huv, Or.inl ⟨rfl, hyv, hadj⟩⟩
          exact ⟨2, .succ hstep' (.succ h2 (.zero _))⟩
    · have hstep' : ArcForcing G ρ (u, u') (x, u') := ⟨hx, hxy, Or.inr ⟨rfl, hne, hnux⟩⟩
      have hxv : ρ.toDigraph.Adj x v := ρ.trans hxy hu'v
      obtain ⟨k, hk⟩ := arcForcingN_triangle_aux n x u' v' v hrest hxv hu'v hv'v
      have h2 : ArcForcing G ρ (x, v) (u, v) :=
        ⟨hxv, huv, Or.inr ⟨rfl, hne.symm, fun ha ↦ hnux ha.symm⟩⟩
      exact ⟨(k + 1) + 1, .succ hstep' (arcForcingN_trans hk (.succ h2 (.zero _)))⟩

/-- **Poset triangle-closure lemma for `\mathcal{C}_G`**: if `ρ` is a transitive orientation of
`G` containing consecutive arcs `(a, b)` and `(b, c)` whose undirected edges lie in the same
`\mathcal{C}_G`-equivalence class, then `(a, c)` also lies in that same class. -/
theorem sameEdgeClass_trans_of_transitiveOrientation {G : SimpleGraph V}
    (ρ : G.TransitiveOrientation) {a b c : V}
    (hab : ρ.toDigraph.Adj a b) (hbc : ρ.toDigraph.Adj b c)
    (hsame : G.SameEdgeClass ⟨s(a, b), ρ.adj_of_toDigraph_adj hab⟩
      ⟨s(b, c), ρ.adj_of_toDigraph_adj hbc⟩) :
    G.SameEdgeClass ⟨s(a, b), ρ.adj_of_toDigraph_adj hab⟩
      ⟨s(a, c), ρ.adj_of_toDigraph_adj (ρ.trans hab hbc)⟩ := by
  obtain ⟨n, hn⟩ := arcForcingN_of_sameEdgeClass ρ hsame rfl rfl hab hbc
  obtain ⟨m, hm⟩ := arcForcingN_triangle_aux n a b b c hn (ρ.trans hab hbc) hbc hbc
  exact arcForcingN_sound hm _ _

/-- In a comparability graph `G`, `forcedPartialQTOrientation G u v huv` is a quasi-transitive
orientation of its own underlying simple graph
`(forcedPartialQTOrientation G u v huv).toSimpleGraphInclusive` (whose edge set is `S_{uv}`). -/
theorem isQuasiTransitiveOrientationOf_forcedPartialQTOrientation {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) {u v : V} (huv : G.Adj u v) :
    IsQuasiTransitiveOrientationOf (forcedPartialQTOrientation G u v huv)
      (forcedPartialQTOrientation G u v huv).toSimpleGraphInclusive := by
  obtain ⟨ρ, hρuv⟩ := exists_transitiveOrientation_adj hG huv
  let D := forcedPartialQTOrientation G u v huv
  have horient : D.IsOrientationOf D.toSimpleGraphInclusive := by
    refine ⟨fun a b h1 h2 ↦ ?_, rfl⟩
    have hρ1 := ((forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mp h1).2.2
    have hρ2 := ((forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mp h2).2.2
    exact ρ.not_adj_symm hρ1 hρ2
  refine ⟨horient, fun x y z hxy hyz ↦ ?_⟩
  obtain ⟨hxyG, hxyS, hρxy⟩ :=
    (forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mp hxy
  obtain ⟨hyzG, hyzS, hρyz⟩ :=
    (forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mp hyz
  have hsame : G.SameEdgeClass ⟨s(x, y), hxyG⟩ ⟨s(y, z), hyzG⟩ :=
    G.sameEdgeClass_trans
      (G.sameEdgeClass_symm (mem_minClosedEdges_iff_sameEdgeClass.mp hxyS))
      (mem_minClosedEdges_iff_sameEdgeClass.mp hyzS)
  have hxzS : ⟨s(x, z), ρ.adj_of_toDigraph_adj (ρ.trans hρxy hρyz)⟩ ∈
      minClosedEdges G ⟨s(u, v), huv⟩ :=
    mem_minClosedEdges_iff_sameEdgeClass.mpr
      (G.sameEdgeClass_trans (mem_minClosedEdges_iff_sameEdgeClass.mp hxyS)
        (sameEdgeClass_trans_of_transitiveOrientation ρ hρxy hρyz hsame))
  have hDxz : D.Adj x z :=
    (forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ huv hρuv).mpr
      ⟨ρ.adj_of_toDigraph_adj (ρ.trans hρxy hρyz), hxzS, ρ.trans hρxy hρyz⟩
  exact horient.adj_of_adj hDxz

/-- For every comparability graph `G` and every equivalence class `S_e` of `\mathcal{C}_G`, the
edge-induced subgraph `G[S_e]` (`edgeSubgraph G (minClosedEdges G e)`) is uniquely
quasi-transitively orientable. -/
theorem isUniquelyQTOrientable_edgeSubgraph_minClosedEdges {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) (e : G.edgeSet) :
    IsUniquelyQTOrientable (edgeSubgraph G (minClosedEdges G e)) := by
  obtain ⟨ρ⟩ := hG
  let S := minClosedEdges G e; let H := edgeSubgraph G S
  let D : Digraph (edgeVertices G S) := ⟨fun x y ↦ H.Adj x y ∧ ρ.toDigraph.Adj x.1 y.1⟩
  have hD_qt : IsQuasiTransitiveOrientationOf D H := by
    refine ⟨⟨fun x y ⟨_, h1⟩ ⟨_, h2⟩ ↦ ρ.not_adj_symm h1 h2, ?_⟩, ?_⟩
    · ext x y; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim And.left fun h' ↦ h'.1.symm, fun hxy ↦ ⟨hxy.ne, ?_⟩⟩
      rcases ρ.isOrientationOf.adj_or_adj_of_adj hxy.1 with h | h
      exacts [Or.inl ⟨hxy, h⟩, Or.inr ⟨hxy.symm, h⟩]
    · intro x y z ⟨⟨hxy, hSxy⟩, hρxy⟩ ⟨⟨hyz, hSyz⟩, hρyz⟩
      have hsame_xy_yz : G.SameEdgeClass ⟨s(x.1, y.1), hxy⟩ ⟨s(y.1, z.1), hyz⟩ :=
        G.sameEdgeClass_trans (G.sameEdgeClass_symm (mem_minClosedEdges_iff_sameEdgeClass.mp hSxy))
          (mem_minClosedEdges_iff_sameEdgeClass.mp hSyz)
      have hSxz : ⟨s(x.1, z.1), ρ.adj_of_toDigraph_adj (ρ.trans hρxy hρyz)⟩ ∈ S :=
        mem_minClosedEdges_iff_sameEdgeClass.mpr (G.sameEdgeClass_trans
          (mem_minClosedEdges_iff_sameEdgeClass.mp hSxy)
          (sameEdgeClass_trans_of_transitiveOrientation ρ hρxy hρyz hsame_xy_yz))
      exact ⟨ρ.adj_of_toDigraph_adj (ρ.trans hρxy hρyz), hSxz⟩
  let proj : H.edgeSet → G.edgeSet := fun d ↦
    ⟨d.1.map Subtype.val, by rcases d with ⟨z, hz⟩; induction z using Sym2.ind; exact hz.1⟩
  have hproj_mem : ∀ d : H.edgeSet, proj d ∈ S := fun d ↦ by
    rcases d with ⟨z, hz⟩; induction z using Sym2.ind; exact hz.2
  have hproj_inj : Injective proj := fun d₁ d₂ h ↦ by
    rcases d₁ with ⟨z₁, _⟩; rcases d₂ with ⟨z₂, _⟩
    induction z₁ using Sym2.ind with | _ x₁ y₁ =>
    induction z₂ using Sym2.ind with | _ x₂ y₂ =>
    have hval := congrArg Subtype.val h; change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at hval
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x₁ = x₂ := Subtype.ext h1; have hy : y₁ = y₂ := Subtype.ext h2
      subst hx hy; rfl
    · have hx : x₁ = y₂ := Subtype.ext h1; have hy : y₁ = x₂ := Subtype.ext h2
      subst hx hy; exact Subtype.ext Sym2.eq_swap
  let e' : H.edgeSet :=
    ⟨e.1.attachWith (fun v hv ↦ ⟨e, self_mem_minClosedEdges e, hv⟩),
      by rcases e with ⟨z, hz⟩; induction z using Sym2.ind; exact ⟨hz, self_mem_minClosedEdges _⟩⟩
  have he' : proj e' = e := by
    rcases e with ⟨z, _⟩; induction z using Sym2.ind; rfl
  let S₀ : Set G.edgeSet := {d | ∃ d' : H.edgeSet, proj d' = d ∧ H.SameEdgeClass e' d'}
  have hS₀ : S₀ ∈ closedEdgeFamily G e := by
    refine ⟨⟨e', he', H.sameEdgeClass_refl e'⟩, fun d hd s ⟨s', hs'_eq, hs'_same⟩ hp3 ↦ ?_⟩
    have hs_mem : s ∈ S := hs'_eq ▸ hproj_mem s'
    have hd_mem : d ∈ S := by
      by_contra hnot; exact (minClosedEdges_mem_closedEdgeFamily G e).2 d hnot s hs_mem hp3
    obtain ⟨x, y, z, hxz, hnadj, hxy, hyz, rfl, hs_eq⟩ := hp3
    have hyz_mem : ⟨s(y, z), hyz⟩ ∈ S := hs_eq ▸ hs_mem
    let x' : edgeVertices G S := ⟨x, mem_edgeVertices_left hd_mem⟩
    let y' : edgeVertices G S := ⟨y, mem_edgeVertices_right hd_mem⟩
    let z' : edgeVertices G S := ⟨z, mem_edgeVertices_right hyz_mem⟩
    let d' : H.edgeSet := ⟨s(x', y'), ⟨hxy, hd_mem⟩⟩
    let t' : H.edgeSet := ⟨s(y', z'), ⟨hyz, hyz_mem⟩⟩
    have ht' : t' = s' := hproj_inj (by rw [hs'_eq, hs_eq]; rfl)
    have hfp3 : H.ForcingAdj d' t' :=
      SimpleGraph.forcingAdj_of_p3 (⟨hxy, hd_mem⟩ : H.Adj x' y')
        (⟨hyz, hyz_mem⟩ : H.Adj y' z') fun ⟨hxz', _⟩ ↦ hnadj hxz'
    exact hd ⟨d', rfl,
      H.sameEdgeClass_trans hs'_same (ht' ▸ H.sameEdgeClass_symm hfp3.sameEdgeClass)⟩
  have hsub : S ⊆ S₀ := minClosedEdges_subset hS₀
  have hall : ∀ d₁ d₂ : H.edgeSet, H.SameEdgeClass d₁ d₂ := fun d₁ d₂ ↦ by
    have hto : ∀ d : H.edgeSet, H.SameEdgeClass e' d := fun d ↦ by
      obtain ⟨d', hd', hd'_same⟩ := hsub (hproj_mem d)
      exact hproj_inj hd' ▸ hd'_same
    exact H.sameEdgeClass_trans (H.sameEdgeClass_symm (hto d₁)) (hto d₂)
  have hHne : H ≠ ⊥ := fun hbot ↦ by
    rcases e' with ⟨ze, hze⟩; induction ze using Sym2.ind; rw [hbot] at hze; exact hze
  exact QuasiTransitiveOrientation.card_eq_two_of_forall_sameEdgeClass hall hHne
    ((QuasiTransitiveOrientation.equivSubtype H).symm ⟨D, hD_qt⟩)

/-- For every comparability graph `G` and every equivalence class `S_e` of `\mathcal{O}_G`, the
edge-induced subgraph `G[S_e]` is uniquely quasi-transitively orientable. -/
theorem isUniquelyQTOrientable_edgeSubgraph_orientationClass {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) (e : G.edgeSet) :
    IsUniquelyQTOrientable (edgeSubgraph G {f | OrientationSameRel G e f}) := by
  have hset : {f | OrientationSameRel G e f} = minClosedEdges G e := by
    ext f; simp [orientationSameRel_iff_colorSameRel hG, colorSameRel_iff_mem_minClosedEdges]
  rw [hset]; exact isUniquelyQTOrientable_edgeSubgraph_minClosedEdges hG e

/-- For every integer `k ≥ 1`, there exists a connected threshold split comparability graph `G`
having exactly `k` equivalence classes under `\mathcal{O}_G`. -/
theorem exists_graph_card_orientationEquivClass_eq :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected ∧ G.IsThresholdGraph ∧ G.IsSplit ∧ G.IsComparabilityGraph ∧
          Nat.card (OrientationEquivClass G) = k := by
  intro k hk
  obtain ⟨n, G, hconn, hthr, hspl, hcomp, hk'⟩ := exists_graph_card_colorEquivClass_eq k hk
  exact ⟨n, G, hconn, hthr, hspl, hcomp,
    (card_orientationEquivClass_eq_card_colorEquivClass hcomp).trans hk'⟩

/-- Counting theorem for quasi-transitive orientations: if `G` is a comparability graph with `k`
equivalence classes under `\mathcal{C}_G`, then `G` admits exactly `2 ^ k` quasi-transitive
orientations. -/
theorem card_quasiTransitiveOrientation_eq_two_pow {G : SimpleGraph V}
    [Finite (ColorEquivClass G)] (hG : G.IsComparabilityGraph) {k : ℕ}
    (hk : Nat.card (ColorEquivClass G) = k) :
    Nat.card (QuasiTransitiveOrientation G) = 2 ^ k := by
  obtain ⟨ρ⟩ := hG
  rw [Nat.card_congr (quasiTransitiveOrientationEquivFun G ρ), Nat.card_fun, hk,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Counting quasi-transitive orientations of a comparability graph `G` in terms of
`\mathcal{O}_G`-equivalence classes. -/
theorem card_quasiTransitiveOrientation_eq_two_pow_orientationEquivClass {G : SimpleGraph V}
    [Finite (OrientationEquivClass G)] (hG : G.IsComparabilityGraph) {k : ℕ}
    (hk : Nat.card (OrientationEquivClass G) = k) :
    Nat.card (QuasiTransitiveOrientation G) = 2 ^ k := by
  have : Finite (ColorEquivClass G) :=
    Finite.of_equiv (OrientationEquivClass G) (orientationEquivClassEquivColorEquivClass hG)
  exact card_quasiTransitiveOrientation_eq_two_pow hG
    ((card_orientationEquivClass_eq_card_colorEquivClass hG).symm.trans hk)

/-- A comparability graph `G` is uniquely quasi-transitively orientable if and only if
`\mathcal{C}_G` has exactly one equivalence class. -/
theorem isUniquelyQTOrientable_iff_card_colorEquivClass_eq_one {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) :
    IsUniquelyQTOrientable G ↔ Nat.card (ColorEquivClass G) = 1 := by
  obtain ⟨ρ⟩ := hG
  rw [isUniquelyQTOrientable_iff, Nat.card_congr (quasiTransitiveOrientationEquivFun G ρ)]
  constructor
  · intro hcard; classical
    have : Finite (ColorEquivClass G → Bool) := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (ColorEquivClass G → Bool) := Fintype.ofFinite _
    have hne : Nonempty (ColorEquivClass G) := by
      by_contra hemp; rw [not_nonempty_iff] at hemp
      have h1 : Nat.card (ColorEquivClass G → Bool) = 1 := Nat.card_unique; omega
    have hsub : Subsingleton (ColorEquivClass G) := by
      by_contra hnss; obtain ⟨q₁, q₂, hne12⟩ := not_subsingleton_iff_nontrivial.mp hnss
      let f : Bool × Bool → (ColorEquivClass G → Bool) :=
        fun ⟨b₁, b₂⟩ q ↦ if q = q₁ then b₁ else b₂
      have hinj : Injective f := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab ↦ by
        have h1 : a₁ = b₁ := by simpa [f] using congrFun hab q₁
        have h2 : a₂ = b₂ := by simpa [f, hne12.symm] using congrFun hab q₂
        exact Prod.ext h1 h2
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card] at hle; omega
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
  · intro hcard1
    obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.mp hcard1
    let g : (ColorEquivClass G → Bool) ≃ Bool :=
      ⟨fun φ ↦ φ hne.some, fun b _ ↦ b, fun φ ↦ funext fun q ↦ by rw [hsub.elim q hne.some],
        fun _ ↦ rfl⟩
    exact (Nat.card_congr g).trans (by simp [Nat.card_eq_fintype_card])

/-- Verified source discrepancy on the literal statements of Corollary 4.5 and Theorem 4.6
(`QT2EC_Publication_ArXiV_May_18,_2021.tex`, lines 1417–1419 and 1433–1435): without the non-empty
edge-set hypothesis `G ≠ ⊥`, the edgeless graph `⊥ : SimpleGraph (Fin 2)` is a comparability graph
that is not properly quasi-transitively `2`-edge-colourable (and admits only trivial
quasi-transitive `2`-edge-colourings), yet has `Nat.card (QuasiTransitiveOrientation ⊥) = 1 ≠ 2`
and hence is not uniquely quasi-transitively orientable. -/
theorem exists_counterexample_literal_uniquelyQTOrientable_bot :
    ∃ (G : SimpleGraph (Fin 2)),
      G.IsComparabilityGraph ∧
      ¬ IsProperlyQTColorable G ∧
      (∀ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c → IsTrivialColoring G c) ∧
      ¬ IsUniquelyQTOrientable G := by
  refine ⟨⊥, ⟨default⟩, not_isProperlyQTColorable_bot, ?_, ?_⟩
  · intro _ _ ⟨z, hz⟩; induction z using Sym2.ind; exact False.elim hz
  · rw [isUniquelyQTOrientable_iff, Nat.card_unique]; decide

/-- A non-edgeless comparability graph `G` is uniquely quasi-transitively orientable if and only if
it is not properly quasi-transitively `2`-edge-colourable. -/
theorem isUniquelyQTOrientable_iff_not_isProperlyQTColorable {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) (hGne : G ≠ ⊥) :
    IsUniquelyQTOrientable G ↔ ¬ IsProperlyQTColorable G := by
  rw [isUniquelyQTOrientable_iff_card_colorEquivClass_eq_one hG,
    isProperlyQTColorable_iff_nontrivial_colorEquivClass, not_nontrivial_iff_subsingleton]
  have hne : Nonempty (ColorEquivClass G) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hGne (by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      exact fun huv ↦ hemp.false (Quotient.mk (colorSameSetoid G) ⟨s(u, v), huv⟩))
  exact ⟨fun h1 ↦ (Nat.card_eq_one_iff_unique.mp h1).1,
    fun hss ↦ Nat.card_eq_one_iff_unique.mpr ⟨hss, hne⟩⟩

/-- A non-edgeless comparability graph `G` is uniquely quasi-transitively orientable if and only if
every quasi-transitive `2`-edge-colouring of `G` is trivial (monochromatic). -/
theorem isUniquelyQTOrientable_iff_forall_isTrivialColoring {G : SimpleGraph V}
    (hG : G.IsComparabilityGraph) (hGne : G ≠ ⊥) :
    IsUniquelyQTOrientable G ↔
      ∀ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c → IsTrivialColoring G c := by
  rw [isUniquelyQTOrientable_iff_not_isProperlyQTColorable hG hGne, isProperlyQTColorable_iff]
  push Not; exact .rfl

end UniquelyOrientable

/-! ### 3. Concrete Six-Vertex Witness -/

section QTExampleWitness

/-- Directed adjacency table for the six-vertex comparability witness orientation on `Fin 6`. -/
@[expose] def figQTExampleOrientAdj (a b : Fin 6) : Bool :=
  (a == 0 && (b == 1 || b == 3 || b == 4 || b == 5)) ||
  (a == 2 && (b == 1 || b == 3 || b == 4)) ||
  (a == 4 && (b == 1 || b == 3)) ||
  (a == 5 && (b == 1 || b == 3 || b == 4))

/-- The oriented six-vertex graph `Q` on `Fin 6` witnessing four edge equivalence classes. -/
@[expose] def figQTExampleOrientDigraph : Digraph (Fin 6) where
  Adj a b := figQTExampleOrientAdj a b = true

/-- The underlying six-vertex simple comparability graph `G` of `figQTExampleOrientDigraph`. -/
@[expose] def figQTExampleGraph : SimpleGraph (Fin 6) :=
  figQTExampleOrientDigraph.toSimpleGraphInclusive

/-- Decidability of adjacency in `figQTExampleOrientDigraph`. -/
instance instDecidableRelFigQTExampleOrientDigraphAdj :
    DecidableRel figQTExampleOrientDigraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (figQTExampleOrientAdj a b = true))

/-- Decidability of adjacency in `figQTExampleGraph`. -/
instance instDecidableRelFigQTExampleGraphAdj : DecidableRel figQTExampleGraph.Adj := fun a b ↦
  decidable_of_iff
    (a ≠ b ∧ (figQTExampleOrientAdj a b = true ∨ figQTExampleOrientAdj b a = true)) .rfl

/-- `figQTExampleGraph` coincides with the twelve-edge six-vertex graph `figQT2ECLeftGraph`. -/
theorem figQTExampleGraph_eq_figQT2ECLeftGraph : figQTExampleGraph = figQT2ECLeftGraph := by
  ext a b; fin_cases a <;> fin_cases b <;> decide

/-- `figQTExampleOrientDigraph` is a transitive orientation of `figQTExampleGraph`. -/
theorem figQTExampleOrientDigraph_isTransitiveOrientationOf :
    figQTExampleOrientDigraph.IsTransitiveOrientationOf figQTExampleGraph := by
  refine ⟨⟨fun a b h1 h2 ↦ by revert h1 h2; fin_cases a <;> fin_cases b <;> decide, rfl⟩,
    fun x y z hxy hyz ↦ by revert hxy hyz; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide⟩

/-- Bundled quasi-transitive orientation `Q` of `figQTExampleGraph`. -/
@[expose] def figQTExampleOrient : QuasiTransitiveOrientation figQTExampleGraph :=
  QuasiTransitiveOrientation.ofTransitiveOrientation
    ⟨figQTExampleOrientDigraph, figQTExampleOrientDigraph_isTransitiveOrientationOf.1,
      figQTExampleOrientDigraph_isTransitiveOrientationOf.2⟩

/-- `figQTExampleGraph` is a comparability graph. -/
theorem isComparabilityGraph_figQTExampleGraph : figQTExampleGraph.IsComparabilityGraph :=
  ⟨⟨figQTExampleOrientDigraph, figQTExampleOrientDigraph_isTransitiveOrientationOf.1,
    figQTExampleOrientDigraph_isTransitiveOrientationOf.2⟩⟩

private def figClassIdSym2 : Fin 6 → Fin 6 → Fin 4
  | 0, 5 | 5, 0 => 3
  | 0, 4 | 4, 0 | 2, 4 | 4, 2 | 4, 5 | 5, 4 => 1
  | 1, 4 | 4, 1 | 3, 4 | 4, 3 => 2
  | _, _ => 0

private lemma figClassIdSym2_symm (a b : Fin 6) : figClassIdSym2 a b = figClassIdSym2 b a := by
  fin_cases a <;> fin_cases b <;> rfl

private def figCid (e : figQTExampleGraph.edgeSet) : Fin 4 :=
  Sym2.lift ⟨figClassIdSym2, figClassIdSym2_symm⟩ e.1

private lemma figCid_qt (i : Fin 4) :
    IsQuasiTransitiveColoring figQTExampleGraph (fun e ↦ decide (figCid e = i)) := by
  intro x y z hxy hyz hne
  fin_cases i <;> revert hxy hyz hne <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private def figAnchor : Fin 4 → figQTExampleGraph.edgeSet
  | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 4), by decide⟩
  | 2 => ⟨s(1, 4), by decide⟩ | 3 => ⟨s(0, 5), by decide⟩

private lemma colorSameRel_figAnchor (e : figQTExampleGraph.edgeSet) :
    ColorSameRel figQTExampleGraph e (figAnchor (figCid e)) := by
  have p3 : ∀ (x y z : Fin 6), figQTExampleGraph.Adj x y → figQTExampleGraph.Adj y z →
      ¬ figQTExampleGraph.Adj x z → ∀ e₁ e₂ : figQTExampleGraph.edgeSet,
      e₁.1 = s(x, y) → e₂.1 = s(y, z) → figQTExampleGraph.SameEdgeClass e₁ e₂ := by
    intro x y z hxy hyz hnxz e₁ e₂ he₁ he₂
    have hfp3 := (SimpleGraph.forcingAdj_of_p3 hxy hyz hnxz).sameEdgeClass
    exact (Subtype.ext he₁ : e₁ = ⟨s(x, y), hxy⟩).symm ▸
      (Subtype.ext he₂ : e₂ = ⟨s(y, z), hyz⟩).symm ▸ hfp3
  have h01_03 : figQTExampleGraph.SameEdgeClass ⟨s(0, 1), by decide⟩ ⟨s(0, 3), by decide⟩ :=
    p3 1 0 3 (by decide) (by decide) (by decide)
      ⟨s(0, 1), by decide⟩ ⟨s(0, 3), by decide⟩ Sym2.eq_swap rfl
  have h01_21 : figQTExampleGraph.SameEdgeClass ⟨s(0, 1), by decide⟩ ⟨s(2, 1), by decide⟩ :=
    p3 0 1 2 (by decide) (by decide) (by decide)
      ⟨s(0, 1), by decide⟩ ⟨s(2, 1), by decide⟩ rfl Sym2.eq_swap
  have h01_51 : figQTExampleGraph.SameEdgeClass ⟨s(0, 1), by decide⟩ ⟨s(5, 1), by decide⟩ :=
    figQTExampleGraph.sameEdgeClass_trans h01_21 (p3 2 1 5 (by decide) (by decide) (by decide)
      ⟨s(2, 1), by decide⟩ ⟨s(5, 1), by decide⟩ rfl Sym2.eq_swap)
  have h01_23 : figQTExampleGraph.SameEdgeClass ⟨s(0, 1), by decide⟩ ⟨s(2, 3), by decide⟩ :=
    figQTExampleGraph.sameEdgeClass_trans h01_03 (p3 0 3 2 (by decide) (by decide) (by decide)
      ⟨s(0, 3), by decide⟩ ⟨s(2, 3), by decide⟩ rfl Sym2.eq_swap)
  have h01_53 : figQTExampleGraph.SameEdgeClass ⟨s(0, 1), by decide⟩ ⟨s(5, 3), by decide⟩ :=
    figQTExampleGraph.sameEdgeClass_trans h01_23 (p3 2 3 5 (by decide) (by decide) (by decide)
      ⟨s(2, 3), by decide⟩ ⟨s(5, 3), by decide⟩ rfl Sym2.eq_swap)
  have h04_24 : figQTExampleGraph.SameEdgeClass ⟨s(0, 4), by decide⟩ ⟨s(2, 4), by decide⟩ :=
    p3 0 4 2 (by decide) (by decide) (by decide)
      ⟨s(0, 4), by decide⟩ ⟨s(2, 4), by decide⟩ rfl Sym2.eq_swap
  have h04_45 : figQTExampleGraph.SameEdgeClass ⟨s(0, 4), by decide⟩ ⟨s(4, 5), by decide⟩ :=
    figQTExampleGraph.sameEdgeClass_trans h04_24 (p3 2 4 5 (by decide) (by decide) (by decide)
      ⟨s(2, 4), by decide⟩ ⟨s(4, 5), by decide⟩ rfl rfl)
  have h14_34 : figQTExampleGraph.SameEdgeClass ⟨s(1, 4), by decide⟩ ⟨s(3, 4), by decide⟩ :=
    p3 1 4 3 (by decide) (by decide) (by decide)
      ⟨s(1, 4), by decide⟩ ⟨s(3, 4), by decide⟩ rfl Sym2.eq_swap
  have refl_of : ∀ {x y : Fin 6} {hxy : figQTExampleGraph.Adj x y}
      {e₀ : figQTExampleGraph.edgeSet}, e₀.1 = s(x, y) →
      figQTExampleGraph.SameEdgeClass ⟨s(x, y), hxy⟩ e₀ := fun {x y hxy e₀} he₀ ↦
    (Subtype.ext he₀ : e₀ = ⟨s(x, y), hxy⟩) ▸ figQTExampleGraph.sameEdgeClass_refl _
  have symm_of : ∀ {x y : Fin 6} {hxy : figQTExampleGraph.Adj x y}
      {e₁ e₂ : figQTExampleGraph.edgeSet}, figQTExampleGraph.SameEdgeClass e₁ e₂ →
      e₂.1 = s(x, y) → figQTExampleGraph.SameEdgeClass ⟨s(x, y), hxy⟩ e₁ :=
    fun {x y hxy e₁ e₂} h he₂ ↦
      figQTExampleGraph.sameEdgeClass_symm ((Subtype.ext he₂ : e₂ = ⟨s(x, y), hxy⟩) ▸ h)
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
  have hab : figQTExampleGraph.Adj a b := hz
  rw [colorSameRel_iff_sameEdgeClass]
  fin_cases a <;> fin_cases b <;> revert hab <;> first
    | (intro hab; contradiction)
    | (intro _; dsimp only [figCid, figClassIdSym2, figAnchor]
       first
         | exact refl_of rfl | exact refl_of Sym2.eq_swap
         | exact symm_of h01_03 rfl | exact symm_of h01_03 Sym2.eq_swap
         | exact symm_of h01_21 rfl | exact symm_of h01_21 Sym2.eq_swap
         | exact symm_of h01_51 rfl | exact symm_of h01_51 Sym2.eq_swap
         | exact symm_of h01_23 rfl | exact symm_of h01_23 Sym2.eq_swap
         | exact symm_of h01_53 rfl | exact symm_of h01_53 Sym2.eq_swap
         | exact symm_of h04_24 rfl | exact symm_of h04_24 Sym2.eq_swap
         | exact symm_of h04_45 rfl | exact symm_of h04_45 Sym2.eq_swap
         | exact symm_of h14_34 rfl | exact symm_of h14_34 Sym2.eq_swap)

/-- `figQTExampleGraph` has exactly `4` equivalence classes under `\mathcal{C}_G`. -/
theorem card_colorEquivClass_figQTExampleGraph :
    Nat.card (ColorEquivClass figQTExampleGraph) = 4 := by
  let heqv : ColorEquivClass figQTExampleGraph ≃ Fin 4 :=
    { toFun := Quotient.lift figCid fun d _ hrel ↦ by
        by_contra hne
        have hval := hrel _ (figCid_qt (figCid d))
        rw [decide_eq_true rfl] at hval; exact hne (of_decide_eq_true hval.symm).symm
      invFun := fun i ↦ Quotient.mk (colorSameSetoid figQTExampleGraph) (figAnchor i)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h e =>
        exact Quotient.sound (colorSameRel_symm (colorSameRel_figAnchor e))
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  exact (Nat.card_congr heqv).trans (Nat.card_fin 4)

/-- `figQTExampleGraph` has `4` equivalence classes under `\mathcal{O}_G` and `16`
quasi-transitive orientations. -/
theorem card_orientationEquivClass_figQTExampleGraph :
    Nat.card (OrientationEquivClass figQTExampleGraph) = 4 ∧
      Nat.card (QuasiTransitiveOrientation figQTExampleGraph) = 16 :=
  ⟨(card_orientationEquivClass_eq_card_colorEquivClass isComparabilityGraph_figQTExampleGraph).trans
      card_colorEquivClass_figQTExampleGraph,
    (card_quasiTransitiveOrientation_eq_two_pow isComparabilityGraph_figQTExampleGraph
      card_colorEquivClass_figQTExampleGraph).trans (by norm_num)⟩

/-- On the six-vertex witness `figQTExampleGraph`, the forced partial quasi-transitive
orientation generated by `(0, 1)` consists precisely of the `6` arcs
`(0,1), (0,3), (2,1), (2,3), (5,1), (5,3)`. -/
theorem forcedPartialQTOrientation_figQTExampleGraph_v1v2_adj (a b : Fin 6) :
    (forcedPartialQTOrientation figQTExampleGraph 0 1 (by decide)).Adj a b ↔
      (a = 0 ∨ a = 2 ∨ a = 5) ∧ (b = 1 ∨ b = 3) := by
  let ρ : figQTExampleGraph.TransitiveOrientation :=
    ⟨figQTExampleOrientDigraph, figQTExampleOrientDigraph_isTransitiveOrientationOf.1,
      figQTExampleOrientDigraph_isTransitiveOrientationOf.2⟩
  rw [forcedPartialQTOrientation_adj_iff_mem_minClosedEdges ρ (by decide) (by decide)]
  have heqv : ∀ (hab : figQTExampleGraph.Adj a b),
      (⟨s(a, b), hab⟩ ∈ minClosedEdges figQTExampleGraph ⟨s(0, 1), by decide⟩) ↔
        figClassIdSym2 a b = 0 := fun hab ↦ by
    rw [← colorSameRel_iff_mem_minClosedEdges]
    refine ⟨fun h ↦ ?_, fun hcid ↦ ?_⟩
    · have hv := h _ (figCid_qt 0)
      change decide ((0 : Fin 4) = 0) = decide (figClassIdSym2 a b = 0) at hv
      exact of_decide_eq_true hv.symm
    · have ha := colorSameRel_figAnchor ⟨s(a, b), hab⟩
      change ColorSameRel figQTExampleGraph ⟨s(a, b), hab⟩ (figAnchor (figClassIdSym2 a b)) at ha
      rw [hcid] at ha; exact colorSameRel_symm ha
  constructor
  · rintro ⟨hab, hmem, hρ⟩
    have h0 := (heqv hab).mp hmem
    clear hmem hab; revert h0 hρ; fin_cases a <;> fin_cases b <;> decide
  · rintro ⟨ha, hb⟩
    have hab : figQTExampleGraph.Adj a b := by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    refine ⟨hab, (heqv hab).mpr ?_, ?_⟩ <;>
      · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Exact arc count (`6` arcs) of the forced partial quasi-transitive orientation generated by
`(0, 1)` on `figQTExampleGraph`. -/
theorem arcCount_forcedPartialQTOrientation_figQTExampleGraph_v1v2 :
    {p : Fin 6 × Fin 6 |
      (forcedPartialQTOrientation figQTExampleGraph 0 1 (by decide)).Adj p.1 p.2}.ncard = 6 := by
  have hset : {p : Fin 6 × Fin 6 |
      (forcedPartialQTOrientation figQTExampleGraph 0 1 (by decide)).Adj p.1 p.2} =
      {p : Fin 6 × Fin 6 | (p.1 = 0 ∨ p.1 = 2 ∨ p.1 = 5) ∧ (p.2 = 1 ∨ p.2 = 3)} := by
    ext ⟨a, b⟩; exact forcedPartialQTOrientation_figQTExampleGraph_v1v2_adj a b
  rw [hset, Set.ncard_eq_toFinset_card']
  rw [show {p : Fin 6 × Fin 6 | (p.1 = 0 ∨ p.1 = 2 ∨ p.1 = 5) ∧ (p.2 = 1 ∨ p.2 = 3)}.toFinset =
      (Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p : Fin 6 × Fin 6 ↦
        (p.1 = 0 ∨ p.1 = 2 ∨ p.1 = 5) ∧ (p.2 = 1 ∨ p.2 = 3) by
    ext p; simp]
  decide

end QTExampleWitness

end Papers.arxiv_2105_08676
