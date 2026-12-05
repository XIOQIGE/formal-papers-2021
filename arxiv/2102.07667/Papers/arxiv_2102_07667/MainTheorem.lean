module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07667.InductionStep
public import Papers.arxiv_2102_07667.HalinWitnesses

/-!
# Main Result: Every Treelike Snark Admits a $2$-Bisection

This module completes the proof of Theorem 1 (``, `Manuscript.tex`, lines
119–171) of Jean Paul Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667`
(DOI: `10.1002/jgt.22837`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `treelikeSnark_hasKBisection_two`: for every cubic Halin graph `H` (over arbitrary finite vertex
  and dart types `V : Type u`, `D : Type v`), `H.treelikeSnark` admits a $2$-bisection
  (`SimpleGraph.HasKBisection H.treelikeSnark 2`).
- `main_theorem`: every treelike snark `G` (for any vertex type `W : Type u`) admits a
  $2$-bisection (`SimpleGraph.HasKBisection G 2`), and equivalently satisfies the canonical
  `SimpleGraph.HasTwoBisection G` predicate (`main_theorem_hasTwoBisection`).
- `banLinialConjecture_statement`: recall of the Ban–Linial Conjecture (``, `Manuscript.tex`,
  lines 45–47) via `SimpleGraph.BanLinialConjecture`.
- Unconditional non-vacuity witnesses (`windmill_isTreelikeSnark`, `doubleStar_isTreelikeSnark`,
  `windmill_isSnark_and_hasKBisection_two`, `doubleStar_isSnark_and_hasKBisection_two`) verifying
  both the $34$-vertex base case and the $46$-vertex inductive case on concrete finite cubic Halin
  graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

section MainResult

private theorem treelikeSnark_hasKBisection_two_aux :
    ∀ (n : ℕ) {V : Type u} {D : Type v}
      [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
      (H : CubicHalinGraph V D),
      Fintype.card H.InternalVert = n → H.treelikeSnark.HasKBisection 2 := by
  intro n
  induction n with
  | zero =>
    intro V D _ _ _ _ H h0
    have hge := H.one_le_card_internalVert
    omega
  | succ k ih =>
    intro V D _ _ _ _ H hk
    by_cases hk0 : k = 0
    · subst hk0
      exact hasKBisection_two_treelikeSnark_of_card_internalVert_eq_one H hk
    · have hInt : 2 ≤ Fintype.card H.InternalVert := by omega
      obtain ⟨x, u, hux, huy⟩ := H.exists_clockwise_near_leaves
      have hcard' :
          Fintype.card (H.pruneNearLeaves hInt x hux huy).InternalVert = k := by
        have hstep := H.card_internalVert_pruneNearLeaves hInt x hux huy
        omega
      have hpruned : (H.pruneNearLeaves hInt x hux huy).treelikeSnark.HasKBisection 2 :=
        ih (H.pruneNearLeaves hInt x hux huy) hcard'
      exact exists_two_bisection_of_prune hInt x hux huy hpruned

/-- For every finite cubic Halin graph `H`, the associated treelike snark `H.treelikeSnark`
admits a $2$-bisection (`Manuscript.tex`, Theorem 1 ``, lines 119–171). -/
theorem treelikeSnark_hasKBisection_two {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (H : CubicHalinGraph V D) : H.treelikeSnark.HasKBisection 2 :=
  treelikeSnark_hasKBisection_two_aux (Fintype.card H.InternalVert) H rfl

/-- **Theorem 1** (``, `Manuscript.tex`, lines 119–121): every treelike snark
admits a $2$-bisection. -/
theorem main_theorem {W : Type u} {G : SimpleGraph W} (hG : IsTreelikeSnark G) :
    G.HasKBisection 2 := by
  obtain ⟨n, m, H, ⟨e⟩⟩ := (isTreelikeSnark_iff G).mp hG
  exact e.hasKBisection_iff.mpr (treelikeSnark_hasKBisection_two H)

/-- Equivalence of Theorem 1 with the canonical `SimpleGraph.HasTwoBisection` predicate from
`PaperLib.Combinatorics.QuasiBisection.Basic`. -/
theorem main_theorem_hasTwoBisection {W : Type u} [Finite W] {G : SimpleGraph W}
    (hG : IsTreelikeSnark G) : PaperLib.SimpleGraph.HasTwoBisection G :=
  hasKBisection_two_iff_hasTwoBisection.mp (main_theorem hG)

/-- **Ban–Linial Conjecture** (``, `Manuscript.tex`, lines 45–47):
recall of the canonical statement `SimpleGraph.BanLinialConjecture` (every connected bridgeless
cubic graph other than the Petersen graph admits a $2$-bisection). -/
abbrev BanLinialConjecture : Prop := PaperLib.SimpleGraph.BanLinialConjecture

theorem banLinialConjecture_iff_fintype.{w} :
    BanLinialConjecture ↔
      ∀ (V : Type w) [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        G.Connected → G.IsRegularOfDegree 3 → G.IsBridgeless →
          Nonempty (G ≃g petersenGraph) ∨ G.HasKBisection 2 :=
  SimpleGraph.banLinialConjecture_iff_fintype.{w}

/-- Every treelike snark satisfies the conclusion of Ban–Linial's Conjecture while being a genuine
snark not isomorphic to the Petersen graph. -/
theorem treelikeSnark_confirms_banLinial {W : Type u} {G : SimpleGraph W}
    [G.LocallyFinite] (hG : IsTreelikeSnark G) :
    IsSnark G ∧ IsEmpty (G ≃g petersenGraph) ∧ G.HasKBisection 2 :=
  ⟨hG.isSnark, hG.isEmpty_iso_petersenGraph, main_theorem hG⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness (base case, $34$ vertices): the windmill treelike snark satisfies
`IsTreelikeSnark`. -/
theorem windmill_isTreelikeSnark :
    IsTreelikeSnark windmillCubicHalinGraph.treelikeSnark :=
  (isTreelikeSnark_iff _).mpr ⟨4, 12, windmillCubicHalinGraph, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Non-vacuity witness (inductive case, $46$ vertices): the double-star treelike snark satisfies
`IsTreelikeSnark`. -/
theorem doubleStar_isTreelikeSnark :
    IsTreelikeSnark doubleStarCubicHalinGraph.treelikeSnark :=
  (isTreelikeSnark_iff _).mpr ⟨6, 18, doubleStarCubicHalinGraph, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Joint-hypothesis witness (base case): the $34$-vertex windmill treelike snark is a Class II
bridgeless cubic graph on $34$ vertices, non-isomorphic to the Petersen graph, and admits a
$2$-bisection. -/
theorem windmill_isSnark_and_hasKBisection_two :
    Fintype.card (TreelikeVert windmillCubicHalinGraph) = 34 ∧
      IsTreelikeSnark windmillCubicHalinGraph.treelikeSnark ∧
      IsSnark windmillCubicHalinGraph.treelikeSnark ∧
      IsEmpty (windmillCubicHalinGraph.treelikeSnark ≃g petersenGraph) ∧
      windmillCubicHalinGraph.treelikeSnark.HasKBisection 2 := by
  refine ⟨?_, windmill_isTreelikeSnark, windmillCubicHalinGraph.isSnark_treelikeSnark,
    windmill_isTreelikeSnark.isEmpty_iso_petersenGraph,
    main_theorem windmill_isTreelikeSnark⟩
  rw [card_treelikeVert, card_internalVert_windmillCubicHalinGraph]

/-- Joint-hypothesis witness (inductive case): the $46$-vertex double-star treelike snark is a
Class II bridgeless cubic graph on $46$ vertices with $2$ internal Halin tree vertices,
non-isomorphic to the Petersen graph, and admits a $2$-bisection. -/
theorem doubleStar_isSnark_and_hasKBisection_two :
    Fintype.card (TreelikeVert doubleStarCubicHalinGraph) = 46 ∧
      IsTreelikeSnark doubleStarCubicHalinGraph.treelikeSnark ∧
      IsSnark doubleStarCubicHalinGraph.treelikeSnark ∧
      IsEmpty (doubleStarCubicHalinGraph.treelikeSnark ≃g petersenGraph) ∧
      doubleStarCubicHalinGraph.treelikeSnark.HasKBisection 2 := by
  refine ⟨?_, doubleStar_isTreelikeSnark, doubleStarCubicHalinGraph.isSnark_treelikeSnark,
    doubleStar_isTreelikeSnark.isEmpty_iso_petersenGraph,
    main_theorem doubleStar_isTreelikeSnark⟩
  rw [card_treelikeVert, card_internalVert_doubleStarCubicHalinGraph]

end MainResult

end Papers.arxiv_2102_07667
