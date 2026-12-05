module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernandez, Štefko Miklavič, Safet
   Penjić, "On certain regular nicely distance-balanced graphs", arXiv:2105.10655,
   https://arxiv.org/abs/2105.10655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.LocallyPentagonal
public import PaperLib.Combinatorics.SimpleGraph.DiameterTwoClassification
public import Papers.arxiv_2105_10655.CubicDiamThree
public import Papers.arxiv_2105_10655.QuarticCase
public import Papers.arxiv_2105_10655.QuinticCase

/-!
# Classification of Regular Nicely Distance-Balanced Graphs with `γ = d + 1`

This module formalizes Remark 2.3 (``) and Theorem 1.1 (``) of
Blas Fernández, Štefko Miklavič, and Safet Penjić, *On certain regular nicely distance-balanced
graphs*, `arXiv:2105.10655` (v1), under standard Lean axioms, assembling the diameter-`2`
classification (`PaperLib.Combinatorics.SimpleGraph.DiameterTwoClassification`) with the
diameter `d ≥ 3` classifications (`thm_4_1_valency`, `thm_5_8_cubic_iso_hypercube_three`,
`thm_6_4_quartic_iso_lineGraph_cube`, and `thm_7_2_quintic_iso_icosahedron`).

## Main declarations

- `Papers.arxiv_2105_10655.rem_2_3_diam_two_classification`
- `Papers.arxiv_2105_10655.thm_1_1_main`
- `Papers.arxiv_2105_10655.thm_1_1_main_ndbIndex`
- `Papers.arxiv_2105_10655.thm_1_1_main_iso`

## Source correspondence

- Remark 2.3 (``): `rem_2_3_diam_two_classification` (proved directly in
  `PaperLib.Combinatorics.SimpleGraph.DiameterTwoClassification` under standard Lean axioms).
- Theorem 1.1 (``, proof on lines 1732–1735): `thm_1_1_main`,
  `thm_1_1_main_ndbIndex`, and `thm_1_1_main_iso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

open scoped SimpleGraph

/-! ### 1. Isomorphism Invariance Helpers -/

private lemma iso_ediam_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.ediam ≤ H.ediam :=
  ediam_le_of_edist_le fun u v ↦ (φ.edist_eq u v).symm.trans_le edist_le_ediam

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.diam = H.diam := by
  rw [SimpleGraph.diam, SimpleGraph.diam, le_antisymm (iso_ediam_le φ) (iso_ediam_le φ.symm)]

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (v : V) : G.degree v = H.degree (φ v) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ φ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
    (fun y hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩)
  · exact (H.mem_neighborFinset _ _).mpr (φ.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hx))
  · exact (G.mem_neighborFinset _ _).mpr (φ.map_rel_iff.mp
      (by simpa [φ.apply_symm_apply] using (H.mem_neighborFinset _ _).mp hy))

private lemma iso_reg_eq {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k₁ k₂ : ℕ} (φ : G ≃g H) (hG : G.IsRegularOfDegree k₁) (hH : H.IsRegularOfDegree k₂) :
    k₁ = k₂ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := hG v
  have h2 := hH (φ v)
  have hd := iso_degree_eq φ v
  omega

/-! ### 2. Remark 2.3 and Main Classification Theorem (Theorem 1.1) -/

/-- **Remark 2.3 (``):** A finite `k`-regular graph with diameter `2` is nicely
distance-balanced with index `3` if and only if it is isomorphic to the Petersen graph, the
complement of the Petersen graph, `K_{t × 3}` for some `t ≥ 2`, the eight-vertex Möbius ladder
`M_8`, or the nine-vertex Paley graph. -/
theorem rem_2_3_diam_two_classification {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 2) :
    G.IsNicelyDistanceBalancedWith 3 ↔
      Nonempty (G ≃g petersenGraph) ∨
      Nonempty (G ≃g petersenGraphᶜ) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3)) ∨
      Nonempty (G ≃g mobiusLadderGraph 4) ∨
      Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
        card_galoisField_three_two_mod_four) :=
  diam_two_regular_isNicelyDistanceBalancedWith_three_iff hreg hdiam

/-- **Theorem 1.1 (``):** A finite `k`-regular graph `G` with diameter `d` is
nicely distance-balanced with index `d + 1` if and only if `G` is isomorphic to one of the eight
canonical realizations with the corresponding valency `k` and diameter `d`. -/
theorem thm_1_1_main {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d) :
    G.IsNicelyDistanceBalancedWith (d + 1) ↔
      (Nonempty (G ≃g petersenGraph) ∧ k = 3 ∧ d = 2) ∨
      (Nonempty (G ≃g petersenGraphᶜ) ∧ k = 6 ∧ d = 2) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3) ∧
        k = 3 * (t - 1) ∧ d = 2) ∨
      (Nonempty (G ≃g mobiusLadderGraph 4) ∧ k = 3 ∧ d = 2) ∨
      (Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
        card_galoisField_three_two_mod_four) ∧ k = 4 ∧ d = 2) ∨
      (Nonempty (G ≃g hypercubeGraph 3) ∧ k = 3 ∧ d = 3) ∨
      (Nonempty (G ≃g (hypercubeGraph 3).lineGraph) ∧ k = 4 ∧ d = 3) ∨
      (Nonempty (G ≃g icosahedronGraph) ∧ k = 5 ∧ d = 3) := by
  classical
  constructor
  · intro hndb
    have : Nonempty V := hndb.connected.nonempty
    have hd2 : 2 ≤ d := two_le_diam_of_ndb_diam_add_one hdiam hndb
    rcases eq_or_lt_of_le hd2 with rfl | hd3
    · have hc := (rem_2_3_diam_two_classification hreg hdiam).mp hndb
      rcases hc with h | h | ⟨t, ht, h⟩ | h | h
      · obtain ⟨φ⟩ := h
        exact Or.inl ⟨⟨φ⟩, iso_reg_eq φ hreg isRegularOfDegree_petersenGraph, rfl⟩
      · obtain ⟨φ⟩ := h
        exact Or.inr (Or.inl ⟨⟨φ⟩,
          iso_reg_eq φ hreg isRegularOfDegree_petersenGraph_compl, rfl⟩)
      · obtain ⟨φ⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨t, ht, ⟨φ⟩,
          iso_reg_eq φ hreg (isRegularOfDegree_completeEquipartiteGraph_three (t := t)), rfl⟩))
      · obtain ⟨φ⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨φ⟩,
          iso_reg_eq φ hreg (isRegularOfDegree_mobiusLadderGraph (n := 4) (by decide)), rfl⟩)))
      · obtain ⟨φ⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨φ⟩,
          iso_reg_eq φ hreg isRegularOfDegree_paleyGraph_nine, rfl⟩))))
    · have hk := thm_4_1_valency hreg hdiam hd3 hndb
      rcases hk with rfl | rfl | rfl
      · have hd_eq := thm_4_2_i hreg hdiam hd3 hndb
        have hne5 := prop_5_1_diam_ne_five hreg hdiam hd3 hndb
        have hne4 := prop_5_5_diam_ne_four hreg hdiam hd3 hndb
        have hd_3 : d = 3 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨thm_5_8_cubic_iso_hypercube_three hreg hdiam hd3 hndb, rfl, hd_3⟩)))))
      · have hd_eq := thm_4_2_ii hreg hdiam hd3 hndb
        have hne4 := prop_6_2_diam_ne_four hreg hdiam hd3 hndb
        have hd_3 : d = 3 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨thm_6_4_quartic_iso_lineGraph_cube hreg hdiam hd3 hndb, rfl, hd_3⟩))))))
      · have hd_3 : d = 3 := thm_4_2_iii hreg hdiam hd3 hndb
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨thm_7_2_quintic_iso_icosahedron hreg hdiam hd3 hndb, rfl, hd_3⟩))))))
  · rintro (⟨⟨φ⟩, _, rfl⟩ | ⟨⟨φ⟩, _, rfl⟩ | ⟨t, ht, ⟨φ⟩, _, rfl⟩ | ⟨⟨φ⟩, _, rfl⟩ |
      ⟨⟨φ⟩, _, rfl⟩ | ⟨⟨φ⟩, _, rfl⟩ | ⟨⟨φ⟩, _, rfl⟩ | ⟨⟨φ⟩, _, rfl⟩)
    · exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_petersenGraph
    · exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_petersenGraph_compl
    · exact φ.isNicelyDistanceBalancedWith_iff.mp
        (isNicelyDistanceBalancedWith_completeEquipartiteGraph_three ht)
    · exact φ.isNicelyDistanceBalancedWith_iff.mp
        isNicelyDistanceBalancedWith_mobiusLadderGraph_four
    · exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_paleyGraph_nine
    · exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_hypercubeGraph_three
    · exact φ.isNicelyDistanceBalancedWith_iff.mp
        isNicelyDistanceBalancedWith_lineGraph_hypercubeGraph_three
    · exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_icosahedronGraph

/-- **Theorem 1.1 (``, `ndbIndex` formulation):** Under the paper's standing
assumption that `G` is regular of valency `k`, nicely distance-balanced, and has diameter `d`,
`G.ndbIndex = d + 1` holds if and only if `G` is isomorphic to one of the eight canonical
realizations. -/
theorem thm_1_1_main_ndbIndex {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d)
    (hndb : G.IsNicelyDistanceBalanced) :
    G.ndbIndex = d + 1 ↔
      (Nonempty (G ≃g petersenGraph) ∧ k = 3 ∧ d = 2) ∨
      (Nonempty (G ≃g petersenGraphᶜ) ∧ k = 6 ∧ d = 2) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3) ∧
        k = 3 * (t - 1) ∧ d = 2) ∨
      (Nonempty (G ≃g mobiusLadderGraph 4) ∧ k = 3 ∧ d = 2) ∨
      (Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
        card_galoisField_three_two_mod_four) ∧ k = 4 ∧ d = 2) ∨
      (Nonempty (G ≃g hypercubeGraph 3) ∧ k = 3 ∧ d = 3) ∨
      (Nonempty (G ≃g (hypercubeGraph 3).lineGraph) ∧ k = 4 ∧ d = 3) ∨
      (Nonempty (G ≃g icosahedronGraph) ∧ k = 5 ∧ d = 3) := by
  have heq : G.IsNicelyDistanceBalancedWith (d + 1) ↔ G.ndbIndex = d + 1 := by
    rw [isNicelyDistanceBalancedWith_iff_ndbIndex]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hndb, h⟩⟩
  exact heq.symm.trans (thm_1_1_main hreg hdiam)

/-- **Theorem 1.1 (``, isomorphism-only form):** A finite `k`-regular graph `G`
of diameter `d` satisfies `G.IsNicelyDistanceBalancedWith (d + 1)` if and only if `G` is
isomorphic to one of the eight canonical graphs. -/
theorem thm_1_1_main_iso {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = d) :
    G.IsNicelyDistanceBalancedWith (d + 1) ↔
      Nonempty (G ≃g petersenGraph) ∨
      Nonempty (G ≃g petersenGraphᶜ) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3)) ∨
      Nonempty (G ≃g mobiusLadderGraph 4) ∨
      Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
        card_galoisField_three_two_mod_four) ∨
      Nonempty (G ≃g hypercubeGraph 3) ∨
      Nonempty (G ≃g (hypercubeGraph 3).lineGraph) ∨
      Nonempty (G ≃g icosahedronGraph) := by
  constructor
  · intro hndb
    rcases (thm_1_1_main hreg hdiam).mp hndb with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, ht, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (h | h | ⟨t, ht, h⟩ | h | h | h | h | h)
    · obtain ⟨φ⟩ := h
      have : d = 2 := by rw [← hdiam, iso_diam_eq φ, diam_petersenGraph]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_petersenGraph
    · obtain ⟨φ⟩ := h
      have : d = 2 := by rw [← hdiam, iso_diam_eq φ, diam_petersenGraph_compl]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_petersenGraph_compl
    · obtain ⟨φ⟩ := h
      have : d = 2 := by rw [← hdiam, iso_diam_eq φ, diam_completeEquipartiteGraph_three ht]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp
        (isNicelyDistanceBalancedWith_completeEquipartiteGraph_three ht)
    · obtain ⟨φ⟩ := h
      have : d = 2 := by rw [← hdiam, iso_diam_eq φ, diam_mobiusLadderGraph_four]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp
        isNicelyDistanceBalancedWith_mobiusLadderGraph_four
    · obtain ⟨φ⟩ := h
      have : d = 2 := by rw [← hdiam, iso_diam_eq φ, diam_paleyGraph_nine]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_paleyGraph_nine
    · obtain ⟨φ⟩ := h
      have : d = 3 := by rw [← hdiam, iso_diam_eq φ, diam_hypercubeGraph_three]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_hypercubeGraph_three
    · obtain ⟨φ⟩ := h
      have : d = 3 := by rw [← hdiam, iso_diam_eq φ, diam_lineGraph_hypercubeGraph_three]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp
        isNicelyDistanceBalancedWith_lineGraph_hypercubeGraph_three
    · obtain ⟨φ⟩ := h
      have : d = 3 := by rw [← hdiam, iso_diam_eq φ, diam_icosahedronGraph]
      subst this
      exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_icosahedronGraph

end Papers.arxiv_2105_10655
