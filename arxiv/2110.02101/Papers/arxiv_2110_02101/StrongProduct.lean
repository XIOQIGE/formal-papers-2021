module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix

import Mathlib.Tactic.Ring

/-!
# Edge-Regularity and Pseudo Strong Regularity of the Strong Product

Formalization of Section 7 of Palathingal–Lakshmanan–Markowsky, *The transformation of
edge-regular and pseudo strongly regular graphs under graph operations* (`arXiv:2110.02101`),
characterizing when the strong product `G₁ ⊠ G₂` is edge-regular or pseudo strongly regular.

## Main declarations

- **Degrees and common neighbors**: `isRegularOfDegree_strongProd`,
  `isRegularOfDegree_factors_of_strongProd`, `card_commonNeighbors_strongProd_same_fst`,
  `card_commonNeighbors_strongProd_same_snd`, `card_commonNeighbors_strongProd_both_adj`.
- **Edge-regularity of strong products**: `isEdgeRegularWith_strongProd_iff`,
  `isEdgeRegularWith_strongProd_iff_of_pos`, `isEdgeRegular_strongProd_iff_of_pos`,
  `isEdgeRegularWith_bot_strongProd`.
- **Pseudo strong regularity of strong products**: `isPseudoSRGWith_strongProd_iff`,
  `isPseudoSRGWith_top_strongProd`, `isPseudoStronglyRegular_strongProd_iff`,
  `isPseudoStronglyRegular_strongProd_iff_of_isPseudoSRGWith`.
- **Witnesses and counterexamples**: `isEdgeRegularWith_top_two_strongProd_top_two`,
  `isEdgeRegularWith_compl_cycleGraph_four_strongProd`,
  `isEdgeRegularWith_bot_two_strongProd_top_three`,
  `not_isEdgeRegular_top_two_strongProd_cycleGraph_four`,
  `isPseudoSRGWith_top_two_strongProd_cycleGraph_five`,
  `isPseudoSRGWith_top_two_strongProd_compl_cycleGraph_six`,
  `isPseudoSRGWith_compl_cycleGraph_four_strongProd`,
  `isPseudoSRGWith_top_two_strongProd_top_two`.

## Source correspondence

From `main.tex`, Section 7 (lines 183–227):
- Theorem `\label{15}` (lines 187–189): `isEdgeRegularWith_strongProd_iff` (full sharp
  equivalence without assuming `0 < k₁, 0 < k₂`) and `isEdgeRegularWith_strongProd_iff_of_pos`
  (under `0 < k₁` and `0 < k₂`).
- Remark on pseudo strong regularity (line 226): `isPseudoSRGWith_strongProd_iff` and
  `isPseudoStronglyRegular_strongProd_iff`, together with explicit counterexamples to the
  source remark's nonexistence claim.

## Formalization Notes

- In Theorem `\label{15}` (lines 187–189), when `k₁ = 0` (`G₁ = ⊥`), `G₁ ⊠ G₂` is a disjoint
  union of `n₁` copies of `G₂` and is `(n₁ * n₂, k₂, λ₂)`-edge-regular regardless of `λ₁` or
  the remaining two equations (`isEdgeRegularWith_bot_two_strongProd_top_three` exhibits
  `⊥₂ ⊠ K₃` as `(6, 2, 1)`-edge-regular with `λ₁ = 0`, even though `0 + 2 * 0 + 2 * 2 ≠ 1` and
  `0 * 1 + 2 * 1 + 2 * 0 + 2 ≠ 1`). Symmetrically when `k₂ = 0`. Under `0 < k₁` and `0 < k₂`,
  the stated equivalence holds literally (`isEdgeRegularWith_strongProd_iff_of_pos`).
- In Section 7 (line 226), the remark asserts that `G₁ ⊠ G₂` is pseudo strongly regular if and
  only if `G₁` and `G₂` are strongly regular with `μ₂ = 1 + k₂` and `μ₁ = k₁`, and concludes
  that no such graphs exist. In reality, for nonempty finite graphs `G₁, G₂`, `G₁ ⊠ G₂` is
  pseudo strongly regular if and only if either one factor is complete and the other is pseudo
  strongly regular, or both factors have `μ = 0` (`isPseudoStronglyRegular_strongProd_iff`).
  Three families of counterexamples are formalized:
  1. `K₂ ⊠ C₅` is `(10, 5, 2)`-pseudo strongly regular (`μ = 2 > 0`, non-complete, and
     `C₅` has `μ₂ = 1 ≠ 1 + 2`, `isPseudoSRGWith_top_two_strongProd_cycleGraph_five`);
  2. `K₂ ⊠ C₆ᶜ` is `(12, 7, 4)`-pseudo strongly regular even though `C₆ᶜ` is not strongly
     regular (`isPseudoSRGWith_top_two_strongProd_compl_cycleGraph_six`);
  3. `(C₄ᶜ) ⊠ (C₄ᶜ) ≃ 4 K₄` is `(16, 3, 0)`-pseudo strongly regular with neither factor complete
     nor edgeless (`isPseudoSRGWith_compl_cycleGraph_four_strongProd`), alongside `K₂ ⊠ K₂ = K₄`
     (`isPseudoSRGWith_top_two_strongProd_top_two`).
- Minor prose typo on line 185: "composition product" is written in place of "strong product".
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Degrees and Closed-Neighborhood Common Neighbors in `G₁ ⊠ G₂` -/

section Helpers

private def closedCommonFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset V :=
  insert a (G.neighborFinset a) ∩ insert b (G.neighborFinset b)

private lemma mem_closedCommonFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b x : V} :
    x ∈ closedCommonFinset G a b ↔ (x = a ∨ G.Adj a x) ∧ (x = b ∨ G.Adj b x) := by
  simp [closedCommonFinset]

private lemma card_closedCommonFinset_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (closedCommonFinset G a a).card = G.degree a + 1 := by
  rw [closedCommonFinset, Finset.inter_self,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
    card_neighborFinset_eq_degree]

private lemma card_closedCommonFinset_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    (closedCommonFinset G a b).card = Fintype.card (G.commonNeighbors a b) + 2 := by
  have hset : closedCommonFinset G a b =
      insert a (insert b (G.neighborFinset a ∩ G.neighborFinset b)) := by
    ext x
    simp only [mem_closedCommonFinset_iff, Finset.mem_insert, Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨rfl | hax, hbx⟩
      · exact Or.inl rfl
      · rcases hbx with rfl | hbx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hax, hbx⟩)
    · rintro (rfl | rfl | ⟨hax, hbx⟩)
      · exact ⟨Or.inl rfl, Or.inr hab.symm⟩
      · exact ⟨Or.inr hab, Or.inl rfl⟩
      · exact ⟨Or.inr hax, Or.inr hbx⟩
  have ha_not : a ∉ insert b (G.neighborFinset a ∩ G.neighborFinset b) := by
    simp [hab.ne, G.notMem_neighborFinset_self a]
  have hb_not : b ∉ G.neighborFinset a ∩ G.neighborFinset b := by
    simp [G.notMem_neighborFinset_self b]
  rw [hset, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
    G.card_neighborFinset_inter_eq_card_commonNeighbors a b]

private lemma card_closedCommonFinset_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hne : a ≠ b) (hna : ¬ G.Adj a b) :
    (closedCommonFinset G a b).card = Fintype.card (G.commonNeighbors a b) := by
  have hset : closedCommonFinset G a b = G.neighborFinset a ∩ G.neighborFinset b := by
    ext x
    simp only [mem_closedCommonFinset_iff, Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨rfl | hax, rfl | hbx⟩
      · exact (hne rfl).elim
      · exact (hna hbx.symm).elim
      · exact (hna hax).elim
      · exact ⟨hax, hbx⟩
    · rintro ⟨hax, hbx⟩
      exact ⟨Or.inr hax, Or.inr hbx⟩
  rw [hset, G.card_neighborFinset_inter_eq_card_commonNeighbors a b]

private lemma card_closedCommonFinset_of_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htop : G = ⊤) (a b : V) :
    (closedCommonFinset G a b).card = Fintype.card V := by
  have hset : closedCommonFinset G a b = Finset.univ := by
    ext x
    simp only [mem_closedCommonFinset_iff, Finset.mem_univ, iff_true, htop, top_adj]
    exact ⟨by_cases (fun h : x = a ↦ Or.inl h) (fun h ↦ Or.inr (Ne.symm h)),
      by_cases (fun h : x = b ↦ Or.inl h) (fun h ↦ Or.inr (Ne.symm h))⟩
  rw [hset, Finset.card_univ]

private lemma neighborFinset_inter_strongProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (p q : V₁ × V₂) :
    ((G₁ ⊠ G₂).neighborFinset p ∩ (G₁ ⊠ G₂).neighborFinset q) =
      ((closedCommonFinset G₁ p.1 q.1 ×ˢ closedCommonFinset G₂ p.2 q.2).erase p).erase q := by
  ext ⟨x, y⟩
  simp only [Finset.mem_inter, mem_neighborFinset, strongProd_adj, Finset.mem_erase,
    Finset.mem_product, mem_closedCommonFinset_iff]
  tauto

private lemma card_commonNeighbors_strongProd_of_adj_aux {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {p q : V₁ × V₂} (hpq : (G₁ ⊠ G₂).Adj p q) :
    Fintype.card ((G₁ ⊠ G₂).commonNeighbors p q) =
      (closedCommonFinset G₁ p.1 q.1).card * (closedCommonFinset G₂ p.2 q.2).card - 2 := by
  have hp_mem : p ∈ closedCommonFinset G₁ p.1 q.1 ×ˢ closedCommonFinset G₂ p.2 q.2 := by
    rw [strongProd_adj] at hpq
    simp only [Finset.mem_product, mem_closedCommonFinset_iff, true_or, true_and]
    exact ⟨hpq.2.1.imp id G₁.adj_symm, hpq.2.2.imp id G₂.adj_symm⟩
  have hq_mem : q ∈ (closedCommonFinset G₁ p.1 q.1 ×ˢ closedCommonFinset G₂ p.2 q.2).erase p := by
    rw [strongProd_adj] at hpq
    simp only [Finset.mem_erase, Finset.mem_product, mem_closedCommonFinset_iff, true_or, and_true]
    exact ⟨hpq.1.symm, hpq.2.1.imp Eq.symm id, hpq.2.2.imp Eq.symm id⟩
  rw [← (G₁ ⊠ G₂).card_neighborFinset_inter_eq_card_commonNeighbors p q,
    neighborFinset_inter_strongProd G₁ G₂ p q,
    Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hp_mem, Finset.card_product,
    Nat.sub_sub]

private lemma card_commonNeighbors_strongProd_of_not_adj_aux {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {p q : V₁ × V₂} (hne : p ≠ q) (hna : ¬ (G₁ ⊠ G₂).Adj p q) :
    Fintype.card ((G₁ ⊠ G₂).commonNeighbors p q) =
      (closedCommonFinset G₁ p.1 q.1).card * (closedCommonFinset G₂ p.2 q.2).card := by
  have hset : (G₁ ⊠ G₂).neighborFinset p ∩ (G₁ ⊠ G₂).neighborFinset q =
      closedCommonFinset G₁ p.1 q.1 ×ˢ closedCommonFinset G₂ p.2 q.2 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, mem_neighborFinset, strongProd_adj, Finset.mem_product,
      mem_closedCommonFinset_iff]
    constructor
    · rintro ⟨⟨_, hx1, hy1⟩, ⟨_, hx2, hy2⟩⟩
      exact ⟨⟨hx1.imp Eq.symm id, hx2.imp Eq.symm id⟩,
        ⟨hy1.imp Eq.symm id, hy2.imp Eq.symm id⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine ⟨⟨?_, hx1.imp Eq.symm id, hy1.imp Eq.symm id⟩,
        ⟨?_, hx2.imp Eq.symm id, hy2.imp Eq.symm id⟩⟩
      · rintro rfl
        exact hna ⟨hne, hx2.imp id G₁.adj_symm, hy2.imp id G₂.adj_symm⟩
      · rintro rfl
        exact hna ⟨hne, hx1.imp Eq.symm id, hy1.imp Eq.symm id⟩
  rw [← (G₁ ⊠ G₂).card_neighborFinset_inter_eq_card_commonNeighbors p q, hset, Finset.card_product]

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- If `G₁` is `k₁`-regular and `G₂` is `k₂`-regular, then `G₁ ⊠ G₂` is
`(k₁ + k₂ + k₁ * k₂)`-regular. -/
theorem isRegularOfDegree_strongProd {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁ ⊠ G₂).IsRegularOfDegree (k₁ + k₂ + k₁ * k₂) := fun p ↦ by
  rw [degree_strongProd, h₁ p.1, h₂ p.2]
  ring

/-- Conversely, on nonempty finite vertex types, regularity of `G₁ ⊠ G₂` implies regularity of
both factors `G₁` and `G₂`. -/
theorem isRegularOfDegree_factors_of_strongProd [Nonempty V₁] [Nonempty V₂] {k : ℕ}
    (h : (G₁ ⊠ G₂).IsRegularOfDegree k) :
    ∃ k₁ k₂, G₁.IsRegularOfDegree k₁ ∧ G₂.IsRegularOfDegree k₂ ∧ k₁ + k₂ + k₁ * k₂ = k := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  refine ⟨G₁.degree u₀, G₂.degree v₀, fun u ↦ ?_, fun v ↦ ?_, ?_⟩
  · have hu := h (u, v₀)
    have h0 := h (u₀, v₀)
    rw [degree_strongProd] at hu h0
    have hmul :
        (G₁.degree u + 1) * (G₂.degree v₀ + 1) = (G₁.degree u₀ + 1) * (G₂.degree v₀ + 1) := by
      have : G₁.degree u * G₂.degree v₀ + G₁.degree u + G₂.degree v₀ =
          G₁.degree u₀ * G₂.degree v₀ + G₁.degree u₀ + G₂.degree v₀ := hu.trans h0.symm
      nlinarith
    have hcancel := Nat.mul_right_cancel (Nat.succ_pos _) hmul
    omega
  · have hv := h (u₀, v)
    have h0 := h (u₀, v₀)
    rw [degree_strongProd] at hv h0
    have hmul :
        (G₁.degree u₀ + 1) * (G₂.degree v + 1) = (G₁.degree u₀ + 1) * (G₂.degree v₀ + 1) := by
      have : G₁.degree u₀ * G₂.degree v + G₁.degree u₀ + G₂.degree v =
          G₁.degree u₀ * G₂.degree v₀ + G₁.degree u₀ + G₂.degree v₀ := hv.trans h0.symm
      nlinarith
    have hcancel := Nat.mul_left_cancel (Nat.succ_pos _) hmul
    omega
  · have h0 := h (u₀, v₀)
    rw [degree_strongProd] at h0
    omega

/-- Common neighbors of adjacent vertices `(u, v₁)` and `(u, v₂)` in `G₁ ⊠ G₂` (with `G₂.Adj v₁ v₂`)
number `|com(v₁, v₂)| + G₁.degree u * |com(v₁, v₂)| + 2 * G₁.degree u`. -/
theorem card_commonNeighbors_strongProd_same_fst {u : V₁} {v₁ v₂ : V₂} (hv : G₂.Adj v₁ v₂) :
    Fintype.card ((G₁ ⊠ G₂).commonNeighbors (u, v₁) (u, v₂)) =
      Fintype.card (G₂.commonNeighbors v₁ v₂) +
        G₁.degree u * Fintype.card (G₂.commonNeighbors v₁ v₂) + 2 * G₁.degree u := by
  have hadj : (G₁ ⊠ G₂).Adj (u, v₁) (u, v₂) :=
    strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hv⟩)
  rw [card_commonNeighbors_strongProd_of_adj_aux hadj, card_closedCommonFinset_self,
    card_closedCommonFinset_of_adj hv]
  set c := Fintype.card (G₂.commonNeighbors v₁ v₂)
  set d := G₁.degree u
  have hexp : (d + 1) * (c + 2) = c + d * c + 2 * d + 2 := by ring
  omega

/-- Common neighbors of adjacent vertices `(u₁, v)` and `(u₂, v)` in `G₁ ⊠ G₂` (with `G₁.Adj u₁ u₂`)
number `|com(u₁, u₂)| + G₂.degree v * |com(u₁, u₂)| + 2 * G₂.degree v`. -/
theorem card_commonNeighbors_strongProd_same_snd {u₁ u₂ : V₁} {v : V₂} (hu : G₁.Adj u₁ u₂) :
    Fintype.card ((G₁ ⊠ G₂).commonNeighbors (u₁, v) (u₂, v)) =
      Fintype.card (G₁.commonNeighbors u₁ u₂) +
        G₂.degree v * Fintype.card (G₁.commonNeighbors u₁ u₂) + 2 * G₂.degree v := by
  have hadj : (G₁ ⊠ G₂).Adj (u₁, v) (u₂, v) :=
    strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hu⟩))
  rw [card_commonNeighbors_strongProd_of_adj_aux hadj, card_closedCommonFinset_of_adj hu,
    card_closedCommonFinset_self]
  set c := Fintype.card (G₁.commonNeighbors u₁ u₂)
  set d := G₂.degree v
  have hexp : (c + 2) * (d + 1) = c + d * c + 2 * d + 2 := by ring
  omega

/-- Common neighbors of adjacent vertices `(u₁, v₁)` and `(u₂, v₂)` in `G₁ ⊠ G₂` (with
`G₁.Adj u₁ u₂` and `G₂.Adj v₁ v₂`) number
`|com(u₁, u₂)| * |com(v₁, v₂)| + 2 * |com(v₁, v₂)| + 2 * |com(u₁, u₂)| + 2`. -/
theorem card_commonNeighbors_strongProd_both_adj {u₁ u₂ : V₁} {v₁ v₂ : V₂}
    (hu : G₁.Adj u₁ u₂) (hv : G₂.Adj v₁ v₂) :
    Fintype.card ((G₁ ⊠ G₂).commonNeighbors (u₁, v₁) (u₂, v₂)) =
      Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card (G₂.commonNeighbors v₁ v₂) +
        2 * Fintype.card (G₂.commonNeighbors v₁ v₂) +
        2 * Fintype.card (G₁.commonNeighbors u₁ u₂) + 2 := by
  have hadj : (G₁ ⊠ G₂).Adj (u₁, v₁) (u₂, v₂) :=
    strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hu, hv⟩))
  rw [card_commonNeighbors_strongProd_of_adj_aux hadj, card_closedCommonFinset_of_adj hu,
    card_closedCommonFinset_of_adj hv]
  set c₁ := Fintype.card (G₁.commonNeighbors u₁ u₂)
  set c₂ := Fintype.card (G₂.commonNeighbors v₁ v₂)
  have hexp : (c₁ + 2) * (c₂ + 2) = c₁ * c₂ + 2 * c₂ + 2 * c₁ + 2 + 2 := by ring
  omega

private lemma exists_adj_of_isRegularOfDegree_pos {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 0 < k) : ∃ a b : V, G.Adj a b := by
  obtain ⟨a⟩ := ‹Nonempty V›
  have hpos : 0 < G.degree a := by rw [hreg a]; exact hk
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp hpos
  exact ⟨a, b, hab⟩

end Helpers

/-! ### 2. Edge-Regularity of the Strong Product -/

section EdgeRegularStrongProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Sharp characterization of when the strong product `G₁ ⊠ G₂` of an `(n₁, k₁, l₁)`-edge-regular
graph and an `(n₂, k₂, l₂)`-edge-regular graph is `(n₁ * n₂, k₁ + k₂ + k₁ * k₂, l)`-edge-regular.
No positivity hypothesis on `k₁` or `k₂` is assumed; each of the three common-neighbor conditions
is required precisely when edges of that type exist in `G₁ ⊠ G₂`. -/
theorem isEdgeRegularWith_strongProd_iff {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁ ⊠ G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ + k₂ + k₁ * k₂) l ↔
      (0 < k₂ → l₂ + k₁ * l₂ + 2 * k₁ = l) ∧
      (0 < k₁ → l₁ + k₂ * l₁ + 2 * k₂ = l) ∧
      (0 < k₁ → 0 < k₂ → l₁ * l₂ + 2 * l₂ + 2 * l₁ + 2 = l) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  rw [isEdgeRegularWith_iff]
  constructor
  · rintro ⟨_, _, _, hcn⟩
    refine ⟨fun hk2 ↦ ?_, fun hk1 ↦ ?_, fun hk1 hk2 ↦ ?_⟩
    · obtain ⟨u⟩ := h₁.nonempty
      obtain ⟨v₁, v₂, hv⟩ := exists_adj_of_isRegularOfDegree_pos h₂.regular hk2
      have hc := hcn (u, v₁) (u, v₂) (strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hv⟩))
      rw [card_commonNeighbors_strongProd_same_fst hv, h₁.degree_eq u,
        h₂.card_commonNeighbors_eq hv] at hc
      exact hc
    · obtain ⟨v⟩ := h₂.nonempty
      obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁.regular hk1
      have hc := hcn (u₁, v) (u₂, v)
        (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hu⟩)))
      rw [card_commonNeighbors_strongProd_same_snd hu, h₂.degree_eq v,
        h₁.card_commonNeighbors_eq hu] at hc
      exact hc
    · obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁.regular hk1
      obtain ⟨v₁, v₂, hv⟩ := exists_adj_of_isRegularOfDegree_pos h₂.regular hk2
      have hc := hcn (u₁, v₁) (u₂, v₂)
        (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hu, hv⟩)))
      rw [card_commonNeighbors_strongProd_both_adj hu hv, h₁.card_commonNeighbors_eq hu,
        h₂.card_commonNeighbors_eq hv] at hc
      exact hc
  · rintro ⟨hc₁, hc₂, hc₃⟩
    refine ⟨by simp [Fintype.card_prod, h₁.card_eq, h₂.card_eq], Nat.mul_pos h₁.pos h₂.pos,
      isRegularOfDegree_strongProd h₁.regular h₂.regular, ?_⟩
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hadj
    rcases strongProd_adj_iff_three_cases.mp hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu, hv⟩
    · have hk2 : 0 < k₂ := by rw [← h₂.degree_eq v₁]; exact hv.degree_pos_left
      rw [card_commonNeighbors_strongProd_same_fst hv, h₁.degree_eq u₁,
        h₂.card_commonNeighbors_eq hv]
      exact hc₁ hk2
    · have hk1 : 0 < k₁ := by rw [← h₁.degree_eq u₁]; exact hu.degree_pos_left
      rw [card_commonNeighbors_strongProd_same_snd hu, h₂.degree_eq v₁,
        h₁.card_commonNeighbors_eq hu]
      exact hc₂ hk1
    · have hk1 : 0 < k₁ := by rw [← h₁.degree_eq u₁]; exact hu.degree_pos_left
      have hk2 : 0 < k₂ := by rw [← h₂.degree_eq v₁]; exact hv.degree_pos_left
      rw [card_commonNeighbors_strongProd_both_adj hu hv, h₁.card_commonNeighbors_eq hu,
        h₂.card_commonNeighbors_eq hv]
      exact hc₃ hk1 hk2

/-- Characterization of when the strong product `G₁ ⊠ G₂` of two edge-regular graphs with
positive degrees `0 < k₁` and `0 < k₂` is `(n₁ * n₂, k₁ + k₂ + k₁ * k₂, l)`-edge-regular. -/
theorem isEdgeRegularWith_strongProd_iff_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁ ⊠ G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ + k₂ + k₁ * k₂) l ↔
      l₂ + k₁ * l₂ + 2 * k₁ = l ∧
      l₁ + k₂ * l₁ + 2 * k₂ = l ∧
      l₁ * l₂ + 2 * l₂ + 2 * l₁ + 2 = l := by
  rw [isEdgeRegularWith_strongProd_iff h₁ h₂]
  simp only [hk₁, hk₂, true_implies]

/-- Parameter-free characterization of when `G₁ ⊠ G₂` is edge-regular for positive-degree
edge-regular factors `G₁` and `G₂`. -/
theorem isEdgeRegular_strongProd_iff_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁ ⊠ G₂).IsEdgeRegular ↔
      l₂ + k₁ * l₂ + 2 * k₁ = l₁ + k₂ * l₁ + 2 * k₂ ∧
      l₁ + k₂ * l₁ + 2 * k₂ = l₁ * l₂ + 2 * l₂ + 2 * l₁ + 2 := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  refine ⟨?_, ?_⟩
  · rintro ⟨n, k, l, h⟩
    have hn : n = n₁ * n₂ := by rw [← h.card_eq, Fintype.card_prod, h₁.card_eq, h₂.card_eq]
    have hk : k = k₁ + k₂ + k₁ * k₂ := by
      obtain ⟨u₀⟩ := h₁.nonempty
      obtain ⟨v₀⟩ := h₂.nonempty
      rw [← h.degree_eq (u₀, v₀), (isRegularOfDegree_strongProd h₁.regular h₂.regular) (u₀, v₀)]
    subst hn; subst hk
    obtain ⟨hc₁, hc₂, hc₃⟩ := (isEdgeRegularWith_strongProd_iff_of_pos h₁ h₂ hk₁ hk₂).mp h
    exact ⟨hc₁.trans hc₂.symm, hc₂.trans hc₃.symm⟩
  · rintro ⟨h12, h23⟩
    exact ⟨n₁ * n₂, k₁ + k₂ + k₁ * k₂, l₂ + k₁ * l₂ + 2 * k₁,
      (isEdgeRegularWith_strongProd_iff_of_pos h₁ h₂ hk₁ hk₂).mpr
        ⟨rfl, h12.symm, (h12.trans h23).symm⟩⟩

/-- The strong product `(⊥ : SimpleGraph V₁) ⊠ G₂` with a nonempty finite edgeless graph is
`(Fintype.card V₁ * n₂, k₂, l₂)`-edge-regular whenever `G₂` is `(n₂, k₂, l₂)`-edge-regular. -/
theorem isEdgeRegularWith_bot_strongProd [Nonempty V₁] {n₂ k₂ l₂ : ℕ}
    (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    ((⊥ : SimpleGraph V₁) ⊠ G₂).IsEdgeRegularWith (Fintype.card V₁ * n₂) k₂ l₂ := by
  have h₁ : (⊥ : SimpleGraph V₁).IsEdgeRegularWith (Fintype.card V₁) 0 0 :=
    ⟨rfl, Fintype.card_pos, IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩
  simpa using (isEdgeRegularWith_strongProd_iff h₁ h₂).mpr
    ⟨fun _ ↦ by simp, fun h ↦ (Nat.lt_irrefl 0 h).elim, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩

end EdgeRegularStrongProd

/-! ### 3. Pseudo Strong Regularity of the Strong Product -/

section PseudoSRGStrongProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Sharp characterization of when `G₁ ⊠ G₂` of an `(n₁, k₁, μ₁)`-pseudo strongly regular graph
and an `(n₂, k₂, μ₂)`-pseudo strongly regular graph is `(n₁ * n₂, k₁ + k₂ + k₁ * k₂, μ)`-pseudo
strongly regular: either both factors are complete (`⊤ ⊠ ⊤ = ⊤`), one factor is complete and
`n_top * μ_other = μ`, or both factors are non-complete with `μ₁ = μ₂ = μ = 0`. -/
theorem isPseudoSRGWith_strongProd_iff {n₁ k₁ μ₁ n₂ k₂ μ₂ μ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    (G₁ ⊠ G₂).IsPseudoSRGWith (n₁ * n₂) (k₁ + k₂ + k₁ * k₂) μ ↔
      (G₁ ≠ ⊤ → G₂ ≠ ⊤ → μ₁ = 0 ∧ μ₂ = 0 ∧ μ = 0) ∧
      (G₁ = ⊤ → G₂ ≠ ⊤ → n₁ * μ₂ = μ) ∧
      (G₁ ≠ ⊤ → G₂ = ⊤ → μ₁ * n₂ = μ) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  rw [isPseudoSRGWith_iff]
  constructor
  · rintro ⟨_, _, _, hcn⟩
    refine ⟨fun hne₁ hne₂ ↦ ?_, fun htop₁ hne₂ ↦ ?_, fun hne₁ htop₂ ↦ ?_⟩
    · obtain ⟨u₁, u₂, hu_ne, hu_na⟩ := ne_top_iff_exists_not_adj.mp hne₁
      obtain ⟨v₁, v₂, hv_ne, hv_na⟩ := ne_top_iff_exists_not_adj.mp hne₂
      have hna_same : ¬ (G₁ ⊠ G₂).Adj (u₁, v₁) (u₁, v₂) := fun h ↦ by
        rw [strongProd_adj] at h
        rcases h.2.2 with heq | hadj
        · exact hv_ne heq
        · exact hv_na hadj
      have hna_both : ¬ (G₁ ⊠ G₂).Adj (u₁, v₁) (u₂, v₂) := fun h ↦ by
        rw [strongProd_adj] at h
        rcases h.2.1 with heq | hadj
        · exact hu_ne heq
        · exact hu_na hadj
      have hne_same : (u₁, v₁) ≠ (u₁, v₂) := fun h ↦ hv_ne (congrArg Prod.snd h)
      have hne_both : (u₁, v₁) ≠ (u₂, v₂) := fun h ↦ hu_ne (congrArg Prod.fst h)
      have hc_same := hcn hne_same hna_same
      have hc_both := hcn hne_both hna_both
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne_same hna_same,
        card_closedCommonFinset_self, card_closedCommonFinset_of_not_adj hv_ne hv_na,
        h₁.degree_eq u₁, h₂.card_commonNeighbors_eq_of_not_adj hv_ne hv_na] at hc_same
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne_both hna_both,
        card_closedCommonFinset_of_not_adj hu_ne hu_na,
        card_closedCommonFinset_of_not_adj hv_ne hv_na,
        h₁.card_commonNeighbors_eq_of_not_adj hu_ne hu_na,
        h₂.card_commonNeighbors_eq_of_not_adj hv_ne hv_na] at hc_both
      have hμ₁_le : μ₁ ≤ k₁ := h₁.le_deg_of_ne_top hne₁
      have hμ₂0 : μ₂ = 0 := by nlinarith
      have hμ0 : μ = 0 := by simpa [hμ₂0] using hc_same.symm
      have hna_snd : ¬ (G₁ ⊠ G₂).Adj (u₁, v₁) (u₂, v₁) := fun h ↦ by
        rw [strongProd_adj] at h
        rcases h.2.1 with heq | hadj
        · exact hu_ne heq
        · exact hu_na hadj
      have hne_snd : (u₁, v₁) ≠ (u₂, v₁) := fun h ↦ hu_ne (congrArg Prod.fst h)
      have hc_snd := hcn hne_snd hna_snd
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne_snd hna_snd,
        card_closedCommonFinset_of_not_adj hu_ne hu_na, card_closedCommonFinset_self,
        h₁.card_commonNeighbors_eq_of_not_adj hu_ne hu_na, h₂.degree_eq v₁, hμ0] at hc_snd
      have hμ₁0 : μ₁ = 0 := (Nat.mul_eq_zero.mp hc_snd).resolve_right (Nat.succ_ne_zero _)
      exact ⟨hμ₁0, hμ₂0, hμ0⟩
    · obtain ⟨u⟩ := h₁.nonempty
      obtain ⟨v₁, v₂, hv_ne, hv_na⟩ := ne_top_iff_exists_not_adj.mp hne₂
      have hne : (u, v₁) ≠ (u, v₂) := fun h ↦ hv_ne (congrArg Prod.snd h)
      have hna : ¬ (G₁ ⊠ G₂).Adj (u, v₁) (u, v₂) := fun h ↦ by
        rw [strongProd_adj] at h
        rcases h.2.2 with heq | hadj
        · exact hv_ne heq
        · exact hv_na hadj
      have hc := hcn hne hna
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne hna,
        card_closedCommonFinset_of_top htop₁, card_closedCommonFinset_of_not_adj hv_ne hv_na,
        h₁.card_eq, h₂.card_commonNeighbors_eq_of_not_adj hv_ne hv_na] at hc
      exact hc
    · obtain ⟨u₁, u₂, hu_ne, hu_na⟩ := ne_top_iff_exists_not_adj.mp hne₁
      obtain ⟨v⟩ := h₂.nonempty
      have hne : (u₁, v) ≠ (u₂, v) := fun h ↦ hu_ne (congrArg Prod.fst h)
      have hna : ¬ (G₁ ⊠ G₂).Adj (u₁, v) (u₂, v) := fun h ↦ by
        rw [strongProd_adj] at h
        rcases h.2.1 with heq | hadj
        · exact hu_ne heq
        · exact hu_na hadj
      have hc := hcn hne hna
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne hna,
        card_closedCommonFinset_of_not_adj hu_ne hu_na, card_closedCommonFinset_of_top htop₂,
        h₁.card_commonNeighbors_eq_of_not_adj hu_ne hu_na, h₂.card_eq] at hc
      exact hc
  · rintro ⟨hboth, hleft, hright⟩
    refine ⟨by simp [Fintype.card_prod, h₁.card_eq, h₂.card_eq], Nat.mul_pos h₁.pos h₂.pos,
      isRegularOfDegree_strongProd h₁.regular h₂.regular, ?_⟩
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
    rw [card_commonNeighbors_strongProd_of_not_adj_aux hne hna]
    have hnot : (u₁ ≠ u₂ ∧ ¬ G₁.Adj u₁ u₂) ∨ (v₁ ≠ v₂ ∧ ¬ G₂.Adj v₁ v₂) := by
      by_contra h
      rw [not_or] at h
      have h1 : u₁ = u₂ ∨ G₁.Adj u₁ u₂ := by_cases (fun e ↦ Or.inl e) fun e ↦
        Or.inr (by_contra fun ha ↦ h.1 ⟨e, ha⟩)
      have h2 : v₁ = v₂ ∨ G₂.Adj v₁ v₂ := by_cases (fun e ↦ Or.inl e) fun e ↦
        Or.inr (by_contra fun ha ↦ h.2 ⟨e, ha⟩)
      exact hna ⟨hne, h1, h2⟩
    by_cases htop₁ : G₁ = ⊤ <;> by_cases htop₂ : G₂ = ⊤
    · exfalso
      rcases hnot with ⟨hne₁, hna₁⟩ | ⟨hne₂, hna₂⟩
      · exact hna₁ (htop₁ ▸ (top_adj u₁ u₂).mpr hne₁)
      · exact hna₂ (htop₂ ▸ (top_adj v₁ v₂).mpr hne₂)
    · rcases hnot with ⟨hne₁, hna₁⟩ | ⟨hne₂, hna₂⟩
      · exact (hna₁ (htop₁ ▸ (top_adj u₁ u₂).mpr hne₁)).elim
      · rw [card_closedCommonFinset_of_top htop₁, card_closedCommonFinset_of_not_adj hne₂ hna₂,
          h₁.card_eq, h₂.card_commonNeighbors_eq_of_not_adj hne₂ hna₂]
        exact hleft htop₁ htop₂
    · rcases hnot with ⟨hne₁, hna₁⟩ | ⟨hne₂, hna₂⟩
      · rw [card_closedCommonFinset_of_not_adj hne₁ hna₁, card_closedCommonFinset_of_top htop₂,
          h₁.card_commonNeighbors_eq_of_not_adj hne₁ hna₁, h₂.card_eq]
        exact hright htop₁ htop₂
      · exact (hna₂ (htop₂ ▸ (top_adj v₁ v₂).mpr hne₂)).elim
    · obtain ⟨rfl, rfl, rfl⟩ := hboth htop₁ htop₂
      rcases hnot with ⟨hne₁, hna₁⟩ | ⟨hne₂, hna₂⟩
      · rw [card_closedCommonFinset_of_not_adj hne₁ hna₁,
          h₁.card_commonNeighbors_eq_of_not_adj hne₁ hna₁, zero_mul]
      · rw [card_closedCommonFinset_of_not_adj hne₂ hna₂,
          h₂.card_commonNeighbors_eq_of_not_adj hne₂ hna₂, mul_zero]

private lemma isPseudoSRGWith_of_eq_top {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htop : G = ⊤) (μ : ℕ) :
    G.IsPseudoSRGWith (Fintype.card V) (Fintype.card V - 1) μ :=
  ⟨rfl, Fintype.card_pos,
    fun v ↦ (G.degree_eq_card_sub_one v).mpr fun w hvw ↦ by rw [htop]; simp [hvw],
    fun v w hne hna ↦ (hna (htop ▸ (top_adj v w).mpr hne)).elim⟩

/-- For any nonempty finite type `V₁` and `(n₂, k₂, μ₂)`-pseudo strongly regular graph `G₂`, the
strong product `(⊤ : SimpleGraph V₁) ⊠ G₂` is
`(Fintype.card V₁ * n₂, Fintype.card V₁ * (k₂ + 1) - 1, Fintype.card V₁ * μ₂)`-pseudo strongly
regular. -/
theorem isPseudoSRGWith_top_strongProd [Nonempty V₁] {n₂ k₂ μ₂ : ℕ}
    (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    ((⊤ : SimpleGraph V₁) ⊠ G₂).IsPseudoSRGWith
      (Fintype.card V₁ * n₂) (Fintype.card V₁ * (k₂ + 1) - 1) (Fintype.card V₁ * μ₂) := by
  have h₁ : (⊤ : SimpleGraph V₁).IsPseudoSRGWith (Fintype.card V₁) (Fintype.card V₁ - 1) 0 :=
    isPseudoSRGWith_top 0
  have hdeg : (Fintype.card V₁ - 1) + k₂ + (Fintype.card V₁ - 1) * k₂ =
      Fintype.card V₁ * (k₂ + 1) - 1 := by
    cases hc : Fintype.card V₁ with
    | zero => exact absurd hc Fintype.card_ne_zero
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hmul : (m + 1) * (k₂ + 1) = m + k₂ + m * k₂ + 1 := by ring
      omega
  rw [← hdeg]
  exact (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
    ⟨fun h ↦ absurd rfl h, fun _ _ ↦ rfl, fun h ↦ absurd rfl h⟩

/-- Complete classification of when `G₁ ⊠ G₂` is pseudo strongly regular on arbitrary nonempty
finite graphs `G₁, G₂`: this holds if and only if either `G₁ = ⊤` and `G₂` is pseudo strongly
regular, `G₂ = ⊤` and `G₁` is pseudo strongly regular, or both `G₁` and `G₂` are pseudo strongly
regular with `μ = 0` (disjoint unions of equal-sized cliques). -/
theorem isPseudoStronglyRegular_strongProd_iff [Nonempty V₁] [Nonempty V₂] :
    (G₁ ⊠ G₂).IsPseudoStronglyRegular ↔
      (G₁ = ⊤ ∧ G₂.IsPseudoStronglyRegular) ∨
      (G₂ = ⊤ ∧ G₁.IsPseudoStronglyRegular) ∨
      ((∃ n₁ k₁, G₁.IsPseudoSRGWith n₁ k₁ 0) ∧ (∃ n₂ k₂, G₂.IsPseudoSRGWith n₂ k₂ 0)) := by
  constructor
  · rintro ⟨n, k, μ, h⟩
    obtain ⟨k₁, k₂, hreg₁, hreg₂, hk⟩ := isRegularOfDegree_factors_of_strongProd h.regular
    by_cases htop₁ : G₁ = ⊤ <;> by_cases htop₂ : G₂ = ⊤
    · exact Or.inl ⟨htop₁, (isPseudoSRGWith_of_eq_top htop₂ 0).isPseudoStronglyRegular⟩
    · obtain ⟨v₁, v₂, hv_ne, hv_na⟩ := ne_top_iff_exists_not_adj.mp htop₂
      obtain ⟨u₀⟩ := ‹Nonempty V₁›
      have hne : (u₀, v₁) ≠ (u₀, v₂) := fun h' ↦ hv_ne (congrArg Prod.snd h')
      have hna : ¬ (G₁ ⊠ G₂).Adj (u₀, v₁) (u₀, v₂) := fun h' ↦ by
        rw [strongProd_adj] at h'
        rcases h'.2.2 with heq | hadj
        · exact hv_ne heq
        · exact hv_na hadj
      have h0 := h.card_commonNeighbors_eq_of_not_adj hne hna
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne hna,
        card_closedCommonFinset_of_top htop₁, card_closedCommonFinset_of_not_adj hv_ne hv_na] at h0
      set μ₂ := Fintype.card (G₂.commonNeighbors v₁ v₂)
      refine Or.inl ⟨htop₁, Fintype.card V₂, k₂, μ₂, rfl, Fintype.card_pos, hreg₂, ?_⟩
      intro w₁ w₂ hw_ne hw_na
      have hne' : (u₀, w₁) ≠ (u₀, w₂) := fun h' ↦ hw_ne (congrArg Prod.snd h')
      have hna' : ¬ (G₁ ⊠ G₂).Adj (u₀, w₁) (u₀, w₂) := fun h' ↦ by
        rw [strongProd_adj] at h'
        rcases h'.2.2 with heq | hadj
        · exact hw_ne heq
        · exact hw_na hadj
      have hw := h.card_commonNeighbors_eq_of_not_adj hne' hna'
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne' hna',
        card_closedCommonFinset_of_top htop₁,
        card_closedCommonFinset_of_not_adj hw_ne hw_na] at hw
      exact Nat.mul_left_cancel Fintype.card_pos (hw.trans h0.symm)
    · obtain ⟨u₁, u₂, hu_ne, hu_na⟩ := ne_top_iff_exists_not_adj.mp htop₁
      obtain ⟨v₀⟩ := ‹Nonempty V₂›
      have hne : (u₁, v₀) ≠ (u₂, v₀) := fun h' ↦ hu_ne (congrArg Prod.fst h')
      have hna : ¬ (G₁ ⊠ G₂).Adj (u₁, v₀) (u₂, v₀) := fun h' ↦ by
        rw [strongProd_adj] at h'
        rcases h'.2.1 with heq | hadj
        · exact hu_ne heq
        · exact hu_na hadj
      have h0 := h.card_commonNeighbors_eq_of_not_adj hne hna
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne hna,
        card_closedCommonFinset_of_not_adj hu_ne hu_na,
        card_closedCommonFinset_of_top htop₂] at h0
      set μ₁ := Fintype.card (G₁.commonNeighbors u₁ u₂)
      refine Or.inr (Or.inl ⟨htop₂, Fintype.card V₁, k₁, μ₁, rfl, Fintype.card_pos, hreg₁, ?_⟩)
      intro w₁ w₂ hw_ne hw_na
      have hne' : (w₁, v₀) ≠ (w₂, v₀) := fun h' ↦ hw_ne (congrArg Prod.fst h')
      have hna' : ¬ (G₁ ⊠ G₂).Adj (w₁, v₀) (w₂, v₀) := fun h' ↦ by
        rw [strongProd_adj] at h'
        rcases h'.2.1 with heq | hadj
        · exact hw_ne heq
        · exact hw_na hadj
      have hw := h.card_commonNeighbors_eq_of_not_adj hne' hna'
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne' hna',
        card_closedCommonFinset_of_not_adj hw_ne hw_na,
        card_closedCommonFinset_of_top htop₂] at hw
      exact Nat.mul_right_cancel Fintype.card_pos (hw.trans h0.symm)
    · obtain ⟨u₁, u₂, hu_ne, hu_na⟩ := ne_top_iff_exists_not_adj.mp htop₁
      obtain ⟨v₁, v₂, hv_ne, hv_na⟩ := ne_top_iff_exists_not_adj.mp htop₂
      have hna_same : ¬ (G₁ ⊠ G₂).Adj (u₁, v₁) (u₁, v₂) := fun h' ↦ by
        rw [strongProd_adj] at h'
        rcases h'.2.2 with heq | hadj
        · exact hv_ne heq
        · exact hv_na hadj
      have hna_both : ¬ (G₁ ⊠ G₂).Adj (u₁, v₁) (u₂, v₂) := fun h' ↦ by
        rw [strongProd_adj] at h'
        rcases h'.2.1 with heq | hadj
        · exact hu_ne heq
        · exact hu_na hadj
      have hne_same : (u₁, v₁) ≠ (u₁, v₂) := fun h' ↦ hv_ne (congrArg Prod.snd h')
      have hne_both : (u₁, v₁) ≠ (u₂, v₂) := fun h' ↦ hu_ne (congrArg Prod.fst h')
      have hc_same := h.card_commonNeighbors_eq_of_not_adj hne_same hna_same
      have hc_both := h.card_commonNeighbors_eq_of_not_adj hne_both hna_both
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne_same hna_same,
        card_closedCommonFinset_self, card_closedCommonFinset_of_not_adj hv_ne hv_na,
        hreg₁ u₁] at hc_same
      rw [card_commonNeighbors_strongProd_of_not_adj_aux hne_both hna_both,
        card_closedCommonFinset_of_not_adj hu_ne hu_na,
        card_closedCommonFinset_of_not_adj hv_ne hv_na] at hc_both
      have hle₁ : Fintype.card (G₁.commonNeighbors u₁ u₂) ≤ k₁ := by
        rw [← hreg₁ u₁]
        exact G₁.card_commonNeighbors_le_degree_left u₁ u₂
      have hμ0 : μ = 0 := by
        have hmul0 : Fintype.card (G₂.commonNeighbors v₁ v₂) = 0 := by nlinarith
        simpa [hmul0] using hc_same.symm
      refine Or.inr (Or.inr ⟨⟨Fintype.card V₁, k₁, rfl, Fintype.card_pos, hreg₁, ?_⟩,
        ⟨Fintype.card V₂, k₂, rfl, Fintype.card_pos, hreg₂, ?_⟩⟩)
      · intro w₁ w₂ hw_ne hw_na
        have hne' : (w₁, v₁) ≠ (w₂, v₁) := fun h' ↦ hw_ne (congrArg Prod.fst h')
        have hna' : ¬ (G₁ ⊠ G₂).Adj (w₁, v₁) (w₂, v₁) := fun h' ↦ by
          rw [strongProd_adj] at h'
          rcases h'.2.1 with heq | hadj
          · exact hw_ne heq
          · exact hw_na hadj
        have hw := h.card_commonNeighbors_eq_of_not_adj hne' hna'
        rw [card_commonNeighbors_strongProd_of_not_adj_aux hne' hna',
          card_closedCommonFinset_of_not_adj hw_ne hw_na, card_closedCommonFinset_self,
          hreg₂ v₁, hμ0] at hw
        exact (Nat.mul_eq_zero.mp hw).resolve_right (Nat.succ_ne_zero _)
      · intro w₁ w₂ hw_ne hw_na
        have hne' : (u₁, w₁) ≠ (u₁, w₂) := fun h' ↦ hw_ne (congrArg Prod.snd h')
        have hna' : ¬ (G₁ ⊠ G₂).Adj (u₁, w₁) (u₁, w₂) := fun h' ↦ by
          rw [strongProd_adj] at h'
          rcases h'.2.2 with heq | hadj
          · exact hw_ne heq
          · exact hw_na hadj
        have hw := h.card_commonNeighbors_eq_of_not_adj hne' hna'
        rw [card_commonNeighbors_strongProd_of_not_adj_aux hne' hna',
          card_closedCommonFinset_self, card_closedCommonFinset_of_not_adj hw_ne hw_na,
          hreg₁ u₁, hμ0] at hw
        exact (Nat.mul_eq_zero.mp hw).resolve_left (Nat.succ_ne_zero _)
  · rintro (⟨htop₁, ⟨n₂, k₂, μ₂, h₂⟩⟩ | ⟨htop₂, ⟨n₁, k₁, μ₁, h₁⟩⟩ | ⟨⟨n₁, k₁, h₁⟩, ⟨n₂, k₂, h₂⟩⟩)
    · have h₁ := isPseudoSRGWith_of_eq_top htop₁ 0
      exact ⟨Fintype.card V₁ * n₂,
        (Fintype.card V₁ - 1) + k₂ + (Fintype.card V₁ - 1) * k₂, Fintype.card V₁ * μ₂,
        (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
          ⟨fun h _ ↦ absurd htop₁ h, fun _ _ ↦ rfl, fun h _ ↦ absurd htop₁ h⟩⟩
    · have h₂ := isPseudoSRGWith_of_eq_top htop₂ 0
      exact ⟨n₁ * Fintype.card V₂, k₁ + (Fintype.card V₂ - 1) + k₁ * (Fintype.card V₂ - 1),
        μ₁ * Fintype.card V₂, (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
          ⟨fun _ h ↦ absurd htop₂ h, fun _ h ↦ absurd htop₂ h, fun _ _ ↦ rfl⟩⟩
    · exact ⟨n₁ * n₂, k₁ + k₂ + k₁ * k₂, 0,
        (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
          ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ mul_zero n₁, fun _ _ ↦ zero_mul n₂⟩⟩

/-- When `G₁` is `(n₁, k₁, μ₁)`-pseudo strongly regular and `G₂` is `(n₂, k₂, μ₂)`-pseudo
strongly regular, `G₁ ⊠ G₂` is pseudo strongly regular if and only if `G₁ = ⊤`, `G₂ = ⊤`, or
`μ₁ = 0 ∧ μ₂ = 0`. -/
theorem isPseudoStronglyRegular_strongProd_iff_of_isPseudoSRGWith {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    (G₁ ⊠ G₂).IsPseudoStronglyRegular ↔ G₁ = ⊤ ∨ G₂ = ⊤ ∨ (μ₁ = 0 ∧ μ₂ = 0) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  constructor
  · rintro ⟨n, k, μ, h⟩
    have hn : n = n₁ * n₂ := by rw [← h.card_eq, Fintype.card_prod, h₁.card_eq, h₂.card_eq]
    have hk : k = k₁ + k₂ + k₁ * k₂ := by
      obtain ⟨u₀⟩ := h₁.nonempty
      obtain ⟨v₀⟩ := h₂.nonempty
      rw [← h.degree_eq (u₀, v₀), (isRegularOfDegree_strongProd h₁.regular h₂.regular) (u₀, v₀)]
    subst hn; subst hk
    obtain ⟨hboth, _, _⟩ := (isPseudoSRGWith_strongProd_iff h₁ h₂).mp h
    by_cases ht₁ : G₁ = ⊤
    · exact Or.inl ht₁
    · by_cases ht₂ : G₂ = ⊤
      · exact Or.inr (Or.inl ht₂)
      · exact Or.inr (Or.inr ⟨(hboth ht₁ ht₂).1, (hboth ht₁ ht₂).2.1⟩)
  · rintro (htop₁ | htop₂ | ⟨rfl, rfl⟩)
    · exact ⟨n₁ * n₂, k₁ + k₂ + k₁ * k₂, n₁ * μ₂,
        (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
          ⟨fun h _ ↦ absurd htop₁ h, fun _ _ ↦ rfl, fun h _ ↦ absurd htop₁ h⟩⟩
    · exact ⟨n₁ * n₂, k₁ + k₂ + k₁ * k₂, μ₁ * n₂,
        (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
          ⟨fun _ h ↦ absurd htop₂ h, fun _ h ↦ absurd htop₂ h, fun _ _ ↦ rfl⟩⟩
    · exact ⟨n₁ * n₂, k₁ + k₂ + k₁ * k₂, 0,
        (isPseudoSRGWith_strongProd_iff h₁ h₂).mpr
          ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ mul_zero n₁, fun _ _ ↦ zero_mul n₂⟩⟩

end PseudoSRGStrongProd

/-! ### 4. Concrete Witnesses and Counterexamples -/

section Witnesses

/-- `K₂ ⊠ K₂` is `(4, 3, 2)`-edge-regular (and equals `⊤` on `Fin 2 × Fin 2`). -/
theorem isEdgeRegularWith_top_two_strongProd_top_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 2))).IsEdgeRegularWith 4 3 2 := by
  have ht : (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 :=
    ⟨rfl, by decide, IsRegularOfDegree.top, fun x y hxy ↦ by
      rw [card_commonNeighbors_top hxy.ne]; decide⟩
  exact (isEdgeRegularWith_strongProd_iff_of_pos ht ht (by decide) (by decide)).mpr
    ⟨rfl, rfl, rfl⟩

/-- `(cycleGraph 4)ᶜ ⊠ (cycleGraph 4)ᶜ` is a non-complete `(16, 3, 2)`-edge-regular strong
product with `0 < k₁` and `0 < k₂`. -/
theorem isEdgeRegularWith_compl_cycleGraph_four_strongProd :
    ((cycleGraph 4)ᶜ ⊠ (cycleGraph 4)ᶜ).IsEdgeRegularWith 16 3 2 := by
  have hp : (cycleGraph 4)ᶜ.IsPseudoSRGWith 4 1 0 := by
    simpa using isEdgeRegularWith_cycleGraph_four.compl_isPseudoSRGWith
  have he : (cycleGraph 4)ᶜ.IsEdgeRegularWith 4 1 0 := by
    simpa using hp.isSRGWith_of_zero.isEdgeRegularWith (by decide)
  exact (isEdgeRegularWith_strongProd_iff_of_pos he he (by decide) (by decide)).mpr
    ⟨rfl, rfl, rfl⟩

/-- `⊥₂ ⊠ K₃` is `(6, 2, 1)`-edge-regular, demonstrating that `0 < k₁` is essential in
`isEdgeRegularWith_strongProd_iff_of_pos`: `⊥₂` is `(2, 0, 0)`-edge-regular and `K₃` is
`(3, 2, 1)`-edge-regular, yet `0 + 2 * 0 + 2 * 2 = 4 ≠ 1` and
`0 * 1 + 2 * 1 + 2 * 0 + 2 = 4 ≠ 1`. -/
theorem isEdgeRegularWith_bot_two_strongProd_top_three :
    ((⊥ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 3))).IsEdgeRegularWith 6 2 1 :=
  isEdgeRegularWith_bot_strongProd isEdgeRegularWith_top_fin_three

/-- Negative witness for edge-regularity of strong products: `K₂ ⊠ C₄` is not edge-regular,
since `0 + 1 * 0 + 2 * 1 = 2 ≠ 4 = 0 + 2 * 0 + 2 * 2`. -/
theorem not_isEdgeRegular_top_two_strongProd_cycleGraph_four :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊠ cycleGraph 4).IsEdgeRegular := by
  have ht : (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 :=
    ⟨rfl, by decide, IsRegularOfDegree.top, fun x y hxy ↦ by
      rw [card_commonNeighbors_top hxy.ne]; decide⟩
  rw [isEdgeRegular_strongProd_iff_of_pos ht isEdgeRegularWith_cycleGraph_four
    (by decide) (by decide)]
  decide

/-- Counterexample 1 to the source remark on pseudo strong regularity of strong products:
`K₂ ⊠ C₅` is a non-complete `(10, 5, 2)`-pseudo strongly regular graph with `μ = 2 > 0`, where
`C₅` has `k₂ = 2` and `μ₂ = 1 ≠ 1 + k₂`. -/
theorem isPseudoSRGWith_top_two_strongProd_cycleGraph_five :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ cycleGraph 5).IsPseudoSRGWith 10 5 2 ∧
      (⊤ : SimpleGraph (Fin 2)) ⊠ cycleGraph 5 ≠ ⊤ := by
  refine ⟨?_, fun htop ↦ ?_⟩
  · simpa using isPseudoSRGWith_top_strongProd (V₁ := Fin 2) isPseudoSRGWith_cycleGraph_five
  · have hadj : ((⊤ : SimpleGraph (Fin 2)) ⊠ cycleGraph 5).Adj (0, 0) (0, 2) :=
      htop ▸ (top_adj ((0 : Fin 2), (0 : Fin 5)) (0, 2)).mpr (by decide)
    exact absurd hadj (by decide)

/-- Counterexample 2 to the source remark on pseudo strong regularity of strong products:
`K₂ ⊠ (cycleGraph 6)ᶜ` is `(12, 7, 4)`-pseudo strongly regular, even though its second factor
`(cycleGraph 6)ᶜ` is not strongly regular. -/
theorem isPseudoSRGWith_top_two_strongProd_compl_cycleGraph_six :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ (cycleGraph 6)ᶜ).IsPseudoSRGWith 12 7 4 ∧
      ¬ (cycleGraph 6)ᶜ.IsStronglyRegular := by
  refine ⟨?_, not_isStronglyRegular_compl_cycleGraph_six⟩
  simpa using isPseudoSRGWith_top_strongProd (V₁ := Fin 2) isPseudoSRGWith_compl_cycleGraph_six

/-- Counterexample 3 to the source remark on pseudo strong regularity of strong products:
`(cycleGraph 4)ᶜ ⊠ (cycleGraph 4)ᶜ` is `(16, 3, 0)`-pseudo strongly regular, even though neither
factor is complete (`≠ ⊤`), neither is edgeless (`≠ ⊥`), and both have `μ = 0`. -/
theorem isPseudoSRGWith_compl_cycleGraph_four_strongProd :
    ((cycleGraph 4)ᶜ ⊠ (cycleGraph 4)ᶜ).IsPseudoSRGWith 16 3 0 ∧
      (cycleGraph 4)ᶜ ≠ ⊤ ∧ (cycleGraph 4)ᶜ ≠ ⊥ := by
  have hp : (cycleGraph 4)ᶜ.IsPseudoSRGWith 4 1 0 := by
    simpa using isEdgeRegularWith_cycleGraph_four.compl_isPseudoSRGWith
  refine ⟨(isPseudoSRGWith_strongProd_iff hp hp).mpr
    ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · have hadj : (cycleGraph 4)ᶜ.Adj 0 1 := htop ▸ (top_adj (0 : Fin 4) 1).mpr (by decide)
    exact absurd hadj (by decide)
  · have hadj : (cycleGraph 4)ᶜ.Adj 0 2 := by decide
    rw [hbot] at hadj
    exact hadj

/-- Complete-factor witness: `K₂ ⊠ K₂` is `(4, 3, 0)`-pseudo strongly regular (and equals `⊤`). -/
theorem isPseudoSRGWith_top_two_strongProd_top_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 4 3 0 := by
  simpa [top_strongProd_top] using isPseudoSRGWith_top (V := Fin 2 × Fin 2) 0

end Witnesses

end Papers.arxiv_2110_02101

