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
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Section 4: Cartesian Product of Edge-Regular and Pseudo Strongly Regular Graphs

Formalization of Section 4 of `main.tex`, treating edge-regularity
and pseudo strong regularity under the Cartesian (box) product `G₁ □ G₂` (`SimpleGraph.boxProd`).

## Main declarations

- **Common-neighbor and degree API**: `isRegularOfDegree_boxProd`,
  `card_commonNeighbors_boxProd_same_fst`, `card_commonNeighbors_boxProd_same_snd`,
  `card_commonNeighbors_boxProd_of_ne`, `card_commonNeighbors_boxProd_of_adj_of_adj`,
  `card_commonNeighbors_boxProd_of_ne_of_not_adj_and`.
- **Edge-regularity of Cartesian products**: `isEdgeRegularWith_boxProd_iff`,
  `isEdgeRegularWith_boxProd_iff_of_pos`, `isEdgeRegularWith_boxProd_of_eq`,
  `isEdgeRegular_boxProd_iff_of_pos`.
- **Pseudo strong regularity of Cartesian products**: `isPseudoSRGWith_boxProd_top_top`,
  `isPseudoSRGWith_boxProd_top_bot`, `isPseudoSRGWith_boxProd_bot_top`,
  `isPseudoSRGWith_boxProd_bot_left`, `isPseudoSRGWith_boxProd_bot_right`,
  `isPseudoStronglyRegular_boxProd_iff`, `isPseudoStronglyRegular_boxProd_iff_of_edgeRegular`,
  `isPseudoStronglyRegular_boxProd_iff_of_pseudoSRG`.
- **Concrete sharpness and counterexample witnesses**:
  `bot_fin_two_boxProd_top_fin_three_isEdgeRegularWith`,
  `top_fin_two_boxProd_top_fin_two_isPseudoSRGWith`,
  `top_fin_two_boxProd_top_fin_three_isPseudoSRGWith`,
  `bot_fin_two_boxProd_bot_fin_two_isPseudoSRGWith`,
  `twoK2_boxProd_bot_fin_two_isPseudoSRGWith`,
  `top_fin_one_boxProd_cycleGraph_five_isPseudoSRGWith`.

## Source correspondence

From Section 4 (`\section{Cartesian product}`) of `main.tex`:
- Theorem `\label{12}`: `isEdgeRegularWith_boxProd_iff`,
  `isEdgeRegularWith_boxProd_iff_of_pos`, `isEdgeRegularWith_boxProd_of_eq`,
  `isEdgeRegular_boxProd_iff_of_pos` (making explicit the edge-existence guards `0 < k₁` and
  `0 < k₂` needed for the forward implication).
- Second theorem in Section 4 (`main.tex` lines 126–128):
  `isPseudoSRGWith_boxProd_top_bot`, `isPseudoSRGWith_boxProd_bot_top` (the positive sufficient
  condition) and the full exact characterization `isPseudoStronglyRegular_boxProd_iff` together
  with the counterexamples `top_fin_two_boxProd_top_fin_two_isPseudoSRGWith`,
  `bot_fin_two_boxProd_bot_fin_two_isPseudoSRGWith`, `twoK2_boxProd_bot_fin_two_isPseudoSRGWith`,
  and `top_fin_one_boxProd_cycleGraph_five_isPseudoSRGWith`.

## Formalization Notes

See `README.md#formalization-notes` for the Cartesian-product pseudo strong regularity
characterization in Section 4 (`main.tex` lines 126–128): the "only if" assertion fails when both
factors are complete graphs of order `≥ 2` (giving `μ = 2`), when both factors are totally
disconnected of order `≥ 2` (giving `μ = 0`), or when one factor is totally disconnected of order
`≥ 2` and the other is a disjoint union of cliques (such as `2 K_2`).
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Degree and Common-Neighbor API for `boxProd` -/

section CommonNeighbors

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private def commonNeighborsBoxProdSameFstEquiv (u : V₁) {v₁ v₂ : V₂} (hne : v₁ ≠ v₂) :
    (G₁ □ G₂).commonNeighbors (u, v₁) (u, v₂) ≃ G₂.commonNeighbors v₁ v₂ where
  toFun p :=
    ⟨p.1.2, by
      have hp := p.2
      simp only [mem_commonNeighbors, boxProd_adj] at hp
      rcases hp.1 with ⟨hG, hv⟩ | ⟨hH₁, hu⟩
      · exfalso
        rcases hp.2 with ⟨_, hv'⟩ | ⟨_, hu'⟩
        · exact hne (hv.trans hv'.symm)
        · rw [← hu'] at hG
          exact G₁.loopless.irrefl u hG
      · rcases hp.2 with ⟨hG', _⟩ | ⟨hH₂, _⟩
        · rw [← hu] at hG'
          exact absurd hG' (G₁.loopless.irrefl u)
        · exact ⟨hH₁, hH₂⟩⟩
  invFun y :=
    ⟨(u, y.1), ⟨Or.inr ⟨y.2.1, rfl⟩, Or.inr ⟨y.2.2, rfl⟩⟩⟩
  left_inv p := by
    ext
    · have hp := p.2
      simp only [mem_commonNeighbors, boxProd_adj] at hp
      rcases hp.1 with ⟨hG, hv⟩ | ⟨_, hu⟩
      · exfalso
        rcases hp.2 with ⟨_, hv'⟩ | ⟨_, hu'⟩
        · exact hne (hv.trans hv'.symm)
        · rw [← hu'] at hG
          exact G₁.loopless.irrefl u hG
      · exact hu
    · rfl
  right_inv _ := rfl

private def commonNeighborsBoxProdSameSndEquiv {u₁ u₂ : V₁} (v : V₂) (hne : u₁ ≠ u₂) :
    (G₁ □ G₂).commonNeighbors (u₁, v) (u₂, v) ≃ G₁.commonNeighbors u₁ u₂ where
  toFun p :=
    ⟨p.1.1, by
      have hp := p.2
      simp only [mem_commonNeighbors, boxProd_adj] at hp
      rcases hp.1 with ⟨hG₁, hv⟩ | ⟨hH, hu⟩
      · rcases hp.2 with ⟨hG₂, _⟩ | ⟨hH', _⟩
        · exact ⟨hG₁, hG₂⟩
        · rw [← hv] at hH'
          exact absurd hH' (G₂.loopless.irrefl v)
      · exfalso
        rcases hp.2 with ⟨_, hv'⟩ | ⟨_, hu'⟩
        · rw [← hv'] at hH
          exact G₂.loopless.irrefl v hH
        · exact hne (hu.trans hu'.symm)⟩
  invFun x :=
    ⟨(x.1, v), ⟨Or.inl ⟨x.2.1, rfl⟩, Or.inl ⟨x.2.2, rfl⟩⟩⟩
  left_inv p := by
    ext
    · rfl
    · have hp := p.2
      simp only [mem_commonNeighbors, boxProd_adj] at hp
      rcases hp.1 with ⟨_, hv⟩ | ⟨hH, hu⟩
      · exact hv
      · exfalso
        rcases hp.2 with ⟨_, hv'⟩ | ⟨_, hu'⟩
        · rw [← hv'] at hH
          exact G₂.loopless.irrefl v hH
        · exact hne (hu.trans hu'.symm)
  right_inv _ := rfl

private noncomputable def commonNeighborsBoxProdNeEquiv {u₁ u₂ : V₁} {v₁ v₂ : V₂}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) (hG : G₁.Adj u₁ u₂) (hH : G₂.Adj v₁ v₂) :
    (G₁ □ G₂).commonNeighbors (u₁, v₁) (u₂, v₂) ≃ Bool where
  toFun p :=
    let _ := Classical.dec (p.1.1 = u₁)
    if p.1.1 = u₁ then true else false
  invFun b :=
    if b then
      ⟨(u₁, v₂), ⟨Or.inr ⟨hH, rfl⟩, Or.inl ⟨hG.symm, rfl⟩⟩⟩
    else
      ⟨(u₂, v₁), ⟨Or.inl ⟨hG, rfl⟩, Or.inr ⟨hH.symm, rfl⟩⟩⟩
  left_inv p := by
    classical
    have hp := p.2
    simp only [mem_commonNeighbors, boxProd_adj] at hp
    rcases hp.1 with ⟨_, h₁⟩ | ⟨_, h₁⟩ <;> rcases hp.2 with ⟨_, h₂⟩ | ⟨_, h₂⟩
    · exact absurd (h₁.trans h₂.symm) hv
    · ext
      · simp [h₂.symm, hu.symm]
      · simp [h₁.symm, h₂.symm, hu.symm]
    · ext
      · simp [h₁.symm]
      · simp [h₁.symm, h₂.symm]
    · exact absurd (h₁.trans h₂.symm) hu
  right_inv b := by
    classical
    cases b <;> simp [hu.symm]

/-- Every Cartesian product of a `k₁`-regular graph and a `k₂`-regular graph is
`(k₁ + k₂)`-regular. -/
theorem isRegularOfDegree_boxProd [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁ □ G₂).IsRegularOfDegree (k₁ + k₂) := fun x ↦ by
  rw [degree_boxProd, h₁ x.1, h₂ x.2]

/-- In `G₁ □ G₂`, distinct vertices `(u, v₁)` and `(u, v₂)` in the same column share the same
number of common neighbors as `v₁` and `v₂` in `G₂`. -/
theorem card_commonNeighbors_boxProd_same_fst [Fintype V₁] [Fintype V₂]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]
    (u : V₁) {v₁ v₂ : V₂} (hne : v₁ ≠ v₂) :
    Fintype.card ((G₁ □ G₂).commonNeighbors (u, v₁) (u, v₂)) =
      Fintype.card (G₂.commonNeighbors v₁ v₂) :=
  Fintype.card_congr (commonNeighborsBoxProdSameFstEquiv u hne)

/-- In `G₁ □ G₂`, distinct vertices `(u₁, v)` and `(u₂, v)` in the same row share the same number
of common neighbors as `u₁` and `u₂` in `G₁`. -/
theorem card_commonNeighbors_boxProd_same_snd [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel (G₁ □ G₂).Adj]
    {u₁ u₂ : V₁} (v : V₂) (hne : u₁ ≠ u₂) :
    Fintype.card ((G₁ □ G₂).commonNeighbors (u₁, v) (u₂, v)) =
      Fintype.card (G₁.commonNeighbors u₁ u₂) :=
  Fintype.card_congr (commonNeighborsBoxProdSameSndEquiv v hne)

/-- In `G₁ □ G₂`, if `u₁ ≠ u₂` and `v₁ ≠ v₂`, then `(u₁, v₁)` and `(u₂, v₂)` have `2` common
neighbors when `G₁.Adj u₁ u₂ ∧ G₂.Adj v₁ v₂`, and `0` common neighbors otherwise. -/
theorem card_commonNeighbors_boxProd_of_ne [Fintype V₁] [Fintype V₂] [DecidableRel (G₁ □ G₂).Adj]
    {u₁ u₂ : V₁} {v₁ v₂ : V₂} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    Fintype.card ((G₁ □ G₂).commonNeighbors (u₁, v₁) (u₂, v₂)) =
      let _ := Classical.dec (G₁.Adj u₁ u₂ ∧ G₂.Adj v₁ v₂)
      if G₁.Adj u₁ u₂ ∧ G₂.Adj v₁ v₂ then 2 else 0 := by
  classical
  split_ifs with hadj
  · exact (Fintype.card_congr (commonNeighborsBoxProdNeEquiv hu hv hadj.1 hadj.2)).trans
      Fintype.card_bool
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
    simp only [mem_commonNeighbors, boxProd_adj] at hxy
    rcases hxy.1 with ⟨hG₁, hy₁⟩ | ⟨hH₁, hx₁⟩ <;>
      rcases hxy.2 with ⟨hG₂, hy₂⟩ | ⟨hH₂, hx₂⟩
    · exact hv (hy₁.trans hy₂.symm)
    · exact hadj ⟨hx₂ ▸ hG₁, (hy₁ ▸ hH₂).symm⟩
    · exact hadj ⟨(hx₁ ▸ hG₂).symm, hy₂ ▸ hH₁⟩
    · exact hu (hx₁.trans hx₂.symm)

/-- If `G₁.Adj u₁ u₂` and `G₂.Adj v₁ v₂`, then `(u₁, v₁)` and `(u₂, v₂)` have `2` common neighbors
in `G₁ □ G₂`. -/
theorem card_commonNeighbors_boxProd_of_adj_of_adj [Fintype V₁] [Fintype V₂]
    [DecidableRel (G₁ □ G₂).Adj] {u₁ u₂ : V₁} {v₁ v₂ : V₂}
    (hG : G₁.Adj u₁ u₂) (hH : G₂.Adj v₁ v₂) :
    Fintype.card ((G₁ □ G₂).commonNeighbors (u₁, v₁) (u₂, v₂)) = 2 := by
  classical
  rw [card_commonNeighbors_boxProd_of_ne hG.ne hH.ne]
  simp [hG, hH]

/-- If `u₁ ≠ u₂`, `v₁ ≠ v₂`, and `¬ (G₁.Adj u₁ u₂ ∧ G₂.Adj v₁ v₂)`, then `(u₁, v₁)` and
`(u₂, v₂)` have `0` common neighbors in `G₁ □ G₂`. -/
theorem card_commonNeighbors_boxProd_of_ne_of_not_adj_and [Fintype V₁] [Fintype V₂]
    [DecidableRel (G₁ □ G₂).Adj] {u₁ u₂ : V₁} {v₁ v₂ : V₂} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (hna : ¬ (G₁.Adj u₁ u₂ ∧ G₂.Adj v₁ v₂)) :
    Fintype.card ((G₁ □ G₂).commonNeighbors (u₁, v₁) (u₂, v₂)) = 0 := by
  classical
  rw [card_commonNeighbors_boxProd_of_ne hu hv]
  simp [hna]

end CommonNeighbors

/-! ### 2. Edge-Regularity of Cartesian Products -/

section EdgeRegularBoxProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]

private lemma exists_adj_of_isRegularOfDegree_pos [Nonempty V₁] {k : ℕ}
    (hreg : G₁.IsRegularOfDegree k) (hk : 0 < k) : ∃ u₁ u₂ : V₁, G₁.Adj u₁ u₂ := by
  obtain ⟨u₁⟩ := ‹Nonempty V₁›
  obtain ⟨u₂, hadj⟩ := (G₁.degree_pos_iff_exists_adj u₁).mp (by rw [hreg u₁]; exact hk)
  exact ⟨u₁, u₂, hadj⟩

/-- Exact characterization of `(n₁ * n₂, k₁ + k₂, l)`-edge-regularity of `G₁ □ G₂` for two
edge-regular graphs `G₁` and `G₂`, valid for all degrees including `k₁ = 0` or `k₂ = 0`. -/
theorem isEdgeRegularWith_boxProd_iff {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁ □ G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ + k₂) l ↔
      (0 < k₁ → l₁ = l) ∧ (0 < k₂ → l₂ = l) := by
  refine ⟨fun h ↦ ⟨fun hk₁ ↦ ?_, fun hk₂ ↦ ?_⟩, fun ⟨hl₁, hl₂⟩ ↦ ?_⟩
  · have _ : Nonempty V₁ := h₁.nonempty
    obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁.regular hk₁
    obtain ⟨v⟩ := h₂.nonempty
    have hcard :=
      h.card_commonNeighbors_eq (boxProd_adj_left.mpr hu : (G₁ □ G₂).Adj (u₁, v) (u₂, v))
    rw [card_commonNeighbors_boxProd_same_snd v hu.ne, h₁.card_commonNeighbors_eq hu] at hcard
    exact hcard
  · have _ : Nonempty V₂ := h₂.nonempty
    obtain ⟨v₁, v₂, hv⟩ := exists_adj_of_isRegularOfDegree_pos h₂.regular hk₂
    obtain ⟨u⟩ := h₁.nonempty
    have hcard :=
      h.card_commonNeighbors_eq (boxProd_adj_right.mpr hv : (G₁ □ G₂).Adj (u, v₁) (u, v₂))
    rw [card_commonNeighbors_boxProd_same_fst u hv.ne, h₂.card_commonNeighbors_eq hv] at hcard
    exact hcard
  · refine isEdgeRegularWith_iff.mpr
      ⟨by rw [Fintype.card_prod, h₁.card_eq, h₂.card_eq], Nat.mul_pos h₁.pos h₂.pos,
        fun x ↦ by rw [degree_boxProd, h₁.degree_eq x.1, h₂.degree_eq x.2], fun x y hxy ↦ ?_⟩
    rcases x with ⟨u₁, v₁⟩
    rcases y with ⟨u₂, v₂⟩
    rcases boxProd_adj.mp hxy with ⟨hG, hv⟩ | ⟨hH, hu⟩
    · dsimp only at hG hv
      subst hv
      have hk₁ : 0 < k₁ := by rw [← h₁.degree_eq u₁]; exact hG.degree_pos_left
      rw [card_commonNeighbors_boxProd_same_snd v₁ hG.ne, h₁.card_commonNeighbors_eq hG, hl₁ hk₁]
    · dsimp only at hH hu
      subst hu
      have hk₂ : 0 < k₂ := by rw [← h₂.degree_eq v₁]; exact hH.degree_pos_left
      rw [card_commonNeighbors_boxProd_same_fst u₁ hH.ne, h₂.card_commonNeighbors_eq hH, hl₂ hk₂]

/-- When both edge-regular factors `G₁` and `G₂` have positive degree (`0 < k₁` and `0 < k₂`),
`G₁ □ G₂` is `(n₁ * n₂, k₁ + k₂, l)`-edge-regular if and only if `l₁ = l` and `l₂ = l`. -/
theorem isEdgeRegularWith_boxProd_iff_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁ □ G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ + k₂) l ↔ l₁ = l ∧ l₂ = l := by
  rw [isEdgeRegularWith_boxProd_iff h₁ h₂]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨hL hk₁, hR hk₂⟩, fun ⟨hL, hR⟩ ↦ ⟨fun _ ↦ hL, fun _ ↦ hR⟩⟩

/-- Unconditionally, the Cartesian product of an `(n₁, k₁, l)`-edge-regular graph and an
`(n₂, k₂, l)`-edge-regular graph is `(n₁ * n₂, k₁ + k₂, l)`-edge-regular. -/
theorem isEdgeRegularWith_boxProd_of_eq {n₁ k₁ n₂ k₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l) :
    (G₁ □ G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ + k₂) l :=
  (isEdgeRegularWith_boxProd_iff h₁ h₂).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- When both edge-regular factors have positive degree, `G₁ □ G₂` is edge-regular if and only
if `l₁ = l₂`. -/
theorem isEdgeRegular_boxProd_iff_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁ □ G₂).IsEdgeRegular ↔ l₁ = l₂ := by
  refine ⟨fun ⟨n, k, l, h⟩ ↦ ?_, fun hl ↦ ?_⟩
  · have _ : Nonempty V₁ := h₁.nonempty
    have _ : Nonempty V₂ := h₂.nonempty
    have hn : n = n₁ * n₂ := by rw [← h.card_eq, Fintype.card_prod, h₁.card_eq, h₂.card_eq]
    have hk : k = k₁ + k₂ := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (V₁ × V₂))
      rw [← h.degree_eq x, degree_boxProd, h₁.degree_eq x.1, h₂.degree_eq x.2]
    subst hn
    subst hk
    obtain ⟨hl₁, hl₂⟩ := (isEdgeRegularWith_boxProd_iff_of_pos h₁ h₂ hk₁ hk₂).mp h
    exact hl₁.trans hl₂.symm
  · subst hl
    exact (isEdgeRegularWith_boxProd_of_eq h₁ h₂).isEdgeRegular

end EdgeRegularBoxProd

/-! ### 3. Pseudo Strong Regularity of Cartesian Products -/

section PseudoSRGBoxProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- For nonempty finite vertex types `V₁` and `V₂`, `(⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)`
is pseudo strongly regular with `μ = 2`. -/
theorem isPseudoSRGWith_boxProd_top_top [Nonempty V₁] [Nonempty V₂]
    [DecidableRel ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).Adj] :
    ((⊤ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).IsPseudoSRGWith
      (Fintype.card V₁ * Fintype.card V₂) (Fintype.card V₁ - 1 + (Fintype.card V₂ - 1)) 2 := by
  classical
  refine ⟨Fintype.card_prod V₁ V₂, Nat.mul_pos Fintype.card_pos Fintype.card_pos,
    fun x ↦ by rw [degree_boxProd, IsRegularOfDegree.top x.1, IsRegularOfDegree.top x.2], ?_⟩
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
  have hu : u₁ ≠ u₂ := by
    rintro rfl
    exact hna (boxProd_adj_right.mpr ((top_adj v₁ v₂).mpr fun hv ↦ hne (congrArg (u₁, ·) hv)))
  have hv : v₁ ≠ v₂ := by
    rintro rfl
    exact hna (boxProd_adj_left.mpr ((top_adj u₁ u₂).mpr hu))
  exact card_commonNeighbors_boxProd_of_adj_of_adj ((top_adj u₁ u₂).mpr hu) ((top_adj v₁ v₂).mpr hv)

/-- For nonempty finite vertex types `V₁` and `V₂`, `(⊤ : SimpleGraph V₁) □ (⊥ : SimpleGraph V₂)`
is pseudo strongly regular with `μ = 0`. -/
theorem isPseudoSRGWith_boxProd_top_bot [Nonempty V₁] [Nonempty V₂]
    [DecidableRel ((⊤ : SimpleGraph V₁) □ (⊥ : SimpleGraph V₂)).Adj] :
    ((⊤ : SimpleGraph V₁) □ (⊥ : SimpleGraph V₂)).IsPseudoSRGWith
      (Fintype.card V₁ * Fintype.card V₂) (Fintype.card V₁ - 1) 0 := by
  classical
  refine ⟨Fintype.card_prod V₁ V₂, Nat.mul_pos Fintype.card_pos Fintype.card_pos, ?_, ?_⟩
  · intro x
    rw [degree_boxProd, IsRegularOfDegree.top x.1, IsRegularOfDegree.bot x.2, add_zero]
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
    by_cases hv : v₁ = v₂
    · subst hv
      have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg (·, v₁) h)
      exact absurd (boxProd_adj_left.mpr ((top_adj u₁ u₂).mpr hu)) hna
    · by_cases hu : u₁ = u₂
      · subst hu
        rw [card_commonNeighbors_boxProd_same_fst u₁ hv, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.1⟩
      · exact card_commonNeighbors_boxProd_of_ne_of_not_adj_and hu hv (fun ⟨_, h⟩ ↦ h)

/-- For nonempty finite vertex types `V₁` and `V₂`, `(⊥ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)`
is pseudo strongly regular with `μ = 0`. -/
theorem isPseudoSRGWith_boxProd_bot_top [Nonempty V₁] [Nonempty V₂]
    [DecidableRel ((⊥ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).Adj] :
    ((⊥ : SimpleGraph V₁) □ (⊤ : SimpleGraph V₂)).IsPseudoSRGWith
      (Fintype.card V₁ * Fintype.card V₂) (Fintype.card V₂ - 1) 0 := by
  classical
  refine ⟨Fintype.card_prod V₁ V₂, Nat.mul_pos Fintype.card_pos Fintype.card_pos, ?_, ?_⟩
  · intro x
    rw [degree_boxProd, IsRegularOfDegree.bot x.1, IsRegularOfDegree.top x.2, zero_add]
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun h ↦ hne (congrArg (u₁, ·) h)
      exact absurd (boxProd_adj_right.mpr ((top_adj v₁ v₂).mpr hv)) hna
    · by_cases hv : v₁ = v₂
      · subst hv
        rw [card_commonNeighbors_boxProd_same_snd v₁ hu, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.1⟩
      · exact card_commonNeighbors_boxProd_of_ne_of_not_adj_and hu hv (fun ⟨h, _⟩ ↦ h)

/-- If `V₁` is nonempty and `G₂` is `(n₂, k₂, 0)`-pseudo strongly regular, then
`(⊥ : SimpleGraph V₁) □ G₂` is `(Fintype.card V₁ * n₂, k₂, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_boxProd_bot_left [Nonempty V₁] [DecidableRel G₂.Adj]
    [DecidableRel ((⊥ : SimpleGraph V₁) □ G₂).Adj] {n₂ k₂ : ℕ}
    (h₂ : G₂.IsPseudoSRGWith n₂ k₂ 0) :
    ((⊥ : SimpleGraph V₁) □ G₂).IsPseudoSRGWith (Fintype.card V₁ * n₂) k₂ 0 := by
  classical
  refine ⟨by rw [Fintype.card_prod, h₂.card_eq], Nat.mul_pos Fintype.card_pos h₂.pos, ?_, ?_⟩
  · intro x
    rw [degree_boxProd, IsRegularOfDegree.bot x.1, h₂.degree_eq x.2, zero_add]
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun h ↦ hne (congrArg (u₁, ·) h)
      rw [card_commonNeighbors_boxProd_same_fst u₁ hv]
      exact h₂.card_commonNeighbors_eq_of_not_adj hv (fun h ↦ hna (boxProd_adj_right.mpr h))
    · by_cases hv : v₁ = v₂
      · subst hv
        rw [card_commonNeighbors_boxProd_same_snd v₁ hu, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.1⟩
      · exact card_commonNeighbors_boxProd_of_ne_of_not_adj_and hu hv (fun ⟨h, _⟩ ↦ h)

/-- If `V₂` is nonempty and `G₁` is `(n₁, k₁, 0)`-pseudo strongly regular, then
`G₁ □ (⊥ : SimpleGraph V₂)` is `(n₁ * Fintype.card V₂, k₁, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_boxProd_bot_right [Nonempty V₂] [DecidableRel G₁.Adj]
    [DecidableRel (G₁ □ (⊥ : SimpleGraph V₂)).Adj] {n₁ k₁ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ 0) :
    (G₁ □ (⊥ : SimpleGraph V₂)).IsPseudoSRGWith (n₁ * Fintype.card V₂) k₁ 0 := by
  classical
  refine ⟨by rw [Fintype.card_prod, h₁.card_eq], Nat.mul_pos h₁.pos Fintype.card_pos, ?_, ?_⟩
  · intro x
    rw [degree_boxProd, h₁.degree_eq x.1, IsRegularOfDegree.bot x.2, add_zero]
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
    by_cases hv : v₁ = v₂
    · subst hv
      have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg (·, v₁) h)
      rw [card_commonNeighbors_boxProd_same_snd v₁ hu]
      exact h₁.card_commonNeighbors_eq_of_not_adj hu (fun h ↦ hna (boxProd_adj_left.mpr h))
    · by_cases hu : u₁ = u₂
      · subst hu
        rw [card_commonNeighbors_boxProd_same_fst u₁ hv, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.1⟩
      · exact card_commonNeighbors_boxProd_of_ne_of_not_adj_and hu hv (fun ⟨_, h⟩ ↦ h)

private lemma eq_bot_of_isRegularOfDegree_zero [DecidableRel G₁.Adj]
    (hreg : G₁.IsRegularOfDegree 0) : G₁ = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  have hpos : 0 < G₁.degree u := huv.degree_pos_left
  rw [hreg u] at hpos
  omega

private lemma isPseudoSRGWith_zero_of_boxProd_bot_left [DecidableRel G₂.Adj]
    [DecidableRel (G₁ □ G₂).Adj] {n k μ : ℕ} (hbot : G₁ = ⊥) (hcard : 2 ≤ Fintype.card V₁)
    (h : (G₁ □ G₂).IsPseudoSRGWith n k μ) {k₂ : ℕ} (hreg₂ : G₂.IsRegularOfDegree k₂) :
    G₂.IsPseudoSRGWith (Fintype.card V₂) k₂ 0 := by
  classical
  obtain ⟨u₁, u₂, hu⟩ := Fintype.one_lt_card_iff.mp hcard
  have _ : Nonempty V₂ := ⟨h.nonempty.some.2⟩
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  have hμ : μ = 0 := by
    have hna : ¬ (G₁ □ G₂).Adj (u₁, v₀) (u₂, v₀) := by
      simp [boxProd_adj, hbot]
    have hcnt := h.card_commonNeighbors_eq_of_not_adj (fun heq ↦ hu (congrArg Prod.fst heq)) hna
    rw [card_commonNeighbors_boxProd_same_snd v₀ hu] at hcnt
    have hzero : @Fintype.card ((⊥ : SimpleGraph V₁).commonNeighbors u₁ u₂)
        (Subtype.fintype _) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hmem⟩ ↦ hmem.1⟩
    exact hcnt.symm.trans (by subst hbot; convert hzero)
  refine ⟨rfl, Fintype.card_pos_iff.mpr ⟨v₀⟩, hreg₂, fun v₁ v₂ hne hna ↦ ?_⟩
  have hna' : ¬ (G₁ □ G₂).Adj (u₁, v₁) (u₁, v₂) := fun hadj ↦
    hna (boxProd_adj_right.mp hadj)
  have hcnt := h.card_commonNeighbors_eq_of_not_adj (fun heq ↦ hne (congrArg Prod.snd heq)) hna'
  rw [card_commonNeighbors_boxProd_same_fst u₁ hne, hμ] at hcnt
  exact hcnt

private lemma isPseudoStronglyRegular_boxProd_of_card_one_left
    [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]
    (hc : Fintype.card V₁ = 1) (hG₂ : G₂.IsPseudoStronglyRegular) :
    (G₁ □ G₂).IsPseudoStronglyRegular := by
  classical
  have hsub : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hne : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  let _ : Unique V₁ := ⟨⟨Classical.arbitrary V₁⟩, fun a ↦ Subsingleton.elim a _⟩
  let φ : G₁ □ G₂ ≃g G₂ :=
    { toEquiv := Equiv.uniqueProd V₂ V₁
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨u₁, v₁⟩
        rcases y with ⟨u₂, v₂⟩
        obtain rfl : u₁ = u₂ := Subsingleton.elim u₁ u₂
        simp }
  obtain ⟨n₂, k₂, μ₂, h₂⟩ := hG₂
  exact (φ.isPseudoSRGWith_iff.mpr h₂).isPseudoStronglyRegular

private lemma isPseudoStronglyRegular_boxProd_of_card_one_right
    [DecidableRel G₁.Adj] [DecidableRel (G₁ □ G₂).Adj]
    (hc : Fintype.card V₂ = 1) (hG₁ : G₁.IsPseudoStronglyRegular) :
    (G₁ □ G₂).IsPseudoStronglyRegular := by
  classical
  have hsub : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hne : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
  let _ : Unique V₂ := ⟨⟨Classical.arbitrary V₂⟩, fun a ↦ Subsingleton.elim a _⟩
  let φ : G₁ □ G₂ ≃g G₁ :=
    { toEquiv := Equiv.prodUnique V₁ V₂
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨u₁, v₁⟩
        rcases y with ⟨u₂, v₂⟩
        obtain rfl : v₁ = v₂ := Subsingleton.elim v₁ v₂
        simp }
  obtain ⟨n₁, k₁, μ₁, h₁⟩ := hG₁
  exact (φ.isPseudoSRGWith_iff.mpr h₁).isPseudoStronglyRegular

/-- Complete characterization of when the Cartesian product `G₁ □ G₂` of two nonempty finite
regular graphs is pseudo strongly regular. -/
theorem isPseudoStronglyRegular_boxProd_iff [Nonempty V₁] [Nonempty V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj] {k₁ k₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁ □ G₂).IsPseudoStronglyRegular ↔
      (G₁ = ⊤ ∧ G₂ = ⊤) ∨
        (Fintype.card V₁ = 1 ∧ G₂.IsPseudoStronglyRegular) ∨
        (Fintype.card V₂ = 1 ∧ G₁.IsPseudoStronglyRegular) ∨
        (G₁ = ⊥ ∧ G₂.IsPseudoSRGWith (Fintype.card V₂) k₂ 0) ∨
        (G₂ = ⊥ ∧ G₁.IsPseudoSRGWith (Fintype.card V₁) k₁ 0) := by
  classical
  refine ⟨fun ⟨n, k, μ, h⟩ ↦ ?_, ?_⟩
  · by_cases hk₁ : k₁ = 0
    · have hbot₁ : G₁ = ⊥ := eq_bot_of_isRegularOfDegree_zero (hk₁ ▸ h₁)
      by_cases hc₁ : Fintype.card V₁ = 1
      · refine Or.inr (Or.inl ⟨hc₁, ?_⟩)
        have hsub : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        let _ : Unique V₁ := ⟨⟨Classical.arbitrary V₁⟩, fun a ↦ Subsingleton.elim a _⟩
        let φ : G₁ □ G₂ ≃g G₂ :=
          { toEquiv := Equiv.uniqueProd V₂ V₁
            map_rel_iff' := fun {x y} ↦ by
              rcases x with ⟨u₁, v₁⟩
              rcases y with ⟨u₂, v₂⟩
              obtain rfl : u₁ = u₂ := Subsingleton.elim u₁ u₂
              simp }
        exact (φ.isPseudoSRGWith_iff.mp h).isPseudoStronglyRegular
      · have hc2 : 2 ≤ Fintype.card V₁ := by have := Fintype.card_pos (α := V₁); omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbot₁,
          isPseudoSRGWith_zero_of_boxProd_bot_left hbot₁ hc2 h h₂⟩)))
    · by_cases hk₂ : k₂ = 0
      · have hbot₂ : G₂ = ⊥ := eq_bot_of_isRegularOfDegree_zero (hk₂ ▸ h₂)
        by_cases hc₂ : Fintype.card V₂ = 1
        · refine Or.inr (Or.inr (Or.inl ⟨hc₂, ?_⟩))
          have hsub : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          let _ : Unique V₂ := ⟨⟨Classical.arbitrary V₂⟩, fun a ↦ Subsingleton.elim a _⟩
          let φ : G₁ □ G₂ ≃g G₁ :=
            { toEquiv := Equiv.prodUnique V₁ V₂
              map_rel_iff' := fun {x y} ↦ by
                rcases x with ⟨u₁, v₁⟩
                rcases y with ⟨u₂, v₂⟩
                obtain rfl : v₁ = v₂ := Subsingleton.elim v₁ v₂
                simp }
          exact (φ.isPseudoSRGWith_iff.mp h).isPseudoStronglyRegular
        · have hc2 : 2 ≤ Fintype.card V₂ := by have := Fintype.card_pos (α := V₂); omega
          have h' : (G₂ □ G₁).IsPseudoSRGWith n k μ := (G₁.boxProdComm G₂).isPseudoSRGWith_iff.mp h
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hbot₂,
            isPseudoSRGWith_zero_of_boxProd_bot_left hbot₂ hc2 h' h₁⟩)))
      · obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁ (Nat.pos_of_ne_zero hk₁)
        obtain ⟨v₁, v₂, hv⟩ := exists_adj_of_isRegularOfDegree_pos h₂ (Nat.pos_of_ne_zero hk₂)
        have hna : ¬ (G₁ □ G₂).Adj (u₁, v₁) (u₂, v₂) := by
          simp [boxProd_adj, hu.ne, hv.ne]
        have hμ2 : μ = 2 := by
          have hcnt := h.card_commonNeighbors_eq_of_not_adj
            (fun heq ↦ hu.ne (congrArg Prod.fst heq)) hna
          rw [card_commonNeighbors_boxProd_of_adj_of_adj hu hv] at hcnt
          exact hcnt.symm
        refine Or.inl ⟨?_, ?_⟩
        · by_contra htop₁
          obtain ⟨a₁, a₂, ha, hna₁⟩ := ne_top_iff_exists_not_adj.mp htop₁
          have hna' : ¬ (G₁ □ G₂).Adj (a₁, v₁) (a₂, v₂) := by
            simp [boxProd_adj, ha, hv.ne]
          have hcnt := h.card_commonNeighbors_eq_of_not_adj
            (fun heq ↦ ha (congrArg Prod.fst heq)) hna'
          rw [card_commonNeighbors_boxProd_of_ne_of_not_adj_and ha hv.ne (fun ⟨h', _⟩ ↦ hna₁ h'),
            hμ2] at hcnt
          omega
        · by_contra htop₂
          obtain ⟨b₁, b₂, hb, hna₂⟩ := ne_top_iff_exists_not_adj.mp htop₂
          have hna' : ¬ (G₁ □ G₂).Adj (u₁, b₁) (u₂, b₂) := by
            simp [boxProd_adj, hu.ne, hb]
          have hcnt := h.card_commonNeighbors_eq_of_not_adj
            (fun heq ↦ hu.ne (congrArg Prod.fst heq)) hna'
          rw [card_commonNeighbors_boxProd_of_ne_of_not_adj_and hu.ne hb (fun ⟨_, h'⟩ ↦ hna₂ h'),
            hμ2] at hcnt
          omega
  · rintro (⟨rfl, rfl⟩ | ⟨hc₁, hG₂⟩ | ⟨hc₂, hG₁⟩ | ⟨rfl, hG₂⟩ | ⟨rfl, hG₁⟩)
    · exact isPseudoSRGWith_boxProd_top_top.isPseudoStronglyRegular
    · exact isPseudoStronglyRegular_boxProd_of_card_one_left hc₁ hG₂
    · exact isPseudoStronglyRegular_boxProd_of_card_one_right hc₂ hG₁
    · exact (isPseudoSRGWith_boxProd_bot_left hG₂).isPseudoStronglyRegular
    · exact (isPseudoSRGWith_boxProd_bot_right hG₁).isPseudoStronglyRegular

/-- Specialization of `isPseudoStronglyRegular_boxProd_iff` to two edge-regular graphs. -/
theorem isPseudoStronglyRegular_boxProd_iff_of_edgeRegular [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj] {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁ □ G₂).IsPseudoStronglyRegular ↔
      (G₁ = ⊤ ∧ G₂ = ⊤) ∨
        (Fintype.card V₁ = 1 ∧ G₂.IsPseudoStronglyRegular) ∨
        (Fintype.card V₂ = 1 ∧ G₁.IsPseudoStronglyRegular) ∨
        (G₁ = ⊥ ∧ G₂.IsPseudoSRGWith (Fintype.card V₂) k₂ 0) ∨
        (G₂ = ⊥ ∧ G₁.IsPseudoSRGWith (Fintype.card V₁) k₁ 0) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  exact isPseudoStronglyRegular_boxProd_iff h₁.regular h₂.regular

/-- Specialization of `isPseudoStronglyRegular_boxProd_iff` to two pseudo strongly regular
graphs. -/
theorem isPseudoStronglyRegular_boxProd_iff_of_pseudoSRG [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj] {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    (G₁ □ G₂).IsPseudoStronglyRegular ↔
      (G₁ = ⊤ ∧ G₂ = ⊤) ∨
        (Fintype.card V₁ = 1 ∧ G₂.IsPseudoStronglyRegular) ∨
        (Fintype.card V₂ = 1 ∧ G₁.IsPseudoStronglyRegular) ∨
        (G₁ = ⊥ ∧ G₂.IsPseudoSRGWith (Fintype.card V₂) k₂ 0) ∨
        (G₂ = ⊥ ∧ G₁.IsPseudoSRGWith (Fintype.card V₁) k₁ 0) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  exact isPseudoStronglyRegular_boxProd_iff h₁.regular h₂.regular

end PseudoSRGBoxProd

/-! ### 4. Concrete Sharpness and Counterexample Witnesses -/

section Witnesses

private lemma isEdgeRegularWith_twoK2 :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsEdgeRegularWith 4 1 0 := by
  refine ⟨by decide, by decide, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    revert x
    decide
  · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hxy
    decide

private lemma isPseudoSRGWith_twoK2 :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 4 1 0 := by
  refine ⟨by decide, by decide, isEdgeRegularWith_twoK2.regular, fun x y hne hna ↦ ?_⟩
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
  revert x y hne hna
  decide

/-- Sharpness witness for the forward edge-regularity criterion of Cartesian products when
`k₁ = 0`: `⊥ : SimpleGraph (Fin 2)` is `(2, 0, 99)`-edge-regular and `⊤ : SimpleGraph (Fin 3)` is
`(3, 2, 1)`-edge-regular, yet their Cartesian product is `(6, 2, 1)`-edge-regular even though
`99 ≠ 1`. -/
theorem bot_fin_two_boxProd_top_fin_three_isEdgeRegularWith :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 99 ∧
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 ∧
    ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsEdgeRegularWith 6 2 1 := by
  have h₁ : (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 99 :=
    ⟨rfl, by decide, IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩
  have h₂ : (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 :=
    isEdgeRegularWith_top_fin_three
  refine ⟨h₁, h₂, (isEdgeRegularWith_boxProd_iff h₁ h₂).mpr ⟨fun h ↦ by omega, fun _ ↦ rfl⟩⟩

/-- Counterexample witness to the "only if" assertion for pseudo strong regularity of Cartesian
products: `⊤ : SimpleGraph (Fin 2)` is both `(2, 1, 0)`-edge-regular and `(2, 1, 0)`-pseudo
strongly regular (and not totally disconnected), yet `K₂ □ K₂` is `(4, 2, 2)`-pseudo strongly
regular. -/
theorem top_fin_two_boxProd_top_fin_two_isPseudoSRGWith :
    (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 ∧
    (⊤ : SimpleGraph (Fin 2)).IsPseudoSRGWith 2 1 0 ∧
    (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ ∧
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 4 2 2 := by
  have hER : (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 :=
    ⟨rfl, by decide, IsRegularOfDegree.top, fun x y hxy ↦ by
      rw [card_commonNeighbors_top hxy.ne]; decide⟩
  have hPSRG : (⊤ : SimpleGraph (Fin 2)).IsPseudoSRGWith 2 1 0 :=
    isPseudoSRGWith_top_fin 2 (by decide) 0
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := h ▸ by decide
    exact hadj
  exact ⟨hER, hPSRG, hne, isPseudoSRGWith_boxProd_top_top⟩

/-- Counterexample witness `K₂ □ K₃`: both factors are edge-regular and pseudo strongly regular
with positive degree, yet `K₂ □ K₃` is `(6, 3, 2)`-pseudo strongly regular (and not even
edge-regular). -/
theorem top_fin_two_boxProd_top_fin_three_isPseudoSRGWith :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsPseudoSRGWith 6 3 2 ∧
    ¬ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsEdgeRegular := by
  refine ⟨isPseudoSRGWith_boxProd_top_top, ?_⟩
  have h₁ : (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 :=
    ⟨rfl, by decide, IsRegularOfDegree.top, fun x y hxy ↦ by
      rw [card_commonNeighbors_top hxy.ne]; decide⟩
  have h₂ : (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 := isEdgeRegularWith_top_fin_three
  rw [isEdgeRegular_boxProd_iff_of_pos h₁ h₂ (by decide) (by decide)]
  decide

/-- Counterexample witness `⊥₂ □ ⊥₂`: neither factor is complete, yet `⊥₂ □ ⊥₂` is
`(4, 0, 0)`-pseudo strongly regular. -/
theorem bot_fin_two_boxProd_bot_fin_two_isPseudoSRGWith :
    (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ ∧
    ((⊥ : SimpleGraph (Fin 2)) □ (⊥ : SimpleGraph (Fin 2))).IsPseudoSRGWith 4 0 0 := by
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := fun h ↦ by
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := h.symm ▸ by decide
    exact hadj
  exact ⟨hne, isPseudoSRGWith_boxProd_bot_left (isPseudoSRGWith_bot_fin 2 (by decide))⟩

/-- Counterexample witness `(2 K₂) □ ⊥₂`: neither factor is complete and `2 K₂` is not totally
disconnected, both factors are edge-regular and pseudo strongly regular, and `(2 K₂) □ ⊥₂` is
`(8, 1, 0)`-pseudo strongly regular. -/
theorem twoK2_boxProd_bot_fin_two_isPseudoSRGWith :
    let twoK2 := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    twoK2.IsEdgeRegularWith 4 1 0 ∧
    twoK2.IsPseudoSRGWith 4 1 0 ∧
    twoK2 ≠ ⊤ ∧
    twoK2 ≠ ⊥ ∧
    (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ ∧
    (twoK2 □ (⊥ : SimpleGraph (Fin 2))).IsPseudoSRGWith 8 1 0 := by
  dsimp only
  refine ⟨isEdgeRegularWith_twoK2, isPseudoSRGWith_twoK2, ?_, ?_, ?_, ?_⟩
  · intro h
    have htop : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inr 0) := by decide
    rw [← h] at htop
    revert htop
    decide
  · intro h
    have hadj : (⊥ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inl 1) := h ▸ by decide
    exact hadj
  · intro h
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := h.symm ▸ by decide
    exact hadj
  · exact isPseudoSRGWith_boxProd_bot_right isPseudoSRGWith_twoK2

/-- Witness `K₁ □ C₅`: `K₁` is both complete and totally disconnected while `C₅` is neither
complete nor totally disconnected, and `K₁ □ C₅` is `(5, 2, 1)`-pseudo strongly regular. -/
theorem top_fin_one_boxProd_cycleGraph_five_isPseudoSRGWith :
    cycleGraph 5 ≠ ⊤ ∧
    cycleGraph 5 ≠ ⊥ ∧
    ((⊤ : SimpleGraph (Fin 1)) □ cycleGraph 5).IsPseudoStronglyRegular := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hadj : (cycleGraph 5).Adj 0 2 := h.symm ▸ by decide
    revert hadj; decide
  · intro h
    have hadj : (⊥ : SimpleGraph (Fin 5)).Adj 0 1 := h ▸ by decide
    exact hadj
  · exact isPseudoStronglyRegular_boxProd_of_card_one_left (Fintype.card_fin 1)
      isPseudoSRGWith_cycleGraph_five.isPseudoStronglyRegular

end Witnesses

end Papers.arxiv_2110_02101
