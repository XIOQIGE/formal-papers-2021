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

public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Section 6: Composition (Lexicographic Product) of Edge-Regular and Pseudo Strongly Regular Graphs

Formalization of Section 6 of `main.tex`, treating edge-regularity
and pseudo strong regularity under the composition (lexicographic product) `G₁.lexProd G₂`.

## Main declarations

- **Common-neighbor and degree API**: `isRegularOfDegree_lexProd`,
  `commonNeighborsLexProdAdjEquiv`, `card_commonNeighbors_lexProd_of_adj`,
  `commonNeighborsLexProdNotAdjEquiv`, `card_commonNeighbors_lexProd_of_ne_of_not_adj`,
  `commonNeighborsLexProdSameFstEquiv`, `card_commonNeighbors_lexProd_same_fst`.
- **Edge-regularity of lexicographic products**: `isEdgeRegularWith_lexProd_iff`,
  `isEdgeRegularWith_lexProd_iff_of_pos`, `isEdgeRegularWith_lexProd_of_eq`,
  `isEdgeRegular_lexProd_iff_of_pos`, `ne_source_lexProd_edgeRegular_condition_of_pos`.
- **Pseudo strong regularity of lexicographic products**: `isPseudoSRGWith_lexProd_iff`,
  `isPseudoSRGWith_lexProd_iff_of_ne_top`, `isPseudoStronglyRegular_lexProd_iff_of_ne_top`,
  `isPseudoSRGWith_lexProd_of_eq`, `isClique_connectedComponent_of_lexProd_of_ne_top`.
- **Concrete witnesses, errata counterexamples, and sharpness**:
  `top_fin_two_lexProd_top_fin_three_isEdgeRegularWith`,
  `bot_fin_two_lexProd_top_fin_three_isEdgeRegularWith`,
  `top_fin_three_lexProd_bot_fin_two_isEdgeRegularWith`,
  `cycleGraph_four_lexProd_twoK2_isPseudoSRGWith`,
  `top_fin_two_lexProd_cycleGraph_five_isPseudoSRGWith`,
  `cycleGraph_five_lexProd_top_fin_two_isPseudoSRGWith`.

## Source correspondence

From Section 6 (`\section{Composition}`) of `main.tex`:
- Theorem `\label{14}`: `isEdgeRegularWith_lexProd_iff`,
  `isEdgeRegularWith_lexProd_iff_of_pos`, `isEdgeRegularWith_lexProd_of_eq`,
  `isEdgeRegular_lexProd_iff_of_pos` (using the corrected cross-fiber common-neighbor term
  `l₁ * n₂ + 2 * k₂` in place of `l₁ * n₂ + 2 * l₂`, and recording the edge-existence guards
  `0 < k₁` and `0 < k₂`).
- Second theorem in Section 6 (second `\label{13}`, `main.tex` lines 168–170):
  `isPseudoSRGWith_lexProd_iff`, `isPseudoSRGWith_lexProd_iff_of_ne_top`,
  `isPseudoStronglyRegular_lexProd_iff_of_ne_top`, `isPseudoSRGWith_lexProd_of_eq`, and
  `isClique_connectedComponent_of_lexProd_of_ne_top` (making explicit the non-completeness guards
  `G₁ ≠ ⊤` and `G₂ ≠ ⊤`).

## Formalization Notes

See `README.md#formalization-notes` for Section 6:
1. In Theorem `\label{14}` and its proof (`main.tex` lines 147, 158, 165), the common-neighbor
   count of cross-fiber adjacent vertices `(uᵢ, vₗ)` and `(uⱼ, vₘ)` with `uᵢ ~ uⱼ` is
   `λ₁ * n₂ + 2 * k₂`, not `λ₁ * n₂ + 2 * λ₂`: every neighbor of `vₗ` in the `uᵢ`-fiber is
   adjacent to `(uⱼ, vₘ)`, and every neighbor of `vₘ` in the `uⱼ`-fiber is adjacent to
   `(uᵢ, vₗ)`. For example, `K₂[K₃] ≃ K₆` is `(6, 5, 4)`-edge-regular (`0 * 3 + 2 * 2 = 1 * 3 +
   1 = 4`), whereas `0 * 3 + 2 * 1 = 2 ≠ 4`; more generally, for `0 < k₁` and `0 < k₂`, the
   source condition `λ₁ * n₂ + 2 * λ₂ = k₁ * n₂ + λ₂` is never satisfiable.
2. In the pseudo-SRG theorem (`main.tex` lines 168–170), `G₁ ≠ ⊤` and `G₂ ≠ ⊤` are needed for the
   forward direction: e.g. `K₂[C₅]` is `(10, 7, 6)`-pseudo strongly regular with `μ₂ = 1 ≠ 0`,
   and `C₅[K₂]` is `(10, 5, 2)`-pseudo strongly regular with `μ₁ = 1 ≠ 2 = k₁`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Degree and Common-Neighbor API for `lexProd` -/

section CommonNeighbors

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- The lexicographic product of a `k₁`-regular graph and a `k₂`-regular graph is
`(k₁ * Fintype.card V₂ + k₂)`-regular. -/
theorem isRegularOfDegree_lexProd [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁.lexProd G₂).Adj]
    {k₁ k₂ : ℕ} (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁.lexProd G₂).IsRegularOfDegree (k₁ * Fintype.card V₂ + k₂) := fun x ↦ by
  rw [degree_lexProd, h₁ x.1, h₂ x.2, mul_comm]

/-- Canonical equivalence decomposing `(G₁.lexProd G₂).commonNeighbors (u₁, v₁) (u₂, v₂)` when
`G₁.Adj u₁ u₂` into cross-fiber common neighbors `(G₁.commonNeighbors u₁ u₂ × V₂)` and the two
fiber neighborhoods `G₂.neighborSet v₁` (at `u₁`) and `G₂.neighborSet v₂` (at `u₂`). -/
noncomputable def commonNeighborsLexProdAdjEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u₁ u₂ : V₁} (hG : G₁.Adj u₁ u₂) (v₁ v₂ : V₂) :
    (G₁.lexProd G₂).commonNeighbors (u₁, v₁) (u₂, v₂) ≃
      (G₁.commonNeighbors u₁ u₂ × V₂) ⊕ (G₂.neighborSet v₁ ⊕ G₂.neighborSet v₂) where
  toFun p :=
    let _ := Classical.dec (p.1.1 = u₁)
    let _ := Classical.dec (p.1.1 = u₂)
    if h₁ : p.1.1 = u₁ then
      Sum.inr (Sum.inl ⟨p.1.2, by
        have hp := (lexProd_adj.mp p.2.1).resolve_left fun h' ↦ by
          rw [h₁] at h'
          exact G₁.loopless.irrefl u₁ h'
        exact hp.2⟩)
    else if h₂ : p.1.1 = u₂ then
      Sum.inr (Sum.inr ⟨p.1.2, by
        have hp := (lexProd_adj.mp p.2.2).resolve_left fun h' ↦ by
          rw [h₂] at h'
          exact G₁.loopless.irrefl u₂ h'
        exact hp.2⟩)
    else
      Sum.inl (⟨p.1.1,
        (lexProd_adj.mp p.2.1).resolve_right fun ⟨heq, _⟩ ↦ h₁ heq.symm,
        (lexProd_adj.mp p.2.2).resolve_right fun ⟨heq, _⟩ ↦ h₂ heq.symm⟩, p.1.2)
  invFun
    | Sum.inl (x, y) => ⟨(x.1, y), ⟨Or.inl x.2.1, Or.inl x.2.2⟩⟩
    | Sum.inr (Sum.inl y) => ⟨(u₁, y.1), ⟨Or.inr ⟨rfl, y.2⟩, Or.inl hG.symm⟩⟩
    | Sum.inr (Sum.inr y) => ⟨(u₂, y.1), ⟨Or.inl hG, Or.inr ⟨rfl, y.2⟩⟩⟩
  left_inv p := by
    classical
    rcases p with ⟨⟨x, y⟩, hp⟩
    dsimp only
    split_ifs with h₁ h₂
    · subst h₁; rfl
    · subst h₂; rfl
    · rfl
  right_inv q := by
    classical
    rcases q with ⟨x, y⟩ | (y | y)
    · dsimp only
      split_ifs with h₁ h₂
      · have hx := x.2.1
        rw [h₁] at hx
        exact absurd hx (G₁.loopless.irrefl u₁)
      · have hx := x.2.2
        rw [h₂] at hx
        exact absurd hx (G₁.loopless.irrefl u₂)
      · rfl
    · dsimp only
      rw [dite_eq_left rfl]
    · dsimp only
      rw [dite_eq_right hG.ne.symm, dite_eq_left rfl]

/-- When `G₁.Adj u₁ u₂`, `(u₁, v₁)` and `(u₂, v₂)` in `G₁.lexProd G₂` have
`Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card V₂ + G₂.degree v₁ + G₂.degree v₂`
common neighbors. -/
theorem card_commonNeighbors_lexProd_of_adj [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁.lexProd G₂).Adj]
    {u₁ u₂ : V₁} (hG : G₁.Adj u₁ u₂) (v₁ v₂ : V₂) :
    Fintype.card ((G₁.lexProd G₂).commonNeighbors (u₁, v₁) (u₂, v₂)) =
      Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card V₂ +
        G₂.degree v₁ + G₂.degree v₂ := by
  rw [Fintype.card_congr (commonNeighborsLexProdAdjEquiv G₁ G₂ hG v₁ v₂),
    Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    card_neighborSet_eq_degree, card_neighborSet_eq_degree, add_assoc]

/-- Canonical equivalence for common neighbors of `(u₁, v₁)` and `(u₂, v₂)` in `G₁.lexProd G₂`
when `u₁ ≠ u₂` and `¬ G₁.Adj u₁ u₂`. -/
def commonNeighborsLexProdNotAdjEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u₁ u₂ : V₁} (hne : u₁ ≠ u₂) (hna : ¬ G₁.Adj u₁ u₂) (v₁ v₂ : V₂) :
    (G₁.lexProd G₂).commonNeighbors (u₁, v₁) (u₂, v₂) ≃ G₁.commonNeighbors u₁ u₂ × V₂ where
  toFun p :=
    (⟨p.1.1, by
      have hp₁ := lexProd_adj.mp p.2.1
      have hp₂ := lexProd_adj.mp p.2.2
      have hG₁ : G₁.Adj u₁ p.1.1 := hp₁.resolve_right fun ⟨heq, _⟩ ↦ by
        rcases hp₂ with h' | ⟨heq', _⟩
        · rw [← heq] at h'
          exact hna h'.symm
        · exact hne (heq.trans heq'.symm)
      have hG₂ : G₁.Adj u₂ p.1.1 := hp₂.resolve_right fun ⟨heq, _⟩ ↦ by
        rcases hp₁ with h' | ⟨heq', _⟩
        · rw [← heq] at h'
          exact hna h'
        · exact hne (heq'.trans heq.symm)
      exact ⟨hG₁, hG₂⟩⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), ⟨Or.inl q.1.2.1, Or.inl q.1.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- When `u₁ ≠ u₂` and `¬ G₁.Adj u₁ u₂`, `(u₁, v₁)` and `(u₂, v₂)` in `G₁.lexProd G₂` have
`Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card V₂` common neighbors. -/
theorem card_commonNeighbors_lexProd_of_ne_of_not_adj [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel (G₁.lexProd G₂).Adj]
    {u₁ u₂ : V₁} (hne : u₁ ≠ u₂) (hna : ¬ G₁.Adj u₁ u₂) (v₁ v₂ : V₂) :
    Fintype.card ((G₁.lexProd G₂).commonNeighbors (u₁, v₁) (u₂, v₂)) =
      Fintype.card (G₁.commonNeighbors u₁ u₂) * Fintype.card V₂ := by
  rw [Fintype.card_congr (commonNeighborsLexProdNotAdjEquiv G₁ G₂ hne hna v₁ v₂), Fintype.card_prod]

/-- Canonical equivalence decomposing common neighbors of same-fiber vertices `(u, v₁)` and
`(u, v₂)` in `G₁.lexProd G₂` into `(G₁.neighborSet u × V₂) ⊕ G₂.commonNeighbors v₁ v₂`. -/
noncomputable def commonNeighborsLexProdSameFstEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) (v₁ v₂ : V₂) :
    (G₁.lexProd G₂).commonNeighbors (u, v₁) (u, v₂) ≃
      (G₁.neighborSet u × V₂) ⊕ G₂.commonNeighbors v₁ v₂ where
  toFun p :=
    let _ := Classical.dec (p.1.1 = u)
    if h : p.1.1 = u then
      Sum.inr ⟨p.1.2,
        ((lexProd_adj.mp p.2.1).resolve_left fun h' ↦ by
          rw [h] at h'
          exact G₁.loopless.irrefl u h').2,
        ((lexProd_adj.mp p.2.2).resolve_left fun h' ↦ by
          rw [h] at h'
          exact G₁.loopless.irrefl u h').2⟩
    else
      Sum.inl (⟨p.1.1,
        (lexProd_adj.mp p.2.1).resolve_right fun ⟨heq, _⟩ ↦ h heq.symm⟩, p.1.2)
  invFun
    | Sum.inl (x, y) => ⟨(x.1, y), ⟨Or.inl x.2, Or.inl x.2⟩⟩
    | Sum.inr y => ⟨(u, y.1), ⟨Or.inr ⟨rfl, y.2.1⟩, Or.inr ⟨rfl, y.2.2⟩⟩⟩
  left_inv p := by
    classical
    rcases p with ⟨⟨x, y⟩, hp⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv q := by
    classical
    rcases q with ⟨x, y⟩ | y
    · dsimp only
      split_ifs with h
      · have hx := x.2
        rw [h] at hx
        exact absurd hx (G₁.loopless.irrefl u)
      · rfl
    · dsimp only
      rw [dite_eq_left rfl]

/-- Same-fiber vertices `(u, v₁)` and `(u, v₂)` in `G₁.lexProd G₂` have
`G₁.degree u * Fintype.card V₂ + Fintype.card (G₂.commonNeighbors v₁ v₂)` common neighbors. -/
theorem card_commonNeighbors_lexProd_same_fst [Fintype V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁.lexProd G₂).Adj]
    (u : V₁) (v₁ v₂ : V₂) :
    Fintype.card ((G₁.lexProd G₂).commonNeighbors (u, v₁) (u, v₂)) =
      G₁.degree u * Fintype.card V₂ + Fintype.card (G₂.commonNeighbors v₁ v₂) := by
  rw [Fintype.card_congr (commonNeighborsLexProdSameFstEquiv G₁ G₂ u v₁ v₂),
    Fintype.card_sum, Fintype.card_prod, card_neighborSet_eq_degree]

end CommonNeighbors

/-! ### 2. Edge-Regularity of Lexicographic Products -/

section EdgeRegularLexProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

private lemma exists_adj_of_isRegularOfDegree_pos [Nonempty V₁] {k : ℕ}
    (hreg : G₁.IsRegularOfDegree k) (hk : 0 < k) : ∃ u₁ u₂ : V₁, G₁.Adj u₁ u₂ := by
  obtain ⟨u₁⟩ := ‹Nonempty V₁›
  obtain ⟨u₂, hadj⟩ := (G₁.degree_pos_iff_exists_adj u₁).mp (by rw [hreg u₁]; exact hk)
  exact ⟨u₁, u₂, hadj⟩

private lemma card_commonNeighbors_lt_degree_of_adj {u₁ u₂ : V₁} (hadj : G₁.Adj u₁ u₂) :
    Fintype.card (G₁.commonNeighbors u₁ u₂) < G₁.degree u₁ := by
  classical
  have hsub : (G₁.commonNeighbors u₁ u₂).toFinset ⊆ (G₁.neighborFinset u₁).erase u₂ := by
    intro z hz
    simp only [Set.mem_toFinset, mem_commonNeighbors] at hz
    exact Finset.mem_erase.mpr ⟨hz.2.ne.symm, (mem_neighborFinset G₁ u₁ z).mpr hz.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Set.toFinset_card,
    Finset.card_erase_of_mem ((mem_neighborFinset G₁ u₁ u₂).mpr hadj),
    card_neighborFinset_eq_degree] at hcard
  have hpos : 0 < G₁.degree u₁ := hadj.degree_pos_left
  omega

/-- Exact characterization of `(n₁ * n₂, k₁ * n₂ + k₂, l)`-edge-regularity of `G₁.lexProd G₂`
for two edge-regular graphs `G₁` and `G₂`, using the corrected cross-fiber common-neighbor count
`l₁ * n₂ + 2 * k₂` and valid for all degrees including `k₁ = 0` or `k₂ = 0`. -/
theorem isEdgeRegularWith_lexProd_iff [DecidableRel (G₁.lexProd G₂).Adj]
    {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁.lexProd G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ * n₂ + k₂) l ↔
      (0 < k₁ → l₁ * n₂ + 2 * k₂ = l) ∧ (0 < k₂ → k₁ * n₂ + l₂ = l) := by
  refine ⟨fun h ↦ ⟨fun hk₁ ↦ ?_, fun hk₂ ↦ ?_⟩, fun ⟨hl₁, hl₂⟩ ↦ ?_⟩
  · have _ : Nonempty V₁ := h₁.nonempty
    obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁.regular hk₁
    obtain ⟨v⟩ := h₂.nonempty
    have hadj : (G₁.lexProd G₂).Adj (u₁, v) (u₂, v) := lexProd_adj.mpr (Or.inl hu)
    have hcnt := h.card_commonNeighbors_eq hadj
    rw [card_commonNeighbors_lexProd_of_adj hu v v, h₁.card_commonNeighbors_eq hu,
      h₂.card_eq, h₂.degree_eq v] at hcnt
    omega
  · have _ : Nonempty V₂ := h₂.nonempty
    obtain ⟨v₁, v₂, hv⟩ := exists_adj_of_isRegularOfDegree_pos h₂.regular hk₂
    obtain ⟨u⟩ := h₁.nonempty
    have hadj : (G₁.lexProd G₂).Adj (u, v₁) (u, v₂) := lexProd_adj.mpr (Or.inr ⟨rfl, hv⟩)
    have hcnt := h.card_commonNeighbors_eq hadj
    rw [card_commonNeighbors_lexProd_same_fst u v₁ v₂, h₁.degree_eq u, h₂.card_eq,
      h₂.card_commonNeighbors_eq hv] at hcnt
    exact hcnt
  · refine isEdgeRegularWith_iff.mpr
      ⟨by rw [Fintype.card_prod, h₁.card_eq, h₂.card_eq], Nat.mul_pos h₁.pos h₂.pos, ?_, ?_⟩
    · rw [← h₂.card_eq]
      exact isRegularOfDegree_lexProd h₁.regular h₂.regular
    · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hxy
      rcases lexProd_adj.mp hxy with hG | ⟨heq, hH⟩
      · have hk₁ : 0 < k₁ := by rw [← h₁.degree_eq u₁]; exact hG.degree_pos_left
        rw [card_commonNeighbors_lexProd_of_adj hG v₁ v₂, h₁.card_commonNeighbors_eq hG,
          h₂.card_eq, h₂.degree_eq v₁, h₂.degree_eq v₂]
        have := hl₁ hk₁
        omega
      · dsimp only at heq
        subst heq
        have hk₂ : 0 < k₂ := by rw [← h₂.degree_eq v₁]; exact hH.degree_pos_left
        rw [card_commonNeighbors_lexProd_same_fst u₁ v₁ v₂, h₁.degree_eq u₁, h₂.card_eq,
          h₂.card_commonNeighbors_eq hH, hl₂ hk₂]

/-- When both edge-regular factors `G₁` and `G₂` have positive degree (`0 < k₁` and `0 < k₂`),
`G₁.lexProd G₂` is `(n₁ * n₂, k₁ * n₂ + k₂, l)`-edge-regular if and only if
`l₁ * n₂ + 2 * k₂ = l` and `k₁ * n₂ + l₂ = l`. -/
theorem isEdgeRegularWith_lexProd_iff_of_pos [DecidableRel (G₁.lexProd G₂).Adj]
    {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁.lexProd G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ * n₂ + k₂) l ↔
      l₁ * n₂ + 2 * k₂ = l ∧ k₁ * n₂ + l₂ = l := by
  rw [isEdgeRegularWith_lexProd_iff h₁ h₂]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨hL hk₁, hR hk₂⟩, fun ⟨hL, hR⟩ ↦ ⟨fun _ ↦ hL, fun _ ↦ hR⟩⟩

/-- Unconditionally, if `l₁ * n₂ + 2 * k₂ = l` and `k₁ * n₂ + l₂ = l`, then `G₁.lexProd G₂` is
`(n₁ * n₂, k₁ * n₂ + k₂, l)`-edge-regular. -/
theorem isEdgeRegularWith_lexProd_of_eq [DecidableRel (G₁.lexProd G₂).Adj]
    {n₁ k₁ l₁ n₂ k₂ l₂ l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hl₁ : l₁ * n₂ + 2 * k₂ = l) (hl₂ : k₁ * n₂ + l₂ = l) :
    (G₁.lexProd G₂).IsEdgeRegularWith (n₁ * n₂) (k₁ * n₂ + k₂) l :=
  (isEdgeRegularWith_lexProd_iff h₁ h₂).mpr ⟨fun _ ↦ hl₁, fun _ ↦ hl₂⟩

/-- When both edge-regular factors have positive degree, `G₁.lexProd G₂` is edge-regular if and
only if `l₁ * n₂ + 2 * k₂ = k₁ * n₂ + l₂`. -/
theorem isEdgeRegular_lexProd_iff_of_pos [DecidableRel (G₁.lexProd G₂).Adj]
    {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁.lexProd G₂).IsEdgeRegular ↔ l₁ * n₂ + 2 * k₂ = k₁ * n₂ + l₂ := by
  refine ⟨fun ⟨n, k, l, h⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have _ : Nonempty V₁ := h₁.nonempty
    have _ : Nonempty V₂ := h₂.nonempty
    have hn : n = n₁ * n₂ := by rw [← h.card_eq, Fintype.card_prod, h₁.card_eq, h₂.card_eq]
    have hk : k = k₁ * n₂ + k₂ := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (V₁ × V₂))
      rw [← h.degree_eq x, degree_lexProd, h₁.degree_eq x.1, h₂.degree_eq x.2, h₂.card_eq, mul_comm]
    subst hn
    subst hk
    obtain ⟨hl₁, hl₂⟩ := (isEdgeRegularWith_lexProd_iff_of_pos h₁ h₂ hk₁ hk₂).mp h
    exact hl₁.trans hl₂.symm
  · exact (isEdgeRegularWith_lexProd_of_eq h₁ h₂ heq rfl).isEdgeRegular

/-- Whenever both edge-regular factors `G₁` and `G₂` have positive degree (`0 < k₁` and `0 < k₂`),
the equality `l₁ * n₂ + 2 * l₂ = k₁ * n₂ + l₂` can never hold. -/
theorem ne_source_lexProd_edgeRegular_condition_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    l₁ * n₂ + 2 * l₂ ≠ k₁ * n₂ + l₂ := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁.regular hk₁
  obtain ⟨v₁, v₂, hv⟩ := exists_adj_of_isRegularOfDegree_pos h₂.regular hk₂
  have hlt₁ : l₁ < k₁ := by
    have := card_commonNeighbors_lt_degree_of_adj hu
    rwa [h₁.card_commonNeighbors_eq hu, h₁.degree_eq u₁] at this
  have hlt₂ : l₂ < k₂ := by
    have := card_commonNeighbors_lt_degree_of_adj hv
    rwa [h₂.card_commonNeighbors_eq hv, h₂.degree_eq v₁] at this
  have hk₂_lt : k₂ < n₂ := h₂.deg_lt_card
  intro heq
  have h1le : 1 ≤ k₁ - l₁ := by omega
  have hmul : n₂ ≤ (k₁ - l₁) * n₂ := by
    simpa only [one_mul] using Nat.mul_le_mul_right n₂ h1le
  have hsub : (k₁ - l₁) * n₂ = l₂ := by
    rw [Nat.sub_mul]
    omega
  omega

end EdgeRegularLexProd

/-! ### 3. Pseudo Strong Regularity of Lexicographic Products -/

section PseudoSRGLexProd

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁.lexProd G₂).Adj]

/-- Exact characterization of `(n₁ * n₂, k₁ * n₂ + k₂, μ)`-pseudo strong regularity of
`G₁.lexProd G₂` for two pseudo strongly regular graphs `G₁` and `G₂`, valid even when `G₁ = ⊤`
or `G₂ = ⊤`. -/
theorem isPseudoSRGWith_lexProd_iff {n₁ k₁ μ₁ n₂ k₂ μ₂ μ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    (G₁.lexProd G₂).IsPseudoSRGWith (n₁ * n₂) (k₁ * n₂ + k₂) μ ↔
      (G₁ ≠ ⊤ → μ₁ * n₂ = μ) ∧ (G₂ ≠ ⊤ → k₁ * n₂ + μ₂ = μ) := by
  refine ⟨fun h ↦ ⟨fun htop₁ ↦ ?_, fun htop₂ ↦ ?_⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  · obtain ⟨u₁, u₂, hu, hna₁⟩ := ne_top_iff_exists_not_adj.mp htop₁
    obtain ⟨v⟩ := h₂.nonempty
    have hna : ¬ (G₁.lexProd G₂).Adj (u₁, v) (u₂, v) := by
      simp [lexProd_adj, hu, hna₁]
    have hcnt := h.card_commonNeighbors_eq_of_not_adj
      (fun heq ↦ hu (congrArg Prod.fst heq)) hna
    rw [card_commonNeighbors_lexProd_of_ne_of_not_adj hu hna₁ v v,
      h₁.card_commonNeighbors_eq_of_not_adj hu hna₁, h₂.card_eq] at hcnt
    exact hcnt
  · obtain ⟨v₁, v₂, hv, hna₂⟩ := ne_top_iff_exists_not_adj.mp htop₂
    obtain ⟨u⟩ := h₁.nonempty
    have hna : ¬ (G₁.lexProd G₂).Adj (u, v₁) (u, v₂) := by
      simp [lexProd_adj, hna₂]
    have hcnt := h.card_commonNeighbors_eq_of_not_adj
      (fun heq ↦ hv (congrArg Prod.snd heq)) hna
    rw [card_commonNeighbors_lexProd_same_fst u v₁ v₂, h₁.degree_eq u, h₂.card_eq,
      h₂.card_commonNeighbors_eq_of_not_adj hv hna₂] at hcnt
    exact hcnt
  · refine ⟨by rw [Fintype.card_prod, h₁.card_eq, h₂.card_eq], Nat.mul_pos h₁.pos h₂.pos, ?_, ?_⟩
    · rw [← h₂.card_eq]
      exact isRegularOfDegree_lexProd h₁.regular h₂.regular
    · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne hna
      by_cases hu : u₁ = u₂
      · subst hu
        have hv : v₁ ≠ v₂ := fun h ↦ hne (congrArg (u₁, ·) h)
        have hna₂ : ¬ G₂.Adj v₁ v₂ := fun h' ↦ hna (lexProd_adj.mpr (Or.inr ⟨rfl, h'⟩))
        have htop₂ : G₂ ≠ ⊤ := fun htop ↦ hna₂ (htop ▸ (top_adj v₁ v₂).mpr hv)
        rw [card_commonNeighbors_lexProd_same_fst u₁ v₁ v₂, h₁.degree_eq u₁, h₂.card_eq,
          h₂.card_commonNeighbors_eq_of_not_adj hv hna₂, hR htop₂]
      · have hna₁ : ¬ G₁.Adj u₁ u₂ := fun h' ↦ hna (lexProd_adj.mpr (Or.inl h'))
        have htop₁ : G₁ ≠ ⊤ := fun htop ↦ hna₁ (htop ▸ (top_adj u₁ u₂).mpr hu)
        rw [card_commonNeighbors_lexProd_of_ne_of_not_adj hu hna₁ v₁ v₂,
          h₁.card_commonNeighbors_eq_of_not_adj hu hna₁, h₂.card_eq, hL htop₁]

/-- For non-complete pseudo strongly regular graphs `G₁ ≠ ⊤` and `G₂ ≠ ⊤`, `G₁.lexProd G₂` is
`(n₁ * n₂, k₁ * n₂ + k₂, μ)`-pseudo strongly regular if and only if `μ₁ = k₁`, `μ₂ = 0`, and
`μ = k₁ * n₂`. -/
theorem isPseudoSRGWith_lexProd_iff_of_ne_top {n₁ k₁ μ₁ n₂ k₂ μ₂ μ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂)
    (htop₁ : G₁ ≠ ⊤) (htop₂ : G₂ ≠ ⊤) :
    (G₁.lexProd G₂).IsPseudoSRGWith (n₁ * n₂) (k₁ * n₂ + k₂) μ ↔
      μ₁ = k₁ ∧ μ₂ = 0 ∧ μ = k₁ * n₂ := by
  rw [isPseudoSRGWith_lexProd_iff h₁ h₂]
  have hle : μ₁ ≤ k₁ := h₁.le_deg_of_ne_top htop₁
  have hn₂ : 0 < n₂ := h₂.pos
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, ?_⟩
  · have hEq : μ₁ * n₂ = k₁ * n₂ + μ₂ := (hL htop₁).trans (hR htop₂).symm
    have hmul : μ₁ * n₂ ≤ k₁ * n₂ := Nat.mul_le_mul_right n₂ hle
    have hμ₂ : μ₂ = 0 := by omega
    have hge : k₁ ≤ μ₁ := Nat.le_of_mul_le_mul_right (by omega : k₁ * n₂ ≤ μ₁ * n₂) hn₂
    have hμ₁ : μ₁ = k₁ := by omega
    refine ⟨hμ₁, hμ₂, ?_⟩
    rw [← hL htop₁, hμ₁]
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩

/-- For non-complete pseudo strongly regular graphs `G₁ ≠ ⊤` and `G₂ ≠ ⊤`, `G₁.lexProd G₂` is
pseudo strongly regular if and only if `μ₁ = k₁` and `μ₂ = 0`. -/
theorem isPseudoStronglyRegular_lexProd_iff_of_ne_top {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂)
    (htop₁ : G₁ ≠ ⊤) (htop₂ : G₂ ≠ ⊤) :
    (G₁.lexProd G₂).IsPseudoStronglyRegular ↔ μ₁ = k₁ ∧ μ₂ = 0 := by
  refine ⟨fun ⟨n, k, μ, h⟩ ↦ ?_, fun ⟨hμ₁, hμ₂⟩ ↦ ?_⟩
  · have _ : Nonempty V₁ := h₁.nonempty
    have _ : Nonempty V₂ := h₂.nonempty
    have hn : n = n₁ * n₂ := by rw [← h.card_eq, Fintype.card_prod, h₁.card_eq, h₂.card_eq]
    have hk : k = k₁ * n₂ + k₂ := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (V₁ × V₂))
      rw [← h.degree_eq x, degree_lexProd, h₁.degree_eq x.1, h₂.degree_eq x.2, h₂.card_eq, mul_comm]
    subst hn
    subst hk
    exact ⟨((isPseudoSRGWith_lexProd_iff_of_ne_top h₁ h₂ htop₁ htop₂).mp h).1,
      ((isPseudoSRGWith_lexProd_iff_of_ne_top h₁ h₂ htop₁ htop₂).mp h).2.1⟩
  · have h₁' : G₁.IsPseudoSRGWith n₁ k₁ k₁ := hμ₁ ▸ h₁
    have h₂' : G₂.IsPseudoSRGWith n₂ k₂ 0 := hμ₂ ▸ h₂
    exact ⟨n₁ * n₂, k₁ * n₂ + k₂, k₁ * n₂,
      (isPseudoSRGWith_lexProd_iff_of_ne_top h₁' h₂' htop₁ htop₂).mpr ⟨rfl, rfl, rfl⟩⟩

/-- Unconditionally, the lexicographic product of an `(n₁, k₁, k₁)`-pseudo strongly regular graph
and an `(n₂, k₂, 0)`-pseudo strongly regular graph is `(n₁ * n₂, k₁ * n₂ + k₂, k₁ * n₂)`-pseudo
strongly regular. -/
theorem isPseudoSRGWith_lexProd_of_eq {n₁ k₁ n₂ k₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ k₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ 0) :
    (G₁.lexProd G₂).IsPseudoSRGWith (n₁ * n₂) (k₁ * n₂ + k₂) (k₁ * n₂) :=
  (isPseudoSRGWith_lexProd_iff h₁ h₂).mpr ⟨fun _ ↦ rfl, fun _ ↦ add_zero _⟩

/-- Whenever `G₁ ≠ ⊤`, `G₂ ≠ ⊤`, and `G₁.lexProd G₂` is pseudo strongly regular, every connected
component of `G₂` is a clique of cardinality `k₂ + 1` (so `G₂` is a disjoint union of complete
graphs). -/
theorem isClique_connectedComponent_of_lexProd_of_ne_top {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂)
    (htop₁ : G₁ ≠ ⊤) (htop₂ : G₂ ≠ ⊤) (hlex : (G₁.lexProd G₂).IsPseudoStronglyRegular) :
    ∀ c : G₂.ConnectedComponent, G₂.IsClique c.supp ∧ c.supp.ncard = k₂ + 1 := fun c ↦ by
  have hμ₂ : μ₂ = 0 := ((isPseudoStronglyRegular_lexProd_iff_of_ne_top h₁ h₂ htop₁ htop₂).mp hlex).2
  have h₂' : G₂.IsPseudoSRGWith n₂ k₂ 0 := hμ₂ ▸ h₂
  exact ⟨h₂'.isClique_connectedComponent_of_zero c, h₂'.ncard_connectedComponent_of_zero c⟩

end PseudoSRGLexProd

/-! ### 4. Concrete Witnesses, Errata Counterexamples, and Sharpness -/

section Witnesses

private lemma isPseudoSRGWith_twoK2 :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 4 1 0 := by
  refine ⟨by decide, by decide, fun x ↦ ?_, fun x y hne hna ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    revert x
    decide
  · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hne hna
    decide

/-- Counterexample witnessing the erratum in the cross-fiber edge-regularity formula for
`G₁.lexProd G₂`: `K₂` is `(2, 1, 0)`-edge-regular and `K₃` is `(3, 2, 1)`-edge-regular (both with
positive degree), and `K₂[K₃]` is `(6, 5, 4)`-edge-regular, whereas `0 * 3 + 2 * 1 = 2 ≠ 4`. -/
theorem top_fin_two_lexProd_top_fin_three_isEdgeRegularWith :
    (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 ∧
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 ∧
    ((⊤ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 3))).IsEdgeRegularWith 6 5 4 ∧
    0 * 3 + 2 * 1 ≠ 1 * 3 + 1 := by
  have h₁ : (⊤ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 1 0 :=
    ⟨rfl, by decide, IsRegularOfDegree.top, fun x y hxy ↦ by
      rw [card_commonNeighbors_top hxy.ne]; decide⟩
  have h₂ : (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 := isEdgeRegularWith_top_fin_three
  exact ⟨h₁, h₂, isEdgeRegularWith_lexProd_of_eq h₁ h₂ rfl rfl, by decide⟩

/-- Sharpness witness for `0 < k₁` in edge-regularity of lexicographic products: `⊥₂` is
`(2, 0, 99)`-edge-regular and `K₃` is `(3, 2, 1)`-edge-regular, and `⊥₂[K₃]` is
`(6, 2, 1)`-edge-regular even though `99 * 3 + 2 * 2 ≠ 1`. -/
theorem bot_fin_two_lexProd_top_fin_three_isEdgeRegularWith :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 99 ∧
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 ∧
    ((⊥ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 3))).IsEdgeRegularWith 6 2 1 := by
  have h₁ : (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 99 :=
    ⟨rfl, by decide, IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩
  have h₂ : (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 := isEdgeRegularWith_top_fin_three
  exact ⟨h₁, h₂, (isEdgeRegularWith_lexProd_iff h₁ h₂).mpr ⟨fun h ↦ by omega, fun _ ↦ rfl⟩⟩

/-- Sharpness witness for `0 < k₂` in edge-regularity of lexicographic products: `K₃` is
`(3, 2, 1)`-edge-regular and `⊥₂` is `(2, 0, 99)`-edge-regular, and `K₃[⊥₂]` is
`(6, 4, 2)`-edge-regular even though `2 * 2 + 99 ≠ 2`. -/
theorem top_fin_three_lexProd_bot_fin_two_isEdgeRegularWith :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 ∧
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 99 ∧
    ((⊤ : SimpleGraph (Fin 3)).lexProd (⊥ : SimpleGraph (Fin 2))).IsEdgeRegularWith 6 4 2 := by
  have h₁ : (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 := isEdgeRegularWith_top_fin_three
  have h₂ : (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 99 :=
    ⟨rfl, by decide, IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩
  exact ⟨h₁, h₂, (isEdgeRegularWith_lexProd_iff h₁ h₂).mpr ⟨fun _ ↦ rfl, fun h ↦ by omega⟩⟩

/-- Positive non-trivial witness for pseudo strong regularity of `G₁.lexProd G₂` with `G₁ ≠ ⊤` and
`G₂ ≠ ⊤`: `C₄[2 K₂]` is `(16, 9, 8)`-pseudo strongly regular. -/
theorem cycleGraph_four_lexProd_twoK2_isPseudoSRGWith :
    let twoK2 := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    cycleGraph 4 ≠ ⊤ ∧
    twoK2 ≠ ⊤ ∧
    ((cycleGraph 4).lexProd twoK2).IsPseudoSRGWith 16 9 8 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hadj : (cycleGraph 4).Adj 0 2 := h.symm ▸ by decide
    revert hadj; decide
  · intro h
    have htop : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inr 0) := by decide
    rw [← h] at htop
    revert htop
    decide
  · exact isPseudoSRGWith_lexProd_of_eq
      isSRGWith_cycleGraph_four.isPseudoSRGWith_of_nonempty isPseudoSRGWith_twoK2

/-- Sharpness witness for `G₁ ≠ ⊤` in pseudo strong regularity of lexicographic products:
`K₂[C₅]` is `(10, 7, 6)`-pseudo strongly regular even though `C₅` has `μ₂ = 1 ≠ 0` and `K₂`
admits `μ₁ = 0 ≠ 1`. -/
theorem top_fin_two_lexProd_cycleGraph_five_isPseudoSRGWith :
    (⊤ : SimpleGraph (Fin 2)).IsPseudoSRGWith 2 1 0 ∧
    (cycleGraph 5).IsPseudoSRGWith 5 2 1 ∧
    ((⊤ : SimpleGraph (Fin 2)).lexProd (cycleGraph 5)).IsPseudoSRGWith 10 7 6 := by
  have h₁ : (⊤ : SimpleGraph (Fin 2)).IsPseudoSRGWith 2 1 0 :=
    isPseudoSRGWith_top_fin 2 (by decide) 0
  have h₂ : (cycleGraph 5).IsPseudoSRGWith 5 2 1 := isPseudoSRGWith_cycleGraph_five
  refine ⟨h₁, h₂, (isPseudoSRGWith_lexProd_iff h₁ h₂).mpr ⟨fun h ↦ (h rfl).elim, fun _ ↦ rfl⟩⟩

/-- Sharpness witness for `G₂ ≠ ⊤` in pseudo strong regularity of lexicographic products:
`C₅[K₂]` is `(10, 5, 2)`-pseudo strongly regular even though `C₅` has `μ₁ = 1 ≠ 2 = k₁`. -/
theorem cycleGraph_five_lexProd_top_fin_two_isPseudoSRGWith :
    (cycleGraph 5).IsPseudoSRGWith 5 2 1 ∧
    (⊤ : SimpleGraph (Fin 2)).IsPseudoSRGWith 2 1 0 ∧
    ((cycleGraph 5).lexProd (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 10 5 2 := by
  have h₁ : (cycleGraph 5).IsPseudoSRGWith 5 2 1 := isPseudoSRGWith_cycleGraph_five
  have h₂ : (⊤ : SimpleGraph (Fin 2)).IsPseudoSRGWith 2 1 0 :=
    isPseudoSRGWith_top_fin 2 (by decide) 0
  refine ⟨h₁, h₂, (isPseudoSRGWith_lexProd_iff h₁ h₂).mpr ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩⟩

end Witnesses

end Papers.arxiv_2110_02101
