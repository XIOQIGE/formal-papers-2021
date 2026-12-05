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
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin

/-!
# Edge-Regularity and Pseudo Strong Regularity of the Graph Join

Formalization of Section 8 of Palathingal–Lakshmanan–Markowsky,
*The transformation of edge-regular and pseudo strongly regular graphs under graph operations*
(`arXiv:2110.02101`), characterizing when the complete join `G₁.join G₂` of two edge-regular
or pseudo strongly regular graphs is edge-regular or pseudo strongly regular.

## Main declarations

- **Degrees and common neighbors**: `isRegularOfDegree_join_iff`,
  `card_commonNeighbors_join_inl_inl`, `card_commonNeighbors_join_inr_inr`,
  `card_commonNeighbors_join_inl_inr`, `card_commonNeighbors_join_inr_inl`.
- **Edge-regularity of joins**: `isEdgeRegularWith_join_iff`,
  `isEdgeRegularWith_join_iff_of_pos`, `isEdgeRegular_join_iff`,
  `isEdgeRegular_join_iff_of_pos`.
- **Pseudo strong regularity of joins**: `isPseudoSRGWith_join_iff`,
  `isPseudoSRGWith_join_iff_of_ne_top`, `isPseudoStronglyRegular_join_iff`,
  `isPseudoStronglyRegular_join_iff_of_ne_top`.
- **Witnesses and sharpness**: `isEdgeRegularWith_cycleGraph_four_join_bot_two`,
  `isEdgeRegularWith_cycleGraph_four_join_cycleGraph_four`,
  `isPseudoSRGWith_cycleGraph_four_join_cycleGraph_four`,
  `isSRGWith_cycleGraph_four_join_cycleGraph_four`,
  `isPseudoSRGWith_top_one_join_top_two`,
  `not_isPseudoStronglyRegular_compl_cycleGraph_four_join_bot_three`.

## Source correspondence

From `main.tex`, Section 8 (`\label{join_section}`, lines
228–247):
- Theorem `\label{26}` (lines 232–234): `isEdgeRegularWith_join_iff` (full sharp equivalence
  without `0 < k₁, 0 < k₂`) and `isEdgeRegularWith_join_iff_of_pos` (under `0 < k₁, 0 < k₂`).
- Second theorem of Section 8 (lines 241–243): `isPseudoSRGWith_join_iff` (full sharp
  equivalence) and `isPseudoSRGWith_join_iff_of_ne_top` (under `G₁ ≠ ⊤`, which forces `G₂ ≠ ⊤`
  when `k₁ + n₂ = k₂ + n₁`).

## Formalization Notes

- In Theorem `\label{26}` (lines 232–234), the condition `λ₁ + n₂ = λ` (respectively
  `λ₂ + n₁ = λ`) is unnecessary when `k₁ = 0` (respectively `k₂ = 0`), since the corresponding
  summand has no internal edges; the paper's own octahedral graph `C₄ ∨ 2K₁` from Section 2 is
  `(6, 4, 2)`-edge-regular (`isEdgeRegularWith_cycleGraph_four_join_bot_two`) even though
  `λ₂ + n₁ = 0 + 4 ≠ 2`. Under `0 < k₁` and `0 < k₂`, the stated equivalence holds literally
  (`isEdgeRegularWith_join_iff_of_pos`).
- In the second theorem of Section 8 (lines 241–243), when both `G₁` and `G₂` are complete, the
  condition `μ₁ + n₂ = μ₂ + n₁ = μ` is unnecessary because `G₁ ∨ G₂` is complete
  (`isPseudoSRGWith_top_one_join_top_two`, where `K₁ ∨ K₂ ≃ K₃` is `(3, 2, 0)`-pseudo strongly
  regular while `μ₁ + n₂ = 2 ≠ 1 = μ₂ + n₁`). When `G₁ ≠ ⊤` (equivalently `G₂ ≠ ⊤` under
  `k₁ + n₂ = k₂ + n₁`), the stated equivalence holds literally
  (`isPseudoSRGWith_join_iff_of_ne_top`).
- Minor prose typo in the proof of the second theorem (line 245): "edge-regular" is written in
  place of "pseudo strongly regular".
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Degrees and Common Neighbors in a Complete Join -/

section Helpers

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- A complete join `G₁.join G₂` of regular graphs on nonempty finite vertex types is `k`-regular
if and only if `k₁ + |V₂| = k` and `k₂ + |V₁| = k`. -/
theorem isRegularOfDegree_join_iff [Nonempty V₁] [Nonempty V₂] {k₁ k₂ k : ℕ}
    (h₁ : G₁.IsRegularOfDegree k₁) (h₂ : G₂.IsRegularOfDegree k₂) :
    (G₁.join G₂).IsRegularOfDegree k ↔
      k₁ + Fintype.card V₂ = k ∧ k₂ + Fintype.card V₁ = k := by
  refine ⟨fun hreg ↦ ?_, fun ⟨hk₁, hk₂⟩ ↦ ?_⟩
  · obtain ⟨u₀⟩ := ‹Nonempty V₁›
    obtain ⟨w₀⟩ := ‹Nonempty V₂›
    have hu := hreg (.inl u₀)
    have hw := hreg (.inr w₀)
    rw [degree_join_inl, h₁ u₀] at hu
    rw [degree_join_inr, h₂ w₀] at hw
    exact ⟨hu, hw⟩
  · rintro (u | w)
    · rw [degree_join_inl, h₁ u, hk₁]
    · rw [degree_join_inr, h₂ w, hk₂]

/-- Common neighbors of two left vertices `.inl u₁` and `.inl u₂` in `G₁.join G₂` number
`Fintype.card (G₁.commonNeighbors u₁ u₂) + Fintype.card V₂`. -/
theorem card_commonNeighbors_join_inl_inl (u₁ u₂ : V₁) :
    Fintype.card ((G₁.join G₂).commonNeighbors (.inl u₁) (.inl u₂)) =
      Fintype.card (G₁.commonNeighbors u₁ u₂) + Fintype.card V₂ := by
  classical
  have e : (G₁.join G₂).commonNeighbors (.inl u₁) (.inl u₂) ≃ G₁.commonNeighbors u₁ u₂ ⊕ V₂ :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl u => .inl ⟨u, hz⟩
        | .inr w => .inr w
      invFun := fun
        | .inl ⟨u, hu⟩ => ⟨.inl u, hu⟩
        | .inr w => ⟨.inr w, trivial, trivial⟩
      left_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
      right_inv := fun
        | .inl ⟨_, _⟩ => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- Common neighbors of two right vertices `.inr w₁` and `.inr w₂` in `G₁.join G₂` number
`Fintype.card (G₂.commonNeighbors w₁ w₂) + Fintype.card V₁`. -/
theorem card_commonNeighbors_join_inr_inr (w₁ w₂ : V₂) :
    Fintype.card ((G₁.join G₂).commonNeighbors (.inr w₁) (.inr w₂)) =
      Fintype.card (G₂.commonNeighbors w₁ w₂) + Fintype.card V₁ := by
  classical
  have e : (G₁.join G₂).commonNeighbors (.inr w₁) (.inr w₂) ≃ G₂.commonNeighbors w₁ w₂ ⊕ V₁ :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl u => .inr u
        | .inr w => .inl ⟨w, hz⟩
      invFun := fun
        | .inl ⟨w, hw⟩ => ⟨.inr w, hw⟩
        | .inr u => ⟨.inl u, trivial, trivial⟩
      left_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
      right_inv := fun
        | .inl ⟨_, _⟩ => rfl
        | .inr _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- Common neighbors of a left vertex `.inl u` and a right vertex `.inr w` in `G₁.join G₂` number
`G₁.degree u + G₂.degree w`. -/
theorem card_commonNeighbors_join_inl_inr (u : V₁) (w : V₂) :
    Fintype.card ((G₁.join G₂).commonNeighbors (.inl u) (.inr w)) =
      G₁.degree u + G₂.degree w := by
  classical
  have e : (G₁.join G₂).commonNeighbors (.inl u) (.inr w) ≃
      G₁.neighborSet u ⊕ G₂.neighborSet w :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl u' => .inl ⟨u', hz.1⟩
        | .inr w' => .inr ⟨w', hz.2⟩
      invFun := fun
        | .inl ⟨u', hu'⟩ => ⟨.inl u', hu', trivial⟩
        | .inr ⟨w', hw'⟩ => ⟨.inr w', trivial, hw'⟩
      left_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
      right_inv := fun
        | .inl ⟨_, _⟩ => rfl
        | .inr ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sum,
    G₁.card_neighborSet_eq_degree, G₂.card_neighborSet_eq_degree]

/-- Common neighbors of a right vertex `.inr w` and a left vertex `.inl u` in `G₁.join G₂` number
`G₁.degree u + G₂.degree w`. -/
theorem card_commonNeighbors_join_inr_inl (w : V₂) (u : V₁) :
    Fintype.card ((G₁.join G₂).commonNeighbors (.inr w) (.inl u)) =
      G₁.degree u + G₂.degree w := by
  have e : (G₁.join G₂).commonNeighbors (.inr w) (.inl u) ≃
      (G₁.join G₂).commonNeighbors (.inl u) (.inr w) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z, hz.2, hz.1⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z, hz.2, hz.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, card_commonNeighbors_join_inl_inr]

private lemma exists_adj_of_isRegularOfDegree_pos {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 0 < k) : ∃ u v : V, G.Adj u v := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hpos : 0 < G.degree u := by rw [hreg u]; exact hk
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp hpos
  exact ⟨u, v, huv⟩

private lemma eq_top_iff_deg_add_one_eq_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G = ⊤ ↔ k + 1 = Fintype.card V := by
  refine ⟨fun htop ↦ ?_, fun hcard ↦ ?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hv := hreg v
    have htopv : G.degree v = Fintype.card V - 1 :=
      (G.degree_eq_card_sub_one v).mpr fun w hvw ↦ by rw [htop]; simp [hvw]
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  · ext u v
    refine ⟨fun huv ↦ (top_adj u v).mpr huv.ne, fun huv ↦ ?_⟩
    have hdeg : G.degree u = Fintype.card V - 1 := by rw [hreg u]; omega
    exact (G.degree_eq_card_sub_one u).mp hdeg ((top_adj u v).mp huv)

end Helpers

/-! ### 2. Edge-Regularity of the Join -/

section EdgeRegularJoin

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Sharp characterization of when the complete join `G₁.join G₂` of an `(n₁, k₁, l₁)`-edge-regular
graph and an `(n₂, k₂, l₂)`-edge-regular graph is `(n₁ + n₂, k, l)`-edge-regular. No positivity
condition on `k₁` or `k₂` is assumed; internal common-neighbor equations apply only when the
corresponding factor has positive degree. -/
theorem isEdgeRegularWith_join_iff {n₁ k₁ l₁ n₂ k₂ l₂ k l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁.join G₂).IsEdgeRegularWith (n₁ + n₂) k l ↔
      k₁ + n₂ = k ∧ k₂ + n₁ = k ∧
      (0 < k₁ → l₁ + n₂ = l) ∧
      (0 < k₂ → l₂ + n₁ = l) ∧
      k₁ + k₂ = l := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  rw [isEdgeRegularWith_iff]
  constructor
  · rintro ⟨_, _, hreg, hcn⟩
    obtain ⟨hk₁, hk₂⟩ := (isRegularOfDegree_join_iff h₁.regular h₂.regular).mp hreg
    rw [h₂.card_eq] at hk₁
    rw [h₁.card_eq] at hk₂
    refine ⟨hk₁, hk₂, fun hk1 ↦ ?_, fun hk2 ↦ ?_, ?_⟩
    · obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_isRegularOfDegree_pos h₁.regular hk1
      have hc := hcn (.inl u₁) (.inl u₂) (join_adj_inl.mpr hu)
      rw [card_commonNeighbors_join_inl_inl, h₁.card_commonNeighbors_eq hu, h₂.card_eq] at hc
      exact hc
    · obtain ⟨w₁, w₂, hw⟩ := exists_adj_of_isRegularOfDegree_pos h₂.regular hk2
      have hc := hcn (.inr w₁) (.inr w₂) (join_adj_inr.mpr hw)
      rw [card_commonNeighbors_join_inr_inr, h₂.card_commonNeighbors_eq hw, h₁.card_eq] at hc
      exact hc
    · obtain ⟨u⟩ := h₁.nonempty
      obtain ⟨w⟩ := h₂.nonempty
      have hc := hcn (.inl u) (.inr w) (join_adj_inl_inr u w)
      rw [card_commonNeighbors_join_inl_inr, h₁.degree_eq u, h₂.degree_eq w] at hc
      exact hc
  · rintro ⟨hk₁, hk₂, hl₁, hl₂, hlcross⟩
    refine ⟨by simp [Fintype.card_sum, h₁.card_eq, h₂.card_eq], Nat.add_pos_left h₁.pos n₂, ?_, ?_⟩
    · rw [isRegularOfDegree_join_iff h₁.regular h₂.regular, h₁.card_eq, h₂.card_eq]
      exact ⟨hk₁, hk₂⟩
    · rintro (u₁ | w₁) (u₂ | w₂) hadj
      · rw [join_adj_inl] at hadj
        have hkpos : 0 < k₁ := by rw [← h₁.degree_eq u₁]; exact hadj.degree_pos_left
        rw [card_commonNeighbors_join_inl_inl, h₁.card_commonNeighbors_eq hadj, h₂.card_eq]
        exact hl₁ hkpos
      · rw [card_commonNeighbors_join_inl_inr, h₁.degree_eq u₁, h₂.degree_eq w₂]
        exact hlcross
      · rw [card_commonNeighbors_join_inr_inl, h₁.degree_eq u₂, h₂.degree_eq w₁]
        exact hlcross
      · rw [join_adj_inr] at hadj
        have hkpos : 0 < k₂ := by rw [← h₂.degree_eq w₁]; exact hadj.degree_pos_left
        rw [card_commonNeighbors_join_inr_inr, h₂.card_commonNeighbors_eq hadj, h₁.card_eq]
        exact hl₂ hkpos

/-- Characterization of when the complete join `G₁.join G₂` of two edge-regular graphs with
positive degrees `0 < k₁` and `0 < k₂` is `(n₁ + n₂, k, l)`-edge-regular. -/
theorem isEdgeRegularWith_join_iff_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ k l : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁.join G₂).IsEdgeRegularWith (n₁ + n₂) k l ↔
      k₁ + n₂ = k ∧ k₂ + n₁ = k ∧ l₁ + n₂ = l ∧ l₂ + n₁ = l ∧ k₁ + k₂ = l := by
  rw [isEdgeRegularWith_join_iff h₁ h₂]
  simp only [hk₁, hk₂, true_implies]

/-- Sharp parameter-free characterization of when the join `G₁.join G₂` of two edge-regular graphs
is edge-regular. -/
theorem isEdgeRegular_join_iff {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂) :
    (G₁.join G₂).IsEdgeRegular ↔
      k₁ + n₂ = k₂ + n₁ ∧ (0 < k₁ → l₁ + n₂ = k₁ + k₂) ∧ (0 < k₂ → l₂ + n₁ = k₁ + k₂) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  refine ⟨?_, ?_⟩
  · rintro ⟨n, k, l, h⟩
    have hn : n = n₁ + n₂ := by rw [← h.card_eq, Fintype.card_sum, h₁.card_eq, h₂.card_eq]
    subst hn
    obtain ⟨hk₁, hk₂, hl₁, hl₂, hlcross⟩ := (isEdgeRegularWith_join_iff h₁ h₂).mp h
    exact ⟨hk₁.trans hk₂.symm, fun hpos ↦ (hl₁ hpos).trans hlcross.symm,
      fun hpos ↦ (hl₂ hpos).trans hlcross.symm⟩
  · rintro ⟨hk, hl₁, hl₂⟩
    exact ⟨n₁ + n₂, k₁ + n₂, k₁ + k₂,
      (isEdgeRegularWith_join_iff h₁ h₂).mpr ⟨rfl, hk.symm, hl₁, hl₂, rfl⟩⟩

/-- Parameter-free characterization of when the join `G₁.join G₂` of two positive-degree
edge-regular graphs is edge-regular. -/
theorem isEdgeRegular_join_iff_of_pos {n₁ k₁ l₁ n₂ k₂ l₂ : ℕ}
    (h₁ : G₁.IsEdgeRegularWith n₁ k₁ l₁) (h₂ : G₂.IsEdgeRegularWith n₂ k₂ l₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (G₁.join G₂).IsEdgeRegular ↔
      k₁ + n₂ = k₂ + n₁ ∧ l₁ + n₂ = k₁ + k₂ ∧ l₂ + n₁ = k₁ + k₂ := by
  rw [isEdgeRegular_join_iff h₁ h₂]
  simp only [hk₁, hk₂, true_implies]

end EdgeRegularJoin

/-! ### 3. Pseudo Strong Regularity of the Join -/

section PseudoSRGJoin

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Sharp characterization of when the complete join `G₁.join G₂` of an `(n₁, k₁, μ₁)`-pseudo
strongly regular graph and an `(n₂, k₂, μ₂)`-pseudo strongly regular graph is
`(n₁ + n₂, k, μ)`-pseudo strongly regular. The equations `μ₁ + n₂ = μ` and `μ₂ + n₁ = μ` are
required only when the corresponding factor is non-complete. -/
theorem isPseudoSRGWith_join_iff {n₁ k₁ μ₁ n₂ k₂ μ₂ k μ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    (G₁.join G₂).IsPseudoSRGWith (n₁ + n₂) k μ ↔
      k₁ + n₂ = k ∧ k₂ + n₁ = k ∧ (G₁ ≠ ⊤ → μ₁ + n₂ = μ) ∧ (G₂ ≠ ⊤ → μ₂ + n₁ = μ) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  rw [isPseudoSRGWith_iff]
  constructor
  · rintro ⟨_, _, hreg, hcn⟩
    obtain ⟨hk₁, hk₂⟩ := (isRegularOfDegree_join_iff h₁.regular h₂.regular).mp hreg
    rw [h₂.card_eq] at hk₁
    rw [h₁.card_eq] at hk₂
    refine ⟨hk₁, hk₂, fun htop₁ ↦ ?_, fun htop₂ ↦ ?_⟩
    · obtain ⟨u₁, u₂, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop₁
      have hc := hcn (Sum.inl_injective.ne hne) (fun h ↦ hna (join_adj_inl.mp h))
      rw [card_commonNeighbors_join_inl_inl, h₁.card_commonNeighbors_eq_of_not_adj hne hna,
        h₂.card_eq] at hc
      exact hc
    · obtain ⟨w₁, w₂, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop₂
      have hc := hcn (Sum.inr_injective.ne hne) (fun h ↦ hna (join_adj_inr.mp h))
      rw [card_commonNeighbors_join_inr_inr, h₂.card_commonNeighbors_eq_of_not_adj hne hna,
        h₁.card_eq] at hc
      exact hc
  · rintro ⟨hk₁, hk₂, hμ₁, hμ₂⟩
    refine ⟨by simp [Fintype.card_sum, h₁.card_eq, h₂.card_eq], Nat.add_pos_left h₁.pos n₂, ?_, ?_⟩
    · rw [isRegularOfDegree_join_iff h₁.regular h₂.regular, h₁.card_eq, h₂.card_eq]
      exact ⟨hk₁, hk₂⟩
    · rintro (u₁ | w₁) (u₂ | w₂) hne hna
      · have hne' : u₁ ≠ u₂ := fun h ↦ hne (congrArg Sum.inl h)
        have hna' : ¬ G₁.Adj u₁ u₂ := fun h ↦ hna (join_adj_inl.mpr h)
        have htop₁ : G₁ ≠ ⊤ := fun htop ↦ hna' (htop ▸ (top_adj u₁ u₂).mpr hne')
        rw [card_commonNeighbors_join_inl_inl, h₁.card_commonNeighbors_eq_of_not_adj hne' hna',
          h₂.card_eq]
        exact hμ₁ htop₁
      · exact (hna (join_adj_inl_inr u₁ w₂)).elim
      · exact (hna (join_adj_inr_inl w₁ u₂)).elim
      · have hne' : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inr h)
        have hna' : ¬ G₂.Adj w₁ w₂ := fun h ↦ hna (join_adj_inr.mpr h)
        have htop₂ : G₂ ≠ ⊤ := fun htop ↦ hna' (htop ▸ (top_adj w₁ w₂).mpr hne')
        rw [card_commonNeighbors_join_inr_inr, h₂.card_commonNeighbors_eq_of_not_adj hne' hna',
          h₁.card_eq]
        exact hμ₂ htop₂

private lemma ne_top_right_of_join_deg {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂)
    (hne₁ : G₁ ≠ ⊤) (hdeg : k₁ + n₂ = k₂ + n₁) : G₂ ≠ ⊤ := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  intro htop₂
  have hc₂ : k₂ + 1 = n₂ := by
    rw [← h₂.card_eq]
    exact (eq_top_iff_deg_add_one_eq_card h₂.regular).mp htop₂
  have hlt₁ : k₁ + 1 < n₁ := h₁.deg_add_one_lt_card_of_ne_top hne₁
  omega

/-- Characterization of when `G₁.join G₂` is `(n₁ + n₂, k, μ)`-pseudo strongly regular under
`G₁ ≠ ⊤` (which automatically forces `G₂ ≠ ⊤` when `k₁ + n₂ = k₂ + n₁`). -/
theorem isPseudoSRGWith_join_iff_of_ne_top {n₁ k₁ μ₁ n₂ k₂ μ₂ k μ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂)
    (hne₁ : G₁ ≠ ⊤) :
    (G₁.join G₂).IsPseudoSRGWith (n₁ + n₂) k μ ↔
      k₁ + n₂ = k ∧ k₂ + n₁ = k ∧ μ₁ + n₂ = μ ∧ μ₂ + n₁ = μ := by
  rw [isPseudoSRGWith_join_iff h₁ h₂]
  refine ⟨fun ⟨hk₁, hk₂, hμ₁, hμ₂⟩ ↦ ?_, fun ⟨hk₁, hk₂, hμ₁, hμ₂⟩ ↦
    ⟨hk₁, hk₂, fun _ ↦ hμ₁, fun _ ↦ hμ₂⟩⟩
  have hne₂ : G₂ ≠ ⊤ := ne_top_right_of_join_deg h₁ h₂ hne₁ (hk₁.trans hk₂.symm)
  exact ⟨hk₁, hk₂, hμ₁ hne₁, hμ₂ hne₂⟩

/-- Sharp parameter-free characterization of when `G₁.join G₂` of two pseudo strongly regular
graphs is pseudo strongly regular. -/
theorem isPseudoStronglyRegular_join_iff {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂) :
    (G₁.join G₂).IsPseudoStronglyRegular ↔
      k₁ + n₂ = k₂ + n₁ ∧ (G₁ ≠ ⊤ → μ₁ + n₂ = μ₂ + n₁) := by
  have _ : Nonempty V₁ := h₁.nonempty
  have _ : Nonempty V₂ := h₂.nonempty
  refine ⟨?_, ?_⟩
  · rintro ⟨n, k, μ, h⟩
    have hn : n = n₁ + n₂ := by rw [← h.card_eq, Fintype.card_sum, h₁.card_eq, h₂.card_eq]
    subst hn
    obtain ⟨hk₁, hk₂, hμ₁, hμ₂⟩ := (isPseudoSRGWith_join_iff h₁ h₂).mp h
    refine ⟨hk₁.trans hk₂.symm, fun hne₁ ↦ ?_⟩
    have hne₂ := ne_top_right_of_join_deg h₁ h₂ hne₁ (hk₁.trans hk₂.symm)
    exact (hμ₁ hne₁).trans (hμ₂ hne₂).symm
  · rintro ⟨hk, hμ⟩
    refine ⟨n₁ + n₂, k₁ + n₂, μ₁ + n₂, (isPseudoSRGWith_join_iff h₁ h₂).mpr ⟨rfl, hk.symm, ?_, ?_⟩⟩
    · intro _; rfl
    · intro hne₂
      have hne₁ : G₁ ≠ ⊤ := fun htop₁ ↦ by
        have hc₁ : k₁ + 1 = n₁ := by
          rw [← h₁.card_eq]
          exact (eq_top_iff_deg_add_one_eq_card h₁.regular).mp htop₁
        have hlt₂ : k₂ + 1 < n₂ := h₂.deg_add_one_lt_card_of_ne_top hne₂
        omega
      exact (hμ hne₁).symm

/-- Parameter-free characterization of when `G₁.join G₂` of two pseudo strongly regular graphs
with `G₁ ≠ ⊤` is pseudo strongly regular. -/
theorem isPseudoStronglyRegular_join_iff_of_ne_top {n₁ k₁ μ₁ n₂ k₂ μ₂ : ℕ}
    (h₁ : G₁.IsPseudoSRGWith n₁ k₁ μ₁) (h₂ : G₂.IsPseudoSRGWith n₂ k₂ μ₂)
    (hne₁ : G₁ ≠ ⊤) :
    (G₁.join G₂).IsPseudoStronglyRegular ↔ k₁ + n₂ = k₂ + n₁ ∧ μ₁ + n₂ = μ₂ + n₁ := by
  rw [isPseudoStronglyRegular_join_iff h₁ h₂]
  simp only [hne₁, ne_eq, not_false_eq_true, forall_true_left]

end PseudoSRGJoin

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The octahedral graph `cycleGraph 4 ∨ ⊥₂` is `(6, 4, 2)`-edge-regular, showing that `0 < k₂`
is essential in `isEdgeRegularWith_join_iff_of_pos`: `⊥₂` is `(2, 0, 0)`-edge-regular, yet
`0 + 4 ≠ 2`. -/
theorem isEdgeRegularWith_cycleGraph_four_join_bot_two :
    ((cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))).IsEdgeRegularWith 6 4 2 := by
  have hbot : (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 0 :=
    ⟨rfl, by decide, fun _ ↦ rfl, fun _ _ h ↦ h.elim⟩
  exact (isEdgeRegularWith_join_iff isEdgeRegularWith_cycleGraph_four hbot).mpr
    ⟨rfl, rfl, fun _ ↦ rfl, fun h ↦ absurd h (by decide), rfl⟩

/-- The join `cycleGraph 4 ∨ cycleGraph 4` is `(8, 6, 4)`-edge-regular (positive witness with
`0 < k₁` and `0 < k₂`). -/
theorem isEdgeRegularWith_cycleGraph_four_join_cycleGraph_four :
    ((cycleGraph 4).join (cycleGraph 4)).IsEdgeRegularWith 8 6 4 :=
  (isEdgeRegularWith_join_iff_of_pos isEdgeRegularWith_cycleGraph_four
    isEdgeRegularWith_cycleGraph_four (by decide) (by decide)).mpr
    ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The join `cycleGraph 4 ∨ cycleGraph 4` is `(8, 6, 6)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_cycleGraph_four_join_cycleGraph_four :
    ((cycleGraph 4).join (cycleGraph 4)).IsPseudoSRGWith 8 6 6 := by
  have hc4 : (cycleGraph 4).IsPseudoSRGWith 4 2 2 :=
    isSRGWith_cycleGraph_four.isPseudoSRGWith (by decide)
  exact (isPseudoSRGWith_join_iff hc4 hc4).mpr
    ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The join `cycleGraph 4 ∨ cycleGraph 4` is strongly regular with parameters `(8, 6, 4, 6)`
and non-complete. -/
theorem isSRGWith_cycleGraph_four_join_cycleGraph_four :
    ((cycleGraph 4).join (cycleGraph 4)).IsSRGWith 8 6 4 6 ∧
      (cycleGraph 4).join (cycleGraph 4) ≠ ⊤ := by
  refine ⟨(isSRGWith_iff_isEdgeRegularWith_and_isPseudoSRGWith (by decide)).mpr
    ⟨isEdgeRegularWith_cycleGraph_four_join_cycleGraph_four,
      isPseudoSRGWith_cycleGraph_four_join_cycleGraph_four⟩, fun htop ↦ ?_⟩
  have hadj : ((cycleGraph 4).join (cycleGraph 4)).Adj (.inl 0) (.inl 2) :=
    htop ▸ (top_adj (Sum.inl (0 : Fin 4)) (Sum.inl (2 : Fin 4))).mpr (by decide)
  exact absurd hadj (by decide)

/-- The complete join `K₁ ∨ K₂ ≃ K₃` is `(3, 2, 0)`-pseudo strongly regular, demonstrating why
`G₁ ≠ ⊤` is needed in `isPseudoSRGWith_join_iff_of_ne_top`: `K₁` is `(1, 0, 0)`-pseudo strongly
regular and `K₂` is `(2, 1, 0)`-pseudo strongly regular, yet `0 + 2 ≠ 0 + 1`. -/
theorem isPseudoSRGWith_top_one_join_top_two :
    ((⊤ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 2))).IsPseudoSRGWith 3 2 0 := by
  have ht₁ := isPseudoSRGWith_top_fin 1 (by decide) 0
  have ht₂ := isPseudoSRGWith_top_fin 2 (by decide) 0
  exact (isPseudoSRGWith_join_iff ht₁ ht₂).mpr
    ⟨rfl, rfl, fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩

/-- The join `(cycleGraph 4)ᶜ ∨ ⊥₃` is `4`-regular on `7` vertices yet not pseudo strongly
regular: both factors are non-complete pseudo strongly regular graphs satisfying
`k₁ + n₂ = k₂ + n₁ = 4`, yet `μ₁ + n₂ = 3 ≠ 4 = μ₂ + n₁`. -/
theorem not_isPseudoStronglyRegular_compl_cycleGraph_four_join_bot_three :
    ¬ ((cycleGraph 4)ᶜ.join (⊥ : SimpleGraph (Fin 3))).IsPseudoStronglyRegular := by
  have hc : (cycleGraph 4)ᶜ.IsPseudoSRGWith 4 1 0 := by
    simpa using isEdgeRegularWith_cycleGraph_four.compl_isPseudoSRGWith
  have hb : (⊥ : SimpleGraph (Fin 3)).IsPseudoSRGWith 3 0 0 :=
    isPseudoSRGWith_bot_fin 3 (by decide)
  have hne : (cycleGraph 4)ᶜ ≠ ⊤ := fun htop ↦ by
    have hadj : (cycleGraph 4)ᶜ.Adj 0 1 := htop ▸ (top_adj (0 : Fin 4) 1).mpr (by decide)
    exact absurd hadj (by decide)
  rw [isPseudoStronglyRegular_join_iff_of_ne_top hc hb hne]
  decide

end Witnesses

end Papers.arxiv_2110_02101
