module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Lagrangian

/-!
# Section 3 Three-Part Host and Sparse Alteration (`arXiv:2112.14943v1`)

Three-part vertex partition `(V₁, V₂, V₃)` of `Fin (5 * m)`, the base `3`-uniform host hypergraph
`G(5m)` with exact hyperedge count `10 * m ^ 3 - 3 * m ^ 2`, and the altered host hypergraph
`G^*(5m)` obtained by inserting a `3`-uniform hypergraph `A` into `V₁` with uniform-weight
Lagrangian lower bound `2 / 25 + 1 / (25 * (5 * m)) ≤ λ(G^*(5m))`, for Zilong Yan and Yuejian
Peng, *"Non-jumping Turán densities of hypergraphs"* (`arXiv:2112.14943v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14943.yanPengSec3Part1`, `yanPengSec3Part1Emb`, `yanPengSec3Part2`,
  `yanPengSec3Part3`, `card_yanPengSec3Part1`, `card_yanPengSec3Part2`, `card_yanPengSec3Part3`,
  `yanPengSec3Part1_union_part2_union_part3`.
- `Papers.arxiv_2112_14943.yanPengSec3Host`, `sum_three_part_host_eq`,
  `card_edges_yanPengSec3Host`, `cast_card_edges_yanPengSec3Host`,
  `induce_yanPengSec3Part1_yanPengSec3Host_edges_eq_empty`.
- `Papers.arxiv_2112_14943.yanPengSec3AlteredHost`,
  `mem_edges_yanPengSec3AlteredHost_and_not_subset_part1_iff`,
  `card_edges_yanPengSec3AlteredHost`, `cast_card_edges_div_yanPengSec3AlteredHost_ge`,
  `lagrangian_yanPengSec3AlteredHost_ge`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  &  (Section 3, lines 246–251): `yanPengSec3Part1`,
  `yanPengSec3Part1Emb`, `yanPengSec3Part2`, `yanPengSec3Part3`, `yanPengSec3Host`,
  `card_edges_yanPengSec3Host`, `cast_card_edges_yanPengSec3Host`,
  `induce_yanPengSec3Part1_yanPengSec3Host_edges_eq_empty`.
-  (Section 3, lines 268–274): `yanPengSec3AlteredHost`,
  `card_edges_yanPengSec3AlteredHost`, `cast_card_edges_div_yanPengSec3AlteredHost_ge`,
  `lagrangian_yanPengSec3AlteredHost_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Three-part vertex partition of `Fin (5 * m)` -/

/-- First vertex part `V₁ = {v ∈ Fin (5 * m) | v < 2 * m}` of size `2 * m`. -/
def yanPengSec3Part1 (m : ℕ) : Finset (Fin (5 * m)) :=
  univ.filter fun v ↦ v.1 < 2 * m

theorem yanPengSec3Part1_def (m : ℕ) :
    yanPengSec3Part1 m = univ.filter fun v ↦ v.1 < 2 * m := by rfl

@[simp, grind =] theorem mem_yanPengSec3Part1_iff {m : ℕ} {v : Fin (5 * m)} :
    v ∈ yanPengSec3Part1 m ↔ v.1 < 2 * m := by simp [yanPengSec3Part1_def]

/-- Canonical order-preserving embedding `Fin (2 * m) ↪ Fin (5 * m)` onto `yanPengSec3Part1 m`. -/
def yanPengSec3Part1Emb (m : ℕ) : Fin (2 * m) ↪ Fin (5 * m) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

theorem yanPengSec3Part1Emb_def (m : ℕ) :
    yanPengSec3Part1Emb m = ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  rfl

@[simp, grind =] theorem yanPengSec3Part1Emb_apply (m : ℕ) (i : Fin (2 * m)) :
    yanPengSec3Part1Emb m i = ⟨i.1, by omega⟩ := by rfl

theorem yanPengSec3Part1Emb_mem_yanPengSec3Part1 (m : ℕ) (i : Fin (2 * m)) :
    yanPengSec3Part1Emb m i ∈ yanPengSec3Part1 m := by simp

/-- Second vertex part `V₂ = {v ∈ Fin (5 * m) | 2 * m ≤ v < 4 * m}` of size `2 * m`. -/
def yanPengSec3Part2 (m : ℕ) : Finset (Fin (5 * m)) :=
  univ.filter fun v ↦ 2 * m ≤ v.1 ∧ v.1 < 4 * m

theorem yanPengSec3Part2_def (m : ℕ) :
    yanPengSec3Part2 m = univ.filter fun v ↦ 2 * m ≤ v.1 ∧ v.1 < 4 * m := by rfl

@[simp, grind =] theorem mem_yanPengSec3Part2_iff {m : ℕ} {v : Fin (5 * m)} :
    v ∈ yanPengSec3Part2 m ↔ 2 * m ≤ v.1 ∧ v.1 < 4 * m := by simp [yanPengSec3Part2_def]

/-- Third vertex part `V₃ = {v ∈ Fin (5 * m) | 4 * m ≤ v}` of size `m`. -/
def yanPengSec3Part3 (m : ℕ) : Finset (Fin (5 * m)) :=
  univ.filter fun v ↦ 4 * m ≤ v.1

theorem yanPengSec3Part3_def (m : ℕ) :
    yanPengSec3Part3 m = univ.filter fun v ↦ 4 * m ≤ v.1 := by rfl

@[simp, grind =] theorem mem_yanPengSec3Part3_iff {m : ℕ} {v : Fin (5 * m)} :
    v ∈ yanPengSec3Part3 m ↔ 4 * m ≤ v.1 := by simp [yanPengSec3Part3_def]

/-- The first and second vertex parts of `Fin (5 * m)` are disjoint. -/
theorem disjoint_yanPengSec3Part1_yanPengSec3Part2 (m : ℕ) :
    Disjoint (yanPengSec3Part1 m) (yanPengSec3Part2 m) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  rw [mem_yanPengSec3Part1_iff] at h1; rw [mem_yanPengSec3Part2_iff] at h2; omega

/-- The first and third vertex parts of `Fin (5 * m)` are disjoint. -/
theorem disjoint_yanPengSec3Part1_yanPengSec3Part3 (m : ℕ) :
    Disjoint (yanPengSec3Part1 m) (yanPengSec3Part3 m) := by
  rw [Finset.disjoint_left]; intro v h1 h3
  rw [mem_yanPengSec3Part1_iff] at h1; rw [mem_yanPengSec3Part3_iff] at h3; omega

/-- The second and third vertex parts of `Fin (5 * m)` are disjoint. -/
theorem disjoint_yanPengSec3Part2_yanPengSec3Part3 (m : ℕ) :
    Disjoint (yanPengSec3Part2 m) (yanPengSec3Part3 m) := by
  rw [Finset.disjoint_left]; intro v h2 h3
  rw [mem_yanPengSec3Part2_iff] at h2; rw [mem_yanPengSec3Part3_iff] at h3; omega

/-- The three vertex parts partition `Fin (5 * m)`. -/
theorem yanPengSec3Part1_union_part2_union_part3 (m : ℕ) :
    yanPengSec3Part1 m ∪ yanPengSec3Part2 m ∪ yanPengSec3Part3 m = univ := by
  ext v; simp only [mem_union, mem_yanPengSec3Part1_iff, mem_yanPengSec3Part2_iff,
    mem_yanPengSec3Part3_iff, mem_univ, iff_true]; omega

/-- Cardinality of the first vertex part `yanPengSec3Part1 m`. -/
@[simp] theorem card_yanPengSec3Part1 (m : ℕ) : #(yanPengSec3Part1 m) = 2 * m := by
  have heq : yanPengSec3Part1 m = univ.map (yanPengSec3Part1Emb m) := by
    ext v; simp only [mem_yanPengSec3Part1_iff, mem_map, mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [heq, card_map, card_univ, Fintype.card_fin]

/-- Cardinality of the second vertex part `yanPengSec3Part2 m`. -/
@[simp] theorem card_yanPengSec3Part2 (m : ℕ) : #(yanPengSec3Part2 m) = 2 * m := by
  rw [← card_range (2 * m)]
  exact card_bij (fun v _ ↦ v.1 - 2 * m)
    (fun v hv ↦ by have := mem_yanPengSec3Part2_iff.mp hv; rw [mem_range]; omega)
    (fun v₁ hv₁ v₂ hv₂ h ↦ Fin.ext (by
      have := mem_yanPengSec3Part2_iff.mp hv₁
      have := mem_yanPengSec3Part2_iff.mp hv₂; omega))
    (fun k hk ↦ ⟨⟨2 * m + k, by have := mem_range.mp hk; omega⟩,
      by simp only [mem_yanPengSec3Part2_iff]; have := mem_range.mp hk; omega, by dsimp; omega⟩)

/-- Cardinality of the third vertex part `yanPengSec3Part3 m`. -/
@[simp] theorem card_yanPengSec3Part3 (m : ℕ) : #(yanPengSec3Part3 m) = m := by
  conv_rhs => rw [← card_range m]
  exact card_bij (fun v _ ↦ v.1 - 4 * m)
    (fun v hv ↦ by have := mem_yanPengSec3Part3_iff.mp hv; rw [mem_range]; omega)
    (fun v₁ hv₁ v₂ hv₂ h ↦ Fin.ext (by
      have := mem_yanPengSec3Part3_iff.mp hv₁
      have := mem_yanPengSec3Part3_iff.mp hv₂; omega))
    (fun k hk ↦ ⟨⟨4 * m + k, by have := mem_range.mp hk; omega⟩,
      by simp only [mem_yanPengSec3Part3_iff]; omega, by dsimp; omega⟩)

/-! ### 2. Base three-part host hypergraph `G(5m)` -/

private lemma three_part_inter_union {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ P₃ : Finset α} (hcov : P₁ ∪ P₂ ∪ P₃ = univ) (e : Finset α) :
    (e ∩ P₁) ∪ (e ∩ P₂) ∪ (e ∩ P₃) = e := by
  rw [← inter_union_distrib_left, ← inter_union_distrib_left, hcov, inter_univ]

private lemma card_inter_three_parts {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ P₃ : Finset α} (hd12 : Disjoint P₁ P₂) (hd13 : Disjoint P₁ P₃)
    (hd23 : Disjoint P₂ P₃) (hcov : P₁ ∪ P₂ ∪ P₃ = univ) (e : Finset α) :
    #(e ∩ P₁) + #(e ∩ P₂) + #(e ∩ P₃) = #e := by
  have h12 : Disjoint (e ∩ P₁) (e ∩ P₂) := hd12.mono inter_subset_right inter_subset_right
  have h12_3 : Disjoint ((e ∩ P₁) ∪ (e ∩ P₂)) (e ∩ P₃) :=
    disjoint_union_left.mpr ⟨hd13.mono inter_subset_right inter_subset_right,
      hd23.mono inter_subset_right inter_subset_right⟩
  rw [← card_union_of_disjoint h12, ← card_union_of_disjoint h12_3, three_part_inter_union hcov e]

private lemma union_three_inter_parts {α : Type*} [DecidableEq α]
    {P₁ P₂ P₃ e₁ e₂ e₃ : Finset α} (hd12 : Disjoint P₁ P₂) (hd13 : Disjoint P₁ P₃)
    (hd23 : Disjoint P₂ P₃) (hs1 : e₁ ⊆ P₁) (hs2 : e₂ ⊆ P₂) (hs3 : e₃ ⊆ P₃) :
    (e₁ ∪ e₂ ∪ e₃) ∩ P₁ = e₁ ∧ (e₁ ∪ e₂ ∪ e₃) ∩ P₂ = e₂ ∧ (e₁ ∪ e₂ ∪ e₃) ∩ P₃ = e₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext x; simp only [mem_inter, mem_union]; exact
    ⟨fun ⟨hx, hP⟩ ↦ hx.elim (fun h ↦ h.elim
        (fun h1 ↦ by
          first | exact h1 | exact False.elim (Finset.disjoint_left.mp hd12 (hs1 h1) hP)
                | exact False.elim (Finset.disjoint_left.mp hd13 (hs1 h1) hP))
        (fun h2 ↦ by
          first | exact h2 | exact False.elim (Finset.disjoint_left.mp hd12 hP (hs2 h2))
                | exact False.elim (Finset.disjoint_left.mp hd23 (hs2 h2) hP)))
        (fun h3 ↦ by
          first | exact h3 | exact False.elim (Finset.disjoint_left.mp hd13 hP (hs3 h3))
                | exact False.elim (Finset.disjoint_left.mp hd23 hP (hs3 h3))),
      fun hx ↦ by first | exact ⟨Or.inl (Or.inl hx), hs1 hx⟩
                        | exact ⟨Or.inl (Or.inr hx), hs2 hx⟩
                        | exact ⟨Or.inr hx, hs3 hx⟩⟩)

private lemma sum_filter_part_profile_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ P₃ : Finset α} (hd12 : Disjoint P₁ P₂) (hd13 : Disjoint P₁ P₃)
    (hd23 : Disjoint P₂ P₃) (hcov : P₁ ∪ P₂ ∪ P₃ = univ)
    {c₁ c₂ c₃ : ℕ} (hc : c₁ + c₂ + c₃ = 3) (w : α → ℝ) :
    ∑ e ∈ ((univ : Finset α).powersetCard 3).filter (fun e ↦
        #(e ∩ P₁) = c₁ ∧ #(e ∩ P₂) = c₂ ∧ #(e ∩ P₃) = c₃), ∏ v ∈ e, w v =
      (∑ e₁ ∈ P₁.powersetCard c₁, ∏ v ∈ e₁, w v) *
        (∑ e₂ ∈ P₂.powersetCard c₂, ∏ v ∈ e₂, w v) *
        (∑ e₃ ∈ P₃.powersetCard c₃, ∏ v ∈ e₃, w v) := by
  have hprod : (∑ e₁ ∈ P₁.powersetCard c₁, ∏ v ∈ e₁, w v) *
        (∑ e₂ ∈ P₂.powersetCard c₂, ∏ v ∈ e₂, w v) *
        (∑ e₃ ∈ P₃.powersetCard c₃, ∏ v ∈ e₃, w v) =
      ∑ p ∈ (P₁.powersetCard c₁ ×ˢ P₂.powersetCard c₂) ×ˢ P₃.powersetCard c₃,
        ((∏ v ∈ p.1.1, w v) * (∏ v ∈ p.1.2, w v)) * (∏ v ∈ p.2, w v) := by
    rw [sum_mul_sum, ← sum_product', sum_mul_sum, ← sum_product']
  rw [hprod]
  refine (sum_bij' (fun p _ ↦ p.1.1 ∪ p.1.2 ∪ p.2)
    (fun e _ ↦ ((e ∩ P₁, e ∩ P₂), e ∩ P₃)) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨e₁, e₂⟩, e₃⟩ hp
    rcases mem_product.mp hp with ⟨hp12, hp3⟩; rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
    rcases mem_powersetCard.mp hp1 with ⟨hs1, hc1⟩
    rcases mem_powersetCard.mp hp2 with ⟨hs2, hc2⟩
    rcases mem_powersetCard.mp hp3 with ⟨hs3, hc3⟩
    rcases union_three_inter_parts hd12 hd13 hd23 hs1 hs2 hs3 with ⟨hu1, hu2, hu3⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [← card_inter_three_parts hd12 hd13 hd23 hcov, hu1, hu2, hu3, hc1, hc2, hc3, hc]
    · rw [hu1, hu2, hu3]; exact ⟨hc1, hc2, hc3⟩
  · intro e he; rcases mem_filter.mp he with ⟨_, hc1, hc2, hc3⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hc1⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, hc2⟩⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, hc3⟩⟩
  · rintro ⟨⟨e₁, e₂⟩, e₃⟩ hp
    rcases mem_product.mp hp with ⟨hp12, hp3⟩; rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
    rcases union_three_inter_parts hd12 hd13 hd23 (mem_powersetCard.mp hp1).1
      (mem_powersetCard.mp hp2).1 (mem_powersetCard.mp hp3).1 with ⟨hu1, hu2, hu3⟩
    exact Prod.ext (Prod.ext hu1 hu2) hu3
  · intro e _; exact three_part_inter_union hcov e
  · rintro ⟨⟨e₁, e₂⟩, e₃⟩ hp
    rcases mem_product.mp hp with ⟨hp12, hp3⟩; rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
    have hs1 := (mem_powersetCard.mp hp1).1; have hs2 := (mem_powersetCard.mp hp2).1
    have hs3 := (mem_powersetCard.mp hp3).1
    rw [prod_union (disjoint_union_left.mpr ⟨hd13.mono hs1 hs3, hd23.mono hs2 hs3⟩),
      prod_union (hd12.mono hs1 hs2)]

/-- Base `3`-uniform host hypergraph `G(5m)` on `Fin (5 * m)` whose edges have vertex-part
intersection profiles `(1, 1, 1)`, `(2, 1, 0)`, or `(0, 2, 1)` across `(V₁, V₂, V₃)`. -/
def yanPengSec3Host (m : ℕ) : UniformHypergraph 3 (Fin (5 * m)) where
  edges := ((univ : Finset (Fin (5 * m))).powersetCard 3).filter fun e ↦
    (#(e ∩ yanPengSec3Part1 m) = 1 ∧ #(e ∩ yanPengSec3Part2 m) = 1 ∧
      #(e ∩ yanPengSec3Part3 m) = 1) ∨
    (#(e ∩ yanPengSec3Part1 m) = 2 ∧ #(e ∩ yanPengSec3Part2 m) = 1) ∨
    (#(e ∩ yanPengSec3Part2 m) = 2 ∧ #(e ∩ yanPengSec3Part3 m) = 1)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

theorem yanPengSec3Host_def (m : ℕ) :
    yanPengSec3Host m =
      ⟨((univ : Finset (Fin (5 * m))).powersetCard 3).filter fun e ↦
        (#(e ∩ yanPengSec3Part1 m) = 1 ∧ #(e ∩ yanPengSec3Part2 m) = 1 ∧
          #(e ∩ yanPengSec3Part3 m) = 1) ∨
        (#(e ∩ yanPengSec3Part1 m) = 2 ∧ #(e ∩ yanPengSec3Part2 m) = 1) ∨
        (#(e ∩ yanPengSec3Part2 m) = 2 ∧ #(e ∩ yanPengSec3Part3 m) = 1),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =] theorem mem_edges_yanPengSec3Host_iff {m : ℕ} {e : Finset (Fin (5 * m))} :
    e ∈ (yanPengSec3Host m).edges ↔ #e = 3 ∧
      ((#(e ∩ yanPengSec3Part1 m) = 1 ∧ #(e ∩ yanPengSec3Part2 m) = 1 ∧
        #(e ∩ yanPengSec3Part3 m) = 1) ∨
      (#(e ∩ yanPengSec3Part1 m) = 2 ∧ #(e ∩ yanPengSec3Part2 m) = 1) ∨
      (#(e ∩ yanPengSec3Part2 m) = 2 ∧ #(e ∩ yanPengSec3Part3 m) = 1)) := by
  rw [yanPengSec3Host_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, hp⟩ ↦ ⟨hc, hp⟩, fun ⟨hc, hp⟩ ↦ ⟨⟨subset_univ e, hc⟩, hp⟩⟩

/-- No hyperedge of `yanPengSec3Host m` is contained in the first part `yanPengSec3Part1 m`. -/
theorem not_subset_yanPengSec3Part1_of_mem_edges_yanPengSec3Host {m : ℕ}
    {e : Finset (Fin (5 * m))} (he : e ∈ (yanPengSec3Host m).edges) :
    ¬ e ⊆ yanPengSec3Part1 m := by
  intro hsub
  rcases mem_edges_yanPengSec3Host_iff.mp he with ⟨hc, hp⟩
  have he1 : e ∩ yanPengSec3Part1 m = e := inter_eq_left.mpr hsub
  have he2 : e ∩ yanPengSec3Part2 m = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty]
    exact (disjoint_yanPengSec3Part1_yanPengSec3Part2 m).mono_left hsub
  rw [he1, he2, hc, card_empty] at hp; omega

/-- The subhypergraph of `yanPengSec3Host m` induced on `yanPengSec3Part1 m` has no edges. -/
@[simp] theorem induce_yanPengSec3Part1_yanPengSec3Host_edges_eq_empty (m : ℕ) :
    ((yanPengSec3Host m).induce (yanPengSec3Part1 m)).edges = ∅ := by
  ext e; simp only [mem_induce_edges_iff, notMem_empty, iff_false, not_and]
  exact not_subset_yanPengSec3Part1_of_mem_edges_yanPengSec3Host

/-- Weighted monomial sum identity over `3`-edges with intersection profiles `(1, 1, 1)`,
`(2, 1, 0)`, or `(0, 2, 1)` across a three-part partition `(P₁, P₂, P₃)` of a finite vertex type. -/
theorem sum_three_part_host_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ P₃ : Finset α} (hd12 : Disjoint P₁ P₂) (hd13 : Disjoint P₁ P₃)
    (hd23 : Disjoint P₂ P₃) (hcov : P₁ ∪ P₂ ∪ P₃ = univ) (w : α → ℝ) :
    ∑ e ∈ ((univ : Finset α).powersetCard 3).filter (fun e ↦
        (#(e ∩ P₁) = 1 ∧ #(e ∩ P₂) = 1 ∧ #(e ∩ P₃) = 1) ∨
        (#(e ∩ P₁) = 2 ∧ #(e ∩ P₂) = 1) ∨
        (#(e ∩ P₂) = 2 ∧ #(e ∩ P₃) = 1)), ∏ v ∈ e, w v =
      (∑ v ∈ P₁, w v) * (∑ v ∈ P₂, w v) * (∑ v ∈ P₃, w v) +
        (∑ e₁ ∈ P₁.powersetCard 2, ∏ v ∈ e₁, w v) * (∑ v ∈ P₂, w v) +
        (∑ e₂ ∈ P₂.powersetCard 2, ∏ v ∈ e₂, w v) * (∑ v ∈ P₃, w v) := by
  let S111 := ((univ : Finset α).powersetCard 3).filter fun e ↦
    #(e ∩ P₁) = 1 ∧ #(e ∩ P₂) = 1 ∧ #(e ∩ P₃) = 1
  let S210 := ((univ : Finset α).powersetCard 3).filter fun e ↦
    #(e ∩ P₁) = 2 ∧ #(e ∩ P₂) = 1 ∧ #(e ∩ P₃) = 0
  let S021 := ((univ : Finset α).powersetCard 3).filter fun e ↦
    #(e ∩ P₁) = 0 ∧ #(e ∩ P₂) = 2 ∧ #(e ∩ P₃) = 1
  have hEqSet : (((univ : Finset α).powersetCard 3).filter fun e ↦
      (#(e ∩ P₁) = 1 ∧ #(e ∩ P₂) = 1 ∧ #(e ∩ P₃) = 1) ∨
      (#(e ∩ P₁) = 2 ∧ #(e ∩ P₂) = 1) ∨ (#(e ∩ P₂) = 2 ∧ #(e ∩ P₃) = 1)) =
      S111 ∪ S210 ∪ S021 := by
    ext e; simp only [S111, S210, S021, mem_union, mem_filter, mem_powersetCard]
    have := card_inter_three_parts hd12 hd13 hd23 hcov e
    refine ⟨fun ⟨⟨hu, hc⟩, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hu, hc⟩, h⟩)
      · exact Or.inl (Or.inr ⟨⟨hu, hc⟩, h.1, h.2, by omega⟩)
      · exact Or.inr ⟨⟨hu, hc⟩, by omega, h.1, h.2⟩
    · rcases h with (⟨h1, h2⟩ | ⟨h1, h2, h3, _⟩) | ⟨h1, _, h2, h3⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr (Or.inl ⟨h2, h3⟩)⟩
      · exact ⟨h1, Or.inr (Or.inr ⟨h2, h3⟩)⟩
  have hd_a : Disjoint S111 S210 := by
    rw [Finset.disjoint_left]; intro e h1 h2; simp only [S111, S210, mem_filter] at h1 h2; omega
  have hd_b : Disjoint (S111 ∪ S210) S021 := by
    rw [disjoint_union_left]; refine ⟨?_, ?_⟩ <;>
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [S111, S210, S021, mem_filter] at h1 h2; omega
  have hp1 : ∀ Q : Finset α, ∑ d ∈ Q.powersetCard 1, ∏ v ∈ d, w v = ∑ v ∈ Q, w v := fun Q ↦ by
    rw [powersetCard_one, sum_map]; simp
  rw [hEqSet, sum_union hd_b, sum_union hd_a,
    sum_filter_part_profile_eq hd12 hd13 hd23 hcov (show 1 + 1 + 1 = 3 from rfl) w,
    sum_filter_part_profile_eq hd12 hd13 hd23 hcov (show 2 + 1 + 0 = 3 from rfl) w,
    sum_filter_part_profile_eq hd12 hd13 hd23 hcov (show 0 + 2 + 1 = 3 from rfl) w]
  simp [hp1, powersetCard_zero]

/-- Exact hyperedge count `#(yanPengSec3Host m).edges = 10 * m ^ 3 - 3 * m ^ 2`. -/
theorem card_edges_yanPengSec3Host (m : ℕ) :
    #(yanPengSec3Host m).edges = 10 * m ^ 3 - 3 * m ^ 2 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [card_eq_zero.mpr (eq_empty_of_forall_notMem fun e he ↦ by
      have hc := (yanPengSec3Host 0).edge_card e he
      have hle := card_le_univ e
      rw [Fintype.card_fin] at hle; omega)]; simp
  · have hle : 3 * m ^ 2 ≤ 10 * m ^ 3 := by nlinarith
    have hch2 : (2 * m).choose 2 = m * (2 * m - 1) := by
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have hcast : ((#(yanPengSec3Host m).edges : ℕ) : ℝ) = ((10 * m ^ 3 - 3 * m ^ 2 : ℕ) : ℝ) := by
      have hsum := sum_three_part_host_eq (disjoint_yanPengSec3Part1_yanPengSec3Part2 m)
        (disjoint_yanPengSec3Part1_yanPengSec3Part3 m)
        (disjoint_yanPengSec3Part2_yanPengSec3Part3 m)
        (yanPengSec3Part1_union_part2_union_part3 m) (fun _ ↦ (1 : ℝ))
      have hcard : (#(yanPengSec3Host m).edges : ℝ) =
          ∑ e ∈ ((univ : Finset (Fin (5 * m))).powersetCard 3).filter (fun e ↦
            (#(e ∩ yanPengSec3Part1 m) = 1 ∧ #(e ∩ yanPengSec3Part2 m) = 1 ∧
              #(e ∩ yanPengSec3Part3 m) = 1) ∨
            (#(e ∩ yanPengSec3Part1 m) = 2 ∧ #(e ∩ yanPengSec3Part2 m) = 1) ∨
            (#(e ∩ yanPengSec3Part2 m) = 2 ∧ #(e ∩ yanPengSec3Part3 m) = 1)),
            ∏ _v ∈ e, (1 : ℝ) := by
        rw [yanPengSec3Host_def]; simp
      rw [hcard, hsum]
      simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, card_powersetCard,
        card_yanPengSec3Part1, card_yanPengSec3Part2, card_yanPengSec3Part3, hch2]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub hle]
      push_cast; ring
    exact_mod_cast hcast

/-- Real-valued edge count identity for `yanPengSec3Host m` in terms of `t = 5 * m`. -/
theorem cast_card_edges_yanPengSec3Host (m : ℕ) :
    (#(yanPengSec3Host m).edges : ℝ) =
      2 * (5 * (m : ℝ)) ^ 3 / 25 - 3 * (5 * (m : ℝ)) ^ 2 / 25 := by
  have hle : 3 * m ^ 2 ≤ 10 * m ^ 3 := by
    rcases m.eq_zero_or_pos with rfl | hm <;> [simp; nlinarith]
  rw [card_edges_yanPengSec3Host, Nat.cast_sub hle]; push_cast; ring

/-! ### 3. Altered host hypergraph `G^*(5m)` -/

/-- Altered `3`-uniform host hypergraph `G^*(5m)` obtained by inserting `A` into the first vertex
part `yanPengSec3Part1 m` of `yanPengSec3Host m`. -/
def yanPengSec3AlteredHost (m : ℕ) (A : UniformHypergraph 3 (Fin (2 * m))) :
    UniformHypergraph 3 (Fin (5 * m)) where
  edges := (yanPengSec3Host m).edges ∪
    A.edges.map (Finset.mapEmbedding (yanPengSec3Part1Emb m)).toEmbedding
  edge_card e he := by
    rcases mem_union.mp he with hG | hA
    · exact (yanPengSec3Host m).edge_card e hG
    · rcases mem_map.mp hA with ⟨f, hf, rfl⟩; simpa using A.edge_card f hf

theorem yanPengSec3AlteredHost_def (m : ℕ) (A : UniformHypergraph 3 (Fin (2 * m))) :
    yanPengSec3AlteredHost m A =
      ⟨(yanPengSec3Host m).edges ∪
        A.edges.map (Finset.mapEmbedding (yanPengSec3Part1Emb m)).toEmbedding,
      fun e he ↦ by
        rcases mem_union.mp he with hG | hA
        · exact (yanPengSec3Host m).edge_card e hG
        · rcases mem_map.mp hA with ⟨f, hf, rfl⟩; simpa using A.edge_card f hf⟩ := by rfl

@[simp, grind =] theorem mem_edges_yanPengSec3AlteredHost_iff {m : ℕ}
    {A : UniformHypergraph 3 (Fin (2 * m))} {e : Finset (Fin (5 * m))} :
    e ∈ (yanPengSec3AlteredHost m A).edges ↔
      e ∈ (yanPengSec3Host m).edges ∨
        e ∈ A.edges.map (Finset.mapEmbedding (yanPengSec3Part1Emb m)).toEmbedding := by
  rw [yanPengSec3AlteredHost_def, mem_union]

private lemma subset_yanPengSec3Part1_of_mem_map_part1Emb {m : ℕ}
    {A : UniformHypergraph 3 (Fin (2 * m))} {e : Finset (Fin (5 * m))}
    (he : e ∈ A.edges.map (Finset.mapEmbedding (yanPengSec3Part1Emb m)).toEmbedding) :
    e ⊆ yanPengSec3Part1 m := by
  rcases mem_map.mp he with ⟨f, _, rfl⟩
  intro v hv; rcases mem_map.mp hv with ⟨i, _, rfl⟩
  exact yanPengSec3Part1Emb_mem_yanPengSec3Part1 m i

/-- Edges of `yanPengSec3AlteredHost m A` not contained in `yanPengSec3Part1 m` coincide with
the edges of the base host `yanPengSec3Host m`. -/
theorem mem_edges_yanPengSec3AlteredHost_and_not_subset_part1_iff {m : ℕ}
    {A : UniformHypergraph 3 (Fin (2 * m))} {e : Finset (Fin (5 * m))} :
    (e ∈ (yanPengSec3AlteredHost m A).edges ∧ ¬ e ⊆ yanPengSec3Part1 m) ↔
      e ∈ (yanPengSec3Host m).edges := by
  rw [mem_edges_yanPengSec3AlteredHost_iff]
  exact ⟨fun ⟨h, hnot⟩ ↦ h.elim id fun hA ↦ False.elim (hnot
      (subset_yanPengSec3Part1_of_mem_map_part1Emb hA)),
    fun hG ↦ ⟨Or.inl hG, not_subset_yanPengSec3Part1_of_mem_edges_yanPengSec3Host hG⟩⟩

/-- Edge count `#(yanPengSec3AlteredHost m A).edges = #(yanPengSec3Host m).edges + #A.edges`. -/
@[simp] theorem card_edges_yanPengSec3AlteredHost (m : ℕ)
    (A : UniformHypergraph 3 (Fin (2 * m))) :
    #(yanPengSec3AlteredHost m A).edges = #(yanPengSec3Host m).edges + #A.edges := by
  have hdisj : Disjoint (yanPengSec3Host m).edges
      (A.edges.map (Finset.mapEmbedding (yanPengSec3Part1Emb m)).toEmbedding) := by
    rw [Finset.disjoint_left]; intro e hG hA
    exact not_subset_yanPengSec3Part1_of_mem_edges_yanPengSec3Host hG
      (subset_yanPengSec3Part1_of_mem_map_part1Emb hA)
  rw [yanPengSec3AlteredHost_def, card_union_of_disjoint hdisj, card_map]

/-- Normalized edge-count lower bound `2 / 25 + 1 / (25 * (5 * m)) ≤ |E(G^*(5m))| / (5 * m) ^ 3`
when `1 ≤ m` and `(2 * m) ^ 2 ≤ #A.edges`. -/
theorem cast_card_edges_div_yanPengSec3AlteredHost_ge {m : ℕ} (hm : 1 ≤ m)
    {A : UniformHypergraph 3 (Fin (2 * m))}
    (hA : ((2 * m : ℕ) : ℝ) ^ 2 ≤ (#A.edges : ℝ)) :
    2 / 25 + 1 / (25 * (5 * (m : ℝ))) ≤
      (#(yanPengSec3AlteredHost m A).edges : ℝ) / (5 * (m : ℝ)) ^ 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : (0 : ℝ) < (5 * (m : ℝ)) ^ 3 := by positivity
  rw [card_edges_yanPengSec3AlteredHost, Nat.cast_add, cast_card_edges_yanPengSec3Host]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hA
  have hnum : (2 / 25 + 1 / (25 * (5 * (m : ℝ)))) * (5 * (m : ℝ)) ^ 3 ≤
      2 * (5 * (m : ℝ)) ^ 3 / 25 - 3 * (5 * (m : ℝ)) ^ 2 / 25 + (#A.edges : ℝ) := by
    have hid : (2 / 25 + 1 / (25 * (5 * (m : ℝ)))) * (5 * (m : ℝ)) ^ 3 =
        2 * (5 * (m : ℝ)) ^ 3 / 25 - 3 * (5 * (m : ℝ)) ^ 2 / 25 + (2 * (m : ℝ)) ^ 2 := by
      field_simp [hm_pos.ne']; ring
    linarith
  exact (le_div_iff₀ ht_pos).mpr hnum

/-- Uniform-weight Lagrangian lower bound `2 / 25 + 1 / (25 * (5 * m)) ≤ λ(G^*(5m))` when
`1 ≤ m` and `(2 * m) ^ 2 ≤ #A.edges`. -/
theorem lagrangian_yanPengSec3AlteredHost_ge {m : ℕ} (hm : 1 ≤ m)
    {A : UniformHypergraph 3 (Fin (2 * m))}
    (hA : ((2 * m : ℕ) : ℝ) ^ 2 ≤ (#A.edges : ℝ)) :
    2 / 25 + 1 / (25 * (5 * (m : ℝ))) ≤ (yanPengSec3AlteredHost m A).lagrangian := by
  have : Nonempty (Fin (5 * m)) := ⟨⟨0, by omega⟩⟩
  refine (cast_card_edges_div_yanPengSec3AlteredHost_ge hm hA).trans ?_
  have hcard : (Fintype.card (Fin (5 * m)) : ℝ) = 5 * (m : ℝ) := by
    rw [Fintype.card_fin]; push_cast; rfl
  simpa [hcard] using (yanPengSec3AlteredHost m A).card_edges_div_pow_le_lagrangian

end Papers.arxiv_2112_14943
