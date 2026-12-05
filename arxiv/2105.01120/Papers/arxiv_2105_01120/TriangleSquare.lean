module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, Pierre Hauweele, "Upper bounds on the average number of colors in
   the non-equivalent colorings of a graph", arXiv:2105.01120v1,
   https://arxiv.org/abs/2105.01120, DOI: https://doi.org/10.1007/s00373-023-02637-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01120.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import Mathlib.Tactic.Positivity
import Papers.arxiv_2105_01120.CompleteGraphSums

/-!
# Triangle–Square Average Color Comparison (`arXiv:2105.01120v1`)

Exact rational base evaluations and the threshold-reversal comparison between
`replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4` ($p K_3 \cup C_4$) and
`replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))`
($(p + 1) K_3 \cup K_1$) for `SimpleGraph.avgColorCount`, from Alain Hertz, Hadrien Mélot,
Sébastien Bonte, Gauvain Devillez, and Pierre Hauweele, *Upper bounds on the average number of
colors in the non-equivalent colorings of a graph* (`arXiv:2105.01120v1`).

## Main declarations

- **Base evaluations for $p \in \{0, 1\}$**:
  `avgColorCount_top_fin_three_sum_top_fin_one`,
  `avgColorCount_triangles_zero_sum_cycleGraph_four`,
  `avgColorCount_triangles_one_sum_top_fin_one`,
  `avgColorCount_triangles_two_sum_top_fin_one`,
  `avgColorCount_triangles_one_sum_cycleGraph_four`.
- **Color-partition properties of replicated triangles `replicateGraph p K₃`**:
  `colorPartitionCount_triangles_eq_zero_of_lt`,
  `colorPartitionCount_triangles_three_pos`,
  `colorPartitionCount_triangles_three_lt_four`.
- **Triangle–square dichotomy and isomorphism-transfer forms**:
  `avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two`,
  `avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le`,
  `avgColorCount_triangles_comparison`,
  `avgColorCount_lt_of_iso_triangles_sum_C4_lt_two`,
  `avgColorCount_lt_of_iso_triangles_sum_K1_lt_C4`,
  and `triangleSquare_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`):

- Section 4 (lines 699–700 and 836–837):
  `avgColorCount_top_fin_three_sum_top_fin_one`,
  `avgColorCount_triangles_zero_sum_cycleGraph_four`,
  `avgColorCount_triangles_one_sum_top_fin_one`,
  `avgColorCount_triangles_two_sum_top_fin_one`,
  `avgColorCount_triangles_one_sum_cycleGraph_four`.
- Section 4 (`S(p K₃, 3) < S(p K₃, 4)` for $p \ge 2$, lines 881–884):
  `colorPartitionCount_triangles_eq_zero_of_lt`,
  `colorPartitionCount_triangles_three_pos`,
  `colorPartitionCount_triangles_three_lt_four`.
- Section 4 (Theorem 4.8, ``, lines 825–916):
  `avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two`,
  `avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le`,
  `avgColorCount_triangles_comparison`,
  `avgColorCount_lt_of_iso_triangles_sum_C4_lt_two`,
  `avgColorCount_lt_of_iso_triangles_sum_K1_lt_C4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph

section TriangleUnionsAndBase

private def replicateGraphZeroSumIso {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) :
    (replicateGraph 0 H₁ ⊕g H₂) ≃g H₂ where
  toEquiv :=
    { toFun := fun | Sum.inl ⟨i, _⟩ => Fin.elim0 i | Sum.inr w => w
      invFun := Sum.inr
      left_inv := by rintro (⟨i, _⟩ | w); exacts [Fin.elim0 i, rfl]
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (⟨i, _⟩ | w₁) (⟨j, _⟩ | w₂)
    exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 j, by simp]

private lemma sum_range_top_fin_three (w : ℕ → ℕ) :
    ∑ k ∈ Finset.range (Nat.card (Fin 3) + 1),
      w k * (⊤ : SimpleGraph (Fin 3)).colorPartitionCount k = w 3 := by
  rw [Nat.card_fin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp [SimpleGraph.colorPartitionCount_top (V := Fin 3)]

/-- Exact rational evaluation `A(K₃ ⊕g K₁) = 13 / 4`. -/
theorem avgColorCount_top_fin_three_sum_top_fin_one :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount = 13 / 4 := by
  have hB : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell = 4 := by
    rw [graphicalBell_sum_top_one, SimpleGraph.graphicalTwoBell_top,
      SimpleGraph.graphicalBell_top, Nat.card_fin]
  have hT : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell = 13 := by
    rw [graphicalTwoBell_sum_top_one, sum_range_top_fin_three]; decide
  rw [SimpleGraph.avgColorCount_def, hT, hB]
  norm_num

/-- Exact rational evaluation `A(0 K₃ ⊕g C₄) = 3`. -/
theorem avgColorCount_triangles_zero_sum_cycleGraph_four :
    (replicateGraph 0 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount = 3 := by
  rw [(replicateGraphZeroSumIso (⊤ : SimpleGraph (Fin 3)) (cycleGraph 4)).avgColorCount_eq,
    SimpleGraph.avgColorCount_cycleGraph_four]

/-- Exact rational evaluation `A(1 K₃ ⊕g K₁) = 13 / 4`. -/
theorem avgColorCount_triangles_one_sum_top_fin_one :
    (replicateGraph 1 (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).avgColorCount = 13 / 4 := by
  rw [(Iso.sumCongr (replicateGraphOneIso (⊤ : SimpleGraph (Fin 3))) Iso.refl).avgColorCount_eq,
    avgColorCount_top_fin_three_sum_top_fin_one]

/-- Exact rational evaluation `A(2 K₃ ⊕g K₁) = 778 / 175`. -/
theorem avgColorCount_triangles_two_sum_top_fin_one :
    (replicateGraph 2 (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).avgColorCount = 778 / 175 := by
  have e : replicateGraph 2 (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)) ≃g
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ⊕g (⊤ : SimpleGraph (Fin 1)) :=
    Iso.sumCongr (replicateGraphTwoIso (⊤ : SimpleGraph (Fin 3))) Iso.refl
  have hB : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
      (⊤ : SimpleGraph (Fin 1))).graphicalBell = 175 := by
    rw [graphicalBell_sum_complete_three_one_range, sum_range_top_fin_three]; decide
  have hT : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
      (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell = 778 := by
    rw [graphicalTwoBell_sum_complete_three_one_range, sum_range_top_fin_three]; decide
  rw [e.avgColorCount_eq, SimpleGraph.avgColorCount_def, hT, hB]
  norm_num

/-- Exact rational evaluation `A(1 K₃ ⊕g C₄) = 684 / 154`. -/
theorem avgColorCount_triangles_one_sum_cycleGraph_four :
    (replicateGraph 1 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount = 684 / 154 := by
  have e : replicateGraph 1 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4 ≃g
      (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4 :=
    Iso.sumCongr (replicateGraphOneIso (⊤ : SimpleGraph (Fin 3))) Iso.refl
  have hB2 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell = 13 := by
    rw [graphicalBell_sum_complete_two_range, sum_range_top_fin_three]; decide
  have hB3 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell = 34 := by
    rw [graphicalBell_sum_complete_three_range, sum_range_top_fin_three]; decide
  have hB31 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
      (⊤ : SimpleGraph (Fin 1))).graphicalBell = 175 := by
    rw [graphicalBell_sum_complete_three_one_range, sum_range_top_fin_three]; decide
  have hT2 :
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell = 47 := by
    rw [graphicalTwoBell_sum_complete_two_range, sum_range_top_fin_three]; decide
  have hT3 :
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell = 141 := by
    rw [graphicalTwoBell_sum_complete_three_range, sum_range_top_fin_three]; decide
  have hT31 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
      (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell = 778 := by
    rw [graphicalTwoBell_sum_complete_three_one_range, sum_range_top_fin_three]; decide
  have hB : ((⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).graphicalBell = 154 := by
    rw [graphicalBell_sum_cycleGraph_four, hB31, hB3, hB2]
  have hT : ((⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).graphicalTwoBell = 684 := by
    rw [graphicalTwoBell_sum_cycleGraph_four, hT31, hT3, hT2]
  rw [e.avgColorCount_eq, SimpleGraph.avgColorCount_def, hT, hB]
  norm_num

/-- For `1 ≤ p` and `k < 3`, the replicated disjoint union of `p` triangles has no `k`-color
partitions: `S(p K₃, k) = 0`. -/
theorem colorPartitionCount_triangles_eq_zero_of_lt {p k : ℕ} (hp : 1 ≤ p) (hk : k < 3) :
    (replicateGraph p (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [(replicateGraphSuccIso q (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq k]
  exact colorPartitionCount_sum_top_eq_zero_of_lt _ hk

/-- For `1 ≤ p`, the replicated disjoint union of `p` triangles has at least one `3`-color
partition: `0 < S(p K₃, 3)`. -/
theorem colorPartitionCount_triangles_three_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < (replicateGraph p (⊤ : SimpleGraph (Fin 3))).colorPartitionCount 3 := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [(replicateGraphOneIso (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq 3,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]
    decide
  | succ q hq ih =>
    have : Nonempty (Fin q × Fin 3) := ⟨(⟨0, hq⟩, 0)⟩
    have h0 := colorPartitionCount_triangles_eq_zero_of_lt hq (k := 0) (by decide)
    have h1 := colorPartitionCount_triangles_eq_zero_of_lt hq (k := 1) (by decide)
    have h2 := colorPartitionCount_triangles_eq_zero_of_lt hq (k := 2) (by decide)
    rw [(replicateGraphSuccIso q (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq 3,
      colorPartitionCount_sum_complete_three]
    norm_num [h0, h1, h2]
    exact ih

/-- For `2 ≤ p`, the replicated disjoint union of `p` triangles satisfies
`S(p K₃, 3) < S(p K₃, 4)`. -/
theorem colorPartitionCount_triangles_three_lt_four {p : ℕ} (hp : 2 ≤ p) :
    (replicateGraph p (⊤ : SimpleGraph (Fin 3))).colorPartitionCount 3 <
      (replicateGraph p (⊤ : SimpleGraph (Fin 3))).colorPartitionCount 4 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  have : Nonempty (Fin q × Fin 3) := ⟨(⟨0, hq⟩, 0)⟩
  have hpos := colorPartitionCount_triangles_three_pos hq
  have h0 := colorPartitionCount_triangles_eq_zero_of_lt hq (k := 0) (by decide)
  have h1 := colorPartitionCount_triangles_eq_zero_of_lt hq (k := 1) (by decide)
  have h2 := colorPartitionCount_triangles_eq_zero_of_lt hq (k := 2) (by decide)
  rw [(replicateGraphSuccIso q (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq 3,
    (replicateGraphSuccIso q (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq 4,
    colorPartitionCount_sum_complete_three, colorPartitionCount_sum_complete_three]
  norm_num [h0, h1, h2]
  omega

end TriangleUnionsAndBase

section TriangleSquareComparison

private def triPolyA (x : ℤ) : ℤ := x ^ 4 + x ^ 3 + 5 * x ^ 2 + 6 * x + 4
private def triPolyB (x : ℤ) : ℤ := -x ^ 4 + x ^ 3 - 4 * x ^ 2 - x - 1
private def triPolyC (x : ℤ) : ℤ := x ^ 5 + x ^ 4 + 9 * x ^ 3 + 15 * x ^ 2 + 21 * x + 13
private def triPolyD (x : ℤ) : ℤ := -x ^ 3 + x ^ 2 - x

private def triDiagPoly (k : ℤ) : ℤ :=
  triPolyA k * triPolyB k - triPolyC k * triPolyD k

private def triOffDiagPoly (k' k : ℤ) : ℤ :=
  triPolyA k * triPolyB k' - triPolyC k * triPolyD k' +
    triPolyA k' * triPolyB k - triPolyC k' * triPolyD k

private lemma triDiagPoly_eq (k : ℤ) :
    triDiagPoly k = k ^ 6 + k ^ 5 - 5 * k ^ 4 - 19 * k ^ 3 - 19 * k ^ 2 + 3 * k - 4 := by
  dsimp only [triDiagPoly, triPolyA, triPolyB, triPolyC, triPolyD]; ring

private lemma triDiagPoly_three : triDiagPoly 3 = -112 := by rw [triDiagPoly_eq]; norm_num

private lemma triDiagPoly_four : triDiagPoly 4 = 2328 := by rw [triDiagPoly_eq]; norm_num

private lemma triDiagPoly_pos_of_four_le {k : ℕ} (hk : 4 ≤ k) : 0 < triDiagPoly k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hid : triDiagPoly ((4 + t : ℕ) : ℤ) =
      (t : ℤ) ^ 6 + 25 * (t : ℤ) ^ 5 + 255 * (t : ℤ) ^ 4 + 1341 * (t : ℤ) ^ 3 +
        3753 * (t : ℤ) ^ 2 + 5083 * (t : ℤ) + 2328 := by
    rw [triDiagPoly_eq]; push_cast; ring
  rw [hid]; positivity

private lemma triOffDiagPoly_eq (k' k : ℤ) :
    triOffDiagPoly k' k =
      (k ^ 3 - k ^ 2 + k) * k' ^ 5 -
        (2 * k ^ 4 - k ^ 3 + 10 * k ^ 2 + 6 * k + 5) * k' ^ 4 +
        (k ^ 5 + k ^ 4 + 20 * k ^ 3 + 7 * k ^ 2 + 35 * k + 16) * k' ^ 3 -
        (k ^ 5 + 10 * k ^ 4 - 7 * k ^ 3 + 70 * k ^ 2 + 35 * k + 34) * k' ^ 2 +
        (k ^ 5 - 6 * k ^ 4 + 35 * k ^ 3 - 35 * k ^ 2 + 30 * k + 3) * k' -
        5 * k ^ 4 + 16 * k ^ 3 - 34 * k ^ 2 + 3 * k - 8 := by
  dsimp only [triOffDiagPoly, triPolyA, triPolyB, triPolyC, triPolyD]; ring

private lemma triOffDiagPoly_shifted_pos (i j : ℕ) :
    0 < triOffDiagPoly ((i + 3 : ℕ) : ℤ) ((j + i + 4 : ℕ) : ℤ) := by
  have hid : triOffDiagPoly ((i + 3 : ℕ) : ℤ) ((j + i + 4 : ℕ) : ℤ) =
      ((j : ℤ) ^ 2 + 2 * (j : ℤ) + 3) * (i : ℤ) ^ 6 +
        (3 * (j : ℤ) ^ 3 + 25 * (j : ℤ) ^ 2 + 47 * (j : ℤ) + 63) * (i : ℤ) ^ 5 +
        (3 * (j : ℤ) ^ 4 + 52 * (j : ℤ) ^ 3 + 243 * (j : ℤ) ^ 2 + 437 * (j : ℤ) + 533) *
          (i : ℤ) ^ 4 +
        ((j : ℤ) ^ 5 + 37 * (j : ℤ) ^ 4 + 338 * (j : ℤ) ^ 3 + 1154 * (j : ℤ) ^ 2 +
          2017 * (j : ℤ) + 2267) * (i : ℤ) ^ 3 +
        (8 * (j : ℤ) ^ 5 + 161 * (j : ℤ) ^ 4 + 997 * (j : ℤ) ^ 3 + 2713 * (j : ℤ) ^ 2 +
          4692 * (j : ℤ) + 4873) * (i : ℤ) ^ 2 +
        (22 * (j : ℤ) ^ 5 + 290 * (j : ℤ) ^ 4 + 1258 * (j : ℤ) ^ 3 + 2729 * (j : ℤ) ^ 2 +
          4784 * (j : ℤ) + 4443) * (i : ℤ) +
        21 * (j : ℤ) ^ 5 + 172 * (j : ℤ) ^ 4 + 440 * (j : ℤ) ^ 3 + 575 * (j : ℤ) ^ 2 +
          1112 * (j : ℤ) + 602 := by
    rw [triOffDiagPoly_eq]; push_cast; ring
  rw [hid]
  positivity

private lemma sum_sum_eq_diag_add_lt (M : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range M, F k k' =
      ∑ k ∈ Finset.range M, F k k +
        ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range k, (F k k' + F k' k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    simp only [Finset.sum_add_distrib]
    rw [ih]
    simp only [Finset.sum_add_distrib]
    ring

private lemma bilinear_diag_offdiag_expansion (M : ℕ) (a b c d S : ℕ → ℤ) :
    (∑ k ∈ Finset.range M, a k * S k) * (∑ k' ∈ Finset.range M, b k' * S k') -
        (∑ k ∈ Finset.range M, c k * S k) * (∑ k' ∈ Finset.range M, d k' * S k') =
      ∑ k ∈ Finset.range M, (a k * b k - c k * d k) * S k ^ 2 +
        ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range k,
          (a k * b k' - c k * d k' + a k' * b k - c k' * d k) * (S k * S k') := by
  let F : ℕ → ℕ → ℤ := fun k k' ↦ (a k * b k' - c k * d k') * (S k * S k')
  have hprod : ∀ f g : ℕ → ℤ, (∑ k ∈ Finset.range M, f k * S k) *
      (∑ k' ∈ Finset.range M, g k' * S k') =
      ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range M, (f k * g k') * (S k * S k') := fun f g ↦ by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff :
      ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range M, (a k * b k') * (S k * S k') -
        ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range M, (c k * d k') * (S k * S k') =
      ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range M, F k k' := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k' _ ↦ by dsimp only [F]; ring
  rw [hprod a b, hprod c d, hdiff, sum_sum_eq_diag_add_lt M F]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [F]; ring
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by dsimp only [F]; ring

private lemma avgColorCount_sum_K1_lt_C4_of_triangle_props {V : Type*} [Finite V]
    (G : SimpleGraph V) (hcard : 4 ≤ Nat.card V)
    (h0 : ∀ k < 3, G.colorPartitionCount k = 0)
    (hpos3 : 0 < G.colorPartitionCount 3)
    (h34 : G.colorPartitionCount 3 < G.colorPartitionCount 4) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount <
      (G ⊕g cycleGraph 4).avgColorCount := by
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff]
  let S : ℕ → ℤ := fun k ↦ G.colorPartitionCount k
  let M : ℕ := Nat.card V + 1
  have hBadd := congrArg (Nat.cast (R := ℤ)) (graphicalBell_sum_cycleGraph_four_add G)
  have hTadd := congrArg (Nat.cast (R := ℤ)) (graphicalTwoBell_sum_cycleGraph_four_add G)
  push_cast at hBadd hTadd
  have hdelta :
      ((G ⊕g cycleGraph 4).graphicalTwoBell : ℤ) *
          (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell -
        ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell : ℤ) *
          (G ⊕g cycleGraph 4).graphicalBell =
      ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell : ℤ) *
          ((G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell -
            (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell) -
        ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell : ℤ) *
          ((G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell -
            (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell) := by
    have hBC : ((G ⊕g cycleGraph 4).graphicalBell : ℤ) =
        (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell -
          (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell +
          (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell := by linarith
    have hTC : ((G ⊕g cycleGraph 4).graphicalTwoBell : ℤ) =
        (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell -
          (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell +
          (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell := by linarith
    rw [hBC, hTC]; ring
  have hB31 : ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell : ℤ) =
      ∑ k ∈ Finset.range M, triPolyA k * S k := by
    rw [graphicalBell_sum_complete_three_one_range, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [triPolyA, S]; push_cast; ring
  have hT23 : ((G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell : ℤ) -
      (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell =
      ∑ k ∈ Finset.range M, triPolyB k * S k := by
    rw [graphicalTwoBell_sum_complete_two_range, graphicalTwoBell_sum_complete_three_range,
      Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [triPolyB, S]; push_cast; ring
  have hT31 :
      ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell : ℤ) =
      ∑ k ∈ Finset.range M, triPolyC k * S k := by
    rw [graphicalTwoBell_sum_complete_three_one_range, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [triPolyC, S]; push_cast; ring
  have hB23 : ((G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell : ℤ) -
      (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell =
      ∑ k ∈ Finset.range M, triPolyD k * S k := by
    rw [graphicalBell_sum_complete_two_range, graphicalBell_sum_complete_three_range,
      Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [triPolyD, S]; push_cast; ring
  have hval :
      ((G ⊕g cycleGraph 4).graphicalTwoBell : ℤ) *
          (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell -
        ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell : ℤ) *
          (G ⊕g cycleGraph 4).graphicalBell =
      ∑ k ∈ Finset.range M, (triPolyA k * triPolyB k - triPolyC k * triPolyD k) * S k ^ 2 +
        ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range k,
          (triPolyA k * triPolyB k' - triPolyC k * triPolyD k' +
            triPolyA k' * triPolyB k - triPolyC k' * triPolyD k) * (S k * S k') := by
    rw [hdelta, hB31, hT23, hT31, hB23, bilinear_diag_offdiag_expansion]
  have hdiag_pos : 0 < ∑ k ∈ Finset.range M,
      (triPolyA k * triPolyB k - triPolyC k * triPolyD k) * S k ^ 2 := by
    have hM5 : 5 ≤ M := by dsimp only [M]; omega
    rw [← Finset.sum_range_add_sum_Ico _ hM5,
      show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 by rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hS0 : S 0 = 0 := by simp [S, h0 0 (by decide)]
    have hS1 : S 1 = 0 := by simp [S, h0 1 (by decide)]
    have hS2 : S 2 = 0 := by simp [S, h0 2 (by decide)]
    have hS3_pos : 0 < S 3 := by dsimp only [S]; exact_mod_cast hpos3
    have hS34 : S 3 < S 4 := by dsimp only [S]; exact_mod_cast h34
    have hg3 : triPolyA 3 * triPolyB 3 - triPolyC 3 * triPolyD 3 = -112 := by
      simpa [triDiagPoly] using triDiagPoly_three
    have hg4 : triPolyA 4 * triPolyB 4 - triPolyC 4 * triPolyD 4 = 2328 := by
      simpa [triDiagPoly] using triDiagPoly_four
    have hpair_pos : 0 < (triPolyA 3 * triPolyB 3 - triPolyC 3 * triPolyD 3) * S 3 ^ 2 +
        (triPolyA 4 * triPolyB 4 - triPolyC 4 * triPolyD 4) * S 4 ^ 2 := by
      rw [hg3, hg4]; nlinarith
    have htail_nn : 0 ≤ ∑ k ∈ Finset.Ico 5 M,
        (triPolyA k * triPolyB k - triPolyC k * triPolyD k) * S k ^ 2 := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hgk : 0 < triPolyA k * triPolyB k - triPolyC k * triPolyD k :=
        triDiagPoly_pos_of_four_le (by omega)
      exact mul_nonneg hgk.le (sq_nonneg _)
    simp only [hS0, hS1, hS2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    push_cast
    linarith
  have hoff_nn : 0 ≤ ∑ k ∈ Finset.range M, ∑ k' ∈ Finset.range k,
      (triPolyA k * triPolyB k' - triPolyC k * triPolyD k' +
        triPolyA k' * triPolyB k - triPolyC k' * triPolyD k) * (S k * S k') := by
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun k' hk' ↦ ?_
    rw [Finset.mem_range] at hk'
    rcases lt_or_ge k' 3 with hk'3 | hk'3
    · have hSk' : S k' = 0 := by simp [S, h0 k' hk'3]
      simp [hSk']
    · obtain ⟨i, hi⟩ : ∃ i, k' = i + 3 := ⟨k' - 3, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, k = j + i + 4 := ⟨k - k' - 1, by omega⟩
      have hpos_h : 0 < triPolyA k * triPolyB k' - triPolyC k * triPolyD k' +
          triPolyA k' * triPolyB k - triPolyC k' * triPolyD k := by
        subst hi hj
        simpa [triOffDiagPoly] using triOffDiagPoly_shifted_pos i j
      exact mul_nonneg hpos_h.le (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hpos : 0 < ((G ⊕g cycleGraph 4).graphicalTwoBell : ℤ) *
        (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell -
      ((G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell : ℤ) *
        (G ⊕g cycleGraph 4).graphicalBell := by
    linarith [hval, hdiag_pos, hoff_nn]
  exact_mod_cast sub_pos.1 hpos

/-- Small-`p` branch of the triangle–square comparison: for `p = 0` or `p = 1`,
`A(p K₃ ⊕g C₄) < A((p + 1) K₃ ⊕g K₁)`. -/
theorem avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two {p : ℕ} (hp : p = 0 ∨ p = 1) :
    (replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount <
      (replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).avgColorCount := by
  rcases hp with rfl | rfl
  · rw [avgColorCount_triangles_zero_sum_cycleGraph_four,
      avgColorCount_triangles_one_sum_top_fin_one]
    norm_num
  · rw [avgColorCount_triangles_one_sum_cycleGraph_four,
      avgColorCount_triangles_two_sum_top_fin_one]
    norm_num

/-- Large-`p` branch of the triangle–square comparison: for `2 ≤ p`,
`A((p + 1) K₃ ⊕g K₁) < A(p K₃ ⊕g C₄)`. -/
theorem avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    (replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).avgColorCount <
      (replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount := by
  have e : replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)) ≃g
      replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)) :=
    Iso.sumCongr (replicateGraphSuccIso p (⊤ : SimpleGraph (Fin 3))) Iso.refl
  rw [e.avgColorCount_eq]
  have hcard : 4 ≤ Nat.card (Fin p × Fin 3) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
    omega
  exact avgColorCount_sum_K1_lt_C4_of_triangle_props _ hcard
    (fun k hk ↦ colorPartitionCount_triangles_eq_zero_of_lt (by omega) hk)
    (colorPartitionCount_triangles_three_pos (by omega))
    (colorPartitionCount_triangles_three_lt_four hp)

/-- Complete triangle–square threshold dichotomy:
`A(p K₃ ⊕g C₄) < A((p + 1) K₃ ⊕g K₁)` when `p = 0 ∨ p = 1`, and
`A((p + 1) K₃ ⊕g K₁) < A(p K₃ ⊕g C₄)` when `2 ≤ p`. -/
theorem avgColorCount_triangles_comparison (p : ℕ) :
    (p = 0 ∨ p = 1 →
      (replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount <
        (replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g
          (⊤ : SimpleGraph (Fin 1))).avgColorCount) ∧
    (2 ≤ p →
      (replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g
          (⊤ : SimpleGraph (Fin 1))).avgColorCount <
        (replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount) :=
  ⟨avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two,
    avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le⟩

/-- Isomorphism-transfer form of `avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two`:
for any finite graphs `G ≃g p K₃ ⊕g C₄` and `H ≃g (p + 1) K₃ ⊕g K₁` with `p = 0 ∨ p = 1`,
`G.avgColorCount < H.avgColorCount`. -/
theorem avgColorCount_lt_of_iso_triangles_sum_C4_lt_two {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p : ℕ} (hp : p = 0 ∨ p = 1)
    (eG : G ≃g replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4)
    (eH : H ≃g replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) :
    G.avgColorCount < H.avgColorCount := by
  rw [eG.avgColorCount_eq, eH.avgColorCount_eq]
  exact avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two hp

/-- Isomorphism-transfer form of `avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le`:
for any finite graphs `G ≃g (p + 1) K₃ ⊕g K₁` and `H ≃g p K₃ ⊕g C₄` with `2 ≤ p`,
`G.avgColorCount < H.avgColorCount`. -/
theorem avgColorCount_lt_of_iso_triangles_sum_K1_lt_C4 {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p : ℕ} (hp : 2 ≤ p)
    (eG : G ≃g replicateGraph (p + 1) (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)))
    (eH : H ≃g replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4) :
    G.avgColorCount < H.avgColorCount := by
  rw [eG.avgColorCount_eq, eH.avgColorCount_eq]
  exact avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le hp

end TriangleSquareComparison

section Witness

/-- Concrete non-vacuity and threshold-reversal witness for the triangle–square comparison at
`p = 0, 1, 2`: verifies `A(C₄) = 3 < 13 / 4 = A(K₃ ⊕g K₁)`,
`A(K₃ ⊕g C₄) = 684 / 154 < 778 / 175 = A(2 K₃ ⊕g K₁)`, and the reversed strict inequality
`A(3 K₃ ⊕g K₁) < A(2 K₃ ⊕g C₄)` at `p = 2`. -/
theorem triangleSquare_witness :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount = 13 / 4 ∧
      (cycleGraph 4).avgColorCount = 3 ∧
      (replicateGraph 2 (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).avgColorCount = 778 / 175 ∧
      (replicateGraph 1 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount = 684 / 154 ∧
      (replicateGraph 0 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount <
        (replicateGraph 1 (⊤ : SimpleGraph (Fin 3)) ⊕g
          (⊤ : SimpleGraph (Fin 1))).avgColorCount ∧
      (replicateGraph 1 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount <
        (replicateGraph 2 (⊤ : SimpleGraph (Fin 3)) ⊕g
          (⊤ : SimpleGraph (Fin 1))).avgColorCount ∧
      (replicateGraph 3 (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).avgColorCount <
        (replicateGraph 2 (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount :=
  ⟨avgColorCount_top_fin_three_sum_top_fin_one, SimpleGraph.avgColorCount_cycleGraph_four,
    avgColorCount_triangles_two_sum_top_fin_one, avgColorCount_triangles_one_sum_cycleGraph_four,
    avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two (Or.inl rfl),
    avgColorCount_replicate_triangles_sum_C4_lt_of_lt_two (Or.inr rfl),
    avgColorCount_replicate_triangles_sum_K1_lt_C4_of_two_le (le_refl 2)⟩

end Witness

end Papers.arxiv_2105_01120
