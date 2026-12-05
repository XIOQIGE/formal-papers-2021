module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marbarisha M. Kharkongor and
   Joseph Varghese Kureethara, "Maximum Number of Non-Intersecting Diagonals in Square Arrays",
   arXiv:2102.00547, https://arxiv.org/abs/2102.00547 (International Journal of Mathematical
   Archive, Vol. 11, no. 2, pp. 13-21, 2020). Original paper copyright (c) 2020-2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2102_00547.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $L$-Arrangement and Lower Bounds for Non-Intersecting $l$-Diagonals

Definition of the $L$-arrangement and its cardinality $L_l(n)$, disjointness, non-intersection,
layer-wise counting, exact closed-form cardinality $L_l(n)$ when $l + 1 \mid n$, and the
resulting lower bound $L_l(n) \le D_l(n)$ for the $L$-arrangement of positive $l$-diagonals in
an $n \times n$ square array.

## Main declarations

- **Definition of the $L$-arrangement and $L_l(n)$**:
  - `Papers.arxiv_2102_00547.lArrangementLayer`
  - `Papers.arxiv_2102_00547.lArrangement`
  - `Papers.arxiv_2102_00547.lArrangementCount`
- **Disjointness and non-intersection**:
  - `Papers.arxiv_2102_00547.lArrangementLayer_disjoint`
  - `Papers.arxiv_2102_00547.lArrangementLayer_not_intersects`
  - `Papers.arxiv_2102_00547.isNonIntersectingArrangement_lArrangement`
- **Layer cardinality and summation**:
  - `Papers.arxiv_2102_00547.card_lArrangementLayer`
  - `Papers.arxiv_2102_00547.lArrangementCount_eq_sum`
- **Exact closed form when `l + 1 ∣ n`**:
  - `Papers.arxiv_2102_00547.mul_lArrangementCount_add_eq`
  - `Papers.arxiv_2102_00547.dvd_sq_sub_mul_sub_two`
  - `Papers.arxiv_2102_00547.lArrangementCount_eq_int`
  - `Papers.arxiv_2102_00547.lArrangementCount_eq_rat`
  - `Papers.arxiv_2102_00547.lArrangementCount_eq_nat`
- **Lower bounds on `maxNonIntersectingDiagonals`**:
  - `Papers.arxiv_2102_00547.lArrangementCount_le_maxNonIntersectingDiagonals`
  - `Papers.arxiv_2102_00547.formula_le_maxNonIntersectingDiagonals_int`
  - `Papers.arxiv_2102_00547.formula_le_maxNonIntersectingDiagonals_rat`
  - `Papers.arxiv_2102_00547.formula_le_maxNonIntersectingDiagonals_nat`
- **Concrete non-vacuity benchmarks**:
  - `Papers.arxiv_2102_00547.lArrangementCount_two_three`
  - `Papers.arxiv_2102_00547.lArrangementCount_one_two`
  - `Papers.arxiv_2102_00547.isNonIntersectingArrangement_lArrangement_three_two`
  - `Papers.arxiv_2102_00547.three_le_maxNonIntersectingDiagonals_two_three`
  - `Papers.arxiv_2102_00547.lArrangementCount_one_four`
  - `Papers.arxiv_2102_00547.lArrangementCount_two_six`
  - `Papers.arxiv_2102_00547.lArrangementCount_three_eight`
  - `Papers.arxiv_2102_00547.twelve_le_maxNonIntersectingDiagonals_two_six`

## Source correspondence

Read against `main.tex` (`arXiv:2102.00547`):
- Section 1, `` (`lines 76–83`):
  `Papers.arxiv_2102_00547.lArrangementLayer`,
  `Papers.arxiv_2102_00547.lArrangement`,
  `Papers.arxiv_2102_00547.lArrangementCount`,
  `Papers.arxiv_2102_00547.lArrangementLayer_disjoint`,
  `Papers.arxiv_2102_00547.lArrangementLayer_not_intersects`,
  `Papers.arxiv_2102_00547.isNonIntersectingArrangement_lArrangement`.
- Section 2, `` (`lines 445–505`):
  `Papers.arxiv_2102_00547.card_lArrangementLayer`,
  `Papers.arxiv_2102_00547.lArrangementCount_eq_sum`,
  `Papers.arxiv_2102_00547.mul_lArrangementCount_add_eq`,
  `Papers.arxiv_2102_00547.dvd_sq_sub_mul_sub_two`,
  `Papers.arxiv_2102_00547.lArrangementCount_eq_int`,
  `Papers.arxiv_2102_00547.lArrangementCount_eq_rat`,
  `Papers.arxiv_2102_00547.lArrangementCount_eq_nat`.
- Section 2, `` (`lines 506–512`):
  `Papers.arxiv_2102_00547.lArrangementCount_le_maxNonIntersectingDiagonals`,
  `Papers.arxiv_2102_00547.formula_le_maxNonIntersectingDiagonals_int`,
  `Papers.arxiv_2102_00547.formula_le_maxNonIntersectingDiagonals_rat`,
  `Papers.arxiv_2102_00547.formula_le_maxNonIntersectingDiagonals_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00547

/-! ### 1. Definition of the $L$-Arrangement and $L_l(n)$ -/

section LArrangement

/-- The `j`-th $L$-shaped layer of positive $l$-diagonals in an $n \times n$ array: those starting
at `(j * (l + 1), y)` with `y ≥ j * (l + 1)` or `(x, j * (l + 1))` with `x ≥ j * (l + 1)`. -/
@[expose]
def lArrangementLayer (n l j : ℕ) : Finset (PosDiagonal n l) :=
  Finset.univ.filter fun d ↦
    (d.x = j * (l + 1) ∧ j * (l + 1) ≤ d.y) ∨ (d.y = j * (l + 1) ∧ j * (l + 1) ≤ d.x)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.lArrangementLayer`. -/
theorem lArrangementLayer_def (n l j : ℕ) :
    lArrangementLayer n l j = Finset.univ.filter fun d : PosDiagonal n l ↦
      (d.x = j * (l + 1) ∧ j * (l + 1) ≤ d.y) ∨ (d.y = j * (l + 1) ∧ j * (l + 1) ≤ d.x) := rfl

/-- Membership characterization for `Papers.arxiv_2102_00547.lArrangementLayer`. -/
@[simp, grind =]
theorem mem_lArrangementLayer_iff {n l j : ℕ} {d : PosDiagonal n l} :
    d ∈ lArrangementLayer n l j ↔
      (d.x = j * (l + 1) ∧ j * (l + 1) ≤ d.y) ∨ (d.y = j * (l + 1) ∧ j * (l + 1) ≤ d.x) := by
  simp [lArrangementLayer_def]

/-- Every diagonal in the `j`-th $L$-arrangement layer has `min d.x d.y = j * (l + 1)`. -/
theorem min_x_y_of_mem_lArrangementLayer {n l j : ℕ} {d : PosDiagonal n l}
    (hd : d ∈ lArrangementLayer n l j) : min d.x d.y = j * (l + 1) := by
  rw [mem_lArrangementLayer_iff] at hd
  omega

/-- The $L$-arrangement of positive $l$-diagonals in an $n \times n$ square array, formed by
repeating $L$-shaped layers until fewer than `l + 1` columns and rows remain. -/
@[expose]
def lArrangement (n l : ℕ) : Finset (PosDiagonal n l) :=
  (Finset.range (n / (l + 1))).biUnion (lArrangementLayer n l)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.lArrangement`. -/
theorem lArrangement_def (n l : ℕ) :
    lArrangement n l = (Finset.range (n / (l + 1))).biUnion (lArrangementLayer n l) := rfl

/-- Layer-wise membership characterization for `Papers.arxiv_2102_00547.lArrangement`. -/
theorem mem_lArrangement_iff_exists_layer {n l : ℕ} {d : PosDiagonal n l} :
    d ∈ lArrangement n l ↔ ∃ j < n / (l + 1), d ∈ lArrangementLayer n l j := by
  simp only [lArrangement_def, Finset.mem_biUnion, Finset.mem_range]

/-- Coordinate membership characterization for `Papers.arxiv_2102_00547.lArrangement`. -/
@[simp, grind =]
theorem mem_lArrangement_iff {n l : ℕ} {d : PosDiagonal n l} :
    d ∈ lArrangement n l ↔
      ∃ j < n / (l + 1),
        (d.x = j * (l + 1) ∧ j * (l + 1) ≤ d.y) ∨ (d.y = j * (l + 1) ∧ j * (l + 1) ≤ d.x) := by
  simp only [lArrangement_def, Finset.mem_biUnion, Finset.mem_range, mem_lArrangementLayer_iff]

/-- The number $L_l(n)$ of positive $l$-diagonals in the $L$-arrangement in an $n \times n$
array. -/
@[expose]
def lArrangementCount (l n : ℕ) : ℕ :=
  (lArrangement n l).card

/-- Definitional unfolding of `Papers.arxiv_2102_00547.lArrangementCount`. -/
theorem lArrangementCount_def (l n : ℕ) :
    lArrangementCount l n = (lArrangement n l).card := rfl

end LArrangement

/-! ### 2. Disjointness and Non-Intersection of the $L$-Arrangement -/

section DisjointnessAndNonIntersection

/-- Distinct $L$-arrangement layers in an $n \times n$ array are pairwise disjoint, since every
diagonal `d` in layer `j` satisfies `min d.x d.y = j * (l + 1)`. -/
theorem lArrangementLayer_disjoint (n l : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (lArrangementLayer n l) := by
  intro j₁ _ j₂ _ hj
  change Disjoint (lArrangementLayer n l j₁) (lArrangementLayer n l j₂)
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  have h₁ := min_x_y_of_mem_lArrangementLayer hd₁
  have h₂ := min_x_y_of_mem_lArrangementLayer hd₂
  have hmul : j₁ * (l + 1) = j₂ * (l + 1) := h₁.symm.trans h₂
  exact hj (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos l) hmul)

/-- Two distinct positive $l$-diagonals belonging to (possibly equal) $L$-arrangement layers do not
intersect. -/
theorem lArrangementLayer_not_intersects {n l j₁ j₂ : ℕ} {d₁ d₂ : PosDiagonal n l}
    (h₁ : d₁ ∈ lArrangementLayer n l j₁) (h₂ : d₂ ∈ lArrangementLayer n l j₂) (hne : d₁ ≠ d₂) :
    ¬ d₁.Intersects d₂ := by
  have hm₁ := min_x_y_of_mem_lArrangementLayer h₁
  have hm₂ := min_x_y_of_mem_lArrangementLayer h₂
  by_cases hj : j₁ = j₂
  · have hm : min d₁.x d₁.y = min d₂.x d₂.y := by rw [hm₁, hm₂, hj]
    apply PosDiagonal.not_intersects_of_diagIndex_ne
    intro hidx
    rw [PosDiagonal.diagIndex_def, PosDiagonal.diagIndex_def] at hidx
    apply hne
    apply PosDiagonal.ext <;> omega
  · rw [PosDiagonal.intersects_iff_not_disjoint_latticePoints, not_not, Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨t₁, ht₁, hx₁, hy₁⟩ := PosDiagonal.mem_latticePoints_iff.mp hp₁
    obtain ⟨t₂, ht₂, hx₂, hy₂⟩ := PosDiagonal.mem_latticePoints_iff.mp hp₂
    have heq : j₁ * (l + 1) + t₁ = j₂ * (l + 1) + t₂ := by omega
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · have hmul : (j₁ + 1) * (l + 1) ≤ j₂ * (l + 1) := Nat.mul_le_mul_right (l + 1) hlt
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · have hmul : (j₂ + 1) * (l + 1) ≤ j₁ * (l + 1) := Nat.mul_le_mul_right (l + 1) hlt
      rw [Nat.add_mul, one_mul] at hmul
      omega

/-- The $L$-arrangement of positive $l$-diagonals in any $n \times n$ square array is a
non-intersecting arrangement. -/
theorem isNonIntersectingArrangement_lArrangement (n l : ℕ) :
    IsNonIntersectingArrangement (lArrangement n l) := by
  rw [isNonIntersectingArrangement_def]
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Finset.mem_coe, mem_lArrangement_iff_exists_layer] at hd₁ hd₂
  obtain ⟨j₁, _, h₁⟩ := hd₁
  obtain ⟨j₂, _, h₂⟩ := hd₂
  exact lArrangementLayer_not_intersects h₁ h₂ hne

end DisjointnessAndNonIntersection

/-! ### 3. Exact Layer Cardinality and Counting -/

section LayerCardinality

/-- For `1 ≤ l` and `j < n / (l + 1)`, the `j`-th $L$-arrangement layer contains exactly
`2 * (n - j * (l + 1)) - 2 * l + 1` positive $l$-diagonals. -/
theorem card_lArrangementLayer {n l j : ℕ} (hl : 1 ≤ l) (hj : j < n / (l + 1)) :
    (lArrangementLayer n l j).card = 2 * (n - j * (l + 1)) - 2 * l + 1 := by
  have hmul : (j + 1) * (l + 1) ≤ n :=
    le_trans (Nat.mul_le_mul_right (l + 1) hj) (Nat.div_mul_le_self n (l + 1))
  rw [Nat.add_mul, one_mul] at hmul
  set c := j * (l + 1)
  let V : Finset (PosDiagonal n l) :=
    (Finset.Icc c (n - l)).attach.image fun y ↦
      PosDiagonal.mk c y.1 hl (by omega) (by have := (Finset.mem_Icc.mp y.2).2; omega)
  let H : Finset (PosDiagonal n l) :=
    (Finset.Icc (c + 1) (n - l)).attach.image fun x ↦
      PosDiagonal.mk x.1 c hl (by have := (Finset.mem_Icc.mp x.2).2; omega) (by omega)
  have hVH : lArrangementLayer n l j = V ∪ H := by
    ext d
    simp only [mem_lArrangementLayer_iff, Finset.mem_union, V, H, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
      · left
        exact ⟨d.y, ⟨hy, by have := d.y_add_le; omega⟩, PosDiagonal.ext hx.symm rfl⟩
      · by_cases hxc : d.x = c
        · left
          exact ⟨d.y, ⟨by omega, by have := d.y_add_le; omega⟩, PosDiagonal.ext hxc.symm rfl⟩
        · right
          exact ⟨d.x, ⟨by omega, by have := d.x_add_le; omega⟩, PosDiagonal.ext rfl hy.symm⟩
    · rintro (⟨y, ⟨hy₁, _⟩, rfl⟩ | ⟨x, ⟨hx₁, _⟩, rfl⟩)
      · exact Or.inl ⟨PosDiagonal.x_mk .., by simp only [PosDiagonal.y_mk]; exact hy₁⟩
      · exact Or.inr ⟨PosDiagonal.y_mk .., by simp only [PosDiagonal.x_mk]; omega⟩
  have hdisj : Disjoint V H := by
    rw [Finset.disjoint_left]
    intro d hdV hdH
    simp only [V, H, Finset.mem_image] at hdV hdH
    obtain ⟨y, _, rfl⟩ := hdV
    obtain ⟨x, _, hEq⟩ := hdH
    have hx := congrArg PosDiagonal.x hEq
    simp only [PosDiagonal.x_mk] at hx
    have hx1 := (Finset.mem_Icc.mp x.2).1
    omega
  have hcardV : V.card = (n - l) + 1 - c := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]
    · intro y₁ y₂ hEq
      have hy := congrArg PosDiagonal.y hEq
      simp only [PosDiagonal.y_mk] at hy
      exact Subtype.ext hy
  have hcardH : H.card = (n - l) + 1 - (c + 1) := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]
    · intro x₁ x₂ hEq
      have hx := congrArg PosDiagonal.x hEq
      simp only [PosDiagonal.x_mk] at hx
      exact Subtype.ext hx
  rw [hVH, Finset.card_union_of_disjoint hdisj, hcardV, hcardH]
  omega

/-- For `1 ≤ l`, the number of positive $l$-diagonals in the $L$-arrangement of an $n \times n$
array equals the layer-wise sum of `2 * (n - j * (l + 1)) - 2 * l + 1` for
`j ∈ Finset.range (n / (l + 1))`. -/
theorem lArrangementCount_eq_sum (n l : ℕ) (hl : 1 ≤ l) :
    lArrangementCount l n =
      ∑ j ∈ Finset.range (n / (l + 1)), (2 * (n - j * (l + 1)) - 2 * l + 1) := by
  rw [lArrangementCount_def, lArrangement_def,
    Finset.card_biUnion (fun j₁ _ j₂ _ hj ↦
      lArrangementLayer_disjoint n l (Set.mem_univ j₁) (Set.mem_univ j₂) hj)]
  exact Finset.sum_congr rfl fun j hj ↦ card_lArrangementLayer hl (Finset.mem_range.mp hj)

end LayerCardinality

/-! ### 4. Exact Closed Form When `l + 1 ∣ n` -/

section ClosedForm

private theorem mul_sum_lArrangement_add_eq (l a : ℕ) :
    (l + 1) * (∑ j ∈ Finset.range a, (2 * ((l + 1) * a - j * (l + 1)) - 2 * l + 1)) +
      ((l + 1) * a) * l = ((l + 1) * a) ^ 2 + 2 * ((l + 1) * a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        (∑ j ∈ Finset.range a, (2 * ((l + 1) * (a + 1) - (j + 1) * (l + 1)) - 2 * l + 1)) =
          ∑ j ∈ Finset.range a, (2 * ((l + 1) * a - j * (l + 1)) - 2 * l + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (l + 1) * (a + 1) - (j + 1) * (l + 1) = (l + 1) * a - j * (l + 1) := by
        have h1 : (l + 1) * (a + 1) = (l + 1) * a + (l + 1) := by ring
        have h2 : (j + 1) * (l + 1) = j * (l + 1) + (l + 1) := by ring
        rw [h1, h2, Nat.add_sub_add_right]
      rw [hsub]
    have hzero : 2 * ((l + 1) * (a + 1) - 0 * (l + 1)) - 2 * l + 1 = 2 * (l + 1) * a + 3 := by
      have hmul : 2 * ((l + 1) * (a + 1)) = 2 * (l + 1) * a + 2 * l + 2 := by ring
      rw [zero_mul, Nat.sub_zero, hmul]
      omega
    rw [hshift, hzero]
    set S := ∑ j ∈ Finset.range a, (2 * ((l + 1) * a - j * (l + 1)) - 2 * l + 1)
    have hmul_eq :
        (l + 1) * (S + (2 * (l + 1) * a + 3)) + (l + 1) * (a + 1) * l =
          ((l + 1) * S + (l + 1) * a * l) + (l + 1) * (2 * (l + 1) * a + 3) + (l + 1) * l := by
      ring
    rw [hmul_eq, ih]
    ring

/-- Cleared-denominator natural-number identity for the $L$-arrangement count when `1 ≤ l` and
`l + 1 ∣ n`: `(l + 1) * lArrangementCount l n + n * l = n ^ 2 + 2 * n`. -/
theorem mul_lArrangementCount_add_eq {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (l + 1) * lArrangementCount l n + n * l = n ^ 2 + 2 * n := by
  obtain ⟨a, rfl⟩ := hdvd
  rw [lArrangementCount_eq_sum ((l + 1) * a) l hl, Nat.mul_div_cancel_left a (Nat.succ_pos l)]
  exact mul_sum_lArrangement_add_eq l a

/-- Whenever `l + 1 ∣ n`, the integer `(l : ℤ) + 1` divides `(n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)`.
-/
theorem dvd_sq_sub_mul_sub_two {l n : ℕ} (hdvd : l + 1 ∣ n) :
    ((l : ℤ) + 1) ∣ (n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2) := by
  obtain ⟨a, rfl⟩ := hdvd
  refine ⟨(a : ℤ) * (((l : ℤ) + 1) * (a : ℤ) - ((l : ℤ) - 2)), ?_⟩
  push_cast
  ring

/-- Exact integer formula for the $L$-arrangement count when `1 ≤ l` and `l + 1 ∣ n`:
`(lArrangementCount l n : ℤ) = ((n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)) / ((l : ℤ) + 1)`. -/
theorem lArrangementCount_eq_int {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (lArrangementCount l n : ℤ) =
      ((n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)) / ((l : ℤ) + 1) := by
  have hnat := mul_lArrangementCount_add_eq hl hdvd
  have hZ :
      ((l : ℤ) + 1) * (lArrangementCount l n : ℤ) + (n : ℤ) * (l : ℤ) =
        (n : ℤ) ^ 2 + 2 * (n : ℤ) := by
    exact_mod_cast hnat
  have hnum :
      (n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2) = ((l : ℤ) + 1) * (lArrangementCount l n : ℤ) := by
    linarith
  rw [hnum, Int.mul_ediv_cancel_left _ (by omega)]

/-- Exact rational formula for the $L$-arrangement count when `1 ≤ l` and `l + 1 ∣ n`:
`(lArrangementCount l n : ℚ) = ((n : ℚ) ^ 2 - (n : ℚ) * ((l : ℚ) - 2)) / ((l : ℚ) + 1)`. -/
theorem lArrangementCount_eq_rat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (lArrangementCount l n : ℚ) =
      ((n : ℚ) ^ 2 - (n : ℚ) * ((l : ℚ) - 2)) / ((l : ℚ) + 1) := by
  have hnat := mul_lArrangementCount_add_eq hl hdvd
  have hQ :
      ((l : ℚ) + 1) * (lArrangementCount l n : ℚ) + (n : ℚ) * (l : ℚ) =
        (n : ℚ) ^ 2 + 2 * (n : ℚ) := by
    exact_mod_cast hnat
  have hne : ((l : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hne]
  linarith

/-- Exact natural-number formula for the $L$-arrangement count when `1 ≤ l` and `l + 1 ∣ n`:
`lArrangementCount l n = (n ^ 2 + 2 * n - n * l) / (l + 1)`. -/
theorem lArrangementCount_eq_nat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    lArrangementCount l n = (n ^ 2 + 2 * n - n * l) / (l + 1) := by
  have hnat := mul_lArrangementCount_add_eq hl hdvd
  have hsub : n ^ 2 + 2 * n - n * l = (l + 1) * lArrangementCount l n := by omega
  rw [hsub, Nat.mul_div_cancel_left _ (Nat.succ_pos l)]

end ClosedForm

/-! ### 5. Lower Bounds on `maxNonIntersectingDiagonals` -/

section LowerBounds

/-- The $L$-arrangement count is a lower bound for the maximum number of non-intersecting positive
$l$-diagonals in an $n \times n$ square array. -/
theorem lArrangementCount_le_maxNonIntersectingDiagonals (l n : ℕ) :
    lArrangementCount l n ≤ maxNonIntersectingDiagonals l n := by
  rw [lArrangementCount_def]
  exact card_le_maxNonIntersectingDiagonals (isNonIntersectingArrangement_lArrangement n l)

/-- Integer lower bound on `maxNonIntersectingDiagonals l n` when `1 ≤ l` and `l + 1 ∣ n`. -/
theorem formula_le_maxNonIntersectingDiagonals_int {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    ((n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)) / ((l : ℤ) + 1) ≤
      (maxNonIntersectingDiagonals l n : ℤ) := by
  rw [← lArrangementCount_eq_int hl hdvd]
  exact_mod_cast lArrangementCount_le_maxNonIntersectingDiagonals l n

/-- Rational lower bound on `maxNonIntersectingDiagonals l n` when `1 ≤ l` and `l + 1 ∣ n`. -/
theorem formula_le_maxNonIntersectingDiagonals_rat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    ((n : ℚ) ^ 2 - (n : ℚ) * ((l : ℚ) - 2)) / ((l : ℚ) + 1) ≤
      (maxNonIntersectingDiagonals l n : ℚ) := by
  rw [← lArrangementCount_eq_rat hl hdvd]
  exact_mod_cast lArrangementCount_le_maxNonIntersectingDiagonals l n

/-- Natural-number lower bound on `maxNonIntersectingDiagonals l n` when `1 ≤ l` and `l + 1 ∣ n`. -/
theorem formula_le_maxNonIntersectingDiagonals_nat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (n ^ 2 + 2 * n - n * l) / (l + 1) ≤ maxNonIntersectingDiagonals l n := by
  rw [← lArrangementCount_eq_nat hl hdvd]
  exact lArrangementCount_le_maxNonIntersectingDiagonals l n

end LowerBounds

/-! ### 6. Concrete Non-Vacuity Benchmarks -/

section ConcreteBenchmarks

/-- Concrete $L$-arrangement count $L_2(3) = 3$. -/
theorem lArrangementCount_two_three : lArrangementCount 2 3 = 3 := by
  decide

/-- Concrete $L$-arrangement count $L_1(2) = 3$. -/
theorem lArrangementCount_one_two : lArrangementCount 1 2 = 3 := by
  decide

/-- Concrete non-intersection check for the $L$-arrangement of $2$-diagonals in a $3 \times 3$
array. -/
theorem isNonIntersectingArrangement_lArrangement_three_two :
    IsNonIntersectingArrangement (lArrangement 3 2) :=
  isNonIntersectingArrangement_lArrangement 3 2

/-- Intended-domain non-vacuity check: at least $3$ non-intersecting $2$-diagonals fit in a
$3 \times 3$ array. -/
theorem three_le_maxNonIntersectingDiagonals_two_three :
    3 ≤ maxNonIntersectingDiagonals 2 3 := by
  simpa only [← lArrangementCount_def, lArrangementCount_two_three] using
    card_le_maxNonIntersectingDiagonals isNonIntersectingArrangement_lArrangement_three_two

/-- Concrete $L$-arrangement count $L_1(4) = 10$. -/
theorem lArrangementCount_one_four : lArrangementCount 1 4 = 10 := by
  rw [lArrangementCount_eq_nat (by omega) ⟨2, rfl⟩]
  rfl

/-- Concrete $L$-arrangement count $L_2(6) = 12$. -/
theorem lArrangementCount_two_six : lArrangementCount 2 6 = 12 := by
  rw [lArrangementCount_eq_nat (by omega) ⟨2, rfl⟩]
  rfl

/-- Concrete $L$-arrangement count $L_3(8) = 14$. -/
theorem lArrangementCount_three_eight : lArrangementCount 3 8 = 14 := by
  rw [lArrangementCount_eq_nat (by omega) ⟨2, rfl⟩]
  rfl

/-- Intended-domain non-vacuity benchmark: at least $12$ non-intersecting $2$-diagonals fit in a
$6 \times 6$ array. -/
theorem twelve_le_maxNonIntersectingDiagonals_two_six :
    12 ≤ maxNonIntersectingDiagonals 2 6 := by
  simpa only [lArrangementCount_two_six] using lArrangementCount_le_maxNonIntersectingDiagonals 2 6

end ConcreteBenchmarks

end Papers.arxiv_2102_00547
