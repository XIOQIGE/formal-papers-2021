module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00064.TourCase1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case 2 Acute Tour Construction (`arXiv:2112.00064`, Section 3.2)

This module formalizes **Case 2** (`main.tex:261-290`, covering both Subcase 2.1 where `R` has
center `r₁` and Subcase 2.2 where `R` has center `r₂`) of Ahmad Biniaz, *Acute Tours in the
Plane* (`arXiv:2112.00064`).

## Main definitions

* `Papers.arxiv_2112_00064.case2TourList`
* `Papers.arxiv_2112_00064.buildCase2Counted`

## Main results

* `Papers.arxiv_2112_00064.case2_bridge_angles`
* `Papers.arxiv_2112_00064.case2TourList_isAcute`
* `Papers.arxiv_2112_00064.acuteTour_case2`

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021), Section 3.2 (Case 2).
-/

public section

namespace Papers.arxiv_2112_00064

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Case 2: Three upward Type-C quadruples (`main.tex:261-290`) -/

/-- Explicit tour vertex list for Case 2 (`main.tex:261-290`):
`p₁ p₂ q₁ q₃ q₄ q₂ ⊕ interleave B₄ B₂ ⊕ r₂ r₄ r₃ r₁ ⊕ interleave B₃ B₁ ⊕ [p₃]`,
where `B₄ = S₄ \ {q₄, r₄}` (containing `p₄`), `B₂ = S₂ \ {p₂, q₂, r₂}`, `B₃ = S₃ \ {p₃, q₃, r₃}`,
and `B₁ = S₁ \ {p₁, q₁, r₁}`. This unified vertex order realizes both Subcase 2.1 (`r₁` center of
`R`) and Subcase 2.2 (`r₂` center of `R`). -/
def case2TourList (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  [p₁, p₂, q₁, q₃, q₄, q₂] ++ interleave B₄ B₂ ++ [r₂, r₄, r₃, r₁] ++ interleave B₃ B₁ ++ [p₃]

/-- Unfolding equation for `case2TourList`. -/
theorem case2TourList_eq (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄ =
      [p₁, p₂, q₁, q₃, q₄, q₂] ++ interleave B₄ B₂ ++ [r₂, r₄, r₃, r₁] ++
        interleave B₃ B₁ ++ [p₃] := by
  rfl

private def case2Quad (n₂ k : ℕ) : Fin 4 :=
  if k = 0 then 0
  else if k = 1 then 1
  else if k = 2 then 0
  else if k = 3 then 2
  else if k ≤ 7 + n₂ then (if k % 2 = 0 then 3 else 1)
  else (if k % 2 = 0 then 0 else 2)

theorem case2TourList_length (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length =
      11 + (B₄.length + B₂.length) + (B₃.length + B₁.length) := by
  simp only [case2TourList, List.length_append, List.length_cons, List.length_nil,
    interleave_length]
  omega

private lemma case2_getElem_head
    (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length) (hk6 : k < 6) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[k] =
      [p₁, p₂, q₁, q₃, q₄, q₂][k] := by
  unfold case2TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]

private lemma case2_getElem_I2
    (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length)
    (hlo : 6 ≤ k) (hhi : k < 6 + (interleave B₄ B₂).length) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[k] =
      (interleave B₄ B₂)[k - 6]'(by omega) := by
  unfold case2TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp

private lemma case2_getElem_mid
    (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length)
    (hlo : 6 + (interleave B₄ B₂).length ≤ k) (hhi : k < 10 + (interleave B₄ B₂).length) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[k] =
      [r₂, r₄, r₃, r₁][k - (6 + (interleave B₄ B₂).length)]'(by simp; omega) := by
  unfold case2TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

private lemma case2_getElem_I1
    (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length)
    (hlo : 10 + (interleave B₄ B₂).length ≤ k)
    (hhi : k < 10 + (interleave B₄ B₂).length + (interleave B₃ B₁).length) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[k] =
      (interleave B₃ B₁)[k - (10 + (interleave B₄ B₂).length)]'(by omega) := by
  unfold case2TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

private lemma case2_getElem_last
    (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length)
    (heq : k = 10 + (interleave B₄ B₂).length + (interleave B₃ B₁).length) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[k] = p₃ := by
  unfold case2TourList at hk ⊢
  rw [List.getElem_append_right (by simp; omega)]
  simp

private lemma case2TourList_getElem_quad
    {p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2)}
    {B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))}
    (hp1 : p₁ ∈ stdQuadrant 0) (hp2 : p₂ ∈ stdQuadrant 1) (hp3 : p₃ ∈ stdQuadrant 2)
    (hq1 : q₁ ∈ stdQuadrant 0) (hq2 : q₂ ∈ stdQuadrant 1)
    (hq3 : q₃ ∈ stdQuadrant 2) (hq4 : q₄ ∈ stdQuadrant 3)
    (hr1 : r₁ ∈ stdQuadrant 0) (hr2 : r₂ ∈ stdQuadrant 1)
    (hr3 : r₃ ∈ stdQuadrant 2) (hr4 : r₄ ∈ stdQuadrant 3)
    (hB1 : ∀ x ∈ B₁, x ∈ stdQuadrant 0) (hB2 : ∀ x ∈ B₂, x ∈ stdQuadrant 1)
    (hB3 : ∀ x ∈ B₃, x ∈ stdQuadrant 2) (hB4 : ∀ x ∈ B₄, x ∈ stdQuadrant 3)
    (h31 : B₃.length = B₁.length) (h42 : B₄.length = B₂.length + 1)
    (k : ℕ) (hk : k < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[k] ∈
      stdQuadrant (case2Quad (interleave B₄ B₂).length k) := by
  have hI2_len : (interleave B₄ B₂).length = 2 * B₂.length + 1 := by
    rw [interleave_length, h42]; omega
  have hI1_len : (interleave B₃ B₁).length = 2 * B₁.length := by
    rw [interleave_length, h31]; omega
  by_cases h0 : k = 0
  · subst h0; rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 hk (by omega)]
    simpa [case2Quad] using hp1
  by_cases h1 : k = 1
  · subst h1; rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 hk (by omega)]
    simpa [case2Quad] using hp2
  by_cases h2 : k = 2
  · subst h2; rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 hk (by omega)]
    simpa [case2Quad] using hq1
  by_cases h3 : k = 3
  · subst h3; rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3 hk (by omega)]
    simpa [case2Quad] using hq3
  by_cases h4 : k = 4
  · subst h4; rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4 hk (by omega)]
    simpa [case2Quad, show 4 ≤ 7 + (interleave B₄ B₂).length by omega] using hq4
  by_cases h5 : k = 5
  · subst h5; rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5 hk (by omega)]
    simpa [case2Quad, show 5 ≤ 7 + (interleave B₄ B₂).length by omega] using hq2
  by_cases hI2 : k < 6 + (interleave B₄ B₂).length
  · have hk' : k - 6 < (interleave B₄ B₂).length := by omega
    rw [case2_getElem_I2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) hI2]
    have hmem := interleave_getElem_mem B₄ B₂ (Or.inr h42) (k - 6) hk'
    by_cases hpar : k % 2 = 0
    · have hq : case2Quad (interleave B₄ B₂).length k = 3 := by
        simp [case2Quad, h0, h1, h2, h3, show k ≤ 7 + (interleave B₄ B₂).length by omega, hpar]
      rw [hq]; exact hB4 _ (hmem.1 (by omega))
    · have hq : case2Quad (interleave B₄ B₂).length k = 1 := by
        simp [case2Quad, h0, h1, h2, h3, show k ≤ 7 + (interleave B₄ B₂).length by omega, hpar]
      rw [hq]; exact hB2 _ (hmem.2 (by omega))
  by_cases hr2k : k = 6 + (interleave B₄ B₂).length
  · rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (6 + (interleave B₄ B₂).length) = 0 := by omega
    simp only [hidx, List.getElem_cons_zero]
    have hq : case2Quad (interleave B₄ B₂).length k = 1 := by
      simp [case2Quad, h0, h1, h2, h3, show k ≤ 7 + (interleave B₄ B₂).length by omega,
        show ¬(k % 2 = 0) by omega]
    rw [hq]; exact hr2
  by_cases hr4k : k = 7 + (interleave B₄ B₂).length
  · rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (6 + (interleave B₄ B₂).length) = 1 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq : case2Quad (interleave B₄ B₂).length k = 3 := by
      simp [case2Quad, h0, h1, h2, h3, show k ≤ 7 + (interleave B₄ B₂).length by omega,
        show k % 2 = 0 by omega]
    rw [hq]; exact hr4
  by_cases hr3k : k = 8 + (interleave B₄ B₂).length
  · rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (6 + (interleave B₄ B₂).length) = 2 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq : case2Quad (interleave B₄ B₂).length k = 2 := by
      simp [case2Quad, h0, h1, h2, h3, show ¬(k ≤ 7 + (interleave B₄ B₂).length) by omega,
        show ¬(k % 2 = 0) by omega]
    rw [hq]; exact hr3
  by_cases hr1k : k = 9 + (interleave B₄ B₂).length
  · rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (6 + (interleave B₄ B₂).length) = 3 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq : case2Quad (interleave B₄ B₂).length k = 0 := by
      simp [case2Quad, h0, h1, h2, h3, show ¬(k ≤ 7 + (interleave B₄ B₂).length) by omega,
        show k % 2 = 0 by omega]
    rw [hq]; exact hr1
  by_cases hI1 : k < 10 + (interleave B₄ B₂).length + (interleave B₃ B₁).length
  · have hk' : k - (10 + (interleave B₄ B₂).length) < (interleave B₃ B₁).length := by omega
    rw [case2_getElem_I1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) hI1]
    have hmem := interleave_getElem_mem B₃ B₁ (Or.inl h31)
      (k - (10 + (interleave B₄ B₂).length)) hk'
    by_cases hpar : k % 2 = 0
    · have hq : case2Quad (interleave B₄ B₂).length k = 0 := by
        simp [case2Quad, h0, h1, h2, h3, show ¬(k ≤ 7 + (interleave B₄ B₂).length) by omega, hpar]
      rw [hq]; exact hB1 _ (hmem.2 (by omega))
    · have hq : case2Quad (interleave B₄ B₂).length k = 2 := by
        simp [case2Quad, h0, h1, h2, h3, show ¬(k ≤ 7 + (interleave B₄ B₂).length) by omega, hpar]
      rw [hq]; exact hB3 _ (hmem.1 (by omega))
  · have hlenL := case2TourList_length p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄
    have hlast : k = 10 + (interleave B₄ B₂).length + (interleave B₃ B₁).length := by omega
    rw [case2_getElem_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk hlast]
    have hq : case2Quad (interleave B₄ B₂).length k = 2 := by
      simp [case2Quad, h0, h1, h2, h3, show ¬(k ≤ 7 + (interleave B₄ B₂).length) by omega,
        show ¬(k % 2 = 0) by omega]
    rw [hq]; exact hp3

private lemma case2Quad_mid {n₂ k : ℕ} (h4 : 4 ≤ k) (hhi : k ≤ 7 + n₂) :
    case2Quad n₂ k = if k % 2 = 0 then 3 else 1 := by
  unfold case2Quad
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    hhi, ↓reduceIte]

private lemma case2Quad_tail {n₂ k : ℕ} (hlo : 8 + n₂ ≤ k) :
    case2Quad n₂ k = if k % 2 = 0 then 0 else 2 := by
  unfold case2Quad
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show ¬(k ≤ 7 + n₂) by omega, ↓reduceIte]

private lemma case2Quad_opp {m₂ m₁ i : ℕ}
    (hi : i < 12 + 2 * m₂ + 2 * m₁)
    (hne0 : i ≠ 0) (hne1 : i ≠ 1) (hne2 : i ≠ 2) (hne3 : i ≠ 3)
    (hne6 : i ≠ 7 + 2 * m₂) (hne7 : i ≠ 8 + 2 * m₂)
    (hnelast : i ≠ 11 + 2 * m₂ + 2 * m₁) :
    case2Quad (2 * m₂ + 1) i = case2Quad (2 * m₂ + 1) ((i + 1) % (12 + 2 * m₂ + 2 * m₁)) + 2 ∧
      case2Quad (2 * m₂ + 1) ((i + 2) % (12 + 2 * m₂ + 2 * m₁)) =
        case2Quad (2 * m₂ + 1) ((i + 1) % (12 + 2 * m₂ + 2 * m₁)) + 2 := by
  set N := 12 + 2 * m₂ + 2 * m₁
  rw [Nat.mod_eq_of_lt (show i + 1 < N by omega)]
  by_cases h2 : i + 2 < N
  · rw [Nat.mod_eq_of_lt h2]
    by_cases hmid : i ≤ 6 + 2 * m₂
    · rw [case2Quad_mid (by omega) (by omega), case2Quad_mid (by omega) (by omega),
        case2Quad_mid (by omega) (by omega)]
      by_cases hpar : i % 2 = 0
      · simp only [hpar, show ¬((i + 1) % 2 = 0) by omega, show (i + 2) % 2 = 0 by omega,
          ↓reduceIte]
        decide
      · simp only [hpar, show (i + 1) % 2 = 0 by omega, show ¬((i + 2) % 2 = 0) by omega,
          ↓reduceIte]
        decide
    · rw [case2Quad_tail (by omega), case2Quad_tail (by omega), case2Quad_tail (by omega)]
      by_cases hpar : i % 2 = 0
      · simp only [hpar, show ¬((i + 1) % 2 = 0) by omega, show (i + 2) % 2 = 0 by omega,
          ↓reduceIte]
        decide
      · simp only [hpar, show (i + 1) % 2 = 0 by omega, show ¬((i + 2) % 2 = 0) by omega,
          ↓reduceIte]
        decide
  · have heq : i + 2 = N := by omega
    rw [heq, Nat.mod_self, case2Quad_tail (by omega), case2Quad_tail (by omega)]
    simp only [show i % 2 = 0 by omega, show ¬((i + 1) % 2 = 0) by omega, case2Quad, ↓reduceIte]
    decide

/-- In Case 2 (`main.tex:263-264`), if `p₂` is the center of `P` in `Q₂`, `q₂` is the center of
`Q` in `Q₂`, and `p₂` lies below `q₂`, then both `∠ p₁ p₂ q₁ ≤ π / 2` and `∠ p₂ q₁ q₃ ≤ π / 2`. -/
theorem case2_bridge_angles {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2)}
    (hp1 : p₁ ∈ stdQuadrant 0) (hp2 : p₂ ∈ stdQuadrant 1)
    (hp3 : p₃ ∈ stdQuadrant 2) (hp4 : p₄ ∈ stdQuadrant 3)
    (hq1 : q₁ ∈ stdQuadrant 0) (hq2 : q₂ ∈ stdQuadrant 1)
    (hq3 : q₃ ∈ stdQuadrant 2) (hq4 : q₄ ∈ stdQuadrant 3)
    (hcP : IsCenterOfQuadruple p₂ p₁ p₃ p₄) (hcQ : IsCenterOfQuadruple q₂ q₁ q₃ q₄)
    (hbelow : IsBelow p₂ q₂) :
    ∠ p₁ p₂ q₁ ≤ Real.pi / 2 ∧ ∠ p₂ q₁ q₃ ≤ Real.pi / 2 := by
  have hbP := center_q2_bounds hp1 hp2 hp3 hp4 ((isCenterOfQuadruple_iff).mp hcP).2
  have hbQ := center_q2_bounds hq1 hq2 hq3 hq4 ((isCenterOfQuadruple_iff).mp hcQ).2
  have hp21 : p₂ 1 ≤ p₁ 1 := isBelow_iff.mp hbP.2.2.1
  have hq21 : q₂ 1 ≤ q₁ 1 := isBelow_iff.mp hbQ.2.2.1
  rw [isBelow_iff] at hbelow
  rw [mem_stdQuadrant_zero] at hp1 hq1
  rw [mem_stdQuadrant_one] at hp2
  rw [mem_stdQuadrant_two] at hq3
  constructor
  · apply angle_le_pi_div_two_of_coords_nonneg
    have h1 : 0 ≤ (p₁ 0 - p₂ 0) * (q₁ 0 - p₂ 0) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (p₁ 1 - p₂ 1) * (q₁ 1 - p₂ 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  · apply angle_le_pi_div_two_of_coords_nonneg
    have h1 : 0 ≤ (p₂ 0 - q₁ 0) * (q₃ 0 - q₁ 0) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (p₂ 1 - q₁ 1) * (q₃ 1 - q₁ 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith

/-- **Case 2 cyclic acuteness (`main.tex:261-290`)**: every cyclic triple of `case2TourList` has
angle at most `π / 2`. -/
theorem case2TourList_isAcute
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2)}
    {B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))}
    (hp1 : p₁ ∈ stdQuadrant 0) (hp2 : p₂ ∈ stdQuadrant 1)
    (hp3 : p₃ ∈ stdQuadrant 2) (hp4 : p₄ ∈ stdQuadrant 3)
    (hq1 : q₁ ∈ stdQuadrant 0) (hq2 : q₂ ∈ stdQuadrant 1)
    (hq3 : q₃ ∈ stdQuadrant 2) (hq4 : q₄ ∈ stdQuadrant 3)
    (hr1 : r₁ ∈ stdQuadrant 0) (hr2 : r₂ ∈ stdQuadrant 1)
    (hr3 : r₃ ∈ stdQuadrant 2) (hr4 : r₄ ∈ stdQuadrant 3)
    (hB1 : ∀ x ∈ B₁, x ∈ stdQuadrant 0) (hB2 : ∀ x ∈ B₂, x ∈ stdQuadrant 1)
    (hB3 : ∀ x ∈ B₃, x ∈ stdQuadrant 2) (hB4 : ∀ x ∈ B₄, x ∈ stdQuadrant 3)
    (h31 : B₃.length = B₁.length) (h42 : B₄.length = B₂.length + 1)
    (hwP : IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄)
    (hwQ : IsWeaklyConcaveObtuseWithCenter q₂ q₁ q₃ q₄)
    (hbelow : IsBelow p₂ q₂)
    (hQup : IsUpward q₁ q₂ q₃ q₄) (hRup : IsUpward r₁ r₂ r₃ r₄) :
    let L := case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄
    ∀ i : Fin L.length,
      ∠ (L[i.val]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by rw [case2TourList_length]; omega)))
        (L[(i.val + 2) % L.length]'(Nat.mod_lt _ (by rw [case2TourList_length]; omega))) ≤
          Real.pi / 2 := by
  dsimp only
  intro i
  have hI2_len : (interleave B₄ B₂).length = 2 * B₂.length + 1 := by
    rw [interleave_length, h42]; omega
  have hI1_len : (interleave B₃ B₁).length = 2 * B₁.length := by
    rw [interleave_length, h31]; omega
  have hL_len : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length =
      12 + 2 * B₂.length + 2 * B₁.length := by
    rw [case2TourList_length]; omega
  have hL_pos : 0 < (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length := by
    omega
  have hbridge := case2_bridge_angles hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
    ((isWeaklyConcaveObtuseWithCenter_iff).mp hwP).1
    ((isWeaklyConcaveObtuseWithCenter_iff).mp hwQ).1 hbelow
  have hQ' := (isUpward_iff q₁ q₂ q₃ q₄).mp hQup
  have hR' := (isUpward_iff r₁ r₂ r₃ r₄).mp hRup
  have hbaseP := weakly_obtuse_quadruple_lemma hwP
  by_cases hi0 : i.val = 0
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 2 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = p₁ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)]; simp [hi0]
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₂ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₁ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2]; exact hbridge.1
  by_cases hi1 : i.val = 1
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 2 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 3 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = p₂ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)]; simp [hi1]
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₁ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₃ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2]; exact hbridge.2
  by_cases hi2 : i.val = 2
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 3 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 4 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = q₁ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)]; simp [hi2]
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₃ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₄ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2, EuclideanGeometry.angle_comm]; exact hQ'.2
  by_cases hi3 : i.val = 3
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 4 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 5 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = q₃ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)]; simp [hi3]
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₄ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₂ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2, EuclideanGeometry.angle_comm]; exact hQ'.1
  by_cases hi6 : i.val = 7 + 2 * B₂.length
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length =
        8 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length =
        9 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = r₂ := by
      rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega) (by omega)]
      have hidx : i.val - (6 + (interleave B₄ B₂).length) = 0 := by omega
      simp [hidx]
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = r₄ := by
      rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 1) %
          (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length -
          (6 + (interleave B₄ B₂).length) = 1 := by omega
      simp [hidx]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = r₃ := by
      rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 2) %
          (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length -
          (6 + (interleave B₄ B₂).length) = 2 := by omega
      simp [hidx]
    rw [he0, he1, he2]; exact hR'.1
  by_cases hi7 : i.val = 8 + 2 * B₂.length
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length =
        9 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length =
        10 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = r₄ := by
      rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega) (by omega)]
      have hidx : i.val - (6 + (interleave B₄ B₂).length) = 1 := by omega
      simp [hidx]
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = r₃ := by
      rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 1) %
          (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length -
          (6 + (interleave B₄ B₂).length) = 2 := by omega
      simp [hidx]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = r₁ := by
      rw [case2_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 2) %
          (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length -
          (6 + (interleave B₄ B₂).length) = 3 := by omega
      simp [hidx]
    rw [he0, he1, he2]; exact hR'.2
  by_cases hilast : i.val = 11 + 2 * B₂.length + 2 * B₁.length
  · have h1 : (i.val + 1) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 0 := by
      have : i.val + 1 = (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length := by
        omega
      rw [this, Nat.mod_self]
    have h2 : (i.val + 2) %
        (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length = 1 := by
      have : i.val + 2 =
          (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have he0 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[i.val] = p₃ :=
      case2_getElem_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)
    have he1 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₁ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₂ := by
      rw [case2_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2]; exact hbaseP.2.1
  · have hq0 := case2TourList_getElem_quad hp1 hp2 hp3 hq1 hq2 hq3 hq4 hr1 hr2 hr3 hr4
      hB1 hB2 hB3 hB4 h31 h42 i.val i.isLt
    have hq1' := case2TourList_getElem_quad hp1 hp2 hp3 hq1 hq2 hq3 hq4 hr1 hr2 hr3 hr4
      hB1 hB2 hB3 hB4 h31 h42
      ((i.val + 1) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length)
      (Nat.mod_lt _ hL_pos)
    have hq2' := case2TourList_getElem_quad hp1 hp2 hp3 hq1 hq2 hq3 hq4 hr1 hr2 hr3 hr4
      hB1 hB2 hB3 hB4 h31 h42
      ((i.val + 2) % (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).length)
      (Nat.mod_lt _ hL_pos)
    have hopp := case2Quad_opp (m₂ := B₂.length) (m₁ := B₁.length) (i := i.val)
      (by omega) hi0 hi1 hi2 hi3 hi6 hi7 hilast
    rw [← hL_len, ← hI2_len] at hopp
    rw [hopp.1] at hq0
    rw [hopp.2] at hq2'
    exact opposite_quadrant_obs _ hq1' hq0 hq2'

/-- **Case 2** (`main.tex:261-290`): given a balanced quadrant partition with three disjoint
upward quadruples `P, Q, R` where `P` and `Q` have centers `p₂, q₂ ∈ Q₂` with `p₂` below `q₂`,
`S` admits an acute spanning tour. -/
theorem acuteTour_case2 {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hpart : IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ k)
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2)}
    (hp1 : p₁ ∈ S₁) (hp2 : p₂ ∈ S₂) (hp3 : p₃ ∈ S₃) (hp4 : p₄ ∈ S₄)
    (hq1 : q₁ ∈ S₁) (hq2 : q₂ ∈ S₂) (hq3 : q₃ ∈ S₃) (hq4 : q₄ ∈ S₄)
    (hr1 : r₁ ∈ S₁) (hr2 : r₂ ∈ S₂) (hr3 : r₃ ∈ S₃) (hr4 : r₄ ∈ S₄)
    (h1pq : p₁ ≠ q₁) (h1pr : p₁ ≠ r₁) (h1qr : q₁ ≠ r₁)
    (h2pq : p₂ ≠ q₂) (h2pr : p₂ ≠ r₂) (h2qr : q₂ ≠ r₂)
    (h3pq : p₃ ≠ q₃) (h3pr : p₃ ≠ r₃) (h3qr : q₃ ≠ r₃)
    (h4qr : q₄ ≠ r₄)
    (hwP : IsWeaklyConcaveObtuseWithCenter p₂ p₁ p₃ p₄)
    (hwQ : IsWeaklyConcaveObtuseWithCenter q₂ q₁ q₃ q₄)
    (hbelow : IsBelow p₂ q₂)
    (hQup : IsUpward q₁ q₂ q₃ q₄) (hRup : IsUpward r₁ r₂ r₃ r₄) :
    ∃ T : SpanningTour S, T.IsAcute := by
  rcases (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mp hpart with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc13, hc24, _, _, hsq1, hsq2, hsq3, hsq4⟩
  let R₁ := ((S₁.erase p₁).erase q₁).erase r₁
  let R₂ := ((S₂.erase p₂).erase q₂).erase r₂
  let R₃ := ((S₃.erase p₃).erase q₃).erase r₃
  let R₄ := (S₄.erase q₄).erase r₄
  have hR1_card : R₁.card + 3 = S₁.card := by
    have hq_in : q₁ ∈ S₁.erase p₁ := Finset.mem_erase.mpr ⟨h1pq.symm, hq1⟩
    have hr_in : r₁ ∈ (S₁.erase p₁).erase q₁ :=
      Finset.mem_erase.mpr ⟨h1qr.symm, Finset.mem_erase.mpr ⟨h1pr.symm, hr1⟩⟩
    have h1 := Finset.card_erase_add_one hr_in
    have h2 := Finset.card_erase_add_one hq_in
    have h3 := Finset.card_erase_add_one hp1
    dsimp only [R₁]; omega
  have hR2_card : R₂.card + 3 = S₂.card := by
    have hq_in : q₂ ∈ S₂.erase p₂ := Finset.mem_erase.mpr ⟨h2pq.symm, hq2⟩
    have hr_in : r₂ ∈ (S₂.erase p₂).erase q₂ :=
      Finset.mem_erase.mpr ⟨h2qr.symm, Finset.mem_erase.mpr ⟨h2pr.symm, hr2⟩⟩
    have h1 := Finset.card_erase_add_one hr_in
    have h2 := Finset.card_erase_add_one hq_in
    have h3 := Finset.card_erase_add_one hp2
    dsimp only [R₂]; omega
  have hR3_card : R₃.card + 3 = S₃.card := by
    have hq_in : q₃ ∈ S₃.erase p₃ := Finset.mem_erase.mpr ⟨h3pq.symm, hq3⟩
    have hr_in : r₃ ∈ (S₃.erase p₃).erase q₃ :=
      Finset.mem_erase.mpr ⟨h3qr.symm, Finset.mem_erase.mpr ⟨h3pr.symm, hr3⟩⟩
    have h1 := Finset.card_erase_add_one hr_in
    have h2 := Finset.card_erase_add_one hq_in
    have h3 := Finset.card_erase_add_one hp3
    dsimp only [R₃]; omega
  have hR4_card : R₄.card + 2 = S₄.card := by
    have hr_in : r₄ ∈ S₄.erase q₄ := Finset.mem_erase.mpr ⟨h4qr.symm, hr4⟩
    have h1 := Finset.card_erase_add_one hr_in
    have h2 := Finset.card_erase_add_one hq4
    dsimp only [R₄]; omega
  let B₁ := R₁.toList
  let B₂ := R₂.toList
  let B₃ := R₃.toList
  let B₄ := R₄.toList
  have hB1_len : B₁.length = R₁.card := Finset.length_toList R₁
  have hB2_len : B₂.length = R₂.card := Finset.length_toList R₂
  have hB3_len : B₃.length = R₃.card := Finset.length_toList R₃
  have hB4_len : B₄.length = R₄.card := Finset.length_toList R₄
  have hB1_sub : ∀ x ∈ B₁, x ∈ S₁ := fun x hx ↦
    Finset.erase_subset p₁ S₁ (Finset.erase_subset q₁ _
      (Finset.erase_subset r₁ _ (Finset.mem_toList.mp hx)))
  have hB2_sub : ∀ x ∈ B₂, x ∈ S₂ := fun x hx ↦
    Finset.erase_subset p₂ S₂ (Finset.erase_subset q₂ _
      (Finset.erase_subset r₂ _ (Finset.mem_toList.mp hx)))
  have hB3_sub : ∀ x ∈ B₃, x ∈ S₃ := fun x hx ↦
    Finset.erase_subset p₃ S₃ (Finset.erase_subset q₃ _
      (Finset.erase_subset r₃ _ (Finset.mem_toList.mp hx)))
  have hB4_sub : ∀ x ∈ B₄, x ∈ S₄ := fun x hx ↦
    Finset.erase_subset q₄ S₄ (Finset.erase_subset r₄ _ (Finset.mem_toList.mp hx))
  have hB1_ne : ∀ x ∈ B₁, x ≠ p₁ ∧ x ≠ q₁ ∧ x ≠ r₁ := fun x hx ↦ by
    have hx1 := Finset.mem_erase.mp (Finset.mem_toList.mp hx)
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := Finset.mem_erase.mp hx2.2
    exact ⟨hx3.1, hx2.1, hx1.1⟩
  have hB2_ne : ∀ x ∈ B₂, x ≠ p₂ ∧ x ≠ q₂ ∧ x ≠ r₂ := fun x hx ↦ by
    have hx1 := Finset.mem_erase.mp (Finset.mem_toList.mp hx)
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := Finset.mem_erase.mp hx2.2
    exact ⟨hx3.1, hx2.1, hx1.1⟩
  have hB3_ne : ∀ x ∈ B₃, x ≠ p₃ ∧ x ≠ q₃ ∧ x ≠ r₃ := fun x hx ↦ by
    have hx1 := Finset.mem_erase.mp (Finset.mem_toList.mp hx)
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := Finset.mem_erase.mp hx2.2
    exact ⟨hx3.1, hx2.1, hx1.1⟩
  have hB4_ne : ∀ x ∈ B₄, x ≠ q₄ ∧ x ≠ r₄ := fun x hx ↦ by
    have hx1 := Finset.mem_erase.mp (Finset.mem_toList.mp hx)
    have hx2 := Finset.mem_erase.mp hx1.2
    exact ⟨hx2.1, hx1.1⟩
  let L := case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄
  have hI2_nd : (interleave B₄ B₂).Nodup :=
    interleave_nodup (Finset.nodup_toList R₄) (Finset.nodup_toList R₂)
      (fun x hx4 hx2 ↦ Finset.disjoint_left.mp h24 (hB2_sub x hx2) (hB4_sub x hx4))
  have hI1_nd : (interleave B₃ B₁).Nodup :=
    interleave_nodup (Finset.nodup_toList R₃) (Finset.nodup_toList R₁)
      (fun x hx3 hx1 ↦ Finset.disjoint_left.mp h13 (hB1_sub x hx1) (hB3_sub x hx3))
  have hnd : L.Nodup := by
    dsimp only [L, case2TourList]
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨?_, hI2_nd, ?_⟩, ?_, ?_⟩, hI1_nd, ?_⟩, List.nodup_singleton p₃, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ Finset.disjoint_left.mp h12 hp1 (h ▸ hp2), h1pq,
          fun h ↦ Finset.disjoint_left.mp h13 hp1 (h ▸ hq3),
          fun h ↦ Finset.disjoint_left.mp h14 hp1 (h ▸ hq4),
          fun h ↦ Finset.disjoint_left.mp h12 hp1 (h ▸ hq2)⟩,
        ⟨fun h ↦ Finset.disjoint_left.mp h12 (h ▸ hq1) hp2,
          fun h ↦ Finset.disjoint_left.mp h23 hp2 (h ▸ hq3),
          fun h ↦ Finset.disjoint_left.mp h24 hp2 (h ▸ hq4), h2pq⟩,
        ⟨fun h ↦ Finset.disjoint_left.mp h13 hq1 (h ▸ hq3),
          fun h ↦ Finset.disjoint_left.mp h14 hq1 (h ▸ hq4),
          fun h ↦ Finset.disjoint_left.mp h12 hq1 (h ▸ hq2)⟩,
        ⟨fun h ↦ Finset.disjoint_left.mp h34 hq3 (h ▸ hq4),
          fun h ↦ Finset.disjoint_left.mp h23 (h ▸ hq2) hq3⟩,
        fun h ↦ Finset.disjoint_left.mp h24 (h ▸ hq2) hq4⟩
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with hy | hy
      · exact Finset.disjoint_left.mp h14 hp1 (hB4_sub _ hy)
      · exact Finset.disjoint_left.mp h12 hp1 (hB2_sub _ hy)
      · exact Finset.disjoint_left.mp h24 hp2 (hB4_sub _ hy)
      · exact (hB2_ne _ hy).1 rfl
      · exact Finset.disjoint_left.mp h14 hq1 (hB4_sub _ hy)
      · exact Finset.disjoint_left.mp h12 hq1 (hB2_sub _ hy)
      · exact Finset.disjoint_left.mp h34 hq3 (hB4_sub _ hy)
      · exact Finset.disjoint_left.mp h23 (hB2_sub _ hy) hq3
      · exact (hB4_ne _ hy).1 rfl
      · exact Finset.disjoint_left.mp h24 (hB2_sub _ hy) hq4
      · exact Finset.disjoint_left.mp h24 hq2 (hB4_sub _ hy)
      · exact (hB2_ne _ hy).2.1 rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ Finset.disjoint_left.mp h24 hr2 (h ▸ hr4),
        fun h ↦ Finset.disjoint_left.mp h23 hr2 (h ▸ hr3),
        fun h ↦ Finset.disjoint_left.mp h12 (h ▸ hr1) hr2⟩,
        ⟨fun h ↦ Finset.disjoint_left.mp h34 (h ▸ hr3) hr4,
          fun h ↦ Finset.disjoint_left.mp h14 (h ▸ hr1) hr4⟩,
        fun h ↦ Finset.disjoint_left.mp h13 (h ▸ hr1) hr3⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave]
        at hx hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)
        · exact Finset.disjoint_left.mp h12 hp1 hr2
        · exact h2pr rfl
        · exact Finset.disjoint_left.mp h12 hq1 hr2
        · exact Finset.disjoint_left.mp h23 hr2 hq3
        · exact Finset.disjoint_left.mp h24 hr2 hq4
        · exact h2qr rfl
        · exact Finset.disjoint_left.mp h24 hr2 (hB4_sub _ hx)
        · exact (hB2_ne _ hx).2.2 rfl
      · rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)
        · exact Finset.disjoint_left.mp h14 hp1 hr4
        · exact Finset.disjoint_left.mp h24 hp2 hr4
        · exact Finset.disjoint_left.mp h14 hq1 hr4
        · exact Finset.disjoint_left.mp h34 hq3 hr4
        · exact h4qr rfl
        · exact Finset.disjoint_left.mp h24 hq2 hr4
        · exact (hB4_ne _ hx).2 rfl
        · exact Finset.disjoint_left.mp h24 (hB2_sub _ hx) hr4
      · rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)
        · exact Finset.disjoint_left.mp h13 hp1 hr3
        · exact Finset.disjoint_left.mp h23 hp2 hr3
        · exact Finset.disjoint_left.mp h13 hq1 hr3
        · exact h3qr rfl
        · exact Finset.disjoint_left.mp h34 hr3 hq4
        · exact Finset.disjoint_left.mp h23 hq2 hr3
        · exact Finset.disjoint_left.mp h34 hr3 (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h23 (hB2_sub _ hx) hr3
      · rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)
        · exact h1pr rfl
        · exact Finset.disjoint_left.mp h12 hr1 hp2
        · exact h1qr rfl
        · exact Finset.disjoint_left.mp h13 hr1 hq3
        · exact Finset.disjoint_left.mp h14 hr1 hq4
        · exact Finset.disjoint_left.mp h12 hr1 hq2
        · exact Finset.disjoint_left.mp h14 hr1 (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h12 hr1 (hB2_sub _ hx)
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave] at hx
      rcases hy with hy | hy
      · rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)
        · exact Finset.disjoint_left.mp h13 hp1 (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h23 hp2 (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h13 hq1 (hB3_sub _ hy)
        · exact (hB3_ne _ hy).2.1 rfl
        · exact Finset.disjoint_left.mp h34 (hB3_sub _ hy) hq4
        · exact Finset.disjoint_left.mp h23 hq2 (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h34 (hB3_sub _ hy) (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h23 (hB2_sub _ hx) (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h23 hr2 (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h34 (hB3_sub _ hy) hr4
        · exact (hB3_ne _ hy).2.2 rfl
        · exact Finset.disjoint_left.mp h13 hr1 (hB3_sub _ hy)
      · rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)
        · exact (hB1_ne _ hy).1 rfl
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) hp2
        · exact (hB1_ne _ hy).2.1 rfl
        · exact Finset.disjoint_left.mp h13 (hB1_sub _ hy) hq3
        · exact Finset.disjoint_left.mp h14 (hB1_sub _ hy) hq4
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) hq2
        · exact Finset.disjoint_left.mp h14 (hB1_sub _ hy) (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) (hB2_sub _ hx)
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) hr2
        · exact Finset.disjoint_left.mp h14 (hB1_sub _ hy) hr4
        · exact Finset.disjoint_left.mp h13 (hB1_sub _ hy) hr3
        · exact (hB1_ne _ hy).2.2 rfl
    · intro x hx y hy hxy
      rw [List.mem_singleton] at hy; subst hy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave] at hx
      rcases hx with (((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)) | (hx | hx)
      · exact Finset.disjoint_left.mp h13 hp1 hp3
      · exact Finset.disjoint_left.mp h23 hp2 hp3
      · exact Finset.disjoint_left.mp h13 hq1 hp3
      · exact h3pq.symm rfl
      · exact Finset.disjoint_left.mp h34 hp3 hq4
      · exact Finset.disjoint_left.mp h23 hq2 hp3
      · exact Finset.disjoint_left.mp h34 hp3 (hB4_sub _ hx)
      · exact Finset.disjoint_left.mp h23 (hB2_sub _ hx) hp3
      · exact Finset.disjoint_left.mp h23 hr2 hp3
      · exact Finset.disjoint_left.mp h34 hp3 hr4
      · exact h3pr.symm rfl
      · exact Finset.disjoint_left.mp h13 hr1 hp3
      · exact (hB3_ne _ hx).1 rfl
      · exact Finset.disjoint_left.mp h13 (hB1_sub _ hx) hp3
  have hS : L.toFinset = S := by
    ext x
    rw [List.mem_toFinset, ← hunion]
    simp only [L, case2TourList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_interleave, Finset.mem_union]
    constructor
    · rintro (((((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)) | (hx | hx)) | rfl)
      · exact Or.inl (Or.inl (Or.inl hp1))
      · exact Or.inl (Or.inl (Or.inr hp2))
      · exact Or.inl (Or.inl (Or.inl hq1))
      · exact Or.inl (Or.inr hq3)
      · exact Or.inr hq4
      · exact Or.inl (Or.inl (Or.inr hq2))
      · exact Or.inr (hB4_sub _ hx)
      · exact Or.inl (Or.inl (Or.inr (hB2_sub _ hx)))
      · exact Or.inl (Or.inl (Or.inr hr2))
      · exact Or.inr hr4
      · exact Or.inl (Or.inr hr3)
      · exact Or.inl (Or.inl (Or.inl hr1))
      · exact Or.inl (Or.inr (hB3_sub _ hx))
      · exact Or.inl (Or.inl (Or.inl (hB1_sub _ hx)))
      · exact Or.inl (Or.inr hp3)
    · rintro (((hx | hx) | hx) | hx)
      · by_cases hx1 : x = p₁
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx1))))
        by_cases hx2 : x = q₁
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hx2))))))
        by_cases hx3 : x = r₁
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hx3)))))
        exact Or.inl (Or.inr (Or.inr (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr
            ⟨hx1, hx⟩⟩⟩))))
      · by_cases hx1 : x = p₂
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hx1)))))
        by_cases hx2 : x = q₂
        · exact Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx2))))))))
        by_cases hx3 : x = r₂
        · exact Or.inl (Or.inl (Or.inr (Or.inl hx3)))
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr
            ⟨hx1, hx⟩⟩⟩))))))
      · by_cases hx1 : x = p₃
        · exact Or.inr hx1
        by_cases hx2 : x = q₃
        · exact Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (Or.inr (Or.inr (Or.inl hx2)))))))
        by_cases hx3 : x = r₃
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx3)))))
        exact Or.inl (Or.inr (Or.inl (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr
            ⟨hx1, hx⟩⟩⟩))))
      · by_cases hx1 : x = q₄
        · exact Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx1))))))))
        by_cases hx2 : x = r₄
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hx2))))
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩))))))
  refine ⟨SpanningTour.ofCycleList L hnd hS, SpanningTour.isAcute_ofCycleList L hnd hS ?_ ?_⟩
  · rw [case2TourList_length]; omega
  · exact case2TourList_isAcute (hsq1 hp1) (hsq2 hp2) (hsq3 hp3) (hsq4 hp4)
      (hsq1 hq1) (hsq2 hq2) (hsq3 hq3) (hsq4 hq4)
      (hsq1 hr1) (hsq2 hr2) (hsq3 hr3) (hsq4 hr4)
      (fun x hx ↦ hsq1 (hB1_sub x hx)) (fun x hx ↦ hsq2 (hB2_sub x hx))
      (fun x hx ↦ hsq3 (hB3_sub x hx)) (fun x hx ↦ hsq4 (hB4_sub x hx))
      (by omega) (by omega) hwP hwQ hbelow hQup hRup


/-- `case2TourList` commutes with `List.map`. -/
theorem case2TourList_map (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄).map f =
      case2TourList (f p₁) (f p₂) (f p₃) (f q₁) (f q₂) (f q₃) (f q₄)
        (f r₁) (f r₂) (f r₃) (f r₄) (B₁.map f) (B₂.map f) (B₃.map f) (B₄.map f) := by
  simp [case2TourList, interleave_map]

/-- Step-counted Case 2 tour builder (`main.tex:261-290`), emitting `case2TourList` in
`11 + (B₄.length + B₂.length) + (B₃.length + B₁.length)` primitive list steps. -/
def buildCase2Counted (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ :=
  let i2 := interleaveCounted B₄ B₂
  let i1 := interleaveCounted B₃ B₁
  ([p₁, p₂, q₁, q₃, q₄, q₂] ++ i2.1 ++ [r₂, r₄, r₃, r₁] ++ i1.1 ++ [p₃], 11 + i2.2 + i1.2)

/-- Exact output and step count of `buildCase2Counted`. -/
theorem buildCase2Counted_eq (p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    buildCase2Counted p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄ =
      (case2TourList p₁ p₂ p₃ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ B₁ B₂ B₃ B₄,
        11 + (B₄.length + B₂.length) + (B₃.length + B₁.length)) := by
  simp [buildCase2Counted, case2TourList, interleaveCounted_eq]

end Papers.arxiv_2112_00064
