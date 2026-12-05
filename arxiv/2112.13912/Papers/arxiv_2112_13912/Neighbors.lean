module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.NeighborBasic
public import Papers.arxiv_2112_13912.PathClassification

import Mathlib.Tactic.Ring

/-!
# Neighbor Exclusion and Determined Vertical Profiles (Lemmas 3.9–3.10)

Lean 4 formalization of the neighbor exclusion lemma (Lemma 3.9) and the determined unequal
neighbors lemma (Lemma 3.10) from Section 3.4 of Omar Aceval Garcia, *On the Number of Maximum
Inner Distance Latin Squares* (`arXiv:2112.13912v1`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- **Determination & reversal symmetries**: `isDetermined_symm`, `isDetermined_extDiffNeg`,
  `isDetermined_extDiffRev`, `extDiffRev_rowA`, `extDiffRev_rowC`, `extDiffRev_type2Pos`.
- **Lemma 3.9**: `neighbors_abs_sub_le_one`, `neighbors_no_one_over_neg_one`.
- **Lemma 3.10**: `unequal_neighbors_vertExt`, `unequal_neighbors_ne_next`,
  `unequal_neighbors_ne_prev`, `unequal_neighbors_ne_prev_next`.

## Source correspondence

- Section 3.4 (`main.tex`, lines 835–876):
  - Lemma 3.9 (`\label{1s above -1s}`, lines 835–845): `neighbors_abs_sub_le_one`,
    `neighbors_no_one_over_neg_one`.
  - Lemma 3.10 (`\label{unequal neighbors lemma}`, lines 854–876): `unequal_neighbors_vertExt`,
    `unequal_neighbors_ne_next`, `unequal_neighbors_ne_prev`, `unequal_neighbors_ne_prev_next`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Symmetries for `IsDetermined` and `extDiffRev` -/

section Symmetries

private lemma extDiffRev_extDiffNeg {n : ℕ} (d : Fin n → ℤ) :
    extDiffRev (extDiffNeg d) = extDiffNeg (extDiffRev d) := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [extDiffRev_of_lt _ _ hj, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_of_lt _ _ hj]
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last hn, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_last hn]

/-- `IsDetermined` is symmetric. -/
theorem isDetermined_symm {n : ℕ} {d₁ d₂ : Fin n → ℤ}
    (h : IsDetermined d₁ d₂) : IsDetermined d₂ d₁ := by
  rcases h with ⟨hadj, j₁, j₂, hlt, hsum⟩
  refine ⟨areNeighbors_symm hadj, j₁, j₂, hlt, ?_⟩
  have hneg : ∀ S : Finset (Fin n),
      (∑ j ∈ S, (d₁ j - d₂ j) : ℤ) = -(∑ j ∈ S, (d₂ j - d₁ j) : ℤ) := fun S ↦ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg, abs_neg, hsum]

/-- Pointwise negation preserves `IsDetermined` for even order. -/
theorem isDetermined_extDiffNeg {m : ℕ} (hm : 2 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ} :
    IsDetermined (extDiffNeg d₁) (extDiffNeg d₂) ↔ IsDetermined d₁ d₂ := by
  have himp : ∀ a b : Fin (2 * m) → ℤ,
      IsDetermined a b → IsDetermined (extDiffNeg a) (extDiffNeg b) := by
    rintro a b ⟨hadj, j₁, j₂, hlt, hsum⟩
    refine ⟨areNeighbors_extDiffNeg hm hadj, j₁, j₂, hlt, ?_⟩
    have hneg : ∀ S : Finset (Fin (2 * m)),
        (∑ j ∈ S, (extDiffNeg b j - extDiffNeg a j) : ℤ) = -(∑ j ∈ S, (b j - a j) : ℤ) :=
      fun S ↦ by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [extDiffNeg_apply]; ring
    rw [hneg, abs_neg, hsum]
  exact ⟨fun h ↦ by simpa [extDiffNeg_extDiffNeg] using himp _ _ h, himp d₁ d₂⟩

/-- Reversing the first `2 * m - 1` entries preserves `IsDetermined`. -/
theorem isDetermined_extDiffRev {m : ℕ} (hm : 2 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ} :
    IsDetermined (extDiffRev d₁) (extDiffRev d₂) ↔ IsDetermined d₁ d₂ := by
  have himp : ∀ a b : Fin (2 * m) → ℤ,
      IsDetermined a b → IsDetermined (extDiffRev a) (extDiffRev b) := by
    rintro a b ⟨hadj, j₁, j₂, hlt, hsum⟩
    refine ⟨areNeighbors_extDiffRev hm hadj,
      ⟨2 * m - 1 - j₂.val, by omega⟩, ⟨2 * m - 1 - j₁.val, by omega⟩, by dsimp; omega, ?_⟩
    have hbij :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦
            2 * m - 1 - j₂.val ≤ j.val ∧ j.val < 2 * m - 1 - j₁.val),
          (extDiffRev b j - extDiffRev a j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
          (b j - a j) := by
      refine Finset.sum_bij (fun j _ ↦ (⟨2 * m - 2 - j.val, by omega⟩ : Fin (2 * m)))
        (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
        (fun _ hx _ hy heq ↦ Fin.ext (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have := congrArg Fin.val heq; dsimp at this; omega))
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨2 * m - 2 - k.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := k.isLt; have := j₂.isLt; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [extDiffRev_of_lt b j (by omega), extDiffRev_of_lt a j (by omega)])
    dsimp only; rwa [hbij]
  exact ⟨fun h ↦ by simpa [extDiffRev_extDiffRev] using himp _ _ h, himp d₁ d₂⟩

/-- `rowA (2 * m)` is fixed by `extDiffRev`. -/
theorem extDiffRev_rowA (m : ℕ) : extDiffRev (rowA (2 * m)) = rowA (2 * m) := by
  ext j
  by_cases hj : j.val < 2 * m - 1
  · rw [extDiffRev_of_lt _ _ hj]
    simp only [rowA_apply, hj, show 2 * m - 2 - j.val < 2 * m - 1 by omega, ↓reduceIte]
    rw [show (2 * m - 2 - j.val) % 2 = j.val % 2 by omega]
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last (by omega)]

/-- Reversing `rowC (2 * m)` negates it. -/
theorem extDiffRev_rowC {m : ℕ} (hm : 2 ≤ m) :
    extDiffRev (rowC (2 * m)) = extDiffNeg (rowC (2 * m)) := by
  ext j; rw [extDiffNeg_apply]
  have hhalf : (2 * m : ℕ) / 2 = m := by omega
  by_cases hj : j.val < 2 * m - 1
  · rw [extDiffRev_of_lt _ _ hj]; simp only [rowC_apply, hhalf]; split_ifs <;> omega
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last (by omega)]
    simp [rowC_apply, hhalf, show ¬ (2 * m - 1 < m - 1) by omega,
      show ¬ (2 * m - 1 = m - 1) by omega]

/-- Reversing `type2Pos m h l` swaps the leading and trailing `1`-run lengths `l` and
`m - 1 - h - l`. -/
theorem extDiffRev_type2Pos {m h l : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 2)
    (hl : l ≤ m - 1 - h) :
    extDiffRev (type2Pos m h l) = type2Pos m h (m - 1 - h - l) := by
  have hhl : h + l ≤ m - 1 := by omega
  ext j
  by_cases hj : j.val < 2 * m - 1
  · rw [extDiffRev_of_lt _ _ hj, type2Pos_of_lt (by dsimp; omega), type2Pos_of_lt hj]
    dsimp only
    have hpar : (2 * m - 2 - j.val) % 2 = 0 ↔ j.val % 2 = 0 := by omega
    split_ifs <;> omega
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last (by omega), type2Pos_last (by omega), type2Pos_last (by omega)]

end Symmetries

/-! ### Lemma 3.9: Exclusion of `1` Over `-1` in Neighboring Rows -/

section Lemma3_9

private lemma sum_filter_Icc_pair {n a : ℕ} (ha : a + 1 < n) (f : Fin n → ℤ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ a + 1), f x =
      f ⟨a, by omega⟩ + f ⟨a + 1, ha⟩ := by
  have hflt : Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ a + 1) =
      {⟨a, by omega⟩, ⟨a + 1, ha⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hflt, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

private lemma neighbors_zero_adj_next {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (h : AreNeighbors d₁ d₂)
    {j : ℕ} (hj1 : j + 1 < 2 * m - 1)
    (h1 : d₁ ⟨j, by omega⟩ = 1) (h2 : d₂ ⟨j, by omega⟩ = -1) :
    d₁ ⟨j + 1, by omega⟩ = 0 ∧ d₂ ⟨j + 1, by omega⟩ = 0 := by
  have hb₁ := abs_le.mp (extDiff_abs_le_one (by omega) h.isExtDiffRowMiD_left ⟨j + 1, hj1⟩)
  have hb₂ := abs_le.mp (extDiff_abs_le_one (by omega) h.isExtDiffRowMiD_right ⟨j + 1, hj1⟩)
  have hr₁ := extDiff_rule1 (by omega) h.isExtDiffRowMiD_left ⟨j, by omega⟩
  have hr₂ := extDiff_rule1 (by omega) h.isExtDiffRowMiD_right ⟨j, by omega⟩
  dsimp only at hb₁ hb₂ hr₁ hr₂
  have hsum := adj_sum_Icc_abs_le_two hm h
    (j₁ := ⟨j, by omega⟩) (j₂ := ⟨j + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  dsimp at hsum; rw [sum_filter_Icc_pair (by omega), h1, h2, abs_le] at hsum; omega

private lemma neighbors_zero_adj_prev {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (h : AreNeighbors d₁ d₂)
    {j : ℕ} (hj0 : 0 < j) (hj : j < 2 * m - 1)
    (h1 : d₁ ⟨j, by omega⟩ = 1) (h2 : d₂ ⟨j, by omega⟩ = -1) :
    d₁ ⟨j - 1, by omega⟩ = 0 ∧ d₂ ⟨j - 1, by omega⟩ = 0 := by
  have hrev := areNeighbors_extDiffRev (by omega) h
  have h1r : extDiffRev d₁ ⟨2 * m - 2 - j, by omega⟩ = 1 := by
    rw [extDiffRev_of_lt _ _ (by dsimp; omega)]
    exact (congrArg d₁ (Fin.ext (by dsimp; omega))).trans h1
  have h2r : extDiffRev d₂ ⟨2 * m - 2 - j, by omega⟩ = -1 := by
    rw [extDiffRev_of_lt _ _ (by dsimp; omega)]
    exact (congrArg d₂ (Fin.ext (by dsimp; omega))).trans h2
  obtain ⟨hr1, hr2⟩ := neighbors_zero_adj_next hm hrev (j := 2 * m - 2 - j) (by omega) h1r h2r
  rw [extDiffRev_of_lt _ _ (by dsimp; omega)] at hr1 hr2
  exact ⟨(congrArg d₁ (Fin.ext (by dsimp; omega))).trans hr1,
    (congrArg d₂ (Fin.ext (by dsimp; omega))).trans hr2⟩

private lemma type2Pos_of_prefix_one_zero {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 0) :
    d ⟨2, by omega⟩ = -1 ∧ d ⟨3, by omega⟩ = -1 := by
  rcases (isExtDiffRowMiD_classification (by omega) d).mp hd with rfl | rfl | ht1 | ht2
  · simp only [rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
      show 1 < m - 1 by omega, ↓reduceIte] at hd1
    omega
  · simp only [extDiffNeg_apply, rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
      show 0 < m - 1 by omega, ↓reduceIte] at hd0
    omega
  · exfalso; rw [isType1ExtDiff_iff] at ht1
    rcases ht1 with hpos | hneg
    · rw [isType1PosExtDiff_iff] at hpos
      rcases hpos with rfl | ⟨h, _, _, _, rfl⟩
      · simp [rowA_apply, show 0 < 2 * m - 1 by omega] at hd0
      · simp only [type1Pos_apply, show 1 < 2 * m - 1 by omega, ↓reduceIte] at hd1
        split_ifs at hd1 <;> omega
    · rw [isType1PosExtDiff_iff] at hneg
      rcases hneg with h | ⟨h, _, _, _, h⟩ <;> have h0 := congrFun h ⟨0, by omega⟩
      · simp [extDiffNeg_apply, rowA_apply, show 0 < 2 * m - 1 by omega] at h0; omega
      · simp only [extDiffNeg_apply, type1Pos_apply, show 0 < 2 * m - 1 by omega, ↓reduceIte]
          at h0
        split_ifs at h0 <;> omega
  · rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
    rcases ht2 with ⟨h, l, hh1, hh2, hl, rfl⟩ | ⟨h, l, hh1, hh2, hl, hneg⟩
    · have hl1 : l = 1 := by
        simp only [type2Pos_apply, show 0 < 2 * m - 1 by omega,
          show 1 < 2 * m - 1 by omega, ↓reduceIte] at hd0 hd1
        split_ifs at hd0 <;> split_ifs at hd1 <;> omega
      subst hl1
      simp only [type2Pos_apply, show 2 < 2 * m - 1 by omega, show 3 < 2 * m - 1 by omega,
        ↓reduceIte]
      split_ifs <;> omega
    · exfalso; have h0 := congrFun hneg ⟨0, by omega⟩
      simp only [extDiffNeg_apply, type2Pos_apply, show 0 < 2 * m - 1 by omega, ↓reduceIte] at h0
      split_ifs at h0 <;> omega

private lemma not_neighbors_one_neg_one_interior {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (h : AreNeighbors d₁ d₂)
    {j : ℕ} (hj0 : 0 < j) (hj2 : j + 2 < 2 * m - 1)
    (h1 : d₁ ⟨j, by omega⟩ = 1) (h2 : d₂ ⟨j, by omega⟩ = -1) : False := by
  have hd₁ := h.isExtDiffRowMiD_left
  have hd₂ := h.isExtDiffRowMiD_right
  obtain ⟨h1n, h2n⟩ := neighbors_zero_adj_next hm h (by omega) h1 h2
  obtain ⟨h1p, h2p⟩ := neighbors_zero_adj_prev hm h hj0 (by omega) h1 h2
  have hb₁ := abs_le.mp (extDiff_abs_le_one (by omega) hd₁ ⟨j + 2, by omega⟩)
  have hb₂ := abs_le.mp (extDiff_abs_le_one (by omega) hd₂ ⟨j + 2, by omega⟩)
  have hr₁ := extDiff_rule1 (by omega) hd₁ ⟨j + 1, by omega⟩
  have hr₂ := extDiff_rule1 (by omega) hd₂ ⟨j + 1, by omega⟩
  have hfin2 : (⟨(⟨j + 1, by omega⟩ : Fin (2 * m - 2)).val + 1, by omega⟩ : Fin (2 * m)) =
      ⟨j + 2, by omega⟩ := Fin.ext rfl
  rw [hfin2] at hr₁ hr₂; dsimp only at hb₁ hb₂ hr₁ hr₂
  have h1_not_neg1 : d₁ ⟨j + 2, by omega⟩ ≠ -1 := by
    intro hneg
    have hr2 := extDiff_rule2 (by omega) hd₁ (a := j - 1) (p := j - 1) (q := j + 1) (b := j + 2)
      le_rfl (by omega) (by omega) (by omega) (fun _ ht1 ht2 ↦ False.elim (by omega)) h1p
      (fun t ht1 ht2 ↦ (congrArg d₁ (Fin.ext (by dsimp; omega))).trans h1) h1n
      (fun t ht1 ht2 ↦ (congrArg d₁ (Fin.ext (by dsimp; omega))).trans hneg)
    omega
  have h2_not_pos1 : d₂ ⟨j + 2, by omega⟩ ≠ 1 := by
    intro hpos
    have hr2 := extDiff_rule2_neg (by omega) hd₂ (a := j - 1) (p := j - 1) (q := j + 1)
      (b := j + 2) le_rfl (by omega) (by omega) (by omega)
      (fun _ ht1 ht2 ↦ False.elim (by omega)) h2p
      (fun t ht1 ht2 ↦ (congrArg d₂ (Fin.ext (by dsimp; omega))).trans h2) h2n
      (fun t ht1 ht2 ↦ (congrArg d₂ (Fin.ext (by dsimp; omega))).trans hpos)
    omega
  have hsum := adj_sum_Icc_abs_le_two hm h
    (j₁ := ⟨j, by omega⟩) (j₂ := ⟨j + 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  have hflt : Finset.univ.filter (fun x : Fin (2 * m) ↦ j ≤ x.val ∧ x.val ≤ j + 2) =
      insert ⟨j, by omega⟩ {⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  dsimp at hsum
  rw [hflt, Finset.sum_insert
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
    Finset.sum_pair (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega),
    h1, h2, h1n, h2n, show d₁ ⟨j + 2, by omega⟩ = 1 by omega,
    show d₂ ⟨j + 2, by omega⟩ = -1 by omega, abs_le] at hsum
  omega

private lemma not_neighbors_one_neg_one_zero {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (h : AreNeighbors d₁ d₂)
    (h1 : d₁ ⟨0, by omega⟩ = 1) (h2 : d₂ ⟨0, by omega⟩ = -1) : False := by
  obtain ⟨h1n, h2n⟩ := neighbors_zero_adj_next hm h (by omega) h1 h2
  obtain ⟨h1_2, h1_3⟩ := type2Pos_of_prefix_one_zero hm h.isExtDiffRowMiD_left h1 h1n
  have hd2_neg := isExtDiffRowMiD_extDiffNeg (by omega) h.isExtDiffRowMiD_right
  obtain ⟨h2_2n, h2_3n⟩ := type2Pos_of_prefix_one_zero hm hd2_neg (by simp [h2]) (by simp [h2n])
  simp only [extDiffNeg_apply] at h2_2n h2_3n
  have h2_2 : d₂ ⟨2, by omega⟩ = 1 := by omega
  have h2_3 : d₂ ⟨2 + 1, by omega⟩ = 1 := by
    rw [show (⟨2 + 1, by omega⟩ : Fin (2 * m)) = ⟨3, by omega⟩ from rfl]; omega
  have hsum := adj_sum_Icc_abs_le_two hm h
    (j₁ := ⟨2, by omega⟩) (j₂ := ⟨3, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  dsimp at hsum
  rw [sum_filter_Icc_pair (by omega), h1_2, h1_3, h2_2, h2_3, abs_le] at hsum; omega

private lemma not_neighbors_one_neg_one {m : ℕ} (hm : 3 ≤ m)
    {d₁ d₂ : Fin (2 * m) → ℤ} (h : AreNeighbors d₁ d₂) (j : Fin (2 * m - 1))
    (h1 : d₁ ⟨j.val, by omega⟩ = 1) (h2 : d₂ ⟨j.val, by omega⟩ = -1) : False := by
  by_cases hj0 : j.val = 0
  · have heq : (⟨j.val, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext hj0
    exact not_neighbors_one_neg_one_zero hm h (heq ▸ h1) (heq ▸ h2)
  · by_cases hj_last : j.val = 2 * m - 2
    · have hrev := areNeighbors_extDiffRev (by omega) h
      have h1r : extDiffRev d₁ ⟨0, by omega⟩ = 1 := by
        rw [extDiffRev_of_lt _ _ (by dsimp; omega)]
        exact (congrArg d₁ (Fin.ext (by dsimp; omega))).trans h1
      have h2r : extDiffRev d₂ ⟨0, by omega⟩ = -1 := by
        rw [extDiffRev_of_lt _ _ (by dsimp; omega)]
        exact (congrArg d₂ (Fin.ext (by dsimp; omega))).trans h2
      exact not_neighbors_one_neg_one_zero hm hrev h1r h2r
    · by_cases hj2 : j.val + 2 < 2 * m - 1
      · exact not_neighbors_one_neg_one_interior hm h (by omega) hj2 h1 h2
      · have hj_eq : j.val = 2 * m - 3 := by have := j.isLt; omega
        have hrev := areNeighbors_extDiffRev (by omega) h
        have h1r : extDiffRev d₁ ⟨1, by omega⟩ = 1 := by
          rw [extDiffRev_of_lt _ _ (by dsimp; omega)]
          exact (congrArg d₁ (Fin.ext (by dsimp; omega))).trans h1
        have h2r : extDiffRev d₂ ⟨1, by omega⟩ = -1 := by
          rw [extDiffRev_of_lt _ _ (by dsimp; omega)]
          exact (congrArg d₂ (Fin.ext (by dsimp; omega))).trans h2
        exact not_neighbors_one_neg_one_interior hm hrev (by omega) (by omega) h1r h2r

/-- Lemma 3.9: in neighboring extended difference rows `d₁, d₂` of even order `2 * m` (`m ≥ 3`),
corresponding interior entries satisfy `|d₁ j - d₂ j| ≤ 1`. -/
theorem neighbors_abs_sub_le_one {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) (j : Fin (2 * m - 1)) :
    |d₁ ⟨j.val, by omega⟩ - d₂ ⟨j.val, by omega⟩| ≤ 1 := by
  have hb₁ := abs_le.mp (extDiff_abs_le_one (by omega) h.isExtDiffRowMiD_left j)
  have hb₂ := abs_le.mp (extDiff_abs_le_one (by omega) h.isExtDiffRowMiD_right j)
  by_contra hgt; rw [abs_le] at hgt
  rcases (by omega :
      (d₁ ⟨j.val, by omega⟩ = 1 ∧ d₂ ⟨j.val, by omega⟩ = -1) ∨
      (d₁ ⟨j.val, by omega⟩ = -1 ∧ d₂ ⟨j.val, by omega⟩ = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact not_neighbors_one_neg_one hm h j h1 h2
  · exact not_neighbors_one_neg_one hm (areNeighbors_symm h) j h2 h1

/-- Lemma 3.9 (explicit exclusion): no interior column of neighboring extended difference rows
places `1` over `-1` or `-1` over `1`. -/
theorem neighbors_no_one_over_neg_one {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) (j : Fin (2 * m - 1)) :
    (d₁ ⟨j.val, by omega⟩ = 1 → d₂ ⟨j.val, by omega⟩ ≠ -1) ∧
    (d₁ ⟨j.val, by omega⟩ = -1 → d₂ ⟨j.val, by omega⟩ ≠ 1) := by
  have hle := abs_le.mp (neighbors_abs_sub_le_one hm h j)
  exact ⟨fun h1 h2 ↦ by omega, fun h1 h2 ↦ by omega⟩

end Lemma3_9

/-! ### Lemma 3.10: Vertical Difference Profiles and Distinct Adjacent Rows -/

section Lemma3_10

private lemma unequal_neighbors_vertExt_of_step_le_one {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {j₁ j₂ : Fin (2 * m)} (hlt : j₁.val < j₂.val)
    (hsum : |(∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j) : ℤ)| = 2)
    (hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j)
    (hstep₁ : |extDiffRow (L ⟨i.val + 1, by omega⟩) j₁ -
      extDiffRow (L ⟨i.val, by omega⟩) j₁| ≤ 1)
    (hstep₂ : |extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨j₂.val - 1, by omega⟩ -
      extDiffRow (L ⟨i.val, by omega⟩) ⟨j₂.val - 1, by omega⟩| ≤ 1) :
    j₁.val + 2 ≤ j₂.val ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        vertExtDiff L i j₁ = -s ∧
        vertExtDiff L i j₂ = s ∧
        ∀ j : Fin (2 * m), j₁.val < j.val → j.val < j₂.val → vertExtDiff L i j = 0 := by
  let f : Fin (2 * m) → ℤ :=
    fun j ↦ extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j
  have hge2 : j₁.val + 2 ≤ j₂.val := by
    by_contra hlt2
    have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val) =
        {j₁} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hflt, Finset.sum_singleton] at hsum
    omega
  refine ⟨hge2, ?_⟩
  let j_end : Fin (2 * m) := ⟨j₂.val - 1, by omega⟩
  have hf_zero : ∀ x : Fin (2 * m), j₁.val < x.val → x.val < j₂.val - 1 → f x = 0 := by
    intro x hx1 hx2
    dsimp only [f]
    rw [hmid x hx1 (by omega), sub_self]
  have hsum_prefix : ∀ (b : Fin (2 * m)), j₁.val < b.val → b.val ≤ j₂.val - 1 →
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < b.val), f j =
        f j₁ := by
    intro b hb1 hb2
    have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < b.val) =
        insert j₁ (Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val < j.val ∧ j.val < b.val)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hflt, Finset.sum_insert (by simp)]
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val < j.val ∧ j.val < b.val),
        f j = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_filter.mp hx
        exact hf_zero x hx'.2.1 (by omega)
    rw [hrest, add_zero]
  have hsum_full :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val), f j =
        f j₁ + f j_end := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val) =
        insert j_end
          (Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j_end.val)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        j_end]
      omega
    rw [hflt, Finset.sum_insert (by simp), hsum_prefix j_end (by dsimp [j_end]; omega) le_rfl,
      add_comm]
  change |∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
    f j| = 2 at hsum
  have htel_full := vertExtDiff_telescoping hm hL i hlt.le
  change vertExtDiff L i j₂ - vertExtDiff L i j₁ =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val), f j
    at htel_full
  rw [hsum_full] at hsum htel_full
  change |f j₁| ≤ 1 at hstep₁
  change |f j_end| ≤ 1 at hstep₂
  rw [abs_le] at hstep₁ hstep₂
  have hv₁ := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i j₁)
  have hv₂ := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i j₂)
  rcases eq_or_eq_neg_of_abs_eq hsum with hpos | hneg
  · refine ⟨1, Or.inl rfl, by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
    have htel_j := vertExtDiff_telescoping hm hL i hj1.le
    change vertExtDiff L i j - vertExtDiff L i j₁ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) ↦ j₁.val ≤ k.val ∧ k.val < j.val), f k
      at htel_j
    rw [hsum_prefix j hj1 (by omega)] at htel_j
    omega
  · refine ⟨-1, Or.inr rfl, by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
    have htel_j := vertExtDiff_telescoping hm hL i hj1.le
    change vertExtDiff L i j - vertExtDiff L i j₁ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) ↦ j₁.val ≤ k.val ∧ k.val < j.val), f k
      at htel_j
    rw [hsum_prefix j hj1 (by omega)] at htel_j
    omega

/-- Lemma 3.10 (vertical difference profile): if consecutive rows `i` and `i + 1` of
`L ∈ MiD (2 * m)` (`m ≥ 3`) are determined by columns `j₁ < j₂` and agree strictly inside
`(j₁, j₂ - 1)`, then `j₁ + 2 ≤ j₂` and `vertExtDiff L i` has profile `(-s, 0, …, 0, s)` across
`[j₁, j₂]` for some `s ∈ {1, -1}`. -/
theorem unequal_neighbors_vertExt {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {j₁ j₂ : Fin (2 * m)} (hlt : j₁.val < j₂.val)
    (hsum : |(∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j) : ℤ)| = 2)
    (hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j) :
    j₁.val + 2 ≤ j₂.val ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        vertExtDiff L i j₁ = -s ∧
        vertExtDiff L i j₂ = s ∧
        ∀ j : Fin (2 * m), j₁.val < j.val → j.val < j₂.val → vertExtDiff L i j = 0 := by
  have hadj := areNeighbors_row_succ (by omega) hL i
  have hstep₁ : |extDiffRow (L ⟨i.val + 1, by omega⟩) j₁ -
      extDiffRow (L ⟨i.val, by omega⟩) j₁| ≤ 1 := by
    rw [abs_sub_comm]
    exact neighbors_abs_sub_le_one hm hadj ⟨j₁.val, by have := j₂.isLt; omega⟩
  have hstep₂ : |extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨j₂.val - 1, by omega⟩ -
      extDiffRow (L ⟨i.val, by omega⟩) ⟨j₂.val - 1, by omega⟩| ≤ 1 := by
    rw [abs_sub_comm]
    exact neighbors_abs_sub_le_one hm hadj ⟨j₂.val - 1, by have := j₂.isLt; omega⟩
  exact unequal_neighbors_vertExt_of_step_le_one hm hL i hlt hsum hmid hstep₁ hstep₂

/-- Lemma 3.10 (next-row distinctness): if consecutive rows `i` and `i + 1` of `L ∈ MiD (2 * m)`
(`m ≥ 3`) are determined by `j₁ < j₂` and agree strictly inside `(j₁, j₂ - 1)`, and row `i + 2`
exists (`i + 2 < 2 * m`), then `extDiffRow (L (i + 2))` differs from both `extDiffRow (L i)` and
`extDiffRow (L (i + 1))`. -/
theorem unequal_neighbors_ne_next {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {j₁ j₂ : Fin (2 * m)} (hlt : j₁.val < j₂.val)
    (hsum : |(∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j) : ℤ)| = 2)
    (hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j)
    (hi2 : i.val + 2 < 2 * m) :
    extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
      extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩) := by
  obtain ⟨hge2, s, hs, hv₁, hv₂, hvmid⟩ :=
    unequal_neighbors_vertExt hm hL i hlt hsum hmid
  let j_mid : Fin (2 * m) := ⟨j₁.val + 1, by omega⟩
  have hv_mid : vertExtDiff L i j_mid = 0 :=
    hvmid j_mid (by dsimp [j_mid]; omega) (by dsimp [j_mid]; omega)
  let i' : Fin (2 * m - 1) := ⟨i.val + 1, by omega⟩
  constructor
  · intro heq
    have hsum' :
        |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
          (extDiffRow (L ⟨i'.val + 1, by omega⟩) j -
            extDiffRow (L ⟨i'.val, by omega⟩) j) : ℤ)| = 2 := by
      have hneg_sum :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
            (extDiffRow (L ⟨i'.val + 1, by omega⟩) j -
              extDiffRow (L ⟨i'.val, by omega⟩) j)) =
          -(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
            (extDiffRow (L ⟨i.val + 1, by omega⟩) j -
              extDiffRow (L ⟨i.val, by omega⟩) j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hi'_eq : (⟨i'.val + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 2, hi2⟩ := Fin.ext rfl
        have hi'0_eq : (⟨i'.val, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
        rw [hi'_eq, hi'0_eq, heq]
        ring
      rw [hneg_sum, abs_neg, hsum]
    have hmid' : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
        extDiffRow (L ⟨i'.val, by omega⟩) j = extDiffRow (L ⟨i'.val + 1, by omega⟩) j := by
      intro j hj1 hj2
      have hi'_eq : (⟨i'.val + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 2, hi2⟩ := Fin.ext rfl
      have hi'0_eq : (⟨i'.val, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      rw [hi'_eq, hi'0_eq, heq]
      exact (hmid j hj1 hj2).symm
    obtain ⟨_, _, _, _, _, hvmid'⟩ :=
      unequal_neighbors_vertExt hm hL i' hlt hsum' hmid'
    have hv_mid' : vertExtDiff L i' j_mid = 0 :=
      hvmid' j_mid (by dsimp [j_mid]; omega) (by dsimp [j_mid]; omega)
    have hne := vertExtDiff_add_succ_ne_zero (by omega) hL hi2 j_mid
    have hi_eta : (⟨i.val, i.isLt⟩ : Fin (2 * m - 1)) = i := Fin.eta i i.isLt
    rw [hi_eta] at hne
    exact hne (by change vertExtDiff L i j_mid + vertExtDiff L i' j_mid = 0; omega)
  · intro heq
    have hconst : ∀ j : Fin (2 * m), vertExtDiff L i' j = vertExtDiff L i' ⟨0, by omega⟩ :=
      vertExtDiff_row_const_of_extDiffRow_eq (by omega) L i' heq.symm
    set c := vertExtDiff L i' ⟨0, by omega⟩
    have hc : |c| ≤ 1 := vertExtDiff_abs_le_one (by omega) hL i' ⟨0, by omega⟩
    rw [abs_le] at hc
    have hne₁ : vertExtDiff L i j₁ + vertExtDiff L i' j₁ ≠ 0 := by
      simpa [Fin.eta] using vertExtDiff_add_succ_ne_zero (by omega) hL hi2 j₁
    have hne_mid : vertExtDiff L i j_mid + vertExtDiff L i' j_mid ≠ 0 := by
      simpa [Fin.eta] using vertExtDiff_add_succ_ne_zero (by omega) hL hi2 j_mid
    have hne₂ : vertExtDiff L i j₂ + vertExtDiff L i' j₂ ≠ 0 := by
      simpa [Fin.eta] using vertExtDiff_add_succ_ne_zero (by omega) hL hi2 j₂
    rw [hv₁, hconst j₁] at hne₁
    rw [hv_mid, hconst j_mid] at hne_mid
    rw [hv₂, hconst j₂] at hne₂
    rcases hs with rfl | rfl <;> omega

/-- Lemma 3.10 (previous-row distinctness): if consecutive rows `i` and `i + 1` of
`L ∈ MiD (2 * m)` (`m ≥ 3`) are determined by `j₁ < j₂` and agree strictly inside `(j₁, j₂ - 1)`,
and row `i - 1` exists (`0 < i`), then `extDiffRow (L (i - 1))` differs from both `extDiffRow (L i)`
and `extDiffRow (L (i + 1))`. -/
theorem unequal_neighbors_ne_prev {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {j₁ j₂ : Fin (2 * m)} (hlt : j₁.val < j₂.val)
    (hsum : |(∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j) : ℤ)| = 2)
    (hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j)
    (hi0 : 0 < i.val) :
    extDiffRow (L ⟨i.val - 1, by omega⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
      extDiffRow (L ⟨i.val - 1, by omega⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩) := by
  have hL' : flipRows L ∈ MiD (2 * m) := mem_MiD_flipRows_iff.mpr hL
  let k : Fin (2 * m - 1) := ⟨2 * m - 2 - i.val, by omega⟩
  have hk2 : k.val + 2 < 2 * m := by dsimp [k]; omega
  have hr_k0 :
      extDiffRow (flipRows L ⟨k.val, by omega⟩) = extDiffRow (L ⟨i.val + 1, by omega⟩) := by
    rw [extDiffRow_flipRows]
    congr 2
    exact Fin.ext (by dsimp [k]; omega)
  have hr_k1 :
      extDiffRow (flipRows L ⟨k.val + 1, by omega⟩) = extDiffRow (L ⟨i.val, by omega⟩) := by
    rw [extDiffRow_flipRows]
    congr 2
    exact Fin.ext (by dsimp [k]; omega)
  have hr_k2 :
      extDiffRow (flipRows L ⟨k.val + 2, hk2⟩) = extDiffRow (L ⟨i.val - 1, by omega⟩) := by
    rw [extDiffRow_flipRows]
    congr 2
    exact Fin.ext (by dsimp [k]; omega)
  have hsum' :
      |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
        (extDiffRow (flipRows L ⟨k.val + 1, by omega⟩) j -
          extDiffRow (flipRows L ⟨k.val, by omega⟩) j) : ℤ)| = 2 := by
    have hneg :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
          (extDiffRow (flipRows L ⟨k.val + 1, by omega⟩) j -
            extDiffRow (flipRows L ⟨k.val, by omega⟩) j)) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
          (extDiffRow (L ⟨i.val + 1, by omega⟩) j -
            extDiffRow (L ⟨i.val, by omega⟩) j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hr_k0, hr_k1]
      ring
    rw [hneg, abs_neg, hsum]
  have hmid' : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (flipRows L ⟨k.val, by omega⟩) j =
        extDiffRow (flipRows L ⟨k.val + 1, by omega⟩) j := by
    intro j hj1 hj2
    rw [hr_k0, hr_k1]
    exact (hmid j hj1 hj2).symm
  have hres := unequal_neighbors_ne_next hm hL' k hlt hsum' hmid' hk2
  rw [hr_k0, hr_k1, hr_k2] at hres
  exact hres.symm

/-- Lemma 3.10 (combined adjacent-row distinctness): both `i - 1` (when `0 < i`) and `i + 2`
(when `i + 2 < 2 * m`) differ in extended difference row from both determined neighboring rows `i`
and `i + 1` in `L ∈ MiD (2 * m)` (`m ≥ 3`). -/
theorem unequal_neighbors_ne_prev_next {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {j₁ j₂ : Fin (2 * m)} (hlt : j₁.val < j₂.val)
    (hsum : |(∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j) : ℤ)| = 2)
    (hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j) :
    (∀ _ : 0 < i.val,
      extDiffRow (L ⟨i.val - 1, by omega⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
        extDiffRow (L ⟨i.val - 1, by omega⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩)) ∧
    (∀ hi2 : i.val + 2 < 2 * m,
      extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
        extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩)) :=
  ⟨unequal_neighbors_ne_prev hm hL i hlt hsum hmid,
    unequal_neighbors_ne_next hm hL i hlt hsum hmid⟩

end Lemma3_10

end Papers.arxiv_2112_13912
