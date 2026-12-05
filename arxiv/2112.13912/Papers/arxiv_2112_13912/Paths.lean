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

public import Papers.arxiv_2112_13912.Cycles
public import Papers.arxiv_2112_13912.PathDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Validity and Cyclic Identification of Path Extended Difference Rows

Lean 4 formalization of the forward validity and cyclic boundary remarks for Theorem 3.6 from
Section 3.3 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares*
(`arXiv:2112.13912v1`):

- Forward validity of `rowA`, `type1Pos`, and `type2Pos` (and their negations) as even-order
  maximum-inner-distance extended difference rows (`isExtDiffRowMiD_rowA`,
  `isExtDiffRowMiD_extDiffNeg_rowA`, `isExtDiffRowMiD_type1Pos`,
  `isExtDiffRowMiD_of_isType1ExtDiff`, `isExtDiffRowMiD_type2Pos`,
  `isExtDiffRowMiD_of_isType2ExtDiff`).
- Identification of the cyclic `|h| = 1` rows inside Types 1 and 2 (`type1Pos_one_eq_constExtDiff`,
  `extDiffRotate_rowC_eq_type2Pos`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `isExtDiffRowMiD_rowA`, `isExtDiffRowMiD_extDiffNeg_rowA`, `isExtDiffRowMiD_type1Pos`,
  `isExtDiffRowMiD_of_isType1ExtDiff`, `isExtDiffRowMiD_type2Pos`,
  `isExtDiffRowMiD_of_isType2ExtDiff`.
- `type1Pos_one_eq_constExtDiff`, `extDiffRotate_rowC_eq_type2Pos`.

## Source correspondence

- Section 3.3 (`main.tex`, lines 703–778):
  - Remark (lines 719–721): `type1Pos_one_eq_constExtDiff`, `extDiffRotate_rowC_eq_type2Pos`.
  - Post-proof remark on sufficiency (line 778): `isExtDiffRowMiD_rowA`,
    `isExtDiffRowMiD_extDiffNeg_rowA`, `isExtDiffRowMiD_type1Pos`,
    `isExtDiffRowMiD_of_isType1ExtDiff`, `isExtDiffRowMiD_type2Pos`,
    `isExtDiffRowMiD_of_isType2ExtDiff`.

## Formalization Notes

- No erratum is needed for these results; the minor typographical slips in the proof display on
  `main.tex:732` (`m_1 = m_q = \frac{n}{2} - h - 1`, `m_i = 2`) and `main.tex:770`
  (`\frac{n}{2} - h + 1`) do not affect the theorem statement, whose exact lengths are
  `m_1 = m_q = \frac{n}{2} - h + 1`, `m_i = 1`, and `m \le \frac{n}{2} - h - 1`.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Shared Counting and Interval Helpers -/

section Helpers

private lemma fin_sum_init_add_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) :
    ∑ j : Fin n, f j =
      (∑ j : Fin (n - 1), f ⟨j.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert ⟨n - 1, by omega⟩ (Finset.univ.filter fun j : Fin n ↦ j.val < n - 1) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]
    have := j.isLt; omega
  have hnotmem : (⟨n - 1, by omega⟩ : Fin n) ∉
      Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]
  congr 1
  have hbij : Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1) =
      Finset.univ.map ⟨fun j : Fin (n - 1) ↦ (⟨j.val, by omega⟩ : Fin n),
        fun _ _ h ↦ Fin.ext (congrArg (@Fin.val n) h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.isLt⟩
  rw [hbij, Finset.sum_map]
  rfl

private lemma card_filter_Icc_fin {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b)).card = b - a + 1 := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) =
      (Finset.Icc a b).attach.map
        ⟨fun x ↦ (⟨x.1, by have := Finset.mem_Icc.mp x.2; omega⟩ : Fin n),
          fun _ _ h ↦ Subtype.ext (congrArg (@Fin.val n) h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Icc]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  omega

private lemma card_no_adj_le {n a b : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hab : a ≤ b) (hb : b < n)
    (hno : ∀ j : ℕ, a ≤ j → ∀ hj : j + 1 ≤ b, ¬ (P ⟨j, by omega⟩ ∧ P ⟨j + 1, by omega⟩)) :
    2 * (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b ∧ P j)).card ≤
      (b - a + 1) + 1 := by
  set S := Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b ∧ P j)
  let S' := S.filter (fun j : Fin n ↦ j.val < b)
  have hS_le : S.card ≤ S'.card + 1 := by
    have hsub : S ⊆ insert ⟨b, hb⟩ S' := by
      intro x hx
      simp only [Finset.mem_insert, S', S, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff] at hx ⊢
      by_cases hxb : x.val = b
      · exact Or.inl hxb
      · exact Or.inr ⟨⟨hx.1, hx.2.1, hx.2.2⟩, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  let fFun : Fin n → Fin n := fun j ↦ if hj : j.val + 1 < n then ⟨j.val + 1, hj⟩ else ⟨0, by omega⟩
  let f : Fin n ↪ Fin n :=
    ⟨fFun, by
      intro x y h
      dsimp only [fFun] at h
      by_cases hx : x.val + 1 < n <;> by_cases hy : y.val + 1 < n
      · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff] at h; exact Fin.ext (by omega)
      · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff] at h; omega
      · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff] at h; omega
      · have := x.isLt; have := y.isLt; exact Fin.ext (by omega)⟩
  have hdj : Disjoint S (S'.map f) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    rcases hx' with ⟨y, ⟨⟨hy1, hy2, hyP⟩, hyb⟩, hfy⟩
    have hyn : y.val + 1 < n := by omega
    have hxy : x = ⟨y.val + 1, hyn⟩ := by
      have hfy' : fFun y = x := hfy
      dsimp only [fFun] at hfy'
      rw [dite_eq_left hyn] at hfy'
      exact hfy'.symm
    exact hno y.val hy1 (by omega) ⟨by simpa using hyP, hxy ▸ hx.2.2⟩
  have hsubU : S ∪ S'.map f ⊆ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_map, S', S, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with ⟨hx1, hx2, _⟩ | ⟨y, ⟨⟨hy1, _, _⟩, hyb⟩, hfy⟩
    · exact ⟨hx1, hx2⟩
    · have hyn : y.val + 1 < n := by omega
      have hxy : x.val = y.val + 1 := by
        have hfy' : fFun y = x := hfy
        dsimp only [fFun] at hfy'
        rw [dite_eq_left hyn] at hfy'
        exact (congrArg Fin.val hfy').symm
      omega
  have hcardU := Finset.card_le_card hsubU
  rw [Finset.card_union_of_disjoint hdj, Finset.card_map, card_filter_Icc_fin hab hb] at hcardU
  omega

private lemma sum_interval_three_vals {m a b : ℕ} {d : Fin (2 * m) → ℤ}
    (_hb : b < 2 * m - 1)
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
        d ⟨j.val, by omega⟩ =
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card : ℤ) -
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1)).card : ℤ) := by
  let I := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b)
  let P := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)
  let N := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1)
  let Z := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)
  have hsplit : I = P ∪ (N ∪ Z) := by
    ext x
    simp only [I, P, N, Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have h := hbd x; rw [abs_le] at h
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases show d ⟨x.val, by omega⟩ = 1 ∨ d ⟨x.val, by omega⟩ = -1 ∨
          d ⟨x.val, by omega⟩ = 0 by omega with h1 | h1 | h1
      · exact Or.inl ⟨hx1, hx2, h1⟩
      · exact Or.inr (Or.inl ⟨hx1, hx2, h1⟩)
      · exact Or.inr (Or.inr ⟨hx1, hx2, h1⟩)
    · rintro (⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩) <;> exact ⟨hx1, hx2⟩
  have hdj1 : Disjoint P (N ∪ Z) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [P, N, Z, Finset.mem_filter, Finset.mem_union] at hx1 hx2; omega
  have hdj2 : Disjoint N Z := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [N, Z, Finset.mem_filter] at hx1 hx2; omega
  change ∑ j ∈ I, d ⟨j.val, by omega⟩ = (P.card : ℤ) - (N.card : ℤ)
  rw [hsplit, Finset.sum_union hdj1, Finset.sum_union hdj2]
  have hP : ∑ j ∈ P, d ⟨j.val, by omega⟩ = (P.card : ℤ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2.2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hN : ∑ j ∈ N, d ⟨j.val, by omega⟩ = -(N.card : ℤ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2.2,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hZ : ∑ j ∈ Z, d ⟨j.val, by omega⟩ = 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2.2,
      Finset.sum_const, nsmul_eq_mul, mul_zero]
  rw [hP, hN, hZ]; ring

private lemma card_interval_three_vals {m a b : ℕ} {d : Fin (2 * m) → ℤ}
    (hab : a ≤ b) (hb : b < 2 * m - 1)
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) :
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card +
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1)).card +
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card = b - a + 1 := by
  let I := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b)
  let P := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)
  let N := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1)
  let Z := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)
  have hsplit : I = P ∪ (N ∪ Z) := by
    ext x
    simp only [I, P, N, Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have h := hbd x; rw [abs_le] at h
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases show d ⟨x.val, by omega⟩ = 1 ∨ d ⟨x.val, by omega⟩ = -1 ∨
          d ⟨x.val, by omega⟩ = 0 by omega with h1 | h1 | h1
      · exact Or.inl ⟨hx1, hx2, h1⟩
      · exact Or.inr (Or.inl ⟨hx1, hx2, h1⟩)
      · exact Or.inr (Or.inr ⟨hx1, hx2, h1⟩)
    · rintro (⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩) <;> exact ⟨hx1, hx2⟩
  have hdj1 : Disjoint P (N ∪ Z) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [P, N, Z, Finset.mem_filter, Finset.mem_union] at hx1 hx2; omega
  have hdj2 : Disjoint N Z := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [N, Z, Finset.mem_filter] at hx1 hx2; omega
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hdj2,
    card_filter_Icc_fin hab hb] at hcard
  change P.card + N.card + Z.card = b - a + 1
  omega

private lemma sum_init_three_vals {m : ℕ} (_hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) :
    ∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ =
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card : ℤ) -
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card : ℤ) := by
  have h := sum_interval_three_vals (a := 0) (b := 2 * m - 2) (by omega) hbd
  have h1 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ 0 ≤ j.val ∧ j.val ≤ 2 * m - 2) =
      Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := x.isLt; omega
  have h2 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
  have h3 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = -1) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
  rwa [h1, h2, h3] at h

private lemma card_init_three_vals {m : ℕ} (_hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) :
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card +
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card +
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card = 2 * m - 1 := by
  have h := card_interval_three_vals (a := 0) (b := 2 * m - 2) (by omega) (by omega) hbd
  have h1 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
  have h2 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = -1) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
  have h3 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 0) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
  rw [h1, h2, h3] at h; omega

private lemma interval_mod_ne_zero_of_even_len {m : ℕ} (hm : 2 ≤ m) {L : ℕ} (hLe : 2 ∣ L)
    {S : ℤ} (hS_lo : -(2 * (m : ℤ)) < S) (hS_hi : S < 2 * (m : ℤ)) (hS0 : S ≠ 0) :
    ((L : ℤ) * (m : ℤ) + S) % ((2 * m : ℕ) : ℤ) ≠ 0 := by
  rcases hLe with ⟨t, rfl⟩
  intro hmod
  have h1 : (((2 * t : ℕ) : ℤ) * (m : ℤ) + S) % ((2 * m : ℕ) : ℤ) = S % ((2 * m : ℕ) : ℤ) := by
    rw [show (((2 * t : ℕ) : ℤ) * (m : ℤ) + S) = S + (t : ℤ) * ((2 * m : ℕ) : ℤ) by
      push_cast; ring, Int.add_mul_emod_self_right]
  rw [h1] at hmod
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((2 * m : ℕ) : ℤ) * q ≤ -((2 * m : ℕ) : ℤ) :=
        (Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (by omega)).trans_eq (Int.mul_neg_one _)
      omega
    · have : ((2 * m : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) * q :=
        (Int.mul_one _).symm.trans_le
          (Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) (by omega))
      omega
  rw [hq0, mul_zero] at hq
  exact hS0 hq

private lemma interval_mod_ne_zero_of_odd_len {m : ℕ} (_hm : 2 ≤ m) {L : ℕ} (hLo : ¬ 2 ∣ L)
    {S : ℤ} (hS_lo : -(m : ℤ) < S) (hS_hi : S < (m : ℤ)) :
    ((L : ℤ) * (m : ℤ) + S) % ((2 * m : ℕ) : ℤ) ≠ 0 := by
  have hL_eq : L = 2 * (L / 2) + 1 := by omega
  intro hmod
  have h1 : ((L : ℤ) * (m : ℤ) + S) % ((2 * m : ℕ) : ℤ) =
      ((m : ℤ) + S) % ((2 * m : ℕ) : ℤ) := by
    rw [show (L : ℤ) * (m : ℤ) + S = ((m : ℤ) + S) + ((L / 2 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) by
      have : (L : ℤ) = 2 * ((L / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hL_eq
      rw [this]; push_cast; ring, Int.add_mul_emod_self_right]
  rw [h1, Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  omega

private lemma interval_mod_ne_zero_of_odd_len_pos {m : ℕ} (hm : 2 ≤ m) {L : ℕ} (hLo : ¬ 2 ∣ L)
    {S : ℤ} (hS_lo : 0 ≤ S) (hS_hi : S < 3 * (m : ℤ)) (hSm : S ≠ (m : ℤ)) :
    ((L : ℤ) * (m : ℤ) + S) % ((2 * m : ℕ) : ℤ) ≠ 0 := by
  have hL_eq : L = 2 * (L / 2) + 1 := by omega
  intro hmod
  have h1 : ((L : ℤ) * (m : ℤ) + S) % ((2 * m : ℕ) : ℤ) =
      ((m : ℤ) + S) % ((2 * m : ℕ) : ℤ) := by
    rw [show (L : ℤ) * (m : ℤ) + S = ((m : ℤ) + S) + ((L / 2 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) by
      have : (L : ℤ) = 2 * ((L / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hL_eq
      rw [this]; push_cast; ring, Int.add_mul_emod_self_right]
  rw [h1] at hmod
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((2 * m : ℕ) : ℤ) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    · have : 2 * ((2 * m : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) * q := by
        calc 2 * ((2 * m : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) * 2 := by ring
          _ ≤ ((2 * m : ℕ) : ℤ) * q := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ q) (by omega)
      omega
  rw [hq1, mul_one] at hq
  push_cast at hq
  omega

private lemma card_odd_le_Icc {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    2 * (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b ∧ j.val % 2 = 1)).card ≤
      (b - a + 1) + 1 ∧
    2 * (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b ∧ j.val % 2 = 0)).card ≤
      (b - a + 1) + 1 := by
  refine ⟨card_no_adj_le hab hb fun j _ _ ⟨h1, h2⟩ ↦ by dsimp at h1 h2; omega,
    card_no_adj_le hab hb fun j _ _ ⟨h1, h2⟩ ↦ by dsimp at h1 h2; omega⟩

end Helpers

/-! ### Forward Validity of Row A, Type 1, and Type 2 -/

section ForwardValidity

/-- `rowA (2 * m)` is an even-order maximum-inner-distance extended difference row for `m ≥ 2`. -/
theorem isExtDiffRowMiD_rowA {m : ℕ} (hm : 2 ≤ m) : IsExtDiffRowMiD (rowA (2 * m)) := by
  rw [isExtDiffRowMiD_iff_spec hm]
  have hbd : ∀ j : Fin (2 * m - 1), |rowA (2 * m) ⟨j.val, by omega⟩| ≤ 1 := fun j ↦ by
    simp only [rowA_apply, j.isLt, ↓reduceIte]
    split_ifs <;> norm_num
  refine ⟨hbd, ?_, ?_, ?_⟩
  · simp [rowA_apply]; omega
  · rw [fin_sum_init_add_last (by omega)]
    rw [sum_init_three_vals hm hbd]
    have hP : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        rowA (2 * m) ⟨j.val, by omega⟩ = 1)).card = m - 1 := by
      rw [← Fintype.card_fin (m - 1), ← Finset.card_univ]
      symm
      refine Finset.card_bij
        (fun (k : Fin (m - 1)) _ ↦ (⟨2 * k.val + 1, by have := k.isLt; omega⟩ : Fin (2 * m - 1)))
        (fun k _ ↦ by
          simp [rowA_apply])
        (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowA_apply, j.isLt, ↓reduceIte]
            at hj
          have hodd : j.val % 2 = 1 := by split_ifs at hj with h <;> omega
          exact ⟨⟨j.val / 2, by have := j.isLt; omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
    have hN : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        rowA (2 * m) ⟨j.val, by omega⟩ = -1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj; simp only [rowA_apply, j.isLt, ↓reduceIte] at hj; split_ifs at hj
    rw [hP, hN, rowA_apply]
    simp only [lt_self_iff_false, ↓reduceIte, show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by omega]
    have : ((m - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + (1 - (m : ℤ)) = 0 := by omega
    rw [this]; simp
  · rw [isValidDiffRow_diffRowOfExt_iff hm hbd]
    intro a b hab hb
    rw [sum_interval_three_vals hb hbd]
    have hN : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ rowA (2 * m) ⟨j.val, by omega⟩ = -1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      simp only [rowA_apply, j.isLt, ↓reduceIte]
      rintro ⟨_, _, h⟩; split_ifs at h
    have hP_eq : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ rowA (2 * m) ⟨j.val, by omega⟩ = 1) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ j.val % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowA_apply, j.isLt, ↓reduceIte]
      split_ifs with h <;> omega
    have hZ_eq : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ rowA (2 * m) ⟨j.val, by omega⟩ = 0) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ j.val % 2 = 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowA_apply, j.isLt, ↓reduceIte]
      split_ifs with h <;> omega
    have htot := card_interval_three_vals hab hb hbd
    rw [hN, hP_eq, hZ_eq] at htot
    rw [hN, hP_eq]
    have hno := card_odd_le_Icc hab hb
    set c := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ j.val % 2 = 1)).card
    have hc_le_tot : c ≤ m - 1 := by
      have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            a ≤ j.val ∧ j.val ≤ b ∧ j.val % 2 = 1) ⊆
          Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val % 2 = 1) :=
        fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2.2
      have htot_odd : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val % 2 = 1)).card =
          m - 1 := by
        rw [← Fintype.card_fin (m - 1), ← Finset.card_univ]
        symm
        refine Finset.card_bij
          (fun (k : Fin (m - 1)) _ ↦ (⟨2 * k.val + 1, by have := k.isLt; omega⟩ : Fin (2 * m - 1)))
          (fun k _ ↦ by simp)
          (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val / 2, by have := j.isLt; omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp; omega)⟩)
      exact (Finset.card_le_card hsub).trans_eq htot_odd
    simp only [Nat.cast_zero, sub_zero]
    by_cases hLe : 2 ∣ (b - a + 1)
    · exact interval_mod_ne_zero_of_even_len hm hLe (by omega) (by omega) (by omega)
    · exact interval_mod_ne_zero_of_odd_len hm hLe (by omega) (by omega)

/-- `extDiffNeg (rowA (2 * m))` is an even-order maximum-inner-distance extended difference row for
`m ≥ 2`. -/
theorem isExtDiffRowMiD_extDiffNeg_rowA {m : ℕ} (hm : 2 ≤ m) :
    IsExtDiffRowMiD (extDiffNeg (rowA (2 * m))) :=
  isExtDiffRowMiD_extDiffNeg (by omega) (isExtDiffRowMiD_rowA hm)

/-- Every valid positive-tail Type 1 constructor `type1Pos m h` is a maximum-inner-distance
extended difference row. -/
theorem isExtDiffRowMiD_type1Pos {m h : ℕ} (hm : 2 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 1)
    (hpar : h % 2 = if 2 ∣ m then 1 else 0) :
    IsExtDiffRowMiD (type1Pos m h) := by
  rw [isExtDiffRowMiD_iff_spec hm]
  have hbd : ∀ j : Fin (2 * m - 1), |type1Pos m h ⟨j.val, by omega⟩| ≤ 1 := fun j ↦ by
    simp only [type1Pos_apply, j.isLt, ↓reduceIte]
    split_ifs <;> norm_num
  have hZ_all : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      type1Pos m h ⟨j.val, by omega⟩ = 0)).card = h - 1 := by
    rw [← Fintype.card_fin (h - 1), ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (r : Fin (h - 1)) _ ↦ (⟨(m + 1 - h) + 2 * r.val, by have := r.isLt; omega⟩ :
        Fin (2 * m - 1)))
      (fun r _ ↦ by
        have hr := r.isLt
        have hlt : (m + 1 - h) + 2 * r.val < 2 * m - 1 := by omega
        have hc : m + 1 - h ≤ (m + 1 - h) + 2 * r.val ∧
            (m + 1 - h) + 2 * r.val < m + h - 1 ∧
            (((m + 1 - h) + 2 * r.val) - (m + 1 - h)) % 2 = 0 := by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, type1Pos_apply, hlt, ↓reduceIte]
        split_ifs
        rfl)
      (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, type1Pos_apply, j.isLt, ↓reduceIte]
          at hj
        have hc : m + 1 - h ≤ j.val ∧ j.val < m + h - 1 ∧ (j.val - (m + 1 - h)) % 2 = 0 := by
          split_ifs at hj with hc
          · exact hc
          · omega
        exact ⟨⟨(j.val - (m + 1 - h)) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  have hN_all : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      type1Pos m h ⟨j.val, by omega⟩ = -1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj; simp only [type1Pos_apply, j.isLt, ↓reduceIte] at hj; split_ifs at hj
  have hP_all : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      type1Pos m h ⟨j.val, by omega⟩ = 1)).card = 2 * m - h := by
    have htot := card_init_three_vals hm hbd
    omega
  refine ⟨hbd, ?_, ?_, ?_⟩
  · rw [type1Pos_last (m := m) (by omega) h]; omega
  · rw [fin_sum_init_add_last (by omega), sum_init_three_vals hm hbd, hP_all, hN_all,
      type1Pos_last (m := m) (by omega) h]
    rw [show ((2 * m - h : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + (h : ℤ) = ((2 * m : ℕ) : ℤ) by omega,
      Int.emod_self]
  · rw [isValidDiffRow_diffRowOfExt_iff hm hbd]
    intro a b hab hb
    rw [sum_interval_three_vals hb hbd]
    have hN : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = -1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; simp only [type1Pos_apply, j.isLt, ↓reduceIte]
      rintro ⟨_, _, hc⟩; split_ifs at hc
    have htot := card_interval_three_vals hab hb hbd
    rw [hN] at htot ⊢
    simp only [Nat.cast_zero, sub_zero]
    set u := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = 1)).card
    set z := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = 0)).card
    have hz_no_adj : 2 * z ≤ (b - a + 1) + 1 := by
      refine card_no_adj_le hab hb fun j _ _ ⟨hz1, hz2⟩ ↦ ?_
      simp only [type1Pos_apply, show j < 2 * m - 1 by omega, show j + 1 < 2 * m - 1 by omega,
        ↓reduceIte] at hz1 hz2
      split_ifs at hz1 with hc1
      · split_ifs at hz2 with hc2
        · omega
        · omega
      · omega
    by_cases hLe : 2 ∣ (b - a + 1)
    · exact interval_mod_ne_zero_of_even_len hm hLe (by omega) (by omega) (by omega)
    · refine interval_mod_ne_zero_of_odd_len_pos hm hLe (by omega) (by omega) ?_
      intro hum
      have hum_nat : u = m := by omega
      have ha_le : a ≤ m + 1 - h := by
        by_contra hgt
        have hdj : Disjoint
            (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = 1))
            (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val ≤ m - h)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
        have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = 1) ∪
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val ≤ m - h) ⊆
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              type1Pos m h ⟨j.val, by omega⟩ = 1) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨_, _, hx1⟩ | hle
          · exact hx1
          · simp only [type1Pos_apply, x.isLt, ↓reduceIte]
            split_ifs with hc
            · omega
            · rfl
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdj, hP_all] at hc
        have hc2 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val ≤ m - h)).card =
            m - h + 1 := by
          simpa using card_filter_Icc_fin (n := 2 * m - 1) (a := 0) (b := m - h) (by omega)
            (by omega)
        omega
      have hb_ge : m + h - 3 ≤ b := by
        by_contra hlt
        have hdj : Disjoint
            (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = 1))
            (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h - 2 ≤ j.val)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
        have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              a ≤ j.val ∧ j.val ≤ b ∧ type1Pos m h ⟨j.val, by omega⟩ = 1) ∪
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h - 2 ≤ j.val) ⊆
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              type1Pos m h ⟨j.val, by omega⟩ = 1) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨_, _, hx1⟩ | hge
          · exact hx1
          · simp only [type1Pos_apply, x.isLt, ↓reduceIte]
            split_ifs with hc
            · omega
            · rfl
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdj, hP_all] at hc
        have hc2 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h - 2 ≤ j.val)).card =
            m - h + 1 := by
          have heq : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h - 2 ≤ j.val) =
              Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                m + h - 2 ≤ j.val ∧ j.val ≤ 2 * m - 2) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
          rw [heq, card_filter_Icc_fin (by omega) (by omega)]; omega
        omega
      have hz_eq : z = h - 1 := by
        dsimp only [z]
        rw [← hZ_all]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hx⟩; exact hx
        · intro hx
          have hc : m + 1 - h ≤ x.val ∧ x.val < m + h - 1 ∧
              (x.val - (m + 1 - h)) % 2 = 0 := by
            simp only [type1Pos_apply, x.isLt, ↓reduceIte] at hx
            split_ifs at hx with hc
            · exact hc
            · omega
          exact ⟨by omega, by omega, hx⟩
      have hlen_eq : b - a + 1 = m + (h - 1) := by omega
      have h2par : 2 ∣ (m + (h - 1)) := by
        split_ifs at hpar with h2m
        · obtain ⟨k, rfl⟩ := h2m; omega
        · omega
      exact hLe (hlen_eq ▸ h2par)

/-- Every Type 1 extended difference row of order `2 * m` (`m ≥ 2`) is valid. -/
theorem isExtDiffRowMiD_of_isType1ExtDiff {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsType1ExtDiff m d) : IsExtDiffRowMiD d := by
  have hpos : ∀ {e : Fin (2 * m) → ℤ}, IsType1PosExtDiff m e → IsExtDiffRowMiD e := by
    intro e he
    rw [isType1PosExtDiff_iff] at he
    rcases he with rfl | ⟨h, hh1, hh2, hpar, rfl⟩
    · exact isExtDiffRowMiD_extDiffNeg_rowA hm
    · exact isExtDiffRowMiD_type1Pos hm hh1 hh2 hpar
  rw [isType1ExtDiff_iff] at hd
  rcases hd with h | h
  · exact hpos h
  · simpa using isExtDiffRowMiD_extDiffNeg (by omega) (hpos h)

private lemma type2Pos_lt_eq_one_iff {m h l : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 2)
    (hl : l ≤ m - 1 - h) (j : Fin (2 * m - 1)) :
    type2Pos m h l ⟨j.val, by omega⟩ = 1 ↔ j.val < l ∨ m + h + l ≤ j.val := by
  have hlh : l + h ≤ m - 1 := by omega
  rw [type2Pos_of_lt j.isLt]
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact iff_of_true rfl (Or.inl h1)
  · exact iff_of_false (by norm_num) (not_or.mpr ⟨by omega, by omega⟩)
  · exact iff_of_false (by norm_num) (not_or.mpr ⟨by omega, by omega⟩)
  · exact iff_of_false (by norm_num) (not_or.mpr ⟨by omega, by omega⟩)
  · exact iff_of_false (by norm_num) (not_or.mpr ⟨by omega, by omega⟩)
  · exact iff_of_false (by norm_num) (not_or.mpr ⟨by omega, by omega⟩)
  · exact iff_of_false (by norm_num) (not_or.mpr ⟨by omega, by omega⟩)
  · exact iff_of_true rfl (Or.inr (by omega))

private lemma type2Pos_lt_eq_zero_iff {m h l : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 2)
    (hl : l ≤ m - 1 - h) (j : Fin (2 * m - 1)) :
    type2Pos m h l ⟨j.val, by omega⟩ = 0 ↔
      j.val = l ∨ j.val = m + h + l - 1 ∨
        (2 * l + 2 ≤ j.val ∧ j.val < 2 * l + 2 * h ∧ j.val % 2 = 0) := by
  have hlh : l + h ≤ m - 1 := by omega
  rw [type2Pos_of_lt j.isLt]
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact iff_of_false (by norm_num) (by rintro (h0 | h0 | ⟨_, _, _⟩) <;> omega)
  · exact iff_of_true rfl (Or.inl h2)
  · exact iff_of_false (by norm_num) (by rintro (h0 | h0 | ⟨_, _, _⟩) <;> omega)
  · exact iff_of_true rfl (Or.inr (Or.inr ⟨by omega, h4, by omega⟩))
  · exact iff_of_false (by norm_num) (by rintro (h0 | h0 | ⟨_, _, _⟩) <;> omega)
  · exact iff_of_false (by norm_num) (by rintro (h0 | h0 | ⟨_, _, _⟩) <;> omega)
  · exact iff_of_true rfl (Or.inr (Or.inl h7))
  · exact iff_of_false (by norm_num) (by rintro (h0 | h0 | ⟨_, _, _⟩) <;> omega)

private lemma type2Pos_lt_eq_neg_one_iff {m h l : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 2)
    (hl : l ≤ m - 1 - h) (j : Fin (2 * m - 1)) :
    type2Pos m h l ⟨j.val, by omega⟩ = -1 ↔
      l < j.val ∧ j.val < m + h + l - 1 ∧
        ¬ (2 * l + 2 ≤ j.val ∧ j.val < 2 * l + 2 * h ∧ j.val % 2 = 0) := by
  have hlh : l + h ≤ m - 1 := by omega
  rw [type2Pos_of_lt j.isLt]
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact iff_of_false (by norm_num) (by rintro ⟨_, _, _⟩; omega)
  · exact iff_of_false (by norm_num) (by rintro ⟨_, _, _⟩; omega)
  · exact iff_of_true rfl ⟨by omega, by omega, by rintro ⟨_, _, _⟩; omega⟩
  · exact iff_of_false (by norm_num) (by rintro ⟨_, _, hn⟩; exact hn ⟨by omega, h4, by omega⟩)
  · exact iff_of_true rfl ⟨by omega, by omega, by rintro ⟨_, _, _⟩; omega⟩
  · exact iff_of_true rfl ⟨by omega, by omega, by rintro ⟨_, _, _⟩; omega⟩
  · exact iff_of_false (by norm_num) (by rintro ⟨_, _, _⟩; omega)
  · exact iff_of_false (by norm_num) (by rintro ⟨_, _, _⟩; omega)

/-- Every valid positive-tail Type 2 constructor `type2Pos m h l` is a maximum-inner-distance
extended difference row. -/
theorem isExtDiffRowMiD_type2Pos {m h l : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h) (hh2 : h ≤ m - 2)
    (hl : l ≤ m - 1 - h) :
    IsExtDiffRowMiD (type2Pos m h l) := by
  have hlh : l + h ≤ m - 1 := by omega
  rw [isExtDiffRowMiD_iff_spec (by omega)]
  have hbd : ∀ j : Fin (2 * m - 1), |type2Pos m h l ⟨j.val, by omega⟩| ≤ 1 := fun j ↦ by
    rw [type2Pos_of_lt j.isLt]
    dsimp only
    split_ifs <;> norm_num
  have hP_flt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        type2Pos m h l ⟨j.val, by omega⟩ = 1) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < l) ∪
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h + l ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      type2Pos_lt_eq_one_iff hm hh1 hh2 hl j]
  have hP_all : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      type2Pos m h l ⟨j.val, by omega⟩ = 1)).card = m - h - 1 := by
    rw [hP_flt]
    have hdj : Disjoint
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < l))
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h + l ≤ j.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    rw [Finset.card_union_of_disjoint hdj]
    have hc1 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < l)).card = l := by
      conv_rhs => rw [← Fintype.card_fin l, ← Finset.card_univ]
      symm
      refine Finset.card_bij
        (fun (k : Fin l) _ ↦ (⟨k.val, by have := k.isLt; omega⟩ : Fin (2 * m - 1)))
        (fun k _ ↦ by simp [k.isLt])
        (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hc2 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h + l ≤ j.val)).card =
        m - h - l - 1 := by
      by_cases hemp : m + h + l ≤ 2 * m - 2
      · have heq : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h + l ≤ j.val) =
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
              m + h + l ≤ j.val ∧ j.val ≤ 2 * m - 2) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := x.isLt; omega
        rw [heq, card_filter_Icc_fin hemp (by omega)]; omega
      · have heq : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ m + h + l ≤ j.val) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x _; have := x.isLt; omega
        rw [heq, Finset.card_empty]; omega
    omega
  have hZ_all : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      type2Pos m h l ⟨j.val, by omega⟩ = 0)).card = h + 1 := by
    let M := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      2 * l + 2 ≤ j.val ∧ j.val < 2 * l + 2 * h ∧ j.val % 2 = 0)
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          type2Pos m h l ⟨j.val, by omega⟩ = 0) =
        insert ⟨l, by omega⟩ (insert ⟨m + h + l - 1, by omega⟩ M) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        M, type2Pos_lt_eq_zero_iff hm hh1 hh2 hl j]
    have hM_card : M.card = h - 1 := by
      rw [← Fintype.card_fin (h - 1), ← Finset.card_univ]
      symm
      refine Finset.card_bij
        (fun (r : Fin (h - 1)) _ ↦ (⟨2 * l + 2 + 2 * r.val, by have := r.isLt; omega⟩ :
          Fin (2 * m - 1)))
        (fun r _ ↦ by
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
          have := r.isLt; omega)
        (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
        (fun j hj ↦ by
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨(j.val - (2 * l + 2)) / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
    have hnot1 : (⟨m + h + l - 1, by omega⟩ : Fin (2 * m - 1)) ∉ M := by
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hnot2 : (⟨l, by omega⟩ : Fin (2 * m - 1)) ∉
        insert (⟨m + h + l - 1, by omega⟩ : Fin (2 * m - 1)) M := by
      simp only [M, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [hflt, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1, hM_card]
    omega
  have hN_all : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      type2Pos m h l ⟨j.val, by omega⟩ = -1)).card = m - 1 := by
    have htot := card_init_three_vals (by omega) hbd
    omega
  refine ⟨hbd, ?_, ?_, ?_⟩
  · simp; omega
  · rw [fin_sum_init_add_last (by omega), sum_init_three_vals (by omega) hbd, hP_all, hN_all,
      type2Pos_last (m := m) (by omega) h l]
    rw [show ((m - h - 1 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) + (h : ℤ) = 0 by omega]; simp
  · rw [isValidDiffRow_diffRowOfExt_iff (by omega) hbd]
    intro a b hab hb
    rw [sum_interval_three_vals hb hbd]
    set P := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = 1)).card
    set N := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = -1)).card
    set Z := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = 0)).card
    have hP_le : P ≤ m - h - 1 := by
      rw [← hP_all]
      exact Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2.2
    have hN_le : N ≤ m - 1 := by
      rw [← hN_all]
      exact Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2.2
    have htot := card_interval_three_vals hab hb hbd
    by_cases hLe : 2 ∣ (b - a + 1)
    · refine interval_mod_ne_zero_of_even_len (by omega) hLe (by omega) (by omega) ?_
      intro hPN_eq
      have hPN : P = N := by omega
      have hZ_even : 2 ∣ Z := by obtain ⟨t, ht⟩ := hLe; omega
      have hZ_no_adj : 2 * Z ≤ (b - a + 1) + 1 := by
        refine card_no_adj_le hab hb fun j _ _ ⟨hz1, hz2⟩ ↦ ?_
        rw [type2Pos_lt_eq_zero_iff hm hh1 hh2 hl ⟨j, by omega⟩] at hz1
        rw [type2Pos_lt_eq_zero_iff hm hh1 hh2 hl ⟨j + 1, by omega⟩] at hz2
        dsimp only at hz1 hz2
        omega
      have hP_pos : 0 < P := by omega
      have hN_pos : 0 < N := by omega
      obtain ⟨jp, hjp⟩ := Finset.card_pos.mp hP_pos
      obtain ⟨jn, hjn⟩ := Finset.card_pos.mp hN_pos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjp hjn
      have hjn_rng : l < jn.val ∧ jn.val < m + h + l - 1 := by
        have h := (type2Pos_lt_eq_neg_one_iff hm hh1 hh2 hl jn).mp hjn.2.2
        exact ⟨h.1, h.2.1⟩
      have hjp_rng : jp.val < l ∨ m + h + l ≤ jp.val :=
        (type2Pos_lt_eq_one_iff hm hh1 hh2 hl jp).mp hjp.2.2
      by_cases hboth : a ≤ l ∧ m + h + l - 1 ≤ b
      · have hN_eq : N = m - 1 := by
          dsimp only [N]
          rw [← hN_all]
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h ↦ h.2.2
          · intro hx
            have hxr := (type2Pos_lt_eq_neg_one_iff hm hh1 hh2 hl x).mp hx
            exact ⟨by omega, by omega, hx⟩
        omega
      · by_cases hlt_b : b < m + h + l - 1
        · have ha_lt_l : a < l := by omega
          have hP_le_l : P ≤ l := by
            have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = 1) ⊆
                Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < l) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have hx1 := (type2Pos_lt_eq_one_iff hm hh1 hh2 hl x).mp hx.2.2
              omega
            have hcard_l : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < l)).card =
                l := by
              conv_rhs => rw [← Fintype.card_fin l, ← Finset.card_univ]
              symm
              refine Finset.card_bij
                (fun (k : Fin l) _ ↦ (⟨k.val, by have := k.isLt; omega⟩ : Fin (2 * m - 1)))
                (fun k _ ↦ by simp [k.isLt])
                (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
                (fun j hj ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            exact (Finset.card_le_card hsub).trans_eq hcard_l
          have hb_lt_2l : b < 2 * l + 1 := by
            by_contra hge
            have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  l + 1 ≤ j.val ∧ j.val ≤ 2 * l + 1) ⊆
                Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = -1) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              refine ⟨by omega, by omega, (type2Pos_lt_eq_neg_one_iff hm hh1 hh2 hl x).mpr ?_⟩
              omega
            have hc := Finset.card_le_card hsub
            rw [card_filter_Icc_fin (by omega) (by omega)] at hc
            omega
          have hZ_eq1 : Z = 1 := by
            have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = 0) =
                {⟨l, by omega⟩} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff, type2Pos_lt_eq_zero_iff hm hh1 hh2 hl x]
              omega
            dsimp only [Z]
            rw [hflt, Finset.card_singleton]
          omega
        · have ha_gt_l : l < a := by omega
          have hb_ge_pos : m + h + l ≤ b := by omega
          have hP_le_r : P ≤ m - h - l - 1 := by
            have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = 1) ⊆
                Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  m + h + l ≤ j.val ∧ j.val ≤ 2 * m - 2) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have hx1 := (type2Pos_lt_eq_one_iff hm hh1 hh2 hl x).mp hx.2.2
              have := x.isLt; omega
            have hc := Finset.card_le_card hsub
            rw [card_filter_Icc_fin (by omega) (by omega)] at hc
            omega
          have ha_gt_neg : 2 * l + 2 * h - 2 < a := by
            by_contra hle
            have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  max (l + 1) (2 * l + 2 * h - 1) ≤ j.val ∧ j.val ≤ m + h + l - 2) ⊆
                Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = -1) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              refine ⟨by omega, by omega, (type2Pos_lt_eq_neg_one_iff hm hh1 hh2 hl x).mpr ?_⟩
              omega
            have hc := Finset.card_le_card hsub
            rw [card_filter_Icc_fin (by omega) (by omega)] at hc
            omega
          have hZ_eq1 : Z = 1 := by
            have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
                  a ≤ j.val ∧ j.val ≤ b ∧ type2Pos m h l ⟨j.val, by omega⟩ = 0) =
                {⟨m + h + l - 1, by omega⟩} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff, type2Pos_lt_eq_zero_iff hm hh1 hh2 hl x]
              omega
            dsimp only [Z]
            rw [hflt, Finset.card_singleton]
          omega
    · exact interval_mod_ne_zero_of_odd_len (by omega) hLe (by omega) (by omega)

/-- Every Type 2 extended difference row of order `2 * m` (`m ≥ 2`) is valid. -/
theorem isExtDiffRowMiD_of_isType2ExtDiff {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsType2ExtDiff m d) : IsExtDiffRowMiD d := by
  have hpos : ∀ {e : Fin (2 * m) → ℤ}, IsType2PosExtDiff m e → IsExtDiffRowMiD e := by
    intro e he
    rw [isType2PosExtDiff_iff] at he
    rcases he with ⟨h, l, hh1, hh2, hl, rfl⟩
    have hm3 : 3 ≤ m := by omega
    exact isExtDiffRowMiD_type2Pos hm3 hh1 hh2 hl
  rw [isType2ExtDiff_iff] at hd
  rcases hd with h | h
  · exact hpos h
  · simpa using isExtDiffRowMiD_extDiffNeg (by omega) (hpos h)

end ForwardValidity

/-! ### Remark: Cyclic `|h| = 1` Rows as Type 1 and Type 2 -/

section CyclicRemark

/-- `type1Pos m 1` equals the constant row `constExtDiff (2 * m) 1`. -/
theorem type1Pos_one_eq_constExtDiff (m : ℕ) :
    type1Pos m 1 = constExtDiff (2 * m) 1 := by
  ext j
  simp only [type1Pos_apply, constExtDiff_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

/-- For `m ≥ 3` and `l ≤ m - 2`, rotating `rowC (2 * m)` by `m + 1 + l` yields `type2Pos m 1 l`. -/
theorem extDiffRotate_rowC_eq_type2Pos {m l : ℕ} (hm : 3 ≤ m) (hl : l ≤ m - 2) :
    extDiffRotate (rowC (2 * m)) (m + 1 + l) = type2Pos m 1 l := by
  ext j
  rw [extDiffRotate_apply, rowC_apply, type2Pos_apply, show (2 * m : ℕ) / 2 = m by omega,
    Nat.mod_eq_of_lt (by omega : m + 1 + l < 2 * m)]
  have hj := j.isLt
  by_cases hlt : j.val < m + 1 + l
  · have hmod : (j.val + 2 * m - (m + 1 + l)) % (2 * m) = j.val + m - 1 - l := by
      rw [show j.val + 2 * m - (m + 1 + l) = j.val + m - 1 - l by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(j.val + 2 * m - (m + 1 + l)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * m)) = ⟨j.val + m - 1 - l, by omega⟩ := Fin.ext hmod
    rw [hidx]
    dsimp only
    split_ifs <;> omega
  · have hmod : (j.val + 2 * m - (m + 1 + l)) % (2 * m) = j.val - (m + 1 + l) := by
      rw [show j.val + 2 * m - (m + 1 + l) = (j.val - (m + 1 + l)) + 2 * m by omega,
        Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(j.val + 2 * m - (m + 1 + l)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * m)) = ⟨j.val - (m + 1 + l), by omega⟩ := Fin.ext hmod
    rw [hidx]
    dsimp only
    split_ifs <;> omega

end CyclicRemark

end Papers.arxiv_2112_13912
