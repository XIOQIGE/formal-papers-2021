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

public import Papers.arxiv_2112_13912.NeighborClassification

import Mathlib.Tactic.Ring

/-!
# Row-Product Rigidity for Type 1 Extended Difference Rows and Row A

Lean 4 formalization of Theorem 3.12 (squares containing Type 1 extended difference rows other
than Row A are row products) and Lemma 3.15 (squares containing Row A are row products) from
Section 3.4 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares*
(`arXiv:2112.13912v1`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `type1Pos_le_sub3_absurd`: rules out `type1Pos m h` (`1 ≤ h ≤ m - 3`) at row `i` (`i + 2 < 2m`)
  of a non-row-product in `MiD (2 * m)`.
- `isRowProduct_of_contains_rowA`: Lemma 3.15, showing any `L ∈ MiD (2 * m)` (`m ≥ 3`) with a row
  whose extended difference row is `rowA (2 * m)` is a row product.
- `isRowProduct_of_contains_type1Pos`: any `L ∈ MiD (2 * m)` (`m ≥ 3`) containing `type1Pos m h` is
  a row product.
- `isRowProduct_of_contains_type1_ne_rowA`: Theorem 3.12, showing any `L ∈ MiD (2 * m)` (`m ≥ 3`)
  having a Type 1 extended difference row distinct from `rowA (2 * m)` is a row product.
- `isRowProduct_of_isType1ExtDiff`: combined rigidity for every `IsType1ExtDiff m` row.

## Source correspondence

- Section 3.4 (`main.tex`, lines 889–920 and 994–1050):
  - Theorem 3.12 (`\label{row prod with type 1}`, lines 889–920):
    `type1Pos_le_sub3_absurd`, `isRowProduct_of_contains_type1Pos`,
    `isRowProduct_of_contains_type1_ne_rowA`, `isRowProduct_of_isType1ExtDiff`.
  - Lemma 3.15 (`\label{row prod with Row A}`, lines 994–1050):
    `isRowProduct_of_contains_rowA`.

## Formalization Notes

None in this module (the `n = 6` neighbor-count repair for Row A from Lemma 3.13(1) is handled
uniformly via `areNeighbors_rowA_iff`).
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Vertical Difference Uniqueness and Center-Zero Helpers -/

section Helpers

private lemma extDiffRev_extDiffNeg {n : ℕ} (d : Fin n → ℤ) :
    extDiffRev (extDiffNeg d) = extDiffNeg (extDiffRev d) := by
  ext j
  by_cases hj : j.val < n - 1
  · rw [extDiffRev_of_lt _ _ hj, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_of_lt _ _ hj]
  · have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, extDiffRev_last hn, extDiffNeg_apply, extDiffNeg_apply, extDiffRev_last hn]

private lemma vertExtDiff_eq_of_witness {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (δ : Fin (2 * m) → ℤ) (hbd : ∀ j, |δ j| ≤ 1)
    (hstep : ∀ j : Fin (2 * m - 1),
      δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ =
        extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨j.val, by omega⟩ -
          extDiffRow (L ⟨i.val, by omega⟩) ⟨j.val, by omega⟩)
    {j₁ j₂ : Fin (2 * m)} (hdiff : |δ j₂ - δ j₁| = 2) :
    vertExtDiff L i = δ := by
  have hconst : ∀ (k : ℕ) (hk : k < 2 * m),
      vertExtDiff L i ⟨k, hk⟩ - δ ⟨k, hk⟩ =
        vertExtDiff L i ⟨0, by omega⟩ - δ ⟨0, by omega⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ t ih =>
      have hv := vertExtDiff_step hm hL i ⟨t, by omega⟩
      have hst := hstep ⟨t, by omega⟩
      dsimp only at hv hst
      have iht := ih (by omega)
      omega
  set c : ℤ := vertExtDiff L i ⟨0, by omega⟩ - δ ⟨0, by omega⟩
  have hshift : ∀ j : Fin (2 * m), vertExtDiff L i j = δ j + c := fun j ↦ by
    have hj := hconst j.val j.isLt; rw [Fin.eta] at hj; omega
  have hc : c = 0 := by
    have hδ1 := abs_le.mp (hbd j₁)
    have hδ2 := abs_le.mp (hbd j₂)
    have hv1 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i j₁)
    have hv2 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i j₂)
    rw [hshift j₁] at hv1; rw [hshift j₂] at hv2
    rcases eq_or_eq_neg_of_abs_eq hdiff with hpos | hneg <;> omega
  ext j; rw [hshift j, hc, add_zero]

private lemma sum_filter_Ico_endpoints {n : ℕ} (f : Fin n → ℤ) {a b : ℕ}
    (hab : a + 2 ≤ b) (hb : b ≤ n)
    (hzero : ∀ j : Fin n, a < j.val → j.val + 1 < b → f j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b), f j) =
      f ⟨a, by omega⟩ + f ⟨b - 1, by omega⟩ := by
  have hflt : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b) =
      insert ⟨a, by omega⟩ (insert ⟨b - 1, by omega⟩
        (Finset.univ.filter (fun j : Fin n ↦ a < j.val ∧ j.val + 1 < b))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot_a : (⟨a, by omega⟩ : Fin n) ∉ insert (⟨b - 1, by omega⟩ : Fin n)
      (Finset.univ.filter (fun j : Fin n ↦ a < j.val ∧ j.val + 1 < b)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  have hnot_b : (⟨b - 1, by omega⟩ : Fin n) ∉
      Finset.univ.filter (fun j : Fin n ↦ a < j.val ∧ j.val + 1 < b) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hmid : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a < j.val ∧ j.val + 1 < b), f j) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hzero x hx.1 hx.2
  rw [hflt, Finset.sum_insert hnot_a, Finset.sum_insert hnot_b, hmid, add_zero]

private lemma vertExtDiff_mid_zero_of_agree_interior {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {d₁ d₂ : Fin (2 * m) → ℤ} {j₁ j₂ j₀ : Fin (2 * m)} (hle : j₁.val + 2 ≤ j₂.val)
    (hj₀1 : j₁.val < j₀.val) (hj₀2 : j₀.val < j₂.val)
    (hj1 : |d₂ j₁ - d₁ j₁| = 1) (hj2 : |d₂ ⟨j₂.val - 1, by omega⟩ - d₁ ⟨j₂.val - 1, by omega⟩| = 1)
    (hsgn : d₂ j₁ - d₁ j₁ = d₂ ⟨j₂.val - 1, by omega⟩ - d₁ ⟨j₂.val - 1, by omega⟩)
    (hmid : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val → d₁ j = d₂ j)
    (hc : (extDiffRow (L ⟨i.val, by omega⟩) = d₁ ∧ extDiffRow (L ⟨i.val + 1, by omega⟩) = d₂) ∨
      (extDiffRow (L ⟨i.val, by omega⟩) = d₂ ∧ extDiffRow (L ⟨i.val + 1, by omega⟩) = d₁)) :
    vertExtDiff L i j₀ = 0 := by
  let f : Fin (2 * m) → ℤ :=
    fun j ↦ extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j
  have hmid' : ∀ j : Fin (2 * m), j₁.val < j.val → j.val + 1 < j₂.val →
      extDiffRow (L ⟨i.val, by omega⟩) j = extDiffRow (L ⟨i.val + 1, by omega⟩) j := by
    intro j h1 h2
    rcases hc with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
    · rw [h0, h1']; exact hmid j h1 h2
    · rw [h0, h1']; exact (hmid j h1 h2).symm
  have hsum_end : |f j₁| = 1 ∧ |f ⟨j₂.val - 1, by omega⟩| = 1 ∧
      f j₁ = f ⟨j₂.val - 1, by omega⟩ := by
    rcases hc with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
    · exact ⟨by simpa [f, h0, h1'] using hj1, by simpa [f, h0, h1'] using hj2,
        by simp [f, h0, h1', hsgn]⟩
    · exact ⟨by simpa [f, h0, h1', abs_sub_comm] using hj1,
        by simpa [f, h0, h1', abs_sub_comm] using hj2, by simp [f, h0, h1']; omega⟩
  have hsum : |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      f j)| = 2 := by
    rw [sum_filter_Ico_endpoints f hle j₂.isLt.le fun j h1 h2 ↦ by
      dsimp only [f]; rw [hmid' j h1 h2, sub_self]]
    have heq : f ⟨j₁.val, by omega⟩ = f j₁ := congrArg f (Fin.eta j₁ j₁.isLt)
    have hff : f ⟨j₁.val, by omega⟩ + f ⟨j₂.val - 1, by omega⟩ = 2 * f j₁ := by
      rw [heq, ← hsum_end.2.2]; ring
    rw [hff]
    rcases eq_or_eq_neg_of_abs_eq hsum_end.1 with h | h <;> · rw [h]; norm_num
  obtain ⟨_, _, _, _, _, hvmid⟩ :=
    unequal_neighbors_vertExt hm hL i (by omega : j₁.val < j₂.val) hsum hmid'
  exact hvmid j₀ hj₀1 hj₀2

private lemma type1Pos_add_two_agree_mid {m h : ℕ} (hm : 3 ≤ m) (hh1 : 1 ≤ h)
    (hh2 : h + 2 ≤ m - 1) {j : Fin (2 * m)} (hlo : m - 1 - h < j.val)
    (hhi : j.val + 1 < m + h) :
    type1Pos m h j = type1Pos m (h + 2) j := by
  have hj_lt : j.val < 2 * m - 1 := by omega
  rw [type1Pos_of_lt hj_lt, type1Pos_of_lt hj_lt]
  by_cases hj0 : j.val = m - h
  · have hmod : (j.val - (m + 1 - (h + 2))) % 2 ≠ 0 := by
      rw [hj0, show m + 1 - (h + 2) = m - 1 - h by omega, show m - h - (m - 1 - h) = 1 by omega]
      decide
    split_ifs <;> omega
  · have hmod : (j.val - (m + 1 - (h + 2))) % 2 = (j.val - (m + 1 - h)) % 2 := by
      rw [show j.val - (m + 1 - (h + 2)) = (j.val - (m + 1 - h)) + 2 by omega, Nat.add_mod_right]
    split_ifs <;> omega

private lemma vertExtDiff_center_zero_of_type1Pos_add_two {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h + 2 ≤ m - 1)
    (hc : (extDiffRow (L ⟨i.val, by omega⟩) = type1Pos m h ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = type1Pos m (h + 2)) ∨
      (extDiffRow (L ⟨i.val, by omega⟩) = type1Pos m (h + 2) ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = type1Pos m h)) :
    vertExtDiff L i ⟨m, by omega⟩ = 0 := by
  let j₁ : Fin (2 * m) := ⟨m - 1 - h, by omega⟩
  let j₂ : Fin (2 * m) := ⟨m + h, by omega⟩
  have hj1_h : type1Pos m h j₁ = 1 := by
    rw [type1Pos_of_lt (by dsimp [j₁]; omega)]; simp only [j₁]; split_ifs <;> omega
  have hj1_h2 : type1Pos m (h + 2) j₁ = 0 := by
    rw [type1Pos_of_lt (by dsimp [j₁]; omega)]; simp only [j₁]
    have hm0 : (m - 1 - h - (m + 1 - (h + 2))) % 2 = 0 := by
      rw [show m + 1 - (h + 2) = m - 1 - h by omega, Nat.sub_self]
    split_ifs <;> omega
  have hj2_h : type1Pos m h ⟨j₂.val - 1, by omega⟩ = 1 := by
    rw [type1Pos_of_lt (by dsimp [j₂]; omega)]; simp only [j₂]; split_ifs <;> omega
  have hj2_h2 : type1Pos m (h + 2) ⟨j₂.val - 1, by omega⟩ = 0 := by
    rw [type1Pos_of_lt (by dsimp [j₂]; omega)]; simp only [j₂]
    have hm0 : (m + h - 1 - (m + 1 - (h + 2))) % 2 = 0 := by
      rw [show m + 1 - (h + 2) = m - 1 - h by omega,
        show m + h - 1 - (m - 1 - h) = 2 * h by omega]; omega
    split_ifs <;> omega
  refine vertExtDiff_mid_zero_of_agree_interior hm hL i (j₁ := j₁) (j₂ := j₂)
    (j₀ := ⟨m, by omega⟩) (by dsimp [j₁, j₂]; omega) (by dsimp [j₁]; omega)
    (by dsimp [j₂]; omega) (by rw [hj1_h, hj1_h2]; norm_num) (by rw [hj2_h, hj2_h2]; norm_num)
    (by rw [hj1_h, hj1_h2, hj2_h, hj2_h2]) (fun _ ↦ type1Pos_add_two_agree_mid hm hh1 hh2) hc

private lemma type1Pos_max_rowA_agree_mid {m : ℕ} (hm : 3 ≤ m) {j : Fin (2 * m)}
    (hlo : 0 < j.val) (hhi : j.val + 1 < 2 * m - 1) :
    type1Pos m (m - 1) j = rowA (2 * m) j := by
  have hj_lt : j.val < 2 * m - 1 := by omega
  rw [type1Pos_of_lt hj_lt, rowA_apply]
  simp only [hj_lt, ↓reduceIte]
  by_cases hj1 : j.val = 1
  · rw [hj1]; simp only [show ¬ (m + 1 - (m - 1) ≤ 1) by omega, false_and, ↓reduceIte]; rfl
  · have hmod : (j.val - (m + 1 - (m - 1))) % 2 = 0 ↔ j.val % 2 = 0 := by
      rw [show m + 1 - (m - 1) = 2 by omega]; omega
    split_ifs <;> omega

private lemma vertExtDiff_center_zero_of_type1Pos_rowA {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (hc : (extDiffRow (L ⟨i.val, by omega⟩) = type1Pos m (m - 1) ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = rowA (2 * m)) ∨
      (extDiffRow (L ⟨i.val, by omega⟩) = rowA (2 * m) ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = type1Pos m (m - 1))) :
    vertExtDiff L i ⟨m, by omega⟩ = 0 := by
  let j₁ : Fin (2 * m) := ⟨0, by omega⟩
  let j₂ : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have h1_0 : type1Pos m (m - 1) j₁ = 1 := by
    rw [type1Pos_of_lt (by dsimp [j₁]; omega)]; simp only [j₁]; split_ifs <;> omega
  have hA_0 : rowA (2 * m) j₁ = 0 := by simp [rowA_apply, j₁, show 0 < 2 * m - 1 by omega]
  have h1_e : type1Pos m (m - 1) ⟨j₂.val - 1, by omega⟩ = 1 := by
    rw [type1Pos_of_lt (by dsimp [j₂]; omega)]; simp only [j₂]; split_ifs <;> omega
  have hA_e : rowA (2 * m) ⟨j₂.val - 1, by omega⟩ = 0 := by
    simp [rowA_apply, j₂, show 2 * m - 1 - 1 < 2 * m - 1 by omega,
      show (2 * m - 1 - 1) % 2 = 0 by omega]
  refine vertExtDiff_mid_zero_of_agree_interior hm hL i (j₁ := j₁) (j₂ := j₂)
    (j₀ := ⟨m, by omega⟩) (by dsimp [j₁, j₂]; omega) (by dsimp [j₁]; omega)
    (by dsimp [j₂]; omega) (by rw [h1_0, hA_0]; norm_num) (by rw [h1_e, hA_e]; norm_num)
    (by rw [h1_0, hA_0, h1_e, hA_e]) (fun _ hlo hhi ↦ type1Pos_max_rowA_agree_mid hm hlo hhi) hc

private lemma type1Pos_succ_case {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    (i : Fin (2 * m - 1)) {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ m - 1)
    (hpar : h % 2 = if 2 ∣ m then 1 else 0)
    (hrow : extDiffRow (L ⟨i.val, by omega⟩) = type1Pos m h) :
    (h = m - 1 ∧ extDiffRow (L ⟨i.val + 1, by omega⟩) = rowA (2 * m) ∧
        vertExtDiff L i ⟨m, by omega⟩ = 0) ∨
      (∃ h₁ : ℕ, 1 ≤ h₁ ∧ h₁ ≤ m - 1 ∧ h₁ % 2 = (if 2 ∣ m then 1 else 0) ∧
        extDiffRow (L ⟨i.val + 1, by omega⟩) = type1Pos m h₁ ∧
        vertExtDiff L i ⟨m, by omega⟩ = 0) := by
  have hadj : AreNeighbors (type1Pos m h) (extDiffRow (L ⟨i.val + 1, by omega⟩)) := by
    simpa [hrow] using areNeighbors_row_succ (by omega) hL i
  have hne : type1Pos m h ≠ extDiffRow (L ⟨i.val + 1, by omega⟩) := fun heq ↦
    hnrp ((isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL).mpr ⟨i, by rwa [hrow]⟩)
  rcases (areNeighbors_type1Pos_iff hm hh1 hh2 hpar _).mp hadj with
    ⟨h₁, hh₁1, hh₁2, hpar₁, hstep, hd₁⟩ | ⟨hm1, hd₁⟩
  · have hne1 : h₁ ≠ h := fun heq ↦ hne (by rw [hd₁, heq])
    refine Or.inr ⟨h₁, hh₁1, hh₁2, hpar₁, hd₁, ?_⟩
    rcases hstep with heq | hsub | hadd
    · exact False.elim (hne1 heq)
    · exact vertExtDiff_center_zero_of_type1Pos_add_two hm hL i hh₁1 (by omega)
        (Or.inr ⟨by rw [hrow, hsub], hd₁⟩)
    · exact vertExtDiff_center_zero_of_type1Pos_add_two hm hL i hh1 (by omega)
        (Or.inl ⟨hrow, by rw [hd₁, hadd]⟩)
  · refine Or.inl ⟨hm1, hd₁, vertExtDiff_center_zero_of_type1Pos_rowA hm hL i
      (Or.inl ⟨by simpa [hm1] using hrow, hd₁⟩)⟩

end Helpers

/-! ### Exclusion of Non-Row-Products with Small-Tail Type 1 Rows -/

section SmallTailType1

/-- In a non-row-product `L ∈ MiD (2 * m)` (`m ≥ 3`), no row `i` with `i + 2 < 2 * m` can have
extended difference row `type1Pos m h` with `1 ≤ h ≤ m - 3`. -/
theorem type1Pos_le_sub3_absurd {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ m - 3) (hpar : h % 2 = if 2 ∣ m then 1 else 0)
    {i : Fin (2 * m)} (hi : i.val + 2 < 2 * m)
    (hrow : extDiffRow (L i) = type1Pos m h) : False := by
  let i₀ : Fin (2 * m - 1) := ⟨i.val, by omega⟩
  let i₁ : Fin (2 * m - 1) := ⟨i.val + 1, by omega⟩
  have hrow0 : extDiffRow (L ⟨i₀.val, by omega⟩) = type1Pos m h := by
    simpa [i₀, Fin.eta] using hrow
  rcases type1Pos_succ_case hm hL hnrp i₀ hh1 (by omega) hpar hrow0 with
    ⟨hm1, _⟩ | ⟨h₁, hh₁1, hh₁2, hpar₁, hd₁, hv0⟩
  · omega
  · have hv1 : vertExtDiff L i₁ ⟨m, by omega⟩ = 0 := by
      rcases type1Pos_succ_case hm hL hnrp i₁ hh₁1 hh₁2 hpar₁ hd₁ with
        ⟨_, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ <;> exact hv
    have hnz := vertExtDiff_add_succ_ne_zero (by omega) hL hi ⟨m, by omega⟩
    exact hnz (by change vertExtDiff L i₀ ⟨m, by omega⟩ + vertExtDiff L i₁ ⟨m, by omega⟩ = 0; omega)

end SmallTailType1

/-! ### Lemma 3.15: Squares Containing Row A -/

section Lemma3_15

private lemma adj_extDiffRow_ne_next {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (hi2 : i.val + 2 < 2 * m)
    (hne : extDiffRow (L ⟨i.val, by omega⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩)) :
    extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val, by omega⟩) ∧
      extDiffRow (L ⟨i.val + 2, hi2⟩) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩) := by
  have hadj := areNeighbors_row_succ (by omega) hL i
  obtain ⟨j₁, j₂, hlt, hsum, hmid⟩ := exists_minimal_determined_of_areNeighbors_ne hm hadj hne
  exact unequal_neighbors_ne_next hm hL i hlt hsum hmid hi2

private lemma rowA_type2_m2_0_vertExtDiff {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (h0 : extDiffRow (L ⟨i.val, by omega⟩) = rowA (2 * m))
    (h1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffNeg (type2Pos m (m - 2) 0)) :
    ∀ j : Fin (2 * m), j.val ≤ 2 * m - 4 → vertExtDiff L i j = 0 := by
  let δ : Fin (2 * m) → ℤ := fun j ↦
    if j.val ≤ 2 * m - 4 then 0 else if j.val = 2 * m - 3 then 1
    else if j.val = 2 * m - 2 then 0 else -1
  have hveq : vertExtDiff L i = δ := by
    refine vertExtDiff_eq_of_witness hm hL i δ
      (fun j ↦ by dsimp [δ]; split_ifs <;> norm_num) (fun j ↦ ?_)
      (j₁ := ⟨2 * m - 3, by omega⟩) (j₂ := ⟨2 * m - 1, by omega⟩)
      (by dsimp [δ]; simp only [show ¬ (2 * m - 3 ≤ 2 * m - 4) by omega,
        show ¬ (2 * m - 1 ≤ 2 * m - 4) by omega, show 2 * m - 1 ≠ 2 * m - 3 by omega,
        show 2 * m - 1 ≠ 2 * m - 2 by omega, ↓reduceIte]; norm_num)
    rcases j with ⟨k, hk⟩
    have hk_lt : k < 2 * m := by omega
    rw [h0, h1]
    change δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
      extDiffNeg (type2Pos m (m - 2) 0) ⟨k, hk_lt⟩ - rowA (2 * m) ⟨k, hk_lt⟩
    have hδ : δ ⟨k + 1, by omega⟩ - δ ⟨k, hk_lt⟩ =
        if k = 2 * m - 4 then 1 else if k = 2 * m - 3 then -1
        else if k = 2 * m - 2 then -1 else 0 := by
      dsimp [δ]; split_ifs <;> omega
    rw [hδ, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega), rowA_apply]
    simp only [hk, ↓reduceIte, show 2 * 0 + 2 * (m - 2) = 2 * m - 4 by omega,
      show m + (m - 2) + 0 - 1 = 2 * m - 3 by omega]
    by_cases hlt : k < 2 * m - 4
    · split_ifs <;> omega
    · have hmod : (2 * m - 4) % 2 = 0 ∧ (2 * m - 3) % 2 ≠ 0 ∧ (2 * m - 2) % 2 = 0 := by omega
      rcases (by omega : k = 2 * m - 4 ∨ k = 2 * m - 3 ∨ k = 2 * m - 2) with rfl | rfl | rfl <;>
        · split_ifs <;> omega
  intro j hj; rw [hveq]; simp [δ, hj]

private lemma rowA_type2_m2_0_absurd {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    {i : Fin (2 * m)} (hi2 : i.val + 2 < 2 * m)
    (h0 : extDiffRow (L i) = rowA (2 * m))
    (h1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffNeg (type2Pos m (m - 2) 0)) :
    False := by
  let i₀ : Fin (2 * m - 1) := ⟨i.val, by omega⟩
  let i₁ : Fin (2 * m - 1) := ⟨i.val + 1, by omega⟩
  have h0' : extDiffRow (L ⟨i₀.val, by omega⟩) = rowA (2 * m) := by simpa [i₀, Fin.eta] using h0
  have hne01 : extDiffRow (L ⟨i₀.val, by omega⟩) ≠ extDiffRow (L ⟨i₀.val + 1, by omega⟩) :=
    fun heq ↦ hnrp ((isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL).mpr ⟨i₀, heq⟩)
  obtain ⟨hd2_ne0, hd2_ne1⟩ := adj_extDiffRow_ne_next hm hL i₀ hi2 hne01
  rw [h0'] at hd2_ne0
  rw [show (⟨i₀.val + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ from rfl, h1] at hd2_ne1
  rw [show (⟨i₀.val + 2, hi2⟩ : Fin (2 * m)) = ⟨i.val + 2, hi2⟩ from rfl] at hd2_ne0 hd2_ne1
  have hv0 := rowA_type2_m2_0_vertExtDiff hm hL i₀ h0' h1
  have hadj12 : AreNeighbors (extDiffNeg (type2Pos m (m - 2) 0))
      (extDiffRow (L ⟨i.val + 2, hi2⟩)) := by
    simpa [i₁, h1] using areNeighbors_row_succ (by omega) hL i₁
  have hprefix_eq : ∀ k : ℕ, (hk : k < 2 * m - 4) →
      extDiffRow (L ⟨i.val + 2, hi2⟩) ⟨k, by omega⟩ =
        extDiffNeg (type2Pos m (m - 2) 0) ⟨k, by omega⟩ := by
    have hv1_nz : ∀ t : ℕ, (ht : t ≤ 2 * m - 4) → vertExtDiff L i₁ ⟨t, by omega⟩ ≠ 0 := by
      intro t ht hz
      have hnz := vertExtDiff_add_succ_ne_zero (by omega) hL hi2 ⟨t, by omega⟩
      have hv0t := hv0 ⟨t, by omega⟩ (by dsimp; omega)
      exact hnz (by change vertExtDiff L i₀ ⟨t, by omega⟩ + vertExtDiff L i₁ ⟨t, by omega⟩ = 0
                    omega)
    intro k hk
    have hv1_0 := hv1_nz k (by omega)
    have hv1_1 := hv1_nz (k + 1) (by omega)
    have hb0 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨k, by omega⟩)
    have hb1 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨k + 1, by omega⟩)
    have hstep := vertExtDiff_step hm hL i₁ ⟨k, by omega⟩
    have hnab := abs_le.mp (neighbors_abs_sub_le_one hm hadj12 ⟨k, by omega⟩)
    have hi1_0 : (⟨i₁.val, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ := rfl
    have hi1_1 : (⟨i₁.val + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 2, hi2⟩ := rfl
    rw [hi1_0, hi1_1, h1] at hstep
    dsimp only at hstep hnab
    omega
  have hd2_0 : extDiffRow (L ⟨i.val + 2, hi2⟩) ⟨0, by omega⟩ = 0 := by
    rw [hprefix_eq 0 (by omega), extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]; simp
  have hd2_1 : extDiffRow (L ⟨i.val + 2, hi2⟩) ⟨1, by omega⟩ = 1 := by
    rw [hprefix_eq 1 (by omega), extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
    simp only [show ¬(1 < 0) by omega, show (1 : ℕ) ≠ 0 by omega, show 1 < 2 * 0 + 2 by omega,
      ↓reduceIte]; norm_num
  rcases (isExtDiffRowMiD_classification (by omega) _).mp hadj12.isExtDiffRowMiD_right with
    hrC | hrCn | ht1 | ht2
  · rw [hrC, rowC_apply, show (2 * m : ℕ) / 2 = m by omega] at hd2_0
    simp only [show 0 < m - 1 by omega, ↓reduceIte] at hd2_0; omega
  · rw [hrCn, extDiffNeg_apply, rowC_apply, show (2 * m : ℕ) / 2 = m by omega] at hd2_0
    simp only [show 0 < m - 1 by omega, ↓reduceIte] at hd2_0; omega
  · rw [isType1ExtDiff_iff] at ht1
    rcases ht1 with hpos | hneg
    · rw [isType1PosExtDiff_iff] at hpos
      rcases hpos with hrAn | ⟨h', hh1', hh2', _, ht1p⟩
      · rw [hrAn, extDiffNeg_apply, rowA_apply] at hd2_1
        simp only [show 1 < 2 * m - 1 by omega, ↓reduceIte] at hd2_1; omega
      · rw [ht1p, type1Pos_of_lt (by dsimp; omega)] at hd2_0
        simp only [show ¬ (m + 1 - h' ≤ 0) by omega, false_and, ↓reduceIte] at hd2_0; omega
    · rw [isType1PosExtDiff_iff] at hneg
      rcases hneg with hrA | ⟨h', hh1', hh2', _, ht1n⟩
      · exact hd2_ne0 (by simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg hrA)
      · have h0neg := congrFun ht1n ⟨0, by omega⟩
        rw [extDiffNeg_apply, hd2_0, type1Pos_of_lt (by dsimp; omega)] at h0neg
        simp only [show ¬ (m + 1 - h' ≤ 0) by omega, false_and, ↓reduceIte] at h0neg; omega
  · rw [isType2ExtDiff_iff, isType2PosExtDiff_iff, isType2PosExtDiff_iff] at ht2
    rcases ht2 with ⟨h', l', hh1', hh2', hl', ht2p⟩ | ⟨h', l', hh1', hh2', hl', ht2n⟩
    · rw [ht2p] at hadj12
      exact not_areNeighbors_type2Pos_neg hm hh1' hh2' hl' (by omega) le_rfl (by omega)
        (areNeighbors_symm hadj12)
    · have hd2_eq : extDiffRow (L ⟨i.val + 2, hi2⟩) = extDiffNeg (type2Pos m h' l') := by
        simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg ht2n
      have hl0 : l' = 0 := by
        by_contra hlne; have h0_eq := hd2_0
        rw [hd2_eq, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)] at h0_eq
        simp only [show 0 < l' by omega, ↓reduceIte] at h0_eq; omega
      subst hl0
      by_cases hh_eq : h' = m - 2
      · subst hh_eq; exact hd2_ne1 hd2_eq
      · have hh_lt : h' < m - 2 := by omega
        have h2h_eq := hprefix_eq (2 * h') (by omega)
        have h_lhs : extDiffRow (L ⟨i.val + 2, hi2⟩) ⟨2 * h', by omega⟩ = 1 := by
          rw [hd2_eq, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
          dsimp only; split_ifs <;> omega
        have h_rhs : extDiffNeg (type2Pos m (m - 2) 0) ⟨2 * h', by omega⟩ = 0 := by
          rw [extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
          simp only [show ¬ (2 * h' < 0) by omega, show 2 * h' ≠ 0 by omega,
            show ¬ (2 * h' < 2 * 0 + 2) by omega, show 2 * h' < 2 * 0 + 2 * (m - 2) by omega,
            show (2 * h') % 2 = 0 by omega, ↓reduceIte, neg_zero]
        omega

private lemma rowA_type2_m3_1_vertExtDiff {m : ℕ} (hm : 4 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1))
    (h0 : extDiffRow (L ⟨i.val, by omega⟩) = rowA (2 * m))
    (h1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffNeg (type2Pos m (m - 3) 1)) :
    vertExtDiff L i ⟨2, by omega⟩ = -1 ∧
      vertExtDiff L i ⟨2 * m - 3, by omega⟩ = 1 ∧
      ∀ j : Fin (2 * m), 3 ≤ j.val → j.val ≤ 2 * m - 4 → vertExtDiff L i j = 0 := by
  let δ₁ : Fin (2 * m) → ℤ := fun j ↦
    if j.val = 0 then 1 else if j.val = 1 then 0 else if j.val = 2 then -1 else 0
  let δ₂ : Fin (2 * m) → ℤ := fun j ↦
    if j.val ≤ 2 * m - 4 then 0 else if j.val = 2 * m - 3 then 1
    else if j.val = 2 * m - 2 then 0 else -1
  let δ : Fin (2 * m) → ℤ := fun j ↦ δ₁ j + δ₂ j
  have hveq : vertExtDiff L i = δ := by
    refine vertExtDiff_eq_of_witness (by omega) hL i δ
      (fun j ↦ by dsimp [δ, δ₁, δ₂]; split_ifs <;> (simp only [abs_le]; omega)) (fun j ↦ ?_)
      (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2, by omega⟩)
      (by simp only [δ, δ₁, δ₂, show (0 : ℕ) ≤ 2 * m - 4 by omega,
        show (2 : ℕ) ≤ 2 * m - 4 by omega, ↓reduceIte]; norm_num)
    rcases j with ⟨k, hk⟩
    have hk_lt : k < 2 * m := by omega
    rw [h0, h1]
    change (δ₁ ⟨k + 1, by omega⟩ + δ₂ ⟨k + 1, by omega⟩) - (δ₁ ⟨k, hk_lt⟩ + δ₂ ⟨k, hk_lt⟩) =
      extDiffNeg (type2Pos m (m - 3) 1) ⟨k, hk_lt⟩ - rowA (2 * m) ⟨k, hk_lt⟩
    by_cases hlo : k < 3
    · have hδ2k : δ₂ ⟨k + 1, by omega⟩ = 0 ∧ δ₂ ⟨k, hk_lt⟩ = 0 := by
        simp [δ₂, show k + 1 ≤ 2 * m - 4 by omega, show k ≤ 2 * m - 4 by omega]
      rw [hδ2k.1, hδ2k.2, add_zero, add_zero]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        · rw [extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega), rowA_apply]
          dsimp only [δ₁]; simp only [hk, ↓reduceIte]; norm_num
    · have hδ1k : δ₁ ⟨k + 1, by omega⟩ = 0 ∧ δ₁ ⟨k, hk_lt⟩ = 0 := by
        simp [δ₁, show k + 1 ≠ 2 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega,
          show k ≠ 2 by omega]
      rw [hδ1k.1, hδ1k.2, zero_add, zero_add]
      have hδ2 : δ₂ ⟨k + 1, by omega⟩ - δ₂ ⟨k, hk_lt⟩ =
          if k = 2 * m - 4 then 1 else if k = 2 * m - 3 then -1
          else if k = 2 * m - 2 then -1 else 0 := by
        dsimp [δ₂]; split_ifs <;> omega
      rw [hδ2, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega), rowA_apply]
      dsimp only
      simp only [hk, ↓reduceIte, show ¬(k < 1) by omega, show k ≠ 1 by omega,
        show 2 * 1 + 2 * (m - 3) = 2 * m - 4 by omega,
        show m + (m - 3) + 1 - 1 = 2 * m - 3 by omega]
      by_cases hk3 : k = 3
      · subst hk3
        simp only [show (3 : ℕ) < 2 * 1 + 2 by omega, show (3 : ℕ) ≠ 2 * m - 4 by omega,
          show (3 : ℕ) ≠ 2 * m - 3 by omega, show (3 : ℕ) ≠ 2 * m - 2 by omega, ↓reduceIte]
        norm_num
      · simp only [show ¬(k < 2 * 1 + 2) by omega, ↓reduceIte]
        by_cases hmid : k < 2 * m - 4
        · simp only [hmid, show k ≠ 2 * m - 4 by omega, show k ≠ 2 * m - 3 by omega,
            show k ≠ 2 * m - 2 by omega, ↓reduceIte]; split_ifs <;> omega
        · rcases (by omega : k = 2 * m - 4 ∨ k = 2 * m - 3 ∨ k = 2 * m - 2) with rfl | rfl | rfl
          · simp only [show ¬(2 * m - 4 < 2 * m - 4) by omega,
              show 2 * m - 4 < 2 * m - 3 by omega, show (2 * m - 4) % 2 = 0 by omega, ↓reduceIte]
            norm_num
          · simp only [show ¬(2 * m - 3 < 2 * m - 4) by omega,
              show ¬(2 * m - 3 < 2 * m - 3) by omega, show 2 * m - 3 ≠ 2 * m - 4 by omega,
              show (2 * m - 3) % 2 ≠ 0 by omega, ↓reduceIte]; norm_num
          · simp only [show ¬(2 * m - 2 < 2 * m - 4) by omega,
              show ¬(2 * m - 2 < 2 * m - 3) by omega, show 2 * m - 2 ≠ 2 * m - 4 by omega,
              show 2 * m - 2 ≠ 2 * m - 3 by omega, show (2 * m - 2) % 2 = 0 by omega, ↓reduceIte]
            norm_num
  rw [hveq]
  refine ⟨?_, ?_, fun j hj1 hj2 ↦ ?_⟩
  · simp [δ, δ₁, δ₂, show (2 : ℕ) ≤ 2 * m - 4 by omega]
  · simp [δ, δ₁, δ₂, show 2 * m - 3 ≠ 0 by omega, show 2 * m - 3 ≠ 1 by omega,
      show 2 * m - 3 ≠ 2 by omega, show ¬ (2 * m - 3 ≤ 2 * m - 4) by omega]
  · simp [δ, δ₁, δ₂, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, show j.val ≠ 2 by omega, hj2]

private lemma rowA_type2_m3_1_absurd {m : ℕ} (hm : 4 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m))
    {i : Fin (2 * m)} (hi2 : i.val + 2 < 2 * m)
    (h0 : extDiffRow (L i) = rowA (2 * m))
    (h1 : extDiffRow (L ⟨i.val + 1, by omega⟩) = extDiffNeg (type2Pos m (m - 3) 1)) :
    False := by
  let i₀ : Fin (2 * m - 1) := ⟨i.val, by omega⟩
  let i₁ : Fin (2 * m - 1) := ⟨i.val + 1, by omega⟩
  have h0' : extDiffRow (L ⟨i₀.val, by omega⟩) = rowA (2 * m) := by simpa [i₀, Fin.eta] using h0
  obtain ⟨hv_2, hv_2m3, hv_mid⟩ := rowA_type2_m3_1_vertExtDiff hm hL i₀ h0' h1
  have hadj12 : AreNeighbors (extDiffRow (L ⟨i.val + 1, by omega⟩))
      (extDiffRow (L ⟨i.val + 2, hi2⟩)) :=
    areNeighbors_row_succ (by omega) hL i₁
  have hv1_nz : ∀ k : ℕ, 3 ≤ k → (hk : k ≤ 2 * m - 4) →
      vertExtDiff L i₁ ⟨k, by omega⟩ ≠ 0 := by
    intro k hk1 hk2 hz
    have hnz := vertExtDiff_add_succ_ne_zero (by omega) hL hi2 ⟨k, by omega⟩
    have hv0 := hv_mid ⟨k, by omega⟩ hk1 hk2
    exact hnz (by change vertExtDiff L i₀ ⟨k, by omega⟩ + vertExtDiff L i₁ ⟨k, by omega⟩ = 0; omega)
  have hv1_const : ∀ k : ℕ, 3 ≤ k → (hk : k ≤ 2 * m - 4) →
      vertExtDiff L i₁ ⟨k, by omega⟩ = vertExtDiff L i₁ ⟨3, by omega⟩ := by
    intro k hk1 hk2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
    induction t with
    | zero => rfl
    | succ s ih =>
      have ihs := ih (by omega) (by omega)
      have hb0 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨3 + s, by omega⟩)
      have hb1 := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨3 + (s + 1), by omega⟩)
      have hnz0 := hv1_nz (3 + s) (by omega) (by omega)
      have hnz1 := hv1_nz (3 + (s + 1)) (by omega) hk2
      have hstep := vertExtDiff_step (by omega) hL i₁ ⟨3 + s, by omega⟩
      have hnab := abs_le.mp (neighbors_abs_sub_le_one (by omega) hadj12 ⟨3 + s, by omega⟩)
      have hi1_0 : (⟨i₁.val, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ := rfl
      have hi1_1 : (⟨i₁.val + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 2, hi2⟩ := rfl
      have heq_idx : (⟨(⟨3 + s, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
          ⟨3 + (s + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi1_0, hi1_1, heq_idx] at hstep
      dsimp only at hstep hnab; omega
  have hd1_2 : extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨2, by omega⟩ = 1 := by
    rw [h1, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]; norm_num
  have hd1_2m4 : extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨2 * m - 4, by omega⟩ = 1 := by
    rw [h1, extDiffNeg_apply, type2Pos_of_lt (by dsimp; omega)]
    simp only [show ¬(2 * m - 4 < 1) by omega, show 2 * m - 4 ≠ 1 by omega,
      show ¬(2 * m - 4 < 2 * 1 + 2) by omega, show ¬(2 * m - 4 < 2 * 1 + 2 * (m - 3)) by omega,
      show 2 * m - 4 < m + (m - 3) + 1 - 1 by omega, ↓reduceIte]; norm_num
  have hs_bnd := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨3, by omega⟩)
  have hs_nz := hv1_nz 3 le_rfl (by omega)
  have hi1_0 : (⟨i₁.val, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ := rfl
  have hi1_1 : (⟨i₁.val + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 2, hi2⟩ := rfl
  rcases (by omega : vertExtDiff L i₁ ⟨3, by omega⟩ = 1 ∨
      vertExtDiff L i₁ ⟨3, by omega⟩ = -1) with hs1 | hs_1
  · have hb := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨2, by omega⟩)
    have hnz : vertExtDiff L i₀ ⟨2, by omega⟩ + vertExtDiff L i₁ ⟨2, by omega⟩ ≠ 0 :=
      vertExtDiff_add_succ_ne_zero (by omega) hL hi2 ⟨2, by omega⟩
    have hstep := vertExtDiff_step (by omega) hL i₁ ⟨2, by omega⟩
    have hd2_2 := abs_le.mp
      (extDiff_abs_le_one (by omega) hadj12.isExtDiffRowMiD_right ⟨2, by omega⟩)
    have heq : (⟨(⟨2, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
        ⟨3, by omega⟩ := Fin.ext rfl
    rw [hi1_0, hi1_1, heq] at hstep; dsimp only at hstep hd2_2; omega
  · have hv1_2m4 : vertExtDiff L i₁ ⟨2 * m - 4, by omega⟩ = -1 :=
      (hv1_const (2 * m - 4) (by omega) le_rfl).trans hs_1
    have hb := abs_le.mp (vertExtDiff_abs_le_one (by omega) hL i₁ ⟨2 * m - 3, by omega⟩)
    have hnz : vertExtDiff L i₀ ⟨2 * m - 3, by omega⟩ +
        vertExtDiff L i₁ ⟨2 * m - 3, by omega⟩ ≠ 0 :=
      vertExtDiff_add_succ_ne_zero (by omega) hL hi2 ⟨2 * m - 3, by omega⟩
    have hstep := vertExtDiff_step (by omega) hL i₁ ⟨2 * m - 4, by omega⟩
    have hd2_2m4 := abs_le.mp
      (extDiff_abs_le_one (by omega) hadj12.isExtDiffRowMiD_right ⟨2 * m - 4, by omega⟩)
    have heq : (⟨(⟨2 * m - 4, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) =
        ⟨2 * m - 3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi1_0, hi1_1, heq] at hstep; dsimp only at hstep hd2_2m4; omega

private lemma rowA_lt_absurd {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (hnrp : ¬ IsRowProduct L)
    {i : Fin (2 * m)} (hi2 : i.val + 2 < 2 * m)
    (h0 : extDiffRow (L i) = rowA (2 * m)) : False := by
  let i₀ : Fin (2 * m - 1) := ⟨i.val, by omega⟩
  let i₁ : Fin (2 * m - 1) := ⟨i.val + 1, by omega⟩
  have h0' : extDiffRow (L ⟨i₀.val, by omega⟩) = rowA (2 * m) := by simpa [i₀, Fin.eta] using h0
  have hadj01 : AreNeighbors (rowA (2 * m)) (extDiffRow (L ⟨i.val + 1, by omega⟩)) := by
    simpa [i₀, h0'] using areNeighbors_row_succ (by omega) hL i₀
  have hne01 : rowA (2 * m) ≠ extDiffRow (L ⟨i.val + 1, by omega⟩) := fun heq ↦
    hnrp ((isRowProduct_iff_exists_adj_extDiffRow_eq hm L hL).mpr
      ⟨i₀, by simpa [i₀, h0'] using heq⟩)
  rcases (areNeighbors_rowA_iff hm _).mp hadj01 with
    h1 | h1 | h1 | h1 | ⟨hm4, h1⟩
  · exact hne01 h1.symm
  · have hpar : (m - 1) % 2 = if 2 ∣ m then 1 else 0 := by
      split_ifs with h2m
      · obtain ⟨t, rfl⟩ := h2m; omega
      · omega
    have hv0 : vertExtDiff L i₀ ⟨m, by omega⟩ = 0 :=
      vertExtDiff_center_zero_of_type1Pos_rowA hm hL i₀ (Or.inr ⟨h0', h1⟩)
    have hv1 : vertExtDiff L i₁ ⟨m, by omega⟩ = 0 := by
      rcases type1Pos_succ_case hm hL hnrp i₁ (by omega : 1 ≤ m - 1) le_rfl hpar h1 with
        ⟨_, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ <;> exact hv
    have hnz := vertExtDiff_add_succ_ne_zero (by omega) hL hi2 ⟨m, by omega⟩
    exact hnz (by change vertExtDiff L i₀ ⟨m, by omega⟩ + vertExtDiff L i₁ ⟨m, by omega⟩ = 0; omega)
  · exact rowA_type2_m2_0_absurd hm hL hnrp hi2 h0 h1
  · let M := distConjugate (by omega : 0 < 2 * m) (flipCols L)
    have hM : M ∈ MiD (2 * m) :=
      (mem_MiD_distConjugate_iff (by omega)).mpr (mem_MiD_flipCols_iff.mpr hL)
    have hnrpM : ¬ IsRowProduct M := fun hrp ↦
      hnrp ((isRowProduct_flipCols_iff).mp ((isRowProduct_distConjugate_iff (by omega)).mp hrp))
    have hM_row : ∀ k : Fin (2 * m), extDiffRow (M k) = extDiffRev (extDiffRow (L k)) := fun k ↦ by
      dsimp only [M]
      rw [extDiffRow_distConjugate (m := m) (by omega), extDiffRow_flipCols (m := m) (by omega),
        extDiffNeg_extDiffNeg]
    have hM0 : extDiffRow (M i) = rowA (2 * m) := by rw [hM_row, h0, extDiffRev_rowA]
    have hM1 : extDiffRow (M ⟨i.val + 1, by omega⟩) = extDiffNeg (type2Pos m (m - 2) 0) := by
      rw [hM_row, h1, extDiffRev_extDiffNeg,
        extDiffRev_type2Pos hm (by omega) le_rfl (by omega), show m - 1 - (m - 2) - 1 = 0 by omega]
    exact rowA_type2_m2_0_absurd hm hM hnrpM hi2 hM0 hM1
  · exact rowA_type2_m3_1_absurd hm4 hL hi2 h0 h1

/-- Lemma 3.15: any Latin square `L ∈ MiD (2 * m)` (`m ≥ 3`) containing `rowA (2 * m)` as an
extended difference row is a row product. -/
theorem isRowProduct_of_contains_rowA {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (hA : ∃ i : Fin (2 * m), extDiffRow (L i) = rowA (2 * m)) :
    IsRowProduct L := by
  by_contra hnrp
  obtain ⟨i, hiA⟩ := hA
  by_cases hi2 : i.val + 2 < 2 * m
  · exact rowA_lt_absurd hm hL hnrp hi2 hiA
  · have hL' : flipRows L ∈ MiD (2 * m) := mem_MiD_flipRows_iff.mpr hL
    have hnrp' : ¬ IsRowProduct (flipRows L) := fun h ↦ hnrp (isRowProduct_flipRows_iff.mp h)
    let i' : Fin (2 * m) := ⟨2 * m - 1 - i.val, by omega⟩
    have hi2' : i'.val + 2 < 2 * m := by dsimp [i']; omega
    have hiA' : extDiffRow (flipRows L i') = rowA (2 * m) := by
      rw [extDiffRow_flipRows]
      have heq : (⟨2 * m - 1 - i'.val, by omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by dsimp [i']; omega)
      rwa [heq]
    exact rowA_lt_absurd hm hL' hnrp' hi2' hiA'

end Lemma3_15

/-! ### Theorem 3.12: Squares Containing Type 1 Extended Difference Rows -/

section Theorem3_12

/-- Any Latin square `L ∈ MiD (2 * m)` (`m ≥ 3`) containing `type1Pos m h` (`1 ≤ h ≤ m - 1`) as
an extended difference row is a row product. -/
theorem isRowProduct_of_contains_type1Pos {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) {h : ℕ} (hh1 : 1 ≤ h)
    (hh2 : h ≤ m - 1) (hpar : h % 2 = if 2 ∣ m then 1 else 0)
    (ht1 : ∃ i : Fin (2 * m), extDiffRow (L i) = type1Pos m h) :
    IsRowProduct L := by
  by_contra hnrp
  obtain ⟨i, hi⟩ := ht1
  have hex_lt : ∃ (M : LatinSquare (Fin (2 * m))) (i₀ : Fin (2 * m)),
      M ∈ MiD (2 * m) ∧ ¬ IsRowProduct M ∧ i₀.val + 2 < 2 * m ∧
        extDiffRow (M i₀) = type1Pos m h := by
    by_cases hi2 : i.val + 2 < 2 * m
    · exact ⟨L, i, hL, hnrp, hi2, hi⟩
    · refine ⟨flipRows L, ⟨2 * m - 1 - i.val, by omega⟩, mem_MiD_flipRows_iff.mpr hL,
        fun hrp ↦ hnrp (isRowProduct_flipRows_iff.mp hrp), by dsimp; omega, ?_⟩
      rw [extDiffRow_flipRows]
      have heq : (⟨2 * m - 1 - (2 * m - 1 - i.val), by omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [heq]
  obtain ⟨M, i₀, hM, hnrpM, hi2, hrow⟩ := hex_lt
  by_cases hh_sub3 : h ≤ m - 3
  · exact type1Pos_le_sub3_absurd hm hM hnrpM hh1 hh_sub3 hpar hi2 hrow
  · have hhm1 : h = m - 1 := by
      split_ifs at hpar with h2m
      · obtain ⟨t, rfl⟩ := h2m; omega
      · omega
    subst hhm1
    let r₀ : Fin (2 * m - 1) := ⟨i₀.val, by omega⟩
    let r₁ : Fin (2 * m - 1) := ⟨i₀.val + 1, by omega⟩
    have hrow' : extDiffRow (M ⟨r₀.val, by omega⟩) = type1Pos m (m - 1) := by
      simpa [r₀, Fin.eta] using hrow
    rcases type1Pos_succ_case hm hM hnrpM r₀ hh1 le_rfl hpar hrow' with
      ⟨_, hd₁, _⟩ | ⟨h₁, hh₁1, hh₁2, hpar₁, hd₁, hv0⟩
    · exact hnrpM (isRowProduct_of_contains_rowA hm hM ⟨⟨i₀.val + 1, by omega⟩, hd₁⟩)
    · have hv1 : vertExtDiff M r₁ ⟨m, by omega⟩ = 0 := by
        rcases type1Pos_succ_case hm hM hnrpM r₁ hh₁1 hh₁2 hpar₁ hd₁ with
          ⟨_, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ <;> exact hv
      have hnz := vertExtDiff_add_succ_ne_zero (by omega) hM hi2 ⟨m, by omega⟩
      exact hnz (by change vertExtDiff M r₀ ⟨m, by omega⟩ + vertExtDiff M r₁ ⟨m, by omega⟩ = 0
                    omega)

/-- Theorem 3.12: any Latin square `L ∈ MiD (2 * m)` (`m ≥ 3`) having a Type 1 extended
difference row `extDiffRow (L i) ≠ rowA (2 * m)` is a row product. -/
theorem isRowProduct_of_contains_type1_ne_rowA {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m))
    (ht1 : IsType1ExtDiff m (extDiffRow (L i))) (hne : extDiffRow (L i) ≠ rowA (2 * m)) :
    IsRowProduct L := by
  rw [isType1ExtDiff_iff] at ht1
  rcases ht1 with hpos | hneg
  · rw [isType1PosExtDiff_iff] at hpos
    rcases hpos with heq | ⟨h, hh1, hh2, hpar, heq⟩
    · have hM := (mem_MiD_distConjugate_iff (by omega : 0 < 2 * m)).mpr hL
      have hMA : extDiffRow (distConjugate (by omega) L i) = rowA (2 * m) := by
        rw [extDiffRow_distConjugate (by omega), heq, extDiffNeg_extDiffNeg]
      exact (isRowProduct_distConjugate_iff (by omega)).mp
        (isRowProduct_of_contains_rowA hm hM ⟨i, hMA⟩)
    · exact isRowProduct_of_contains_type1Pos hm hL hh1 hh2 hpar ⟨i, heq⟩
  · rw [isType1PosExtDiff_iff] at hneg
    rcases hneg with heq | ⟨h, hh1, hh2, hpar, heq⟩
    · exact False.elim (hne (by simpa [extDiffNeg_extDiffNeg] using congrArg extDiffNeg heq))
    · have hM := (mem_MiD_distConjugate_iff (by omega : 0 < 2 * m)).mpr hL
      have hMt : extDiffRow (distConjugate (by omega) L i) = type1Pos m h := by
        rw [extDiffRow_distConjugate (by omega), heq]
      exact (isRowProduct_distConjugate_iff (by omega)).mp
        (isRowProduct_of_contains_type1Pos hm hM hh1 hh2 hpar ⟨i, hMt⟩)

/-- Full Type 1 rigidity: any Latin square `L ∈ MiD (2 * m)` (`m ≥ 3`) having any row `i` with
`IsType1ExtDiff m (extDiffRow (L i))` (including `rowA (2 * m)`) is a row product. -/
theorem isRowProduct_of_isType1ExtDiff {m : ℕ} (hm : 3 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m))
    (ht1 : IsType1ExtDiff m (extDiffRow (L i))) :
    IsRowProduct L := by
  by_cases hA : extDiffRow (L i) = rowA (2 * m)
  · exact isRowProduct_of_contains_rowA hm hL ⟨i, hA⟩
  · exact isRowProduct_of_contains_type1_ne_rowA hm hL i ht1 hA

end Theorem3_12

end Papers.arxiv_2112_13912
