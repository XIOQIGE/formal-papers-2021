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

public import Papers.arxiv_2112_13912.PathHelpers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Special Tail (`h = 0, 1`) and Type 1 Path Classification

Lean 4 formalization of the `h = 0`, `h = 1`, and Step 1 (no-mixed-sign / Type 1) parts of
Theorem 3.6 from Section 3.3 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance
Latin Squares* (`arXiv:2112.13912v1`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `isExtDiffRowMiD_eq_rowC_of_tail_zero`: characterization of `h = 0` extended difference rows as
  `rowC (2 * m)` or `extDiffNeg (rowC (2 * m))`.
- `type1_or_type2_of_tail_one`: classification of `h = 1` extended difference rows.
- `type1_of_no_pos`, `type1_of_no_neg`: Step 1 classification of `2 ≤ h` extended difference rows
  missing `1` or missing `-1` in the first `2 * m - 1` entries.

## Source correspondence

- Section 3.3 (`main.tex`, lines 703–733, Theorem 3.6
  `\label{classification of paths}`): `isExtDiffRowMiD_eq_rowC_of_tail_zero`,
  `type1_or_type2_of_tail_one`, `type1_of_no_pos`, `type1_of_no_neg`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Special Tail Cases: `h = 0` and `h = 1` -/

section TailZeroOne

/-- An even-order `IsExtDiffRowMiD` with tail entry `h = 0` is `rowC (2 * m)` or
`extDiffNeg (rowC (2 * m))`. -/
theorem isExtDiffRowMiD_eq_rowC_of_tail_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hz : d ⟨2 * m - 1, by omega⟩ = 0) :
    d = rowC (2 * m) ∨ d = extDiffNeg (rowC (2 * m)) := by
  have hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1 := by rw [hz]; norm_num
  rcases (isCyclic_extDiff_iff hm d).mp ⟨hd, hcyc⟩ with ⟨k, rfl⟩ | ⟨_, h | h⟩
  · have hk0 : extDiffRotate (rowC (2 * m)) k.val ⟨2 * m - 1, by omega⟩ = 0 := hz
    rw [extDiffRotate_apply, Nat.mod_eq_of_lt k.isLt, rowC_apply,
      show (2 * m : ℕ) / 2 = m by omega] at hk0
    dsimp only at hk0
    set r := (2 * m - 1 + 2 * m - k.val) % (2 * m)
    have hr_lt : r < 2 * m := Nat.mod_lt _ (by omega)
    have hr_cases : r = m - 1 ∨ r = 2 * m - 1 := by split_ifs at hk0 <;> omega
    have hk_eq := mod_sub_eq_of_eq (by omega) k.isLt hr_lt rfl
    rcases hr_cases with hr1 | hr2
    · right
      have hk_m : k.val = m := by
        rw [hr1] at hk_eq
        rw [show 2 * m - 1 + 2 * m - (m - 1) = m + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hk_eq
        exact hk_eq
      rw [hk_m, ← extDiffNeg_rowC hm]
    · left
      have hk_0 : k.val = 0 := by
        rw [hr2] at hk_eq
        rw [show 2 * m - 1 + 2 * m - (2 * m - 1) = 2 * m by omega, Nat.mod_self] at hk_eq
        exact hk_eq
      rw [hk_0, extDiffRotate_zero]
  · have := congrFun h ⟨2 * m - 1, by omega⟩; rw [hz, constExtDiff_apply] at this; omega
  · have := congrFun h ⟨2 * m - 1, by omega⟩; rw [hz, constExtDiff_apply] at this; omega

/-- An even-order `IsExtDiffRowMiD` with tail entry `h = 1` is either Type 1 or Type 2 with
positive tail. -/
lemma type1_or_type2_of_tail_one {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (h1 : d ⟨2 * m - 1, by omega⟩ = 1) :
    IsType1PosExtDiff m d ∨ IsType2PosExtDiff m d := by
  have hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1 := by rw [h1]; norm_num
  rcases (isCyclic_extDiff_iff hm d).mp ⟨hd, hcyc⟩ with ⟨k, rfl⟩ | ⟨h2m, h | h⟩
  · have hk1 : extDiffRotate (rowC (2 * m)) k.val ⟨2 * m - 1, by omega⟩ = 1 := h1
    rw [extDiffRotate_apply, Nat.mod_eq_of_lt k.isLt, rowC_apply,
      show (2 * m : ℕ) / 2 = m by omega] at hk1
    dsimp only at hk1
    set r := (2 * m - 1 + 2 * m - k.val) % (2 * m)
    have hr_lt : r < 2 * m := Nat.mod_lt _ (by omega)
    have hr_val : r < m - 1 := by split_ifs at hk1 <;> omega
    have hk_eq := mod_sub_eq_of_eq (by omega) k.isLt hr_lt rfl
    have hk_val : k.val = m + 1 + (m - 2 - r) := by
      rw [show 2 * m - 1 + 2 * m - r = (m + 1 + (m - 2 - r)) + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hk_eq
      exact hk_eq
    by_cases hm2 : m = 2
    · subst hm2
      have hr0 : r = 0 := by omega
      have hk3 : k.val = 3 := by omega
      left; rw [isType1PosExtDiff_iff]; left
      rw [hk3]
      ext j; fin_cases j <;> rfl
    · right; rw [isType2PosExtDiff_iff]
      have hm3 : 3 ≤ m := by omega
      refine ⟨1, m - 2 - r, le_rfl, by omega, by omega, ?_⟩
      rw [hk_val, extDiffRotate_rowC_eq_type2Pos hm3 (by omega)]
  · left; rw [isType1PosExtDiff_iff]; right
    refine ⟨1, le_rfl, by omega, ?_, h.trans (type1Pos_one_eq_constExtDiff m).symm⟩
    simp [h2m]
  · have := congrFun h ⟨2 * m - 1, by omega⟩; rw [h1, constExtDiff_apply] at this; omega

end TailZeroOne

/-! ### Step 1: No-Mixed-Sign Cases (`Type 1`) -/

section Type1Converse

/-- An even-order `IsExtDiffRowMiD` (`m ≥ 3`) with `h ≥ 2` and no `1`s in the first `2 * m - 1`
entries equals `extDiffNeg (rowA (2 * m))`. -/
lemma type1_of_no_pos {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hh2 : 2 ≤ d ⟨2 * m - 1, by omega⟩)
    (hno_pos : ∀ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ ≠ 1) :
    d = extDiffNeg (rowA (2 * m)) := by
  have hspec := (isExtDiffRowMiD_iff_spec (by omega) d).mp hd
  have hbd := hspec.1
  have hh_hi := hspec.2.1.2
  obtain ⟨hsum_eq, hcard_eq⟩ := sum_card_init_three_vals (by omega) hbd
  have hP0 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
      hno_pos x (Finset.mem_filter.mp hx).2)
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ,
      N = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZ_def⟩ : ∃ Z : ℕ,
      Z = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card :=
    ⟨_, rfl⟩
  have hZ_no_adj : 2 * Z ≤ (2 * m - 1) + 1 := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 0) := by
      ext x; have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hca := card_no_adj_le (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
      (a := 0) (b := 2 * m - 2) (by omega) (by omega) fun j _ _ ⟨hz1, hz2⟩ ↦ by
        have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
        dsimp only at hr hz1 hz2; omega
    rw [hZ_def, hflt]; omega
  have htot_sum : (∑ j : Fin (2 * m), d j) = -(N : ℤ) + d ⟨2 * m - 1, by omega⟩ := by
    rw [fin_sum_init_add_last (by omega), hsum_eq, hP0, ← hN_def]; ring
  have hmod := hspec.2.2.1
  rw [htot_sum] at hmod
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
  have hN_eq : N = m - 1 := by omega
  have hZ_eq : Z = m := by omega
  have htail : d ⟨2 * m - 1, by omega⟩ = (m : ℤ) - 1 := by omega
  have hZ_iff : ∀ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = 0 ↔ j.val % 2 = 0 := by
    have hZ_flt : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 0 + 2 * (m - 1) ∧ d ⟨j.val, by omega⟩ = 0)).card = (m - 1) + 1 := by
      have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ 0 + 2 * (m - 1) ∧ d ⟨j.val, by omega⟩ = 0) =
          Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0) := by
        ext x; have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hflt, ← hZ_def, hZ_eq]; omega
    have hmem := mem_Icc_iff_even_of_no_adj (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
      (a := 0) (t := m - 1) (by omega)
      (fun j _ _ ⟨hz1, hz2⟩ ↦ by
        have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
        dsimp only at hr hz1 hz2; omega) hZ_flt
    intro j
    simpa [Nat.sub_zero] using hmem j (Nat.zero_le _) (by have := j.isLt; omega)
  ext j
  by_cases hj : j.val < 2 * m - 1
  · have h1 := hbd ⟨j.val, hj⟩
    have hdj : (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
    rw [hdj] at h1
    have hnp := hno_pos ⟨j.val, hj⟩
    rw [hdj] at hnp
    have hzj := hZ_iff ⟨j.val, hj⟩
    rw [hdj] at hzj
    rw [abs_le] at h1
    rw [extDiffNeg_apply, rowA_apply]
    simp only [hj, ↓reduceIte]
    split_ifs with hev
    · rw [hzj.mpr hev, neg_zero]
    · have hnz : d j ≠ 0 := fun h0 ↦ hev (hzj.mp h0)
      omega
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, htail, extDiffNeg_apply, rowA_apply]
    simp only [lt_self_iff_false, ↓reduceIte, show ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) by omega]
    ring

private lemma type1_no_neg_zMin_ge {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (P hNat zMin : ℕ)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hP_eq : P = 2 * m - hNat)
    (hzMin_pos : 0 < zMin) (hzMin_lt : zMin < 2 * m - 2) (hzMin0 : d ⟨zMin, by omega⟩ = 0)
    (h01_all : ∀ j : ℕ, 0 ≤ j → ∀ _ : j ≤ 2 * m - 2, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1) :
    m + 1 - hNat ≤ zMin := by
  have hlt_m : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1)).card < m := by
    by_contra hge
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1)).card :=
      not_lt.mp hge
    have houter := (extDiff_rule3_outer_zero (by omega) hd (a := zMin + 1) (b := 2 * m - 2)
      (by omega) (by omega) (fun j _ hj ↦ h01_all j (Nat.zero_le _) hj) hm_le).1 (by omega)
    have heq : (⟨zMin + 1 - 1, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext rfl
    exact houter (heq ▸ hzMin0)
  have hsplit : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ 0 ≤ j.val ∧ j.val ≤ zMin - 1) ∪
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        zMin + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    have hne : x.val ≠ zMin := fun hxz ↦ by
      have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext hxz
      rw [heq, hzMin0] at hx; omega
    by_cases hlt : x.val < zMin
    · exact Or.inl ⟨Nat.zero_le _, by omega⟩
    · exact Or.inr ⟨by omega, by have := x.isLt; omega, hx⟩
  have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  rw [card_filter_Icc_fin (n := 2 * m - 1) (a := 0) (b := zMin - 1) (by omega) (by omega),
    ← hP_def] at hc
  omega

private lemma type1_no_neg_zMax_le {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (P hNat zMax : ℕ)
    (hP_def : P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card)
    (hP_eq : P = 2 * m - hNat)
    (hzMax_pos : 0 < zMax) (hzMax_lt : zMax < 2 * m - 2) (hzMax0 : d ⟨zMax, by omega⟩ = 0)
    (h01_all : ∀ j : ℕ, 0 ≤ j → ∀ _ : j ≤ 2 * m - 2, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1) :
    zMax ≤ m + hNat - 3 := by
  have hlt_m : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1)).card < m := by
    by_contra hge
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1)).card :=
      not_lt.mp hge
    have houter := (extDiff_rule3_outer_zero (by omega) hd (a := 0) (b := zMax - 1)
      (by omega) (by omega) (fun j _ hj ↦ h01_all j (Nat.zero_le _) (by omega)) hm_le).2 (by omega)
    have heq : (⟨zMax - 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact houter (heq ▸ hzMax0)
  have hsplit : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ zMax - 1 ∧ d ⟨j.val, by omega⟩ = 1) ∪
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        zMax + 1 ≤ j.val ∧ j.val ≤ 2 * m - 2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    have hne : x.val ≠ zMax := fun hxz ↦ by
      have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext hxz
      rw [heq, hzMax0] at hx; omega
    by_cases hlt : x.val < zMax
    · exact Or.inl ⟨Nat.zero_le _, by omega, hx⟩
    · exact Or.inr ⟨by omega, by have := x.isLt; omega⟩
  have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  rw [card_filter_Icc_fin (n := 2 * m - 1) (a := zMax + 1) (b := 2 * m - 2)
    (by omega) (by omega), ← hP_def] at hc
  omega

private lemma type1_no_neg_ext {m hNat : ℕ} (hm : 3 ≤ m) (hh2 : 2 ≤ hNat) (_hh_hi : hNat ≤ m - 1)
    {d : Fin (2 * m) → ℤ}
    (h01_all : ∀ j : ℕ, 0 ≤ j → ∀ _ : j ≤ 2 * m - 2, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1)
    (hzMin_min : ∀ j : Fin (2 * m - 1), j.val < m + 1 - hNat → d ⟨j.val, by omega⟩ = 1)
    (hzMax_max : ∀ j : Fin (2 * m - 1), m + hNat - 3 < j.val → d ⟨j.val, by omega⟩ = 1)
    (hmem : ∀ j : Fin (2 * m - 1), m + 1 - hNat ≤ j.val →
      j.val ≤ m + 1 - hNat + 2 * (hNat - 2) →
      (d ⟨j.val, by omega⟩ = 0 ↔ (j.val - (m + 1 - hNat)) % 2 = 0))
    (hhNat : (hNat : ℤ) = d ⟨2 * m - 1, by omega⟩) :
    d = type1Pos m hNat := by
  ext j
  by_cases hj : j.val < 2 * m - 1
  · rw [type1Pos_of_lt hj]
    by_cases hjL : j.val < m + 1 - hNat
    · have h1 := hzMin_min ⟨j.val, hj⟩ hjL
      have hdj :
          (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
      rw [hdj] at h1
      rw [h1]; split_ifs <;> omega
    · by_cases hjR : m + hNat - 2 ≤ j.val
      · have h1 := hzMax_max ⟨j.val, hj⟩ (by dsimp; omega)
        have hdj :
            (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
        rw [hdj] at h1
        rw [h1]; split_ifs <;> omega
      · have hjeq := hmem ⟨j.val, hj⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only at hjeq
        have hdj : (⟨j.val, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
        rw [hdj] at hjeq
        split_ifs with hc
        · exact hjeq.mpr hc.2.2
        · have hnz : d j ≠ 0 := fun h0 ↦ hc ⟨by omega, by omega, hjeq.mp h0⟩
          rcases h01_all j.val (Nat.zero_le _) (by omega) with h0 | h1
          · exact False.elim (hnz h0)
          · exact h1
  · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjeq, type1Pos_last (by omega), hhNat]

/-- An even-order `IsExtDiffRowMiD` (`m ≥ 3`) with `h ≥ 2` and no `-1`s in the first `2 * m - 1`
entries equals `type1Pos m h` with `1 ≤ h ≤ m - 1` and matching parity. -/
lemma type1_of_no_neg {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hh2 : 2 ≤ d ⟨2 * m - 1, by omega⟩)
    (hno_neg : ∀ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ ≠ -1) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = (if 2 ∣ m then 1 else 0) ∧ d = type1Pos m h := by
  have hspec := (isExtDiffRowMiD_iff_spec (by omega) d).mp hd
  have hbd := hspec.1
  have hh_hi := hspec.2.1.2
  obtain ⟨hsum_eq, hcard_eq⟩ := sum_card_init_three_vals (by omega) hbd
  have hN0 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
      hno_neg x (Finset.mem_filter.mp hx).2)
  obtain ⟨P, hP_def⟩ : ∃ P : ℕ,
      P = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZ_def⟩ : ∃ Z : ℕ,
      Z = (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card :=
    ⟨_, rfl⟩
  have hZ_no_adj : 2 * Z ≤ (2 * m - 1) + 1 := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 0) := by
      ext x; have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hca := card_no_adj_le (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
      (a := 0) (b := 2 * m - 2) (by omega) (by omega) fun j _ _ ⟨hz1, hz2⟩ ↦ by
        have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
        dsimp only at hr hz1 hz2; omega
    rw [hZ_def, hflt]; omega
  have htot_sum : (∑ j : Fin (2 * m), d j) = (P : ℤ) + d ⟨2 * m - 1, by omega⟩ := by
    rw [fin_sum_init_add_last (by omega), hsum_eq, hN0, ← hP_def]; ring
  have hmod := hspec.2.2.1
  rw [htot_sum] at hmod
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((2 * m : ℕ) : ℤ) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    · have : 2 * ((2 * m : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) * q :=
        (by ring : 2 * ((2 * m : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) * 2).trans_le
          (Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ q) (by omega))
      omega
  rw [hq1, mul_one] at hq
  obtain ⟨hNat, hhNat⟩ : ∃ hNat : ℕ, (hNat : ℤ) = d ⟨2 * m - 1, by omega⟩ :=
    ⟨Int.toNat (d ⟨2 * m - 1, by omega⟩), Int.toNat_of_nonneg (by omega)⟩
  have hP_eq : P = 2 * m - hNat := by omega
  have hZ_eq : Z = hNat - 1 := by omega
  have h01_all : ∀ j : ℕ, 0 ≤ j → ∀ _ : j ≤ 2 * m - 2, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 :=
    fun j _ hj ↦ by
      have h1 := abs_le.mp (hbd ⟨j, by omega⟩)
      have hn := hno_neg ⟨j, by omega⟩
      dsimp only at h1 hn; omega
  have hP_flt : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1)).card = P := by
    refine Eq.trans ?_ hP_def.symm
    congr 1; ext x; have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hZ_flt : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      0 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 0)).card = Z := by
    refine Eq.trans ?_ hZ_def.symm
    congr 1; ext x; have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hodd := extDiff_rule3_parity (by omega) hd (a := 0) (b := 2 * m - 2) (by omega) (by omega)
    h01_all (by rw [hP_flt]; omega)
  rw [hZ_flt, hZ_eq] at hodd
  have hpar : hNat % 2 = if 2 ∣ m then 1 else 0 := by
    rcases hodd with ⟨k, hk⟩
    split_ifs with h2m
    · obtain ⟨t, rfl⟩ := h2m; omega
    · omega
  have hzeros_ne : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      d ⟨j.val, by omega⟩ = 0)).Nonempty :=
    Finset.card_pos.mp (by rw [← hZ_def]; omega)
  obtain ⟨zMinFin, zMaxFin, hzMin_le_max, hzMin0, hzMax0, hzMin_min', hzMax_max', hz_rng⟩ :=
    exists_min_max_pred hzeros_ne
  obtain ⟨zMin, hzMin_lt⟩ := zMinFin
  obtain ⟨zMax, hzMax_lt_all⟩ := zMaxFin
  dsimp only at hzMin_le_max hzMin0 hzMax0 hz_rng
  have hzMin_min : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = 1 := fun j hj ↦ by
    have hnz : d ⟨j.val, by omega⟩ ≠ 0 := hzMin_min' j hj
    rcases h01_all j.val (Nat.zero_le _) (by have := j.isLt; omega) with h0 | h1
    · exact False.elim (hnz h0)
    · exact h1
  have hzMax_max : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = 1 := fun j hj ↦ by
    have hnz : d ⟨j.val, by omega⟩ ≠ 0 := hzMax_max' j hj
    rcases h01_all j.val (Nat.zero_le _) (by have := j.isLt; omega) with h0 | h1
    · exact False.elim (hnz h0)
    · exact h1
  have hzMin_pos : 0 < zMin := by
    by_contra hle
    have hz0 : zMin = 0 := by omega
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hne0 : x.val ≠ 0 := fun hx0 ↦ by
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hzMin0] at hx; omega
      exact ⟨by omega, by have := x.isLt; omega, hx⟩
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
      have hc := Finset.card_le_card hsub
      rw [← hP_def] at hc
      omega
    have houter := (extDiff_rule3_outer_zero (by omega) hd (a := 1) (b := 2 * m - 2)
      (by omega) (by omega) (fun j _ hj ↦ h01_all j (Nat.zero_le _) hj) hm_le).1 (by omega)
    have heq : (⟨1 - 1, by omega⟩ : Fin (2 * m)) = ⟨zMin, by omega⟩ := Fin.ext (by dsimp; omega)
    exact houter (heq ▸ hzMin0)
  have hzMax_lt : zMax < 2 * m - 2 := by
    by_contra hge
    have hzm : zMax = 2 * m - 2 := by omega
    have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1) ⊆
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ 2 * m - 3 ∧ d ⟨j.val, by omega⟩ = 1) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hne : x.val ≠ 2 * m - 2 := fun hxm ↦ by
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hzMax0] at hx; omega
      exact ⟨Nat.zero_le _, by have := x.isLt; omega, hx⟩
    have hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        0 ≤ j.val ∧ j.val ≤ 2 * m - 3 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
      have hc := Finset.card_le_card hsub
      rw [← hP_def] at hc
      omega
    have houter := (extDiff_rule3_outer_zero (by omega) hd (a := 0) (b := 2 * m - 3)
      (by omega) (by omega) (fun j _ hj ↦ h01_all j (Nat.zero_le _) (by omega)) hm_le).2
      (by omega)
    have heq : (⟨2 * m - 3 + 1, by omega⟩ : Fin (2 * m)) = ⟨zMax, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact houter (heq ▸ hzMax0)
  have hzMin_ge : m + 1 - hNat ≤ zMin :=
    type1_no_neg_zMin_ge hm hd P hNat zMin hP_def hP_eq hzMin_pos (by omega) hzMin0 h01_all
  have hzMax_le : zMax ≤ m + hNat - 3 :=
    type1_no_neg_zMax_le hm hd P hNat zMax hP_def hP_eq (by omega) hzMax_lt hzMax0 h01_all
  have hZ_mid : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      zMin ≤ j.val ∧ j.val ≤ zMax ∧ d ⟨j.val, by omega⟩ = 0)).card = Z := by
    refine Eq.trans ?_ hZ_def.symm
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun hx ↦ ⟨(hz_rng x hx).1, (hz_rng x hx).2, hx⟩⟩
  have hz_no_adj_mid := card_no_adj_le (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
    (a := zMin) (b := zMax) hzMin_le_max (by omega)
    fun j _ _ ⟨hz1, hz2⟩ ↦ by
      have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
      dsimp only at hr hz1 hz2; omega
  rw [hZ_mid, hZ_eq] at hz_no_adj_mid
  have hzMin_eq : zMin = m + 1 - hNat := by omega
  have hzMax_eq : zMax = m + hNat - 3 := by omega
  have hZ_flt2 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      (m + 1 - hNat) ≤ j.val ∧ j.val ≤ (m + 1 - hNat) + 2 * (hNat - 2) ∧
        d ⟨j.val, by omega⟩ = 0)).card = (hNat - 2) + 1 := by
    rw [← hzMin_eq, show zMin + 2 * (hNat - 2) = zMax by omega, hZ_mid]; omega
  have hmem := mem_Icc_iff_even_of_no_adj
    (P := fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
    (a := m + 1 - hNat) (t := hNat - 2) (by omega)
    (fun j _ _ ⟨hz1, hz2⟩ ↦ by
      have hr := extDiff_rule1 (by omega) hd ⟨j, by omega⟩
      dsimp only at hr hz1 hz2; omega) hZ_flt2
  refine ⟨hNat, by omega, by omega, hpar, ?_⟩
  exact type1_no_neg_ext hm (by omega) (by omega) h01_all
    (fun j hj ↦ hzMin_min j (by omega))
    (fun j hj ↦ hzMax_max j (by omega))
    hmem hhNat

end Type1Converse

end Papers.arxiv_2112_13912
