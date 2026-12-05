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

public import Papers.arxiv_2112_13912.Patterns

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Neighboring Extended Difference Rows, Square Symmetries, and Vertical Difference Structure

Foundational theory of neighboring extended difference rows, vertical extended differences,
row/column reflection and distance-conjugation symmetries, and adjacent partial-sum bounds for
even-order Latin squares of maximum inner distance from Section 3.4 of Omar Aceval Garcia,
*On the Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`), proved under
standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- **Row and vertical extended differences on `MiD (2 * m)`**:
  `isExtDiffRowMiD_row_of_mem_MiD`, `horizDiff_eq_iff_extDiffRow_eq`,
  `isRowProduct_iff_extDiffRow_eq`, `vertExtDiff`, `vertExtDiff_abs_le_one`,
  `vertExtDiff_step`, `vertExtDiff_telescoping`, `vertExtDiff_add_succ_ne_zero`,
  `vertExtDiff_row_const_of_extDiffRow_eq`, `areNeighbors_row_succ`.
- **Algebraic neighbor characterization and partial-sum bounds**:
  `AreNeighbors.isExtDiffRowMiD_left`, `AreNeighbors.isExtDiffRowMiD_right`,
  `areNeighbors_iff_exists_vertExt`, `areNeighbors_self`, `adj_sum_abs_le_two`,
  `adj_sum_Icc_abs_le_two`, `adj_tail_diff`.
- **Square symmetries (`flipRows`, `flipCols`, `distConjugate`)**:
  `flipRows`, `flipRows_flipRows`, `innerDist_flipRows`, `mem_MiD_flipRows_iff`,
  `isRowProduct_flipRows_iff`, `isCirculant_flipRows_iff_isBackCirculant`,
  `isBackCirculant_flipRows_iff_isCirculant`, `extDiffRow_flipRows`,
  `flipCols`, `flipCols_flipCols`, `innerDist_flipCols`, `mem_MiD_flipCols_iff`,
  `isRowProduct_flipCols_iff`, `isCirculant_flipCols_iff_isBackCirculant`,
  `isBackCirculant_flipCols_iff_isCirculant`, `extDiffRow_flipCols`,
  `mem_MiD_distConjugate_iff`, `isRowProduct_distConjugate_iff`,
  `isCirculant_distConjugate_iff`, `isBackCirculant_distConjugate_iff`,
  `extDiffRow_distConjugate`.

## Source correspondence

- Section 3.4 (`main.tex`, lines 794–833):
  - Neighbor definitions and Equation (4) (`\label{generalized condition 1}`, lines 798–820):
    `vertExtDiff`, `vertExtDiff_step`, `vertExtDiff_telescoping`, `areNeighbors_row_succ`,
    `areNeighbors_iff_exists_vertExt`, `areNeighbors_self`.
  - Lemma 3.8 (`\label{adj sum lemma}`, lines 808–833): `adj_sum_abs_le_two`,
    `adj_sum_Icc_abs_le_two`, `adj_tail_diff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Internal Arithmetic and Telescoping Helpers -/

section Helpers

private lemma sub_two_mul_mod {m x : ℕ} (hm : 2 ≤ m) (hlo : 2 * m ≤ x) (hhi : x ≤ 2 * m + 2) :
    x % (2 * m) = x - 2 * m := by
  have h := Nat.add_mod_right (x - 2 * m) (2 * m)
  conv_lhs at h => rw [show x - 2 * m + 2 * m = x by omega]
  exact h.trans (Nat.mod_eq_of_lt (by omega))

private lemma eq_of_mod_eq_near_two_mul {m a b : ℕ} (hm : 3 ≤ m)
    (ha1 : 2 * m - 2 ≤ a) (ha2 : a ≤ 2 * m + 2)
    (hb1 : 2 * m - 2 ≤ b) (hb2 : b ≤ 2 * m + 2)
    (hmod : a % (2 * m) = b % (2 * m)) : a = b := by
  by_cases ha : a < 2 * m <;> by_cases hb : b < 2 * m
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  · rw [Nat.mod_eq_of_lt ha, sub_two_mul_mod (by omega) (by omega) hb2] at hmod
    omega
  · rw [sub_two_mul_mod (by omega) (by omega) ha2, Nat.mod_eq_of_lt hb] at hmod
    omega
  · rw [sub_two_mul_mod (by omega) (by omega) ha2,
      sub_two_mul_mod (by omega) (by omega) hb2] at hmod
    omega

private lemma int_dvd_cases_of_le {N x : ℤ} (hN : 0 < N) (hlo : -N ≤ x) (hhi : x ≤ N)
    (hdvd : N ∣ x) : x = -N ∨ x = 0 ∨ x = N := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_lo : -1 ≤ k := by
    by_contra hlt
    have hle : N * k ≤ N * (-2) :=
      Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -2) hN.le
    omega
  have hk_hi : k ≤ 1 := by
    by_contra hgt
    have hge : N * 2 ≤ N * k :=
      Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ k) hN.le
    omega
  rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by ring))

private lemma sum_filter_step_eq_sub {m : ℕ} (δ f : Fin (2 * m) → ℤ)
    (hstep : ∀ j : Fin (2 * m - 1),
      δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ = f ⟨j.val, by omega⟩)
    {j₁ j₂ : Fin (2 * m)} (hle : j₁.val ≤ j₂.val) :
    δ j₂ - δ j₁ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val), f j := by
  rcases j₂ with ⟨k, hk⟩
  induction k with
  | zero =>
    have hj₁0 : j₁ = ⟨0, hk⟩ := Fin.ext (by dsimp at hle ⊢; omega)
    subst hj₁0
    have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < 0) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        simp only [Finset.mem_filter] at hx; omega
    dsimp only
    rw [hflt, Finset.sum_empty, sub_self]
  | succ t ih =>
    dsimp only at hle
    by_cases hjt : j₁.val = t + 1
    · have hj₁eq : j₁ = ⟨t + 1, hk⟩ := Fin.ext hjt
      subst hj₁eq
      have hflt : Finset.univ.filter
          (fun j : Fin (2 * m) ↦ t + 1 ≤ j.val ∧ j.val < t + 1) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [Finset.mem_filter] at hx; omega
      dsimp only
      rw [hflt, Finset.sum_empty, sub_self]
    · have hle' : j₁.val ≤ t := by omega
      have iht := ih (by omega) hle'
      have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < t + 1) =
          insert ⟨t, by omega⟩
            (Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < t)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hflt, Finset.sum_insert (by simp)]
      have hst := hstep ⟨t, by omega⟩
      dsimp only at hst iht ⊢
      omega

private lemma sum_fin_split_tail {m : ℕ} (hm : 1 ≤ m) (d : Fin (2 * m) → ℤ) :
    ∑ j : Fin (2 * m), d j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < 2 * m - 1), d j) +
        d ⟨2 * m - 1, by omega⟩ := by
  have huniv : (Finset.univ : Finset (Fin (2 * m))) =
      insert ⟨2 * m - 1, by omega⟩
        (Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < 2 * m - 1)) := by
    ext x
    have hx := x.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]
    omega
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert (by simp), add_comm]

private lemma normalize_latinRow_miD {m : ℕ} (hm : 2 ≤ m) {r : Fin (2 * m) → Fin (2 * m)}
    (hr : IsLatinRow r)
    (hdist : ∀ j : Fin (2 * m - 1),
      m - 1 ≤ cyclicDist (2 * m) (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩)) :
    IsNormalMiDRow (by omega : 0 < 2 * m)
      (rowAddShift r (finNegMod (2 * m) (r ⟨0, by omega⟩))) := by
  set s := finNegMod (2 * m) (r ⟨0, by omega⟩)
  have hlat : IsLatinRow (rowAddShift r s) := (addPerm (2 * m) s).bijective.comp hr
  have hr0 : rowAddShift r s ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [rowAddShift_apply, ← finSubMod_eq_finAddMod_finNegMod]
    exact Fin.ext (finSubMod_self _)
  have hge : m - 1 ≤ rowInnerDist r := (le_rowInnerDist_iff (by omega) r).mpr hdist
  have hle : rowInnerDist r ≤ m - 1 := by
    simpa [show (2 * m - 1) / 2 = m - 1 by omega] using rowInnerDist_le_max (by omega) hr
  refine ⟨⟨hlat, hr0⟩, ?_⟩
  rw [rowInnerDist_rowAddShift, show (2 * m - 1) / 2 = m - 1 by omega]
  exact le_antisymm hle hge

end Helpers

/-! ### Row and Vertical Extended Differences on Maximum-Inner-Distance Squares -/

section RowAndVerticalExtDiff

/-- Every row of an even-order Latin square of maximum inner distance has an extended difference
row belonging to `IsExtDiffRowMiD`. -/
theorem isExtDiffRowMiD_row_of_mem_MiD {m : ℕ} (hm : 2 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m)) :
    IsExtDiffRowMiD (extDiffRow (L i)) := by
  have hge := (le_innerDist_iff (by omega) L).mp (mem_MiD_iff.mp hL).ge
  have hnorm := normalize_latinRow_miD hm (L.row_bijective i) fun j ↦ by
    simpa [show (2 * m - 1) / 2 = m - 1 by omega] using hge.1 i j
  exact ⟨by omega, _, hnorm, extDiffRow_rowAddShift (L i) _⟩

/-- Two Latin rows of even order `2 * m` (`m ≥ 1`) have equal difference rows if and only if they
have equal extended difference rows. -/
theorem horizDiff_eq_iff_extDiffRow_eq {m : ℕ} (hm : 1 ≤ m)
    (r₁ r₂ : Fin (2 * m) → Fin (2 * m)) (hr₁ : IsLatinRow r₁) (hr₂ : IsLatinRow r₂) :
    diffRow r₁ = diffRow r₂ ↔ extDiffRow r₁ = extDiffRow r₂ := by
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  constructor
  · intro hdiff
    have hint : ∀ j : Fin (2 * m), j.val < 2 * m - 1 → extDiffRow r₁ j = extDiffRow r₂ j := by
      intro j hj
      rw [extDiffRow_of_lt _ _ hj, extDiffRow_of_lt _ _ hj, hdiff]
    have hs1 := sum_extDiffRow_modEq_zero (by omega) r₁
    have hs2 := sum_extDiffRow_modEq_zero (by omega) r₂
    rw [sum_fin_split_tail hm] at hs1 hs2
    have hfront_eq :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < 2 * m - 1),
          extDiffRow r₁ j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < 2 * m - 1),
          extDiffRow r₂ j :=
      Finset.sum_congr rfl fun j hj ↦ hint j (Finset.mem_filter.mp hj).2.2
    rw [hfront_eq] at hs1
    have hdvd : ((2 * m : ℕ) : ℤ) ∣
        (extDiffRow r₁ ⟨2 * m - 1, by omega⟩ - extDiffRow r₂ ⟨2 * m - 1, by omega⟩) := by
      have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hs1.trans hs2.symm)
      exact Int.dvd_of_emod_eq_zero (by simpa using hmod)
    have hb1 := extDiffRow_bounds_of_isLatinRow hm hr₁ ⟨2 * m - 1, by omega⟩
    have hb2 := extDiffRow_bounds_of_isLatinRow hm hr₂ ⟨2 * m - 1, by omega⟩
    have hcases := int_dvd_cases_of_le (N := ((2 * m : ℕ) : ℤ)) (by omega)
      (by omega) (by omega) hdvd
    have hlast : extDiffRow r₁ ⟨2 * m - 1, by omega⟩ = extDiffRow r₂ ⟨2 * m - 1, by omega⟩ := by
      omega
    ext j
    by_cases hj : j.val < 2 * m - 1
    · exact hint j hj
    · have hjeq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [hjeq, hlast]
  · intro hext
    ext j
    have hj := congrFun hext ⟨j.val, by omega⟩
    rw [extDiffRow_of_lt _ _ j.isLt, extDiffRow_of_lt _ _ j.isLt, Fin.eta, hhalf] at hj
    omega

/-- An even-order Latin square `L` (`m ≥ 1`) is a row product if and only if all of its rows share
the same extended difference row. -/
theorem isRowProduct_iff_extDiffRow_eq {m : ℕ} (hm : 1 ≤ m) (L : LatinSquare (Fin (2 * m))) :
    IsRowProduct L ↔ ∀ i₁ i₂ : Fin (2 * m), extDiffRow (L i₁) = extDiffRow (L i₂) := by
  rw [isRowProduct_iff]
  refine ⟨fun h i₁ i₂ ↦ (horizDiff_eq_iff_extDiffRow_eq hm (L i₁) (L i₂)
      (L.row_bijective i₁) (L.row_bijective i₂)).mp (h i₁ i₂),
    fun h i₁ i₂ ↦ (horizDiff_eq_iff_extDiffRow_eq hm (L i₁) (L i₂)
      (L.row_bijective i₁) (L.row_bijective i₂)).mpr (h i₁ i₂)⟩

/-- Signed vertical extended difference `(v_{i, j} - m)` of an even-order Latin square `L`. -/
def vertExtDiff {m : ℕ} (L : LatinSquare (Fin (2 * m))) (i : Fin (2 * m - 1))
    (j : Fin (2 * m)) : ℤ :=
  ((vertDiff L.toFun i j).val : ℤ) - (m : ℤ)

/-- Definitional unfolding of `vertExtDiff`. -/
lemma vertExtDiff_def {m : ℕ} (L : LatinSquare (Fin (2 * m))) :
    vertExtDiff L = fun i j ↦ ((vertDiff L.toFun i j).val : ℤ) - (m : ℤ) := by rfl

/-- Evaluating `vertExtDiff L i j`. -/
@[simp, grind =] lemma vertExtDiff_apply {m : ℕ} (L : LatinSquare (Fin (2 * m)))
    (i : Fin (2 * m - 1)) (j : Fin (2 * m)) :
    vertExtDiff L i j = ((vertDiff L.toFun i j).val : ℤ) - (m : ℤ) := by rfl

/-- Every vertical extended difference of a Latin square in `MiD (2 * m)` (`m ≥ 2`) lies in
`{-1, 0, 1}`. -/
theorem vertExtDiff_abs_le_one {m : ℕ} (hm : 2 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1)) (j : Fin (2 * m)) :
    |vertExtDiff L i j| ≤ 1 := by
  have hv := ((le_innerDist_iff (by omega) L).mp (mem_MiD_iff.mp hL).ge).2 i j
  have hcd := cyclicDist_eq_half_sub_abs (L ⟨i.val + 1, by omega⟩ j) (L ⟨i.val, by omega⟩ j)
  rw [cyclicDist_comm] at hv
  rw [vertExtDiff_apply, vertDiff_apply]
  have hm1 : (2 * m - 1) / 2 = m - 1 := by omega
  rw [hm1] at hv
  omega

/-- Single-column step relation between vertical extended differences and adjacent row extended
differences for `L ∈ MiD (2 * m)` (`m ≥ 3`). -/
theorem vertExtDiff_step {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1)) (j : Fin (2 * m - 1)) :
    vertExtDiff L i ⟨j.val + 1, by omega⟩ - vertExtDiff L i ⟨j.val, by omega⟩ =
      extDiffRow (L ⟨i.val + 1, by omega⟩) ⟨j.val, by omega⟩ -
        extDiffRow (L ⟨i.val, by omega⟩) ⟨j.val, by omega⟩ := by
  have hcomp := congrArg Fin.val (horizDiff_vertDiff_compatible L.toFun i j)
  simp only [finAddMod_val] at hcomp
  have hv0 := vertExtDiff_abs_le_one (by omega) hL i ⟨j.val, by omega⟩
  have hv1 := vertExtDiff_abs_le_one (by omega) hL i ⟨j.val + 1, by omega⟩
  have hh0 := extDiff_abs_le_one (by omega)
    (isExtDiffRowMiD_row_of_mem_MiD (by omega) hL ⟨i.val, by omega⟩) j
  have hh1 := extDiff_abs_le_one (by omega)
    (isExtDiffRowMiD_row_of_mem_MiD (by omega) hL ⟨i.val + 1, by omega⟩) j
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  rw [vertExtDiff_apply, abs_le] at hv0 hv1
  rw [extDiffRow_of_lt _ _ j.isLt, Fin.eta, hhalf, abs_le] at hh0 hh1
  have heq := eq_of_mod_eq_near_two_mul hm
    (a := (horizDiff L.toFun ⟨i.val, by omega⟩ j).val +
      (vertDiff L.toFun i ⟨j.val + 1, by omega⟩).val)
    (b := (vertDiff L.toFun i ⟨j.val, by omega⟩).val +
      (horizDiff L.toFun ⟨i.val + 1, by omega⟩ j).val)
    (by change _ ≤ (diffRow _ j).val + _; omega)
    (by change (diffRow _ j).val + _ ≤ _; omega)
    (by change _ ≤ _ + (diffRow _ j).val; omega)
    (by change _ + (diffRow _ j).val ≤ _; omega)
    hcomp
  rw [vertExtDiff_apply, vertExtDiff_apply, extDiffRow_of_lt _ _ j.isLt,
    extDiffRow_of_lt _ _ j.isLt, Fin.eta, hhalf]
  change (((vertDiff L.toFun i ⟨j.val + 1, by omega⟩).val : ℤ) - m) -
      (((vertDiff L.toFun i ⟨j.val, by omega⟩).val : ℤ) - m) =
    (((horizDiff L.toFun ⟨i.val + 1, by omega⟩ j).val : ℤ) - m) -
      (((horizDiff L.toFun ⟨i.val, by omega⟩ j).val : ℤ) - m)
  omega

/-- Telescoping identity expressing `vertExtDiff L i j₂ - vertExtDiff L i j₁` as the partial sum of
adjacent row extended differences over `[j₁, j₂)` for `L ∈ MiD (2 * m)` (`m ≥ 3`). -/
theorem vertExtDiff_telescoping {m : ℕ} (hm : 3 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1)) {j₁ j₂ : Fin (2 * m)} (hle : j₁.val ≤ j₂.val) :
    vertExtDiff L i j₂ - vertExtDiff L i j₁ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
        (extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j) :=
  sum_filter_step_eq_sub (vertExtDiff L i)
    (fun j ↦ extDiffRow (L ⟨i.val + 1, by omega⟩) j - extDiffRow (L ⟨i.val, by omega⟩) j)
    (vertExtDiff_step hm hL i) hle

/-- Consecutive vertical extended differences in any column of `L ∈ MiD (2 * m)` never sum to
zero. -/
theorem vertExtDiff_add_succ_ne_zero {m : ℕ} (hm : 2 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) {i : ℕ} (hi : i + 2 < 2 * m) (j : Fin (2 * m)) :
    vertExtDiff L ⟨i, by omega⟩ j + vertExtDiff L ⟨i + 1, by omega⟩ j ≠ 0 := by
  let col : Fin (2 * m) → Fin (2 * m) := fun k ↦ L k j
  have hge := (le_innerDist_iff (by omega) L).mp (mem_MiD_iff.mp hL).ge
  have hnorm := normalize_latinRow_miD hm (L.col_bijective j) fun k ↦ by
    simpa [col, show (2 * m - 1) / 2 = m - 1 by omega] using hge.2 k j
  have hd_col : IsExtDiffRowMiD (extDiffRow col) :=
    ⟨by omega, _, hnorm, extDiffRow_rowAddShift col _⟩
  have hrule := extDiff_rule1 hm hd_col ⟨i, by omega⟩
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  have heq0 : extDiffRow col ⟨i, by omega⟩ = vertExtDiff L ⟨i, by omega⟩ j := by
    rw [extDiffRow_of_lt col ⟨i, by omega⟩ (by dsimp; omega), hhalf]
    rfl
  have heq1 : extDiffRow col ⟨i + 1, by omega⟩ = vertExtDiff L ⟨i + 1, by omega⟩ j := by
    rw [extDiffRow_of_lt col ⟨i + 1, by omega⟩ (by dsimp; omega), hhalf]
    rfl
  dsimp only at hrule
  rwa [heq0, heq1] at hrule

/-- If two consecutive rows of an even-order Latin square have equal extended difference rows, then
the vertical extended difference between them is constant across all columns. -/
theorem vertExtDiff_row_const_of_extDiffRow_eq {m : ℕ} (hm : 1 ≤ m)
    (L : LatinSquare (Fin (2 * m))) (i : Fin (2 * m - 1))
    (h : extDiffRow (L ⟨i.val, by omega⟩) = extDiffRow (L ⟨i.val + 1, by omega⟩))
    (j : Fin (2 * m)) :
    vertExtDiff L i j = vertExtDiff L i ⟨0, by omega⟩ := by
  have hdiff : horizDiff L.toFun ⟨i.val, by omega⟩ = horizDiff L.toFun ⟨i.val + 1, by omega⟩ :=
    (horizDiff_eq_iff_extDiffRow_eq hm (L ⟨i.val, by omega⟩) (L ⟨i.val + 1, by omega⟩)
      (L.row_bijective _) (L.row_bijective _)).mpr h
  have hv := vertDiff_row_const_of_horizDiff_eq L i hdiff j
  simp only [vertExtDiff_apply, hv]

/-- Consecutive rows of any Latin square in `MiD (2 * m)` (`m ≥ 2`) have neighboring extended
difference rows. -/
theorem areNeighbors_row_succ {m : ℕ} (hm : 2 ≤ m) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ MiD (2 * m)) (i : Fin (2 * m - 1)) :
    AreNeighbors (extDiffRow (L ⟨i.val, by omega⟩)) (extDiffRow (L ⟨i.val + 1, by omega⟩)) := by
  have hge := (le_innerDist_iff (by omega) L).mp (mem_MiD_iff.mp hL).ge
  set s₀ := finNegMod (2 * m) (L ⟨i.val, by omega⟩ ⟨0, by omega⟩)
  set s₁ := finNegMod (2 * m) (L ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
  set r₁ := rowAddShift (L ⟨i.val, by omega⟩) s₀
  set r₂ := rowAddShift (L ⟨i.val + 1, by omega⟩) s₁
  set s := finSubMod (2 * m) s₀ s₁
  have hr₁ : IsNormalMiDRow (by omega) r₁ :=
    normalize_latinRow_miD hm (L.row_bijective _) fun j ↦ by
      simpa [show (2 * m - 1) / 2 = m - 1 by omega] using hge.1 ⟨i.val, by omega⟩ j
  have hr₂ : IsNormalMiDRow (by omega) r₂ :=
    normalize_latinRow_miD hm (L.row_bijective _) fun j ↦ by
      simpa [show (2 * m - 1) / 2 = m - 1 by omega] using hge.1 ⟨i.val + 1, by omega⟩ j
  have hshift : ∀ j : Fin (2 * m),
      rowAddShift r₂ s j = rowAddShift (L ⟨i.val + 1, by omega⟩) s₀ j := fun j ↦ by
    simp only [r₂, s, rowAddShift_apply, finAddMod_assoc]
    rw [finAddMod_comm (2 * m) s₁ (finSubMod (2 * m) s₀ s₁), finAddMod_finSubMod_cancel]
  refine ⟨by omega, r₁, r₂, s, hr₁, hr₂,
    extDiffRow_rowAddShift _ _, extDiffRow_rowAddShift _ _, ?_, ?_⟩
  · refine ⟨fun a ↦ ?_, fun j a₁ a₂ ha ↦ ?_⟩
    · fin_cases a
      · exact hr₁.1.1.injective
      · intro x y hxy
        simp only [one_ne_zero, ↓reduceIte, hshift, rowAddShift_apply] at hxy
        exact (L.row_bijective _).injective (finAddMod_right_cancel hxy)
    · fin_cases a₁ <;> fin_cases a₂
      · rfl
      · simp only [↓reduceIte, one_ne_zero, r₁, hshift, rowAddShift_apply] at ha
        have hcol := (L.col_bijective j).injective (finAddMod_right_cancel ha)
        simp only [Fin.ext_iff] at hcol
        omega
      · simp only [↓reduceIte, one_ne_zero, r₁, hshift, rowAddShift_apply] at ha
        have hcol := (L.col_bijective j).injective (finAddMod_right_cancel ha)
        simp only [Fin.ext_iff] at hcol
        omega
      · rfl
  · rw [le_rectInnerDist_two_iff (by omega)]
    have hrow0 : (fun j ↦ if (0 : Fin 2).val = 0 then r₁ j else rowAddShift r₂ s j) = r₁ := rfl
    have hrow1 : (fun j ↦ if (1 : Fin 2).val = 0 then r₁ j else rowAddShift r₂ s j) =
        rowAddShift r₂ s := by ext j; simp
    rw [hrow0, hrow1, hr₁.2, rowInnerDist_rowAddShift, hr₂.2]
    refine ⟨le_rfl, le_rfl, fun j ↦ ?_⟩
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, r₁, hshift, rowAddShift_apply,
      cyclicDist_finAddMod_right]
    exact hge.2 i j

end RowAndVerticalExtDiff

/-! ### Algebraic Characterization of Neighboring Extended Difference Rows -/

section AlgebraicNeighbors

/-- Left projection from `AreNeighbors d₁ d₂` to `IsExtDiffRowMiD d₁`. -/
theorem AreNeighbors.isExtDiffRowMiD_left {n : ℕ} {d₁ d₂ : Fin n → ℤ}
    (h : AreNeighbors d₁ d₂) : IsExtDiffRowMiD d₁ := by
  obtain ⟨hn, r₁, _, _, hr₁, _, hd₁, _, _, _⟩ := h
  exact ⟨hn, r₁, hr₁, hd₁⟩

/-- Right projection from `AreNeighbors d₁ d₂` to `IsExtDiffRowMiD d₂`. -/
theorem AreNeighbors.isExtDiffRowMiD_right {n : ℕ} {d₁ d₂ : Fin n → ℤ}
    (h : AreNeighbors d₁ d₂) : IsExtDiffRowMiD d₂ := by
  obtain ⟨hn, _, r₂, _, _, hr₂, _, hd₂, _, _⟩ := h
  exact ⟨hn, r₂, hr₂, hd₂⟩

/-- Algebraic characterization of `AreNeighbors` for even order `2 * m` (`m ≥ 3`): two extended
difference rows of maximum inner distance are neighbors if and only if there exists a sequence
`δ : Fin (2 * m) → ℤ` in `{-1, 0, 1}` satisfying `δ (j + 1) - δ j = d₂ j - d₁ j` across all
`j < 2 * m - 1`. -/
theorem areNeighbors_iff_exists_vertExt {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (hd₁ : IsExtDiffRowMiD d₁) (hd₂ : IsExtDiffRowMiD d₂) :
    AreNeighbors d₁ d₂ ↔
      ∃ δ : Fin (2 * m) → ℤ,
        (∀ j, |δ j| ≤ 1) ∧
          ∀ j : Fin (2 * m - 1),
            δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ =
              d₂ ⟨j.val, by omega⟩ - d₁ ⟨j.val, by omega⟩ := by
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  constructor
  · rintro ⟨_, r₁, r₂, s, hr₁, hr₂, rfl, rfl, _, hdist⟩
    set r₂' := rowAddShift r₂ s
    let R : Fin 2 → Fin (2 * m) → Fin (2 * m) :=
      fun i j ↦ if i.val = 0 then r₁ j else r₂' j
    let δ : Fin (2 * m) → ℤ :=
      fun j ↦ ((finSubMod (2 * m) (r₂' j) (r₁ j)).val : ℤ) - (m : ℤ)
    have hdist' := (le_rectInnerDist_two_iff (by omega : 2 ≤ 2 * m) R).mp hdist
    have hδ_bnd : ∀ j : Fin (2 * m), |δ j| ≤ 1 := by
      intro j
      have hv := hdist'.2.2 j
      simp only [R, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hv
      have hcd := cyclicDist_eq_half_sub_abs (r₂' j) (r₁ j)
      rw [cyclicDist_comm, show (2 * m - 1) / 2 = m - 1 by omega] at hv
      dsimp only [δ]
      omega
    refine ⟨δ, hδ_bnd, fun j ↦ ?_⟩
    have hcomp := congrArg Fin.val (horizDiff_vertDiff_compatible R ⟨0, by omega⟩ j)
    have hR0 : horizDiff R ⟨0, by omega⟩ j = diffRow r₁ j := rfl
    have hR1 : horizDiff R ⟨1, by omega⟩ j = diffRow r₂ j := by
      simp [R, horizDiff_apply, diffRow_apply, r₂', rowAddShift_apply]
    have hV : ∀ c : Fin (2 * m), vertDiff R ⟨0, by omega⟩ c = finSubMod (2 * m) (r₂' c) (r₁ c) :=
      fun c ↦ by simp [R, vertDiff_apply]
    rw [hR0, hR1, hV, hV] at hcomp
    simp only [finAddMod_val] at hcomp
    have hh1 := ((isNormalMiDRow_even_iff (by omega)).mp hr₁).2 j
    have hh2 := ((isNormalMiDRow_even_iff (by omega)).mp hr₂).2 j
    have hb0 := hδ_bnd ⟨j.val, by omega⟩
    have hb1 := hδ_bnd ⟨j.val + 1, by omega⟩
    rw [extDiffRow_of_lt _ _ j.isLt, Fin.eta, hhalf, abs_le] at hh1 hh2
    dsimp only [δ] at hb0 hb1
    rw [abs_le] at hb0 hb1
    have heq := eq_of_mod_eq_near_two_mul hm
      (by omega) (by omega) (by omega) (by omega) hcomp
    rw [extDiffRow_of_lt _ _ j.isLt, extDiffRow_of_lt _ _ j.isLt, Fin.eta, hhalf]
    dsimp only [δ]
    omega
  · rintro ⟨δ, hδ_bnd, hδ_step⟩
    obtain ⟨_, r₁, hr₁, rfl⟩ := hd₁
    obtain ⟨_, r₂, hr₂, rfl⟩ := hd₂
    have hb0 := abs_le.mp (hδ_bnd ⟨0, by omega⟩)
    set s : Fin (2 * m) := ⟨Int.toNat ((m : ℤ) + δ ⟨0, by omega⟩), by omega⟩
    set r₂' := rowAddShift r₂ s
    let R : Fin 2 → Fin (2 * m) → Fin (2 * m) :=
      fun i j ↦ if i.val = 0 then r₁ j else r₂' j
    have hcol_val : ∀ (k : ℕ) (hk : k < 2 * m),
        ((finSubMod (2 * m) (r₂' ⟨k, hk⟩) (r₁ ⟨k, hk⟩)).val : ℤ) =
          (m : ℤ) + δ ⟨k, hk⟩ := by
      intro k hk
      induction k with
      | zero =>
        have h1 : r₁ ⟨0, hk⟩ = ⟨0, by omega⟩ := hr₁.1.2
        have h2 : r₂ ⟨0, hk⟩ = ⟨0, by omega⟩ := hr₂.1.2
        simp only [r₂', rowAddShift_apply, h1, h2, zero_finAddMod, finSubMod_zero, s]
        omega
      | succ t ih =>
        have ht : t < 2 * m - 1 := by omega
        have iht := ih (by omega)
        have hcomp := horizDiff_vertDiff_compatible R ⟨0, by omega⟩ ⟨t, ht⟩
        have hR0 : horizDiff R ⟨0, by omega⟩ ⟨t, ht⟩ = diffRow r₁ ⟨t, ht⟩ := rfl
        have hR1 : horizDiff R ⟨1, by omega⟩ ⟨t, ht⟩ = diffRow r₂ ⟨t, ht⟩ := by
          simp [R, horizDiff_apply, diffRow_apply, r₂', rowAddShift_apply]
        have hV0 : vertDiff R ⟨0, by omega⟩ ⟨t, by omega⟩ =
            finSubMod (2 * m) (r₂' ⟨t, by omega⟩) (r₁ ⟨t, by omega⟩) := by
          simp [R, vertDiff_apply]
        have hV1 : vertDiff R ⟨0, by omega⟩ ⟨t + 1, hk⟩ =
            finSubMod (2 * m) (r₂' ⟨t + 1, hk⟩) (r₁ ⟨t + 1, hk⟩) := by
          simp [R, vertDiff_apply]
        rw [hR0, hR1, hV0, hV1] at hcomp
        have hbt1 := abs_le.mp (hδ_bnd ⟨t + 1, hk⟩)
        let w : Fin (2 * m) := ⟨Int.toNat ((m : ℤ) + δ ⟨t + 1, hk⟩), by omega⟩
        have hw_coe : (w.val : ℤ) = (m : ℤ) + δ ⟨t + 1, hk⟩ := by dsimp [w]; omega
        have hh1 : ((diffRow r₁ ⟨t, ht⟩).val : ℤ) =
            (m : ℤ) + extDiffRow r₁ ⟨t, by omega⟩ := by
          rw [extDiffRow_of_lt _ _ ht, hhalf]; ring
        have hh2 : ((diffRow r₂ ⟨t, ht⟩).val : ℤ) =
            (m : ℤ) + extDiffRow r₂ ⟨t, by omega⟩ := by
          rw [extDiffRow_of_lt _ _ ht, hhalf]; ring
        have hstep_t := hδ_step ⟨t, ht⟩
        dsimp only at hstep_t
        have hsum_nat : (diffRow r₁ ⟨t, ht⟩).val + w.val =
            (finSubMod (2 * m) (r₂' ⟨t, by omega⟩) (r₁ ⟨t, by omega⟩)).val +
              (diffRow r₂ ⟨t, ht⟩).val := by
          apply Int.natCast_inj.mp
          push_cast
          rw [hh1, hw_coe, iht, hh2]
          omega
        have hmod_eq : finAddMod (2 * m) (diffRow r₁ ⟨t, ht⟩) w =
            finAddMod (2 * m) (finSubMod (2 * m) (r₂' ⟨t, by omega⟩) (r₁ ⟨t, by omega⟩))
              (diffRow r₂ ⟨t, ht⟩) := by
          ext; simp only [finAddMod_val, hsum_nat]
        have hv_eq : finSubMod (2 * m) (r₂' ⟨t + 1, hk⟩) (r₁ ⟨t + 1, hk⟩) = w :=
          finAddMod_left_cancel (hcomp.trans hmod_eq.symm)
        rw [hv_eq, hw_coe]
    refine ⟨by omega, r₁, r₂, s, hr₁, hr₂, rfl, rfl, ?_, ?_⟩
    · refine ⟨fun i ↦ ?_, fun j a₁ a₂ ha ↦ ?_⟩
      · fin_cases i
        · exact hr₁.1.1.injective
        · intro x y hxy
          simp only [one_ne_zero, ↓reduceIte, rowAddShift_apply] at hxy
          exact hr₂.1.1.injective (finAddMod_right_cancel hxy)
      · have hj_val := hcol_val j.val j.isLt
        have hbj := abs_le.mp (hδ_bnd j)
        fin_cases a₁ <;> fin_cases a₂
        · rfl
        · simp only [↓reduceIte, one_ne_zero] at ha
          change r₁ j = r₂' j at ha
          have h0 : (finSubMod (2 * m) (r₂' j) (r₁ j)).val = 0 := by
            rw [ha]; exact finSubMod_self _
          rw [Fin.eta] at hj_val
          omega
        · simp only [↓reduceIte, one_ne_zero] at ha
          change r₂' j = r₁ j at ha
          have h0 : (finSubMod (2 * m) (r₂' j) (r₁ j)).val = 0 := by
            rw [ha]; exact finSubMod_self _
          rw [Fin.eta] at hj_val
          omega
        · rfl
    · rw [le_rectInnerDist_two_iff (by omega)]
      have hrow0 : (fun j ↦ if (0 : Fin 2).val = 0 then r₁ j else rowAddShift r₂ s j) = r₁ := rfl
      have hrow1 : (fun j ↦ if (1 : Fin 2).val = 0 then r₁ j else rowAddShift r₂ s j) =
          rowAddShift r₂ s := by ext j; simp
      rw [hrow0, hrow1, hr₁.2, rowInnerDist_rowAddShift, hr₂.2]
      refine ⟨le_rfl, le_rfl, fun j ↦ ?_⟩
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      change (2 * m - 1) / 2 ≤ cyclicDist (2 * m) (r₁ j) (r₂' j)
      have hj_val := hcol_val j.val j.isLt
      rw [Fin.eta] at hj_val
      have hcd := cyclicDist_eq_half_sub_abs (r₂' j) (r₁ j)
      rw [hj_val, add_sub_cancel_left] at hcd
      rw [cyclicDist_comm, show (2 * m - 1) / 2 = m - 1 by omega]
      have hbj := hδ_bnd j
      omega

/-- Every maximum-inner-distance extended difference row of even order `2 * m` (`m ≥ 3`) is its own
neighbor. -/
theorem areNeighbors_self {m : ℕ} (hm : 3 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) : AreNeighbors d d := by
  rw [areNeighbors_iff_exists_vertExt hm hd hd]
  exact ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ ↦ by simp⟩

end AlgebraicNeighbors

/-! ### Adjacent Difference Sums and Tail Bounds -/

section AdjSumBounds

/-- For neighboring extended difference rows `d₁, d₂` of even order `2 * m` (`m ≥ 3`), every
half-open partial sum `∑_{j₁ ≤ j < j₂} (d₂ j - d₁ j)` has absolute value at most `2`. -/
theorem adj_sum_abs_le_two {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) {j₁ j₂ : Fin (2 * m)} (hle : j₁.val ≤ j₂.val) :
    |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (d₂ j - d₁ j) : ℤ)| ≤ 2 := by
  obtain ⟨δ, hδ_bnd, hδ_step⟩ :=
    (areNeighbors_iff_exists_vertExt hm h.isExtDiffRowMiD_left h.isExtDiffRowMiD_right).mp h
  have htel := sum_filter_step_eq_sub δ (fun j ↦ d₂ j - d₁ j) hδ_step hle
  rw [← htel]
  have hb1 := abs_le.mp (hδ_bnd j₁)
  have hb2 := abs_le.mp (hδ_bnd j₂)
  rw [abs_le]
  omega

/-- Closed-interval partial-sum bound for neighboring extended difference rows of even order
`2 * m` (`m ≥ 3`): for `j₁ ≤ j₂ < 2 * m - 1`, `|∑_{j₁ ≤ j ≤ j₂} (d₂ j - d₁ j)| ≤ 2`. -/
theorem adj_sum_Icc_abs_le_two {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) {j₁ j₂ : Fin (2 * m)} (hle : j₁.val ≤ j₂.val)
    (hj₂ : j₂.val < 2 * m - 1) :
    |(∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val ≤ j₂.val),
      (d₂ j - d₁ j) : ℤ)| ≤ 2 := by
  let j₂' : Fin (2 * m) := ⟨j₂.val + 1, by omega⟩
  have hle' : j₁.val ≤ j₂'.val := Nat.le_succ_of_le hle
  have hflt : Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val ≤ j₂.val) =
      Finset.univ.filter (fun j : Fin (2 * m) ↦ j₁.val ≤ j.val ∧ j.val < j₂'.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₂']
    omega
  rw [hflt]
  exact adj_sum_abs_le_two hm h hle'

/-- Tail entry relation for neighboring extended difference rows `d₁, d₂` of even order `2 * m`
(`m ≥ 3`): either their final entries differ by at most `2`, or `|d₁ (2 * m - 1)| = m - 1` and
`d₂ (2 * m - 1) = -d₁ (2 * m - 1)`. -/
theorem adj_tail_diff {m : ℕ} (hm : 3 ≤ m) {d₁ d₂ : Fin (2 * m) → ℤ}
    (h : AreNeighbors d₁ d₂) :
    |d₂ ⟨2 * m - 1, by omega⟩ - d₁ ⟨2 * m - 1, by omega⟩| ≤ 2 ∨
      (|d₁ ⟨2 * m - 1, by omega⟩| = (m : ℤ) - 1 ∧
        d₂ ⟨2 * m - 1, by omega⟩ = -d₁ ⟨2 * m - 1, by omega⟩) := by
  have hd₁ := (isExtDiffRowMiD_iff_spec (by omega) d₁).mp h.isExtDiffRowMiD_left
  have hd₂ := (isExtDiffRowMiD_iff_spec (by omega) d₂).mp h.isExtDiffRowMiD_right
  have hb₁ := hd₁.2.1
  have hb₂ := hd₂.2.1
  have hs₁ := hd₁.2.2.1
  have hs₂ := hd₂.2.2.1
  rw [sum_fin_split_tail (by omega)] at hs₁ hs₂
  set S := Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < 2 * m - 1)
  set Δ : ℤ := ∑ j ∈ S, (d₂ j - d₁ j)
  set h₁ : ℤ := d₁ ⟨2 * m - 1, by omega⟩
  set h₂ : ℤ := d₂ ⟨2 * m - 1, by omega⟩
  have hΔ : |Δ| ≤ 2 :=
    adj_sum_abs_le_two hm h (j₁ := ⟨0, by omega⟩) (j₂ := ⟨2 * m - 1, by omega⟩) (by dsimp; omega)
  have hΔ_sub : Δ = (∑ j ∈ S, d₂ j) - (∑ j ∈ S, d₁ j) := Finset.sum_sub_distrib _ _
  have hdvd : ((2 * m : ℕ) : ℤ) ∣ (Δ + (h₂ - h₁)) := by
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hs₂.trans hs₁.symm)
    have hrew : (∑ j ∈ S, d₂ j + h₂) - (∑ j ∈ S, d₁ j + h₁) = Δ + (h₂ - h₁) := by
      rw [hΔ_sub]; ring
    rw [hrew] at hmod
    exact Int.dvd_of_emod_eq_zero hmod
  rw [abs_le] at hΔ
  have hcases := int_dvd_cases_of_le (N := ((2 * m : ℕ) : ℤ)) (by omega)
    (by omega) (by omega) hdvd
  rcases hcases with hneg | hzero | hpos
  · right
    have hh1 : h₁ = (m : ℤ) - 1 := by omega
    have hh2 : h₂ = 1 - (m : ℤ) := by omega
    refine ⟨?_, by omega⟩
    rw [hh1, abs_of_nonneg (by omega)]
  · left
    rw [abs_le]
    omega
  · right
    have hh1 : h₁ = 1 - (m : ℤ) := by omega
    have hh2 : h₂ = (m : ℤ) - 1 := by omega
    refine ⟨?_, by omega⟩
    rw [hh1, abs_of_nonpos (by omega)]
    omega

end AdjSumBounds

/-! ### Row Flip, Column Flip, and Distance Conjugation Symmetries -/

section SquareSymmetries

private def finRevPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

/-- Reversing the order of rows of a Latin square: `(flipRows L) i j = L (n - 1 - i) j`. -/
def flipRows {n : ℕ} (L : LatinSquare (Fin n)) : LatinSquare (Fin n) where
  toFun i j := L ⟨n - 1 - i.val, by omega⟩ j
  row_bijective i := L.row_bijective ⟨n - 1 - i.val, by omega⟩
  col_bijective j := (L.col_bijective j).comp (finRevPerm n).bijective

/-- Definitional unfolding of `flipRows` on entries. -/
lemma flipRows_def {n : ℕ} (L : LatinSquare (Fin n)) :
    (flipRows L).toFun = fun i j ↦ L ⟨n - 1 - i.val, by omega⟩ j := by rfl

/-- Evaluating `flipRows L` at `(i, j)`. -/
@[simp, grind =] lemma flipRows_apply {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    flipRows L i j = L ⟨n - 1 - i.val, by omega⟩ j := by rfl

/-- `flipRows` is an involution. -/
@[simp] theorem flipRows_flipRows {n : ℕ} (L : LatinSquare (Fin n)) :
    flipRows (flipRows L) = L := by
  apply LatinSquare.ext
  intro i j
  simp only [flipRows_apply]
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma le_innerDist_flipRows {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist L ≤ innerDist (flipRows L) := by
  by_cases hn : 2 ≤ n
  · rw [le_innerDist_iff hn]
    have hL := (le_innerDist_iff hn L).mp le_rfl
    refine ⟨fun i j ↦ hL.1 ⟨n - 1 - i.val, by omega⟩ j, fun i j ↦ ?_⟩
    simp only [flipRows_apply]
    have hi := i.isLt
    have h1 : (⟨n - 1 - i.val, by omega⟩ : Fin n) = ⟨(n - 2 - i.val) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨n - 1 - (i.val + 1), by omega⟩ : Fin n) = ⟨n - 2 - i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, cyclicDist_comm]
    exact hL.2 ⟨n - 2 - i.val, by omega⟩ j
  · have hnot : ¬ (rectAdjPairs n n).Nonempty := by
      rw [rectAdjPairs_nonempty_iff]; omega
    simp [innerDist_def, rectInnerDist_def, hnot]

/-- Reversing rows preserves `innerDist`. -/
@[simp] theorem innerDist_flipRows {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist (flipRows L) = innerDist L :=
  le_antisymm (by simpa using le_innerDist_flipRows (flipRows L)) (le_innerDist_flipRows L)

/-- Reversing rows preserves membership in `MiD n`. -/
theorem mem_MiD_flipRows_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    flipRows L ∈ MiD n ↔ L ∈ MiD n := by
  simp [mem_MiD_iff, innerDist_flipRows]

/-- Reversing rows preserves `IsRowProduct`. -/
theorem isRowProduct_flipRows_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsRowProduct (flipRows L) ↔ IsRowProduct L := by
  rw [isRowProduct_iff, isRowProduct_iff]
  have hrow : ∀ (M : LatinSquare (Fin n)) (i : Fin n),
      horizDiff (flipRows M).toFun i = horizDiff M.toFun ⟨n - 1 - i.val, by omega⟩ :=
    fun _ _ ↦ by rfl
  refine ⟨fun h i₁ i₂ ↦ ?_, fun h i₁ i₂ ↦ by rw [hrow, hrow]; exact h _ _⟩
  have h' := h ⟨n - 1 - i₁.val, by omega⟩ ⟨n - 1 - i₂.val, by omega⟩
  rw [hrow, hrow] at h'
  have he₁ : (⟨n - 1 - (n - 1 - i₁.val), by omega⟩ : Fin n) = i₁ := Fin.ext (by dsimp; omega)
  have he₂ : (⟨n - 1 - (n - 1 - i₂.val), by omega⟩ : Fin n) = i₂ := Fin.ext (by dsimp; omega)
  rwa [he₁, he₂] at h'

/-- `flipRows L` is circulant if and only if `L` is back-circulant. -/
theorem isCirculant_flipRows_iff_isBackCirculant {n : ℕ} {L : LatinSquare (Fin n)} :
    IsCirculant (flipRows L) ↔ IsBackCirculant L := by
  rw [isCirculant_iff, isBackCirculant_iff]
  constructor
  · intro h i j
    have hi := i.isLt
    have h' := h ⟨n - 2 - i.val, by omega⟩ j
    simp only [flipRows_apply] at h'
    have he₁ : (⟨n - 1 - ((n - 2 - i.val) + 1), by omega⟩ : Fin n) = ⟨i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have he₂ : (⟨n - 1 - (n - 2 - i.val), by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [he₁, he₂] at h'
    exact h'.symm
  · intro h i j
    have hi := i.isLt
    have h' := h ⟨n - 2 - i.val, by omega⟩ j
    simp only [flipRows_apply]
    have he₁ : (⟨n - 1 - (i.val + 1), by omega⟩ : Fin n) = ⟨n - 2 - i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have he₂ : (⟨n - 1 - i.val, by omega⟩ : Fin n) = ⟨(n - 2 - i.val) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [he₁, he₂]
    exact h'.symm

/-- `flipRows L` is back-circulant if and only if `L` is circulant. -/
theorem isBackCirculant_flipRows_iff_isCirculant {n : ℕ} {L : LatinSquare (Fin n)} :
    IsBackCirculant (flipRows L) ↔ IsCirculant L := by
  rw [← isCirculant_flipRows_iff_isBackCirculant, flipRows_flipRows]

/-- Extended difference row of row `i` of `flipRows L`. -/
@[simp] theorem extDiffRow_flipRows {n : ℕ} (L : LatinSquare (Fin n)) (i : Fin n) :
    extDiffRow (flipRows L i) = extDiffRow (L ⟨n - 1 - i.val, by omega⟩) := by rfl

/-- Reversing the order of columns of a Latin square: `(flipCols L) i j = L i (n - 1 - j)`. -/
def flipCols {n : ℕ} (L : LatinSquare (Fin n)) : LatinSquare (Fin n) where
  toFun i j := L i ⟨n - 1 - j.val, by omega⟩
  row_bijective i := (L.row_bijective i).comp (finRevPerm n).bijective
  col_bijective j := L.col_bijective ⟨n - 1 - j.val, by omega⟩

/-- Definitional unfolding of `flipCols` on entries. -/
lemma flipCols_def {n : ℕ} (L : LatinSquare (Fin n)) :
    (flipCols L).toFun = fun i j ↦ L i ⟨n - 1 - j.val, by omega⟩ := by rfl

/-- Evaluating `flipCols L` at `(i, j)`. -/
@[simp, grind =] lemma flipCols_apply {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    flipCols L i j = L i ⟨n - 1 - j.val, by omega⟩ := by rfl

/-- `flipCols` is an involution. -/
@[simp] theorem flipCols_flipCols {n : ℕ} (L : LatinSquare (Fin n)) :
    flipCols (flipCols L) = L := by
  apply LatinSquare.ext
  intro i j
  simp only [flipCols_apply]
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma le_innerDist_flipCols {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist L ≤ innerDist (flipCols L) := by
  by_cases hn : 2 ≤ n
  · rw [le_innerDist_iff hn]
    have hL := (le_innerDist_iff hn L).mp le_rfl
    refine ⟨fun i j ↦ ?_, fun i j ↦ hL.2 i ⟨n - 1 - j.val, by omega⟩⟩
    simp only [flipCols_apply]
    have hj := j.isLt
    have h1 : (⟨n - 1 - j.val, by omega⟩ : Fin n) = ⟨(n - 2 - j.val) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨n - 1 - (j.val + 1), by omega⟩ : Fin n) = ⟨n - 2 - j.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, cyclicDist_comm]
    exact hL.1 i ⟨n - 2 - j.val, by omega⟩
  · have hnot : ¬ (rectAdjPairs n n).Nonempty := by
      rw [rectAdjPairs_nonempty_iff]; omega
    simp [innerDist_def, rectInnerDist_def, hnot]

/-- Reversing columns preserves `innerDist`. -/
@[simp] theorem innerDist_flipCols {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist (flipCols L) = innerDist L :=
  le_antisymm (by simpa using le_innerDist_flipCols (flipCols L)) (le_innerDist_flipCols L)

/-- Reversing columns preserves membership in `MiD n`. -/
theorem mem_MiD_flipCols_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    flipCols L ∈ MiD n ↔ L ∈ MiD n := by
  simp [mem_MiD_iff, innerDist_flipCols]

private lemma horizDiff_flipCols_apply {n : ℕ} (L : LatinSquare (Fin n)) (i : Fin n)
    (j : Fin (n - 1)) :
    horizDiff (flipCols L).toFun i j =
      finNegMod n (horizDiff L.toFun i ⟨n - 2 - j.val, by omega⟩) := by
  have hj := j.isLt
  simp only [horizDiff_apply, flipCols_apply]
  have h1 : (⟨n - 1 - (j.val + 1), by omega⟩ : Fin n) = ⟨n - 2 - j.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨n - 1 - j.val, by omega⟩ : Fin n) = ⟨(n - 2 - j.val) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2, finNegMod_finSubMod]

/-- Reversing columns preserves `IsRowProduct`. -/
theorem isRowProduct_flipCols_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsRowProduct (flipCols L) ↔ IsRowProduct L := by
  have himp : ∀ M : LatinSquare (Fin n), IsRowProduct M → IsRowProduct (flipCols M) := by
    intro M hM i₁ i₂
    ext j
    rw [horizDiff_flipCols_apply, horizDiff_flipCols_apply, hM i₁ i₂]
  exact ⟨fun h ↦ flipCols_flipCols L ▸ himp (flipCols L) h, himp L⟩

private lemma colFlip_succ_mod {n : ℕ} (j : Fin n) :
    ((n - 1 - (j.val + 1) % n) + 1) % n = n - 1 - j.val := by
  have hj := j.isLt
  by_cases hlt : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt, show n - 1 - (j.val + 1) + 1 = n - 1 - j.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · have hjn : j.val + 1 = n := by omega
    rw [hjn, Nat.mod_self, Nat.sub_zero, show n - 1 + 1 = n by omega, Nat.mod_self]
    omega

/-- `flipCols L` is circulant if and only if `L` is back-circulant. -/
theorem isCirculant_flipCols_iff_isBackCirculant {n : ℕ} {L : LatinSquare (Fin n)} :
    IsCirculant (flipCols L) ↔ IsBackCirculant L := by
  rw [isCirculant_iff, isBackCirculant_iff]
  constructor
  · intro h i j
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    let k : Fin n := ⟨n - 1 - (j.val + 1) % n, by have := Nat.mod_lt (j.val + 1) hn; omega⟩
    have h' := h i k
    simp only [flipCols_apply] at h'
    have hk1 : (⟨n - 1 - (k.val + 1) % n, by omega⟩ : Fin n) = j := by
      ext; dsimp [k]; rw [colFlip_succ_mod j]; omega
    have hk2 : (⟨n - 1 - k.val, by omega⟩ : Fin n) = ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      ext; dsimp [k]; have := Nat.mod_lt (j.val + 1) hn; omega
    rwa [hk1, hk2] at h'
  · intro h i j
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    let k : Fin n := ⟨n - 1 - (j.val + 1) % n, by have := Nat.mod_lt (j.val + 1) hn; omega⟩
    have h' := h i k
    simp only [flipCols_apply]
    have hk : (⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨n - 1 - j.val, by omega⟩ := by
      ext; dsimp [k]; exact colFlip_succ_mod j
    rwa [hk] at h'

/-- `flipCols L` is back-circulant if and only if `L` is circulant. -/
theorem isBackCirculant_flipCols_iff_isCirculant {n : ℕ} {L : LatinSquare (Fin n)} :
    IsBackCirculant (flipCols L) ↔ IsCirculant L := by
  rw [← isCirculant_flipCols_iff_isBackCirculant, flipCols_flipCols]

/-- Reversing the columns of an even-order Latin square reverses and negates the extended
difference row of every row. -/
@[simp] theorem extDiffRow_flipCols {m : ℕ} (hm : 1 ≤ m) (L : LatinSquare (Fin (2 * m)))
    (i : Fin (2 * m)) :
    extDiffRow (flipCols L i) = extDiffNeg (extDiffRev (extDiffRow (L i))) := by
  set r := rowAddShift (L i) (finNegMod (2 * m) (L i ⟨0, by omega⟩))
  have hr_lat : IsLatinRow r := (addPerm (2 * m) _).bijective.comp (L.row_bijective i)
  have hr0 : r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    simp only [r, rowAddShift_apply, ← finSubMod_eq_finAddMod_finNegMod]
    exact Fin.ext (finSubMod_self _)
  have hshift : rowAddShift (flipCols L i) (finNegMod (2 * m) (L i ⟨2 * m - 1, by omega⟩)) =
      rowNeg (rowRev (by omega) r) := by
    funext j
    rw [rowAddShift_apply, flipCols_apply, rowNeg_apply, rowRev_apply, finNegMod_finSubMod,
      ← finSubMod_eq_finAddMod_finNegMod]
    simp only [r, rowAddShift_apply, finSubMod_finAddMod_right]
  calc extDiffRow (flipCols L i)
    _ = extDiffRow (rowAddShift (flipCols L i) (finNegMod (2 * m) (L i ⟨2 * m - 1, by omega⟩))) :=
      (extDiffRow_rowAddShift _ _).symm
    _ = extDiffRow (rowNeg (rowRev (by omega) r)) := by rw [hshift]
    _ = extDiffNeg (extDiffRow (rowRev (by omega) r)) :=
      extDiffRow_rowNeg (by omega) (isNormalRow_rowRev (by omega) hr_lat).1
    _ = extDiffNeg (extDiffRev (extDiffRow r)) := by rw [extDiffRow_rowRev (by omega) hr0]
    _ = extDiffNeg (extDiffRev (extDiffRow (L i))) := by rw [extDiffRow_rowAddShift]

/-- Distance conjugation preserves membership in `MiD n`. -/
theorem mem_MiD_distConjugate_iff {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)} :
    distConjugate hn L ∈ MiD n ↔ L ∈ MiD n := by
  simp [mem_MiD_iff, innerDist_distConjugate]

/-- Distance conjugation preserves `IsRowProduct`. -/
theorem isRowProduct_distConjugate_iff {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)} :
    IsRowProduct (distConjugate hn L) ↔ IsRowProduct L := by
  have himp : ∀ M : LatinSquare (Fin n), IsRowProduct M → IsRowProduct (distConjugate hn M) := by
    intro M hM i₁ i₂
    ext j
    rw [horizDiff_distConjugate, horizDiff_distConjugate, hM i₁ i₂]
  exact ⟨fun h ↦ distConjugate_distConjugate hn L ▸ himp (distConjugate hn L) h, himp L⟩

/-- Distance conjugation preserves `IsCirculant`. -/
theorem isCirculant_distConjugate_iff {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)} :
    IsCirculant (distConjugate hn L) ↔ IsCirculant L := by
  rw [isCirculant_iff, isCirculant_iff]
  refine ⟨fun h i j ↦ (distConjPerm (L ⟨0, hn⟩ ⟨0, hn⟩)).injective (h i j),
    fun h i j ↦ congrArg (distConjPerm (L ⟨0, hn⟩ ⟨0, hn⟩)) (h i j)⟩

/-- Distance conjugation preserves `IsBackCirculant`. -/
theorem isBackCirculant_distConjugate_iff {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)} :
    IsBackCirculant (distConjugate hn L) ↔ IsBackCirculant L := by
  rw [isBackCirculant_iff, isBackCirculant_iff]
  refine ⟨fun h i j ↦ (distConjPerm (L ⟨0, hn⟩ ⟨0, hn⟩)).injective (h i j),
    fun h i j ↦ congrArg (distConjPerm (L ⟨0, hn⟩ ⟨0, hn⟩)) (h i j)⟩

/-- Distance conjugation negates the extended difference row of every row of an even-order Latin
square. -/
@[simp] theorem extDiffRow_distConjugate {m : ℕ} (hm : 1 ≤ m) (L : LatinSquare (Fin (2 * m)))
    (i : Fin (2 * m)) :
    extDiffRow (distConjugate (by omega) L i) = extDiffNeg (extDiffRow (L i)) := by
  set c := finAddMod (2 * m) (L ⟨0, by omega⟩ ⟨0, by omega⟩) (L ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hrow : distConjugate (by omega) L i = rowAddShift (rowNeg (L i)) c := by
    ext j
    simp only [distConjugate_apply, rowAddShift_apply, rowNeg_apply,
      finSubMod_eq_finAddMod_finNegMod, finAddMod_comm, c]
  rw [hrow, extDiffRow_rowAddShift, extDiffRow_rowNeg (by omega) (L.row_bijective i)]

end SquareSymmetries

end Papers.arxiv_2112_13912
