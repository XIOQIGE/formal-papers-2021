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

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Circulant, Back-Circulant, and Row-Product Counts of Maximum Inner Distance

Lean 4 formalization of Corollaries 3.4 and 3.5 of Section 3.2 of Omar Aceval Garcia, *On the
Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`):

- Exact counts of normal (`m_{1,1} = 1`) and total circulant and back-circulant Latin squares of
  maximum inner distance (`natCard_normal_circulant_MiD`, `natCard_circulant_MiD`,
  `natCard_normal_backCirculant_MiD`, `natCard_backCirculant_MiD`), together with the `n = 6`
  counterexample to omitting the normal qualifier in Corollary 3.4
  (`corol_circulant_count_counterexample`).
- Exact classification and enumeration of maximum-inner-distance circulants and back-circulants
  that are simultaneously row products (`circulant_inter_rowProduct_MiD_empty`,
  `natCard_normal_circulant_rowProduct_MiD`, `natCard_circulant_rowProduct_MiD`,
  `natCard_normal_backCirculant_rowProduct_MiD`, `natCard_backCirculant_rowProduct_MiD`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `natCard_normal_circulant_MiD`, `natCard_circulant_MiD`, `natCard_normal_backCirculant_MiD`,
  `natCard_backCirculant_MiD`, `corol_circulant_count_counterexample`.
- `circulant_inter_rowProduct_MiD_empty`, `natCard_normal_circulant_rowProduct_MiD`,
  `natCard_circulant_rowProduct_MiD`, `natCard_normal_backCirculant_rowProduct_MiD`,
  `natCard_backCirculant_rowProduct_MiD`.

## Source correspondence

- Section 3.2 (`main.tex`, lines 687–698):
  - Corollary 3.4 (lines 687–692): `natCard_normal_circulant_MiD`, `natCard_circulant_MiD`,
    `natCard_normal_backCirculant_MiD`, `natCard_backCirculant_MiD`,
    `corol_circulant_count_counterexample`.
  - Corollary 3.5 (`\label{MiD circulants cap products}`, lines 693–698):
    `circulant_inter_rowProduct_MiD_empty`, `natCard_normal_circulant_rowProduct_MiD`,
    `natCard_circulant_rowProduct_MiD`, `natCard_normal_backCirculant_rowProduct_MiD`,
    `natCard_backCirculant_rowProduct_MiD`.

## Formalization Notes

- Corollary 3.4 (`main.tex:688`, `arXiv:2112.13912v1`) states that there are `n + 2` (for `n = 4k`)
  or `n` (for `n = 4k + 2`) circulant Latin squares (and likewise back-circulants) of maximum inner
  distance; that count is for *normal* (`m_{1,1} = 1`) squares, while total counts are `n(n + 2)`
  and `n^2` (`corol_circulant_count_counterexample` at `n = 6`: `36 ≠ 6`).
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

section Helpers

private lemma int_mul_zero_of_abs_lt_aux {N x : ℤ} (hN : 0 < N) (hx_lo : -N < x) (hx_hi : x < N)
    (hdvd : N ∣ x) : x = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q = 0 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · have : N * q ≤ -N := (Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) hN.le).trans_eq
        (Int.mul_neg_one N)
      omega
    · have : N ≤ N * q := (Int.mul_one N).symm.trans_le
        (Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) hN.le)
      omega
  subst hq0
  exact Int.mul_zero N

private lemma extDiffRotate_rowC_ne_const_aux {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 * m)) (v : ℤ)
    (hv : v = 1 ∨ v = -1) :
    extDiffRotate (rowC (2 * m)) k.val ≠ constExtDiff (2 * m) v := by
  intro heq
  let j : Fin (2 * m) := ⟨(m - 1 + k.val) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have h0 : extDiffRotate (rowC (2 * m)) k.val j = 0 := by
    have hidx : (j.val + 2 * m - k.val % (2 * m)) % (2 * m) = m - 1 := by
      dsimp only [j]
      rw [Nat.mod_eq_of_lt k.isLt]
      by_cases hk : m - 1 + k.val < 2 * m
      · rw [Nat.mod_eq_of_lt hk, show m - 1 + k.val + 2 * m - k.val = (m - 1) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [show m - 1 + k.val = (m - 1 + k.val - 2 * m) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m - 1 + k.val - 2 * m < 2 * m),
          show m - 1 + k.val - 2 * m + 2 * m - k.val = m - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [extDiffRotate_apply, show (⟨_, _⟩ : Fin (2 * m)) = ⟨m - 1, by omega⟩ from Fin.ext hidx]
    simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega]
  have h1 := congrFun heq j
  rw [h0, constExtDiff_apply] at h1
  rcases hv with rfl | rfl <;> omega

end Helpers

/-! ### Corollary 3.4: Normal and Total Circulant / Back-Circulant Counts -/

section CirculantCounts

private def normalCirculantMiDEquivRow {m : ℕ} (hm : 2 ≤ m) :
    {L : LatinSquare (Fin (2 * m)) //
      IsCirculant L ∧ L ∈ MiD (2 * m) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} ≃
      {r : Fin (2 * m) → Fin (2 * m) // IsNormalRow (by omega) r ∧ IsCyclicRow r (m - 1)} where
  toFun L :=
    ⟨L.1 ⟨0, by omega⟩, by
      have hge : m - 1 ≤ innerDist L.1 := by
        have hmem := L.2.2.1
        rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega] at hmem
        exact hmem.ge
      obtain ⟨r, hr, heq⟩ := (circulant_innerDist_ge_iff (by omega) L.1).mp ⟨L.2.1, hge⟩
      have hr_eq : L.1 ⟨0, by omega⟩ = r := by
        ext j; rw [heq, circulantOfRow_apply, finSubMod_zero]
      rw [hr_eq]
      exact ⟨⟨hr.1, by simpa [heq, circulantOfRow_apply] using L.2.2.2⟩, hr⟩⟩
  invFun r :=
    ⟨circulantOfRow r.1 r.2.1.1, isCirculant_circulantOfRow r.1 r.2.1.1, by
      rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega]
      have hle : innerDist (circulantOfRow r.1 r.2.1.1) ≤ m - 1 := by
        simpa [show (2 * m - 1) / 2 = m - 1 by omega] using
          innerDist_le_max (n := 2 * m) (by omega) _
      exact le_antisymm hle
        ((circulantOfRow_innerDist_ge_iff (by omega) r.1 r.2.1.1).mpr r.2.2),
      by simpa [circulantOfRow_apply] using r.2.1.2⟩
  left_inv L := by
    apply Subtype.ext
    exact (eq_circulantOfRow_of_isCirculant (by omega) L.2.1).symm
  right_inv r := by
    apply Subtype.ext; ext j
    simp [circulantOfRow_apply]

private def normalBackCirculantMiDEquivRow {m : ℕ} (hm : 2 ≤ m) :
    {L : LatinSquare (Fin (2 * m)) //
      IsBackCirculant L ∧ L ∈ MiD (2 * m) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} ≃
      {r : Fin (2 * m) → Fin (2 * m) // IsNormalRow (by omega) r ∧ IsCyclicRow r (m - 1)} where
  toFun L :=
    ⟨L.1 ⟨0, by omega⟩, by
      have hge : m - 1 ≤ innerDist L.1 := by
        have hmem := L.2.2.1
        rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega] at hmem
        exact hmem.ge
      obtain ⟨r, hr, heq⟩ := (backCirculant_innerDist_ge_iff (by omega) L.1).mp ⟨L.2.1, hge⟩
      have hr_eq : L.1 ⟨0, by omega⟩ = r := by
        ext j; rw [heq, backCirculantOfRow_apply, finAddMod_zero]
      rw [hr_eq]
      exact ⟨⟨hr.1, by simpa [heq, backCirculantOfRow_apply] using L.2.2.2⟩, hr⟩⟩
  invFun r :=
    ⟨backCirculantOfRow r.1 r.2.1.1, isBackCirculant_backCirculantOfRow r.1 r.2.1.1, by
      rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega]
      have hle : innerDist (backCirculantOfRow r.1 r.2.1.1) ≤ m - 1 := by
        simpa [show (2 * m - 1) / 2 = m - 1 by omega] using
          innerDist_le_max (n := 2 * m) (by omega) _
      exact le_antisymm hle
        ((backCirculantOfRow_innerDist_ge_iff (by omega) r.1 r.2.1.1).mpr r.2.2),
      by simpa [backCirculantOfRow_apply] using r.2.1.2⟩
  left_inv L := by
    apply Subtype.ext
    exact (eq_backCirculantOfRow_of_isBackCirculant (by omega) L.2.1).symm
  right_inv r := by
    apply Subtype.ext; ext j
    simp [backCirculantOfRow_apply]

private lemma isCirculant_addShift {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsCirculant L)
    (s : Fin n) : IsCirculant (addShift L s) := fun i j ↦ by
  simp only [addShift_apply]
  rw [hL i j]

private lemma isBackCirculant_addShift {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsBackCirculant L)
    (s : Fin n) : IsBackCirculant (addShift L s) := fun i j ↦ by
  simp only [addShift_apply]
  rw [hL i j]

private lemma isRowProduct_addShift {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsRowProduct L)
    (s : Fin n) : IsRowProduct (addShift L s) := fun i₁ i₂ ↦ by
  ext j
  simp only [horizDiff_apply, addShift_apply, finSubMod_finAddMod_right]
  exact congrArg Fin.val (congrFun (hL i₁ i₂) j)

private def normalPredEquivTotal {n : ℕ} (hn : 0 < n) (P : LatinSquare (Fin n) → Prop)
    (hshift : ∀ {L : LatinSquare (Fin n)} (s : Fin n), P L → P (addShift L s)) :
    {L : LatinSquare (Fin n) // P L ∧ L ⟨0, hn⟩ ⟨0, hn⟩ = ⟨0, hn⟩} × Fin n ≃
      {L : LatinSquare (Fin n) // P L} where
  toFun p := ⟨addShift p.1.1 p.2, hshift p.2 p.1.2.1⟩
  invFun L :=
    (⟨addShift L.1 (finNegMod n (L.1 ⟨0, hn⟩ ⟨0, hn⟩)), hshift _ L.2, by
      simp only [addShift_apply]
      rw [← finSubMod_eq_finAddMod_finNegMod]
      ext; exact finSubMod_self _⟩, L.1 ⟨0, hn⟩ ⟨0, hn⟩)
  left_inv p := by
    rcases p with ⟨⟨L, hLP, hL0⟩, s⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [addShift_addShift]
      have h0 : finAddMod n s (finNegMod n (addShift L s ⟨0, hn⟩ ⟨0, hn⟩)) = ⟨0, hn⟩ := by
        simp only [addShift_apply, hL0, zero_finAddMod]
        rw [← finSubMod_eq_finAddMod_finNegMod]
        ext; exact finSubMod_self s
      rw [h0, addShift_zero]
    · simp [addShift_apply, hL0]
  right_inv L := by
    apply Subtype.ext
    dsimp only
    rw [addShift_addShift]
    have h0 : finAddMod n (finNegMod n (L.1 ⟨0, hn⟩ ⟨0, hn⟩)) (L.1 ⟨0, hn⟩ ⟨0, hn⟩) =
        ⟨0, hn⟩ := by
      rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]
      ext; exact finSubMod_self _
    rw [h0, addShift_zero]

/-- There are `n + 2` (if `4 ∣ n`) or `n` (if `n ≡ 2 mod 4`) normal circulant
maximum-inner-distance Latin squares of even order `n = 2 * m` (`m ≥ 2`). -/
theorem natCard_normal_circulant_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsCirculant L ∧ L ∈ MiD (2 * m) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} =
      if 2 ∣ m then 2 * m + 2 else 2 * m := by
  rw [Nat.card_congr (normalCirculantMiDEquivRow hm), natCard_normalCyclicMiDRow hm]

/-- There are `n * (n + 2)` (if `4 ∣ n`) or `n^2` (if `n ≡ 2 mod 4`) total circulant
maximum-inner-distance Latin squares of even order `n = 2 * m` (`m ≥ 2`). -/
theorem natCard_circulant_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) // IsCirculant L ∧ L ∈ MiD (2 * m)} =
      2 * m * (if 2 ∣ m then 2 * m + 2 else 2 * m) := by
  have he := normalPredEquivTotal (by omega : 0 < 2 * m)
    (fun L ↦ IsCirculant L ∧ L ∈ MiD (2 * m))
    (fun s h ↦ ⟨isCirculant_addShift h.1 s, by simpa [mem_MiD_iff] using h.2⟩)
  have h1 : {L : LatinSquare (Fin (2 * m)) //
      (IsCirculant L ∧ L ∈ MiD (2 * m)) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} ≃
      {L : LatinSquare (Fin (2 * m)) //
        IsCirculant L ∧ L ∈ MiD (2 * m) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} :=
    Equiv.subtypeEquivRight fun _ ↦ and_assoc
  rw [← Nat.card_congr he, Nat.card_prod, Nat.card_congr h1, natCard_normal_circulant_MiD hm,
    Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]

/-- There are `n + 2` (if `4 ∣ n`) or `n` (if `n ≡ 2 mod 4`) normal back-circulant
maximum-inner-distance Latin squares of even order `n = 2 * m` (`m ≥ 2`). -/
theorem natCard_normal_backCirculant_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsBackCirculant L ∧ L ∈ MiD (2 * m) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} =
      if 2 ∣ m then 2 * m + 2 else 2 * m := by
  rw [Nat.card_congr (normalBackCirculantMiDEquivRow hm), natCard_normalCyclicMiDRow hm]

/-- There are `n * (n + 2)` (if `4 ∣ n`) or `n^2` (if `n ≡ 2 mod 4`) total back-circulant
maximum-inner-distance Latin squares of even order `n = 2 * m` (`m ≥ 2`). -/
theorem natCard_backCirculant_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) // IsBackCirculant L ∧ L ∈ MiD (2 * m)} =
      2 * m * (if 2 ∣ m then 2 * m + 2 else 2 * m) := by
  have he := normalPredEquivTotal (by omega : 0 < 2 * m)
    (fun L ↦ IsBackCirculant L ∧ L ∈ MiD (2 * m))
    (fun s h ↦ ⟨isBackCirculant_addShift h.1 s, by simpa [mem_MiD_iff] using h.2⟩)
  have h1 : {L : LatinSquare (Fin (2 * m)) //
      (IsBackCirculant L ∧ L ∈ MiD (2 * m)) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} ≃
      {L : LatinSquare (Fin (2 * m)) //
        IsBackCirculant L ∧ L ∈ MiD (2 * m) ∧ L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} :=
    Equiv.subtypeEquivRight fun _ ↦ and_assoc
  rw [← Nat.card_congr he, Nat.card_prod, Nat.card_congr h1, natCard_normal_backCirculant_MiD hm,
    Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]

/-- At `n = 6`, there are `36` total circulant maximum-inner-distance Latin squares (`6` normal
squares across `6` symbol additions), not `6`. -/
theorem corol_circulant_count_counterexample :
    Nat.card {L : LatinSquare (Fin 6) // IsCirculant L ∧ L ∈ MiD 6} = 36 ∧
    Nat.card {L : LatinSquare (Fin 6) // IsCirculant L ∧ L ∈ MiD 6} ≠ 6 := by
  have h := natCard_circulant_MiD (m := 3) (by omega)
  have h' : Nat.card {L : LatinSquare (Fin 6) // IsCirculant L ∧ L ∈ MiD 6} = 36 := by
    simpa [show ¬ 2 ∣ 3 by decide] using h
  exact ⟨h', by omega⟩

end CirculantCounts

/-! ### Corollary 3.5: Circulants and Back-Circulants that Are Row Products -/

section CirculantRowProducts

private lemma constExtDiff_all_eq_of_const_horiz {m : ℕ} (hm : 2 ≤ m)
    {L : LatinSquare (Fin (2 * m))} (hL0 : L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hcyc : IsCyclicRow (L ⟨0, by omega⟩) (m - 1))
    {ch : Fin (2 * m)} (hH : ∀ i j, horizDiff L.toFun i j = ch) :
    2 ∣ m ∧ (extDiffRow (L ⟨0, by omega⟩) = constExtDiff (2 * m) 1 ∨
      extDiffRow (L ⟨0, by omega⟩) = constExtDiff (2 * m) (-1)) := by
  set r := L ⟨0, by omega⟩
  set d := extDiffRow r
  have hr_lat : IsLatinRow r := isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)
  have hrmid : IsNormalMiDRow (by omega) r := by
    refine ⟨⟨hr_lat, hL0⟩, le_antisymm ?_ ?_⟩
    · simpa [show (2 * m - 1) / 2 = m - 1 by omega] using rowInnerDist_le_max (by omega) hr_lat
    · rw [show (2 * m - 1) / 2 = m - 1 by omega, le_rowInnerDist_iff (by omega)]
      exact hcyc.2.1
  have hd_mid : IsExtDiffRowMiD d := ⟨by omega, r, hrmid, rfl⟩
  have htail : |d ⟨2 * m - 1, by omega⟩| ≤ 1 := by
    have hc := (isCyclicRow_iff_extDiffTail_le (by omega) hrmid.1).mp hcyc
    have hm1 : (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
    have hle := hc.2
    rw [extDiffTail_def, hm1] at hle
    exact hle
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  have hconst_int : ∀ j : Fin (2 * m - 1),
      d ⟨j.val, by omega⟩ = (ch.val : ℤ) - (m : ℤ) := fun j ↦ by
    rw [show d ⟨j.val, by omega⟩ = extDiffRow r ⟨j.val, by omega⟩ from rfl,
      extDiffRow_of_lt r ⟨j.val, by omega⟩ j.isLt, hhalf]
    have hd_eq : diffRow r j = ch := hH ⟨0, by omega⟩ j
    rw [hd_eq]
  set c : ℤ := (ch.val : ℤ) - (m : ℤ)
  have hc_pm : c = 1 ∨ c = -1 := by
    have hbd := extDiff_abs_le_one hm hd_mid ⟨0, by omega⟩
    have hr := extDiff_rule1 hm hd_mid ⟨0, by omega⟩
    have hc0 := hconst_int ⟨0, by omega⟩
    have hc1 := hconst_int ⟨1, by omega⟩
    dsimp only at hbd hr hc0 hc1
    rw [hc0] at hbd hr
    rw [hc1] at hr
    rw [abs_le] at hbd
    omega
  have hsum_mod : (∑ j : Fin (2 * m), d j) % ((2 * m : ℕ) : ℤ) = 0 :=
    ((isExtDiffRowMiD_iff_spec hm d).mp hd_mid).2.2.1
  have hsplit : ∑ j : Fin (2 * m), d j =
      (∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩) + d ⟨2 * m - 1, by omega⟩ := by
    have h1 := (Finset.add_sum_erase (s := Finset.univ) d
      (Finset.mem_univ ⟨2 * m - 1, by omega⟩)).symm
    have hbij : ∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ =
        ∑ j ∈ Finset.univ.erase (⟨2 * m - 1, by omega⟩ : Fin (2 * m)), d j := by
      refine Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin (2 * m)))
        (fun j _ ↦ Finset.mem_erase.mpr
          ⟨Fin.ext_iff.not.mpr (by dsimp; have := j.isLt; omega), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (@Fin.val (2 * m)) h))
        (fun b hb ↦ by
          have hne : b.val ≠ 2 * m - 1 := fun hv ↦ (Finset.mem_erase.mp hb).1 (Fin.ext hv)
          exact ⟨⟨b.val, by have := b.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, ← hbij, add_comm]
  have hfront : ∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = ((2 * m - 1 : ℕ) : ℤ) * c := by
    rw [Finset.sum_congr rfl fun j _ ↦ hconst_int j, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  rw [hsplit, hfront] at hsum_mod
  have hlast_eq : d ⟨2 * m - 1, by omega⟩ = c := by
    have hbnd := ((isExtDiffRowMiD_iff_spec hm d).mp hd_mid).2.1
    have hrew : ((2 * m - 1 : ℕ) : ℤ) * c + d ⟨2 * m - 1, by omega⟩ =
        ((2 * m : ℕ) : ℤ) * c + (d ⟨2 * m - 1, by omega⟩ - c) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      ring
    rw [hrew, Int.mul_add_emod_self_left] at hsum_mod
    have hzero := int_mul_zero_of_abs_lt_aux (by omega : (0 : ℤ) < 2 * m)
      (by rcases hc_pm with hc_eq | hc_eq <;> omega)
      (by rcases hc_pm with hc_eq | hc_eq <;> omega)
      (Int.dvd_of_emod_eq_zero hsum_mod)
    omega
  have hdeq : d = constExtDiff (2 * m) c := by
    ext j
    by_cases hj : j.val < 2 * m - 1
    · exact hconst_int ⟨j.val, hj⟩
    · have : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [this, hlast_eq]; rfl
  rcases (isCyclic_extDiff_iff hm d).mp ⟨hd_mid, htail⟩ with ⟨k, hk⟩ | ⟨h2m, hcs⟩
  · exfalso
    rcases hc_pm with hc1 | hcm1
    · exact extDiffRotate_rowC_ne_const_aux hm k 1 (Or.inl rfl)
        (hk.symm.trans (hdeq.trans (by simp [hc1])))
    · exact extDiffRotate_rowC_ne_const_aux hm k (-1) (Or.inr rfl)
        (hk.symm.trans (hdeq.trans (by simp [hcm1])))
  · exact ⟨h2m, by simpa [hdeq] using hcs⟩

private def constExtDiffFin (m : ℕ) (hm : 0 < m) (v : ℤ) : Fin (2 * m) :=
  ⟨Int.toNat ((v + (m : ℤ)) % ((2 * m : ℕ) : ℤ)), by
    have hpos : (0 : ℤ) < (2 * m : ℕ) := by omega
    have hnn : 0 ≤ (v + (m : ℤ)) % ((2 * m : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hlt : (v + (m : ℤ)) % ((2 * m : ℕ) : ℤ) < 2 * m := Int.emod_lt_of_pos _ hpos
    omega⟩

private lemma constExtDiff_horizDiff_const {m : ℕ} (hm : 2 ≤ m) (h2m : 2 ∣ m)
    {v : ℤ} (hv : v = 1 ∨ v = -1) :
    let r := fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)
    ∀ a : Fin (2 * m),
      finSubMod (2 * m) (r ⟨(a.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) (r a) =
        constExtDiffFin m (by omega) v := by
  intro r a
  have hd := isExtDiffRowMiD_constExtDiff hm h2m hv
  have hed : extDiffRow r = constExtDiff (2 * m) v :=
    congrArg Subtype.val ((normalMiDRowEquivExtDiffRow hm).right_inv ⟨constExtDiff (2 * m) v, hd⟩)
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  have heq : (v + (m : ℤ)) % ((2 * m : ℕ) : ℤ) = v + (m : ℤ) := by
    rcases hv with rfl | rfl <;> exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  have hnn : 0 ≤ v + (m : ℤ) := by rcases hv with rfl | rfl <;> omega
  by_cases ha : a.val < 2 * m - 1
  · have hmod : (a.val + 1) % (2 * m) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [show (⟨(a.val + 1) % (2 * m), _⟩ : Fin (2 * m)) = ⟨a.val + 1, by omega⟩ from Fin.ext hmod]
    have h1 := congrFun hed ⟨a.val, by omega⟩
    rw [extDiffRow_of_lt r ⟨a.val, by omega⟩ ha, diffRow_apply, hhalf, constExtDiff_apply] at h1
    change ((finSubMod (2 * m) (r ⟨a.val + 1, by omega⟩) (r a)).val : ℤ) - (m : ℤ) = v at h1
    ext; dsimp only [constExtDiffFin]
    rw [heq]
    apply Int.natCast_inj.mp
    rw [Int.toNat_of_nonneg hnn]
    omega
  · have ha_eq : a = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
    rw [ha_eq]
    have hmod : ((2 * m - 1) + 1) % (2 * m) = 0 := by
      rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
    rw [show (⟨(2 * m - 1 + 1) % (2 * m), _⟩ : Fin (2 * m)) = ⟨0, by omega⟩ from Fin.ext hmod]
    have h1 := congrFun hed ⟨2 * m - 1, by omega⟩
    rw [extDiffRow_last (by omega) r, hhalf, constExtDiff_apply] at h1
    ext; dsimp only [constExtDiffFin]
    rw [heq]
    apply Int.natCast_inj.mp
    rw [Int.toNat_of_nonneg hnn]
    omega

private lemma circulantOfRow_constExtDiff_isRowProduct {m : ℕ} (hm : 2 ≤ m) (h2m : 2 ∣ m)
    {v : ℤ} (hv : v = 1 ∨ v = -1) :
    let r := fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)
    IsRowProduct (circulantOfRow r (isCyclic_constExtDiff hm h2m hv).1) := by
  intro r i₁ i₂
  ext j
  simp only [horizDiff_apply, circulantOfRow_apply]
  have hstep : ∀ i : Fin (2 * m),
      finSubMod (2 * m) (r (finSubMod (2 * m) ⟨j.val + 1, by omega⟩ i))
        (r (finSubMod (2 * m) ⟨j.val, by omega⟩ i)) =
      constExtDiffFin m (by omega) v := by
    intro i
    set a := finSubMod (2 * m) ⟨j.val, by omega⟩ i
    have hb : finSubMod (2 * m) ⟨j.val + 1, by omega⟩ i =
        ⟨(a.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [a, finSubMod_val]
      have hj := j.isLt; have hi := i.isLt
      rw [Nat.mod_add_mod, show j.val + 1 + 2 * m - i.val = j.val + 2 * m - i.val + 1 by omega]
    rw [hb]
    exact constExtDiff_horizDiff_const hm h2m hv a
  rw [hstep i₁, hstep i₂]

private lemma backCirculantOfRow_constExtDiff_isRowProduct {m : ℕ} (hm : 2 ≤ m) (h2m : 2 ∣ m)
    {v : ℤ} (hv : v = 1 ∨ v = -1) :
    let r := fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)
    IsRowProduct (backCirculantOfRow r (isCyclic_constExtDiff hm h2m hv).1) := by
  intro r i₁ i₂
  ext j
  simp only [horizDiff_apply, backCirculantOfRow_apply]
  have hstep : ∀ i : Fin (2 * m),
      finSubMod (2 * m) (r (finAddMod (2 * m) ⟨j.val + 1, by omega⟩ i))
        (r (finAddMod (2 * m) ⟨j.val, by omega⟩ i)) =
      constExtDiffFin m (by omega) v := by
    intro i
    set a := finAddMod (2 * m) ⟨j.val, by omega⟩ i
    have hb : finAddMod (2 * m) ⟨j.val + 1, by omega⟩ i =
        ⟨(a.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [a, finAddMod_val]
      rw [Nat.mod_add_mod, show j.val + 1 + i.val = j.val + i.val + 1 by omega]
    rw [hb]
    exact constExtDiff_horizDiff_const hm h2m hv a
  rw [hstep i₁, hstep i₂]

private lemma constExtDiff_fromExtDiffRow_one_ne_neg_one {m : ℕ} (hm : 2 ≤ m) (h2m : 2 ∣ m) :
    fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) 1) ⟨1, by omega⟩ ≠
      fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) (-1)) ⟨1, by omega⟩ := by
  intro h1
  have hd1 := constExtDiff_horizDiff_const hm h2m (Or.inl rfl) ⟨0, by omega⟩
  have hd2 := constExtDiff_horizDiff_const hm h2m (Or.inr rfl) ⟨0, by omega⟩
  have h0_eq : fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) 1) ⟨0, by omega⟩ =
      fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) (-1)) ⟨0, by omega⟩ := by simp
  have hmod1 : (⟨(0 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)])
  rw [hmod1] at hd1 hd2
  have heq : finSubMod (2 * m)
      (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) 1) ⟨1, by omega⟩)
      (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) 1) ⟨0, by omega⟩) =
      finSubMod (2 * m)
        (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) (-1)) ⟨1, by omega⟩)
        (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) (-1)) ⟨0, by omega⟩) := by
    rw [h1, h0_eq]
  have hval := congrArg Fin.val (hd1.symm.trans (heq.trans hd2))
  dsimp only [constExtDiffFin] at hval
  have hp1 : (1 + (m : ℤ)) % ((2 * m : ℕ) : ℤ) = 1 + (m : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  have hm1 : (-1 + (m : ℤ)) % ((2 * m : ℕ) : ℤ) = -1 + (m : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  rw [hp1, hm1] at hval
  have hval' := congrArg (Nat.cast (R := ℤ)) hval
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hval'
  omega

/-- When `¬ 2 ∣ m`, no maximum-inner-distance Latin square of order `2 * m` (`m ≥ 2`) is both a
row product and a circulant (or back-circulant). -/
theorem circulant_inter_rowProduct_MiD_empty {m : ℕ} (hm : 2 ≤ m) (hnd : ¬ 2 ∣ m)
    (L : LatinSquare (Fin (2 * m))) (hL : L ∈ MiD (2 * m)) (hprod : IsRowProduct L) :
    ¬ IsCirculant L ∧ ¬ IsBackCirculant L := by
  set L₀ := addShift L (finNegMod (2 * m) (L ⟨0, by omega⟩ ⟨0, by omega⟩))
  have hL₀_0 : L₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    simp only [L₀, addShift_apply]
    rw [← finSubMod_eq_finAddMod_finNegMod]
    ext; exact finSubMod_self _
  have hL₀_MiD : L₀ ∈ MiD (2 * m) := by simpa [L₀, mem_MiD_iff] using hL
  have hL₀_prod : IsRowProduct L₀ := isRowProduct_addShift hprod _
  have hge : m - 1 ≤ innerDist L₀ := by
    rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega] at hL₀_MiD
    exact hL₀_MiD.ge
  constructor
  · intro hcirc
    have hcirc₀ : IsCirculant L₀ := isCirculant_addShift hcirc _
    obtain ⟨ch, _, _, hH, _⟩ := (isCirculant_isRowProduct_iff (by omega) L₀).mp ⟨hcirc₀, hL₀_prod⟩
    obtain ⟨r, hr, heq⟩ := (circulant_innerDist_ge_iff (by omega) L₀).mp ⟨hcirc₀, hge⟩
    have hr_eq : L₀ ⟨0, by omega⟩ = r := by ext j; rw [heq, circulantOfRow_apply, finSubMod_zero]
    exact hnd (constExtDiff_all_eq_of_const_horiz hm hL₀_0 (hr_eq ▸ hr) hH).1
  · intro hbc
    have hbc₀ : IsBackCirculant L₀ := isBackCirculant_addShift hbc _
    obtain ⟨c, hH, _⟩ := (isBackCirculant_isRowProduct_iff (by omega) L₀).mp ⟨hbc₀, hL₀_prod⟩
    obtain ⟨r, hr, heq⟩ := (backCirculant_innerDist_ge_iff (by omega) L₀).mp ⟨hbc₀, hge⟩
    have hr_eq : L₀ ⟨0, by omega⟩ = r := by
      ext j; rw [heq, backCirculantOfRow_apply, finAddMod_zero]
    exact hnd (constExtDiff_all_eq_of_const_horiz hm hL₀_0 (hr_eq ▸ hr) hH).1

/-- There are `2` normal maximum-inner-distance circulants of order `n = 2 * m` (`m ≥ 2`) that are
row products when `4 ∣ n`, and `0` when `n ≡ 2 mod 4`. -/
theorem natCard_normal_circulant_rowProduct_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m) ∧
        L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} =
      if 2 ∣ m then 2 else 0 := by
  by_cases h2m : 2 ∣ m
  · simp only [h2m, ↓reduceIte]
    let makeSq : Bool → {L : LatinSquare (Fin (2 * m)) //
        IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m) ∧
          L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} := fun b ↦
      let v : ℤ := if b then 1 else -1
      have hv : v = 1 ∨ v = -1 := by cases b <;> simp [v]
      let r := fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)
      have hcyc := isCyclic_constExtDiff hm h2m hv
      ⟨circulantOfRow r hcyc.1, isCirculant_circulantOfRow r hcyc.1,
        circulantOfRow_constExtDiff_isRowProduct hm h2m hv, by
          rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega]
          have hle : innerDist (circulantOfRow r hcyc.1) ≤ m - 1 := by
            simpa [show (2 * m - 1) / 2 = m - 1 by omega] using
              innerDist_le_max (n := 2 * m) (by omega) _
          exact le_antisymm hle ((circulantOfRow_innerDist_ge_iff (by omega) r hcyc.1).mpr hcyc),
        by simp [circulantOfRow_apply, r]⟩
    have hbij : Function.Bijective makeSq := by
      refine ⟨?_, ?_⟩
      · intro b₁ b₂ h
        have h1 : (makeSq b₁).1 ⟨0, by omega⟩ ⟨1, by omega⟩ =
            (makeSq b₂).1 ⟨0, by omega⟩ ⟨1, by omega⟩ :=
          congrFun (congrFun (congrArg LatinSquare.toFun (congrArg Subtype.val h)) ⟨0, by omega⟩)
            ⟨1, by omega⟩
        simp only [makeSq, circulantOfRow_apply, finSubMod_zero] at h1
        cases b₁ <;> cases b₂
        · rfl
        · exact False.elim (constExtDiff_fromExtDiffRow_one_ne_neg_one hm h2m h1.symm)
        · exact False.elim (constExtDiff_fromExtDiffRow_one_ne_neg_one hm h2m h1)
        · rfl
      · rintro ⟨L, hcirc, hprod, hMiD, h0⟩
        have hge : m - 1 ≤ innerDist L := by
          rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega] at hMiD
          exact hMiD.ge
        obtain ⟨ch, _, _, hH, _⟩ := (isCirculant_isRowProduct_iff (by omega) L).mp ⟨hcirc, hprod⟩
        obtain ⟨r, hr, heq⟩ := (circulant_innerDist_ge_iff (by omega) L).mp ⟨hcirc, hge⟩
        have hr_eq : L ⟨0, by omega⟩ = r := by
          ext j; rw [heq, circulantOfRow_apply, finSubMod_zero]
        have hconst := (constExtDiff_all_eq_of_const_horiz hm h0 (hr_eq ▸ hr) hH).2
        have hL_eq : ∀ {v : ℤ} (hv : v = 1 ∨ v = -1), extDiffRow (L ⟨0, by omega⟩) =
            constExtDiff (2 * m) v →
            L = circulantOfRow (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v))
              (isCyclic_constExtDiff hm h2m hv).1 := by
          intro v hv hdv
          have hreq : L ⟨0, by omega⟩ =
              fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v) := by
            rw [← hdv, fromExtDiffRow_extDiffRow (by omega) h0]
          calc L
            _ = circulantOfRow (L ⟨0, by omega⟩)
                (isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)) :=
                eq_circulantOfRow_of_isCirculant (by omega) hcirc
            _ = circulantOfRow (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v))
                (isCyclic_constExtDiff hm h2m hv).1 := by
              apply LatinSquare.ext; intro i j
              simp only [circulantOfRow_apply, hreq]
        rcases hconst with hpos | hneg
        · refine ⟨true, Subtype.ext (hL_eq (Or.inl rfl) hpos).symm⟩
        · refine ⟨false, Subtype.ext (hL_eq (Or.inr rfl) hneg).symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective makeSq hbij), Nat.card_eq_fintype_card,
      Fintype.card_bool]
  · simp only [h2m, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨L, hcirc, hprod, hMiD, _⟩ ↦
      (circulant_inter_rowProduct_MiD_empty hm h2m L hMiD hprod).1 hcirc⟩)

/-- There are `2 * n` maximum-inner-distance circulants of order `n = 2 * m` (`m ≥ 2`) that are row
products when `4 ∣ n`, and `0` when `n ≡ 2 mod 4`. -/
theorem natCard_circulant_rowProduct_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m)} =
      if 2 ∣ m then 2 * (2 * m) else 0 := by
  have he := normalPredEquivTotal (by omega : 0 < 2 * m)
    (fun L ↦ IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m))
    (fun s h ↦ ⟨isCirculant_addShift h.1 s, isRowProduct_addShift h.2.1 s,
      by simpa [mem_MiD_iff] using h.2.2⟩)
  have h1 : {L : LatinSquare (Fin (2 * m)) //
      (IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m)) ∧
        L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} ≃
      {L : LatinSquare (Fin (2 * m)) //
        IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m) ∧
          L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨a, b, c, d⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨⟨a, b, c⟩, d⟩⟩
  rw [← Nat.card_congr he, Nat.card_prod, Nat.card_congr h1,
    natCard_normal_circulant_rowProduct_MiD hm, Nat.card_eq_fintype_card, Fintype.card_fin]
  split_ifs <;> ring

/-- There are `2` normal maximum-inner-distance back-circulants of order `n = 2 * m` (`m ≥ 2`) that
are row products when `4 ∣ n`, and `0` when `n ≡ 2 mod 4`. -/
theorem natCard_normal_backCirculant_rowProduct_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m) ∧
        L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} =
      if 2 ∣ m then 2 else 0 := by
  by_cases h2m : 2 ∣ m
  · simp only [h2m, ↓reduceIte]
    let makeSq : Bool → {L : LatinSquare (Fin (2 * m)) //
        IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m) ∧
          L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} := fun b ↦
      let v : ℤ := if b then 1 else -1
      have hv : v = 1 ∨ v = -1 := by cases b <;> simp [v]
      let r := fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)
      have hcyc := isCyclic_constExtDiff hm h2m hv
      ⟨backCirculantOfRow r hcyc.1, isBackCirculant_backCirculantOfRow r hcyc.1,
        backCirculantOfRow_constExtDiff_isRowProduct hm h2m hv, by
          rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega]
          have hle : innerDist (backCirculantOfRow r hcyc.1) ≤ m - 1 := by
            simpa [show (2 * m - 1) / 2 = m - 1 by omega] using
              innerDist_le_max (n := 2 * m) (by omega) _
          exact le_antisymm hle
            ((backCirculantOfRow_innerDist_ge_iff (by omega) r hcyc.1).mpr hcyc),
        by simp [backCirculantOfRow_apply, r]⟩
    have hbij : Function.Bijective makeSq := by
      refine ⟨?_, ?_⟩
      · intro b₁ b₂ h
        have h1 : (makeSq b₁).1 ⟨0, by omega⟩ ⟨1, by omega⟩ =
            (makeSq b₂).1 ⟨0, by omega⟩ ⟨1, by omega⟩ :=
          congrFun (congrFun (congrArg LatinSquare.toFun (congrArg Subtype.val h)) ⟨0, by omega⟩)
            ⟨1, by omega⟩
        simp only [makeSq, backCirculantOfRow_apply, finAddMod_zero] at h1
        cases b₁ <;> cases b₂
        · rfl
        · exact False.elim (constExtDiff_fromExtDiffRow_one_ne_neg_one hm h2m h1.symm)
        · exact False.elim (constExtDiff_fromExtDiffRow_one_ne_neg_one hm h2m h1)
        · rfl
      · rintro ⟨L, hbc, hprod, hMiD, h0⟩
        have hge : m - 1 ≤ innerDist L := by
          rw [mem_MiD_iff, show (2 * m - 1) / 2 = m - 1 by omega] at hMiD
          exact hMiD.ge
        obtain ⟨c, hH, _⟩ := (isBackCirculant_isRowProduct_iff (by omega) L).mp ⟨hbc, hprod⟩
        obtain ⟨r, hr, heq⟩ := (backCirculant_innerDist_ge_iff (by omega) L).mp ⟨hbc, hge⟩
        have hr_eq : L ⟨0, by omega⟩ = r := by
          ext j; rw [heq, backCirculantOfRow_apply, finAddMod_zero]
        have hconst := (constExtDiff_all_eq_of_const_horiz hm h0 (hr_eq ▸ hr) hH).2
        have hL_eq : ∀ {v : ℤ} (hv : v = 1 ∨ v = -1), extDiffRow (L ⟨0, by omega⟩) =
            constExtDiff (2 * m) v →
            L = backCirculantOfRow
              (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v))
              (isCyclic_constExtDiff hm h2m hv).1 := by
          intro v hv hdv
          have hreq : L ⟨0, by omega⟩ =
              fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v) := by
            rw [← hdv, fromExtDiffRow_extDiffRow (by omega) h0]
          calc L
            _ = backCirculantOfRow (L ⟨0, by omega⟩)
                (isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)) :=
                eq_backCirculantOfRow_of_isBackCirculant (by omega) hbc
            _ = backCirculantOfRow
                (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v))
                (isCyclic_constExtDiff hm h2m hv).1 := by
              apply LatinSquare.ext; intro i j
              simp only [backCirculantOfRow_apply, hreq]
        rcases hconst with hpos | hneg
        · refine ⟨true, Subtype.ext (hL_eq (Or.inl rfl) hpos).symm⟩
        · refine ⟨false, Subtype.ext (hL_eq (Or.inr rfl) hneg).symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective makeSq hbij), Nat.card_eq_fintype_card,
      Fintype.card_bool]
  · simp only [h2m, ↓reduceIte]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨L, hbc, hprod, hMiD, _⟩ ↦
      (circulant_inter_rowProduct_MiD_empty hm h2m L hMiD hprod).2 hbc⟩)

/-- There are `2 * n` maximum-inner-distance back-circulants of order `n = 2 * m` (`m ≥ 2`) that
are row products when `4 ∣ n`, and `0` when `n ≡ 2 mod 4`. -/
theorem natCard_backCirculant_rowProduct_MiD {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m)} =
      if 2 ∣ m then 2 * (2 * m) else 0 := by
  have he := normalPredEquivTotal (by omega : 0 < 2 * m)
    (fun L ↦ IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m))
    (fun s h ↦ ⟨isBackCirculant_addShift h.1 s, isRowProduct_addShift h.2.1 s,
      by simpa [mem_MiD_iff] using h.2.2⟩)
  have h1 : {L : LatinSquare (Fin (2 * m)) //
      (IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m)) ∧
        L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} ≃
      {L : LatinSquare (Fin (2 * m)) //
        IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m) ∧
          L ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩} :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨a, b, c, d⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨⟨a, b, c⟩, d⟩⟩
  rw [← Nat.card_congr he, Nat.card_prod, Nat.card_congr h1,
    natCard_normal_backCirculant_rowProduct_MiD hm, Nat.card_eq_fintype_card, Fintype.card_fin]
  split_ifs <;> ring

end CirculantRowProducts

end Papers.arxiv_2112_13912
