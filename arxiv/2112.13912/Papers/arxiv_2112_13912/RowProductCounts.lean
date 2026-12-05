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

public import Papers.arxiv_2112_13912.CycleCounts
public import Papers.arxiv_2112_13912.PathCounts

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Row-Product Enumeration, Order-4 Boundary, and Monotonicity Conjecture

Lean 4 formalization of the row-product enumeration and disjointness ingredients for Theorem 3.17
(Section 3.4), together with the order-4 boundary results (Section 1) and the inner-distance
monotonicity conjecture (Section 2.1), of Omar Aceval Garcia, *On the Number of Maximum Inner
Distance Latin Squares* (`arXiv:2112.13912v1`):

- Algebraic disjointness of circulant and back-circulant Latin squares for `n ≥ 3`
  (`isCirculant_not_isBackCirculant`).
- Explicit bijection between maximum-inner-distance row products of order `n ≥ 3` and triples
  `(s, r_h, r_v)` of top-left entry and normal maximum-inner-distance rows
  (`rowProductMiDEquivNormalRows`), yielding the exact count `n * P(n)^2`
  (`natCard_rowProduct_MiD`).
- Order-4 boundary behavior: every order-4 Latin square has maximum inner distance `1`
  (`mem_MiD_of_order_four`), the Klein-four XOR table lies outside the circulant, back-circulant,
  and row-product classes (`exists_mem_MiD_four_not_classified`), and `24 ∣ |MiD(4)|` shows
  `|MiD(4)| ≠ 4 * (P(4)^2 + 2 * 4)` (`dvd_natCard_MiD_four`, `natCard_MiD_four_ne`).
- Section 2.1 monotonicity conjecture (`InnerDistMonotone`, `innerDistMonotone_iff`,
  `innerDistMonotone_step_iff`, `innerDistMonotone_of_le_four`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `isCirculant_not_isBackCirculant`.
- `rowProductMiDEquivNormalRows`, `rowProductMiDEquivNormalRows_apply_fst`,
  `rowProductMiDEquivNormalRows_apply_horiz`, `rowProductMiDEquivNormalRows_apply_vert`,
  `rowProductMiDEquivNormalRows_symm_apply`, `natCard_rowProduct_MiD`.
- `mem_MiD_of_order_four`, `exists_mem_MiD_four_not_classified`, `dvd_natCard_MiD_four`,
  `natCard_MiD_four_ne`.
- `InnerDistMonotone`, `innerDistMonotone_iff`, `innerDistMonotone_step_iff`,
  `innerDistMonotone_of_le_four`.

## Source correspondence

- Section 1 (`main.tex`, line 111): `mem_MiD_of_order_four`,
  `exists_mem_MiD_four_not_classified`, `dvd_natCard_MiD_four`, `natCard_MiD_four_ne`.
- Section 2.1 (`main.tex`, lines 218–221): `InnerDistMonotone`,
  `innerDistMonotone_iff`, `innerDistMonotone_step_iff`, `innerDistMonotone_of_le_four`.
- Section 3.4 (`main.tex`, Theorem 3.17 `\label{main result}`,
  lines 1117–1128): `isCirculant_not_isBackCirculant`, `rowProductMiDEquivNormalRows`,
  `natCard_rowProduct_MiD`.

## Formalization Notes

None in this row-product enumeration module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Disjointness of Circulants and Back-Circulants -/

section CirculantDisjointness

/-- For order `n ≥ 3`, no Latin square is simultaneously circulant and back-circulant. -/
theorem isCirculant_not_isBackCirculant {n : ℕ} (hn : 3 ≤ n) (L : LatinSquare (Fin n)) :
    IsCirculant L → ¬ IsBackCirculant L := by
  intro hcirc hbc
  have h1 : L ⟨1, by omega⟩ ⟨1, by omega⟩ = L ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hcirc ⟨0, by omega⟩ ⟨0, by omega⟩
  have h2 : L ⟨1, by omega⟩ ⟨1, by omega⟩ = L ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt (by omega : 2 < n)] using hbc ⟨0, by omega⟩ ⟨1, by omega⟩
  have h02 : (⟨0, by omega⟩ : Fin n) = ⟨2, by omega⟩ :=
    (L.row_bijective ⟨0, by omega⟩).injective (h1.symm.trans h2)
  have hv := congrArg Fin.val h02
  dsimp only at hv
  omega

end CirculantDisjointness

/-! ### Row-Product Bijection and Enumeration -/

section RowProductEnumeration

private lemma diffRow_rowAddShift {n : ℕ} (r : Fin n → Fin n) (c : Fin n) :
    diffRow (rowAddShift r c) = diffRow r := by
  ext j
  simp [diffRow_apply, rowAddShift_apply]

private lemma rowAddShift_neg_apply_zero {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) :
    rowAddShift r (finNegMod n (r ⟨0, hn⟩)) ⟨0, hn⟩ = ⟨0, hn⟩ := by
  simp only [rowAddShift_apply]
  rw [← finSubMod_eq_finAddMod_finNegMod]
  ext
  exact finSubMod_self _

private lemma isNormalMiDRow_row0_of_mem_MiD {n : ℕ} (hn : 3 ≤ n) {L : LatinSquare (Fin n)}
    (hL : L ∈ MiD n) :
    IsNormalMiDRow (by omega : 0 < n)
      (rowAddShift (L ⟨0, by omega⟩) (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩))) := by
  have hr_lat : IsLatinRow (L ⟨0, by omega⟩) :=
    isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)
  have hr_shift_lat : IsLatinRow (rowAddShift (L ⟨0, by omega⟩)
      (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩))) :=
    (addPerm n _).bijective.comp hr_lat
  have hge : (n - 1) / 2 ≤ rowInnerDist (L ⟨0, by omega⟩) := by
    rw [mem_MiD_iff] at hL
    have hL_ge := hL.ge
    rw [le_innerDist_iff (by omega)] at hL_ge
    rw [le_rowInnerDist_iff (by omega)]
    exact hL_ge.1 ⟨0, by omega⟩
  have hle : rowInnerDist (L ⟨0, by omega⟩) ≤ (n - 1) / 2 := rowInnerDist_le_max hn hr_lat
  rw [isNormalMiDRow_iff, isNormalRow_iff, rowInnerDist_rowAddShift]
  exact ⟨⟨hr_shift_lat, rowAddShift_neg_apply_zero (by omega) _⟩, le_antisymm hle hge⟩

private lemma isNormalMiDRow_col0_of_mem_MiD {n : ℕ} (hn : 3 ≤ n) {L : LatinSquare (Fin n)}
    (hL : L ∈ MiD n) :
    IsNormalMiDRow (by omega : 0 < n)
      (rowAddShift (fun i ↦ L i ⟨0, by omega⟩)
        (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩))) := by
  have hc_lat : IsLatinRow (fun i ↦ L i ⟨0, by omega⟩) :=
    isLatinRow_iff.mpr (L.col_bijective ⟨0, by omega⟩)
  have hc_shift_lat : IsLatinRow (rowAddShift (fun i ↦ L i ⟨0, by omega⟩)
      (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩))) :=
    (addPerm n _).bijective.comp hc_lat
  have hge : (n - 1) / 2 ≤ rowInnerDist (fun i ↦ L i ⟨0, by omega⟩) := by
    rw [mem_MiD_iff] at hL
    have hL_ge := hL.ge
    rw [le_innerDist_iff (by omega)] at hL_ge
    rw [le_rowInnerDist_iff (by omega)]
    exact fun i ↦ hL_ge.2 i ⟨0, by omega⟩
  have hle : rowInnerDist (fun i ↦ L i ⟨0, by omega⟩) ≤ (n - 1) / 2 :=
    rowInnerDist_le_max hn hc_lat
  rw [isNormalMiDRow_iff, isNormalRow_iff, rowInnerDist_rowAddShift]
  exact ⟨⟨hc_shift_lat, rowAddShift_neg_apply_zero (by omega) _⟩, le_antisymm hle hge⟩

private lemma rowProduct_isRowProduct {n : ℕ} (hn : 0 < n) (s : Fin n)
    (d d' : Fin (n - 1) → Fin n) (hd : IsValidDiffRow d) (hd' : IsValidDiffRow d') :
    IsRowProduct (rowProduct hn s d d' hd hd') := by
  intro i₁ i₂
  have hto : (rowProduct hn s d d' hd hd').toFun =
      fromDiffMatrices hn s (fun _ ↦ d) (fun i _ ↦ d' i) := by
    funext i j
    rw [rowProduct_apply, rowProductTable_def]
  have hH : horizDiff (rowProduct hn s d d' hd hd').toFun = fun _ ↦ d := by
    rw [hto]
    exact horizDiff_fromDiffMatrices hn s (fun _ ↦ d) (fun i _ ↦ d' i)
  rw [hH]

private lemma rowProduct_mem_MiD_of_normal {n : ℕ} (hn : 3 ≤ n) (s : Fin n)
    (r_h r_v : {r : Fin n → Fin n // IsNormalMiDRow (by omega : 0 < n) r}) :
    rowProduct (by omega : 0 < n) s (diffRow r_h.1) (diffRow r_v.1)
        ((isLatinRow_iff_isValidDiffRow (by omega) r_h.1).mp r_h.2.1.1)
        ((isLatinRow_iff_isValidDiffRow (by omega) r_v.1).mp r_v.2.1.1) ∈ MiD n := by
  rw [mem_MiD_iff]
  have hge := rowProduct_innerDist_ge (by omega : 2 ≤ n) s r_h.1 r_v.1 r_h.2.1.1 r_v.2.1.1
  have hmin : (n - 1) / 2 ≤ min (rowInnerDist r_h.1) (rowInnerDist r_v.1) := by
    rw [r_h.2.2, r_v.2.2, min_self]
  exact le_antisymm (innerDist_le_max hn _) (hmin.trans hge)

private lemma rowProduct_row0_eq {n : ℕ} (hn : 0 < n) (s : Fin n)
    (d d' : Fin (n - 1) → Fin n) (hd : IsValidDiffRow d) (hd' : IsValidDiffRow d') :
    (rowProduct hn s d d' hd hd') ⟨0, hn⟩ = fromDiffRow hn s d := by
  funext j
  ext
  simp only [rowProduct_apply, rowProductTable_def, fromDiffMatrices_val, fromDiffRow_val]
  have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < 0), (d' k).val = 0 := by
    simp
  rw [h0, add_zero]

private lemma rowProduct_col0_eq {n : ℕ} (hn : 0 < n) (s : Fin n)
    (d d' : Fin (n - 1) → Fin n) (hd : IsValidDiffRow d) (hd' : IsValidDiffRow d') :
    (fun i ↦ rowProduct hn s d d' hd hd' i ⟨0, hn⟩) = fromDiffRow hn s d' := by
  funext i
  ext
  simp only [rowProduct_apply, rowProductTable_def, fromDiffMatrices_val, fromDiffRow_val]
  have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < 0), (d k).val = 0 := by
    simp
  rw [h0, add_zero]

private lemma rowAddShift_fromDiffRow_cancel {n : ℕ} (hn : 0 < n) (s : Fin n)
    (r : Fin n → Fin n) (hnorm : r ⟨0, hn⟩ = ⟨0, hn⟩) :
    rowAddShift (fromDiffRow hn s (diffRow r)) (finNegMod n s) = r := by
  have hdiff : diffRow (rowAddShift (fromDiffRow hn s (diffRow r)) (finNegMod n s)) =
      diffRow r := by
    rw [diffRow_rowAddShift, diffRow_fromDiffRow]
  have hzero : rowAddShift (fromDiffRow hn s (diffRow r)) (finNegMod n s) ⟨0, hn⟩ =
      ⟨0, hn⟩ := by
    simpa [fromDiffRow_zero] using rowAddShift_neg_apply_zero hn (fromDiffRow hn s (diffRow r))
  calc rowAddShift (fromDiffRow hn s (diffRow r)) (finNegMod n s)
    _ = fromDiffRow hn
        (rowAddShift (fromDiffRow hn s (diffRow r)) (finNegMod n s) ⟨0, hn⟩)
        (diffRow (rowAddShift (fromDiffRow hn s (diffRow r)) (finNegMod n s))) :=
        (fromDiffRow_diffRow hn _).symm
    _ = fromDiffRow hn (r ⟨0, hn⟩) (diffRow r) := by rw [hzero, hnorm, hdiff]
    _ = r := fromDiffRow_diffRow hn r

/-- Explicit bijection between maximum-inner-distance row-product Latin squares of order `n ≥ 3`
and triples `(s, r_h, r_v)` consisting of the top-left entry `s : Fin n`, normalized horizontal
row `r_h`, and normalized vertical row `r_v`. -/
def rowProductMiDEquivNormalRows {n : ℕ} (hn : 3 ≤ n) :
    {L : LatinSquare (Fin n) // IsRowProduct L ∧ L ∈ MiD n} ≃
      Fin n × {r : Fin n → Fin n // IsNormalMiDRow (by omega : 0 < n) r} ×
        {r : Fin n → Fin n // IsNormalMiDRow (by omega : 0 < n) r} where
  toFun L :=
    (L.1 ⟨0, by omega⟩ ⟨0, by omega⟩,
      ⟨rowAddShift (L.1 ⟨0, by omega⟩) (finNegMod n (L.1 ⟨0, by omega⟩ ⟨0, by omega⟩)),
        isNormalMiDRow_row0_of_mem_MiD hn L.2.2⟩,
      ⟨rowAddShift (fun i ↦ L.1 i ⟨0, by omega⟩)
          (finNegMod n (L.1 ⟨0, by omega⟩ ⟨0, by omega⟩)),
        isNormalMiDRow_col0_of_mem_MiD hn L.2.2⟩)
  invFun p :=
    let hd_h := (isLatinRow_iff_isValidDiffRow (by omega) p.2.1.1).mp p.2.1.2.1.1
    let hd_v := (isLatinRow_iff_isValidDiffRow (by omega) p.2.2.1).mp p.2.2.2.1.1
    ⟨rowProduct (by omega : 0 < n) p.1 (diffRow p.2.1.1) (diffRow p.2.2.1) hd_h hd_v,
      rowProduct_isRowProduct (by omega) p.1 _ _ hd_h hd_v,
      rowProduct_mem_MiD_of_normal hn p.1 p.2.1 p.2.2⟩
  left_inv L := by
    rcases L with ⟨L, hprod, hMiD⟩
    apply Subtype.ext
    apply LatinSquare.ext
    intro i j
    dsimp only
    rw [rowProduct_apply, rowProductTable_def]
    have hH : (fun _ : Fin n ↦ diffRow (rowAddShift (L ⟨0, by omega⟩)
        (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)))) = horizDiff L.toFun := by
      funext i' k
      rw [diffRow_rowAddShift]
      exact congrFun (hprod ⟨0, by omega⟩ i') k
    have hV : (fun (k : Fin (n - 1)) (_ : Fin n) ↦ diffRow (rowAddShift
        (fun a ↦ L a ⟨0, by omega⟩) (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩))) k) =
        vertDiff L.toFun := by
      funext k j'
      rw [diffRow_rowAddShift]
      exact ((isRowProduct_iff_vertDiff_col_eq (by omega) L).mp hprod k j').symm
    rw [hH, hV]
    exact congrFun (congrFun (fromDiffMatrices_diffMatrices (by omega) (by omega) L.toFun) i) j
  right_inv p := by
    rcases p with ⟨s, ⟨r_h, hr_h⟩, ⟨r_v, hr_v⟩⟩
    dsimp only
    set hd_h := (isLatinRow_iff_isValidDiffRow (by omega) r_h).mp hr_h.1.1
    set hd_v := (isLatinRow_iff_isValidDiffRow (by omega) r_v).mp hr_v.1.1
    set L := rowProduct (by omega : 0 < n) s (diffRow r_h) (diffRow r_v) hd_h hd_v
    have h00 : L ⟨0, by omega⟩ ⟨0, by omega⟩ = s := by
      rw [rowProduct_apply, rowProductTable_def, fromDiffMatrices_zero_zero]
    refine Prod.ext h00 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change rowAddShift (L ⟨0, by omega⟩)
        (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)) = r_h
      rw [h00, rowProduct_row0_eq]
      exact rowAddShift_fromDiffRow_cancel (by omega) s r_h hr_h.1.2
    · change rowAddShift (fun i ↦ L i ⟨0, by omega⟩)
        (finNegMod n (L ⟨0, by omega⟩ ⟨0, by omega⟩)) = r_v
      rw [h00, rowProduct_col0_eq]
      exact rowAddShift_fromDiffRow_cancel (by omega) s r_v hr_v.1.2

/-- Top-left entry of `rowProductMiDEquivNormalRows`. -/
@[simp] lemma rowProductMiDEquivNormalRows_apply_fst {n : ℕ} (hn : 3 ≤ n)
    (L : {L : LatinSquare (Fin n) // IsRowProduct L ∧ L ∈ MiD n}) :
    (rowProductMiDEquivNormalRows hn L).1 = L.1 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rfl

/-- Normalized horizontal row component of `rowProductMiDEquivNormalRows`. -/
@[simp] lemma rowProductMiDEquivNormalRows_apply_horiz {n : ℕ} (hn : 3 ≤ n)
    (L : {L : LatinSquare (Fin n) // IsRowProduct L ∧ L ∈ MiD n}) :
    (rowProductMiDEquivNormalRows hn L).2.1.1 =
      rowAddShift (L.1 ⟨0, by omega⟩) (finNegMod n (L.1 ⟨0, by omega⟩ ⟨0, by omega⟩)) := by
  rfl

/-- Normalized vertical row component of `rowProductMiDEquivNormalRows`. -/
@[simp] lemma rowProductMiDEquivNormalRows_apply_vert {n : ℕ} (hn : 3 ≤ n)
    (L : {L : LatinSquare (Fin n) // IsRowProduct L ∧ L ∈ MiD n}) :
    (rowProductMiDEquivNormalRows hn L).2.2.1 =
      rowAddShift (fun i ↦ L.1 i ⟨0, by omega⟩)
        (finNegMod n (L.1 ⟨0, by omega⟩ ⟨0, by omega⟩)) := by
  rfl

/-- Evaluating `(rowProductMiDEquivNormalRows hn).symm` on `(s, r_h, r_v)`. -/
@[simp] lemma rowProductMiDEquivNormalRows_symm_apply {n : ℕ} (hn : 3 ≤ n) (s : Fin n)
    (r_h r_v : {r : Fin n → Fin n // IsNormalMiDRow (by omega : 0 < n) r}) :
    ((rowProductMiDEquivNormalRows hn).symm (s, r_h, r_v)).1 =
      rowProduct (by omega : 0 < n) s (diffRow r_h.1) (diffRow r_v.1)
        ((isLatinRow_iff_isValidDiffRow (by omega) r_h.1).mp r_h.2.1.1)
        ((isLatinRow_iff_isValidDiffRow (by omega) r_v.1).mp r_v.2.1.1) := by
  rfl

/-- Exact count of maximum-inner-distance row-product Latin squares of order `n ≥ 3`:
`n * P(n)^2`. -/
theorem natCard_rowProduct_MiD {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {L : LatinSquare (Fin n) // IsRowProduct L ∧ L ∈ MiD n} =
      n * (evenMiDPathCount n) ^ 2 := by
  rw [Nat.card_congr (rowProductMiDEquivNormalRows hn), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    ← evenMiDPathCount_of_pos (by omega : 0 < n)]
  ring

end RowProductEnumeration

/-! ### Order-4 Boundary Behavior -/

section OrderFourBoundary

/-- Every Latin square of order `4` achieves the maximum inner distance `(4 - 1) / 2 = 1`. -/
theorem mem_MiD_of_order_four (L : LatinSquare (Fin 4)) : L ∈ MiD 4 := by
  rw [mem_MiD_iff]
  have hle : innerDist L ≤ (4 - 1) / 2 := innerDist_le_max (by omega) L
  have hge : 1 ≤ innerDist L := innerDist_pos (by omega) L
  omega

/-- At order `4`, there exists a maximum-inner-distance Latin square (the Klein-four XOR table)
that is neither circulant, back-circulant, nor a row product. -/
theorem exists_mem_MiD_four_not_classified :
    ∃ L : LatinSquare (Fin 4),
      L ∈ MiD 4 ∧ ¬ IsCirculant L ∧ ¬ IsBackCirculant L ∧ ¬ IsRowProduct L := by
  have hrow_inj : ∀ i a b : Fin 4,
      (i.val ^^^ a.val) % 4 = (i.val ^^^ b.val) % 4 → a = b := by decide
  have hcol_inj : ∀ j a b : Fin 4,
      (a.val ^^^ j.val) % 4 = (b.val ^^^ j.val) % 4 → a = b := by decide
  let L : LatinSquare (Fin 4) :=
    { toFun := fun i j ↦ ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by omega)⟩
      row_bijective := fun i ↦ (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ hrow_inj i a b (congrArg Fin.val h), rfl⟩
      col_bijective := fun j ↦ (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ hcol_inj j a b (congrArg Fin.val h), rfl⟩ }
  refine ⟨L, mem_MiD_of_order_four L, ?_, ?_, ?_⟩
  · intro hcirc
    have h := congrArg Fin.val (hcirc 0 1)
    dsimp only [L] at h
    revert h; decide
  · intro hbc
    have h := congrArg Fin.val (hbc 0 1)
    dsimp only [L] at h
    revert h; decide
  · intro hprod
    have h := congrArg Fin.val (congrFun (hprod 0 1) 0)
    simp only [horizDiff_apply, finSubMod_val, L] at h
    revert h; decide

private noncomputable def latinSquareEquivPermProdRowZeroId {n : ℕ} (hn : 0 < n) :
    LatinSquare (Fin n) ≃
      Equiv.Perm (Fin n) × {L : LatinSquare (Fin n) // ∀ j : Fin n, L ⟨0, hn⟩ j = j} where
  toFun L :=
    (L.rowEquiv ⟨0, hn⟩,
      ⟨L.isotopicMap (Equiv.refl _) (L.rowEquiv ⟨0, hn⟩) (Equiv.refl _), fun j ↦ by
        simp only [isotopicMap_apply, Equiv.refl_apply, Equiv.refl_symm]
        exact (L.rowEquiv ⟨0, hn⟩).apply_symm_apply j⟩)
  invFun p := p.2.1.isotopicMap (Equiv.refl _) p.1.symm (Equiv.refl _)
  left_inv L := by
    apply LatinSquare.ext
    intro i j
    simp only [isotopicMap_apply, Equiv.refl_apply, Equiv.refl_symm, Equiv.symm_symm]
    exact congrArg (L i) ((L.rowEquiv ⟨0, hn⟩).symm_apply_apply j)
  right_inv p := by
    rcases p with ⟨σ, ⟨L, hL⟩⟩
    have hrow :
        (L.isotopicMap (Equiv.refl _) σ.symm (Equiv.refl _)).rowEquiv ⟨0, hn⟩ = σ := by
      ext j
      simp only [rowEquiv_apply, isotopicMap_apply, Equiv.refl_apply, Equiv.refl_symm,
        Equiv.symm_symm, hL]
    apply Prod.ext hrow
    apply Subtype.ext
    apply LatinSquare.ext
    intro i j
    simp only [isotopicMap_apply, Equiv.refl_apply, Equiv.refl_symm]
    rw [hrow]
    exact congrArg (L i) (σ.apply_symm_apply j)

/-- `24` divides `|MiD(4)|` since `Equiv.Perm (Fin 4)` acts freely on the columns of
`LatinSquare (Fin 4)` and `MiD 4 = Set.univ`. -/
theorem dvd_natCard_MiD_four : 24 ∣ Nat.card (MiD 4) := by
  have hmid : MiD 4 ≃ LatinSquare (Fin 4) :=
    { toFun := Subtype.val
      invFun := fun L ↦ ⟨L, mem_MiD_of_order_four L⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hmid, Nat.card_congr (latinSquareEquivPermProdRowZeroId (by omega)),
    Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 4)),
    Fintype.card_perm, Fintype.card_fin]
  exact dvd_mul_right 24 _

/-- At order `4`, the even-order enumeration formula `n * (P(n)^2 + 2 * n)` fails:
`|MiD(4)| ≠ 4 * (P(4)^2 + 2 * 4)`. -/
theorem natCard_MiD_four_ne :
    Nat.card (MiD 4) ≠ 4 * (evenMiDPathCount 4 ^ 2 + 2 * 4) := by
  have hP4 : evenMiDPathCount 4 = 6 := by
    have h := evenMiDPathCount_eq (m := 2) (by omega)
    simpa using h
  rw [hP4]
  intro heq
  have hdvd := dvd_natCard_MiD_four
  rw [heq] at hdvd
  revert hdvd
  decide

end OrderFourBoundary

/-! ### Section 2.1 Monotonicity Conjecture -/

section MonotonicityConjecture

/-- Conjecture (Section 2.1): for order `n`, the count `|LS(n, k)|` of Latin squares of order `n`
and inner distance `k` is nonincreasing in `k` over `1 ≤ k ≤ ⌊(n - 1) / 2⌋`. -/
def InnerDistMonotone (n : ℕ) : Prop :=
  ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ (n - 1) / 2 →
    Nat.card (LS n k₂) ≤ Nat.card (LS n k₁)

/-- Characterization of `InnerDistMonotone`. -/
@[grind =] lemma innerDistMonotone_iff (n : ℕ) :
    InnerDistMonotone n ↔
      ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ (n - 1) / 2 →
        Nat.card (LS n k₂) ≤ Nat.card (LS n k₁) :=
  Iff.rfl

/-- Adjacent-step formulation of `InnerDistMonotone`: `|LS(n, k)|` is nonincreasing on
`1 ≤ k ≤ ⌊(n - 1) / 2⌋` iff `|LS(n, k + 1)| ≤ |LS(n, k)|` whenever `1 ≤ k` and
`k + 1 ≤ ⌊(n - 1) / 2⌋`. -/
theorem innerDistMonotone_step_iff (n : ℕ) :
    InnerDistMonotone n ↔
      ∀ k : ℕ, 1 ≤ k → k + 1 ≤ (n - 1) / 2 →
        Nat.card (LS n (k + 1)) ≤ Nat.card (LS n k) := by
  rw [innerDistMonotone_iff]
  constructor
  · intro h k hk1 hk2
    exact h k (k + 1) hk1 (Nat.le_succ k) hk2
  · intro h k₁ k₂ hk₁ hle hk₂
    induction k₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k hki ih =>
      exact (h k (by omega) hk₂).trans (ih (by omega))

/-- Every order `n ≤ 4` satisfies the inner-distance monotonicity conjecture since
`⌊(n - 1) / 2⌋ ≤ 1`. -/
theorem innerDistMonotone_of_le_four {n : ℕ} (hn : n ≤ 4) : InnerDistMonotone n := by
  rw [innerDistMonotone_iff]
  intro k₁ k₂ hk₁ hle hk₂
  have hhalf : (n - 1) / 2 ≤ 1 := by omega
  have heq : k₂ = k₁ := by omega
  rw [heq]

end MonotonicityConjecture

end Papers.arxiv_2112_13912
