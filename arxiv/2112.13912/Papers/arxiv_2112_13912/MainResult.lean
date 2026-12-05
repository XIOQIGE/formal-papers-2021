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

public import Papers.arxiv_2112_13912.Type2Squares
public import Papers.arxiv_2112_13912.RowProductCounts

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Main Enumeration Theorem for Maximum Inner Distance Latin Squares

Lean 4 formalization of Theorem 3.17 and the abstract enumeration theorem
from Omar Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares*
(`arXiv:2112.13912v1`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `natCard_MiD_even`, `natCard_MiD_of_even_eq_pathCount`, `natCard_MiD_of_even`,
  `natCard_MiD_four_mul`, `natCard_MiD_four_mul_add_two`: exact even-order count
  `|MiD(n)| = n * (P(n)^2 + 2 * n)` for all even `n ≥ 6`.
- `natCard_MiD_eq_pathCount`, `natCard_MiD`: combined odd- and even-order formula for all
  `n ≥ 5`.
- `natCard_MiD_five`, `natCard_MiD_six`, `natCard_MiD_eight`: concrete order evaluations
  verifying joint non-vacuity and exact arithmetic (`20`, `672`, and `2720`).

## Source correspondence

- Abstract (`main.tex`, lines 48–57):
  `natCard_MiD_eq_pathCount`, `natCard_MiD`.
- Section 3.4 (`main.tex`, Theorem 3.17 `\label{main result}`,
  lines 1117–1128): `natCard_MiD_even`, `natCard_MiD_of_even_eq_pathCount`, `natCard_MiD_of_even`,
  `natCard_MiD_four_mul`, `natCard_MiD_four_mul_add_two`.

## Formalization Notes

None in this main-enumeration module (at `n = 4`, the order-4 boundary excluded in Section 1,
`natCard_MiD_four_ne` in `RowProductCounts` confirms the even-order formula does not apply).
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

section MainEnumeration

private lemma natCard_circulant_not_rowProduct_MiD {m : ℕ} (hm : 3 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} = 4 * m ^ 2 := by
  classical
  let e : {L : LatinSquare (Fin (2 * m)) // IsCirculant L ∧ L ∈ MiD (2 * m)} ≃
      {L : LatinSquare (Fin (2 * m)) //
          IsCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} ⊕
        {L : LatinSquare (Fin (2 * m)) //
          IsCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m)} :=
    { toFun := fun ⟨L, hc, hL⟩ ↦
        if hrp : IsRowProduct L then Sum.inr ⟨L, hc, hrp, hL⟩
        else Sum.inl ⟨L, hc, hrp, hL⟩
      invFun := fun
        | Sum.inl ⟨L, hc, _, hL⟩ => ⟨L, hc, hL⟩
        | Sum.inr ⟨L, hc, _, hL⟩ => ⟨L, hc, hL⟩
      left_inv := fun ⟨L, hc, hL⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨L, hc, hnrp, hL⟩ => by dsimp only; split_ifs; rfl
        | Sum.inr ⟨L, hc, hrp, hL⟩ => by dsimp only; split_ifs; rfl }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, natCard_circulant_MiD (by omega),
    natCard_circulant_rowProduct_MiD (by omega)] at hsum
  by_cases h2m : 2 ∣ m
  · simp only [h2m, ↓reduceIte] at hsum
    have hadd :
        Nat.card {L : LatinSquare (Fin (2 * m)) //
            IsCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} + 2 * (2 * m) =
          4 * m ^ 2 + 2 * (2 * m) := by
      rw [← hsum]; ring
    exact Nat.add_right_cancel hadd
  · simp only [h2m, ↓reduceIte, add_zero] at hsum
    rw [← hsum]; ring

private lemma natCard_backCirculant_not_rowProduct_MiD {m : ℕ} (hm : 3 ≤ m) :
    Nat.card {L : LatinSquare (Fin (2 * m)) //
      IsBackCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} = 4 * m ^ 2 := by
  classical
  let e : {L : LatinSquare (Fin (2 * m)) // IsBackCirculant L ∧ L ∈ MiD (2 * m)} ≃
      {L : LatinSquare (Fin (2 * m)) //
          IsBackCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} ⊕
        {L : LatinSquare (Fin (2 * m)) //
          IsBackCirculant L ∧ IsRowProduct L ∧ L ∈ MiD (2 * m)} :=
    { toFun := fun ⟨L, hbc, hL⟩ ↦
        if hrp : IsRowProduct L then Sum.inr ⟨L, hbc, hrp, hL⟩
        else Sum.inl ⟨L, hbc, hrp, hL⟩
      invFun := fun
        | Sum.inl ⟨L, hbc, _, hL⟩ => ⟨L, hbc, hL⟩
        | Sum.inr ⟨L, hbc, _, hL⟩ => ⟨L, hbc, hL⟩
      left_inv := fun ⟨L, hbc, hL⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨L, hbc, hnrp, hL⟩ => by dsimp only; split_ifs; rfl
        | Sum.inr ⟨L, hbc, hrp, hL⟩ => by dsimp only; split_ifs; rfl }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, natCard_backCirculant_MiD (by omega),
    natCard_backCirculant_rowProduct_MiD (by omega)] at hsum
  by_cases h2m : 2 ∣ m
  · simp only [h2m, ↓reduceIte] at hsum
    have hadd :
        Nat.card {L : LatinSquare (Fin (2 * m)) //
            IsBackCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} + 2 * (2 * m) =
          4 * m ^ 2 + 2 * (2 * m) := by
      rw [← hsum]; ring
    exact Nat.add_right_cancel hadd
  · simp only [h2m, ↓reduceIte, add_zero] at hsum
    rw [← hsum]; ring

/-- Even-order enumeration in terms of the path count: for `m ≥ 3`,
`|MiD(2 * m)| = 2 * m * (P(2 * m)^2 + 4 * m)`. -/
theorem natCard_MiD_even {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (MiD (2 * m)) = 2 * m * ((evenMiDPathCount (2 * m)) ^ 2 + 4 * m) := by
  classical
  let e : MiD (2 * m) ≃
      {L : LatinSquare (Fin (2 * m)) // IsRowProduct L ∧ L ∈ MiD (2 * m)} ⊕
        ({L : LatinSquare (Fin (2 * m)) //
            IsCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)} ⊕
          {L : LatinSquare (Fin (2 * m)) //
            IsBackCirculant L ∧ ¬ IsRowProduct L ∧ L ∈ MiD (2 * m)}) :=
    { toFun := fun ⟨L, hL⟩ ↦
        if hrp : IsRowProduct L then Sum.inl ⟨L, hrp, hL⟩
        else if hc : IsCirculant L then Sum.inr (Sum.inl ⟨L, hc, hrp, hL⟩)
        else Sum.inr (Sum.inr ⟨L, by
          rcases mem_MiD_even_classification hm hL with hcirc | hbc | hrp'
          · exact False.elim (hc hcirc)
          · exact hbc
          · exact False.elim (hrp hrp'), hrp, hL⟩)
      invFun := fun
        | Sum.inl L => ⟨L.1, L.2.2⟩
        | Sum.inr (Sum.inl L) => ⟨L.1, L.2.2.2⟩
        | Sum.inr (Sum.inr L) => ⟨L.1, L.2.2.2⟩
      left_inv := fun ⟨L, hL⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨L, hrp, hL⟩ => by dsimp only; split_ifs; rfl
        | Sum.inr (Sum.inl ⟨L, hc, hnrp, hL⟩) => by dsimp only; split_ifs; rfl
        | Sum.inr (Sum.inr ⟨L, hbc, hnrp, hL⟩) => by
            have hnc : ¬ IsCirculant L := fun hc ↦
              isCirculant_not_isBackCirculant (by omega) L hc hbc
            dsimp only; split_ifs; rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, natCard_rowProduct_MiD (by omega),
    natCard_circulant_not_rowProduct_MiD hm, natCard_backCirculant_not_rowProduct_MiD hm]
  ring

/-- Even-order enumeration for any even `n ≥ 6` in terms of `evenMiDPathCount n`:
`|MiD(n)| = n * (P(n)^2 + 2 * n)`. -/
theorem natCard_MiD_of_even_eq_pathCount {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    Nat.card (MiD n) = n * ((evenMiDPathCount n) ^ 2 + 2 * n) := by
  rcases even_iff_two_dvd.mp heven with ⟨m, rfl⟩
  rw [natCard_MiD_even (by omega)]
  ring

/-- Closed-form even-order enumeration for any even `n ≥ 6`:
`|MiD(n)| = n * ((if 4 ∣ n then n^2 / 4 + 2 else n^2 / 4 + 1)^2 + 2 * n)`. -/
theorem natCard_MiD_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    Nat.card (MiD n) =
      n * ((if 4 ∣ n then n ^ 2 / 4 + 2 else n ^ 2 / 4 + 1) ^ 2 + 2 * n) := by
  rw [natCard_MiD_of_even_eq_pathCount hn heven, evenMiDPathCount_of_even (by omega) heven]

/-- Closed-form enumeration for orders divisible by `4` (`n = 4 * k`, `k ≥ 2`):
`|MiD(4k)| = 4k * ((4k^2 + 2)^2 + 8k)`. -/
theorem natCard_MiD_four_mul {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (MiD (4 * k)) = 4 * k * ((4 * k ^ 2 + 2) ^ 2 + 8 * k) := by
  rw [natCard_MiD_of_even_eq_pathCount (by omega) ⟨2 * k, by ring⟩,
    evenMiDPathCount_four_mul (by omega)]
  ring

/-- Closed-form enumeration for orders `n = 4 * k + 2` (`k ≥ 1`):
`|MiD(4k + 2)| = (4k + 2) * ((4k^2 + 4k + 2)^2 + 8k + 4)`. -/
theorem natCard_MiD_four_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (MiD (4 * k + 2)) = (4 * k + 2) * ((4 * k ^ 2 + 4 * k + 2) ^ 2 + 8 * k + 4) := by
  rw [natCard_MiD_of_even_eq_pathCount (by omega) ⟨2 * k + 1, by ring⟩,
    evenMiDPathCount_four_mul_add_two hk]
  ring

/-- Unified odd- and even-order enumeration in terms of `evenMiDPathCount n` for all `n ≥ 5`:
`4 * n` if `n` is odd, and `n * (P(n)^2 + 2 * n)` if `n` is even. -/
theorem natCard_MiD_eq_pathCount {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (MiD n) =
      if Odd n then 4 * n else n * ((evenMiDPathCount n) ^ 2 + 2 * n) := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hno : ¬ Odd n := (Nat.not_odd_iff_even).mpr heven
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hno h)]
    rcases even_iff_two_dvd.mp heven with ⟨m, rfl⟩
    exact natCard_MiD_of_even_eq_pathCount (by omega) heven
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hodd)]
    exact natCard_MiD_of_odd (by omega) hodd

/-- Unified closed-form enumeration of maximum-inner-distance Latin squares for all `n ≥ 5`:
`4 * n` if `n` is odd, and `n * (P(n)^2 + 2 * n)` with `P(n) = n^2 / 4 + 2` (if `4 ∣ n`) or
`n^2 / 4 + 1` (if `4 ∤ n`) if `n` is even. -/
theorem natCard_MiD {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (MiD n) =
      if Odd n then 4 * n
      else n * ((if 4 ∣ n then n ^ 2 / 4 + 2 else n ^ 2 / 4 + 1) ^ 2 + 2 * n) := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hno : ¬ Odd n := (Nat.not_odd_iff_even).mpr heven
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hno h)]
    rcases even_iff_two_dvd.mp heven with ⟨m, rfl⟩
    exact natCard_MiD_of_even (by omega) heven
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hodd)]
    exact natCard_MiD_of_odd (by omega) hodd

/-- Concrete verification at order `5`: `|MiD(5)| = 20`. -/
theorem natCard_MiD_five : Nat.card (MiD 5) = 20 := by
  have h := natCard_MiD (n := 5) (by omega)
  have ho : Odd 5 := ⟨2, by omega⟩
  simpa [ho] using h

/-- Concrete verification at order `6`: `|MiD(6)| = 672`. -/
theorem natCard_MiD_six : Nat.card (MiD 6) = 672 := by
  have h := natCard_MiD_four_mul_add_two (k := 1) (by omega)
  simpa using h

/-- Concrete verification at order `8`: `|MiD(8)| = 2720`. -/
theorem natCard_MiD_eight : Nat.card (MiD 8) = 2720 := by
  have h := natCard_MiD_four_mul (k := 2) (by omega)
  simpa using h

end MainEnumeration

end Papers.arxiv_2112_13912
