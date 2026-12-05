module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06437.Algorithm
public import Papers.arxiv_2107_06437.SudokuBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sudoku Latin Square Constructions and Exact Maximum Inner Distances

Generalized-algorithm constructions and exact maximum inner distances `sudokuMaxInnerDist a b`
for `(a, b)`-Sudoku Latin squares from Section 4 of Omar A. Garcia (Omar Aceval), Paige Beidelman,
Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun, *Distance in Latin Squares*
(`arXiv:2107.06437`, `main.tex`, `lines 453–559`, `694–715`,
`768–780`).

## Main declarations

* `sudokuTwoSquare`, `isSudoku_sudokuTwoSquare`, `innerDist_sudokuTwoSquare`,
  `sudokuMaxInnerDist_two_left`, `sudokuMaxInnerDist_two_right`: `(2, b)`-Sudoku construction
  (`r = b`, `c = b - 1`, `α = 1`, `β = 1` if `b` is odd else `2 * b`) and exact value
  `sudokuMaxInnerDist 2 b = sudokuMaxInnerDist b 2 = b - 1` for `2 ≤ b`.
* `sudokuOddRightSquare`, `isSudoku_sudokuOddRightSquare`, `innerDist_sudokuOddRightSquare`,
  `sudokuMaxInnerDist_ge_of_odd_right`: `(a, b)`-Sudoku construction for odd `b` and general
  lower bound `(a * b - a) / 2 ≤ sudokuMaxInnerDist a b` for `1 ≤ a ≤ b` with `b` odd.
* `fig9Square`, `isSudoku_fig9Square`, `fig9Square_innerDist_eq_three`,
  `sudokuMaxInnerDist_three_three`: concrete `9 × 9` `(3, 3)`-Sudoku witness of Figure 9
  attaining `sudokuMaxInnerDist 3 3 = 3`.
* `sudokuMaxInnerDist_ge_of_odd_mod_four_zero`, `sudokuMaxInnerDist_ge_of_odd_mod_four_two`:
  lower bounds `(a * b - min (2 * a) b) / 2 ≤ sudokuMaxInnerDist a b` when `a` is odd and
  `b ≡ 0 (mod 4)`, and `(a * b - min (4 * a) b) / 2 ≤ sudokuMaxInnerDist a b` when `a` is odd
  and `b ≡ 2 (mod 4)`.
* `sudokuMaxInnerDist_five_odd`, `sudokuMaxInnerDist_three_odd_or_four`: exact formulas
  `sudokuMaxInnerDist 5 b = (5 * b - 5) / 2` for odd `5 ≤ b` and
  `sudokuMaxInnerDist 3 b = (3 * b - 3) / 2` for odd `3 ≤ b` or `b = 4`.

## Source correspondence

`main.tex`, Section 4:
* Theorem 4.2 (`\label{(2,b) case}`, `lines 453–477`): `sudokuTwoSquare`,
  `isSudoku_sudokuTwoSquare`, `innerDist_sudokuTwoSquare`, `sudokuMaxInnerDist_two_left`,
  `sudokuMaxInnerDist_two_right`.
* Theorem 4.4 (`\label{a by odd}`, `lines 506–539`): `sudokuOddRightSquare`,
  `isSudoku_sudokuOddRightSquare`, `innerDist_sudokuOddRightSquare`,
  `sudokuMaxInnerDist_ge_of_odd_right`.
* Figure 9 (`\label{fig:(3,3)ex}`, `lines 541–558`): `fig9Square`, `isSudoku_fig9Square`,
  `fig9Square_innerDist_eq_three`, `sudokuMaxInnerDist_three_three`.
* Theorem 4.8 (`\label{odd,0mod4}`, `lines 694–705`): `sudokuMaxInnerDist_ge_of_odd_mod_four_zero`.
* Theorem 4.9 (`\label{odd,2mod4}`, `lines 707–714`): `sudokuMaxInnerDist_ge_of_odd_mod_four_two`.
* Theorem 4.11 (`\label{(5,odd)}`, `lines 768–773`): `sudokuMaxInnerDist_five_odd`.
* Theorem 4.12 (`\label{(3,odd)}`, `lines 775–780`): `sudokuMaxInnerDist_three_odd_or_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

/-! ### Shared Arithmetic and Generalized-Algorithm Sudoku Helpers -/

section Helpers

private lemma adjDist_zero_zmodToFin_natCast_of_le_half {n k : ℕ} [NeZero n] (hk : k ≤ n / 2) :
    adjDist 0 (zmodToFin n (k : ZMod n)) = k := by
  rw [adjDist_eq_valMinAbs, map_zero, zero_sub, finToZMod_zmodToFin,
    ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natCast_of_le_half hk, Int.natAbs_natCast]

private lemma eq_of_div_eq_of_dvd_sub {m x y : ℕ} (hm : 0 < m)
    (hdiv : x / m = y / m) (hdvd : (m : ℤ) ∣ (x : ℤ) - y) : x = y := by
  have hx : x = m * (y / m) + x % m := by rw [← hdiv]; exact (Nat.div_add_mod x m).symm
  have hy : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
  have hlt : ((x : ℤ) - y).natAbs < (m : ℤ).natAbs := by
    have hxm := Nat.mod_lt x hm
    have hym := Nat.mod_lt y hm
    rw [Int.natAbs_natCast]
    omega
  have h0 := Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
  omega

private lemma coprime_nat_sub_two_of_odd_half {n : ℕ} (hn4 : 4 ≤ n) (heven : Even n)
    (hodd : Odd ((n - 2) / 2)) : Nat.Coprime n ((n - 2) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd n ((n - 2) / 2)
  have hdn : g ∣ n := Nat.gcd_dvd_left n ((n - 2) / 2)
  have hdh : g ∣ (n - 2) / 2 := Nat.gcd_dvd_right n ((n - 2) / 2)
  have heq : 2 * ((n - 2) / 2) + 2 = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hd2 : g ∣ 2 := (Nat.dvd_add_right (hdh.mul_left 2)).mp (heq.symm ▸ hdn)
  have hle2 : g ≤ 2 := Nat.le_of_dvd two_pos hd2
  obtain ⟨u, hu⟩ := hdn
  obtain ⟨v, hv⟩ := hdh
  obtain ⟨w, hw⟩ := hodd
  change g = 1
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2) with h | h | h <;> rw [h] at hu hv ⊢ <;> omega

private lemma coprime_nat_sub_four_of_odd_half {n : ℕ} (hn6 : 6 ≤ n) (heven : Even n)
    (hodd : Odd ((n - 4) / 2)) : Nat.Coprime n ((n - 4) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd n ((n - 4) / 2)
  have hdn : g ∣ n := Nat.gcd_dvd_left n ((n - 4) / 2)
  have hdh : g ∣ (n - 4) / 2 := Nat.gcd_dvd_right n ((n - 4) / 2)
  have heq : 2 * ((n - 4) / 2) + 4 = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hd4 : g ∣ 4 := (Nat.dvd_add_right (hdh.mul_left 2)).mp (heq.symm ▸ hdn)
  have hle4 : g ≤ 4 := Nat.le_of_dvd (by omega) hd4
  obtain ⟨u, hu⟩ := hdn
  obtain ⟨v, hv⟩ := hdh
  obtain ⟨w, hw⟩ := hodd
  change g = 1
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4) with h | h | h | h | h <;>
    rw [h] at hu hv ⊢ <;> omega

private lemma isSudoku_genAlgoSquare_unit_beta {u v r c : ℕ} [NeZero (u * v)]
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hα : Nat.Coprime ((u * v : ℕ) : ℤ).natAbs (r : ℤ).natAbs)
    (hβ : Nat.Coprime (1 : ℤ).natAbs (c : ℤ).natAbs)
    (hgcd_c : Nat.gcd (u * v) c = u) :
    IsSudoku u v (genAlgoSquare (u * v) r c ((u * v : ℕ) : ℤ) 1 hα hβ) := by
  have huv_pos : 0 < u * v := Nat.mul_pos (by omega) (by omega)
  rw [isSudoku_iff]
  refine ⟨rfl, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
  have hC : genAlgoStackLen (u * v) (c : ℤ) = v := by
    change u * v / Nat.gcd (u * v) (c : ℤ).natAbs = v
    rw [Int.natAbs_natCast, hgcd_c, Nat.mul_div_cancel_left _ (by omega : 0 < u)]
  have hzero : (u : ZMod (u * v)) * (v : ZMod (u * v)) = 0 := by
    norm_cast; exact ZMod.natCast_self _
  apply congrArg (finToZMod (u * v)) at heq
  simp only [genAlgoSquare_apply, genAlgoEntry_apply, finToZMod_zmodToFin, hC] at heq
  dsimp only [bandIndex_apply, stackIndex_apply] at hband hstack
  rw [hstack] at heq
  push_cast at heq
  simp only [hzero, zero_mul, add_zero, one_mul] at heq
  have hmod : (c : ℤ) * ((j₁.val : ℤ) - j₂.val) ≡
      (r : ℤ) * ((i₂.val : ℤ) - i₁.val) [ZMOD (u * v)] := by
    rw [Int.modEq_iff_dvd]
    have hdiv_nat : (((u * v : ℕ) : ℤ)) ∣
        (r : ℤ) * ((i₂.val : ℤ) - i₁.val) - (c : ℤ) * ((j₁.val : ℤ) - j₂.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hsub := neg_eq_zero.mpr (sub_eq_zero.mpr heq)
      convert hsub using 1
      ring
    simpa using hdiv_nat
  have hdvd_r : (u : ℤ) ∣ (r : ℤ) * ((i₂.val : ℤ) - i₁.val) := by
    have hgcd := gcd_dvd_of_mul_modEq hmod
    have hgu : Int.gcd ((u * v : ℕ) : ℤ) (c : ℤ) = u := by
      change Nat.gcd ((u * v : ℕ) : ℤ).natAbs (c : ℤ).natAbs = u
      rw [Int.natAbs_natCast, Int.natAbs_natCast, hgcd_c]
    rwa [hgu] at hgcd
  have hcop_ur : Nat.Coprime u r := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast] at hα
    exact hα.coprime_dvd_left (dvd_mul_right u v)
  have hdvd_i : (u : ℤ) ∣ (i₂.val : ℤ) - i₁.val := by
    have hnat : u ∣ ((i₂.val : ℤ) - i₁.val).natAbs :=
      hcop_ur.dvd_of_dvd_mul_left
        (by rw [← Int.natAbs_natCast r, ← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_r)
    exact Int.ofNat_dvd_left.mpr hnat
  have hi : i₁ = i₂ :=
    Fin.ext (eq_of_div_eq_of_dvd_sub (m := u) (by omega) hband.symm hdvd_i).symm
  subst hi
  have hmod0 : (c : ℤ) * ((j₁.val : ℤ) - j₂.val) ≡ 0 [ZMOD (u * v)] := by
    simpa [sub_self, mul_zero] using hmod
  have hdvd_j : (v : ℤ) ∣ (j₁.val : ℤ) - j₂.val := by
    have hdiv := div_gcd_dvd_of_mul_modEq_zero huv_pos hmod0
    have hgu : Int.gcd ((u * v : ℕ) : ℤ) (c : ℤ) = u := by
      change Nat.gcd ((u * v : ℕ) : ℤ).natAbs (c : ℤ).natAbs = u
      rw [Int.natAbs_natCast, Int.natAbs_natCast, hgcd_c]
    rwa [hgu, Nat.mul_div_cancel_left _ (by omega : 0 < u)] at hdiv
  exact ⟨rfl, Fin.ext (eq_of_div_eq_of_dvd_sub (m := v) (by omega) hstack hdvd_j)⟩

private lemma innerDist_genAlgoSquare_unit_beta {u v r c : ℕ} [NeZero (u * v)]
    (huv : 2 ≤ u * v)
    (hr1 : 1 ≤ r) (hrn : r < u * v) (hc1 : 1 ≤ c) (hcn : c < u * v)
    (hα : Nat.Coprime ((u * v : ℕ) : ℤ).natAbs (r : ℤ).natAbs)
    (hβ : Nat.Coprime (1 : ℤ).natAbs (c : ℤ).natAbs)
    (hgcd_c : Nat.gcd (u * v) c = u)
    (hr_half : r ≤ (u * v) / 2) (hcr : c ≤ r)
    (hc1_half : 1 < u → c + 1 ≤ (u * v) / 2) :
    innerDist (genAlgoSquare (u * v) r c ((u * v : ℕ) : ℤ) 1 hα hβ) = c := by
  rw [innerDist_genAlgoSquare_eq huv (by exact_mod_cast hr1) (by exact_mod_cast hrn)
    (by exact_mod_cast hc1) (by exact_mod_cast hcn)]
  have hgr : ¬ 1 < Nat.gcd (u * v) (r : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast] at hα
    rw [Int.natAbs_natCast, hα.gcd_eq_one]; omega
  have hgc : Nat.gcd (u * v) (c : ℤ).natAbs = u := by
    rw [Int.natAbs_natCast, hgcd_c]
  have hdist_r : adjDist 0 (zmodToFin (u * v) ((r : ℤ) : ZMod (u * v))) = r := by
    simpa using adjDist_zero_zmodToFin_natCast_of_le_half hr_half
  have hdist_c : adjDist 0 (zmodToFin (u * v) ((c : ℤ) : ZMod (u * v))) = c := by
    simpa using adjDist_zero_zmodToFin_natCast_of_le_half (hcr.trans hr_half)
  simp only [hgr, ↓reduceIte, hgc, hdist_r, hdist_c]
  by_cases hu1 : 1 < u
  · have hdist_c1 :
        adjDist 0 (zmodToFin (u * v) (((c : ℤ) + 1 : ℤ) : ZMod (u * v))) = c + 1 := by
      have hcast : (((c : ℤ) + 1 : ℤ) : ZMod (u * v)) = ((c + 1 : ℕ) : ZMod (u * v)) := by
        push_cast; rfl
      rw [hcast]
      exact adjDist_zero_zmodToFin_natCast_of_le_half (hc1_half hu1)
    simp only [hu1, ↓reduceIte, hdist_c1]
    omega
  · simp only [hu1, ↓reduceIte]
    omega

end Helpers

/-! ### Theorem 4.2: `(2, b)`-Sudoku Latin Squares -/

section TwoByB

private lemma coprime_two_mul_self_sub_one {b : ℕ} (hb : 2 ≤ b) (heven : ¬ Odd b) :
    Nat.Coprime (2 * b) (b - 1) := by
  have hcop2 : Nat.Coprime 2 (b - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd2 : Nat.gcd 2 (b - 1) ∣ 2 := Nat.gcd_dvd_left 2 (b - 1)
    have hd_sub : Nat.gcd 2 (b - 1) ∣ b - 1 := Nat.gcd_dvd_right 2 (b - 1)
    have hle : Nat.gcd 2 (b - 1) ≤ 2 := Nat.le_of_dvd two_pos hd2
    rcases (by omega : Nat.gcd 2 (b - 1) = 0 ∨ Nat.gcd 2 (b - 1) = 1 ∨
      Nat.gcd 2 (b - 1) = 2) with h | h | h
    · rw [h] at hd_sub; obtain ⟨u, hu⟩ := hd_sub; omega
    · exact h
    · exfalso; rw [h] at hd_sub; obtain ⟨u, hu⟩ := hd_sub; exact heven ⟨u, by omega⟩
  have hcopb : Nat.Coprime b (b - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 := Nat.gcd_dvd_left b (b - 1)
    have hd2 := Nat.gcd_dvd_right b (b - 1)
    have hsum : Nat.gcd b (b - 1) ∣ b - 1 + 1 ↔ Nat.gcd b (b - 1) ∣ 1 := Nat.dvd_add_right hd2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hsum
    exact Nat.dvd_one.mp (hsum.mp hd1)
  exact hcop2.mul_left hcopb

/-- Coprimality of `β = 1` (`b` odd) or `β = 2 * b` (`b` even) with `c = b - 1` for `2 ≤ b`. -/
lemma coprime_sudokuTwo_beta (b : ℕ) (hb : 2 ≤ b) :
    Nat.Coprime (if Odd b then (1 : ℤ) else ((2 * b : ℕ) : ℤ)).natAbs
      (((b - 1 : ℕ) : ℤ)).natAbs := by
  split_ifs with hodd
  · exact Nat.coprime_one_left _
  · rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact coprime_two_mul_self_sub_one hb hodd

/-- Generalized-algorithm `(2, b)`-Sudoku Latin square of order `2 * b` (`2 ≤ b`) with parameters
`r = b`, `c = b - 1`, `α = 1`, and `β = 1` (`b` odd) or `β = 2 * b` (`b` even). -/
def sudokuTwoSquare (b : ℕ) (hb : 2 ≤ b) : LatinSquare (Fin (2 * b)) :=
  have : NeZero (2 * b) := ⟨by omega⟩
  genAlgoSquare (2 * b) b ((b - 1 : ℕ) : ℤ) 1 (if Odd b then 1 else ((2 * b : ℕ) : ℤ))
    (Nat.coprime_one_left _) (coprime_sudokuTwo_beta b hb)

/-- Definitional unfolding of `sudokuTwoSquare`. -/
lemma sudokuTwoSquare_def (b : ℕ) (hb : 2 ≤ b) :
    sudokuTwoSquare b hb =
      @genAlgoSquare (2 * b) ⟨by omega⟩ b ((b - 1 : ℕ) : ℤ) 1
        (if Odd b then 1 else ((2 * b : ℕ) : ℤ))
        (Nat.coprime_one_left _) (coprime_sudokuTwo_beta b hb) := rfl

/-- Evaluating `sudokuTwoSquare b hb` at `(i, j)`. -/
@[simp, grind =] lemma sudokuTwoSquare_apply (b : ℕ) (hb : 2 ≤ b) (i j : Fin (2 * b)) :
    sudokuTwoSquare b hb i j =
      @genAlgoEntry (2 * b) ⟨by omega⟩ b ((b - 1 : ℕ) : ℤ) 1
        (if Odd b then 1 else ((2 * b : ℕ) : ℤ)) i j := rfl

/-- `sudokuTwoSquare b hb` is a `(2, b)`-Sudoku Latin square. -/
theorem isSudoku_sudokuTwoSquare (b : ℕ) (hb : 2 ≤ b) :
    IsSudoku 2 b (sudokuTwoSquare b hb) := by
  have : NeZero (2 * b) := ⟨by omega⟩
  rw [isSudoku_iff]
  refine ⟨rfl, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
  have hR : genAlgoBandLen (2 * b) (b : ℤ) = 2 := by
    change 2 * b / Nat.gcd (2 * b) (b : ℤ).natAbs = 2
    rw [Int.natAbs_natCast, show Nat.gcd (2 * b) b = b from Nat.gcd_eq_right (dvd_mul_left b 2),
      Nat.mul_div_cancel _ (by omega : 0 < b)]
  have hzero : (((2 * b : ℕ) : ℤ) : ZMod (2 * b)) = 0 := by
    norm_cast; exact ZMod.natCast_self _
  have hβ_term : ∀ j : Fin (2 * b),
      (((if Odd b then (1 : ℤ) else ((2 * b : ℕ) : ℤ)) *
        ((j.val / genAlgoStackLen (2 * b) (((b - 1 : ℕ) : ℤ)) : ℕ) : ℤ) : ℤ) : ZMod (2 * b)) =
        if Odd b then ((j.val / b : ℕ) : ZMod (2 * b)) else 0 := by
    intro j
    split_ifs with hodd
    · have hC : genAlgoStackLen (2 * b) (((b - 1 : ℕ) : ℤ)) = b := by
        change 2 * b / Nat.gcd (2 * b) (((b - 1 : ℕ) : ℤ)).natAbs = b
        rw [Int.natAbs_natCast]
        have hgcd : Nat.gcd (2 * b) (b - 1) = 2 := by
          have hd2 : 2 ∣ Nat.gcd (2 * b) (b - 1) :=
            Nat.dvd_gcd (dvd_mul_right 2 b) ⟨(b - 1) / 2, by obtain ⟨k, rfl⟩ := hodd; omega⟩
          have hd_sub : Nat.gcd (2 * b) (b - 1) ∣ b - 1 := Nat.gcd_dvd_right (2 * b) (b - 1)
          have hd_2b : Nat.gcd (2 * b) (b - 1) ∣ 2 * b := Nat.gcd_dvd_left (2 * b) (b - 1)
          have hd_two : Nat.gcd (2 * b) (b - 1) ∣ 2 :=
            (Nat.dvd_add_right (hd_sub.mul_left 2)).mp
              (by rwa [show 2 * (b - 1) + 2 = 2 * b by omega])
          exact Nat.dvd_antisymm hd_two hd2
        rw [hgcd, Nat.mul_div_cancel_left _ two_pos]
      rw [hC, one_mul]
      norm_cast
    · rw [Int.cast_mul, hzero, zero_mul]
  apply congrArg (finToZMod (2 * b)) at heq
  simp only [sudokuTwoSquare_apply, genAlgoEntry_apply, finToZMod_zmodToFin] at heq
  rw [hR] at heq
  dsimp only [bandIndex_apply, stackIndex_apply] at hband hstack
  rw [hband] at heq
  have hcast_lhs :
      (((i₁.val : ℤ) * b + (j₁.val : ℤ) * ((b - 1 : ℕ) : ℤ) +
        (1 : ℤ) * ((i₂.val / 2 : ℕ) : ℤ) +
        (if Odd b then (1 : ℤ) else ((2 * b : ℕ) : ℤ)) *
          ((j₁.val / genAlgoStackLen (2 * b) (((b - 1 : ℕ) : ℤ)) : ℕ) : ℤ) : ℤ) : ZMod (2 * b)) =
        (((i₁.val : ℤ) * b + (j₁.val : ℤ) * ((b - 1 : ℕ) : ℤ) +
          ((i₂.val / 2 : ℕ) : ℤ) : ℤ) : ZMod (2 * b)) +
          (if Odd b then ((j₁.val / b : ℕ) : ZMod (2 * b)) else 0) := by
    rw [← hβ_term j₁]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, one_mul]
  have hcast_rhs :
      (((i₂.val : ℤ) * b + (j₂.val : ℤ) * ((b - 1 : ℕ) : ℤ) +
        (1 : ℤ) * ((i₂.val / 2 : ℕ) : ℤ) +
        (if Odd b then (1 : ℤ) else ((2 * b : ℕ) : ℤ)) *
          ((j₂.val / genAlgoStackLen (2 * b) (((b - 1 : ℕ) : ℤ)) : ℕ) : ℤ) : ℤ) : ZMod (2 * b)) =
        (((i₂.val : ℤ) * b + (j₂.val : ℤ) * ((b - 1 : ℕ) : ℤ) +
          ((i₂.val / 2 : ℕ) : ℤ) : ℤ) : ZMod (2 * b)) +
          (if Odd b then ((j₂.val / b : ℕ) : ZMod (2 * b)) else 0) := by
    rw [← hβ_term j₂]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, one_mul]
  rw [hcast_lhs, hcast_rhs, hstack] at heq
  have heq' := add_right_cancel heq
  have hmod : (((b - 1 : ℕ) : ℤ)) * ((j₂.val : ℤ) - j₁.val) ≡
      (b : ℤ) * ((i₁.val : ℤ) - i₂.val) [ZMOD (2 * b)] := by
    rw [Int.modEq_iff_dvd]
    have hdiv_nat : (((2 * b : ℕ) : ℤ)) ∣
        (b : ℤ) * ((i₁.val : ℤ) - i₂.val) - (((b - 1 : ℕ) : ℤ)) * ((j₂.val : ℤ) - j₁.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hsub := sub_eq_zero.mpr heq'
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hsub ⊢
      convert hsub using 1
      ring
    simpa using hdiv_nat
  have hdvd_b : (b : ℤ) ∣ (((b - 1 : ℕ) : ℤ)) * ((j₂.val : ℤ) - j₁.val) := by
    have hgcd := gcd_dvd_of_mul_modEq hmod.symm
    have hgb : Int.gcd ((2 * b : ℕ) : ℤ) (b : ℤ) = b := by
      change Nat.gcd ((2 * b : ℕ) : ℤ).natAbs (b : ℤ).natAbs = b
      rw [Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_eq_right (dvd_mul_left b 2)]
    rwa [hgb] at hgcd
  have hcop_b : Nat.Coprime b (b - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 := Nat.gcd_dvd_left b (b - 1)
    have hd2 := Nat.gcd_dvd_right b (b - 1)
    have hsum : Nat.gcd b (b - 1) ∣ b - 1 + 1 ↔ Nat.gcd b (b - 1) ∣ 1 := Nat.dvd_add_right hd2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hsum
    exact Nat.dvd_one.mp (hsum.mp hd1)
  have hdvd_j : (b : ℤ) ∣ (j₂.val : ℤ) - j₁.val := by
    have hnat : b ∣ ((j₂.val : ℤ) - j₁.val).natAbs :=
      hcop_b.dvd_of_dvd_mul_left
        (by rw [← Int.natAbs_natCast (b - 1), ← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_b)
    exact Int.ofNat_dvd_left.mpr hnat
  have hj : j₁ = j₂ := Fin.ext (eq_of_div_eq_of_dvd_sub (m := b) (by omega) hstack.symm hdvd_j).symm
  subst hj
  have hmod0 : (b : ℤ) * ((i₁.val : ℤ) - i₂.val) ≡ 0 [ZMOD (2 * b)] := by
    simpa [sub_self, mul_zero] using hmod.symm
  have hdvd_i : (2 : ℤ) ∣ (i₁.val : ℤ) - i₂.val := by
    have hdiv := div_gcd_dvd_of_mul_modEq_zero (by omega : 0 < 2 * b) hmod0
    have hgb : Int.gcd ((2 * b : ℕ) : ℤ) (b : ℤ) = b := by
      change Nat.gcd ((2 * b : ℕ) : ℤ).natAbs (b : ℤ).natAbs = b
      rw [Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_eq_right (dvd_mul_left b 2)]
    rwa [hgb, Nat.mul_div_cancel _ (by omega : 0 < b)] at hdiv
  exact ⟨Fin.ext (eq_of_div_eq_of_dvd_sub (m := 2) two_pos hband hdvd_i), rfl⟩

/-- `sudokuTwoSquare b hb` has inner distance `b - 1`. -/
theorem innerDist_sudokuTwoSquare (b : ℕ) (hb : 2 ≤ b) :
    innerDist (sudokuTwoSquare b hb) = b - 1 := by
  have : NeZero (2 * b) := ⟨by omega⟩
  rw [sudokuTwoSquare_def,
    innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hgr : 1 < Nat.gcd (2 * b) (b : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Nat.gcd_eq_right (dvd_mul_left b 2)]; omega
  have hdist_r1 : adjDist 0 (zmodToFin (2 * b) (((b : ℤ) + 1 : ℤ) : ZMod (2 * b))) = b - 1 := by
    have heq : (((b : ℤ) + 1 : ℤ) : ZMod (2 * b)) = -(((b - 1 : ℕ) : ZMod (2 * b))) := by
      rw [eq_neg_iff_add_eq_zero]
      norm_cast
      rw [show b + 1 + (b - 1) = 2 * b by omega, ZMod.natCast_self]
    rw [adjDist_eq_valMinAbs, map_zero, zero_sub, finToZMod_zmodToFin, heq, neg_neg,
      ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
  simp only [hgr, ↓reduceIte, Int.cast_natCast]
  rw [adjDist_zero_zmodToFin_natCast_of_le_half (n := 2 * b) (k := b) (by omega),
    adjDist_zero_zmodToFin_natCast_of_le_half (n := 2 * b) (k := b - 1) (by omega), hdist_r1]
  by_cases hgc : 1 < Nat.gcd (2 * b) (((b - 1 : ℕ) : ℤ)).natAbs
  · have hodd : Odd b := by
      by_contra heven
      rw [Int.natAbs_natCast, (coprime_two_mul_self_sub_one hb heven).gcd_eq_one] at hgc
      omega
    simp only [hgc, hodd, ↓reduceIte, Int.cast_add, Int.cast_one, Int.cast_natCast]
    have hdist_c1 : adjDist 0
        (zmodToFin (2 * b) ((((b - 1 : ℕ) : ZMod (2 * b)) + 1))) = b := by
      have hcast : (((b - 1 : ℕ) : ZMod (2 * b)) + 1) = ((b : ℕ) : ZMod (2 * b)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, sub_add_cancel]
      rw [hcast]
      exact adjDist_zero_zmodToFin_natCast_of_le_half (n := 2 * b) (k := b) (by omega)
    rw [hdist_c1]
    omega
  · simp only [hgc, ↓reduceIte]
    omega

private lemma innerDist_even_le_half_sub_one {m : ℕ} (hm : 2 ≤ m) (L : LatinSquare (Fin (2 * m))) :
    innerDist L ≤ m - 1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have heven : Even (2 * m) := ⟨m, by omega⟩
  by_contra! hgt
  have hge : (2 * m) / 2 ≤ innerDist L := by omega
  let c₀ : Fin (2 * m) := ⟨0, by omega⟩
  let c₁ : Fin (2 * m) := ⟨1, by omega⟩
  let c₂ : Fin (2 * m) := ⟨2, by omega⟩
  have hadj01 : GridAdj (c₀, c₀) (c₀, c₁) := Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj12 : GridAdj (c₀, c₁) (c₀, c₂) := Or.inl ⟨rfl, Or.inl rfl⟩
  have hd01 : adjDist (L c₀ c₀) (L c₀ c₁) = (2 * m) / 2 :=
    le_antisymm (adjDist_le_half _ _) (hge.trans (innerDist_le_of_gridAdj L hadj01))
  have hd12 : adjDist (L c₀ c₁) (L c₀ c₂) = (2 * m) / 2 :=
    le_antisymm (adjDist_le_half _ _) (hge.trans (innerDist_le_of_gridAdj L hadj12))
  rw [adjDist_eq_half_iff heven] at hd01 hd12
  have hhalf : ⟨(2 * m) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ +
      (⟨(2 * m) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ : Fin (2 * m)) = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero, show (2 * m) / 2 + (2 * m) / 2 = 2 * m by omega, Nat.mod_self]
  have heq : L c₀ c₂ = L c₀ c₀ := by
    rw [hd12, hd01, add_assoc, hhalf, add_zero]
  have hrow := L.row_injective c₀ heq
  have hv := congrArg Fin.val hrow
  dsimp [c₀, c₂] at hv
  omega

/-- For `2 ≤ b`, `sudokuMaxInnerDist 2 b = b - 1`. -/
theorem sudokuMaxInnerDist_two_left {b : ℕ} (hb : 2 ≤ b) :
    sudokuMaxInnerDist 2 b = b - 1 := by
  apply le_antisymm
  · obtain ⟨L, _, heq⟩ :=
      exists_sudoku_innerDist_eq_sudokuMaxInnerDist (by omega : 0 < 2) (by omega : 0 < b)
    rw [← heq]
    exact innerDist_even_le_half_sub_one hb L
  · exact le_sudokuMaxInnerDist_of_exists
      ⟨sudokuTwoSquare b hb, isSudoku_sudokuTwoSquare b hb, (innerDist_sudokuTwoSquare b hb).ge⟩

/-- For `2 ≤ b`, `sudokuMaxInnerDist b 2 = b - 1`. -/
theorem sudokuMaxInnerDist_two_right {b : ℕ} (hb : 2 ≤ b) :
    sudokuMaxInnerDist b 2 = b - 1 := by
  rw [sudokuMaxInnerDist_comm, sudokuMaxInnerDist_two_left hb]

end TwoByB

/-! ### Theorem 4.4 and Figure 9: `(a, b)`-Sudoku Latin Squares for Odd `b` -/

section OddRight

/-- Row increment `(a * b - 1) / 2` (`a` odd), `(a * b - 2) / 2` (`a ≡ 0 (mod 4)`), or
`(a * b - 4) / 2` (`a ≡ 2 (mod 4)`) used in Theorem 4.4. -/
def oddRightRowInc (a b : ℕ) : ℕ :=
  if Odd a then (a * b - 1) / 2
  else if a % 4 = 0 then (a * b - 2) / 2
  else (a * b - 4) / 2

/-- Coprimality of `a * b` with `oddRightRowInc a b` for `3 ≤ a ≤ b` and odd `b`. -/
lemma coprime_oddRightRowInc (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hb : Odd b) :
    Nat.Coprime ((a * b : ℕ) : ℤ).natAbs ((oddRightRowInc a b : ℕ) : ℤ).natAbs := by
  rw [Int.natAbs_natCast, Int.natAbs_natCast]
  unfold oddRightRowInc
  have hn9 : 9 ≤ a * b := (by omega : 9 ≤ 3 * a).trans (Nat.mul_le_mul ha hab)
  split_ifs with hoa ha4
  · have hn_odd : Odd (a * b) := hoa.mul hb
    simpa using gcd_mul_sub_div_two (a := 1) hn_odd
  · have hn_even : Even (a * b) := (Nat.not_odd_iff_even.mp hoa).mul_right b
    have hr_odd : Odd ((a * b - 2) / 2) := by
      obtain ⟨k, hk⟩ : ∃ k, a = 4 * k := ⟨a / 4, by omega⟩
      obtain ⟨m, rfl⟩ := hb
      let p := k * (2 * m + 1)
      have hp : 1 ≤ p := Nat.mul_pos (by omega) (by omega)
      have hsub : (4 * k * (2 * m + 1) - 2) / 2 = 2 * p - 1 := by
        rw [show 4 * k * (2 * m + 1) = 4 * p by dsimp [p]; ring]
        omega
      refine ⟨p - 1, ?_⟩
      rw [hk, hsub]
      omega
    exact coprime_nat_sub_two_of_odd_half (by omega) hn_even hr_odd
  · have hn_even : Even (a * b) := (Nat.not_odd_iff_even.mp hoa).mul_right b
    have hr_odd : Odd ((a * b - 4) / 2) := by
      have hb3 : 3 ≤ b := ha.trans hab
      have ha_even : Even a := Nat.not_odd_iff_even.mp hoa
      obtain ⟨t, ht⟩ := ha_even
      obtain ⟨k, hk⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
      obtain ⟨m, rfl⟩ := hb
      let p := k * (2 * m + 1) + m
      have hp : 1 ≤ p := by
        have hm1 : 1 ≤ m := by omega
        dsimp [p]; omega
      have hsub : ((4 * k + 2) * (2 * m + 1) - 4) / 2 = 2 * p - 1 := by
        rw [show (4 * k + 2) * (2 * m + 1) = 4 * p + 2 by dsimp [p]; ring]
        omega
      refine ⟨p - 1, ?_⟩
      rw [hk, hsub]
      omega
    exact coprime_nat_sub_four_of_odd_half (by omega) hn_even hr_odd

private lemma oddRightRowInc_bounds (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) :
    (a * b - a) / 2 < oddRightRowInc a b ∧ oddRightRowInc a b ≤ (a * b) / 2 := by
  unfold oddRightRowInc
  have hn9 : 9 ≤ a * b := (by omega : 9 ≤ 3 * a).trans (Nat.mul_le_mul ha hab)
  split_ifs with hoa ha4
  · constructor <;> omega
  · have ha4_ge : 4 ≤ a := by omega
    have h4b : 4 * b ≤ a * b := Nat.mul_le_mul_right b ha4_ge
    constructor <;> omega
  · have ha6_ge : 6 ≤ a := by
      obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hoa
      omega
    have h6b : 6 * b ≤ a * b := Nat.mul_le_mul_right b ha6_ge
    constructor <;> omega

/-- Generalized-algorithm `(a, b)`-Sudoku Latin square for `3 ≤ a ≤ b` and odd `b`, with
`c = (a * b - a) / 2`, `α = a * b`, `β = 1`, and `r = (a * b - 1) / 2` (`a` odd),
`(a * b - 2) / 2` (`a ≡ 0 (mod 4)`), or `(a * b - 4) / 2` (`a ≡ 2 (mod 4)`). -/
def sudokuOddRightSquare (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hb : Odd b) :
    LatinSquare (Fin (a * b)) :=
  have : NeZero (a * b) := ⟨by have := Nat.mul_le_mul ha hab; omega⟩
  genAlgoSquare (a * b)
    ((if Odd a then (a * b - 1) / 2 else if a % 4 = 0 then (a * b - 2) / 2 else (a * b - 4) / 2 :
      ℕ) : ℤ)
    (((a * b - a) / 2 : ℕ) : ℤ) ((a * b : ℕ) : ℤ) 1
    (coprime_oddRightRowInc a b ha hab hb) (Nat.coprime_one_left _)

/-- Definitional unfolding of `sudokuOddRightSquare`. -/
lemma sudokuOddRightSquare_def (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hb : Odd b) :
    sudokuOddRightSquare a b ha hab hb =
      @genAlgoSquare (a * b) ⟨by have := Nat.mul_le_mul ha hab; omega⟩
        ((if Odd a then (a * b - 1) / 2
          else if a % 4 = 0 then (a * b - 2) / 2 else (a * b - 4) / 2 : ℕ) : ℤ)
        (((a * b - a) / 2 : ℕ) : ℤ) ((a * b : ℕ) : ℤ) 1
        (coprime_oddRightRowInc a b ha hab hb) (Nat.coprime_one_left _) := rfl

/-- Evaluating `sudokuOddRightSquare a b ha hab hb` at `(i, j)`. -/
@[simp, grind =] lemma sudokuOddRightSquare_apply (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hb : Odd b)
    (i j : Fin (a * b)) :
    sudokuOddRightSquare a b ha hab hb i j =
      @genAlgoEntry (a * b) ⟨by have := Nat.mul_le_mul ha hab; omega⟩
        ((if Odd a then (a * b - 1) / 2
          else if a % 4 = 0 then (a * b - 2) / 2 else (a * b - 4) / 2 : ℕ) : ℤ)
        (((a * b - a) / 2 : ℕ) : ℤ) ((a * b : ℕ) : ℤ) 1 i j := rfl

/-- `sudokuOddRightSquare a b ha hab hb` is an `(a, b)`-Sudoku Latin square. -/
theorem isSudoku_sudokuOddRightSquare (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hb : Odd b) :
    IsSudoku a b (sudokuOddRightSquare a b ha hab hb) :=
  have : NeZero (a * b) := ⟨by have := Nat.mul_le_mul ha hab; omega⟩
  isSudoku_genAlgoSquare_unit_beta (by omega) (by omega)
    (coprime_oddRightRowInc a b ha hab hb) (Nat.coprime_one_left _) (gcd_mul_sub_div_two hb)

/-- `sudokuOddRightSquare a b ha hab hb` has inner distance `(a * b - a) / 2`. -/
theorem innerDist_sudokuOddRightSquare (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hb : Odd b) :
    innerDist (sudokuOddRightSquare a b ha hab hb) = (a * b - a) / 2 := by
  have hn9 : 9 ≤ a * b := (by omega : 9 ≤ 3 * a).trans (Nat.mul_le_mul ha hab)
  have h3a : 3 * a ≤ a * b :=
    (by ring : 3 * a = a * 3).le.trans (Nat.mul_le_mul_left a (ha.trans hab))
  have : NeZero (a * b) := ⟨by omega⟩
  obtain ⟨hcr, hr_half⟩ := oddRightRowInc_bounds a b ha hab
  change (a * b - a) / 2 <
    (if Odd a then (a * b - 1) / 2 else if a % 4 = 0 then (a * b - 2) / 2 else (a * b - 4) / 2)
    at hcr
  change (if Odd a then (a * b - 1) / 2
    else if a % 4 = 0 then (a * b - 2) / 2 else (a * b - 4) / 2) ≤ (a * b) / 2 at hr_half
  exact innerDist_genAlgoSquare_unit_beta (u := a) (v := b)
    (r := if Odd a then (a * b - 1) / 2
      else if a % 4 = 0 then (a * b - 2) / 2 else (a * b - 4) / 2)
    (c := (a * b - a) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (coprime_oddRightRowInc a b ha hab hb) (Nat.coprime_one_left _)
    (gcd_mul_sub_div_two hb) hr_half (le_of_lt hcr) (fun _ ↦ by omega)

/-- For `1 ≤ a ≤ b` with `b` odd, `sudokuMaxInnerDist a b ≥ (a * b - a) / 2`. -/
theorem sudokuMaxInnerDist_ge_of_odd_right {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : Odd b) :
    (a * b - a) / 2 ≤ sudokuMaxInnerDist a b := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | ha3
  · rcases (by obtain ⟨m, rfl⟩ := hb; omega : b = 1 ∨ 3 ≤ b) with rfl | hb3
    · simp
    · have : NeZero (1 * b) := ⟨by omega⟩
      have hcop : Nat.Coprime ((1 * b : ℕ) : ℤ).natAbs (((1 * b - 1) / 2 : ℕ) : ℤ).natAbs := by
        rw [Int.natAbs_natCast, Int.natAbs_natCast, one_mul]
        simpa using gcd_mul_sub_div_two (a := 1) hb
      let L := genAlgoSquare (1 * b) (((1 * b - 1) / 2 : ℕ) : ℤ)
        (((1 * b - 1) / 2 : ℕ) : ℤ) ((1 * b : ℕ) : ℤ) ((1 * b : ℕ) : ℤ) hcop hcop
      have hsud : IsSudoku 1 b L := by
        rw [isSudoku_iff]
        refine ⟨rfl, fun i₁ j₁ i₂ j₂ hband _ heq ↦ ?_⟩
        dsimp only [bandIndex_apply] at hband
        have hi : i₁ = i₂ := Fin.ext (by omega)
        exact ⟨hi, L.row_injective i₁ (hi ▸ heq)⟩
      have hid : innerDist L = (1 * b - 1) / 2 := by
        rw [innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hg : ¬ 1 < Nat.gcd (1 * b) (((1 * b - 1) / 2 : ℕ) : ℤ).natAbs := by
          rw [Int.natAbs_natCast, Int.natAbs_natCast] at hcop
          rw [Int.natAbs_natCast, hcop.gcd_eq_one]; omega
        have hd :
            adjDist 0 (zmodToFin (1 * b) ((((1 * b - 1) / 2 : ℕ) : ℤ) : ZMod (1 * b))) =
              (1 * b - 1) / 2 := by
          rw [Int.cast_natCast]
          exact adjDist_zero_zmodToFin_natCast_of_le_half (n := 1 * b) (k := (1 * b - 1) / 2)
            (by omega)
        simp only [hg, ↓reduceIte, hd, min_self]
      exact le_sudokuMaxInnerDist_of_exists ⟨L, hsud, hid.ge⟩
  · rw [sudokuMaxInnerDist_two_left hab]
    omega
  · exact le_sudokuMaxInnerDist_of_exists
      ⟨sudokuOddRightSquare a b ha3 hab hb, isSudoku_sudokuOddRightSquare a b ha3 hab hb,
        (innerDist_sudokuOddRightSquare a b ha3 hab hb).ge⟩

/-- Figure 9: concrete `9 × 9` `(3, 3)`-Sudoku Latin square with inner distance `3`. -/
def fig9Square : LatinSquare (Fin 9) where
  toFun
    | 0 => ![0, 5, 1, 6, 2, 7, 3, 8, 4]
    | 1 => ![6, 2, 7, 3, 8, 4, 0, 5, 1]
    | 2 => ![3, 8, 4, 0, 5, 1, 6, 2, 7]
    | 3 => ![8, 4, 0, 5, 1, 6, 2, 7, 3]
    | 4 => ![5, 1, 6, 2, 7, 3, 8, 4, 0]
    | 5 => ![2, 7, 3, 8, 4, 0, 5, 1, 6]
    | 6 => ![7, 3, 8, 4, 0, 5, 1, 6, 2]
    | 7 => ![4, 0, 5, 1, 6, 2, 7, 3, 8]
    | 8 => ![1, 6, 2, 7, 3, 8, 4, 0, 5]
  row_bijective i := by
    rw [← Finite.injective_iff_bijective]
    intro j₁ j₂ h
    revert i j₁ j₂
    decide
  col_bijective j := by
    rw [← Finite.injective_iff_bijective]
    intro i₁ i₂ h
    revert j i₁ i₂
    decide

/-- `fig9Square` agrees entrywise with `genAlgoSquare 9 6 5 (-1) 9`. -/
theorem fig9Square_eq_genAlgoSquare :
    fig9Square = genAlgoSquare 9 6 5 (-1) 9 (by decide) (by decide) := by
  ext i j
  revert i j
  decide

/-- `fig9Square` is a `(3, 3)`-Sudoku Latin square. -/
theorem isSudoku_fig9Square : IsSudoku 3 3 fig9Square := by
  rw [isSudoku_iff]
  refine ⟨rfl, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
  have hdec : ∀ a₁ b₁ a₂ b₂ : Fin 9,
      bandIndex 3 a₁ = bandIndex 3 a₂ → stackIndex 3 b₁ = stackIndex 3 b₂ →
      fig9Square a₁ b₁ = fig9Square a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by decide
  exact hdec i₁ j₁ i₂ j₂ hband hstack heq

/-- `fig9Square` has inner distance `3`. -/
theorem fig9Square_innerDist_eq_three : innerDist fig9Square = 3 := by
  rw [fig9Square_eq_genAlgoSquare,
    innerDist_genAlgoSquare_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
  decide

/-- The maximum inner distance of `(3, 3)`-Sudoku Latin squares is `3`. -/
theorem sudokuMaxInnerDist_three_three : sudokuMaxInnerDist 3 3 = 3 :=
  le_antisymm
    (sudokuMaxInnerDist_le (by omega) (by omega))
    (le_sudokuMaxInnerDist_of_exists
      ⟨fig9Square, isSudoku_fig9Square, fig9Square_innerDist_eq_three.ge⟩)

end OddRight

/-! ### Theorems 4.8 and 4.9: Odd by `0 (mod 4)` and Odd by `2 (mod 4)` -/

section OddByEven

/-- Theorem 4.8: if `1 ≤ a ≤ b`, `a` is odd, and `b ≡ 0 (mod 4)`, then
`sudokuMaxInnerDist a b ≥ (a * b - min (2 * a) b) / 2`. -/
theorem sudokuMaxInnerDist_ge_of_odd_mod_four_zero {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hoa : Odd a) (hb4 : b % 4 = 0) :
    (a * b - min (2 * a) b) / 2 ≤ sudokuMaxInnerDist a b := by
  have hb_ge4 : 4 ≤ b := by omega
  have hab_ge4 : 4 ≤ a * b := (by omega : 4 ≤ 1 * b).trans (Nat.mul_le_mul_right b ha)
  have : NeZero (a * b) := ⟨by omega⟩
  have hcop_n2 : Nat.Coprime ((a * b : ℕ) : ℤ).natAbs (((a * b - 2) / 2 : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    have hn_even : Even (a * b) := by
      obtain ⟨m, hm⟩ : ∃ m, b = 4 * m := ⟨b / 4, by omega⟩
      exact ⟨a * (2 * m), by rw [hm]; ring⟩
    have hr_odd : Odd ((a * b - 2) / 2) := by
      obtain ⟨k, rfl⟩ := hoa
      obtain ⟨m, hm⟩ : ∃ m, b = 4 * m := ⟨b / 4, by omega⟩
      let p := (2 * k + 1) * m
      have hp : 1 ≤ p := Nat.mul_pos (by omega) (by omega)
      have hsub : ((2 * k + 1) * (4 * m) - 2) / 2 = 2 * p - 1 := by
        rw [show (2 * k + 1) * (4 * m) = 4 * p by dsimp [p]; ring]
        omega
      refine ⟨p - 1, ?_⟩
      rw [hm, hsub]
      omega
    exact coprime_nat_sub_two_of_odd_half hab_ge4 hn_even hr_odd
  by_cases h2ab : 2 * a ≤ b
  · rw [min_eq_left h2ab]
    obtain ⟨m, hm⟩ : ∃ m, b = 4 * m := ⟨b / 4, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hm2 : 1 ≤ 2 * m := by omega
    have hsub : (a * (4 * m) - 2 * a) / 2 = a * (2 * m - 1) := by
      rw [show a * (4 * m) = 2 * (a * (2 * m - 1)) + 2 * a by zify [hm2]; ring]
      omega
    have hgcd_c : Nat.gcd (a * b) ((a * b - 2 * a) / 2) = a := by
      rw [hm, hsub, Nat.gcd_mul_left]
      have hcop_m : Nat.Coprime (4 * m) (2 * m - 1) := by
        have hev : Even (4 * m) := ⟨2 * m, by ring⟩
        have hodd : Odd ((4 * m - 2) / 2) := ⟨m - 1, by omega⟩
        have h4m : (4 * m - 2) / 2 = 2 * m - 1 := by omega
        rw [← h4m]
        exact coprime_nat_sub_two_of_odd_half (by omega) hev hodd
      rw [hcop_m.gcd_eq_one, mul_one]
    have hc_eq : (a * b - 2 * a) / 2 = a * (2 * m - 1) := by rw [hm]; exact hsub
    have hc1 : 1 ≤ (a * b - 2 * a) / 2 := by rw [hc_eq]; exact Nat.mul_pos ha (by omega)
    have h2a : 2 ≤ 2 * a := by omega
    have hsud := isSudoku_genAlgoSquare_unit_beta (u := a) (v := b) (r := (a * b - 2) / 2)
      (c := (a * b - 2 * a) / 2) ha (by omega) hcop_n2 (Nat.coprime_one_left _) hgcd_c
    have hid := innerDist_genAlgoSquare_unit_beta (u := a) (v := b) (r := (a * b - 2) / 2)
      (c := (a * b - 2 * a) / 2) (by omega) (by omega) (by omega) hc1 (by omega)
      hcop_n2 (Nat.coprime_one_left _) hgcd_c (by omega) (by omega) (fun _ ↦ by omega)
    exact le_sudokuMaxInnerDist_of_exists ⟨_, hsud, hid.ge⟩
  · have hb_lt : b < 2 * a := by omega
    rw [min_eq_right hb_lt.le]
    have hba_ge4 : 4 ≤ b * a := by linarith [Nat.mul_comm b a]
    have : NeZero (b * a) := ⟨by omega⟩
    have hcop_ba2 : Nat.Coprime ((b * a : ℕ) : ℤ).natAbs (((b * a - 2) / 2 : ℕ) : ℤ).natAbs := by
      simpa [Nat.mul_comm b a] using hcop_n2
    have hgcd_c : Nat.gcd (b * a) ((b * a - b) / 2) = b := gcd_mul_sub_div_two hoa
    have ha3 : 3 ≤ a := by obtain ⟨k, rfl⟩ := hoa; omega
    have hba_sub : 2 * b ≤ b * a :=
      (by omega : 2 * b ≤ b * 3).trans (Nat.mul_le_mul_left b ha3)
    have hsud := (isSudoku_genAlgoSquare_unit_beta (u := b) (v := a) (r := (b * a - 2) / 2)
      (c := (b * a - b) / 2) (by omega) ha hcop_ba2 (Nat.coprime_one_left _) hgcd_c).transpose
    have hid := innerDist_genAlgoSquare_unit_beta (u := b) (v := a) (r := (b * a - 2) / 2)
      (c := (b * a - b) / 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      hcop_ba2 (Nat.coprime_one_left _) hgcd_c (by omega) (by omega) (fun _ ↦ by omega)
    refine le_sudokuMaxInnerDist_of_exists ⟨_, hsud, ?_⟩
    rw [innerDist_transpose, hid, Nat.mul_comm b a]

/-- Theorem 4.9: if `1 ≤ a ≤ b`, `a` is odd, and `b ≡ 2 (mod 4)`, then
`sudokuMaxInnerDist a b ≥ (a * b - min (4 * a) b) / 2`. -/
theorem sudokuMaxInnerDist_ge_of_odd_mod_four_two {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hoa : Odd a) (hb4 : b % 4 = 2) :
    (a * b - min (4 * a) b) / 2 ≤ sudokuMaxInnerDist a b := by
  have hb1 : 1 ≤ b := ha.trans hab
  rcases (by omega : b = 2 ∨ 6 ≤ b) with rfl | hb_ge6
  · obtain ⟨k, rfl⟩ := hoa
    have : k = 0 := by omega
    subst this
    simp
  · have hab_ge6 : 6 ≤ a * b := (by omega : 6 ≤ 1 * b).trans (Nat.mul_le_mul_right b ha)
    have : NeZero (a * b) := ⟨by omega⟩
    have hcop_n4 : Nat.Coprime ((a * b : ℕ) : ℤ).natAbs (((a * b - 4) / 2 : ℕ) : ℤ).natAbs := by
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      have hn_even : Even (a * b) := by
        obtain ⟨m, hm⟩ : ∃ m, b = 4 * m + 2 := ⟨b / 4, by omega⟩
        exact ⟨a * (2 * m + 1), by rw [hm]; ring⟩
      have hr_odd : Odd ((a * b - 4) / 2) := by
        obtain ⟨k, rfl⟩ := hoa
        obtain ⟨m, hm⟩ : ∃ m, b = 4 * m + 2 := ⟨b / 4, by omega⟩
        let p := (2 * k + 1) * m + k
        have hp : 1 ≤ p := by
          have hm1 : 1 ≤ m := by omega
          have hm2 : 1 ≤ (2 * k + 1) * m := Nat.mul_pos (by omega) hm1
          dsimp [p]; omega
        have hsub : ((2 * k + 1) * (4 * m + 2) - 4) / 2 = 2 * p - 1 := by
          rw [show (2 * k + 1) * (4 * m + 2) = 4 * p + 2 by dsimp [p]; ring]
          omega
        refine ⟨p - 1, ?_⟩
        rw [hm, hsub]
        omega
      exact coprime_nat_sub_four_of_odd_half hab_ge6 hn_even hr_odd
    by_cases h4ab : 4 * a ≤ b
    · rw [min_eq_left h4ab]
      obtain ⟨m, hm⟩ : ∃ m, b = 4 * m + 2 := ⟨b / 4, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hm2 : 1 ≤ 2 * m := by omega
      have hsub : (a * (4 * m + 2) - 4 * a) / 2 = a * (2 * m - 1) := by
        rw [show a * (4 * m + 2) = 2 * (a * (2 * m - 1)) + 4 * a by zify [hm2]; ring]
        omega
      have hgcd_c : Nat.gcd (a * b) ((a * b - 4 * a) / 2) = a := by
        rw [hm, hsub, Nat.gcd_mul_left]
        have hcop_m : Nat.Coprime (4 * m + 2) (2 * m - 1) := by
          have hev : Even (4 * m + 2) := ⟨2 * m + 1, by ring⟩
          have hodd : Odd ((4 * m + 2 - 4) / 2) := ⟨m - 1, by omega⟩
          have h4m : (4 * m + 2 - 4) / 2 = 2 * m - 1 := by omega
          rw [← h4m]
          exact coprime_nat_sub_four_of_odd_half (by omega) hev hodd
        rw [hcop_m.gcd_eq_one, mul_one]
      have hc_eq : (a * b - 4 * a) / 2 = a * (2 * m - 1) := by rw [hm]; exact hsub
      have hc1 : 1 ≤ (a * b - 4 * a) / 2 := by rw [hc_eq]; exact Nat.mul_pos ha (by omega)
      have h4a : 4 ≤ 4 * a := by omega
      have hsud := isSudoku_genAlgoSquare_unit_beta (u := a) (v := b) (r := (a * b - 4) / 2)
        (c := (a * b - 4 * a) / 2) ha (by omega) hcop_n4 (Nat.coprime_one_left _) hgcd_c
      have hid := innerDist_genAlgoSquare_unit_beta (u := a) (v := b) (r := (a * b - 4) / 2)
        (c := (a * b - 4 * a) / 2) (by omega) (by omega) (by omega) hc1 (by omega)
        hcop_n4 (Nat.coprime_one_left _) hgcd_c (by omega) (by omega) (fun _ ↦ by omega)
      exact le_sudokuMaxInnerDist_of_exists ⟨_, hsud, hid.ge⟩
    · have hb_lt : b < 4 * a := by omega
      rw [min_eq_right hb_lt.le]
      have hba_ge6 : 6 ≤ b * a := by linarith [Nat.mul_comm b a]
      have : NeZero (b * a) := ⟨by omega⟩
      have hcop_ba4 :
          Nat.Coprime ((b * a : ℕ) : ℤ).natAbs (((b * a - 4) / 2 : ℕ) : ℤ).natAbs := by
        simpa [Nat.mul_comm b a] using hcop_n4
      have hgcd_c : Nat.gcd (b * a) ((b * a - b) / 2) = b := gcd_mul_sub_div_two hoa
      have ha3 : 3 ≤ a := by obtain ⟨k, rfl⟩ := hoa; omega
      have hba_sub : 2 * b ≤ b * a :=
        (by omega : 2 * b ≤ b * 3).trans (Nat.mul_le_mul_left b ha3)
      have hsud := (isSudoku_genAlgoSquare_unit_beta (u := b) (v := a) (r := (b * a - 4) / 2)
        (c := (b * a - b) / 2) (by omega) ha hcop_ba4 (Nat.coprime_one_left _) hgcd_c).transpose
      have hid := innerDist_genAlgoSquare_unit_beta (u := b) (v := a) (r := (b * a - 4) / 2)
        (c := (b * a - b) / 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        hcop_ba4 (Nat.coprime_one_left _) hgcd_c (by omega) (by omega) (fun _ ↦ by omega)
      refine le_sudokuMaxInnerDist_of_exists ⟨_, hsud, ?_⟩
      rw [innerDist_transpose, hid, Nat.mul_comm b a]

end OddByEven

/-! ### Theorems 4.11 and 4.12: Exact Values for `(5, b)` and `(3, b)` -/

section SmallOddRows

/-- Theorem 4.11: for odd `5 ≤ b`, `sudokuMaxInnerDist 5 b = (5 * b - 5) / 2`. -/
theorem sudokuMaxInnerDist_five_odd {b : ℕ} (hb5 : 5 ≤ b) (hb : Odd b) :
    sudokuMaxInnerDist 5 b = (5 * b - 5) / 2 :=
  le_antisymm
    (sudokuMaxInnerDist_odd_odd_le (by omega) hb5 ⟨2, by omega⟩ hb)
    (sudokuMaxInnerDist_ge_of_odd_right (by omega) hb5 hb)

/-- Theorem 4.12: if `3 ≤ b` is odd or `b = 4`, then
`sudokuMaxInnerDist 3 b = (3 * b - 3) / 2`. -/
theorem sudokuMaxInnerDist_three_odd_or_four {b : ℕ} (hb : (3 ≤ b ∧ Odd b) ∨ b = 4) :
    sudokuMaxInnerDist 3 b = (3 * b - 3) / 2 := by
  rcases hb with ⟨hb3, hodd⟩ | rfl
  · exact le_antisymm
      (sudokuMaxInnerDist_le (by omega) hb3)
      (sudokuMaxInnerDist_ge_of_odd_right (by omega) hb3 hodd)
  · have hge := sudokuMaxInnerDist_ge_of_odd_mod_four_zero
      (a := 3) (b := 4) (by omega) (by omega) ⟨1, by omega⟩ rfl
    have hle := sudokuMaxInnerDist_le (a := 3) (b := 4) (by omega) (by omega)
    omega

end SmallOddRows

end Papers.arxiv_2107_06437
