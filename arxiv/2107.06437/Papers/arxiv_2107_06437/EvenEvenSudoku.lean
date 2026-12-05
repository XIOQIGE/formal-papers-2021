module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06437.Defs

import Papers.arxiv_2107_06437.SudokuBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Even-Order Sudoku Latin Squares: Algorithm 4.5, Theorem 4.7, and Figure 10

Formalization of the `(2x, 2y)`-Sudoku Latin square construction (`2 ≤ x, y`), its row, column,
and block Latinity proof via Type 0/I/II/III row classification, its inner-distance bound
`(n - a) / 2`, Theorem 4.7 (`MiD(L_{a,b}) ≥ (n - a) / 2` for positive even `a, b`), and the
concrete `(4, 4)`-Sudoku witness of Example 4.6 and Figure 10 from Omar A. Garcia (Omar Aceval),
Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun,
*Distance in Latin Squares* (`arXiv:2107.06437`, `main.tex`,
`lines 562–690`).

## Main declarations

* `evenEvenR`, `evenEvenRowOffset`, `evenEvenColOffset`: the piecewise row offset `R(k)`
  (Types 0, I, II, III), cumulative row offset `∑_{k=1}^{i} R(k)`, and two-stack horizontal
  offset `⌊(j - 1) / (4y)⌋`.
* `evenEvenEntry`, `evenEvenEntry_one_based`, `isLatinSquare_evenEvenEntry`, `evenEvenSquare`:
  the Algorithm 4.5 `(4xy) × (4xy)` table and bundled `LatinSquare (Fin (4 * x * y))`.
* `isSudoku_evenEvenSquare`, `le_innerDist_evenEvenSquare`: proof that `evenEvenSquare x y hx hy`
  is a `(2x, 2y)`-Sudoku Latin square with inner distance at least `(4xy - 2x) / 2`.
* `sudokuMaxInnerDist_ge_of_even_even`: Theorem 4.7 establishing `(a * b - a) / 2 ≤ MiD(L_{a,b})`
  for all positive even integers `a, b`.
* `fig10Square`, `isSudoku_fig10Square`, `fig10Square_innerDist_eq_six`,
  `fig10Square_row_zero_and_col_zero`: concrete `16 × 16` `(4, 4)`-Sudoku witness of Example 4.6
  and Figure 10 attaining inner distance `6`.

## Source correspondence

`main.tex`, Section 4 (`\label{Sudoku section}`, `lines 562–690`):
* Algorithm 4.5 (`\label{algo:EvenEven}`, `lines 562–577`): `evenEvenR`, `evenEvenEntry`,
  `evenEvenEntry_one_based`.
* Example 4.6 (`lines 579–585`) and Figure 10 (`\label{4,4 with MmD}`, `lines 586–636`):
  `fig10Square`, `isSudoku_fig10Square`, `fig10Square_innerDist_eq_six`,
  `fig10Square_row_zero_and_col_zero`.
* Type 0/I/II/III classification and Sudoku proof (`lines 637–683`):
  `isLatinSquare_evenEvenEntry`, `evenEvenSquare`, `isSudoku_evenEvenSquare`.
* Theorem 4.7 (`\label{even,even}`, `lines 685–690`): `le_innerDist_evenEvenSquare`,
  `sudokuMaxInnerDist_ge_of_even_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

/-! ### Piecewise Row Offset `R(k)` and Cumulative Offsets -/

section Offsets

/-- The piecewise row offset `R(k)` of Algorithm 4.5 for 1-based row index `k`:
`0` (Type 0: `k` even or `k ≤ 1`), `-x` (Type I: `k ≡ 1 (mod 2x)` with `k > 1`),
`1` (Type II: odd rows in even bands), and `-1` (Type III: odd rows in odd bands). -/
def evenEvenR (x k : ℕ) : ℤ :=
  if k % 2 = 0 ∨ k ≤ 1 then 0
  else if k % (2 * x) = 1 then -(x : ℤ)
  else if k % (4 * x) < 2 * x then 1
  else -1

/-- Definitional unfolding of `evenEvenR`. -/
lemma evenEvenR_def (x k : ℕ) :
    evenEvenR x k =
      if k % 2 = 0 ∨ k ≤ 1 then 0
      else if k % (2 * x) = 1 then -(x : ℤ)
      else if k % (4 * x) < 2 * x then 1
      else -1 := rfl

/-- At `k = 1`, `evenEvenR x 1 = 0`. -/
@[simp] lemma evenEvenR_one (x : ℕ) : evenEvenR x 1 = 0 := by
  simp [evenEvenR_def]

/-- For even `k`, `evenEvenR x k = 0`. -/
lemma evenEvenR_of_even (x : ℕ) {k : ℕ} (hk : k % 2 = 0) : evenEvenR x k = 0 := by
  simp [evenEvenR_def, hk]

/-- Cumulative row offset `∑_{k=1}^{i+1} R(k)` for 0-based row `i`. -/
def evenEvenRowOffset (x i : ℕ) : ℤ :=
  ∑ t ∈ Finset.range i, evenEvenR x (t + 2)

/-- Definitional unfolding of `evenEvenRowOffset`. -/
lemma evenEvenRowOffset_def (x i : ℕ) :
    evenEvenRowOffset x i = ∑ t ∈ Finset.range i, evenEvenR x (t + 2) := rfl

/-- At `i = 0`, `evenEvenRowOffset x 0 = 0`. -/
@[simp] lemma evenEvenRowOffset_zero (x : ℕ) : evenEvenRowOffset x 0 = 0 := by
  simp [evenEvenRowOffset_def]

/-- Recurrence `evenEvenRowOffset x (i + 1) = evenEvenRowOffset x i + evenEvenR x (i + 2)`. -/
lemma evenEvenRowOffset_succ (x i : ℕ) :
    evenEvenRowOffset x (i + 1) = evenEvenRowOffset x i + evenEvenR x (i + 2) := by
  simp [evenEvenRowOffset_def, Finset.sum_range_succ]

/-- Agreement of `evenEvenRowOffset x i` with the 1-based sum `∑ k ∈ Finset.Icc 1 (i + 1), R(k)`. -/
lemma evenEvenRowOffset_eq_sum_Icc (x i : ℕ) :
    evenEvenRowOffset x i = ∑ k ∈ Finset.Icc 1 (i + 1), evenEvenR x k := by
  induction i with
  | zero => simp [evenEvenRowOffset_zero]
  | succ i ih =>
    rw [evenEvenRowOffset_succ, ih, show i + 1 + 1 = (i + 1) + 1 from rfl,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 2)]

/-- Two-stack horizontal offset `⌊j / (4y)⌋` for 0-based column `j`. -/
def evenEvenColOffset (y j : ℕ) : ℤ :=
  ((j / (4 * y) : ℕ) : ℤ)

/-- Definitional unfolding of `evenEvenColOffset`. -/
lemma evenEvenColOffset_def (y j : ℕ) :
    evenEvenColOffset y j = ((j / (4 * y) : ℕ) : ℤ) := rfl

/-- For `j < 4 * y`, `evenEvenColOffset y j = 0`. -/
lemma evenEvenColOffset_eq_zero {y j : ℕ} (hj : j < 4 * y) : evenEvenColOffset y j = 0 := by
  simp [evenEvenColOffset_def, Nat.div_eq_of_lt hj]

end Offsets

/-! ### Decomposition of `evenEvenR` into Type I, Type II, and Type III -/

section TypeDecomposition

/-- Type I indicator (`-x` at the first row of every band after the first). -/
private def typeIOffset (x t : ℕ) : ℤ :=
  if t % 2 = 1 ∧ (t + 2) % (2 * x) = 1 then -(x : ℤ) else 0

/-- Type II indicator (`+1` at odd rows inside even bands). -/
private def typeIIOffset (x t : ℕ) : ℤ :=
  if t % 2 = 1 ∧ (t + 2) % (2 * x) ≠ 1 ∧ (t + 2) % (4 * x) < 2 * x then 1 else 0

/-- Type III indicator (`-1` at odd rows inside odd bands). -/
private def typeIIIOffset (x t : ℕ) : ℤ :=
  if t % 2 = 1 ∧ (t + 2) % (2 * x) ≠ 1 ∧ ¬ (t + 2) % (4 * x) < 2 * x then -1 else 0

private lemma evenEvenR_eq_types (x t : ℕ) :
    evenEvenR x (t + 2) = typeIOffset x t + typeIIOffset x t + typeIIIOffset x t := by
  dsimp only [evenEvenR, typeIOffset, typeIIOffset, typeIIIOffset]
  have h1 : ¬ t + 2 ≤ 1 := by omega
  by_cases hev : (t + 2) % 2 = 0
  · have ht : ¬ t % 2 = 1 := by omega
    simp [hev, ht]
  · have ht : t % 2 = 1 := by omega
    simp only [hev, h1, or_self, ↓reduceIte, ht, true_and]
    by_cases hm1 : (t + 2) % (2 * x) = 1
    · simp [hm1]
    · by_cases hm2 : (t + 2) % (4 * x) < 2 * x <;> simp [hm1, hm2]

private lemma typeIOffset_nonpos (x t : ℕ) : typeIOffset x t ≤ 0 := by
  dsimp only [typeIOffset]; split_ifs <;> omega

private lemma x_dvd_typeIOffset (x t : ℕ) : (x : ℤ) ∣ typeIOffset x t := by
  dsimp only [typeIOffset]; split_ifs
  · exact ⟨-1, by ring⟩
  · exact dvd_zero _

private lemma mod_eq_zero_of_succ_mod_eq_one {a m : ℕ} (hm : 1 < m) (h : (a + 1) % m = 1) :
    a % m = 0 := by
  have h1 : (a % m + 1 % m) % m = 1 := by rwa [← Nat.add_mod]
  rw [Nat.mod_eq_of_lt hm] at h1
  have hlt : a % m < m := Nat.mod_lt a (by omega)
  by_cases hsum : a % m + 1 < m
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · have heq : a % m + 1 = m := by omega
    rw [heq, Nat.mod_self] at h1; omega

private lemma typeIOffset_eq_zero_of_same_band {x t : ℕ} (hx : 2 ≤ x)
    (hband : t / (2 * x) = (t + 1) / (2 * x)) : typeIOffset x t = 0 := by
  dsimp only [typeIOffset]
  split_ifs with h
  · exfalso
    set m := 2 * x
    have hm : 1 < m := by omega
    have hmod1 : ((t + 1) + 1) % m = 1 := by simpa [Nat.add_assoc] using h.2
    have hdvd : m ∣ (t + 1) := Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_succ_mod_eq_one hm hmod1)
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : (t + 1) / m = q := by
      rw [hq, Nat.mul_div_cancel_left _ (by omega : 0 < m)]
    have ht_lt : t < q * m := by nlinarith
    have hq0 : t / m < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr ht_lt
    omega
  · rfl

private lemma typeI_sum_bounds {x y i₁ i₂ : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (_hi₁ : i₁ ≤ i₂)
    (hi₂ : i₂ ≤ 4 * x * y - 1) :
    -(2 * (x : ℤ) * y - x) ≤ ∑ t ∈ Finset.Ico i₁ i₂, typeIOffset x t ∧
      ∑ t ∈ Finset.Ico i₁ i₂, typeIOffset x t ≤ 0 := by
  refine ⟨?_, Finset.sum_nonpos fun t _ ↦ typeIOffset_nonpos x t⟩
  have hle_univ : ∑ t ∈ Finset.range (4 * x * y - 1), typeIOffset x t ≤
      ∑ t ∈ Finset.Ico i₁ i₂, typeIOffset x t := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonpos (Finset.Ico_subset_Ico (Nat.zero_le _) hi₂)
      (fun t _ _ ↦ typeIOffset_nonpos x t)
  have hcard : (Finset.filter (fun t ↦ t % 2 = 1 ∧ (t + 2) % (2 * x) = 1)
      (Finset.range (4 * x * y - 1))).card ≤ 2 * y - 1 := by
    let f : ℕ → ℕ := fun m ↦ (m + 1) * (2 * x) - 1
    have hsub : Finset.filter (fun t ↦ t % 2 = 1 ∧ (t + 2) % (2 * x) = 1)
        (Finset.range (4 * x * y - 1)) ⊆ (Finset.range (2 * y - 1)).image f := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_image]
      set m := 2 * x
      have hm : 1 < m := by omega
      have hmod1 : ((t + 1) + 1) % m = 1 := by simpa [Nat.add_assoc] using ht.2.2
      have hdvd : m ∣ (t + 1) := Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_succ_mod_eq_one hm hmod1)
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · omega
        · exact hq0
      have hq_lt : q < 2 * y := by
        by_contra hge
        have hmul1 : 4 * x * y ≤ m * q := by
          rw [show 4 * x * y = m * (2 * y) by dsimp [m]; ring]
          exact Nat.mul_le_mul_left _ (by omega)
        have h1 : t + 1 < m * q := by omega
        omega
      have hmul2 : (q - 1 + 1) * m = t + 1 := by
        rw [Nat.sub_add_cancel hq_pos, hq]; ring
      refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [f]
      change (q - 1 + 1) * m - 1 = t
      omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have huniv : ∑ t ∈ Finset.range (4 * x * y - 1), typeIOffset x t =
      -((Finset.filter (fun t ↦ t % 2 = 1 ∧ (t + 2) % (2 * x) = 1)
        (Finset.range (4 * x * y - 1))).card : ℤ) * x := by
    have hite : ∀ t : ℕ, typeIOffset x t =
        if t % 2 = 1 ∧ (t + 2) % (2 * x) = 1 then -(x : ℤ) else 0 := fun _ ↦ rfl
    simp_rw [hite]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_z : ((Finset.filter (fun t ↦ t % 2 = 1 ∧ (t + 2) % (2 * x) = 1)
      (Finset.range (4 * x * y - 1))).card : ℤ) ≤ 2 * (y : ℤ) - 1 := by omega
  have hmul := mul_le_mul_of_nonneg_right hcard_z (by omega : (0 : ℤ) ≤ x)
  linarith

private lemma typeII_III_eq_zero_of_even (x t : ℕ) (ht : t % 2 = 0) :
    typeIIOffset x t + typeIIIOffset x t = 0 := by
  simp [typeIIOffset, typeIIIOffset, ht]

private lemma typeII_III_band_sign {x B t : ℕ} (hx : 2 ≤ x) (ht1 : B * (2 * x) ≤ t)
    (ht2 : t < (B + 1) * (2 * x)) :
    (B % 2 = 0 → 0 ≤ typeIIOffset x t + typeIIIOffset x t ∧
      typeIIOffset x t + typeIIIOffset x t ≤ 1) ∧
    (B % 2 = 1 → -1 ≤ typeIIOffset x t + typeIIIOffset x t ∧
      typeIIOffset x t + typeIIIOffset x t ≤ 0) := by
  by_cases hteven : t % 2 = 0
  · simp [typeII_III_eq_zero_of_even x t hteven]
  constructor
  · intro hBeven
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hBeven
    by_cases htop : t + 2 = (2 * m + 1) * (2 * x) + 1
    · have hmod : (t + 2) % (2 * x) = 1 := by
        rw [htop, show (2 * m + 1) * (2 * x) + 1 = 1 + (2 * x) * (2 * m + 1) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * x)]
      simp [typeIIOffset, typeIIIOffset, hmod]
    · have hlt : (t + 2) % (4 * x) < 2 * x := by
        have hlo : 4 * x * m + 2 ≤ t + 2 := by nlinarith
        have hhi : t + 2 < 4 * x * m + 2 * x := by
          have h1 : (2 * m + 1) * (2 * x) = 4 * x * m + 2 * x := by ring
          have h2 : 4 * x * m + 2 * x = 2 * (2 * x * m + x) := by ring
          rw [h1] at ht2
          rw [show (2 * m + 1) * (2 * x) + 1 = 4 * x * m + 2 * x + 1 by ring] at htop
          omega
        rw [show t + 2 = (t + 2 - 4 * x * m) + (4 * x) * m by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t + 2 - 4 * x * m < 4 * x)]
        omega
      dsimp only [typeIIOffset, typeIIIOffset]
      simp only [hlt, not_true_eq_false, and_true, and_false, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
  · intro hBodd
    have hBeq : B = 2 * (B / 2) + 1 := by omega
    by_cases htop : t + 2 = (B + 1) * (2 * x) + 1
    · have hmod : (t + 2) % (2 * x) = 1 := by
        rw [htop, show (B + 1) * (2 * x) + 1 = 1 + (2 * x) * (B + 1) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * x)]
      simp [typeIIOffset, typeIIIOffset, hmod]
    · have hge : ¬ (t + 2) % (4 * x) < 2 * x := by
        have hlo : 4 * x * (B / 2) + 2 * x + 2 ≤ t + 2 := by
          have hB0 : B * (2 * x) = 4 * x * (B / 2) + 2 * x := by
            conv_lhs => rw [hBeq]
            ring
          rw [hB0] at ht1
          omega
        have hhi : t + 2 < 4 * x * (B / 2) + 4 * x := by
          have hB1 : (B + 1) * (2 * x) = 4 * x * (B / 2) + 4 * x := by
            conv_lhs => rw [hBeq]
            ring
          have h2 : 4 * x * (B / 2) + 4 * x = 2 * (2 * x * (B / 2) + 2 * x) := by ring
          rw [hB1] at ht2
          rw [show (B + 1) * (2 * x) + 1 = 4 * x * (B / 2) + 4 * x + 1 by linarith [hB1]] at htop
          omega
        rw [show t + 2 = (t + 2 - 4 * x * (B / 2)) + (4 * x) * (B / 2) by omega,
          Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : t + 2 - 4 * x * (B / 2) < 4 * x)]
        omega
      dsimp only [typeIIOffset, typeIIIOffset]
      simp only [hge, not_false_eq_true, and_true, and_false, ↓reduceIte, zero_add]
      split_ifs <;> norm_num

private lemma typeII_III_subband_bounds {x B u v : ℕ} (hx : 2 ≤ x) (hBu : B * (2 * x) ≤ u)
    (_huv : u ≤ v) (hvB : v ≤ (B + 1) * (2 * x)) :
    (B % 2 = 0 → 0 ≤ ∑ t ∈ Finset.Ico u v, (typeIIOffset x t + typeIIIOffset x t) ∧
      ∑ t ∈ Finset.Ico u v, (typeIIOffset x t + typeIIIOffset x t) ≤ (x : ℤ) - 1) ∧
    (B % 2 = 1 → -((x : ℤ) - 1) ≤ ∑ t ∈ Finset.Ico u v, (typeIIOffset x t + typeIIIOffset x t) ∧
      ∑ t ∈ Finset.Ico u v, (typeIIOffset x t + typeIIIOffset x t) ≤ 0) := by
  have hBstep : (B + 1) * (2 * x) = B * (2 * x) + 2 * x := by ring
  have hpos_B : 1 ≤ (B + 1) * (2 * x) := by nlinarith
  have ht0_eq : ((B + 1) * (2 * x) - 1) + 1 = (B + 1) * (2 * x) := by omega
  have hBeven2 : B * (2 * x) = 2 * (B * x) := by ring
  let f : ℕ → ℤ := fun t ↦ typeIIOffset x t + typeIIIOffset x t
  let S := Finset.filter (fun t ↦ t % 2 = 1 ∧ t ≠ (B + 1) * (2 * x) - 1) (Finset.Ico u v)
  have hrewrite : ∑ t ∈ Finset.Ico u v, f t = ∑ t ∈ S, f t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨htu, htv⟩ := Finset.mem_Ico.mp ht
    split_ifs with hcond
    · rfl
    · by_cases hp : t % 2 = 0
      · dsimp [f]; exact typeII_III_eq_zero_of_even x t hp
      · have htop : t = (B + 1) * (2 * x) - 1 := by omega
        have hmod : (t + 2) % (2 * x) = 1 := by
          rw [show t + 2 = 1 + (2 * x) * (B + 1) by linarith, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega : 1 < 2 * x)]
        simp [f, typeIIOffset, typeIIIOffset, hmod]
  have hS_card : (S.card : ℤ) ≤ (x : ℤ) - 1 := by
    have hsub : S ⊆ (Finset.range (x - 1)).image (fun k ↦ B * (2 * x) + 1 + 2 * k) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Ico] at ht
      rw [Finset.mem_image]
      exact ⟨(t - (B * (2 * x) + 1)) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    have hcard_nat : S.card ≤ x - 1 :=
      (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    have hcard_z : (S.card : ℤ) ≤ ((x - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hcard_nat
    omega
  rw [hrewrite]
  constructor
  · intro hBeven
    refine ⟨Finset.sum_nonneg fun t ht ↦ ?_, ?_⟩
    · obtain ⟨htu, htv⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
      exact (typeII_III_band_sign hx (by omega) (by omega)).1 hBeven |>.1
    · have hle : ∑ t ∈ S, f t ≤ ∑ _t ∈ S, (1 : ℤ) :=
        Finset.sum_le_sum fun t ht ↦ by
          obtain ⟨htu, htv⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
          exact (typeII_III_band_sign hx (by omega) (by omega)).1 hBeven |>.2
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      linarith
  · intro hBodd
    refine ⟨?_, Finset.sum_nonpos fun t ht ↦ ?_⟩
    · have hge : ∑ _t ∈ S, (-1 : ℤ) ≤ ∑ t ∈ S, f t :=
        Finset.sum_le_sum fun t ht ↦ by
          obtain ⟨htu, htv⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
          exact (typeII_III_band_sign hx (by omega) (by omega)).2 hBodd |>.1
      simp only [Finset.sum_const, nsmul_eq_mul] at hge
      linarith
    · obtain ⟨htu, htv⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
      exact (typeII_III_band_sign hx (by omega) (by omega)).2 hBodd |>.2

private lemma typeII_III_full_band_eq {x B : ℕ} (hx : 2 ≤ x) :
    ∑ t ∈ Finset.Ico (B * (2 * x)) ((B + 1) * (2 * x)),
      (typeIIOffset x t + typeIIIOffset x t) =
      if B % 2 = 0 then (x : ℤ) - 1 else -((x : ℤ) - 1) := by
  have hBstep : (B + 1) * (2 * x) = B * (2 * x) + 2 * x := by ring
  have hpos_B : 1 ≤ (B + 1) * (2 * x) := by nlinarith
  have ht0_eq : ((B + 1) * (2 * x) - 1) + 1 = (B + 1) * (2 * x) := by omega
  have hBeven2 : B * (2 * x) = 2 * (B * x) := by ring
  let f : ℕ → ℤ := fun t ↦ typeIIOffset x t + typeIIIOffset x t
  let g : ℕ → ℕ := fun k ↦ B * (2 * x) + 1 + 2 * k
  have hbij : ∑ t ∈ Finset.Ico (B * (2 * x)) ((B + 1) * (2 * x)), f t =
      ∑ k ∈ Finset.range (x - 1), f (g k) := by
    have hfilter : ∑ t ∈ Finset.Ico (B * (2 * x)) ((B + 1) * (2 * x)), f t =
        ∑ t ∈ Finset.filter (fun t ↦ t % 2 = 1 ∧ t ≠ (B + 1) * (2 * x) - 1)
          (Finset.Ico (B * (2 * x)) ((B + 1) * (2 * x))), f t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨htu, htv⟩ := Finset.mem_Ico.mp ht
      split_ifs with hcond
      · rfl
      · by_cases hp : t % 2 = 0
        · dsimp [f]; exact typeII_III_eq_zero_of_even x t hp
        · have htop : t = (B + 1) * (2 * x) - 1 := by omega
          have hmod : (t + 2) % (2 * x) = 1 := by
            rw [show t + 2 = 1 + (2 * x) * (B + 1) by linarith, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega : 1 < 2 * x)]
          simp [f, typeIIOffset, typeIIIOffset, hmod]
    rw [hfilter]
    refine Finset.sum_bij (fun t _ ↦ (t - (B * (2 * x) + 1)) / 2)
      (fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at ht
        exact Finset.mem_range.mpr (by omega))
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂; omega)
      (fun k hk ↦ ?_) (fun t ht ↦ ?_)
    · have hk' := Finset.mem_range.mp hk
      refine ⟨g k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [g]; omega,
        by dsimp [g]; omega⟩, by dsimp [g]; omega, by dsimp [g]; omega⟩, ?_⟩
      dsimp [g]; omega
    · rw [Finset.mem_filter, Finset.mem_Ico] at ht
      congr 1; dsimp [g]; omega
  rw [hbij]
  split_ifs with hBeven
  · have hterm : ∀ k ∈ Finset.range (x - 1), f (g k) = 1 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hBeven
      have hodd : g k % 2 = 1 := by
        dsimp [g]; rw [show 2 * m * (2 * x) + 1 + 2 * k = 1 + 2 * (2 * m * x + k) by ring]; omega
      have hne1 : (g k + 2) % (2 * x) ≠ 1 := by
        rw [show g k + 2 = (2 * k + 3) + (2 * x) * (2 * m) by dsimp [g]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * k + 3 < 2 * x)]
        omega
      have hlt : (g k + 2) % (4 * x) < 2 * x := by
        rw [show g k + 2 = (2 * k + 3) + (4 * x) * m by dsimp [g]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * k + 3 < 4 * x)]
        omega
      simp [f, typeIIOffset, typeIIIOffset, hodd, hne1, hlt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    omega
  · have hterm : ∀ k ∈ Finset.range (x - 1), f (g k) = -1 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hodd : g k % 2 = 1 := by
        dsimp [g]; rw [show B * (2 * x) + 1 + 2 * k = 1 + 2 * (B * x + k) by ring]; omega
      have hne1 : (g k + 2) % (2 * x) ≠ 1 := by
        rw [show g k + 2 = (2 * k + 3) + (2 * x) * B by dsimp [g]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * k + 3 < 2 * x)]
        omega
      have hge : ¬ (g k + 2) % (4 * x) < 2 * x := by
        have hBeq : B = 2 * (B / 2) + 1 := by omega
        have hg_rew : g k + 2 = (2 * x + (2 * k + 3)) + (4 * x) * (B / 2) := by
          dsimp [g]
          conv_lhs => rw [hBeq]
          ring
        rw [hg_rew, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : 2 * x + (2 * k + 3) < 4 * x)]
        omega
      simp [f, typeIIOffset, typeIIIOffset, hodd, hne1, hge]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    omega

private lemma typeII_III_period_sum_zero {x m : ℕ} (hx : 2 ≤ x) :
    ∑ t ∈ Finset.Ico (4 * x * m) (4 * x * (m + 1)),
      (typeIIOffset x t + typeIIIOffset x t) = 0 := by
  let f : ℕ → ℤ := fun t ↦ typeIIOffset x t + typeIIIOffset x t
  rw [show 4 * x * m = (2 * m) * (2 * x) by ring,
    show 4 * x * (m + 1) = (2 * m + 2) * (2 * x) by ring,
    ← Finset.sum_Ico_consecutive f (by nlinarith : (2 * m) * (2 * x) ≤ (2 * m + 1) * (2 * x))
      (by nlinarith)]
  have h1 := typeII_III_full_band_eq (B := 2 * m) hx
  have h2 := typeII_III_full_band_eq (B := 2 * m + 1) hx
  have hev : (2 * m) % 2 = 0 := by omega
  have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
  simp only [hev, hodd, ↓reduceIte] at h1 h2
  dsimp only [f]
  linarith

private lemma typeII_III_partial_bounds {x a b : ℕ} (hx : 2 ≤ x) (hab : a ≤ b)
    (hba : b - a ≤ 4 * x) :
    -((x : ℤ) - 1) ≤ ∑ t ∈ Finset.Ico a b, (typeIIOffset x t + typeIIIOffset x t) ∧
      ∑ t ∈ Finset.Ico a b, (typeIIOffset x t + typeIIIOffset x t) ≤ (x : ℤ) - 1 := by
  let f : ℕ → ℤ := fun t ↦ typeIIOffset x t + typeIIIOffset x t
  let B := a / (2 * x)
  have hBa : B * (2 * x) ≤ a := Nat.div_mul_le_self a (2 * x)
  have haB : a < (B + 1) * (2 * x) := by
    have := Nat.lt_div_mul_add (a := a) (by omega : 0 < 2 * x)
    change a < B * (2 * x) + 2 * x at this
    nlinarith
  have hB12 : (B + 1) * (2 * x) ≤ (B + 2) * (2 * x) := by nlinarith
  have hB23 : (B + 2) * (2 * x) ≤ (B + 3) * (2 * x) := by nlinarith
  by_cases hb1 : b ≤ (B + 1) * (2 * x)
  · by_cases hBeven : B % 2 = 0
    · obtain ⟨hl, hu⟩ := (typeII_III_subband_bounds hx hBa hab hb1).1 hBeven
      exact ⟨by linarith, hu⟩
    · obtain ⟨hl, hu⟩ := (typeII_III_subband_bounds hx hBa hab hb1).2 (by omega)
      exact ⟨hl, by linarith⟩
  · by_cases hb2 : b ≤ (B + 2) * (2 * x)
    · rw [← Finset.sum_Ico_consecutive f (by omega : a ≤ (B + 1) * (2 * x)) (by omega)]
      by_cases hBeven : B % 2 = 0
      · obtain ⟨hl1, hu1⟩ :=
          (typeII_III_subband_bounds hx hBa (by omega : a ≤ (B + 1) * (2 * x)) le_rfl).1 hBeven
        obtain ⟨hl2, hu2⟩ :=
          (typeII_III_subband_bounds hx le_rfl (by omega : (B + 1) * (2 * x) ≤ b) hb2).2
            (by omega)
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨hl1, hu1⟩ :=
          (typeII_III_subband_bounds hx hBa (by omega : a ≤ (B + 1) * (2 * x)) le_rfl).2 (by omega)
        obtain ⟨hl2, hu2⟩ :=
          (typeII_III_subband_bounds hx le_rfl (by omega : (B + 1) * (2 * x) ≤ b) hb2).1
            (by omega)
        exact ⟨by linarith, by linarith⟩
    · have hb3 : b ≤ (B + 3) * (2 * x) := by
        have hB3_eq : (B + 3) * (2 * x) = B * (2 * x) + 6 * x := by ring
        have h4x : 4 * x ≤ 6 * x := by omega
        have hba' : b ≤ a + 4 * x := by omega
        linarith
      rw [← Finset.sum_Ico_consecutive f (by omega : a ≤ (B + 1) * (2 * x))
          (by omega : (B + 1) * (2 * x) ≤ b),
        ← Finset.sum_Ico_consecutive f hB12 (by omega : (B + 2) * (2 * x) ≤ b)]
      have hfull := typeII_III_full_band_eq (B := B + 1) hx
      by_cases hBeven : B % 2 = 0
      · obtain ⟨hl1, hu1⟩ :=
          (typeII_III_subband_bounds hx hBa (by omega : a ≤ (B + 1) * (2 * x)) le_rfl).1 hBeven
        obtain ⟨hl2, hu2⟩ :=
          (typeII_III_subband_bounds hx le_rfl (by omega : (B + 2) * (2 * x) ≤ b) hb3).1 (by omega)
        have hB1 : ¬ (B + 1) % 2 = 0 := by omega
        simp only [hB1, ↓reduceIte] at hfull
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨hl1, hu1⟩ :=
          (typeII_III_subband_bounds hx hBa (by omega : a ≤ (B + 1) * (2 * x)) le_rfl).2 (by omega)
        obtain ⟨hl2, hu2⟩ :=
          (typeII_III_subband_bounds hx le_rfl (by omega : (B + 2) * (2 * x) ≤ b) hb3).2 (by omega)
        have hB1 : (B + 1) % 2 = 0 := by omega
        simp only [hB1, ↓reduceIte] at hfull
        exact ⟨by linarith, by linarith⟩

private lemma typeII_III_sum_bounds {x i₁ i₂ : ℕ} (hx : 2 ≤ x) (hi₁ : i₁ ≤ i₂) :
    -((x : ℤ) - 1) ≤ ∑ t ∈ Finset.Ico i₁ i₂, (typeIIOffset x t + typeIIIOffset x t) ∧
      ∑ t ∈ Finset.Ico i₁ i₂, (typeIIOffset x t + typeIIIOffset x t) ≤ (x : ℤ) - 1 := by
  let f : ℕ → ℤ := fun t ↦ typeIIOffset x t + typeIIIOffset x t
  let q := (i₂ - i₁) / (4 * x)
  let c := i₁ + 4 * x * q
  have hc_le : c ≤ i₂ := by
    dsimp only [c, q]
    have := Nat.div_mul_le_self (i₂ - i₁) (4 * x)
    have hcomm : 4 * x * ((i₂ - i₁) / (4 * x)) = ((i₂ - i₁) / (4 * x)) * (4 * x) := by ring
    omega
  rw [← Finset.sum_Ico_consecutive f (by omega : i₁ ≤ c) hc_le]
  have hper : ∑ t ∈ Finset.Ico i₁ c, f t = 0 := by
    have hstep : ∀ d : ℕ, ∑ t ∈ Finset.Ico d (d + 4 * x), f t = 0 := by
      intro d
      induction d with
      | zero =>
        have hz := typeII_III_period_sum_zero (m := 0) hx
        simpa using hz
      | succ d ih =>
        have h1 : Finset.Ico d (d + 4 * x) = insert d (Finset.Ico (d + 1) (d + 4 * x)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have h2 : Finset.Ico (d + 1) (d + 1 + 4 * x) =
            insert (d + 4 * x) (Finset.Ico (d + 1) (d + 4 * x)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)] at ih
        rw [h2, Finset.sum_insert (by simp)]
        have hper_pt : f (d + 4 * x) = f d := by
          dsimp only [f, typeIIOffset, typeIIIOffset]
          have hp : (d + 4 * x) % 2 = d % 2 := by omega
          have hm1 : (d + 4 * x + 2) % (2 * x) = (d + 2) % (2 * x) := by
            rw [show d + 4 * x + 2 = (d + 2) + (2 * x) * 2 by ring, Nat.add_mul_mod_self_left]
          have hm2 : (d + 4 * x + 2) % (4 * x) = (d + 2) % (4 * x) := by
            rw [show d + 4 * x + 2 = (d + 2) + (4 * x) * 1 by ring, Nat.add_mul_mod_self_left]
          rw [hp, hm1, hm2]
        rw [hper_pt]
        exact ih
    have hq : ∀ m : ℕ, ∑ t ∈ Finset.Ico i₁ (i₁ + 4 * x * m), f t = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show i₁ + 4 * x * (m + 1) = (i₁ + 4 * x * m) + 4 * x by ring,
          ← Finset.sum_Ico_consecutive f (by omega : i₁ ≤ i₁ + 4 * x * m)
            (by omega : i₁ + 4 * x * m ≤ (i₁ + 4 * x * m) + 4 * x), ih, zero_add]
        exact hstep _
    dsimp only [c]
    exact hq q
  dsimp only [f] at hper
  rw [hper, zero_add]
  refine typeII_III_partial_bounds hx hc_le ?_
  dsimp only [c, q]
  have hlt : (i₂ - i₁) % (4 * x) < 4 * x := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod (i₂ - i₁) (4 * x)
  omega

end TypeDecomposition

/-! ### Algorithm 4.5 Table, Latinity, Sudoku Property, and Theorem 4.7 -/

section AlgorithmFourFive

/-- The 0-based `(i, j)`-entry of Algorithm 4.5 on `Fin (4 * x * y)` for parameters `(x, y)`
(`a = 2x, b = 2y, n = 4xy`). -/
def evenEvenEntry (x y : ℕ) (i j : Fin (4 * x * y)) : Fin (4 * x * y) :=
  have : NeZero (4 * x * y) := ⟨(Fin.pos i).ne'⟩
  zmodToFin (4 * x * y)
    (((j.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j.val +
      (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) : ZMod (4 * x * y))

/-- Definitional unfolding of `evenEvenEntry`. -/
lemma evenEvenEntry_def (x y : ℕ) (i j : Fin (4 * x * y)) :
    evenEvenEntry x y i j =
      have : NeZero (4 * x * y) := ⟨(Fin.pos i).ne'⟩
      zmodToFin (4 * x * y)
        (((j.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j.val +
          (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) :
          ZMod (4 * x * y)) := rfl

/-- Exact 1-based agreement with Algorithm 4.5 (`1 + (j-1)(2xy-x) + ⌊(j-1)/(4y)⌋ + (i-1)(2xy)
+ ∑_{k=1}^i R(k)`). -/
theorem evenEvenEntry_one_based (x y : ℕ) (i j : Fin (4 * x * y)) :
    (evenEvenEntry x y i j).val + 1 =
      (((1 + ((j.val + 1 : ℤ) - 1) * (2 * (x : ℤ) * y - x) +
        (((j.val + 1 : ℤ) - 1) / (4 * (y : ℤ))) +
        ((i.val + 1 : ℤ) - 1) * (2 * (x : ℤ) * y) +
        ∑ k ∈ Finset.Icc 1 (i.val + 1), evenEvenR x k - 1 : ℤ) % (4 * x * y)).toNat) + 1 := by
  have : NeZero (4 * x * y) := ⟨(Fin.pos i).ne'⟩
  rw [evenEvenEntry_def, zmodToFin_intCast_val, evenEvenRowOffset_eq_sum_Icc,
    evenEvenColOffset_def]
  congr 2
  have hdiv : (((j.val + 1 : ℤ) - 1) / (4 * (y : ℤ))) = ((j.val / (4 * y) : ℕ) : ℤ) := by
    rw [show (j.val + 1 : ℤ) - 1 = (j.val : ℤ) by ring, show (4 * (y : ℤ)) = ((4 * y : ℕ) : ℤ) by
      push_cast; ring, ← Int.natCast_ediv]
  rw [hdiv]
  push_cast
  ring_nf

private lemma finToZMod_evenEvenEntry {x y : ℕ} [NeZero (4 * x * y)] (i j : Fin (4 * x * y)) :
    finToZMod (4 * x * y) (evenEvenEntry x y i j) =
      (((j.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j.val +
        (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) : ZMod (4 * x * y)) := by
  rw [evenEvenEntry_def]
  have hinst : (⟨(Fin.pos i).ne'⟩ : NeZero (4 * x * y)) = ‹NeZero (4 * x * y)› :=
    Subsingleton.elim _ _
  rw [hinst, finToZMod_zmodToFin]

private lemma evenEven_row_inj {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (i j₁ j₂ : Fin (4 * x * y))
    (heq : evenEvenEntry x y i j₁ = evenEvenEntry x y i j₂) : j₁ = j₂ := by
  have hn_pos : 0 < 4 * x * y := by nlinarith
  have : NeZero (4 * x * y) := ⟨hn_pos.ne'⟩
  have hz := congrArg (finToZMod (4 * x * y)) heq
  rw [finToZMod_evenEvenEntry, finToZMod_evenEvenEntry] at hz
  have hcancel : (((j₁.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j₁.val : ℤ) :
      ZMod (4 * x * y)) =
      (((j₂.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j₂.val : ℤ) :
      ZMod (4 * x * y)) := by
    push_cast at hz ⊢; linear_combination hz
  have hmod : (2 * (x : ℤ) * y - x) * ((j₁.val : ℤ) - j₂.val) ≡
      evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val [ZMOD (4 * x * y)] := by
    have hcan2 : (((2 * (x : ℤ) * y - x) * ((j₁.val : ℤ) - j₂.val) : ℤ) : ZMod (4 * x * y)) =
        (((evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val : ℤ) : ZMod (4 * x * y))) := by
      push_cast at hcancel ⊢
      linear_combination hcancel
    rwa [show ((4 : ℤ) * x * y) = ((4 * x * y : ℕ) : ℤ) by push_cast; ring,
      ← ZMod.intCast_eq_intCast_iff]
  have hg : Nat.gcd (4 * x * y) (2 * (x : ℤ) * y - x).natAbs = x := by
    rw [show (2 * (x : ℤ) * y - x).natAbs = x * (2 * y - 1) by
      have : 2 * (x : ℤ) * y - x = ((x * (2 * y - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * y)]; push_cast; ring
      rw [this, Int.natAbs_natCast],
      show 4 * x * y = x * (4 * y) by ring, Nat.gcd_mul_left]
    have hg1 : Nat.gcd (4 * y) (2 * y - 1) ∣ 2 * (2 * y - 1) + 2 := by
      rw [show 2 * (2 * y - 1) + 2 = 4 * y by omega]; exact Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd (4 * y) (2 * y - 1) ∣ 2 * (2 * y - 1) :=
      (Nat.gcd_dvd_right (4 * y) (2 * y - 1)).mul_left 2
    have hg_two : Nat.gcd (4 * y) (2 * y - 1) ∣ 2 :=
      (Nat.dvd_add_right hg2).mp hg1
    have hg2_eq : Nat.gcd (4 * y) (2 * y - 1) ∣ 2 * (y - 1) + 1 := by
      rw [show 2 * (y - 1) + 1 = 2 * y - 1 by omega]; exact Nat.gcd_dvd_right _ _
    have hcop : Nat.gcd (4 * y) (2 * y - 1) = 1 :=
      Nat.dvd_one.mp ((Nat.dvd_add_right (hg_two.mul_right (y - 1))).mp hg2_eq)
    rw [hcop, mul_one]
  have hdvd_x : (x : ℤ) ∣ (evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val) := by
    have hd := gcd_dvd_of_mul_modEq hmod
    have hgcd_eq : Int.gcd ((4 * x * y : ℕ) : ℤ) (2 * (x : ℤ) * y - x) = x := by
      change Nat.gcd ((4 * x * y : ℕ) : ℤ).natAbs (2 * (x : ℤ) * y - x).natAbs = x
      rw [Int.natAbs_natCast]; exact hg
    rwa [hgcd_eq] at hd
  have hcol_bound : -(x : ℤ) < evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val ∧
      evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val < x := by
    simp only [evenEvenColOffset_def]
    have h1 : ((j₁.val / (4 * y) : ℕ) : ℤ) < x :=
      Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * y)).mpr (by linarith [j₁.isLt]))
    have h2 : ((j₂.val / (4 * y) : ℕ) : ℤ) < x :=
      Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * y)).mpr (by linarith [j₂.isLt]))
    have h01 : (0 : ℤ) ≤ ((j₁.val / (4 * y) : ℕ) : ℤ) := Nat.cast_nonneg _
    have h02 : (0 : ℤ) ≤ ((j₂.val / (4 * y) : ℕ) : ℤ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hcol_eq : evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd_x (by rw [Int.natAbs_natCast]; omega)
  rw [hcol_eq] at hmod
  have hdvd_4y := div_gcd_dvd_of_mul_modEq_zero hn_pos hmod
  have hgcd_eq : Int.gcd ((4 * x * y : ℕ) : ℤ) (2 * (x : ℤ) * y - x) = x := by
    change Nat.gcd ((4 * x * y : ℕ) : ℤ).natAbs (2 * (x : ℤ) * y - x).natAbs = x
    rw [Int.natAbs_natCast]; exact hg
  rw [hgcd_eq, show 4 * x * y / x = 4 * y by
    rw [show 4 * x * y = x * (4 * y) by ring, Nat.mul_div_cancel_left _ (by omega : 0 < x)]]
    at hdvd_4y
  have hj_diff : ((j₁.val : ℤ) - j₂.val).natAbs < (4 * y : ℕ) := by
    simp only [evenEvenColOffset_def] at hcol_eq
    have hdiv_eq : j₁.val / (4 * y) = j₂.val / (4 * y) := by omega
    have hm1 := Nat.div_add_mod j₁.val (4 * y)
    have hm2 := Nat.div_add_mod j₂.val (4 * y)
    rw [hdiv_eq] at hm1
    have hr1 : j₁.val % (4 * y) < 4 * y := Nat.mod_lt _ (by omega)
    have hr2 : j₂.val % (4 * y) < 4 * y := Nat.mod_lt _ (by omega)
    omega
  exact Fin.ext (by
    have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd_4y hj_diff); omega)

private lemma typeII_III_mem_Ico_nonneg_of_even_band {x a b t : ℕ} (hx : 2 ≤ x)
    (hsame : a / (2 * x) = b / (2 * x)) (hBeven : (a / (2 * x)) % 2 = 0)
    (ht : t ∈ Finset.Ico a b) : 0 ≤ typeIIOffset x t + typeIIIOffset x t := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
  have htb : t / (2 * x) = a / (2 * x) :=
    le_antisymm (hsame ▸ Nat.div_le_div_right (c := 2 * x) (le_of_lt h2))
      (Nat.div_le_div_right (c := 2 * x) h1)
  have hlo_t : (a / (2 * x)) * (2 * x) ≤ t := by
    rw [← htb]; exact Nat.div_mul_le_self t (2 * x)
  have ht_lt : t < (a / (2 * x) + 1) * (2 * x) := by
    have := Nat.lt_div_mul_add (a := t) (b := 2 * x) (by omega)
    rw [htb] at this
    nlinarith
  exact ((typeII_III_band_sign (B := a / (2 * x)) hx hlo_t ht_lt).1 hBeven).1

private lemma typeII_III_mem_Ico_nonpos_of_odd_band {x a b t : ℕ} (hx : 2 ≤ x)
    (hsame : a / (2 * x) = b / (2 * x)) (hBodd : (a / (2 * x)) % 2 ≠ 0)
    (ht : t ∈ Finset.Ico a b) : typeIIOffset x t + typeIIIOffset x t ≤ 0 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
  have htb : t / (2 * x) = a / (2 * x) :=
    le_antisymm (hsame ▸ Nat.div_le_div_right (c := 2 * x) (le_of_lt h2))
      (Nat.div_le_div_right (c := 2 * x) h1)
  have hlo_t : (a / (2 * x)) * (2 * x) ≤ t := by
    rw [← htb]; exact Nat.div_mul_le_self t (2 * x)
  have ht_lt : t < (a / (2 * x) + 1) * (2 * x) := by
    have := Nat.lt_div_mul_add (a := t) (b := 2 * x) (by omega)
    rw [htb] at this
    nlinarith
  exact ((typeII_III_band_sign (B := a / (2 * x)) hx hlo_t ht_lt).2 (by omega)).2

private lemma evenEven_block_and_col_eq {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (i₁ j₁ i₂ j₂ : Fin (4 * x * y)) (hi_le : i₁.val ≤ i₂.val)
    (hor : j₁ = j₂ ∨ bandIndex (2 * x) i₁ = bandIndex (2 * x) i₂)
    (hstack : stackIndex (2 * y) j₁ = stackIndex (2 * y) j₂)
    (heq : evenEvenEntry x y i₁ j₁ = evenEvenEntry x y i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hn_pos : 0 < 4 * x * y := by nlinarith
  have : NeZero (4 * x * y) := ⟨hn_pos.ne'⟩
  have hcol_off : evenEvenColOffset y j₁.val = evenEvenColOffset y j₂.val := by
    simp only [stackIndex_apply] at hstack
    simp only [evenEvenColOffset_def]
    have h4y : ∀ j : ℕ, j / (4 * y) = (j / (2 * y)) / 2 := fun j ↦ by
      rw [show 4 * y = (2 * y) * 2 by ring, Nat.div_div_eq_div_mul]
    rw [h4y j₁.val, h4y j₂.val, hstack]
  have hz := congrArg (finToZMod (4 * x * y)) heq
  rw [finToZMod_evenEvenEntry, finToZMod_evenEvenEntry, hcol_off] at hz
  have hmod : ((j₁.val : ℤ) - j₂.val) * (2 * (x : ℤ) * y - x) -
      ((i₂.val : ℤ) - i₁.val) * (2 * (x : ℤ) * y) ≡
      evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val [ZMOD (4 * x * y)] := by
    have hcan2 : ((((j₁.val : ℤ) - j₂.val) * (2 * (x : ℤ) * y - x) -
        ((i₂.val : ℤ) - i₁.val) * (2 * (x : ℤ) * y) : ℤ) : ZMod (4 * x * y)) =
        (((evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val : ℤ) : ZMod (4 * x * y))) := by
      push_cast at hz ⊢
      linear_combination hz
    rwa [show ((4 : ℤ) * x * y) = ((4 * x * y : ℕ) : ℤ) by push_cast; ring,
      ← ZMod.intCast_eq_intCast_iff]
  have hrow_diff_eq : evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val =
      ∑ t ∈ Finset.Ico i₁.val i₂.val, typeIOffset x t +
        ∑ t ∈ Finset.Ico i₁.val i₂.val, (typeIIOffset x t + typeIIIOffset x t) := by
    rw [evenEvenRowOffset_def, evenEvenRowOffset_def, ← Finset.sum_Ico_eq_sub _ hi_le,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [evenEvenR_eq_types]; ring
  have hdvd_x_row : (x : ℤ) ∣ (evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val) := by
    have hmod_x : ((4 * x * y : ℕ) : ℤ) ∣
        (((j₁.val : ℤ) - j₂.val) * (2 * (x : ℤ) * y - x) -
          ((i₂.val : ℤ) - i₁.val) * (2 * (x : ℤ) * y) -
          (evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val)) :=
      Int.modEq_iff_dvd.mp hmod.symm
    have hd1 : (x : ℤ) ∣ ((4 * x * y : ℕ) : ℤ) := ⟨4 * (y : ℤ), by push_cast; ring⟩
    have hd2 : (x : ℤ) ∣ (((j₁.val : ℤ) - j₂.val) * (2 * (x : ℤ) * y - x) -
        ((i₂.val : ℤ) - i₁.val) * (2 * (x : ℤ) * y)) :=
      ⟨((j₁.val : ℤ) - j₂.val) * (2 * y - 1) - ((i₂.val : ℤ) - i₁.val) * (2 * y), by ring⟩
    simpa using dvd_sub hd2 (hd1.trans hmod_x)
  have hdvd_sum_x : ∀ S : Finset ℕ, (x : ℤ) ∣ ∑ t ∈ S, typeIOffset x t := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact dvd_add (x_dvd_typeIOffset x a) ih
  have hdvd_x_II_III : (x : ℤ) ∣
      ∑ t ∈ Finset.Ico i₁.val i₂.val, (typeIIOffset x t + typeIIIOffset x t) := by
    rw [hrow_diff_eq] at hdvd_x_row
    exact (dvd_add_right (hdvd_sum_x _)).mp hdvd_x_row
  obtain ⟨hII_lo, hII_hi⟩ := typeII_III_sum_bounds hx hi_le
  have hII_zero : ∑ t ∈ Finset.Ico i₁.val i₂.val, (typeIIOffset x t + typeIIIOffset x t) = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd_x_II_III (by rw [Int.natAbs_natCast]; omega)
  have hj_eq : j₁ = j₂ := by
    rcases hor with hj | hband
    · exact hj
    · have hI0 : ∑ t ∈ Finset.Ico i₁.val i₂.val, typeIOffset x t = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
        simp only [bandIndex_apply] at hband
        refine typeIOffset_eq_zero_of_same_band hx ?_
        have hle1 : i₁.val / (2 * x) ≤ t / (2 * x) := Nat.div_le_div_right ht1
        have hle2 : (t + 1) / (2 * x) ≤ i₂.val / (2 * x) := Nat.div_le_div_right ht2
        have hle3 : t / (2 * x) ≤ (t + 1) / (2 * x) := Nat.div_le_div_right (Nat.le_succ t)
        omega
      rw [hrow_diff_eq, hI0, hII_zero, add_zero] at hmod
      have hm := Int.modEq_iff_dvd.mp hmod.symm
      rw [sub_zero] at hm
      obtain ⟨k, hk⟩ := hm
      have h4y_eq : ((j₁.val : ℤ) - j₂.val) * (2 * y - 1) - ((i₂.val : ℤ) - i₁.val) * (2 * y) =
          4 * (y : ℤ) * k := by
        have hmul : (x : ℤ) * (((j₁.val : ℤ) - j₂.val) * (2 * y - 1) -
            ((i₂.val : ℤ) - i₁.val) * (2 * y)) = (x : ℤ) * (4 * (y : ℤ) * k) := by
          calc (x : ℤ) * (((j₁.val : ℤ) - j₂.val) * (2 * y - 1) -
                ((i₂.val : ℤ) - i₁.val) * (2 * y))
              = ((j₁.val : ℤ) - j₂.val) * (2 * (x : ℤ) * y - x) -
                  ((i₂.val : ℤ) - i₁.val) * (2 * (x : ℤ) * y) := by ring
            _ = ((4 * x * y : ℕ) : ℤ) * k := hk
            _ = (x : ℤ) * (4 * (y : ℤ) * k) := by push_cast; ring
        exact mul_left_cancel₀ (by omega : (x : ℤ) ≠ 0) hmul
      have h2y_dvd : (2 * (y : ℤ)) ∣ ((j₁.val : ℤ) - j₂.val) := by
        have hd_prod : (2 * (y : ℤ)) ∣ (((j₁.val : ℤ) - j₂.val) * (2 * y - 1)) :=
          ⟨((i₂.val : ℤ) - i₁.val) + 2 * k, by linarith⟩
        have hsub_dvd : (2 * (y : ℤ)) ∣
            (((j₁.val : ℤ) - j₂.val) * (2 * y) - ((j₁.val : ℤ) - j₂.val) * (2 * y - 1)) :=
          dvd_sub (dvd_mul_left _ _) hd_prod
        simpa [mul_sub, mul_one] using hsub_dvd
      simp only [stackIndex_apply] at hstack
      have hm1 := Nat.div_add_mod j₁.val (2 * y)
      have hm2 := Nat.div_add_mod j₂.val (2 * y)
      have hq_y : 2 * y * (j₁.val / (2 * y)) = 2 * y * (j₂.val / (2 * y)) :=
        congrArg ((2 * y) * ·) hstack
      have hr1 : j₁.val % (2 * y) < 2 * y := Nat.mod_lt _ (by omega)
      have hr2 : j₂.val % (2 * y) < 2 * y := Nat.mod_lt _ (by omega)
      have hj_lt : ((j₁.val : ℤ) - j₂.val).natAbs < (2 * y : ℕ) := by omega
      exact Fin.ext (by
        have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2y_dvd hj_lt); omega)
  subst hj_eq
  refine ⟨?_, rfl⟩
  simp only [sub_self, zero_mul, zero_sub] at hmod
  have hdvd_2xy :
      (2 * (x : ℤ) * y) ∣ (evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val) := by
    have hm := Int.modEq_iff_dvd.mp hmod.symm
    have hd1 : (2 * (x : ℤ) * y) ∣ ((4 * x * y : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
    have hd2 : (2 * (x : ℤ) * y) ∣ -(((i₂.val : ℤ) - i₁.val) * (2 * (x : ℤ) * y)) :=
      ⟨-((i₂.val : ℤ) - i₁.val), by ring⟩
    simpa using dvd_sub hd2 (hd1.trans hm)
  rw [hrow_diff_eq, hII_zero, add_zero] at hdvd_2xy
  obtain ⟨hI_lo, _⟩ := typeI_sum_bounds (y := y) hx (by omega) hi_le (by have := i₂.isLt; omega)
  have hI_zero : ∑ t ∈ Finset.Ico i₁.val i₂.val, typeIOffset x t = 0 := by
    by_contra hne
    set S_I := ∑ t ∈ Finset.Ico i₁.val i₂.val, typeIOffset x t
    have hle_neg_x : S_I ≤ -(x : ℤ) := by
      obtain ⟨k, hk⟩ := hdvd_sum_x (Finset.Ico i₁.val i₂.val)
      change S_I = (x : ℤ) * k at hk
      have hnonpos : S_I ≤ 0 := Finset.sum_nonpos (fun t _ ↦ typeIOffset_nonpos x t)
      have hx_pos : (0 : ℤ) < x := by exact_mod_cast (by omega : 0 < x)
      have hk_neg : k < 0 := by
        by_contra hge
        have : 0 ≤ (x : ℤ) * k := mul_nonneg (le_of_lt hx_pos) (by omega)
        omega
      have : (x : ℤ) * k ≤ (x : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hx_pos)
      linarith
    obtain ⟨m, hm⟩ := hdvd_2xy
    change S_I = 2 * (x : ℤ) * y * m at hm
    have h2xy_pos : (0 : ℤ) < 2 * (x : ℤ) * y := by nlinarith
    have hm_neg : m < 0 := by
      by_contra hge
      have : 0 ≤ 2 * (x : ℤ) * y * m := mul_nonneg (le_of_lt h2xy_pos) (by omega)
      omega
    have : 2 * (x : ℤ) * y * m ≤ 2 * (x : ℤ) * y * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (le_of_lt h2xy_pos)
    linarith
  have hBstep : ∀ B : ℕ, (B + 1) * (2 * x) = B * (2 * x) + 2 * x := fun B ↦ by ring
  have hsingle_nonpos : ∀ {S : Finset ℕ} {g : ℕ → ℤ} {a : ℕ},
      (∀ t ∈ S, g t ≤ 0) → a ∈ S → ∑ t ∈ S, g t ≤ g a := by
    intro S g a hg ha
    have hle := Finset.single_le_sum (f := fun t ↦ -g t)
      (fun t ht ↦ neg_nonneg.mpr (hg t ht)) ha
    simp only [Finset.sum_neg_distrib] at hle
    omega
  have hsame_band : bandIndex (2 * x) i₁ = bandIndex (2 * x) i₂ := by
    simp only [bandIndex_apply]
    by_contra hdiff
    have hlt_band : i₁.val / (2 * x) < i₂.val / (2 * x) :=
      lt_of_le_of_ne (Nat.div_le_div_right hi_le) hdiff
    set B := i₁.val / (2 * x)
    have hsB : (B + 1) * (2 * x) = B * (2 * x) + 2 * x := by ring
    let t₀ := (B + 1) * (2 * x) - 1
    have hpos_B : 1 ≤ (B + 1) * (2 * x) := by nlinarith
    have ht0_eq : t₀ + 1 = (B + 1) * (2 * x) := by dsimp [t₀]; omega
    have ht₀_mem : t₀ ∈ Finset.Ico i₁.val i₂.val := by
      rw [Finset.mem_Ico]
      have h1 : i₁.val < (B + 1) * (2 * x) := by
        have := Nat.lt_div_mul_add (a := i₁.val) (b := 2 * x) (by omega)
        change i₁.val < B * (2 * x) + 2 * x at this
        nlinarith
      have h2 : (B + 1) * (2 * x) ≤ i₂.val :=
        (Nat.mul_le_mul_right _ hlt_band).trans (Nat.div_mul_le_self _ _)
      omega
    have ht₀_val : typeIOffset x t₀ = -(x : ℤ) := by
      dsimp only [typeIOffset]
      have hmul2 : (B + 1) * (2 * x) = 2 * ((B + 1) * x) := by ring
      have hp : t₀ % 2 = 1 := by omega
      have hm : (t₀ + 2) % (2 * x) = 1 := by
        rw [show t₀ + 2 = 1 + (2 * x) * (B + 1) by linarith,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * x)]
      simp [hp, hm]
    have hle_t₀ : ∑ t ∈ Finset.Ico i₁.val i₂.val, typeIOffset x t ≤ typeIOffset x t₀ :=
      hsingle_nonpos (fun t _ ↦ typeIOffset_nonpos x t) ht₀_mem
    omega
  by_contra hne_i
  have hlt_i : i₁.val < i₂.val := lt_of_le_of_ne hi_le (Fin.val_ne_of_ne hne_i)
  by_cases hi_step : i₂.val = i₁.val + 1 ∧ i₁.val % 2 = 0
  · have hdiff0 : evenEvenRowOffset x i₂.val - evenEvenRowOffset x i₁.val = 0 := by
      rw [hi_step.1, evenEvenRowOffset_succ, evenEvenR_of_even x (by omega), add_zero, sub_self]
    rw [hdiff0] at hmod
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hi2_z : (i₂.val : ℤ) = (i₁.val : ℤ) + 1 := by exact_mod_cast hi_step.1
    have hi_diff_z : (i₂.val : ℤ) - i₁.val = 1 := by linarith
    rw [hi_diff_z] at hk
    have h2xy_pos : (0 : ℤ) < 2 * (x : ℤ) * y := by nlinarith
    have h4xy_gt : 2 * (x : ℤ) * y < 4 * (x : ℤ) * y := by nlinarith
    have hk1 : 1 ≤ k := by nlinarith
    nlinarith
  let t_odd := if i₁.val % 2 = 1 then i₁.val else i₁.val + 1
  have ht_mem : t_odd ∈ Finset.Ico i₁.val i₂.val := by
    rw [Finset.mem_Ico]; dsimp [t_odd]; split_ifs <;> omega
  have ht_odd : t_odd % 2 = 1 := by dsimp [t_odd]; split_ifs <;> omega
  set B := i₁.val / (2 * x)
  have hsB : (B + 1) * (2 * x) = B * (2 * x) + 2 * x := by ring
  have hpos_B : 1 ≤ (B + 1) * (2 * x) := by nlinarith
  have ht_band : t_odd / (2 * x) = B := by
    have hle1 : B ≤ t_odd / (2 * x) :=
      Nat.div_le_div_right (by dsimp [t_odd]; split_ifs <;> omega)
    have hle2 : t_odd / (2 * x) ≤ i₂.val / (2 * x) :=
      Nat.div_le_div_right (by dsimp [t_odd]; split_ifs <;> omega)
    simp only [bandIndex_apply] at hsame_band; omega
  have hBa : B * (2 * x) ≤ t_odd := ht_band ▸ Nat.div_mul_le_self _ _
  have haB : t_odd < (B + 1) * (2 * x) := by
    have := Nat.lt_div_mul_add (a := t_odd) (b := 2 * x) (by omega)
    rw [ht_band] at this
    nlinarith
  have hi2_lt : i₂.val < (B + 1) * (2 * x) := by
    have := Nat.lt_div_mul_add (a := i₂.val) (b := 2 * x) (by omega)
    simp only [bandIndex_apply] at hsame_band
    rw [← hsame_band] at this
    change i₂.val < B * (2 * x) + 2 * x at this
    nlinarith
  have ht_ne1 : (t_odd + 2) % (2 * x) ≠ 1 := by
    intro hmod1
    set m := 2 * x
    have hm : 1 < m := by omega
    have hmod1' : ((t_odd + 1) + 1) % m = 1 := by simpa [Nat.add_assoc] using hmod1
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_succ_mod_eq_one hm hmod1')
    have hq_le : q ≤ B := by
      by_contra hgt
      have : (B + 1) * m ≤ m * q := by
        rw [show m * q = q * m by ring]; exact Nat.mul_le_mul_right _ (by omega)
      have ht_le : t_odd + 1 ≤ i₂.val := (Finset.mem_Ico.mp ht_mem).2
      omega
    have : m * q ≤ B * m := by
      rw [show m * q = q * m by ring]; exact Nat.mul_le_mul_right _ hq_le
    omega
  have hBdef : i₁.val / (2 * x) = B := rfl
  clear_value B
  by_cases hBeven : B % 2 = 0
  · have hpos_t : 1 ≤ typeIIOffset x t_odd + typeIIIOffset x t_odd := by
      obtain ⟨hge0, _⟩ := (typeII_III_band_sign (B := B) hx hBa haB).1 hBeven
      have hne0 : typeIIOffset x t_odd + typeIIIOffset x t_odd ≠ 0 := by
        dsimp only [typeIIOffset, typeIIIOffset]
        split_ifs <;> omega
      omega
    simp only [bandIndex_apply] at hsame_band
    have hBeven' : (i₁.val / (2 * x)) % 2 = 0 := hBdef ▸ hBeven
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = t_odd := ⟨t_odd, rfl⟩
    rw [← ht₀] at ht_mem hpos_t
    have hsum_pos : 1 ≤ ∑ t ∈ Finset.Ico i₁.val i₂.val, (typeIIOffset x t + typeIIIOffset x t) := by
      have hle := Finset.single_le_sum (f := fun t ↦ typeIIOffset x t + typeIIIOffset x t)
        (fun t ht ↦ typeII_III_mem_Ico_nonneg_of_even_band hx hsame_band hBeven' ht) ht_mem
      linarith
    linarith
  · have hneg_t : typeIIOffset x t_odd + typeIIIOffset x t_odd ≤ -1 := by
      obtain ⟨_, hle0⟩ := (typeII_III_band_sign (B := B) hx hBa haB).2 (by omega)
      have hne0 : typeIIOffset x t_odd + typeIIIOffset x t_odd ≠ 0 := by
        dsimp only [typeIIOffset, typeIIIOffset]
        split_ifs <;> omega
      omega
    simp only [bandIndex_apply] at hsame_band
    have hBodd' : (i₁.val / (2 * x)) % 2 ≠ 0 := hBdef ▸ hBeven
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = t_odd := ⟨t_odd, rfl⟩
    rw [← ht₀] at ht_mem hneg_t
    have hsum_neg :
        ∑ t ∈ Finset.Ico i₁.val i₂.val, (typeIIOffset x t + typeIIIOffset x t) ≤ -1 := by
      have hle := hsingle_nonpos (g := fun t ↦ typeIIOffset x t + typeIIIOffset x t)
        (fun t ht ↦ typeII_III_mem_Ico_nonpos_of_odd_band hx hsame_band hBodd' ht) ht_mem
      linarith
    linarith

/-- For `2 ≤ x` and `2 ≤ y`, `evenEvenEntry x y` is a Latin square of order `4 * x * y`. -/
theorem isLatinSquare_evenEvenEntry {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    IsLatinSquare (evenEvenEntry x y) := by
  rw [isLatinSquare_iff]
  refine ⟨fun i ↦ Finite.injective_iff_bijective.mp fun j₁ j₂ heq ↦
      evenEven_row_inj hx hy i j₁ j₂ heq,
    fun j ↦ Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ ?_⟩
  rcases le_total i₁.val i₂.val with hle | hle
  · exact (evenEven_block_and_col_eq hx hy i₁ j i₂ j hle (Or.inl rfl) rfl heq).1
  · exact (evenEven_block_and_col_eq hx hy i₂ j i₁ j hle (Or.inl rfl) rfl heq.symm).1.symm

/-- Bundled `(2x, 2y)`-Sudoku Latin square produced by Algorithm 4.5 for `2 ≤ x` and `2 ≤ y`. -/
def evenEvenSquare (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) : LatinSquare (Fin (4 * x * y)) where
  toFun := evenEvenEntry x y
  row_bijective := (isLatinSquare_evenEvenEntry hx hy).1
  col_bijective := (isLatinSquare_evenEvenEntry hx hy).2

/-- Definitional unfolding of `evenEvenSquare`. -/
lemma evenEvenSquare_def (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    evenEvenSquare x y hx hy =
      ⟨evenEvenEntry x y, (isLatinSquare_evenEvenEntry hx hy).1,
        (isLatinSquare_evenEvenEntry hx hy).2⟩ := rfl

/-- Evaluating `evenEvenSquare x y hx hy` at `(i, j)`. -/
@[simp, grind =] lemma evenEvenSquare_apply (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (i j : Fin (4 * x * y)) :
    evenEvenSquare x y hx hy i j = evenEvenEntry x y i j := rfl

/-- `evenEvenSquare x y hx hy` is a `(2 * x, 2 * y)`-Sudoku Latin square. -/
theorem isSudoku_evenEvenSquare {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    IsSudoku (2 * x) (2 * y) (evenEvenSquare x y hx hy) := by
  rw [isSudoku_iff]
  refine ⟨by ring, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
  simp only [evenEvenSquare_apply] at heq
  rcases le_total i₁.val i₂.val with hle | hle
  · exact evenEven_block_and_col_eq hx hy i₁ j₁ i₂ j₂ hle (Or.inr hband) hstack heq
  · have h :=
      evenEven_block_and_col_eq hx hy i₂ j₂ i₁ j₁ hle (Or.inr hband.symm) hstack.symm heq.symm
    exact ⟨h.1.symm, h.2.symm⟩

/-- `evenEvenSquare x y hx hy` has inner distance at least `(4 * x * y - 2 * x) / 2`. -/
theorem le_innerDist_evenEvenSquare {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (4 * x * y - 2 * x) / 2 ≤ innerDist (evenEvenSquare x y hx hy) := by
  have hn_pos : 0 < 4 * x * y := by nlinarith
  have : NeZero (4 * x * y) := ⟨hn_pos.ne'⟩
  have hn2 : 2 ≤ 4 * x * y := by nlinarith
  have hle_x : x ≤ 2 * x * y := by nlinarith
  have hle_2x : 2 * x ≤ 4 * x * y := by nlinarith
  have hle_1 : 1 ≤ 2 * x * y := by nlinarith
  have hhalf : 4 * x * y / 2 = 2 * x * y := by
    rw [show 4 * x * y = (2 * x * y) * 2 by ring, Nat.mul_div_cancel _ two_pos]
  have htarget : (4 * x * y - 2 * x) / 2 = 2 * x * y - x := by
    rw [show 4 * x * y - 2 * x = (2 * x * y - x) * 2 by zify [hle_2x, hle_x]; ring,
      Nat.mul_div_cancel _ two_pos]
  rw [htarget, le_innerDist_iff _ hn2]
  intro p q hpq
  have hstep_horiz : ∀ (i j₁ j₂ : Fin (4 * x * y)), j₁.val + 1 = j₂.val →
      2 * x * y - x ≤ adjDist (evenEvenEntry x y i j₁) (evenEvenEntry x y i j₂) := by
    intro i j₁ j₂ hstep
    rw [adjDist_eq_valMinAbs, finToZMod_evenEvenEntry, finToZMod_evenEvenEntry]
    have hj2_cast : (j₂.val : ℤ) = (j₁.val : ℤ) + 1 := by exact_mod_cast hstep.symm
    have hsub : ((((j₁.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j₁.val +
          (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) :
          ZMod (4 * x * y)) -
        (((j₂.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j₂.val +
          (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) :
          ZMod (4 * x * y))) =
        -((2 * (x : ℤ) * y - x + (evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val) : ℤ) :
          ZMod (4 * x * y)) := by
      calc (((j₁.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j₁.val +
              (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) :
              ZMod (4 * x * y)) -
            (((j₂.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j₂.val +
              (i.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i.val : ℤ) :
              ZMod (4 * x * y))
          = (((j₁.val : ℤ) - j₂.val) * (2 * (x : ℤ) * y - x) -
              (evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val) : ℤ) := by push_cast; ring
        _ = -((2 * (x : ℤ) * y - x +
              (evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val) : ℤ) :
              ZMod (4 * x * y)) := by rw [hj2_cast]; push_cast; ring
    rw [hsub, ZMod.natAbs_valMinAbs_neg]
    have hcol_step : evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val = 0 ∨
        evenEvenColOffset y j₂.val - evenEvenColOffset y j₁.val = 1 := by
      simp only [evenEvenColOffset_def]
      have h4y_pos : 0 < 4 * y := by nlinarith
      have h4y1 : 4 * y - 1 < 4 * y := by omega
      by_cases hdvd : (4 * y) ∣ j₂.val
      · obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq0
          · rw [mul_zero] at hq; omega
          · exact hq0
        have hq2 : j₂.val / (4 * y) = q := by
          rw [hq, Nat.mul_div_cancel_left _ h4y_pos]
        have hq1 : j₁.val / (4 * y) = q - 1 := by
          have hsub_q : (q - 1) * (4 * y) + (4 * y - 1) + 1 = q * (4 * y) := by
            zify [hq_pos, h4y_pos]; nlinarith
          have hj1_eq : j₁.val = (q - 1) * (4 * y) + (4 * y - 1) := by linarith
          rw [hj1_eq, Nat.add_div_eq_of_add_mod_lt (by
              rw [Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt h4y1]; exact h4y1),
            Nat.mul_div_cancel _ h4y_pos, Nat.div_eq_of_lt h4y1, add_zero]
        omega
      · have hsame : j₂.val / (4 * y) = j₁.val / (4 * y) := by
          have hm := Nat.div_add_mod j₁.val (4 * y)
          have hmod_lt : j₁.val % (4 * y) + 1 < 4 * y := by
            have hlt := Nat.mod_lt j₁.val h4y_pos
            by_contra hge
            have : (4 * y) ∣ j₂.val := ⟨j₁.val / (4 * y) + 1, by linarith⟩
            exact hdvd this
          have hj2_eq : j₂.val = (j₁.val / (4 * y)) * (4 * y) + (j₁.val % (4 * y) + 1) := by
            linarith
          rw [hj2_eq, Nat.add_div_eq_of_add_mod_lt (by
              rw [Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hmod_lt]; exact hmod_lt),
            Nat.mul_div_cancel _ h4y_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
        omega
    rcases hcol_step with h0 | h1
    · rw [h0, add_zero]
      have hpos_d : 0 ≤ 2 * (x : ℤ) * y - x := by nlinarith
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hpos_d
      have hd_nat : d = 2 * x * y - x := by zify [hle_x]; linarith
      rw [hd, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf, hd_nat]; omega : d ≤ 4 * x * y / 2),
        Int.natAbs_natCast]
      linarith
    · rw [h1]
      have hpos_d : 0 ≤ 2 * (x : ℤ) * y - x + 1 := by nlinarith
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hpos_d
      have hd_nat : d = 2 * x * y - x + 1 := by zify [hle_x]; linarith
      rw [hd, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf, hd_nat]; omega : d ≤ 4 * x * y / 2),
        Int.natAbs_natCast]
      linarith
  have hstep_vert : ∀ (i₁ i₂ j : Fin (4 * x * y)), i₁.val + 1 = i₂.val →
      2 * x * y - x ≤ adjDist (evenEvenEntry x y i₁ j) (evenEvenEntry x y i₂ j) := by
    intro i₁ i₂ j hstep
    rw [adjDist_eq_valMinAbs, finToZMod_evenEvenEntry, finToZMod_evenEvenEntry]
    have hsub : ((((j.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j.val +
          (i₁.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i₁.val : ℤ) :
          ZMod (4 * x * y)) -
        (((j.val : ℤ) * (2 * (x : ℤ) * y - x) + evenEvenColOffset y j.val +
          (i₂.val : ℤ) * (2 * (x : ℤ) * y) + evenEvenRowOffset x i₂.val : ℤ) :
          ZMod (4 * x * y))) =
        -((2 * (x : ℤ) * y + evenEvenR x (i₁.val + 2) : ℤ) : ZMod (4 * x * y)) := by
      have hi2_eq : i₂.val = i₁.val + 1 := hstep.symm
      rw [hi2_eq, evenEvenRowOffset_succ]
      push_cast
      ring
    rw [hsub, ZMod.natAbs_valMinAbs_neg]
    have hR_cases : evenEvenR x (i₁.val + 2) = 0 ∨ evenEvenR x (i₁.val + 2) = -(x : ℤ) ∨
        evenEvenR x (i₁.val + 2) = 1 ∨ evenEvenR x (i₁.val + 2) = -1 := by
      dsimp only [evenEvenR]; split_ifs <;> simp
    rcases hR_cases with hR | hR | hR | hR
    · rw [hR, add_zero]
      have hd : 2 * (x : ℤ) * y = ((2 * x * y : ℕ) : ℤ) := by push_cast; ring
      rw [hd, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf] : 2 * x * y ≤ 4 * x * y / 2),
        Int.natAbs_natCast]
      omega
    · rw [hR]
      have hpos_d : 0 ≤ 2 * (x : ℤ) * y + -(x : ℤ) := by nlinarith
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hpos_d
      have hd_nat : d = 2 * x * y - x := by zify [hle_x]; linarith
      rw [hd, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf]; omega : d ≤ 4 * x * y / 2),
        Int.natAbs_natCast]
      omega
    · rw [hR]
      have hneg_eq : ((2 * (x : ℤ) * y + 1 : ℤ) : ZMod (4 * x * y)) =
          -(((2 * x * y - 1 : ℕ) : ℤ) : ZMod (4 * x * y)) := by
        rw [Nat.cast_sub hle_1]; push_cast
        have hzero : ((4 * x * y : ℕ) : ZMod (4 * x * y)) = 0 := ZMod.natCast_self _
        push_cast at hzero
        linear_combination hzero
      rw [hneg_eq, ZMod.natAbs_valMinAbs_neg, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf]; omega : 2 * x * y - 1 ≤ 4 * x * y / 2),
        Int.natAbs_natCast]
      omega
    · rw [hR]
      have hpos_d : 0 ≤ 2 * (x : ℤ) * y + -1 := by nlinarith
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hpos_d
      have hd_nat : d = 2 * x * y - 1 := by zify [hle_1]; linarith
      rw [hd, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf]; omega : d ≤ 4 * x * y / 2),
        Int.natAbs_natCast]
      omega
  rcases hpq with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · simp only [evenEvenSquare_apply, hrow]; exact hstep_horiz q.1 p.2 q.2 hcol
  · rw [adjDist_comm]; simp only [evenEvenSquare_apply, hrow]; exact hstep_horiz q.1 q.2 p.2 hcol
  · simp only [evenEvenSquare_apply, hcol]; exact hstep_vert p.1 q.1 q.2 hrow
  · rw [adjDist_comm]; simp only [evenEvenSquare_apply, hcol]; exact hstep_vert q.1 p.1 q.2 hrow

private lemma sudokuMaxInnerDist_two_even {b : ℕ} (hb2 : 2 ≤ b) (hb_even : Even b) :
    (2 * b - 2) / 2 ≤ sudokuMaxInnerDist 2 b := by
  have hb_pos : 0 < b := by omega
  have hn_pos : 0 < 2 * b := by omega
  have : NeZero (2 * b) := ⟨hn_pos.ne'⟩
  let entry : Fin (2 * b) → Fin (2 * b) → Fin (2 * b) := fun i j ↦
    zmodToFin (2 * b)
      ((((i.val / 2 : ℕ) : ℤ) + ((i.val % 2 : ℕ) : ℤ) * b +
        (j.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b))
  have hcol_inj : ∀ (i₁ i₂ : Fin (2 * b)),
      ((i₁.val / 2 : ℕ) : ℤ) + ((i₁.val % 2 : ℕ) : ℤ) * b ≡
        ((i₂.val / 2 : ℕ) : ℤ) + ((i₂.val % 2 : ℕ) : ℤ) * b [ZMOD (2 * b)] → i₁ = i₂ := by
    intro i₁ i₂ hmod
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hm1 := Nat.div_add_mod i₁.val 2; have hm2 := Nat.div_add_mod i₂.val 2
    have hr1 : i₁.val % 2 < 2 := Nat.mod_lt _ two_pos
    have hr2 : i₂.val % 2 < 2 := Nat.mod_lt _ two_pos
    have hq1 : i₁.val / 2 < b := by omega
    have hq2 : i₂.val / 2 < b := by omega
    have hq1_z : ((i₁.val / 2 : ℕ) : ℤ) < b := by exact_mod_cast hq1
    have hq2_z : ((i₂.val / 2 : ℕ) : ℤ) < b := by exact_mod_cast hq2
    have hr1_z : ((i₁.val % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.mp hr1)
    have hr2_z : ((i₂.val % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.mp hr2)
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    have heq_z : ((i₁.val / 2 : ℕ) : ℤ) + ((i₁.val % 2 : ℕ) : ℤ) * b =
        ((i₂.val / 2 : ℕ) : ℤ) + ((i₂.val % 2 : ℕ) : ℤ) * b := by
      rw [hk0, mul_zero] at hk; linarith
    have hs_eq : i₁.val % 2 = i₂.val % 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : i₁.val % 2 = 0 ∧ i₂.val % 2 = 1 := by omega
        have : ((i₁.val % 2 : ℕ) : ℤ) = 0 ∧ ((i₂.val % 2 : ℕ) : ℤ) = 1 := by
          exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        nlinarith
      · have : i₁.val % 2 = 1 ∧ i₂.val % 2 = 0 := by omega
        have : ((i₁.val % 2 : ℕ) : ℤ) = 1 ∧ ((i₂.val % 2 : ℕ) : ℤ) = 0 := by
          exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        nlinarith
    have hq_eq_n : i₁.val / 2 = i₂.val / 2 := by
      have hs_z : ((i₁.val % 2 : ℕ) : ℤ) = ((i₂.val % 2 : ℕ) : ℤ) := by exact_mod_cast hs_eq
      rw [hs_z] at heq_z
      exact_mod_cast add_right_cancel heq_z
    exact Fin.ext (by omega)
  let L : LatinSquare (Fin (2 * b)) :=
    { toFun := entry
      row_bijective := fun i ↦ by
        rw [← Finite.injective_iff_bijective]; intro j₁ j₂ hj
        have hz := congrArg (finToZMod (2 * b)) hj
        simp only [entry, finToZMod_zmodToFin] at hz
        have hcan : (((j₁.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)) =
            (((j₂.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)) := by
          push_cast at hz ⊢; linear_combination hz
        have hmod : ((b : ℤ) - 1) * ((j₁.val : ℤ) - j₂.val) ≡ 0 [ZMOD (2 * b)] := by
          rw [show ((2 : ℤ) * b) = ((2 * b : ℕ) : ℤ) by push_cast; ring,
            ← ZMod.intCast_eq_intCast_iff]
          push_cast at hcan ⊢; linear_combination hcan
        have hcop : Int.gcd ((2 * b : ℕ) : ℤ) ((b : ℤ) - 1) = 1 := by
          change Nat.gcd ((2 * b : ℕ) : ℤ).natAbs ((b : ℤ) - 1).natAbs = 1
          rw [Int.natAbs_natCast, show ((b : ℤ) - 1).natAbs = b - 1 by omega]
          obtain ⟨k, rfl⟩ := hb_even
          have hg1 : Nat.gcd (2 * (k + k)) (k + k - 1) ∣ 2 * (k + k - 1) + 2 := by
            rw [show 2 * (k + k - 1) + 2 = 2 * (k + k) by omega]; exact Nat.gcd_dvd_left _ _
          have hg2 : Nat.gcd (2 * (k + k)) (k + k - 1) ∣ k + k - 1 := Nat.gcd_dvd_right _ _
          have hg_two : Nat.gcd (2 * (k + k)) (k + k - 1) ∣ 2 :=
            (Nat.dvd_add_right (hg2.mul_left 2)).mp hg1
          have hg2_eq : Nat.gcd (2 * (k + k)) (k + k - 1) ∣ 2 * (k - 1) + 1 := by
            rw [show 2 * (k - 1) + 1 = k + k - 1 by omega]; exact hg2
          exact Nat.dvd_one.mp ((Nat.dvd_add_right (hg_two.mul_right (k - 1))).mp hg2_eq)
        have hdvd := div_gcd_dvd_of_mul_modEq_zero hn_pos hmod
        rw [hcop, Nat.div_one] at hdvd
        exact Fin.ext (by
          have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
            (by rw [Int.natAbs_natCast]; omega)); omega)
      col_bijective := fun j ↦ by
        rw [← Finite.injective_iff_bijective]; intro i₁ i₂ hi
        have hz := congrArg (finToZMod (2 * b)) hi
        simp only [entry, finToZMod_zmodToFin] at hz
        have hcan : ((((i₁.val / 2 : ℕ) : ℤ) + ((i₁.val % 2 : ℕ) : ℤ) * b : ℤ) : ZMod (2 * b)) =
            ((((i₂.val / 2 : ℕ) : ℤ) + ((i₂.val % 2 : ℕ) : ℤ) * b : ℤ) : ZMod (2 * b)) := by
          push_cast at hz ⊢; linear_combination hz
        exact hcol_inj i₁ i₂ ((ZMod.intCast_eq_intCast_iff _ _ (2 * b)).mp hcan) }
  refine le_sudokuMaxInnerDist_of_exists ⟨L, ?_, ?_⟩
  · rw [isSudoku_iff]
    refine ⟨rfl, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
    simp only [bandIndex_apply, stackIndex_apply] at hband hstack
    have hz := congrArg (finToZMod (2 * b)) heq
    simp only [L, entry, finToZMod_zmodToFin] at hz
    have hm : ((i₁.val / 2 : ℕ) : ℤ) + ((i₁.val % 2 : ℕ) : ℤ) * b + (j₁.val : ℤ) * (b - 1) ≡
        ((i₂.val / 2 : ℕ) : ℤ) + ((i₂.val % 2 : ℕ) : ℤ) * b + (j₂.val : ℤ) * (b - 1)
          [ZMOD (2 * b)] := by
      rw [show ((2 : ℤ) * b) = ((2 * b : ℕ) : ℤ) by push_cast; ring,
        ← ZMod.intCast_eq_intCast_iff]
      push_cast at hz ⊢; exact hz
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    have hb_dvd : (b : ℤ) ∣ (((j₁.val : ℤ) - j₂.val) * (b - 1)) := by
      have hband_z : ((i₁.val / 2 : ℕ) : ℤ) = ((i₂.val / 2 : ℕ) : ℤ) := by exact_mod_cast hband
      refine ⟨-2 * k + (((i₂.val % 2 : ℕ) : ℤ) - ((i₁.val % 2 : ℕ) : ℤ)), ?_⟩
      linarith
    have hb_dvd_j : (b : ℤ) ∣ ((j₁.val : ℤ) - j₂.val) := by
      have hb_self : (b : ℤ) ∣ (((j₁.val : ℤ) - j₂.val) * b) := dvd_mul_left _ _
      simpa [mul_sub, mul_one] using dvd_sub hb_self hb_dvd
    have hm1 := Nat.div_add_mod j₁.val b; have hm2 := Nat.div_add_mod j₂.val b
    have hq_eq : b * (j₁.val / b) = b * (j₂.val / b) := congrArg (b * ·) hstack
    have hr1 : j₁.val % b < b := Nat.mod_lt _ hb_pos
    have hr2 : j₂.val % b < b := Nat.mod_lt _ hb_pos
    have hj_eq : j₁ = j₂ := Fin.ext (by
      have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hb_dvd_j
        (by rw [Int.natAbs_natCast]; omega)); omega)
    subst hj_eq
    have hi_mod : ((i₁.val / 2 : ℕ) : ℤ) + ((i₁.val % 2 : ℕ) : ℤ) * b ≡
        ((i₂.val / 2 : ℕ) : ℤ) + ((i₂.val % 2 : ℕ) : ℤ) * b [ZMOD (2 * b)] :=
      Int.ModEq.add_right_cancel' ((j₁.val : ℤ) * (b - 1)) hm
    exact ⟨hcol_inj i₁ i₂ hi_mod, rfl⟩
  · rw [le_innerDist_iff _ (by omega : 2 ≤ 2 * b)]
    intro p q hpq
    have hhalf_b : 2 * b / 2 = b := Nat.mul_div_cancel_left b two_pos
    have htarget_b : (2 * b - 2) / 2 = b - 1 := by
      rw [show 2 * b - 2 = (b - 1) * 2 by omega, Nat.mul_div_cancel _ two_pos]
    rw [htarget_b]
    have hdiff : ∀ (u₁ v₁ u₂ v₂ : Fin (2 * b)),
        ((u₁.val = u₂.val ∧ v₁.val + 1 = v₂.val) ∨ (v₁.val = v₂.val ∧ u₁.val + 1 = u₂.val)) →
        b - 1 ≤ adjDist (L u₁ v₁) (L u₂ v₂) := by
      intro u₁ v₁ u₂ v₂ hstep
      rw [adjDist_eq_valMinAbs]
      simp only [L, entry, finToZMod_zmodToFin]
      rcases hstep with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have hv_cast : (v₂.val : ℤ) = (v₁.val : ℤ) + 1 := by exact_mod_cast hv.symm
        have hsub : (((((u₁.val / 2 : ℕ) : ℤ) + ((u₁.val % 2 : ℕ) : ℤ) * b +
              (v₁.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)) -
            ((((u₂.val / 2 : ℕ) : ℤ) + ((u₂.val % 2 : ℕ) : ℤ) * b +
              (v₂.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b))) =
            -(((b - 1 : ℕ) : ℤ) : ZMod (2 * b)) := by
          calc (((((u₁.val / 2 : ℕ) : ℤ) + ((u₁.val % 2 : ℕ) : ℤ) * b +
                  (v₁.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)) -
                ((((u₂.val / 2 : ℕ) : ℤ) + ((u₂.val % 2 : ℕ) : ℤ) * b +
                  (v₂.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)))
              = ((((v₁.val : ℤ) - v₂.val) * (b - 1) : ℤ) : ZMod (2 * b)) := by
                  rw [hu]; push_cast; ring
            _ = -(((b - 1 : ℕ) : ℤ) : ZMod (2 * b)) := by
                  rw [hv_cast, Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring
        rw [hsub, ZMod.natAbs_valMinAbs_neg, Int.cast_natCast,
          ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf_b]; omega : b - 1 ≤ 2 * b / 2),
          Int.natAbs_natCast]
      · have hmod2 : u₁.val % 2 = 0 ∨ u₁.val % 2 = 1 := by omega
        rcases hmod2 with h0 | h1
        · have hdiv2 : u₂.val / 2 = u₁.val / 2 := by omega
          have hrem2 : u₂.val % 2 = 1 := by omega
          have hsub : (((((u₁.val / 2 : ℕ) : ℤ) + ((u₁.val % 2 : ℕ) : ℤ) * b +
                (v₁.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)) -
              ((((u₂.val / 2 : ℕ) : ℤ) + ((u₂.val % 2 : ℕ) : ℤ) * b +
                (v₂.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b))) =
              -(((b : ℕ) : ℤ) : ZMod (2 * b)) := by
            rw [hv, h0, hdiv2, hrem2]; push_cast; ring
          rw [hsub, ZMod.natAbs_valMinAbs_neg, Int.cast_natCast,
            ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf_b] : b ≤ 2 * b / 2),
            Int.natAbs_natCast]
          omega
        · have hdiv2 : u₂.val / 2 = u₁.val / 2 + 1 := by omega
          have hrem2 : u₂.val % 2 = 0 := by omega
          have hsub : (((((u₁.val / 2 : ℕ) : ℤ) + ((u₁.val % 2 : ℕ) : ℤ) * b +
                (v₁.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b)) -
              ((((u₂.val / 2 : ℕ) : ℤ) + ((u₂.val % 2 : ℕ) : ℤ) * b +
                (v₂.val : ℤ) * (b - 1) : ℤ) : ZMod (2 * b))) =
              (((b - 1 : ℕ) : ℤ) : ZMod (2 * b)) := by
            rw [hv, h1, hdiv2, hrem2, Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring
          rw [hsub, Int.cast_natCast,
            ZMod.valMinAbs_natCast_of_le_half (by rw [hhalf_b]; omega : b - 1 ≤ 2 * b / 2),
            Int.natAbs_natCast]
    rcases hpq with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
    · exact hdiff p.1 p.2 q.1 q.2 (Or.inl ⟨congrArg Fin.val hrow, hcol⟩)
    · rw [adjDist_comm]; exact hdiff q.1 q.2 p.1 p.2 (Or.inl ⟨congrArg Fin.val hrow.symm, hcol⟩)
    · exact hdiff p.1 p.2 q.1 q.2 (Or.inr ⟨congrArg Fin.val hcol, hrow⟩)
    · rw [adjDist_comm]; exact hdiff q.1 q.2 p.1 p.2 (Or.inr ⟨congrArg Fin.val hcol.symm, hrow⟩)

/-- **Theorem 4.7**: For all positive even integers `a` and `b`,
`MiD(L_{a,b}) ≥ (a * b - a) / 2`. -/
theorem sudokuMaxInnerDist_ge_of_even_even {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hea : Even a) (heb : Even b) : (a * b - a) / 2 ≤ sudokuMaxInnerDist a b := by
  obtain ⟨x, rfl⟩ := hea
  obtain ⟨y, rfl⟩ := heb
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  rcases Nat.eq_or_lt_of_le hx1 with rfl | hx2
  · have h2 := sudokuMaxInnerDist_two_even (by omega : 2 ≤ y + y) ⟨y, rfl⟩
    simp only [Nat.reduceAdd] at h2 ⊢
    omega
  · rcases Nat.eq_or_lt_of_le hy1 with rfl | hy2
    · rw [sudokuMaxInnerDist_comm]
      have h2 := sudokuMaxInnerDist_two_even (by omega : 2 ≤ x + x) ⟨x, rfl⟩
      simp only [Nat.reduceAdd] at h2 ⊢
      omega
    · have hmain := le_sudokuMaxInnerDist_of_exists
        ⟨evenEvenSquare x y (by omega) (by omega), isSudoku_evenEvenSquare (by omega) (by omega),
          le_innerDist_evenEvenSquare (by omega) (by omega)⟩
      rw [show x + x = 2 * x by omega, show y + y = 2 * y by omega,
        show 2 * x * (2 * y) = 4 * x * y by ring]
      exact hmain

end AlgorithmFourFive

/-! ### Example 4.6 and Figure 10 Concrete `(4, 4)`-Sudoku Witness -/

section Witness

/-- Example 4.6 / Figure 10: the `16 × 16` `(4, 4)`-Sudoku Latin square `evenEvenSquare 2 2`. -/
def fig10Square : LatinSquare (Fin 16) := evenEvenSquare 2 2 (by omega) (by omega)

/-- Definitional unfolding of `fig10Square`. -/
lemma fig10Square_def : fig10Square = evenEvenSquare 2 2 (by omega) (by omega) := rfl

private lemma fig10Square_apply (i j : Fin 16) : fig10Square i j = evenEvenEntry 2 2 i j := rfl

/-- `fig10Square` is a `(4, 4)`-Sudoku Latin square. -/
theorem isSudoku_fig10Square : IsSudoku 4 4 fig10Square :=
  isSudoku_evenEvenSquare (x := 2) (y := 2) (by omega) (by omega)

/-- `fig10Square` has inner distance `6`. -/
theorem fig10Square_innerDist_eq_six : innerDist fig10Square = 6 := by
  apply le_antisymm
  · have hle : innerDist fig10Square ≤ adjDist (fig10Square 0 0) (fig10Square 0 1) :=
      @innerDist_le_of_gridAdj 16 fig10Square (0, 0) (0, 1) (gridAdj_zero_zero_zero_one (by omega))
    have h01 : adjDist (fig10Square 0 0) (fig10Square 0 1) = 6 := by
      simp only [fig10Square_apply, evenEvenEntry_def,
        evenEvenRowOffset_def, evenEvenColOffset_def, evenEvenR_def]
      decide
    omega
  · exact le_innerDist_evenEvenSquare (x := 2) (y := 2) (by omega) (by omega)

/-- Verification of the top row (`1, 7, 13, 3, 9, 15, 5, 11, 2, 8, 14, 4, 10, 16, 6, 12`)
and first column steps (`+8, +9, +8, +6, +8, +7, +8`) of Example 4.6 / Figure 10. -/
theorem fig10Square_row_zero_and_col_zero :
    (∀ j : Fin 16, fig10Square 0 j =
      ![0, 6, 12, 2, 8, 14, 4, 10, 1, 7, 13, 3, 9, 15, 5, 11] j) ∧
      (∀ i : Fin 8, fig10Square ⟨i.val, by omega⟩ 0 =
        ![0, 8, 1, 9, 15, 7, 14, 6] i) := by
  constructor <;> intro k <;> fin_cases k <;>
    simp only [fig10Square_apply, evenEvenEntry_def, evenEvenRowOffset_def,
      evenEvenColOffset_def, evenEvenR_def] <;> decide

end Witness

end Papers.arxiv_2107_06437
