module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hester Graves, "The Minimal Euclidean
   Function on the Gaussian Integers", arXiv:2110.13112, https://arxiv.org/abs/2110.13112.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.EuclideanDomain.GaussianInt
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Exact TikZ Lattice Figure Verifications

This module formalizes exact finite lattice-set verifications for all five inline TikZ diagrams
in Section 2 of Hester Graves, *"The Minimal Euclidean Function on the Gaussian Integers"*
(`arXiv:2110.13112v1`), at the TikZ grid scaling $0.8 \leftrightarrow 1$:

- **Figure 1 (`fig:first_octagons`)**: `tikzS0`–`tikzS3` and equivalences with
  `GaussianInt.snowflakeSet 0`–`3`.
- **Figure 2 (`fig:B_2`)**: `tikzB2Light`, `tikzB2Black`, `tikzB2`, `tikzB3Black`, `tikzB3` and
  exact membership equivalences for $B_2 \setminus \{0\} = S_2 \cup 2 S_0$ and
  $B_3 \setminus \{0\} = S_3 \cup 2 S_1$.
- **Figure 3 (`fig:first_doilies`)**: `tikzD0`–`tikzD3` and equivalences with
  `GaussianInt.doilySet 0`–`3`.
- **Figure 4 (`fig:snow_and_doilies`)**: `tikzOneAddIMulD2` and the exact disjoint union
  $S_3 = D_3 \cup (1 + i) D_2$.
- **Figure 5 (`fig:B_doily_union`)**: `tikzTwoMulD1`, `tikzTwoOneAddIMulD0`, and the exact union
  $B_3 \setminus \{0\} = D_3 \cup (1 + i) D_2 \cup 2 D_1 \cup 2(1 + i) D_0$.

## Main declarations

- `Papers.arxiv_2110_13112.tikzS0`–`Papers.arxiv_2110_13112.tikzS3`,
  `Papers.arxiv_2110_13112.mem_tikzS0_iff_mem_snowflakeSet`–`mem_tikzS3_iff_mem_snowflakeSet`.
- `Papers.arxiv_2110_13112.tikzB2Light`, `Papers.arxiv_2110_13112.tikzB2Black`,
  `Papers.arxiv_2110_13112.tikzB2`, `Papers.arxiv_2110_13112.tikzB3Black`,
  `Papers.arxiv_2110_13112.tikzB3`, `mem_tikzB2_iff_mem_baseOnePlusISet`,
  `mem_tikzB3_iff_mem_baseOnePlusISet`.
- `Papers.arxiv_2110_13112.tikzD0`–`Papers.arxiv_2110_13112.tikzD3`,
  `Papers.arxiv_2110_13112.mem_tikzD0_iff_mem_doilySet`–`mem_tikzD3_iff_mem_doilySet`.
- `Papers.arxiv_2110_13112.tikzOneAddIMulD2`,
  `Papers.arxiv_2110_13112.tikzS3_eq_tikzD3_union_tikzOneAddIMulD2`,
  `Papers.arxiv_2110_13112.disjoint_tikzD3_tikzOneAddIMulD2`.
- `Papers.arxiv_2110_13112.tikzTwoMulD1`, `Papers.arxiv_2110_13112.tikzTwoOneAddIMulD0`,
  `Papers.arxiv_2110_13112.tikzB3_eq_doily_union`.

## Source correspondence

- `main.tex` (`arXiv:2110.13112v1`), Section 2:
  - `fig:first_octagons`: `tikzS0`–`tikzS3`.
  - `fig:B_2`: `tikzB2Light`, `tikzB2Black`, `tikzB2`, `tikzB3Black`, `tikzB3`.
  - `fig:first_doilies`: `tikzD0`–`tikzD3`.
  - `fig:snow_and_doilies`: `tikzOneAddIMulD2`, `tikzS3_eq_tikzD3_union_tikzOneAddIMulD2`,
    `disjoint_tikzD3_tikzOneAddIMulD2`.
  - `fig:B_doily_union`: `tikzTwoMulD1`, `tikzTwoOneAddIMulD0`, `tikzB3_eq_doily_union`.

## Formalization Notes

- Figure 5 (`main.tex` lines 941, 1041) labels $B_3 \setminus \{0\}$ as $B_3$; `tikzB3` models the
  plotted nonzero lattice set $B_3 \setminus \{0\}$ (`mem_tikzB3_iff_mem_baseOnePlusISet`,
  `tikzB3_eq_doily_union`).
-/

@[expose] public section

namespace Papers.arxiv_2110_13112

open GaussianInt EuclideanDomain Zsqrtd

/-! ### Private lattice helpers -/

private lemma one_add_i_sq_eq_two_i : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 1⟩ * 2 := by decide

private lemma not_two_dvd_int_gcd_iff (x y : ℤ) :
    ¬ (2 ∣ Int.gcd x y) ↔ x % 2 ≠ 0 ∨ y % 2 ≠ 0 := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff]
  have hx : 2 ∣ x.natAbs ↔ x % 2 = 0 := by
    rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero]
    norm_num
  have hy : 2 ∣ y.natAbs ↔ y % 2 = 0 := by
    rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero]
    norm_num
  rw [hx, hy, not_and_or]

private lemma mem_image_col_finset (x : ℤ) (s : Finset ℤ) (z : GaussianInt) :
    z ∈ s.image (fun y ↦ (⟨x, y⟩ : GaussianInt)) ↔ z.re = x ∧ z.im ∈ s := by
  simp only [Finset.mem_image, Zsqrtd.ext_iff]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨z.im, hy, hx.symm, rfl⟩

private lemma mem_image_col_two_mul_Icc (x a b : ℤ) (z : GaussianInt) :
    z ∈ (Finset.Icc a b).image (fun y ↦ (⟨x, 2 * y⟩ : GaussianInt)) ↔
      z.re = x ∧ z.im % 2 = 0 ∧ 2 * a ≤ z.im ∧ z.im ≤ 2 * b := by
  simp only [Finset.mem_image, Finset.mem_Icc, Zsqrtd.ext_iff]
  constructor
  · rintro ⟨y, ⟨ha, hb⟩, hre, him⟩
    exact ⟨hre.symm, by omega, by omega, by omega⟩
  · rintro ⟨hx, hmod, ha, hb⟩
    exact ⟨z.im / 2, ⟨by omega, by omega⟩, hx.symm, by omega⟩

/-! ### Figure 1 (`fig:first_octagons`): $S_0, S_1, S_2, S_3$ -/

/-- Exact TikZ lattice coordinates for $S_0$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzS0 : Finset GaussianInt :=
  {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}

/-- Exact TikZ lattice coordinates for $S_1$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzS1 : Finset GaussianInt :=
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨1, y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨-1, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨0, y⟩)

/-- Exact TikZ lattice coordinates for $S_2$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzS2 : Finset GaussianInt :=
  {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩,
   ⟨0, 3⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨2, 1⟩, ⟨2, 3⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨4, 1⟩, ⟨3, 0⟩,
   ⟨0, -3⟩, ⟨1, -2⟩, ⟨1, -3⟩, ⟨1, -4⟩, ⟨2, -1⟩, ⟨2, -3⟩, ⟨3, -1⟩, ⟨3, -2⟩, ⟨4, -1⟩,
   ⟨0, 3⟩, ⟨-1, 2⟩, ⟨-1, 3⟩, ⟨-1, 4⟩, ⟨-2, 1⟩, ⟨-2, 3⟩, ⟨-3, 1⟩, ⟨-3, 2⟩, ⟨-4, 1⟩, ⟨-3, 0⟩,
   ⟨-1, -2⟩, ⟨-1, -3⟩, ⟨-1, -4⟩, ⟨-2, -1⟩, ⟨-2, -3⟩, ⟨-3, -1⟩, ⟨-3, -2⟩, ⟨-4, -1⟩, ⟨0, -1⟩}

/-- Exact TikZ lattice coordinates for $S_3$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzS3 : Finset GaussianInt :=
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨0, y⟩) ∪
  (Finset.Icc (-6 : ℤ) 6).image (fun y ↦ ⟨1, y⟩) ∪
  (Finset.Icc (-6 : ℤ) 6).image (fun y ↦ ⟨-1, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  (Finset.Icc (-6 : ℤ) 6).image (fun y ↦ ⟨3, y⟩) ∪
  (Finset.Icc (-6 : ℤ) 6).image (fun y ↦ ⟨-3, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨4, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨-4, y⟩) ∪
  (Finset.Icc (-4 : ℤ) 4).image (fun y ↦ ⟨5, y⟩) ∪
  (Finset.Icc (-4 : ℤ) 4).image (fun y ↦ ⟨-5, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨-6, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨6, y⟩)

/-- Exact correspondence between the TikZ node set `tikzS0` and `GaussianInt.snowflakeSet 0`. -/
theorem mem_tikzS0_iff_mem_snowflakeSet (z : GaussianInt) :
    z ∈ tikzS0 ↔ z ∈ snowflakeSet 0 := by
  rw [snowflakeSet_zero_eq]
  simp [tikzS0, Zsqrtd.ext_iff]

private lemma snowflakeSet_one_coords {z : GaussianInt} (hz : z ∈ snowflakeSet 1) :
    (z.re = 1 ∧ -2 ≤ z.im ∧ z.im ≤ 2) ∨
    (z.re = -1 ∧ -2 ≤ z.im ∧ z.im ≤ 2) ∨
    (z.re = -2 ∧ (z.im = -1 ∨ z.im = 1)) ∨
    (z.re = 2 ∧ (z.im = -1 ∨ z.im = 1)) ∨
    (z.re = 0 ∧ (z.im = -1 ∨ z.im = 1)) := by
  rw [mem_snowflakeSet_def] at hz
  have hw2 : wSeq (1 + 1) = 6 := wSeq_two
  simp only [wSeq_one, hw2, Nat.cast_ofNat, Int.reduceSub, ne_eq, Zsqrtd.ext_iff, re_zero,
    im_zero, not_two_dvd_int_gcd_iff] at hz
  rcases hz with ⟨hne, hgcd, hre, him, hsum⟩
  have hre1 : -2 ≤ z.re := (abs_le.mp hre).1
  have hre2 : z.re ≤ 2 := (abs_le.mp hre).2
  simp only [abs_eq_max_neg] at hre him hsum
  interval_cases z.re <;> omega

/-- Exact correspondence between the TikZ node set `tikzS1` and `GaussianInt.snowflakeSet 1`. -/
theorem mem_tikzS1_iff_mem_snowflakeSet (z : GaussianInt) :
    z ∈ tikzS1 ↔ z ∈ snowflakeSet 1 := by
  constructor
  · intro hz
    have hw2 : wSeq (1 + 1) = 6 := wSeq_two
    rw [mem_snowflakeSet_def]
    simp only [tikzS1, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, wSeq_one, hw2, Nat.cast_ofNat, Int.reduceSub,
      ne_eq, Zsqrtd.ext_iff, re_zero, im_zero, not_two_dvd_int_gcd_iff, abs_eq_max_neg]
      at hz ⊢
    rcases hz with ((((⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) <;>
      omega
  · intro hz
    have hc := snowflakeSet_one_coords hz
    simp only [tikzS1, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hc with ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;>
      simp [*]

private lemma snowflakeSet_two_coords {z : GaussianInt} (hz : z ∈ snowflakeSet 2) :
    (z.re = 0 ∧ (z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3)) ∨
    (z.re = 1 ∧ -4 ≤ z.im ∧ z.im ≤ 4) ∨
    (z.re = -1 ∧ -4 ≤ z.im ∧ z.im ≤ 4) ∨
    (z.re = 2 ∧ (z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3)) ∨
    (z.re = -2 ∧ (z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3)) ∨
    (z.re = 3 ∧ -2 ≤ z.im ∧ z.im ≤ 2) ∨
    (z.re = -3 ∧ -2 ≤ z.im ∧ z.im ≤ 2) ∨
    (z.re = 4 ∧ (z.im = -1 ∨ z.im = 1)) ∨
    (z.re = -4 ∧ (z.im = -1 ∨ z.im = 1)) := by
  rw [mem_snowflakeSet_def] at hz
  have hw2 : wSeq 2 = 6 := wSeq_two
  have hw3 : wSeq (2 + 1) = 8 := wSeq_three
  simp only [hw2, hw3, Nat.cast_ofNat, Int.reduceSub, ne_eq, Zsqrtd.ext_iff, re_zero, im_zero,
    not_two_dvd_int_gcd_iff] at hz
  rcases hz with ⟨hne, hgcd, hre, him, hsum⟩
  have hre1 : -4 ≤ z.re := (abs_le.mp hre).1
  have hre2 : z.re ≤ 4 := (abs_le.mp hre).2
  have him1 : -4 ≤ z.im := (abs_le.mp him).1
  have him2 : z.im ≤ 4 := (abs_le.mp him).2
  rcases z with ⟨x, y⟩
  dsimp only at hne hgcd hre1 hre2 him1 him2 hsum ⊢
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_eq_max_neg] at hsum
    interval_cases x <;> norm_num at hne hgcd hsum ⊢ <;> omega
  · rw [abs_of_nonpos hy0, abs_eq_max_neg] at hsum
    interval_cases x <;> norm_num at hne hgcd hsum ⊢ <;> omega

/-- Exact correspondence between the TikZ node set `tikzS2` and `GaussianInt.snowflakeSet 2`. -/
theorem mem_tikzS2_iff_mem_snowflakeSet (z : GaussianInt) :
    z ∈ tikzS2 ↔ z ∈ snowflakeSet 2 := by
  constructor
  · intro hz
    have hfin : ∀ w ∈ tikzS2, ¬ (w.re = 0 ∧ w.im = 0) ∧
        (w.re % 2 ≠ 0 ∨ w.im % 2 ≠ 0) ∧ |w.re| ≤ 4 ∧ |w.im| ≤ 4 ∧ |w.re| + |w.im| ≤ 5 := by
      decide
    have hw2 : wSeq 2 = 6 := wSeq_two
    have hw3 : wSeq (2 + 1) = 8 := wSeq_three
    rw [mem_snowflakeSet_def]
    simp only [hw2, hw3, Nat.cast_ofNat, Int.reduceSub, ne_eq, Zsqrtd.ext_iff, re_zero,
      im_zero, not_two_dvd_int_gcd_iff]
    exact hfin z hz
  · intro hz
    have hc := snowflakeSet_two_coords hz
    rcases z with ⟨x, y⟩
    dsimp only at hc
    rcases hc with ⟨rfl, hy⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ |
        ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    · rcases hy with rfl | rfl | rfl | rfl <;> decide
    · interval_cases y <;> decide
    · interval_cases y <;> decide
    · rcases hy with rfl | rfl | rfl | rfl <;> decide
    · rcases hy with rfl | rfl | rfl | rfl <;> decide
    · interval_cases y <;> decide
    · interval_cases y <;> decide
    · rcases hy with rfl | rfl <;> decide
    · rcases hy with rfl | rfl <;> decide

private lemma snowflakeSet_three_coords {z : GaussianInt} (hz : z ∈ snowflakeSet 3) :
    (z.re = 0 ∧ (z.im = -5 ∨ z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3 ∨ z.im = 5)) ∨
    (z.re = 1 ∧ -6 ≤ z.im ∧ z.im ≤ 6) ∨
    (z.re = -1 ∧ -6 ≤ z.im ∧ z.im ≤ 6) ∨
    (z.re = 2 ∧ (z.im = -5 ∨ z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3 ∨ z.im = 5)) ∨
    (z.re = -2 ∧ (z.im = -5 ∨ z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3 ∨ z.im = 5)) ∨
    (z.re = 3 ∧ -6 ≤ z.im ∧ z.im ≤ 6) ∨
    (z.re = -3 ∧ -6 ≤ z.im ∧ z.im ≤ 6) ∨
    (z.re = 4 ∧ (z.im = -5 ∨ z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3 ∨ z.im = 5)) ∨
    (z.re = -4 ∧ (z.im = -5 ∨ z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3 ∨ z.im = 5)) ∨
    (z.re = 5 ∧ -4 ≤ z.im ∧ z.im ≤ 4) ∨
    (z.re = -5 ∧ -4 ≤ z.im ∧ z.im ≤ 4) ∨
    (z.re = -6 ∧ (z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3)) ∨
    (z.re = 6 ∧ (z.im = -3 ∨ z.im = -1 ∨ z.im = 1 ∨ z.im = 3)) := by
  rw [mem_snowflakeSet_def] at hz
  have hw3 : wSeq 3 = 8 := wSeq_three
  have hw4 : wSeq 4 = 12 := by decide
  simp only [hw3, hw4, Nat.cast_ofNat, Int.reduceSub, ne_eq, Zsqrtd.ext_iff, re_zero, im_zero,
    not_two_dvd_int_gcd_iff] at hz
  rcases hz with ⟨hne, hgcd, hre, him, hsum⟩
  have hre1 : -6 ≤ z.re := (abs_le.mp hre).1
  have hre2 : z.re ≤ 6 := (abs_le.mp hre).2
  have him1 : -6 ≤ z.im := (abs_le.mp him).1
  have him2 : z.im ≤ 6 := (abs_le.mp him).2
  rcases z with ⟨x, y⟩
  dsimp only at hne hgcd hre1 hre2 him1 him2 hsum ⊢
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_eq_max_neg] at hsum
    interval_cases x <;> norm_num at hne hgcd hsum ⊢ <;> omega
  · rw [abs_of_nonpos hy0, abs_eq_max_neg] at hsum
    interval_cases x <;> norm_num at hne hgcd hsum ⊢ <;> omega

/-- Exact correspondence between the TikZ node set `tikzS3` and `GaussianInt.snowflakeSet 3`. -/
theorem mem_tikzS3_iff_mem_snowflakeSet (z : GaussianInt) :
    z ∈ tikzS3 ↔ z ∈ snowflakeSet 3 := by
  constructor
  · intro hz
    have hw3 : wSeq 3 = 8 := wSeq_three
    have hw4 : wSeq 4 = 12 := by decide
    rw [mem_snowflakeSet_def]
    simp only [tikzS3, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, hw3, hw4, Nat.cast_ofNat, Int.reduceSub, ne_eq,
      Zsqrtd.ext_iff, re_zero, im_zero, not_two_dvd_int_gcd_iff, abs_eq_max_neg] at hz ⊢
    rcases hz with ((((((((((((⟨hr, hi⟩ | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) |
        ⟨hr, hi⟩) | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, h1, h2⟩) |
        ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) <;> omega
  · intro hz
    have hc := snowflakeSet_three_coords hz
    simp only [tikzS3, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hc with ⟨hr, hi⟩ | ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ |
        ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, h1, h2⟩ |
        ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;> simp [*]

/-! ### Figure 2 (`fig:B_2`): $B_2 \setminus \{0\} = S_2 \cup 2 S_0$ and
$B_3 \setminus \{0\} = S_3 \cup 2 S_1$ -/

/-- Exact TikZ light-gray lattice coordinates for $S_2$ in Figure 2. -/
def tikzB2Light : Finset GaussianInt :=
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨0, y⟩) ∪
  (Finset.Icc (-4 : ℤ) 4).image (fun y ↦ ⟨1, y⟩) ∪
  (Finset.Icc (-4 : ℤ) 4).image (fun y ↦ ⟨-1, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨3, y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨-3, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨4, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨-4, y⟩)

/-- Exact TikZ black lattice coordinates for $2 S_0$ in Figure 2. -/
def tikzB2Black : Finset GaussianInt :=
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨0, y⟩) ∪ {⟨-2, 0⟩, ⟨2, 0⟩}

/-- Exact TikZ lattice coordinates for $B_2 \setminus \{0\}$ in Figure 2. -/
def tikzB2 : Finset GaussianInt := tikzB2Light ∪ tikzB2Black

/-- Exact TikZ black lattice coordinates for $2 S_1$ in Figure 2. -/
def tikzB3Black : Finset GaussianInt :=
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨2, 2 * y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨-2, 2 * y⟩) ∪
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨4, y⟩) ∪
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨-4, y⟩) ∪
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨0, y⟩)

/-- Exact TikZ lattice coordinates for $B_3 \setminus \{0\}$ in Figure 2 (whose light-gray
nodes repeat `tikzS3` verbatim). -/
def tikzB3 : Finset GaussianInt := tikzS3 ∪ tikzB3Black

/-- The light-gray TikZ nodes of $B_2 \setminus \{0\}$ match `tikzS2` and hence `snowflakeSet 2`. -/
theorem tikzB2Light_eq_tikzS2 : tikzB2Light = tikzS2 := by
  ext z
  rw [mem_tikzS2_iff_mem_snowflakeSet]
  constructor
  · intro hz
    have hw2 : wSeq 2 = 6 := wSeq_two
    have hw3 : wSeq (2 + 1) = 8 := wSeq_three
    rw [mem_snowflakeSet_def]
    simp only [tikzB2Light, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, hw2, hw3, Nat.cast_ofNat, Int.reduceSub, ne_eq,
      Zsqrtd.ext_iff, re_zero, im_zero, not_two_dvd_int_gcd_iff, abs_eq_max_neg] at hz ⊢
    rcases hz with ((((((((⟨hr, hi⟩ | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) |
        ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) <;> omega
  · intro hz
    have hc := snowflakeSet_two_coords hz
    simp only [tikzB2Light, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hc with ⟨hr, hi⟩ | ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ |
        ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;> simp [*]

/-- The black TikZ nodes `tikzB2Black` match $2 S_0$. -/
theorem mem_tikzB2Black_iff (z : GaussianInt) :
    z ∈ tikzB2Black ↔ ∃ s ∈ snowflakeSet 0, (2 : GaussianInt) * s = z := by
  constructor
  · intro hz
    simp only [tikzB2Black, Finset.mem_union, mem_image_col_finset, Finset.mem_insert,
      Finset.mem_singleton, Zsqrtd.ext_iff] at hz
    rcases hz with ⟨hr, hi | hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · exact ⟨⟨0, -1⟩, by simp [snowflakeSet_zero_eq], by ext <;> simp [hr, hi]⟩
    · exact ⟨⟨0, 1⟩, by simp [snowflakeSet_zero_eq], by ext <;> simp [hr, hi]⟩
    · exact ⟨-1, by simp [snowflakeSet_zero_eq], by ext <;> simp [hr, hi]⟩
    · exact ⟨1, by simp [snowflakeSet_zero_eq], by ext <;> simp [hr, hi]⟩
  · rintro ⟨s, hs, rfl⟩
    rw [snowflakeSet_zero_eq] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide

/-- Exact correspondence between `tikzB2` and `baseOnePlusISet 2 \ {0}`. -/
theorem mem_tikzB2_iff_mem_baseOnePlusISet (z : GaussianInt) :
    z ∈ tikzB2 ↔ z ∈ baseOnePlusISet 2 \ {0} := by
  rw [baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet 2]
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, exists_prop]
  rw [tikzB2, Finset.mem_union, tikzB2Light_eq_tikzS2, mem_tikzS2_iff_mem_snowflakeSet,
    mem_tikzB2Black_iff]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact ⟨0, by omega, z, by simpa using h, by simp⟩
    · exact ⟨1, by omega, s, by simpa using hs, by simp⟩
  · rintro ⟨j, hj, s, hs, rfl⟩
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · left; simpa using hs
    · right; exact ⟨s, by simpa using hs, by simp⟩

/-- The black TikZ nodes `tikzB3Black` match $2 S_1$. -/
theorem mem_tikzB3Black_iff (z : GaussianInt) :
    z ∈ tikzB3Black ↔ ∃ s ∈ snowflakeSet 1, (2 : GaussianInt) * s = z := by
  simp only [tikzB3Black, ← mem_tikzS1_iff_mem_snowflakeSet, tikzS1, Finset.mem_union,
    mem_image_col_finset, Finset.mem_Icc, mem_image_col_two_mul_Icc, Finset.mem_insert,
    Finset.mem_singleton, Zsqrtd.ext_iff, re_mul, im_mul, re_ofNat, im_ofNat, zero_mul, add_zero]
  constructor
  · rintro ((((⟨hr, hm, ha, hb⟩ | ⟨hr, hm, ha, hb⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩)
    · exact ⟨⟨1, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨-1, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨2, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨-2, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨0, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨s, hs, hr, hi⟩
    rcases hs with ((((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> omega

/-- Exact correspondence between `tikzB3` and `baseOnePlusISet 3 \ {0}`. -/
theorem mem_tikzB3_iff_mem_baseOnePlusISet (z : GaussianInt) :
    z ∈ tikzB3 ↔ z ∈ baseOnePlusISet 3 \ {0} := by
  rw [baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet 3]
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, exists_prop]
  rw [tikzB3, Finset.mem_union, mem_tikzS3_iff_mem_snowflakeSet, mem_tikzB3Black_iff]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact ⟨0, by omega, z, by simpa using h, by simp⟩
    · exact ⟨1, by omega, s, by simpa using hs, by simp⟩
  · rintro ⟨j, hj, s, hs, rfl⟩
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · left; simpa using hs
    · right; exact ⟨s, by simpa using hs, by simp⟩

/-! ### Figure 3 (`fig:first_doilies`): $D_0, D_1, D_2, D_3$ -/

/-- Exact TikZ lattice coordinates for $D_0$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzD0 : Finset GaussianInt :=
  {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}

/-- Exact TikZ lattice coordinates for $D_1$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzD1 : Finset GaussianInt :=
  ({-2, 0, 2} : Finset ℤ).image (fun y ↦ ⟨1, y⟩) ∪
  ({-2, 0, 2} : Finset ℤ).image (fun y ↦ ⟨-1, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-1, 1} : Finset ℤ).image (fun y ↦ ⟨0, y⟩)

/-- Exact TikZ lattice coordinates for $D_2$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzD2 : Finset GaussianInt :=
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨0, y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨1, 2 * y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨-1, 2 * y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  (Finset.Icc (-1 : ℤ) 1).image (fun y ↦ ⟨3, 2 * y⟩) ∪
  (Finset.Icc (-1 : ℤ) 1).image (fun y ↦ ⟨-3, 2 * y⟩) ∪
  {⟨4, 1⟩, ⟨-4, 1⟩, ⟨4, -1⟩, ⟨-4, -1⟩}

/-- Exact TikZ lattice coordinates for $D_3$ (grid unit $0.8 \leftrightarrow 1$). -/
def tikzD3 : Finset GaussianInt :=
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨0, y⟩) ∪
  (Finset.Icc (-3 : ℤ) 3).image (fun y ↦ ⟨1, 2 * y⟩) ∪
  (Finset.Icc (-3 : ℤ) 3).image (fun y ↦ ⟨-1, 2 * y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  (Finset.Icc (-3 : ℤ) 3).image (fun y ↦ ⟨3, 2 * y⟩) ∪
  (Finset.Icc (-3 : ℤ) 3).image (fun y ↦ ⟨-3, 2 * y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨4, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨-4, y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨5, 2 * y⟩) ∪
  (Finset.Icc (-2 : ℤ) 2).image (fun y ↦ ⟨-5, 2 * y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨-6, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨6, y⟩)

/-- Exact correspondence between the TikZ node set `tikzD0` and `GaussianInt.doilySet 0`. -/
theorem mem_tikzD0_iff_mem_doilySet (z : GaussianInt) :
    z ∈ tikzD0 ↔ z ∈ doilySet 0 := by
  rw [doilySet_zero_eq]
  simp [tikzD0, Zsqrtd.ext_iff]

/-- Exact correspondence between the TikZ node set `tikzD1` and `GaussianInt.doilySet 1`. -/
theorem mem_tikzD1_iff_mem_doilySet (z : GaussianInt) :
    z ∈ tikzD1 ↔ z ∈ doilySet 1 := by
  rw [mem_doilySet_iff_mem_snowflakeSet, ← mem_tikzS1_iff_mem_snowflakeSet,
    one_add_i_dvd_iff_even_add, even_iff_two_dvd, Int.dvd_iff_emod_eq_zero]
  simp only [tikzD1, tikzS1, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((((⟨hr, hi⟩ | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) <;>
      · refine ⟨?_, by omega⟩
        simp [hr]; omega
  · rintro ⟨((((⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩), hmod⟩ <;>
      · simp [hr]; omega

/-- Exact correspondence between the TikZ node set `tikzD2` and `GaussianInt.doilySet 2`. -/
theorem mem_tikzD2_iff_mem_doilySet (z : GaussianInt) :
    z ∈ tikzD2 ↔ z ∈ doilySet 2 := by
  rw [mem_doilySet_iff_mem_snowflakeSet, one_add_i_dvd_iff_even_add, even_iff_two_dvd,
    Int.dvd_iff_emod_eq_zero]
  constructor
  · intro hz
    have hsub : z ∈ tikzB2Light := by
      simp only [tikzD2, tikzB2Light, Finset.mem_union, mem_image_col_finset,
        mem_image_col_two_mul_Icc, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
        Zsqrtd.ext_iff] at hz ⊢
      rcases hz with (((((((⟨hr, hi⟩ | ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hi⟩) |
          ⟨hr, hi⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | (⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ |
          ⟨hr, hi⟩)) <;>
        · simp [hr]; omega
    have hs : z ∈ snowflakeSet 2 := by
      rwa [← mem_tikzS2_iff_mem_snowflakeSet, ← tikzB2Light_eq_tikzS2]
    refine ⟨hs, ?_⟩
    simp only [tikzD2, Finset.mem_union, mem_image_col_finset, mem_image_col_two_mul_Icc,
      Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff] at hz
    rcases hz with (((((((⟨hr, hi⟩ | ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hi⟩) |
        ⟨hr, hi⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | (⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ |
        ⟨hr, hi⟩)) <;> omega
  · rintro ⟨hs, hmod⟩
    have hc := snowflakeSet_two_coords hs
    simp only [tikzD2, Finset.mem_union, mem_image_col_finset, mem_image_col_two_mul_Icc,
      Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff]
    rcases hc with ⟨hr, hi⟩ | ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ |
        ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;>
      · simp [hr]; omega

/-- Exact correspondence between the TikZ node set `tikzD3` and `GaussianInt.doilySet 3`. -/
theorem mem_tikzD3_iff_mem_doilySet (z : GaussianInt) :
    z ∈ tikzD3 ↔ z ∈ doilySet 3 := by
  rw [mem_doilySet_iff_mem_snowflakeSet, ← mem_tikzS3_iff_mem_snowflakeSet,
    one_add_i_dvd_iff_even_add, even_iff_two_dvd, Int.dvd_iff_emod_eq_zero]
  simp only [tikzD3, tikzS3, Finset.mem_union, mem_image_col_finset, mem_image_col_two_mul_Icc,
    Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((((((((((((⟨hr, hi⟩ | ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hi⟩) |
        ⟨hr, hi⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) |
        ⟨hr, hm, ha, hb⟩) | ⟨hr, hm, ha, hb⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) <;>
      · refine ⟨?_, by omega⟩
        simp [hr]; omega
  · rintro ⟨((((((((((((⟨hr, hi⟩ | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) |
        ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) |
        ⟨hr, hi⟩) | ⟨hr, hi⟩), hmod⟩ <;>
      · simp [hr]; omega

/-! ### Figure 4 (`fig:snow_and_doilies`): $S_3 = D_3 \cup (1 + i) D_2$ -/

/-- Exact TikZ black lattice coordinates for $(1 + i) D_2$ in Figure 4 (whose light-gray nodes
repeat `tikzD3` verbatim). -/
def tikzOneAddIMulD2 : Finset GaussianInt :=
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨1, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨-1, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨3, y⟩) ∪
  ({-5, -3, -1, 1, 3, 5} : Finset ℤ).image (fun y ↦ ⟨-3, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨5, y⟩) ∪
  ({-3, -1, 1, 3} : Finset ℤ).image (fun y ↦ ⟨-5, y⟩)

/-- Exact correspondence between `tikzOneAddIMulD2` and $(1 + i) D_2$. -/
theorem mem_tikzOneAddIMulD2_iff (z : GaussianInt) :
    z ∈ tikzOneAddIMulD2 ↔ ∃ d ∈ doilySet 2, (⟨1, 1⟩ : GaussianInt) * d = z := by
  have hmem_iff : z ∈ tikzOneAddIMulD2 ↔
      z ∈ snowflakeSet 3 ∧ (⟨1, 1⟩ : GaussianInt) ∣ z := by
    rw [← mem_tikzS3_iff_mem_snowflakeSet, one_add_i_dvd_iff_even_add, even_iff_two_dvd,
      Int.dvd_iff_emod_eq_zero]
    simp only [tikzOneAddIMulD2, tikzS3, Finset.mem_union, mem_image_col_finset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((((⟨hr, hi⟩ | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) <;>
        · refine ⟨?_, by omega⟩
          simp [hr]; omega
    · rintro ⟨((((((((((((⟨hr, hi⟩ | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) |
          ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, h1, h2⟩) | ⟨hr, h1, h2⟩) |
          ⟨hr, hi⟩) | ⟨hr, hi⟩), hmod⟩ <;>
        · simp [hr]; omega
  rw [hmem_iff, snowflakeSet_eq_doilySet_union (by omega : 1 ≤ 3)]
  constructor
  · rintro ⟨hD | ⟨d, hd, rfl⟩, hdvd⟩
    · exact absurd hdvd ((mem_doilySet_iff 3 z).mp hD).1
    · exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨Or.inr ⟨d, hd, rfl⟩, dvd_mul_right _ _⟩

/-- The TikZ set `tikzOneAddIMulD2` equals the image `(1 + i) • tikzD2`. -/
theorem tikzOneAddIMulD2_eq_image :
    tikzOneAddIMulD2 = tikzD2.image (fun d ↦ (⟨1, 1⟩ : GaussianInt) * d) := by
  ext z
  simp only [Finset.mem_image, mem_tikzOneAddIMulD2_iff, mem_tikzD2_iff_mem_doilySet]

/-- Exact TikZ verification of $S_3 = D_3 \cup (1 + i) D_2$ (`fig:snow_and_doilies`). -/
theorem tikzS3_eq_tikzD3_union_tikzOneAddIMulD2 :
    tikzS3 = tikzD3 ∪ tikzOneAddIMulD2 := by
  ext z
  simp only [Finset.mem_union, mem_tikzS3_iff_mem_snowflakeSet, mem_tikzD3_iff_mem_doilySet,
    mem_tikzOneAddIMulD2_iff]
  exact Set.ext_iff.mp (snowflakeSet_eq_doilySet_union (by omega : 1 ≤ 3)) z

/-- Disjointness of the two TikZ components $D_3$ and $(1 + i) D_2$ in Figure 4. -/
theorem disjoint_tikzD3_tikzOneAddIMulD2 : Disjoint tikzD3 tikzOneAddIMulD2 := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_tikzD3_iff_mem_doilySet] at hz1
  rw [mem_tikzOneAddIMulD2_iff] at hz2
  rcases hz2 with ⟨d, _, rfl⟩
  exact ((mem_doilySet_iff 3 _).mp hz1).1 (dvd_mul_right _ _)

/-! ### Figure 5 (`fig:B_doily_union`): $B_3 \setminus \{0\} =
D_3 \cup (1 + i) D_2 \cup 2 D_1 \cup 2(1 + i) D_0$ -/

/-- Exact TikZ hatched-gray lattice coordinates for $2 D_1 = (1 + i)^2 D_1$ in Figure 5. -/
def tikzTwoMulD1 : Finset GaussianInt :=
  ({-4, 0, 4} : Finset ℤ).image (fun y ↦ ⟨2, y⟩) ∪
  ({-4, 0, 4} : Finset ℤ).image (fun y ↦ ⟨-2, y⟩) ∪
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨-4, y⟩) ∪
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨4, y⟩) ∪
  ({-2, 2} : Finset ℤ).image (fun y ↦ ⟨0, y⟩)

/-- Exact TikZ black lattice coordinates for $2(1 + i) D_0 = (1 + i)^3 D_0$ in Figure 5. -/
def tikzTwoOneAddIMulD0 : Finset GaussianInt :=
  {⟨2, 2⟩, ⟨2, -2⟩, ⟨-2, 2⟩, ⟨-2, -2⟩}

/-- Exact correspondence between `tikzTwoMulD1` and $2 D_1$. -/
theorem mem_tikzTwoMulD1_iff (z : GaussianInt) :
    z ∈ tikzTwoMulD1 ↔ ∃ d ∈ doilySet 1, (2 : GaussianInt) * d = z := by
  simp only [tikzTwoMulD1, ← mem_tikzD1_iff_mem_doilySet, tikzD1, Finset.mem_union,
    mem_image_col_finset, Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff, re_mul,
    im_mul, re_ofNat, im_ofNat, zero_mul, add_zero]
  constructor
  · rintro ((((⟨hr, hi⟩ | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩) | ⟨hr, hi⟩)
    · exact ⟨⟨1, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨-1, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨-2, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨2, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
    · exact ⟨⟨0, z.im / 2⟩, by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨d, hd, hr, hi⟩
    rcases hd with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> omega

/-- Exact correspondence between `tikzTwoMulD1` and $(1 + i)^2 D_1$. -/
theorem mem_tikzTwoMulD1_iff_sq (z : GaussianInt) :
    z ∈ tikzTwoMulD1 ↔ ∃ d ∈ doilySet 1, (⟨1, 1⟩ : GaussianInt) ^ 2 * d = z := by
  rw [mem_tikzTwoMulD1_iff]
  have hi : IsUnit (⟨0, 1⟩ : GaussianInt) := isUnit_iff_eq.mpr (by decide)
  have hi' : IsUnit (⟨0, -1⟩ : GaussianInt) := isUnit_iff_eq.mpr (by decide)
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨0, -1⟩ * d, (unit_mul_mem_doilySet_iff hi' 1 d).mpr hd, ?_⟩
    rw [one_add_i_sq_eq_two_i]
    calc (⟨0, 1⟩ : GaussianInt) * 2 * (⟨0, -1⟩ * d)
        = (⟨0, 1⟩ * ⟨0, -1⟩) * (2 * d) := by ring
      _ = 2 * d := by rw [show (⟨0, 1⟩ : GaussianInt) * ⟨0, -1⟩ = 1 by decide, one_mul]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨0, 1⟩ * d, (unit_mul_mem_doilySet_iff hi 1 d).mpr hd, ?_⟩
    rw [one_add_i_sq_eq_two_i]; ring

/-- The TikZ set `tikzTwoMulD1` equals the image `2 • tikzD1`. -/
theorem tikzTwoMulD1_eq_image :
    tikzTwoMulD1 = tikzD1.image (fun d ↦ (2 : GaussianInt) * d) := by
  ext z
  simp only [Finset.mem_image, mem_tikzTwoMulD1_iff, mem_tikzD1_iff_mem_doilySet]

/-- Exact correspondence between `tikzTwoOneAddIMulD0` and $2(1 + i) D_0$. -/
theorem mem_tikzTwoOneAddIMulD0_iff (z : GaussianInt) :
    z ∈ tikzTwoOneAddIMulD0 ↔ ∃ d ∈ doilySet 0, (2 : GaussianInt) * ⟨1, 1⟩ * d = z := by
  simp only [tikzTwoOneAddIMulD0, doilySet_zero_eq, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨⟨0, -1⟩, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
    · exact ⟨⟨0, 1⟩, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by decide⟩
  · rintro ⟨d, rfl | rfl | rfl | rfl, rfl⟩ <;> decide

/-- Exact correspondence between `tikzTwoOneAddIMulD0` and $(1 + i)^3 D_0$. -/
theorem mem_tikzTwoOneAddIMulD0_iff_cube (z : GaussianInt) :
    z ∈ tikzTwoOneAddIMulD0 ↔ ∃ d ∈ doilySet 0, (⟨1, 1⟩ : GaussianInt) ^ 3 * d = z := by
  rw [mem_tikzTwoOneAddIMulD0_iff]
  have hi : IsUnit (⟨0, 1⟩ : GaussianInt) := isUnit_iff_eq.mpr (by decide)
  have hi' : IsUnit (⟨0, -1⟩ : GaussianInt) := isUnit_iff_eq.mpr (by decide)
  have hcube : (⟨1, 1⟩ : GaussianInt) ^ 3 = ⟨0, 1⟩ * (2 * ⟨1, 1⟩) := by decide
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨0, -1⟩ * d, (unit_mul_mem_doilySet_iff hi' 0 d).mpr hd, ?_⟩
    rw [hcube]
    calc (⟨0, 1⟩ : GaussianInt) * (2 * ⟨1, 1⟩) * (⟨0, -1⟩ * d)
        = (⟨0, 1⟩ * ⟨0, -1⟩) * (2 * ⟨1, 1⟩ * d) := by ring
      _ = 2 * ⟨1, 1⟩ * d := by
          rw [show (⟨0, 1⟩ : GaussianInt) * ⟨0, -1⟩ = 1 by decide, one_mul]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨0, 1⟩ * d, (unit_mul_mem_doilySet_iff hi 0 d).mpr hd, ?_⟩
    rw [hcube]; ring

/-- The TikZ set `tikzTwoOneAddIMulD0` equals the image `(2 * (1 + i)) • tikzD0`. -/
theorem tikzTwoOneAddIMulD0_eq_image :
    tikzTwoOneAddIMulD0 = tikzD0.image (fun d ↦ (2 : GaussianInt) * ⟨1, 1⟩ * d) := by
  ext z
  simp only [Finset.mem_image, mem_tikzTwoOneAddIMulD0_iff, mem_tikzD0_iff_mem_doilySet]

/-- Exact TikZ verification of $B_3 \setminus \{0\} =
D_3 \cup (1 + i) D_2 \cup 2 D_1 \cup 2(1 + i) D_0$ (`fig:B_doily_union`). -/
theorem tikzB3_eq_doily_union :
    tikzB3 = tikzD3 ∪ tikzOneAddIMulD2 ∪ tikzTwoMulD1 ∪ tikzTwoOneAddIMulD0 := by
  ext z
  simp only [Finset.mem_union, mem_tikzB3_iff_mem_baseOnePlusISet, mem_tikzD3_iff_mem_doilySet,
    mem_tikzOneAddIMulD2_iff, mem_tikzTwoMulD1_iff_sq, mem_tikzTwoOneAddIMulD0_iff_cube]
  rw [baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet 3]
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨j, hj, d, hd, rfl⟩
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · left; left; left; simpa using hd
    · left; left; right; exact ⟨d, by simpa using hd, by simp⟩
    · left; right; exact ⟨d, by simpa using hd, rfl⟩
    · right; exact ⟨d, by simpa using hd, rfl⟩
  · rintro (((h | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
    · exact ⟨0, by omega, z, by simpa using h, by simp⟩
    · exact ⟨1, by omega, d, by simpa using hd, by simp⟩
    · exact ⟨2, by omega, d, by simpa using hd, rfl⟩
    · exact ⟨3, by omega, d, by simpa using hd, rfl⟩

end Papers.arxiv_2110_13112
