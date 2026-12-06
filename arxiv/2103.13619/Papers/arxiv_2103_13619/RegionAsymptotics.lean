module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2103_13619.BalancedCount
public import Papers.arxiv_2103_13619.CumulativeExpSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Balanced-Word Asymptotics for Boxes, Rectangles, and Finite Unions

This module establishes the main balanced-word asymptotic formula of Shigeki Akiyama's paper
(Theorem 2, part 1) and derives the asymptotic formula for axis-aligned rectangles and finite
unions of rectangles via convexity of parameter cells and line-slice bounds:

1. **Box-count asymptotic (Theorem 2, part 1)**:
   `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_sub_le`,
   `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_sub_le_rpow`, and
   `Papers.arxiv_2103_13619.balancedBoxCount_sub_isBigO`.
2. **Convexity of parameter cells and line-slice complexity bounds**:
   `Papers.arxiv_2103_13619.convex_balancedCell`,
   `Papers.arxiv_2103_13619.card_balancedWordsInRegion_vertical_le`, and
   `Papers.arxiv_2103_13619.card_balancedWordsInRegion_horizontal_le`.
3. **Rectangle and finite-union asymptotics**:
   `Papers.arxiv_2103_13619.exists_abs_card_balancedWordsInRegion_Ico_prod_Ico_sub_le`,
   `Papers.arxiv_2103_13619.card_balancedWordsInRegion_Ioc_prod_Ico_sub_isBigO`, and
   `Papers.arxiv_2103_13619.card_balancedWordsInRegion_biUnion_rect_sub_isBigO`.

General Jordan measurable regions (`IsJordanMeasurable` and
`card_balancedWordsInRegion_jordan_isLittleO`) live in `Papers.arxiv_2103_13619.JordanRegions`,
and counterexamples for Corollary 3 and the Section 5 spacing-sum bound live in
`Papers.arxiv_2103_13619.RegionErrata`.

## Main declarations

- `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_sub_le`
- `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_sub_le_rpow`
- `Papers.arxiv_2103_13619.balancedBoxCount_sub_isBigO`
- `Papers.arxiv_2103_13619.balancedWordsInRegion_mono`
- `Papers.arxiv_2103_13619.balancedWordsInRegion_union`
- `Papers.arxiv_2103_13619.convex_balancedCell`
- `Papers.arxiv_2103_13619.card_balancedWordsInRegion_vertical_le`
- `Papers.arxiv_2103_13619.card_balancedWordsInRegion_horizontal_le`
- `Papers.arxiv_2103_13619.exists_abs_card_balancedWordsInRegion_Ico_prod_Ico_sub_le`
- `Papers.arxiv_2103_13619.card_balancedWordsInRegion_Ioc_prod_Ico_sub_isBigO`
- `Papers.arxiv_2103_13619.card_balancedWordsInRegion_biUnion_rect_sub_isBigO`

## Source correspondence

- `BalancedWords4.tex`:
  - Section 1, Theorem 2 (`BalancedWords4.tex:106-121`, part 1):
    `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_sub_le`,
    `Papers.arxiv_2103_13619.exists_abs_balancedBoxCount_sub_le_rpow`,
    `Papers.arxiv_2103_13619.balancedBoxCount_sub_isBigO`.
  - Section 1, rectangle formula (lines 131–143):
    `Papers.arxiv_2103_13619.exists_abs_card_balancedWordsInRegion_Ico_prod_Ico_sub_le`,
    `Papers.arxiv_2103_13619.card_balancedWordsInRegion_Ioc_prod_Ico_sub_isBigO`.
  - Section 1, Corollary 3 (lines 144–153, finite union of rectangles):
    `Papers.arxiv_2103_13619.card_balancedWordsInRegion_biUnion_rect_sub_isBigO`.

## Formalization Notes

See `Papers/arxiv_2103_13619/RegionErrata.lean` and `README.md#formalization-notes` for the
counterexample showing that the $O(n^2 (\log n)^{15/2})$ remainder in Corollary 3 does not extend to
general compact Jordan measurable sets of area zero.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Theorem 2 Part 1 for Box Counts -/

section BoxCountAsymptotics

private lemma one_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
  linarith

private lemma one_le_eight_mul_log_cube {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ 8 * (Real.log (n : ℝ)) ^ 3 := by
  have h := one_le_two_mul_log hn
  calc (1 : ℝ) = 1 ^ 3 := by norm_num
    _ ≤ (2 * Real.log (n : ℝ)) ^ 3 := by gcongr
    _ = 8 * (Real.log (n : ℝ)) ^ 3 := by ring

private lemma log_cube_le_thirtyTwo_rpow {n : ℕ} (hn : 2 ≤ n) :
    (Real.log (n : ℝ)) ^ 3 ≤ 32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
  have hlog2 := one_le_two_mul_log hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hrpow_lb : (1 / 32 : ℝ) ≤ (Real.log (n : ℝ)) ^ (9 / 2 : ℝ) := by
    calc (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℝ) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (9 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (Real.log (n : ℝ)) ^ (9 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hpow_split :
      (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) =
        (Real.log (n : ℝ)) ^ 3 * (Real.log (n : ℝ)) ^ (9 / 2 : ℝ) := by
    rw [show (15 / 2 : ℝ) = ((3 : ℕ) : ℝ) + (9 / 2 : ℝ) by norm_num,
      Real.rpow_add hlog_pos, Real.rpow_natCast]
  rw [hpow_split]
  nlinarith [pow_nonneg hlog_pos.le 3]

private lemma balancedBoxCount_zero_right (n : ℕ) (t : ℝ) : balancedBoxCount n t 0 = 0 := by
  rw [balancedBoxCount_def]
  have hempty : balancedWordsInRegion n (Set.Ico (0 : ℝ) 0 ×ˢ Set.Icc (1 - t) 1) = ∅ := by
    ext w
    rw [mem_balancedWordsInRegion]
    simp
  rw [hempty, Finset.card_empty]

/-- **Theorem 2, part 1 (`BalancedWords4.tex:106-110`, sharpened to `(log n)^3`)**: uniform
quantitative asymptotic bound for `balancedBoxCount n t u`: there exists `C > 0` such that for all
`n ≥ 2` and `t, u ∈ [0, 1]`, `|B(n, t, u) - t u n^3 / π^2| ≤ C n^2 (log n)^3`. -/
theorem exists_abs_balancedBoxCount_sub_le :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(balancedBoxCount n t u : ℝ) - t * u * (n : ℝ) ^ 3 / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨C, hC, hsum⟩ := exists_abs_one_add_sum_coprimeFracSum_sub_le
  refine ⟨C + 8, by positivity, fun n hn t ht u hu ↦ ?_⟩
  have hlog8 := one_le_eight_mul_log_cube hn
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · rw [balancedBoxCount_zero_right]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero, abs_zero]
    positivity
  · have hu_ioc : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu_pos, hu.2⟩
    have h1 := abs_balancedBoxCount_sub_one_add_sum_le n ht hu_ioc
    have h2 := hsum n hn t ht u hu
    have hcast :
        ((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) =
          1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t u : ℝ) := by
      push_cast; rfl
    rw [hcast] at h2
    have htri := abs_sub_le ((balancedBoxCount n t u : ℝ))
      (1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t u : ℝ))
      (t * u * (n : ℝ) ^ 3 / Real.pi ^ 2)
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have hn_le_err : (n : ℝ) ≤ 8 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
      calc (n : ℝ) ≤ (n : ℝ) ^ 2 := hn_le_sq
        _ = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 2 * (8 * (Real.log (n : ℝ)) ^ 3) := by gcongr
        _ = 8 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
    linarith

/-- **Theorem 2, part 1 (`BalancedWords4.tex:106-110`)**: uniform quantitative asymptotic bound
for `balancedBoxCount n t u` with error `O(n^2 (log n)^{15/2})`. -/
theorem exists_abs_balancedBoxCount_sub_le_rpow :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(balancedBoxCount n t u : ℝ) - t * u * (n : ℝ) ^ 3 / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_balancedBoxCount_sub_le
  refine ⟨32 * C, by positivity, fun n hn t ht u hu ↦ ?_⟩
  have hlog3 := log_cube_le_thirtyTwo_rpow hn
  calc |(balancedBoxCount n t u : ℝ) - t * u * (n : ℝ) ^ 3 / Real.pi ^ 2|
      ≤ C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := hbd n hn t ht u hu
    _ ≤ C * (n : ℝ) ^ 2 * (32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by gcongr
    _ = (32 * C) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring

/-- **Theorem 2, part 1 (`BalancedWords4.tex:106-110`)**: asymptotic `BigO` formulation of the
box-count formula for any fixed `t, u ∈ [0, 1]`. -/
theorem balancedBoxCount_sub_isBigO :
    ∀ {t u : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
      (fun n : ℕ ↦ (balancedBoxCount n t u : ℝ) - t * u * (n : ℝ) ^ 3 / Real.pi ^ 2)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
  intro t u ht hu
  obtain ⟨C, _, hbd⟩ := exists_abs_balancedBoxCount_sub_le_rpow
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnn : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlog_nn _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn, ← mul_assoc]
  exact hbd n hn t ht u hu

end BoxCountAsymptotics

/-! ### Section 2: Convexity of Parameter Cells and Line-Slice Complexity Bounds -/

section ConvexCellsAndLineSlices

/-- Monotonicity of `balancedWordsInRegion n` under set inclusion. -/
theorem balancedWordsInRegion_mono {n : ℕ} {W₁ W₂ : Set (ℝ × ℝ)} (h : W₁ ⊆ W₂) :
    balancedWordsInRegion n W₁ ⊆ balancedWordsInRegion n W₂ := by
  intro w hw
  rw [mem_balancedWordsInRegion] at hw ⊢
  rcases hw with ⟨hbal, p, hp, hpw⟩
  exact ⟨hbal, p, h hp, hpw⟩

/-- Distributivity of `balancedWordsInRegion n` over binary set union. -/
theorem balancedWordsInRegion_union (n : ℕ) (W₁ W₂ : Set (ℝ × ℝ)) :
    balancedWordsInRegion n (W₁ ∪ W₂) =
      balancedWordsInRegion n W₁ ∪ balancedWordsInRegion n W₂ := by
  ext w
  simp only [Finset.mem_union, mem_balancedWordsInRegion, Set.mem_union]
  constructor
  · rintro ⟨hw, p, hp | hp, hpw⟩
    · exact Or.inl ⟨hw, p, hp, hpw⟩
    · exact Or.inr ⟨hw, p, hp, hpw⟩
  · rintro (⟨hw, p, hp, hpw⟩ | ⟨hw, p, hp, hpw⟩)
    · exact ⟨hw, p, Or.inl hp, hpw⟩
    · exact ⟨hw, p, Or.inr hp, hpw⟩

private lemma balancedWordsInRegion_biUnion {ι : Type*} (n : ℕ) (s : Finset ι)
    (F : ι → Set (ℝ × ℝ)) :
    balancedWordsInRegion n (⋃ i ∈ s, F i) = s.biUnion fun i ↦ balancedWordsInRegion n (F i) := by
  ext w
  simp only [Finset.mem_biUnion, mem_balancedWordsInRegion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hw, p, ⟨i, hi, hp⟩, hpw⟩
    exact ⟨i, hi, hw, p, hp, hpw⟩
  · rintro ⟨i, hi, hw, p, hp, hpw⟩
    exact ⟨hw, p, ⟨i, hi, hp⟩, hpw⟩

/-- Each parameter cell `{p ∈ [0, 1) × [0, 1] | lowerMechWord n p.2 p.1 = w}` is convex in `ℝ × ℝ`.
-/
theorem convex_balancedCell (n : ℕ) (w : List Bool) :
    Convex ℝ {p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 | lowerMechWord n p.2 p.1 = w} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨⟨hp1, hp2⟩, hpw⟩
  rcases hq with ⟨⟨hq1, hq2⟩, hqw⟩
  have hr1 : (a • p + b • q).1 ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using convex_Ico (0 : ℝ) 1 hp1 hq1 ha hb hab
  have hr2 : (a • p + b • q).2 ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Prod.smul_snd, Prod.snd_add, smul_eq_mul] using convex_Icc (0 : ℝ) 1 hp2 hq2 ha hb hab
  refine ⟨⟨hr1, hr2⟩, ?_⟩
  have hpy : 1 - p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
  have hqy : 1 - q.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq2.2], by linarith [hq2.1]⟩
  have hry : 1 - (a • p + b • q).2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hr2.2], by linarith [hr2.1]⟩
  have hpc := (lowerMechWord_eq_iff_cell hp1 hpy).mp (by simpa [sub_sub_cancel] using hpw)
  have hqc := (lowerMechWord_eq_iff_cell hq1 hqy).mp (by simpa [sub_sub_cancel] using hqw)
  rw [← sub_sub_cancel (1 : ℝ) (a • p + b • q).2, lowerMechWord_eq_iff_cell hr1 hry]
  refine ⟨hpc.1, fun k hk ↦ ?_⟩
  obtain ⟨hp_lo, hp_hi⟩ := hpc.2 k hk
  obtain ⟨hq_lo, hq_hi⟩ := hqc.2 k hk
  set L : ℝ := ((k - (w.take k).countTrue : ℕ) : ℝ)
  have hrf : (a • p + b • q).1 = a * p.1 + b * q.1 := by simp [smul_eq_mul]
  have hrs : 1 - (a • p + b • q).2 = a * (1 - p.2) + b * (1 - q.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith
  have hlin : (k : ℝ) * (1 - (a • p + b • q).2) - L =
      a * ((k : ℝ) * (1 - p.2) - L) + b * ((k : ℝ) * (1 - q.2) - L) := by
    rw [hrs]
    calc (k : ℝ) * (a * (1 - p.2) + b * (1 - q.2)) - L
        = (k : ℝ) * (a * (1 - p.2) + b * (1 - q.2)) - (a + b) * L := by rw [hab, one_mul]
      _ = a * ((k : ℝ) * (1 - p.2) - L) + b * ((k : ℝ) * (1 - q.2) - L) := by ring
  constructor
  · rw [hrf, hlin]
    nlinarith
  · rcases ha.eq_or_lt with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa [hrf, hrs] using hq_hi
    · rw [hrf, hlin]
      have h1 : a * p.1 < a * ((k : ℝ) * (1 - p.2) - L + 1) := mul_lt_mul_of_pos_left hp_hi ha_pos
      have h2 : b * q.1 ≤ b * ((k : ℝ) * (1 - q.2) - L + 1) :=
        mul_le_mul_of_nonneg_left hq_hi.le hb
      linarith

private lemma sum_Icc_id (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) / 2 := by
  have h2 : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), mul_add, ih]
      ring
  exact (Nat.mul_div_cancel_left (∑ k ∈ Finset.Icc 1 n, k) zero_lt_two).symm.trans
    (congrArg (· / 2) h2)

private lemma eq_on_of_le_and_sum_eq {s : Finset ℕ} {f g : ℕ → ℕ}
    (hle : ∀ k ∈ s, f k ≤ g k) (heq : ∑ k ∈ s, f k = ∑ k ∈ s, g k) :
    ∀ k ∈ s, f k = g k := by
  intro k hk
  by_contra hne
  have hlt : f k < g k := lt_of_le_of_ne (hle k hk) hne
  have hsum_lt : ∑ i ∈ s, f i < ∑ i ∈ s, g i := Finset.sum_lt_sum hle ⟨k, hk, hlt⟩
  omega

/-- Any vertical line `{a} × [0, 1]` with `a ∈ [0, 1)` intersects at most `n * (n + 1) / 2 + 1`
balanced cells of length `n`. -/
theorem card_balancedWordsInRegion_vertical_le (n : ℕ) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    (balancedWordsInRegion n ({a} ×ˢ Set.Icc (0 : ℝ) 1)).card ≤ n * (n + 1) / 2 + 1 := by
  classical
  set W : Set (ℝ × ℝ) := {a} ×ˢ Set.Icc (0 : ℝ) 1
  have hW_sub : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, α⟩ ⟨rfl, hα⟩
    exact ⟨ha, hα⟩
  let f : ℝ → ℕ → ℕ := fun y k ↦ (-⌊a - (k : ℝ) * y⌋).toNat
  let Φ : ℝ → ℕ := fun y ↦ ∑ k ∈ Finset.Icc 1 n, f y k
  have hf_bounds : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 → ∀ k ∈ Finset.Icc 1 n,
      0 ≤ -⌊a - (k : ℝ) * y⌋ ∧ f y k ≤ k := by
    intro y hy k _
    have hlt1 : a - (k : ℝ) * y < 1 := by
      have : 0 ≤ (k : ℝ) * y := mul_nonneg (Nat.cast_nonneg k) hy.1
      linarith [ha.2]
    have hge_negk : -((k : ℤ) : ℝ) ≤ a - (k : ℝ) * y := by
      have : (k : ℝ) * y ≤ (k : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg k) hy.2
      push_cast; linarith [ha.1]
    have hfl_lt : ⌊a - (k : ℝ) * y⌋ < 1 := Int.floor_lt.mpr (by simpa using hlt1)
    have hfl_ge : -(k : ℤ) ≤ ⌊a - (k : ℝ) * y⌋ := Int.le_floor.mpr (by simpa using hge_negk)
    refine ⟨by omega, ?_⟩
    dsimp [f]
    omega
  have hΦ_range : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 →
      Φ y ∈ Finset.range (n * (n + 1) / 2 + 1) := by
    intro y hy
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc Φ y ≤ ∑ k ∈ Finset.Icc 1 n, k :=
          Finset.sum_le_sum fun k hk ↦ (hf_bounds hy k hk).2
      _ = n * (n + 1) / 2 := sum_Icc_id n
  have hf_mono : ∀ {y₁ y₂ : ℝ}, y₁ ≤ y₂ → ∀ k : ℕ, f y₁ k ≤ f y₂ k := by
    intro y₁ y₂ hy k
    dsimp [f]
    have hle : a - (k : ℝ) * y₂ ≤ a - (k : ℝ) * y₁ := by gcongr
    have hfl : ⌊a - (k : ℝ) * y₂⌋ ≤ ⌊a - (k : ℝ) * y₁⌋ := Int.floor_mono hle
    omega
  have hΦ_inj : ∀ {y₁ y₂ : ℝ}, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
      Φ y₁ = Φ y₂ → lowerMechWord n (1 - y₁) a = lowerMechWord n (1 - y₂) a := by
    intro y₁ y₂ hy₁ hy₂ hΦeq
    have hfk : ∀ k ∈ Finset.Icc 1 n, f y₁ k = f y₂ k := by
      rcases le_total y₁ y₂ with hle | hle
      · exact eq_on_of_le_and_sum_eq (fun k _ ↦ hf_mono hle k) hΦeq
      · intro k hk
        exact (eq_on_of_le_and_sum_eq (fun j _ ↦ hf_mono hle j) hΦeq.symm k hk).symm
    have hfl_eq : ∀ k ∈ Finset.Icc 1 n, ⌊a - (k : ℝ) * y₁⌋ = ⌊a - (k : ℝ) * y₂⌋ := by
      intro k hk
      have h1 := (hf_bounds hy₁ k hk).1
      have h2 := (hf_bounds hy₂ k hk).1
      have hnat := hfk k hk
      dsimp [f] at hnat
      omega
    set w₁ := lowerMechWord n (1 - y₁) a
    set w₂ := lowerMechWord n (1 - y₂) a
    have hcell1 := (lowerMechWord_eq_iff_cell (n := n) (w := w₁) ha hy₁).mp rfl
    have hcell2 := (lowerMechWord_eq_iff_cell (n := n) (w := w₂) ha hy₂).mp rfl
    refine ((lowerMechWord_eq_iff_cell (n := n) (w := w₁) ha hy₂).mpr
      ⟨hcell1.1, fun k hk ↦ ?_⟩).symm
    obtain ⟨h1a, h1b⟩ := hcell1.2 k hk
    obtain ⟨h2a, h2b⟩ := hcell2.2 k hk
    have hfl1 : ⌊a - (k : ℝ) * y₁⌋ = -(((k - (w₁.take k).countTrue : ℕ) : ℤ)) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hfl2 : ⌊a - (k : ℝ) * y₂⌋ = -(((k - (w₂.take k).countTrue : ℕ) : ℤ)) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have htake_eq : ((k - (w₁.take k).countTrue : ℕ) : ℝ) =
        ((k - (w₂.take k).countTrue : ℕ) : ℝ) := by
      exact_mod_cast (by have := hfl_eq k hk; omega :
        k - (w₁.take k).countTrue = k - (w₂.take k).countTrue)
    rw [htake_eq]
    exact ⟨h2a, h2b⟩
  let αOf : List Bool → ℝ := fun w ↦
    if hw : w ∈ balancedWordsInRegion n W then
      (Classical.choose ((mem_balancedWordsInRegion_of_subset hW_sub).mp hw)).2
    else 0
  have hαOf : ∀ {w : List Bool}, w ∈ balancedWordsInRegion n W →
      αOf w ∈ Set.Icc (0 : ℝ) 1 ∧ lowerMechWord n (αOf w) a = w := by
    intro w hw
    simp only [αOf, hw, ↓reduceDIte]
    have hp := Classical.choose_spec ((mem_balancedWordsInRegion_of_subset hW_sub).mp hw)
    rcases hp.1 with ⟨hp1, hp2⟩
    rw [Set.mem_singleton_iff] at hp1
    refine ⟨hp2, ?_⟩
    simpa [hp1] using hp.2
  have hcard := Finset.card_le_card_of_injOn (fun w ↦ Φ (1 - αOf w))
    (fun w hw ↦ Finset.mem_coe.mpr (hΦ_range (by
      have hα := (hαOf hw).1
      exact ⟨by linarith [hα.2], by linarith [hα.1]⟩)))
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hα₁ := hαOf hw₁
      have hα₂ := hαOf hw₂
      have hy₁ : 1 - αOf w₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα₁.1.2], by linarith [hα₁.1.1]⟩
      have hy₂ : 1 - αOf w₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα₂.1.2], by linarith [hα₂.1.1]⟩
      have hmech := hΦ_inj hy₁ hy₂ heq
      rw [sub_sub_cancel, sub_sub_cancel] at hmech
      rw [← hα₁.2, ← hα₂.2, hmech])
  simpa using hcard

/-- Any horizontal line `[0, 1) × {c}` with `c ∈ [0, 1]` intersects at most `n + 1` balanced cells
of length `n`. -/
theorem card_balancedWordsInRegion_horizontal_le (n : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (balancedWordsInRegion n (Set.Ico (0 : ℝ) 1 ×ˢ {c})).card ≤ n + 1 := by
  classical
  set W : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ {c}
  have hW_sub : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, α⟩ ⟨hx, rfl⟩
    exact ⟨hx, hc⟩
  set y : ℝ := 1 - c
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  let g : ℝ → ℕ → ℕ := fun x k ↦ (⌊x - (k : ℝ) * y⌋ - ⌊-((k : ℝ) * y)⌋).toNat
  let Ψ : ℝ → ℕ := fun x ↦ ∑ k ∈ Finset.Icc 1 n, g x k
  have hg_bounds : ∀ {x : ℝ}, x ∈ Set.Ico (0 : ℝ) 1 → ∀ k ∈ Finset.Icc 1 n,
      0 ≤ ⌊x - (k : ℝ) * y⌋ - ⌊-((k : ℝ) * y)⌋ ∧ g x k ≤ 1 := by
    intro x hx k _
    have hlo : ⌊-((k : ℝ) * y)⌋ ≤ ⌊x - (k : ℝ) * y⌋ := Int.floor_mono (by linarith [hx.1])
    have hhi : x - (k : ℝ) * y < ((⌊-((k : ℝ) * y)⌋ + 2 : ℤ) : ℝ) := by
      have hfl := Int.lt_floor_add_one (-((k : ℝ) * y))
      push_cast; linarith [hx.2]
    have hlt2 : ⌊x - (k : ℝ) * y⌋ < ⌊-((k : ℝ) * y)⌋ + 2 := Int.floor_lt.mpr hhi
    refine ⟨by omega, ?_⟩
    dsimp [g]
    omega
  have hΨ_range : ∀ {x : ℝ}, x ∈ Set.Ico (0 : ℝ) 1 → Ψ x ∈ Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc Ψ x ≤ ∑ _k ∈ Finset.Icc 1 n, 1 := Finset.sum_le_sum fun k hk ↦ (hg_bounds hx k hk).2
      _ = n := by simp
  have hg_mono : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → ∀ k : ℕ, g x₁ k ≤ g x₂ k := by
    intro x₁ x₂ hx k
    dsimp [g]
    have hfl : ⌊x₁ - (k : ℝ) * y⌋ ≤ ⌊x₂ - (k : ℝ) * y⌋ := Int.floor_mono (by linarith)
    omega
  have hΨ_inj : ∀ {x₁ x₂ : ℝ}, x₁ ∈ Set.Ico (0 : ℝ) 1 → x₂ ∈ Set.Ico (0 : ℝ) 1 →
      Ψ x₁ = Ψ x₂ → lowerMechWord n c x₁ = lowerMechWord n c x₂ := by
    intro x₁ x₂ hx₁ hx₂ hΨeq
    have hgk : ∀ k ∈ Finset.Icc 1 n, g x₁ k = g x₂ k := by
      rcases le_total x₁ x₂ with hle | hle
      · exact eq_on_of_le_and_sum_eq (fun k _ ↦ hg_mono hle k) hΨeq
      · intro k hk
        exact (eq_on_of_le_and_sum_eq (fun j _ ↦ hg_mono hle j) hΨeq.symm k hk).symm
    have hfl_eq : ∀ k ∈ Finset.Icc 1 n, ⌊x₁ - (k : ℝ) * y⌋ = ⌊x₂ - (k : ℝ) * y⌋ := by
      intro k hk
      have h1 := (hg_bounds hx₁ k hk).1
      have h2 := (hg_bounds hx₂ k hk).1
      have hnat := hgk k hk
      dsimp [g] at hnat
      omega
    set w₁ := lowerMechWord n (1 - y) x₁
    set w₂ := lowerMechWord n (1 - y) x₂
    have hcell1 := (lowerMechWord_eq_iff_cell (n := n) (w := w₁) hx₁ hy).mp rfl
    have hcell2 := (lowerMechWord_eq_iff_cell (n := n) (w := w₂) hx₂ hy).mp rfl
    have h1y : 1 - y = c := by dsimp [y]; ring
    rw [← h1y]
    refine ((lowerMechWord_eq_iff_cell (n := n) (w := w₁) hx₂ hy).mpr
      ⟨hcell1.1, fun k hk ↦ ?_⟩).symm
    obtain ⟨h1a, h1b⟩ := hcell1.2 k hk
    obtain ⟨h2a, h2b⟩ := hcell2.2 k hk
    have hfl1 : ⌊x₁ - (k : ℝ) * y⌋ = -(((k - (w₁.take k).countTrue : ℕ) : ℤ)) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hfl2 : ⌊x₂ - (k : ℝ) * y⌋ = -(((k - (w₂.take k).countTrue : ℕ) : ℤ)) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have htake_eq : ((k - (w₁.take k).countTrue : ℕ) : ℝ) =
        ((k - (w₂.take k).countTrue : ℕ) : ℝ) := by
      exact_mod_cast (by have := hfl_eq k hk; omega :
        k - (w₁.take k).countTrue = k - (w₂.take k).countTrue)
    rw [htake_eq]
    exact ⟨h2a, h2b⟩
  let xOf : List Bool → ℝ := fun w ↦
    if hw : w ∈ balancedWordsInRegion n W then
      (Classical.choose ((mem_balancedWordsInRegion_of_subset hW_sub).mp hw)).1
    else 0
  have hxOf : ∀ {w : List Bool}, w ∈ balancedWordsInRegion n W →
      xOf w ∈ Set.Ico (0 : ℝ) 1 ∧ lowerMechWord n c (xOf w) = w := by
    intro w hw
    simp only [xOf, hw, ↓reduceDIte]
    have hp := Classical.choose_spec ((mem_balancedWordsInRegion_of_subset hW_sub).mp hw)
    rcases hp.1 with ⟨hp1, hp2⟩
    rw [Set.mem_singleton_iff] at hp2
    refine ⟨hp1, ?_⟩
    simpa [hp2] using hp.2
  have hcard := Finset.card_le_card_of_injOn (fun w ↦ Ψ (xOf w))
    (fun w hw ↦ Finset.mem_coe.mpr (hΨ_range (hxOf hw).1))
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hx₁ := hxOf hw₁
      have hx₂ := hxOf hw₂
      have hmech := hΨ_inj hx₁.1 hx₂.1 heq
      rw [← hx₁.2, ← hx₂.2, hmech])
  simpa using hcard

private lemma inter_balancedWordsInRegion_vertical_sep {n : ℕ} {W₁ W₂ : Set (ℝ × ℝ)}
    (hW₁ : W₁ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hW₂ : W₂ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1)
    (h1 : ∀ p ∈ W₁, p.1 ≤ x₀) (h2 : ∀ p ∈ W₂, x₀ ≤ p.1) :
    balancedWordsInRegion n W₁ ∩ balancedWordsInRegion n W₂ ⊆
      balancedWordsInRegion n ({x₀} ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro w hw
  rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
  obtain ⟨p, hp, hpw⟩ := (mem_balancedWordsInRegion_of_subset hW₁).mp hw1
  obtain ⟨q, hq, hqw⟩ := (mem_balancedWordsInRegion_of_subset hW₂).mp hw2
  have hpx := h1 p hp
  have hqx := h2 q hq
  have hp_box := hW₁ hp
  have hq_box := hW₂ hq
  have hsub : {x₀} ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, α⟩ ⟨rfl, hα⟩; exact ⟨hx₀, hα⟩
  rw [mem_balancedWordsInRegion_of_subset hsub]
  rcases hpx.eq_or_lt with heq | hlt
  · exact ⟨p, ⟨by simpa using heq, hp_box.2⟩, hpw⟩
  · have hlt_pq : p.1 < q.1 := lt_of_lt_of_le hlt hqx
    set θ : ℝ := (x₀ - p.1) / (q.1 - p.1)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    have hconv := convex_balancedCell n w ⟨hp_box, hpw⟩ ⟨hq_box, hqw⟩ h1θ0 hθ0 (by ring)
    set r : ℝ × ℝ := (1 - θ) • p + θ • q
    have hr1 : r.1 = x₀ := by
      dsimp [r, θ]
      have hden : q.1 - p.1 ≠ 0 := by linarith
      field_simp [hden]; ring
    exact ⟨r, ⟨by simpa using hr1, hconv.1.2⟩, hconv.2⟩

private lemma inter_balancedWordsInRegion_horizontal_sep {n : ℕ} {W₁ W₂ : Set (ℝ × ℝ)}
    (hW₁ : W₁ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hW₂ : W₂ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ p ∈ W₁, p.2 ≤ y₀) (h2 : ∀ p ∈ W₂, y₀ ≤ p.2) :
    balancedWordsInRegion n W₁ ∩ balancedWordsInRegion n W₂ ⊆
      balancedWordsInRegion n (Set.Ico (0 : ℝ) 1 ×ˢ {y₀}) := by
  intro w hw
  rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
  obtain ⟨p, hp, hpw⟩ := (mem_balancedWordsInRegion_of_subset hW₁).mp hw1
  obtain ⟨q, hq, hqw⟩ := (mem_balancedWordsInRegion_of_subset hW₂).mp hw2
  have hpy := h1 p hp
  have hqy := h2 q hq
  have hp_box := hW₁ hp
  have hq_box := hW₂ hq
  have hsub : Set.Ico (0 : ℝ) 1 ×ˢ {y₀} ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, α⟩ ⟨hx, rfl⟩; exact ⟨hx, hy₀⟩
  rw [mem_balancedWordsInRegion_of_subset hsub]
  rcases hpy.eq_or_lt with heq | hlt
  · exact ⟨p, ⟨hp_box.1, by simpa using heq⟩, hpw⟩
  · have hlt_pq : p.2 < q.2 := lt_of_lt_of_le hlt hqy
    set θ : ℝ := (y₀ - p.2) / (q.2 - p.2)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    have hconv := convex_balancedCell n w ⟨hp_box, hpw⟩ ⟨hq_box, hqw⟩ h1θ0 hθ0 (by ring)
    set r : ℝ × ℝ := (1 - θ) • p + θ • q
    have hr2 : r.2 = y₀ := by
      dsimp [r, θ]
      have hden : q.2 - p.2 ≠ 0 := by linarith
      field_simp [hden]; ring
    exact ⟨r, ⟨hconv.1.1, by simpa using hr2⟩, hconv.2⟩

end ConvexCellsAndLineSlices

/-! ### Section 3: Axis-Aligned Rectangles via Inclusion-Exclusion -/

section RectangleAsymptotics

private lemma abs_card_sub_diff_of_inter_le {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α)
    {M : ℝ} (hM : ((S₁ ∩ S₂).card : ℝ) ≤ M) :
    |((S₂.card : ℝ)) - (((S₁ ∪ S₂).card : ℝ) - (S₁.card : ℝ))| ≤ M := by
  have hid : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = S₁.card + S₂.card :=
    Finset.card_union_add_card_inter S₁ S₂
  have heq : (S₂.card : ℝ) - (((S₁ ∪ S₂).card : ℝ) - (S₁.card : ℝ)) = ((S₁ ∩ S₂).card : ℝ) := by
    have : ((S₁ ∪ S₂).card : ℝ) + ((S₁ ∩ S₂).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast hid
    linarith
  rw [heq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hM

/-- **Section 1 rectangle formula (`BalancedWords4.tex:131-143`)**: uniform quantitative
asymptotic formula for balanced words realized in any half-open rectangle `[a, b) × [c, d)` inside
`[0, 1) × [0, 1]`. -/
theorem exists_abs_card_balancedWordsInRegion_Ico_prod_Ico_sub_le :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ {a b c d : ℝ},
      0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ c → c ≤ d → d ≤ 1 →
      |((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ) -
          (b - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3| ≤
        C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀, hbox⟩ := exists_abs_balancedBoxCount_sub_le
  refine ⟨4 * C₀ + 24, by positivity, fun n hn {a b c d} ha hab hb hc hcd hd ↦ ?_⟩
  have hlog8 := one_le_eight_mul_log_cube hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_two_mul_log hn]
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hempty : Set.Ico a a ×ˢ Set.Ico c d = ∅ := by simp
    rw [hempty]
    have hb0 : balancedWordsInRegion n ∅ = ∅ := by ext w; simp [mem_balancedWordsInRegion]
    rw [hb0, Finset.card_empty]
    simp only [Nat.cast_zero, sub_self, zero_mul, zero_div, abs_zero]
    positivity
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · have hempty : Set.Ico a b ×ˢ Set.Ico c c = ∅ := by simp
    rw [hempty]
    have hb0 : balancedWordsInRegion n ∅ = ∅ := by ext w; simp [mem_balancedWordsInRegion]
    rw [hb0, Finset.card_empty]
    simp only [Nat.cast_zero, sub_self, mul_zero, zero_mul, zero_div, abs_zero]
    positivity
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha, hab_lt.trans_le hb⟩
  have hd_icc : d ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.trans hcd, hd⟩
  have hIco_sub : ∀ {u : ℝ}, u ≤ 1 →
      Set.Ico (0 : ℝ) u ×ˢ Set.Ico c d ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun hu p ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ ↦
      ⟨⟨hp1, hp2.trans_le hu⟩, ⟨hc.trans hp3, hp4.le.trans hd⟩⟩
  have hIcc_sub : ∀ {u v : ℝ}, u ≤ 1 → 0 ≤ v → v ≤ 1 →
      Set.Ico (0 : ℝ) u ×ˢ Set.Icc v 1 ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun hu hv0 _ p ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ ↦ ⟨⟨hp1, hp2.trans_le hu⟩, ⟨hv0.trans hp3, hp4⟩⟩
  have hWab_sub : Set.Ico a b ×ˢ Set.Ico c d ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun p ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ ↦
      ⟨⟨ha.trans hp1, hp2.trans_le hb⟩, ⟨hc.trans hp3, hp4.le.trans hd⟩⟩
  have hunion_x :
      balancedWordsInRegion n (Set.Ico (0 : ℝ) b ×ˢ Set.Ico c d) =
        balancedWordsInRegion n (Set.Ico (0 : ℝ) a ×ˢ Set.Ico c d) ∪
          balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d) := by
    rw [← balancedWordsInRegion_union, ← Set.union_prod, Set.Ico_union_Ico_eq_Ico ha hab]
  have hinter_x :
      ((balancedWordsInRegion n (Set.Ico (0 : ℝ) a ×ˢ Set.Ico c d) ∩
          balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ) ≤
        ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) := by
    refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans
      (card_balancedWordsInRegion_vertical_le n ha_ico))
    exact inter_balancedWordsInRegion_vertical_sep
      (hIco_sub (ha_ico.2.le)) hWab_sub ha_ico (fun _ hp ↦ hp.1.2.le) (fun _ hp ↦ hp.1.1)
  have hstep_x := abs_card_sub_diff_of_inter_le
    (balancedWordsInRegion n (Set.Ico (0 : ℝ) a ×ˢ Set.Ico c d))
    (balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)) hinter_x
  rw [← hunion_x] at hstep_x
  have hhoriz : ∀ {u : ℝ}, u ≤ 1 →
      |((balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Ico c d)).card : ℝ) -
          ((balancedBoxCount n (1 - c) u : ℝ) - (balancedBoxCount n (1 - d) u : ℝ))| ≤
        ((n + 1 : ℕ) : ℝ) := fun {u} hu ↦ by
    have hunion_y : Set.Ico c d ∪ Set.Icc d 1 = Set.Icc c 1 := by
      ext y; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le.trans hd⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨hcd.trans h1, h2⟩),
        fun ⟨h1, h2⟩ ↦ lt_or_ge y d |>.imp (fun hlt ↦ ⟨h1, hlt⟩) (fun hge ↦ ⟨hge, h2⟩)⟩
    have hunion_prod :
        balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc c 1) =
          balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Ico c d) ∪
            balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc d 1) := by
      rw [← balancedWordsInRegion_union, ← Set.prod_union, hunion_y]
    have hinter_y :
        ((balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Ico c d) ∩
            balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc d 1)).card : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) := by
      refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans
        (card_balancedWordsInRegion_horizontal_le n hd_icc))
      exact inter_balancedWordsInRegion_horizontal_sep (hIco_sub hu)
        (hIcc_sub hu (hc.trans hcd) hd) hd_icc (fun _ hp ↦ hp.2.2.le) (fun _ hp ↦ hp.2.1)
    have hinter_y' :
        ((balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc d 1) ∩
            balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Ico c d)).card : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) := by
      rw [Finset.inter_comm]
      exact hinter_y
    have hdiff := abs_card_sub_diff_of_inter_le
      (balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Icc d 1))
      (balancedWordsInRegion n (Set.Ico (0 : ℝ) u ×ˢ Set.Ico c d))
      hinter_y'
    rw [Finset.union_comm, ← hunion_prod] at hdiff
    simpa [balancedBoxCount_def, sub_sub_cancel, Nat.cast_add, Nat.cast_one] using hdiff
  have hhy_b := hhoriz hb
  have hhy_a := hhoriz (ha_ico.2.le)
  have h1c : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1d : 1 - d ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, ha_ico.2.le⟩
  have hb_icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hbc := hbox n hn (1 - c) h1c b hb_icc
  have hbd := hbox n hn (1 - d) h1d b hb_icc
  have hac := hbox n hn (1 - c) h1c a ha_icc
  have had := hbox n hn (1 - d) h1d a ha_icc
  have hmain_id :
      (1 - c) * b * (n : ℝ) ^ 3 / Real.pi ^ 2 - (1 - d) * b * (n : ℝ) ^ 3 / Real.pi ^ 2 -
        ((1 - c) * a * (n : ℝ) ^ 3 / Real.pi ^ 2 - (1 - d) * a * (n : ℝ) ^ 3 / Real.pi ^ 2) =
        (b - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3 := by ring
  have hline_nat : n * (n + 1) / 2 + 1 + (n + 1) + (n + 1) ≤ 3 * n ^ 2 := by
    have hdiv : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
    nlinarith
  have hline_real :
      ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ≤
        24 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
    have hle3 : ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ≤
        3 * (n : ℝ) ^ 2 := by
      exact_mod_cast hline_nat
    calc ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)
        ≤ 3 * (n : ℝ) ^ 2 := hle3
      _ = 3 * (n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ 3 * (n : ℝ) ^ 2 * (8 * (Real.log (n : ℝ)) ^ 3) := by gcongr
      _ = 24 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
  rw [← hmain_id]
  have h1 := abs_le.mp hstep_x
  have h2 := abs_le.mp hhy_b
  have h3 := abs_le.mp hhy_a
  have h4 := abs_le.mp hbc
  have h5 := abs_le.mp hbd
  have h6 := abs_le.mp hac
  have h7 := abs_le.mp had
  rw [abs_le]
  constructor <;> linarith

/-- **Section 1 rectangle formula (`BalancedWords4.tex:131-143`)**: asymptotic formula for balanced
words realized in a rectangle `(a, b] × [c, d)` inside `[0, 1) × [0, 1]`. -/
theorem card_balancedWordsInRegion_Ioc_prod_Ico_sub_isBigO :
    ∀ {a b c d : ℝ}, 0 ≤ a → a ≤ b → b < 1 → 0 ≤ c → c ≤ d → d ≤ 1 →
      (fun n : ℕ ↦ ((balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card : ℝ) -
          (b - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
  intro a b c d ha hab hb hc hcd hd
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hempty : Set.Ioc a a ×ˢ Set.Ico c d = ∅ := by simp
    have hzero : (fun n : ℕ ↦ ((balancedWordsInRegion n (Set.Ioc a a ×ˢ Set.Ico c d)).card : ℝ) -
        (a - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3) = 0 := by
      ext n
      rw [hempty]
      have hb0 : balancedWordsInRegion n ∅ = ∅ := by ext w; simp [mem_balancedWordsInRegion]
      simp [hb0]
    rw [hzero]
    exact Asymptotics.isBigO_zero _ _
  obtain ⟨C, hC, hrect⟩ := exists_abs_card_balancedWordsInRegion_Ico_prod_Ico_sub_le
  refine Asymptotics.IsBigO.of_bound (32 * C + 768) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha, hab_lt.trans hb⟩
  have hb_ico : b ∈ Set.Ico (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hM_sub_Ico : Set.Ioo a b ×ˢ Set.Ico c d ⊆ Set.Ico a b ×ˢ Set.Ico c d :=
    Set.prod_mono Set.Ioo_subset_Ico_self Subset.rfl
  have hM_sub_Ioc : Set.Ioo a b ×ˢ Set.Ico c d ⊆ Set.Ioc a b ×ˢ Set.Ico c d :=
    Set.prod_mono Set.Ioo_subset_Ioc_self Subset.rfl
  have hIco_eq : Set.Ico a b ×ˢ Set.Ico c d =
      (Set.Ioo a b ×ˢ Set.Ico c d) ∪ ({a} ×ˢ Set.Ico c d) := by
    rw [← Set.union_prod]; congr 1
    ext x; simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩) (fun h ↦ ⟨h.symm ▸ le_rfl, h.symm ▸ hab_lt⟩)⟩
  have hIoc_eq : Set.Ioc a b ×ˢ Set.Ico c d =
      (Set.Ioo a b ×ˢ Set.Ico c d) ∪ ({b} ×ˢ Set.Ico c d) := by
    rw [← Set.union_prod]; congr 1
    ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.eq_or_lt.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl ⟨h1, h⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun h ↦ ⟨h.symm ▸ hab_lt, h.symm ▸ le_rfl⟩)⟩
  have hLa : (balancedWordsInRegion n ({a} ×ˢ Set.Ico c d)).card ≤ n * (n + 1) / 2 + 1 := by
    refine (Finset.card_le_card (balancedWordsInRegion_mono ?_)).trans
      (card_balancedWordsInRegion_vertical_le n ha_ico)
    exact Set.prod_mono Subset.rfl (fun y hy ↦ ⟨hc.trans hy.1, hy.2.le.trans hd⟩)
  have hLb : (balancedWordsInRegion n ({b} ×ˢ Set.Ico c d)).card ≤ n * (n + 1) / 2 + 1 := by
    refine (Finset.card_le_card (balancedWordsInRegion_mono ?_)).trans
      (card_balancedWordsInRegion_vertical_le n hb_ico)
    exact Set.prod_mono Subset.rfl (fun y hy ↦ ⟨hc.trans hy.1, hy.2.le.trans hd⟩)
  have hle_Ico : (balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card ≤
      (balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card + (n * (n + 1) / 2 + 1) := by
    rw [hIco_eq, balancedWordsInRegion_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hLa _)
  have hle_Ioc : (balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card ≤
      (balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card + (n * (n + 1) / 2 + 1) := by
    rw [hIoc_eq, balancedWordsInRegion_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hLb _)
  have hge_Ico : (balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card ≤
      (balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card :=
    Finset.card_le_card (balancedWordsInRegion_mono hM_sub_Ico)
  have hge_Ioc : (balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card ≤
      (balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card :=
    Finset.card_le_card (balancedWordsInRegion_mono hM_sub_Ioc)
  have hdiff_bd :
      |((balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card : ℝ) -
          ((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ)| ≤
        ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) := by
    rw [abs_le]
    have h1 : ((balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card : ℝ) ≤
        ((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ) := by
      exact_mod_cast hge_Ico
    have h2 : ((balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card : ℝ) ≤
        ((balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card : ℝ) := by
      exact_mod_cast hge_Ioc
    have h3 : ((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ) ≤
        ((balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card : ℝ) +
          ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hle_Ico
    have h4 : ((balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card : ℝ) ≤
        ((balancedWordsInRegion n (Set.Ioo a b ×ˢ Set.Ico c d)).card : ℝ) +
          ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hle_Ioc
    constructor <;> linarith
  have hline_nat : n * (n + 1) / 2 + 1 ≤ 3 * n ^ 2 := by
    have hdiv : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
    nlinarith
  have hlog8 := one_le_eight_mul_log_cube hn
  have hlog32 := log_cube_le_thirtyTwo_rpow hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_nn : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlog_nn _)
  have hline_rpow : ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) ≤
      768 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
    have h3n2 : ((n * (n + 1) / 2 + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast hline_nat
    calc ((n * (n + 1) / 2 + 1 : ℕ) : ℝ)
        ≤ 3 * (n : ℝ) ^ 2 := h3n2
      _ = 3 * (n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ 3 * (n : ℝ) ^ 2 * (8 * (Real.log (n : ℝ)) ^ 3) := by gcongr
      _ = 24 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
      _ ≤ 24 * (n : ℝ) ^ 2 * (32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by gcongr
      _ = 768 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring
  have hrect_rpow :
      |((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ) -
          (b - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3| ≤
        32 * C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
    calc |((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ) -
            (b - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3|
        ≤ C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := hrect n hn ha hab hb.le hc hcd hd
      _ ≤ C * (n : ℝ) ^ 2 * (32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by gcongr
      _ = 32 * C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring
  have htri := abs_sub_le
    ((balancedWordsInRegion n (Set.Ioc a b ×ˢ Set.Ico c d)).card : ℝ)
    ((balancedWordsInRegion n (Set.Ico a b ×ˢ Set.Ico c d)).card : ℝ)
    ((b - a) * (d - c) / Real.pi ^ 2 * (n : ℝ) ^ 3)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow_nn]
  linarith

end RectangleAsymptotics

/-! ### Section 4: Finite Unions of Rectangles -/

section FiniteUnionAsymptotics

private lemma iUnion_Ico_eq_grid {xs : List ℝ} (hsorted : xs.SortedLT)
    (hxs0 : ∀ x ∈ xs, 0 ≤ x) (hxs1 : ∀ x ∈ xs, x ≤ 1)
    (h0 : (0 : ℝ) ∈ xs) (h1 : (1 : ℝ) ∈ xs)
    {u v : ℝ} (hu : u ∈ xs) (hv : v ∈ xs) (_huv : u ≤ v) :
    Set.Ico u v =
      ⋃ p ∈ (Finset.univ : Finset (Fin (xs.length - 1))).filter
          (fun p ↦ u ≤ xs[p.1]'(by omega) ∧ xs[p.1 + 1]'(by omega) ≤ v),
        Set.Ico (xs[p.1]'(by omega)) (xs[p.1 + 1]'(by omega)) := by
  ext x
  simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]
  constructor
  · rintro ⟨hux, hxv⟩
    have hx0 : 0 ≤ x := (hxs0 u hu).trans hux
    have hx1 : x < 1 := hxv.trans_le (hxs1 v hv)
    obtain ⟨k₀, hk₀_lt, hk₀⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨k₁, hk₁_lt, hk₁⟩ := List.mem_iff_getElem.mp h1
    let K : Finset (Fin xs.length) := Finset.univ.filter fun k ↦ xs[k.1] ≤ x
    have hk₀_mem : (⟨k₀, hk₀_lt⟩ : Fin xs.length) ∈ K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hk₀] using hx0⟩
    have hK_ne : K.Nonempty := ⟨⟨k₀, hk₀_lt⟩, hk₀_mem⟩
    set k := K.max' hK_ne
    have hk_le : xs[k.1] ≤ x := (Finset.mem_filter.mp (K.max'_mem hK_ne)).2
    have hk_lt_last : k.1 + 1 < xs.length := by
      by_contra hge
      have hk_last : k.1 = xs.length - 1 := by omega
      have hk1_le : k₁ ≤ k.1 := by omega
      have h1_le : (1 : ℝ) ≤ xs[k.1] := by
        rw [← hk₁]
        rcases eq_or_lt_of_le hk1_le with heq | hlt
        · simp [heq]
        · exact (hsorted.getElem_lt_getElem_of_lt hlt).le
      linarith
    set p : Fin (xs.length - 1) := ⟨k.1, by omega⟩
    have hp_not : (⟨k.1 + 1, hk_lt_last⟩ : Fin xs.length) ∉ K := by
      intro hmem
      have hle : (⟨k.1 + 1, hk_lt_last⟩ : Fin xs.length) ≤ k := K.le_max' _ hmem
      have hle_nat : (⟨k.1 + 1, hk_lt_last⟩ : Fin xs.length).1 ≤ k.1 := Fin.mk_le_mk.mp hle
      change k.1 + 1 ≤ k.1 at hle_nat
      omega
    have hxp1 : x < xs[p.1 + 1] := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp_not
      exact hp_not
    obtain ⟨ku, hku_lt, hku⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨kv, hkv_lt, hkv⟩ := List.mem_iff_getElem.mp hv
    have hku_le : ku ≤ p.1 := by
      by_contra hlt
      have hle : p.1 + 1 ≤ ku := by omega
      have hmono : xs[p.1 + 1] ≤ u := by
        rw [← hku]
        rcases eq_or_lt_of_le hle with heq | hlt'
        · simp [heq]
        · exact (hsorted.getElem_lt_getElem_of_lt hlt').le
      linarith
    have hkv_ge : p.1 + 1 ≤ kv := by
      by_contra hlt
      have hp_eq : p.1 = k.1 := rfl
      have hle : kv ≤ k.1 := by rw [← hp_eq]; omega
      have hmono : v ≤ xs[k.1] := by
        rw [← hkv]
        rcases eq_or_lt_of_le hle with heq | hlt'
        · simp [heq]
        · exact (hsorted.getElem_lt_getElem_of_lt hlt').le
      linarith
    have hup : u ≤ xs[p.1] := by
      rw [← hku]
      rcases eq_or_lt_of_le hku_le with heq | hlt'
      · simp [heq]
      · exact (hsorted.getElem_lt_getElem_of_lt hlt').le
    have hpv : xs[p.1 + 1] ≤ v := by
      rw [← hkv]
      rcases eq_or_lt_of_le hkv_ge with heq | hlt'
      · simp [heq]
      · exact (hsorted.getElem_lt_getElem_of_lt hlt').le
    exact ⟨p, ⟨hup, hpv⟩, hk_le, hxp1⟩
  · rintro ⟨p, ⟨hup, hpv⟩, hlo, hhi⟩
    exact ⟨hup.trans hlo, hhi.trans_le hpv⟩

private lemma abs_card_biUnion_sub_sum_le {ι α : Type*} [DecidableEq α] (G : Finset ι)
    (A : ι → Finset α) (Bad : Finset α)
    (hBad : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → A g₁ ∩ A g₂ ⊆ Bad) :
    |((G.biUnion A).card : ℝ) - ∑ g ∈ G, ((A g).card : ℝ)| ≤
      (G.card : ℝ) * (Bad.card : ℝ) := by
  have hup : (G.biUnion A).card ≤ ∑ g ∈ G, (A g).card := Finset.card_biUnion_le
  let A' : ι → Finset α := fun g ↦ A g \ Bad
  have hdisj : Set.PairwiseDisjoint (G : Set ι) A' := fun g₁ hg₁ g₂ hg₂ hne ↦ by
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sdiff.mp hx₁ with ⟨h1, hnot⟩
    rcases Finset.mem_sdiff.mp hx₂ with ⟨h2, _⟩
    exact hnot (hBad g₁ hg₁ g₂ hg₂ hne (Finset.mem_inter.mpr ⟨h1, h2⟩))
  have hsum_eq : ∑ g ∈ G, (A' g).card = (G.biUnion A').card :=
    (Finset.card_biUnion hdisj).symm
  have hsub : G.biUnion A' ⊆ G.biUnion A :=
    Finset.biUnion_mono fun _ _ ↦ Finset.sdiff_subset
  have hle_union : ∑ g ∈ G, (A' g).card ≤ (G.biUnion A).card :=
    hsum_eq ▸ Finset.card_le_card hsub
  have hpt_le : ∀ g ∈ G, (A g).card ≤ (A' g).card + Bad.card := fun g _ ↦ by
    have hs : A g ⊆ A' g ∪ Bad := fun x hx ↦
      if hxB : x ∈ Bad then Finset.mem_union_right _ hxB
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
    exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hlo : ∑ g ∈ G, (A g).card ≤ (G.biUnion A).card + G.card * Bad.card := by
    calc ∑ g ∈ G, (A g).card ≤ ∑ g ∈ G, ((A' g).card + Bad.card) := Finset.sum_le_sum hpt_le
      _ = ∑ g ∈ G, (A' g).card + G.card * Bad.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ (G.biUnion A).card + G.card * Bad.card := Nat.add_le_add_right hle_union _
  have hupR : ((G.biUnion A).card : ℝ) ≤ ∑ g ∈ G, ((A g).card : ℝ) := by exact_mod_cast hup
  have hloR : ∑ g ∈ G, ((A g).card : ℝ) ≤
      ((G.biUnion A).card : ℝ) + (G.card : ℝ) * (Bad.card : ℝ) := by exact_mod_cast hlo
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 3 (finite rectangle-union case, `BalancedWords4.tex:145-149`)**: asymptotic
formula for any finite union of axis-aligned rectangles `Set.Ico a b ×ˢ Set.Ico c d` contained in
`[0, 1) × [0, 1]`. -/
theorem card_balancedWordsInRegion_biUnion_rect_sub_isBigO {ι : Type*} (s : Finset ι)
    (a b c d : ι → ℝ)
    (hW : (⋃ i ∈ s, Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i)) ⊆
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (fun n : ℕ ↦ ((balancedWordsInRegion n
        (⋃ i ∈ s, Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i))).card : ℝ) -
      (MeasureTheory.volume
        (⋃ i ∈ s, Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i))).toReal /
        Real.pi ^ 2 * (n : ℝ) ^ 3)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
  classical
  set s' : Finset ι := s.filter fun i ↦ a i < b i ∧ c i < d i
  have hW_eq : (⋃ i ∈ s, Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i)) =
      ⋃ i ∈ s', Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ico, s', Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨i, hi, ⟨ha, hb⟩, ⟨hc, hd⟩⟩
      exact ⟨i, ⟨hi, ha.trans_lt hb, hc.trans_lt hd⟩, ⟨ha, hb⟩, ⟨hc, hd⟩⟩
    · rintro ⟨i, ⟨hi, _⟩, hp⟩
      exact ⟨i, hi, hp⟩
  rw [hW_eq]
  have hs'_bounds : ∀ i ∈ s', 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 ∧ 0 ≤ c i ∧ c i ≤ d i ∧ d i ≤ 1 := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, hab, hcd⟩
    have hsub : Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i) ⊆
        Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      intro p hp
      exact hW (Set.mem_biUnion his hp)
    have hmem_ac0 : (a i, c i) ∈ Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i) :=
      ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩
    have hmem_ac := hsub hmem_ac0
    have ha0 : 0 ≤ a i := hmem_ac.1.1
    have hc0 : 0 ≤ c i := hmem_ac.2.1
    have hb1 : b i ≤ 1 := by
      by_contra hgt; push Not at hgt
      rcases le_or_gt (a i) 1 with ha1 | ha1
      · have hpt : (1, c i) ∈ Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i) :=
          ⟨⟨ha1, hgt⟩, ⟨le_rfl, hcd⟩⟩
        have hbad := hsub hpt
        exact absurd hbad.1.2 (lt_irrefl 1)
      · exact absurd hmem_ac.1.2 (not_lt.mpr ha1.le)
    have hd1 : d i ≤ 1 := by
      by_contra hgt; push Not at hgt
      set y := (max 1 (c i) + d i) / 2
      have hcy : c i ≤ y := by
        dsimp [y]; linarith [le_max_right (1 : ℝ) (c i), le_max_left (1 : ℝ) (c i), max_lt hgt hcd]
      have hyd : y < d i := by dsimp [y]; linarith [max_lt hgt hcd]
      have hy1 : 1 < y := by
        dsimp [y]; linarith [le_max_left (1 : ℝ) (c i), max_lt hgt hcd]
      have hpt : (a i, y) ∈ Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i) :=
        ⟨⟨le_rfl, hab⟩, ⟨hcy, hyd⟩⟩
      have hbad := hsub hpt
      linarith [hbad.2.2]
    exact ⟨ha0, hab.le, hb1, hc0, hcd.le, hd1⟩
  let Px : Finset ℝ := insert 0 (insert 1 (s'.image a ∪ s'.image b))
  let Py : Finset ℝ := insert 0 (insert 1 (s'.image c ∪ s'.image d))
  let xs : List ℝ := Px.sort (· ≤ ·)
  let ys : List ℝ := Py.sort (· ≤ ·)
  have hxs_sorted : xs.SortedLT := Finset.sortedLT_sort Px
  have hys_sorted : ys.SortedLT := Finset.sortedLT_sort Py
  have hPx_sub : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rw [Finset.mem_sort] at hx
    simp only [Px, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have hb := hs'_bounds i hi; exact ⟨hb.1, hb.2.1.trans hb.2.2.1⟩
    · have hb := hs'_bounds i hi; exact ⟨hb.1.trans hb.2.1, hb.2.2.1⟩
  have hPy_sub : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ 1 := by
    intro y hy
    rw [Finset.mem_sort] at hy
    simp only [Py, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have hb := hs'_bounds i hi; exact ⟨hb.2.2.2.1, hb.2.2.2.2.1.trans hb.2.2.2.2.2⟩
    · have hb := hs'_bounds i hi; exact ⟨hb.2.2.2.1.trans hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  have h0x : (0 : ℝ) ∈ xs := by rw [Finset.mem_sort]; exact Finset.mem_insert_self _ _
  have h1x : (1 : ℝ) ∈ xs := by
    rw [Finset.mem_sort]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0y : (0 : ℝ) ∈ ys := by rw [Finset.mem_sort]; exact Finset.mem_insert_self _ _
  have h1y : (1 : ℝ) ∈ ys := by
    rw [Finset.mem_sort]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let Ix := Fin (xs.length - 1)
  let Iy := Fin (ys.length - 1)
  let xlo : Ix → ℝ := fun p ↦ xs[p.1]'(by omega)
  let xhi : Ix → ℝ := fun p ↦ xs[p.1 + 1]'(by omega)
  let ylo : Iy → ℝ := fun q ↦ ys[q.1]'(by omega)
  let yhi : Iy → ℝ := fun q ↦ ys[q.1 + 1]'(by omega)
  let E : Ix × Iy → Set (ℝ × ℝ) := fun g ↦
    Set.Ico (xlo g.1) (xhi g.1) ×ˢ Set.Ico (ylo g.2) (yhi g.2)
  let G : Finset (Ix × Iy) := s'.biUnion fun i ↦
    (Finset.univ.filter fun p : Ix ↦ a i ≤ xlo p ∧ xhi p ≤ b i) ×ˢ
      (Finset.univ.filter fun q : Iy ↦ c i ≤ ylo q ∧ yhi q ≤ d i)
  have hUnion_eq : (⋃ i ∈ s', Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i)) = ⋃ g ∈ G, E g := by
    have hrect_eq : ∀ i ∈ s', Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i) =
        ⋃ g ∈ (Finset.univ.filter fun p : Ix ↦ a i ≤ xlo p ∧ xhi p ≤ b i) ×ˢ
          (Finset.univ.filter fun q : Iy ↦ c i ≤ ylo q ∧ yhi q ≤ d i), E g := fun i hi ↦ by
      have ha_mem : a i ∈ xs := by
        rw [Finset.mem_sort]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
      have hb_mem : b i ∈ xs := by
        rw [Finset.mem_sort]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
      have hc_mem : c i ∈ ys := by
        rw [Finset.mem_sort]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
      have hd_mem : d i ∈ ys := by
        rw [Finset.mem_sort]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
      have hbd := hs'_bounds i hi
      have hgx := iUnion_Ico_eq_grid hxs_sorted (fun x hx ↦ (hPx_sub x hx).1)
        (fun x hx ↦ (hPx_sub x hx).2) h0x h1x ha_mem hb_mem hbd.2.1
      have hgy := iUnion_Ico_eq_grid hys_sorted (fun y hy ↦ (hPy_sub y hy).1)
        (fun y hy ↦ (hPy_sub y hy).2) h0y h1y hc_mem hd_mem hbd.2.2.2.2.1
      rw [hgx, hgy]
      ext ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_iUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop, E]
      constructor
      · rintro ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqy⟩⟩
        exact ⟨(p, q), ⟨hp, hq⟩, hpx, hqy⟩
      · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, hpx, hqy⟩
        exact ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqy⟩⟩
    ext p
    simp only [Set.mem_iUnion, G, Finset.mem_biUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, hp⟩
      rw [hrect_eq i hi] at hp
      rcases Set.mem_iUnion₂.mp hp with ⟨g, hg, hpg⟩
      exact ⟨g, ⟨i, hi, hg⟩, hpg⟩
    · rintro ⟨g, ⟨i, hi, hg⟩, hpg⟩
      refine ⟨i, hi, ?_⟩
      rw [hrect_eq i hi]
      exact Set.mem_biUnion hg hpg
  rw [hUnion_eq]
  have hx_bounds : ∀ p : Ix, 0 ≤ xlo p ∧ xlo p < xhi p ∧ xhi p ≤ 1 := fun p ↦ by
    have h0 := (hPx_sub (xlo p) (List.getElem_mem _)).1
    have h1 := (hPx_sub (xhi p) (List.getElem_mem _)).2
    have hlt : xlo p < xhi p := hxs_sorted.getElem_lt_getElem_of_lt (by omega)
    exact ⟨h0, hlt, h1⟩
  have hy_bounds : ∀ q : Iy, 0 ≤ ylo q ∧ ylo q < yhi q ∧ yhi q ≤ 1 := fun q ↦ by
    have h0 := (hPy_sub (ylo q) (List.getElem_mem _)).1
    have h1 := (hPy_sub (yhi q) (List.getElem_mem _)).2
    have hlt : ylo q < yhi q := hys_sorted.getElem_lt_getElem_of_lt (by omega)
    exact ⟨h0, hlt, h1⟩
  have hE_sub : ∀ g : Ix × Iy, E g ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro ⟨p, q⟩ z ⟨hz1, hz2⟩
    have hx := hx_bounds p
    have hy := hy_bounds q
    exact ⟨⟨hx.1.trans hz1.1, hz1.2.trans_le hx.2.2⟩,
      ⟨hy.1.trans hz2.1, hz2.2.le.trans hy.2.2⟩⟩
  have hE_disj : Set.PairwiseDisjoint (G : Set (Ix × Iy)) E := by
    rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    rcases (show p₁.1 ≠ p₂.1 ∨ q₁.1 ≠ q₂.1 by
        by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))) with
      hpne | hqne
    · rcases lt_or_gt_of_ne hpne with hlt | hgt
      · have hle : xhi p₁ ≤ xlo p₂ := by
          rcases eq_or_lt_of_le (by omega : p₁.1 + 1 ≤ p₂.1) with heq | hlt'
          · simp [xhi, xlo, heq]
          · exact (hxs_sorted.getElem_lt_getElem_of_lt hlt').le
        linarith [hx1.2, hx2.1]
      · have hle : xhi p₂ ≤ xlo p₁ := by
          rcases eq_or_lt_of_le (by omega : p₂.1 + 1 ≤ p₁.1) with heq | hlt'
          · simp [xhi, xlo, heq]
          · exact (hxs_sorted.getElem_lt_getElem_of_lt hlt').le
        linarith [hx1.1, hx2.2]
    · rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have hle : yhi q₁ ≤ ylo q₂ := by
          rcases eq_or_lt_of_le (by omega : q₁.1 + 1 ≤ q₂.1) with heq | hlt'
          · simp [yhi, ylo, heq]
          · exact (hys_sorted.getElem_lt_getElem_of_lt hlt').le
        linarith [hy1.2, hy2.1]
      · have hle : yhi q₂ ≤ ylo q₁ := by
          rcases eq_or_lt_of_le (by omega : q₂.1 + 1 ≤ q₁.1) with heq | hlt'
          · simp [yhi, ylo, heq]
          · exact (hys_sorted.getElem_lt_getElem_of_lt hlt').le
        linarith [hy1.1, hy2.2]
  have hvol : (MeasureTheory.volume (⋃ g ∈ G, E g)).toReal =
      ∑ g ∈ G, (xhi g.1 - xlo g.1) * (yhi g.2 - ylo g.2) := by
    have hmeas : ∀ g ∈ G, MeasurableSet (E g) := fun _ _ ↦
      MeasurableSet.prod measurableSet_Ico measurableSet_Ico
    rw [MeasureTheory.measure_biUnion_finset hE_disj hmeas]
    have hE_vol : ∀ g : Ix × Iy,
        MeasureTheory.volume (E g) =
          ENNReal.ofReal ((xhi g.1 - xlo g.1) * (yhi g.2 - ylo g.2)) := fun ⟨p, q⟩ ↦ by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (hx_bounds p).2.1.le)]
    simp_rw [hE_vol]
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun ⟨p, q⟩ _ ↦ ENNReal.toReal_ofReal ?_
    exact mul_nonneg (sub_nonneg.mpr (hx_bounds p).2.1.le) (sub_nonneg.mpr (hy_bounds q).2.1.le)
  obtain ⟨C₀, hC₀, hrect⟩ := exists_abs_card_balancedWordsInRegion_Ico_prod_Ico_sub_le
  let K_bad : ℕ := xs.length + ys.length
  let C_tot : ℝ := (G.card : ℝ) * (32 * C₀ + 768 * (K_bad : ℝ))
  refine Asymptotics.IsBigO.of_bound (C_tot + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  let Bad : Finset (List Bool) :=
    (Finset.univ : Finset Ix).biUnion (fun p ↦ balancedWordsInRegion n ({xlo p} ×ˢ Set.Icc 0 1)) ∪
      (Finset.univ : Finset Iy).biUnion (fun q ↦ balancedWordsInRegion n (Set.Ico 0 1 ×ˢ {ylo q}))
  have hBad_sub : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      balancedWordsInRegion n (E g₁) ∩ balancedWordsInRegion n (E g₂) ⊆ Bad := by
    rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ hne w hw
    have hne' : p₁.1 ≠ p₂.1 ∨ q₁.1 ≠ q₂.1 := by
      by_contra h; push Not at h; exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    rcases hne' with hpne | hqne
    · rcases lt_or_gt_of_ne hpne with hlt | hgt
      · have hle : xhi p₁ ≤ xlo p₂ := by
          rcases eq_or_lt_of_le (by omega : p₁.1 + 1 ≤ p₂.1) with heq | hlt'
          · simp [xhi, xlo, heq]
          · exact (hxs_sorted.getElem_lt_getElem_of_lt hlt').le
        have hx₀ : xlo p₂ ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨(hx_bounds p₂).1, (hx_bounds p₂).2.1.trans_le (hx_bounds p₂).2.2⟩
        have hsep := inter_balancedWordsInRegion_vertical_sep (hE_sub (p₁, q₁)) (hE_sub (p₂, q₂))
          hx₀ (fun z hz ↦ hz.1.2.le.trans hle) (fun z hz ↦ hz.1.1) hw
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ _, hsep⟩)
      · have hle : xhi p₂ ≤ xlo p₁ := by
          rcases eq_or_lt_of_le (by omega : p₂.1 + 1 ≤ p₁.1) with heq | hlt'
          · simp [xhi, xlo, heq]
          · exact (hxs_sorted.getElem_lt_getElem_of_lt hlt').le
        have hx₀ : xlo p₁ ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨(hx_bounds p₁).1, (hx_bounds p₁).2.1.trans_le (hx_bounds p₁).2.2⟩
        have hsep := inter_balancedWordsInRegion_vertical_sep (hE_sub (p₂, q₂)) (hE_sub (p₁, q₁))
          hx₀ (fun z hz ↦ hz.1.2.le.trans hle) (fun z hz ↦ hz.1.1)
          (by rw [Finset.inter_comm]; exact hw)
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ _, hsep⟩)
    · rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have hle : yhi q₁ ≤ ylo q₂ := by
          rcases eq_or_lt_of_le (by omega : q₁.1 + 1 ≤ q₂.1) with heq | hlt'
          · simp [yhi, ylo, heq]
          · exact (hys_sorted.getElem_lt_getElem_of_lt hlt').le
        have hy₀ : ylo q₂ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hy_bounds q₂).1, (hy_bounds q₂).2.1.le.trans (hy_bounds q₂).2.2⟩
        have hsep := inter_balancedWordsInRegion_horizontal_sep (hE_sub (p₁, q₁)) (hE_sub (p₂, q₂))
          hy₀ (fun z hz ↦ hz.2.2.le.trans hle) (fun z hz ↦ hz.2.1) hw
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q₂, Finset.mem_univ _, hsep⟩)
      · have hle : yhi q₂ ≤ ylo q₁ := by
          rcases eq_or_lt_of_le (by omega : q₂.1 + 1 ≤ q₁.1) with heq | hlt'
          · simp [yhi, ylo, heq]
          · exact (hys_sorted.getElem_lt_getElem_of_lt hlt').le
        have hy₀ : ylo q₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hy_bounds q₁).1, (hy_bounds q₁).2.1.le.trans (hy_bounds q₁).2.2⟩
        have hsep := inter_balancedWordsInRegion_horizontal_sep (hE_sub (p₂, q₂)) (hE_sub (p₁, q₁))
          hy₀ (fun z hz ↦ hz.2.2.le.trans hle) (fun z hz ↦ hz.2.1)
          (by rw [Finset.inter_comm]; exact hw)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_univ _, hsep⟩)
  have hBad_card : Bad.card ≤ K_bad * (3 * n ^ 2) := by
    have hline_v : n * (n + 1) / 2 + 1 ≤ 3 * n ^ 2 := by
      have hdiv : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
      nlinarith
    have hline_h : n + 1 ≤ 3 * n ^ 2 := by nlinarith
    have h1 : ((Finset.univ : Finset Ix).biUnion
        (fun p ↦ balancedWordsInRegion n ({xlo p} ×ˢ Set.Icc 0 1))).card ≤
        xs.length * (3 * n ^ 2) := by
      calc _ ≤ ∑ p : Ix, (balancedWordsInRegion n ({xlo p} ×ˢ Set.Icc 0 1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : Ix, (3 * n ^ 2) := Finset.sum_le_sum fun p _ ↦
            (card_balancedWordsInRegion_vertical_le n
              ⟨(hx_bounds p).1, (hx_bounds p).2.1.trans_le (hx_bounds p).2.2⟩).trans hline_v
        _ = (xs.length - 1) * (3 * n ^ 2) := by simp [Ix]
        _ ≤ xs.length * (3 * n ^ 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : ((Finset.univ : Finset Iy).biUnion
        (fun q ↦ balancedWordsInRegion n (Set.Ico 0 1 ×ˢ {ylo q}))).card ≤
        ys.length * (3 * n ^ 2) := by
      calc _ ≤ ∑ q : Iy, (balancedWordsInRegion n (Set.Ico 0 1 ×ˢ {ylo q})).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _q : Iy, (3 * n ^ 2) := Finset.sum_le_sum fun q _ ↦
            (card_balancedWordsInRegion_horizontal_le n
              ⟨(hy_bounds q).1, (hy_bounds q).2.1.le.trans (hy_bounds q).2.2⟩).trans hline_h
        _ = (ys.length - 1) * (3 * n ^ 2) := by simp [Iy]
        _ ≤ ys.length * (3 * n ^ 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    calc Bad.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ xs.length * (3 * n ^ 2) + ys.length * (3 * n ^ 2) := Nat.add_le_add h1 h2
      _ = K_bad * (3 * n ^ 2) := by dsimp [K_bad]; ring
  have hlog8 := one_le_eight_mul_log_cube hn
  have hlog32 := log_cube_le_thirtyTwo_rpow hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_nn : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlog_nn _)
  have hBad_rpow : (G.card : ℝ) * (Bad.card : ℝ) ≤
      (G.card : ℝ) * (768 * (K_bad : ℝ)) * (n : ℝ) ^ 2 *
        (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
    have h1 : (Bad.card : ℝ) ≤ 3 * (K_bad : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast (by linarith [hBad_card] : Bad.card ≤ 3 * K_bad * n ^ 2)
    have h2 : (Bad.card : ℝ) ≤ 24 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
      calc (Bad.card : ℝ) ≤ 3 * (K_bad : ℝ) * (n : ℝ) ^ 2 := h1
        _ = 3 * (K_bad : ℝ) * (n : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ 3 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (8 * (Real.log (n : ℝ)) ^ 3) := by gcongr
        _ = 24 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
    have h3 : (Bad.card : ℝ) ≤
        768 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
      calc (Bad.card : ℝ) ≤ 24 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := h2
        _ ≤ 24 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
            gcongr
        _ = 768 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring
    calc (G.card : ℝ) * (Bad.card : ℝ)
        ≤ (G.card : ℝ) *
            (768 * (K_bad : ℝ) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by gcongr
      _ = (G.card : ℝ) * (768 * (K_bad : ℝ)) * (n : ℝ) ^ 2 *
            (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring
  have hbi := abs_card_biUnion_sub_sum_le G (fun g ↦ balancedWordsInRegion n (E g)) Bad hBad_sub
  rw [← balancedWordsInRegion_biUnion] at hbi
  have hsum_bd :
      |∑ g ∈ G, ((balancedWordsInRegion n (E g)).card : ℝ) -
          (MeasureTheory.volume (⋃ g ∈ G, E g)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3| ≤
        (G.card : ℝ) * (32 * C₀) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
    rw [hvol, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ g ∈ G, |((balancedWordsInRegion n (E g)).card : ℝ) -
              (xhi g.1 - xlo g.1) * (yhi g.2 - ylo g.2) / Real.pi ^ 2 * (n : ℝ) ^ 3|
        ≤ ∑ _g ∈ G, 32 * C₀ * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          have hx := hx_bounds g.1
          have hy := hy_bounds g.2
          calc |((balancedWordsInRegion n (E g)).card : ℝ) -
                  (xhi g.1 - xlo g.1) * (yhi g.2 - ylo g.2) / Real.pi ^ 2 * (n : ℝ) ^ 3|
              ≤ C₀ * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 :=
                hrect n hn hx.1 hx.2.1.le hx.2.2 hy.1 hy.2.1.le hy.2.2
            _ ≤ C₀ * (n : ℝ) ^ 2 * (32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by gcongr
            _ = 32 * C₀ * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring
      _ = (G.card : ℝ) * (32 * C₀) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have htri := abs_sub_le
    ((balancedWordsInRegion n (⋃ g ∈ G, E g)).card : ℝ)
    (∑ g ∈ G, ((balancedWordsInRegion n (E g)).card : ℝ))
    ((MeasureTheory.volume (⋃ g ∈ G, E g)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow_nn]
  have hC_tot_eq : C_tot * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) =
      (G.card : ℝ) * (768 * (K_bad : ℝ)) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) +
        (G.card : ℝ) * (32 * C₀) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
    dsimp [C_tot]; ring
  have hle_plus : C_tot * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) ≤
      (C_tot + 1) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
    nlinarith [hrpow_nn]
  linarith [htri, hbi, hBad_rpow, hsum_bd, hC_tot_eq]

end FiniteUnionAsymptotics

end Papers.arxiv_2103_13619
