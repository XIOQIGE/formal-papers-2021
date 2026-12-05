module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Huicochea, Amanda Montejano,
   "Erd\H{o}s-Ginzburg-Ziv type generalizations for linear equations and linear inequalities in
   three variables", arXiv:2109.07539 (v1), https://arxiv.org/abs/2109.07539. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_07539.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact Two-Color and Zero-Sum Rado Numbers for Three-Variable Linear Inequalities

This module formalizes Section 2 of Mario Huicochea and Amanda Montejano,
*Erdős-Ginzburg-Ziv type generalizations for linear equations and linear inequalities in three
variables*, `arXiv:2109.07539v1`. For any strict linear inequality `L₃ : a x + b y + c z + d < 0`
over `ℕ+` with `a b c ≠ 0`, we determine `R(L₃, 2)` and `R(L₃, ℤ/3ℤ)` across all sign regimes of
`a ≤ b ≤ c` and `σ = a + b + c + d`, and deduce that every solvable `L₃` with `a b c ≠ 0` admits
an Erdős–Ginzburg–Ziv generalization.

## Main declarations

- `Papers.arxiv_2109_07539.neg_left_of_nonempty_ineqThreeSolSet`: necessity of `a < 0` when
  `a ≤ b ≤ c`, `0 ≤ a + b + c + d`, and `L₃` is solvable over `ℕ+`.
- `Papers.arxiv_2109_07539.chiOneColoring`, `Papers.arxiv_2109_07539.chiTwoColoring`:
  threshold `2`-colorings `χ₁` and `χ₂` witnessing the lower bounds in Cases 2 and 3.
- `Papers.arxiv_2109_07539.radoNumber_and_zeroSumRadoNumber_ineqThree`: four-branch closed-form
  determination of `R(L₃, 2) = R(L₃, ℤ/3ℤ)`.
- `Papers.arxiv_2109_07539.admitsEGZ_ineqThree`: coordinate-free EGZ generalization for every
  solvable strict linear inequality `a x + b y + c z + d < 0` with `a b c ≠ 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.07539v1`), Section 2
(``, `main.tex:125-285`):
- `main.tex:153`: `ineqThreeSolSet_eq_empty_of_nonneg`, `neg_left_of_nonempty_ineqThreeSolSet`,
  `radoNumber_and_zeroSumRadoNumber_ineqThree_of_sum_lt_zero`.
- `main.tex:156-166`, ``: `case_one_diag_lt_zero`,
  `radoNumber_and_zeroSumRadoNumber_ineqThree_of_all_neg`.
- `main.tex:169-219`, ``–``, ``,
  ``: `one_lt_psiStep_one_and_le_iter`, `chiOneColoring`,
  `case_two_color_zero_nonneg`, `case_two_color_one_nonneg`, `case_two_le_radoNumber_two`,
  `case_two_first_step_lt_zero`, `case_two_second_step_lt_zero`,
  `case_two_zeroSumRadoNumber_three_le`,
  `radoNumber_and_zeroSumRadoNumber_ineqThree_of_two_neg_one_pos`.
- `main.tex:223-275`, ``–``, ``,
  ``: `one_lt_phiStep_one_and_le_iter`, `chiTwoColoring`,
  `case_three_color_zero_nonneg`, `case_three_color_one_nonneg`, `case_three_le_radoNumber_two`,
  `case_three_first_step_lt_zero`, `case_three_second_step_lt_zero`,
  `case_three_zeroSumRadoNumber_three_le`,
  `radoNumber_and_zeroSumRadoNumber_ineqThree_of_one_neg_two_pos`.
- `` (`main.tex:141-150`): `radoNumber_and_zeroSumRadoNumber_ineqThree`.
- `` (`main.tex:279-283`): `admitsEGZ_ineqThree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07539

open Combinatorics

/-! ### 1. Shared Floor, Interval, and Three-Color Normalization Helpers -/

private lemma two_le_floor_div_neg_add_one {A B : ℤ} (hA : A < 0) (hAB : 0 ≤ A + B) :
    2 ≤ ⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ + 1 := by
  have hpos : (0 : ℚ) < ((-A : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 < -A)
  have hle : ((-A : ℤ) : ℚ) ≤ (B : ℚ) := by exact_mod_cast (by omega : -A ≤ B)
  have hfl : 1 ≤ ⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ :=
    Int.le_floor.mpr (by simpa using (one_le_div hpos).mpr hle)
  omega

private lemma coe_le_radoNumber_of_not_hasMonoSolAt_pred {S : Set (Fin 3 → ℕ+)} {r n : ℕ}
    (hn : 1 ≤ n) (hnot : ¬ HasMonoSolAt S r (n - 1)) :
    (n : ℕ∞) ≤ radoNumber S r := by
  have hlt : ((n - 1 : ℕ) : ℕ∞) < radoNumber S r := lt_radoNumber_iff.mpr hnot
  cases h : radoNumber S r with
  | top => exact le_top
  | coe m =>
    rw [h] at hlt
    exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)

private lemma eq_coe_of_le_radoNumber_two_and_zeroSumRadoNumber_three_le
    {S : Set (Fin 3 → ℕ+)} {n : ℕ}
    (hlo : (n : ℕ∞) ≤ radoNumber S 2) (hhi : zeroSumRadoNumber S 3 ≤ (n : ℕ∞)) :
    radoNumber S 2 = (n : ℕ∞) ∧ zeroSumRadoNumber S 3 = (n : ℕ∞) := by
  have hchain := (radoNumber_two_le_zeroSumRadoNumber_three_and_le_three S).1
  exact ⟨le_antisymm (hchain.trans hhi) hlo, le_antisymm hhi (hlo.trans hchain)⟩

private lemma ite_zero_one_eq_zero_iff (P : Prop) [Decidable P] :
    (if P then (0 : Fin 2) else 1) = 0 ↔ P := by
  by_cases h : P <;> simp [h]

private lemma ite_zero_one_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (0 : Fin 2) else 1) = 1 ↔ ¬ P := by
  by_cases h : P <;> simp [h]

private lemma isZeroSumTuple_three_of_two_val {α : Type*} {χ : α → Fin 3} {u v : α}
    {x : Fin 3 → α} (hx : ∀ i : Fin 3, x i = u ∨ x i = v) (huv : χ u = χ v) :
    IsZeroSumTuple 3 χ x := by
  refine IsZeroSumTuple.of_isMonoTuple (by decide) (isMonoTuple_iff.mpr ⟨χ u, fun i ↦ ?_⟩)
  exact (hx i).elim (congrArg χ) fun hiv ↦ (congrArg χ hiv).trans huv.symm

private lemma hasZeroSumSolAt_three_of_four_triples {S : Set (Fin 3 → ℕ+)} {n : ℕ} (hn : 1 ≤ n)
    {p q r : {m : ℕ // 1 ≤ m ∧ m ≤ n}}
    {xInit xZero xOne : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ n}}
    (hInitMem : toPNatVec xInit ∈ S) (hInitVal : ∀ i, xInit i = p ∨ xInit i = q)
    (hZeroMem : toPNatVec xZero ∈ S) (hZeroVal : ∀ i, xZero i = p ∨ xZero i = r)
    (hOneMem : toPNatVec xOne ∈ S) (hOneVal : ∀ i, xOne i = q ∨ xOne i = r)
    (hTwoMem : toPNatVec ![r, q, p] ∈ S) :
    HasZeroSumSolAt S 3 n := by
  rw [hasZeroSumSolAt_iff]
  refine ⟨hn, fun χ ↦ ?_⟩
  by_cases hpq : χ p = χ q
  · exact ⟨xInit, hInitMem, isZeroSumTuple_three_of_two_val hInitVal hpq⟩
  · obtain ⟨σ, hσp, hσq, hσiff⟩ := exists_equiv_fin_three_preserving_isZeroSumTuple χ hpq
    match hσr : σ (χ r) with
    | 0 =>
      exact ⟨xZero, hZeroMem,
        (hσiff xZero).mp (isZeroSumTuple_three_of_two_val hZeroVal (hσp.trans hσr.symm))⟩
    | 1 =>
      exact ⟨xOne, hOneMem,
        (hσiff xOne).mp (isZeroSumTuple_three_of_two_val hOneVal (hσq.trans hσr.symm))⟩
    | 2 =>
      refine ⟨![r, q, p], hTwoMem, (hσiff ![r, q, p]).mp ?_⟩
      rw [isZeroSumTuple_iff, Fin.sum_univ_three]
      change ((σ (χ r)).1 + (σ (χ q)).1 + (σ (χ p)).1) % 3 = 0
      rw [hσr, hσq, hσp]; decide

/-! ### 2. Sign Necessity and Branch 0 (`a + b + c + d < 0`) -/

/-- When `0 ≤ a`, `0 ≤ b`, `0 ≤ c`, and `0 ≤ a + b + c + d`, the strict inequality
`a x + b y + c z + d < 0` has no positive-integer solutions. -/
theorem ineqThreeSolSet_eq_empty_of_nonneg {a b c d : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hσ : 0 ≤ a + b + c + d) :
    ineqThreeSolSet a b c d = ∅ := by
  ext x
  rw [mem_ineqThreeSolSet_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_lt]
  have hx0 : (1 : ℤ) ≤ ((x 0 : ℕ) : ℤ) := by exact_mod_cast (x 0).2
  have hx1 : (1 : ℤ) ≤ ((x 1 : ℕ) : ℤ) := by exact_mod_cast (x 1).2
  have hx2 : (1 : ℤ) ≤ ((x 2 : ℕ) : ℤ) := by exact_mod_cast (x 2).2
  linarith [mul_le_mul_of_nonneg_left hx0 ha, mul_le_mul_of_nonneg_left hx1 hb,
    mul_le_mul_of_nonneg_left hx2 hc]

/-- If `a ≤ b ≤ c`, `0 ≤ a + b + c + d`, and `ineqThreeSolSet a b c d` is nonempty, then the
smallest coefficient `a` is strictly negative. -/
theorem neg_left_of_nonempty_ineqThreeSolSet {a b c d : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) (hσ : 0 ≤ a + b + c + d)
    (hsol : (ineqThreeSolSet a b c d).Nonempty) :
    a < 0 := by
  by_contra hna
  have ha : 0 ≤ a := not_lt.mp hna
  exact hsol.ne_empty
    (ineqThreeSolSet_eq_empty_of_nonneg ha (ha.trans hab) ((ha.trans hab).trans hbc) hσ)

/-- When `a + b + c + d < 0`, `(1, 1, 1)` solves `a x + b y + c z + d < 0`, so both `R(L₃, 2)` and
`R(L₃, ℤ/3ℤ)` equal `1`. -/
theorem radoNumber_and_zeroSumRadoNumber_ineqThree_of_sum_lt_zero {a b c d : ℤ}
    (hσ : a + b + c + d < 0) :
    radoNumber (ineqThreeSolSet a b c d) 2 = 1 ∧
      zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 = 1 := by
  let u : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 1} := fun _ ↦ ⟨1, le_rfl, le_rfl⟩
  have hu : toPNatVec u ∈ ineqThreeSolSet a b c d := by
    rw [toPNatVec_mem_ineqThreeSolSet_iff]; change a * 1 + b * 1 + c * 1 + d < 0; linarith
  have hmono : HasMonoSolAt (ineqThreeSolSet a b c d) 2 1 :=
    hasMonoSolAt_iff.mpr ⟨le_rfl, fun χ ↦ ⟨u, hu, IsMonoTuple.const χ ⟨1, le_rfl, le_rfl⟩⟩⟩
  have hzero : HasZeroSumSolAt (ineqThreeSolSet a b c d) 3 1 :=
    hasZeroSumSolAt_iff.mpr ⟨le_rfl, fun χ ↦ ⟨u, hu,
      IsZeroSumTuple.of_isMonoTuple (by decide) (IsMonoTuple.const χ ⟨1, le_rfl, le_rfl⟩)⟩⟩
  exact ⟨radoNumber_eq_one_iff.mpr hmono, zeroSumRadoNumber_eq_one_iff.mpr hzero⟩

/-! ### 3. Case 1 (`0 ≤ a + b + c + d` and `a ≤ b ≤ c < 0`) -/

/-- Diagonal solution and sub-threshold exclusion in Case 1: for `a ≤ b ≤ c < 0` and
`k₀ = ⌊d / (-a - b - c)⌋ + 1`, `(k₀, k₀, k₀)` solves `L₃` while `0 ≤ a x + b y + c z + d` whenever
`x, y, z ≤ k₀ - 1`. -/
theorem case_one_diag_lt_zero {a b c d : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 0) :
    let k₀ := ⌊(d : ℚ) / ((-a - b - c : ℤ) : ℚ)⌋ + 1
    a * k₀ + b * k₀ + c * k₀ + d < 0 ∧
      ∀ {x y z : ℤ}, x ≤ k₀ - 1 → y ≤ k₀ - 1 → z ≤ k₀ - 1 →
        0 ≤ a * x + b * y + c * z + d := by
  intro k₀
  have hA : a + b + c < 0 := by omega
  have hneg : (-(a + b + c) : ℤ) = -a - b - c := by omega
  have hlt := remark_floor_neg_mul_lt_zero (B := d) hA
  have hge := remark_zero_le_floor_neg_mul (B := d) hA
  rw [hneg] at hlt hge
  refine ⟨by dsimp [k₀]; linarith, fun {x y z} hx hy hz ↦ ?_⟩
  have hcx : a * (k₀ - 1) ≤ a * x := mul_le_mul_of_nonpos_left hx (by omega)
  have hcy : b * (k₀ - 1) ≤ b * y := mul_le_mul_of_nonpos_left hy (by omega)
  have hcz : c * (k₀ - 1) ≤ c * z := mul_le_mul_of_nonpos_left hz hc.le
  dsimp [k₀] at hcx hcy hcz
  linarith

/-- Exact determination of `R(L₃, 2)` and `R(L₃, ℤ/3ℤ)` in Case 1 (`0 ≤ a + b + c + d` and
`a ≤ b ≤ c < 0`). -/
theorem radoNumber_and_zeroSumRadoNumber_ineqThree_of_all_neg {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 0) :
    let k₀ := ⌊(d : ℚ) / ((-a - b - c : ℤ) : ℚ)⌋ + 1
    2 ≤ k₀ ∧
      radoNumber (ineqThreeSolSet a b c d) 2 = (k₀.toNat : ℕ∞) ∧
      zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 = (k₀.toNat : ℕ∞) := by
  intro k₀
  have hA : a + b + c < 0 := by omega
  have hneg : (-(a + b + c) : ℤ) = -a - b - c := by omega
  have hk₀ : 2 ≤ k₀ := by
    have h2 := two_le_floor_div_neg_add_one (A := a + b + c) (B := d) hA (by omega)
    rwa [hneg] at h2
  obtain ⟨hdiag, hsub⟩ := case_one_diag_lt_zero (d := d) hab hbc hc
  have hn1 : 1 ≤ k₀.toNat := by omega
  have hnk₀ : (k₀.toNat : ℤ) = k₀ := Int.toNat_of_nonneg (by omega)
  have hnot : ¬ HasMonoSolAt (ineqThreeSolSet a b c d) 2 (k₀.toNat - 1) := fun hm ↦ by
    obtain ⟨u, huS, -⟩ := (hasMonoSolAt_iff.mp hm).2 fun _ ↦ 0
    rw [toPNatVec_mem_ineqThreeSolSet_iff] at huS
    have hu : ∀ i : Fin 3, ((u i).1 : ℤ) ≤ k₀ - 1 := fun i ↦ by have := (u i).2.2; omega
    linarith [hsub (hu 0) (hu 1) (hu 2)]
  have hzero : HasZeroSumSolAt (ineqThreeSolSet a b c d) 3 k₀.toNat := by
    let v : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ k₀.toNat} := fun _ ↦ ⟨k₀.toNat, hn1, le_rfl⟩
    have hvS : toPNatVec v ∈ ineqThreeSolSet a b c d := by
      rw [toPNatVec_mem_ineqThreeSolSet_iff]
      change a * (k₀.toNat : ℤ) + b * (k₀.toNat : ℤ) + c * (k₀.toNat : ℤ) + d < 0
      rwa [hnk₀]
    exact hasZeroSumSolAt_iff.mpr ⟨hn1, fun χ ↦ ⟨v, hvS,
      IsZeroSumTuple.of_isMonoTuple (by decide) (IsMonoTuple.const χ ⟨k₀.toNat, hn1, le_rfl⟩)⟩⟩
  exact ⟨hk₀, eq_coe_of_le_radoNumber_two_and_zeroSumRadoNumber_three_le
    (coe_le_radoNumber_of_not_hasMonoSolAt_pred hn1 hnot) (zeroSumRadoNumber_le_iff.mpr hzero)⟩

/-! ### 4. Case 2 (`0 ≤ a + b + c + d` and `a ≤ b < 0 < c`) -/

/-- Step ordering `1 < ψ(1) ≤ ψ(ψ(1))` in Case 2 (`0 ≤ a + b + c + d` and `a ≤ b < 0 < c`). -/
theorem one_lt_psiStep_one_and_le_iter {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hab : a ≤ b) (hb : b < 0) (hc : 0 < c) :
    1 < psiStep a b c d 1 ∧ psiStep a b c d 1 ≤ psiStep a b c d (psiStep a b c d 1) := by
  have hA : a + b < 0 := by omega
  have hneg : (-(a + b) : ℤ) = -a - b := by omega
  have hk₁ : 1 < psiStep a b c d 1 := by
    have h2 := two_le_floor_div_neg_add_one (A := a + b) (B := c + d) hA (by omega)
    rw [hneg] at h2; rw [psiStep_def, mul_one]; omega
  exact ⟨hk₁, psiStep_mono hA hc.le hk₁.le⟩

/-- Threshold `2`-coloring `χ₁` of `{1, ..., ψ(ψ(1)) - 1}` assigning color `0` below `ψ(1)` and
color `1` from `ψ(1)` upward. -/
noncomputable def chiOneColoring (a b c d : ℤ)
    (x : {m : ℕ // 1 ≤ m ∧ m ≤ (psiStep a b c d (psiStep a b c d 1)).toNat - 1}) : Fin 2 :=
  if (x.1 : ℤ) < psiStep a b c d 1 then 0 else 1

/-- Definitional unfolding of `chiOneColoring`. -/
lemma chiOneColoring_def (a b c d : ℤ)
    (x : {m : ℕ // 1 ≤ m ∧ m ≤ (psiStep a b c d (psiStep a b c d 1)).toNat - 1}) :
    chiOneColoring a b c d x = if (x.1 : ℤ) < psiStep a b c d 1 then 0 else 1 := by rfl

/-- Color-`0` exclusion bound in Case 2: if `x, y ≤ ψ(1) - 1` and `1 ≤ z`, then
`0 ≤ a x + b y + c z + d`. -/
theorem case_two_color_zero_nonneg {a b c d x y z : ℤ}
    (hab : a ≤ b) (hb : b < 0) (hc : 0 < c)
    (hx : x ≤ psiStep a b c d 1 - 1) (hy : y ≤ psiStep a b c d 1 - 1) (hz : 1 ≤ z) :
    0 ≤ a * x + b * y + c * z + d := by
  have hA : a + b < 0 := by omega
  have hneg : (-(a + b) : ℤ) = -a - b := by omega
  have hge := remark_zero_le_floor_neg_mul (A := a + b) (B := c + d) hA
  rw [hneg] at hge
  have hk₁ : psiStep a b c d 1 - 1 = ⌊((c + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ := by
    rw [psiStep_def, mul_one]; omega
  have hax : a * (psiStep a b c d 1 - 1) ≤ a * x := mul_le_mul_of_nonpos_left hx (by omega)
  have hby : b * (psiStep a b c d 1 - 1) ≤ b * y := mul_le_mul_of_nonpos_left hy hb.le
  have hcz : c ≤ c * z := by simpa using mul_le_mul_of_nonneg_left hz hc.le
  rw [hk₁] at hax hby; linarith

/-- Color-`1` exclusion bound in Case 2: if `x, y ≤ ψ(ψ(1)) - 1` and `ψ(1) ≤ z`, then
`0 ≤ a x + b y + c z + d`. -/
theorem case_two_color_one_nonneg {a b c d x y z : ℤ}
    (hab : a ≤ b) (hb : b < 0) (hc : 0 < c)
    (hx : x ≤ psiStep a b c d (psiStep a b c d 1) - 1)
    (hy : y ≤ psiStep a b c d (psiStep a b c d 1) - 1)
    (hz : psiStep a b c d 1 ≤ z) :
    0 ≤ a * x + b * y + c * z + d := by
  set k₁ := psiStep a b c d 1
  have hA : a + b < 0 := by omega
  have hneg : (-(a + b) : ℤ) = -a - b := by omega
  have hge := remark_zero_le_floor_neg_mul (A := a + b) (B := c * k₁ + d) hA
  rw [hneg] at hge
  have hk₂ : psiStep a b c d k₁ - 1 = ⌊((c * k₁ + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ := by
    rw [psiStep_def]; omega
  have hax : a * (psiStep a b c d k₁ - 1) ≤ a * x := mul_le_mul_of_nonpos_left hx (by omega)
  have hby : b * (psiStep a b c d k₁ - 1) ≤ b * y := mul_le_mul_of_nonpos_left hy hb.le
  have hcz : c * k₁ ≤ c * z := mul_le_mul_of_nonneg_left hz hc.le
  rw [hk₂] at hax hby; linarith

/-- Lower bound `ψ(ψ(1)) ≤ R(L₃, 2)` in Case 2 witnessed by `chiOneColoring`. -/
theorem case_two_le_radoNumber_two {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hab : a ≤ b) (hb : b < 0) (hc : 0 < c) :
    ((psiStep a b c d (psiStep a b c d 1)).toNat : ℕ∞) ≤
      radoNumber (ineqThreeSolSet a b c d) 2 := by
  obtain ⟨hk₁, hk₁₂⟩ := one_lt_psiStep_one_and_le_iter hσ hab hb hc
  set k₁ := psiStep a b c d 1
  set k₂ := psiStep a b c d k₁
  refine coe_le_radoNumber_of_not_hasMonoSolAt_pred (by omega) fun hm ↦ ?_
  obtain ⟨u, huS, humono⟩ := (hasMonoSolAt_iff.mp hm).2 (chiOneColoring a b c d)
  rw [toPNatVec_mem_ineqThreeSolSet_iff] at huS
  obtain ⟨col, hcol⟩ := isMonoTuple_iff.mp humono
  fin_cases col
  · have hlt_i : ∀ i : Fin 3, ((u i).1 : ℤ) ≤ k₁ - 1 := fun i ↦ by
      have hi := hcol i; rw [chiOneColoring_def] at hi
      have hlt := (ite_zero_one_eq_zero_iff _).mp hi; omega
    have hz1 : (1 : ℤ) ≤ ((u 2).1 : ℤ) := by exact_mod_cast (u 2).2.1
    linarith [case_two_color_zero_nonneg (d := d) hab hb hc (hlt_i 0) (hlt_i 1) hz1]
  · have hge_i : ∀ i : Fin 3, k₁ ≤ ((u i).1 : ℤ) ∧ ((u i).1 : ℤ) ≤ k₂ - 1 := fun i ↦ by
      have hi := hcol i; rw [chiOneColoring_def] at hi
      have hge := (ite_zero_one_eq_one_iff _).mp hi
      exact ⟨by omega, by have := (u i).2.2; omega⟩
    linarith [case_two_color_one_nonneg (d := d) hab hb hc (hge_i 0).2 (hge_i 1).2 (hge_i 2).1]

/-- First forcing inequality in Case 2: `a k₁ + b k₁ + c + d < 0` for `k₁ = ψ(1)`. -/
theorem case_two_first_step_lt_zero {a b c d : ℤ} (hab : a ≤ b) (hb : b < 0) :
    a * psiStep a b c d 1 + b * psiStep a b c d 1 + c + d < 0 := by
  have hA : a + b < 0 := by omega
  have hneg : (-(a + b) : ℤ) = -a - b := by omega
  have hlt := remark_floor_neg_mul_lt_zero (A := a + b) (B := c + d) hA
  rw [hneg] at hlt; rw [psiStep_def, mul_one]; linarith

/-- Second forcing inequality in Case 2: `a k₂ + b k₂ + c k₁ + d < 0` for `k₁ = ψ(1)` and
`k₂ = ψ(k₁)`. -/
theorem case_two_second_step_lt_zero {a b c d : ℤ} (hab : a ≤ b) (hb : b < 0) :
    let k₁ := psiStep a b c d 1
    let k₂ := psiStep a b c d k₁
    a * k₂ + b * k₂ + c * k₁ + d < 0 := by
  intro k₁ k₂
  have hA : a + b < 0 := by omega
  have hneg : (-(a + b) : ℤ) = -a - b := by omega
  have hlt := remark_floor_neg_mul_lt_zero (A := a + b) (B := c * k₁ + d) hA
  rw [hneg] at hlt
  have hk₂ : k₂ = ⌊((c * k₁ + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1 := psiStep_def a b c d k₁
  rw [hk₂]; linarith

/-- Upper bound `R(L₃, ℤ/3ℤ) ≤ ψ(ψ(1))` in Case 2 via `(k₁, k₁, 1)`, `(k₂, k₂, 1)`,
`(k₂, k₂, k₁)`, and `(k₂, k₁, 1)`. -/
theorem case_two_zeroSumRadoNumber_three_le {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hab : a ≤ b) (hb : b < 0) (hc : 0 < c) :
    zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 ≤
      ((psiStep a b c d (psiStep a b c d 1)).toNat : ℕ∞) := by
  obtain ⟨hk₁, hk₁₂⟩ := one_lt_psiStep_one_and_le_iter hσ hab hb hc
  set k₁ := psiStep a b c d 1
  set k₂ := psiStep a b c d k₁
  have hn1 : 1 ≤ k₂.toNat := by omega
  let p : {m : ℕ // 1 ≤ m ∧ m ≤ k₂.toNat} := ⟨1, le_rfl, by omega⟩
  let q : {m : ℕ // 1 ≤ m ∧ m ≤ k₂.toNat} := ⟨k₁.toNat, by omega, by omega⟩
  let r : {m : ℕ // 1 ≤ m ∧ m ≤ k₂.toNat} := ⟨k₂.toNat, hn1, le_rfl⟩
  have hqp : (q.1 : ℤ) = k₁ := Int.toNat_of_nonneg (by omega)
  have hrp : (r.1 : ℤ) = k₂ := Int.toNat_of_nonneg (by omega)
  have heq1 := case_two_first_step_lt_zero (c := c) (d := d) hab hb
  have heq2 := case_two_second_step_lt_zero (c := c) (d := d) hab hb
  refine zeroSumRadoNumber_le_iff.mpr
    (hasZeroSumSolAt_three_of_four_triples hn1 (p := p) (q := q) (r := r)
      (xInit := ![q, q, p]) (xZero := ![r, r, p]) (xOne := ![r, r, q]) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (q.1 : ℤ) + b * (q.1 : ℤ) + c * 1 + d < 0; rw [hqp]; linarith
  · intro i; fin_cases i <;> simp
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (r.1 : ℤ) + b * (r.1 : ℤ) + c * 1 + d < 0
    have hck : c * 1 ≤ c * k₁ := mul_le_mul_of_nonneg_left hk₁.le hc.le
    rw [hrp]; linarith
  · intro i; fin_cases i <;> simp
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (r.1 : ℤ) + b * (r.1 : ℤ) + c * (q.1 : ℤ) + d < 0; rw [hrp, hqp]; exact heq2
  · intro i; fin_cases i <;> simp
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (r.1 : ℤ) + b * (q.1 : ℤ) + c * 1 + d < 0
    have hak : a * k₂ ≤ a * k₁ := mul_le_mul_of_nonpos_left hk₁₂ (by omega)
    rw [hrp, hqp]; linarith

/-- Exact determination of `R(L₃, 2)` and `R(L₃, ℤ/3ℤ)` in Case 2 (`0 ≤ a + b + c + d` and
`a ≤ b < 0 < c`). -/
theorem radoNumber_and_zeroSumRadoNumber_ineqThree_of_two_neg_one_pos {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hab : a ≤ b) (hb : b < 0) (hc : 0 < c) :
    let k₂ := psiStep a b c d (psiStep a b c d 1)
    2 ≤ k₂ ∧
      radoNumber (ineqThreeSolSet a b c d) 2 = (k₂.toNat : ℕ∞) ∧
      zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 = (k₂.toNat : ℕ∞) := by
  obtain ⟨hk₁, hk₁₂⟩ := one_lt_psiStep_one_and_le_iter hσ hab hb hc
  exact ⟨by omega, eq_coe_of_le_radoNumber_two_and_zeroSumRadoNumber_three_le
    (case_two_le_radoNumber_two hσ hab hb hc)
    (case_two_zeroSumRadoNumber_three_le hσ hab hb hc)⟩

/-! ### 5. Case 3 (`0 ≤ a + b + c + d` and `a < 0 < b ≤ c`) -/

/-- Step ordering `1 < φ(1) ≤ φ(φ(1))` in Case 3 (`0 ≤ a + b + c + d` and `a < 0 < b ≤ c`). -/
theorem one_lt_phiStep_one_and_le_iter {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c) :
    1 < phiStep a b c d 1 ∧ phiStep a b c d 1 ≤ phiStep a b c d (phiStep a b c d 1) := by
  have hk₃ : 1 < phiStep a b c d 1 := by
    have h2 := two_le_floor_div_neg_add_one (A := a) (B := b + c + d) ha (by omega)
    rw [phiStep_def, mul_one]; omega
  exact ⟨hk₃, phiStep_mono ha (by omega) hk₃.le⟩

/-- Threshold `2`-coloring `χ₂` of `{1, ..., φ(φ(1)) - 1}` assigning color `0` below `φ(1)` and
color `1` from `φ(1)` upward. -/
noncomputable def chiTwoColoring (a b c d : ℤ)
    (x : {m : ℕ // 1 ≤ m ∧ m ≤ (phiStep a b c d (phiStep a b c d 1)).toNat - 1}) : Fin 2 :=
  if (x.1 : ℤ) < phiStep a b c d 1 then 0 else 1

/-- Definitional unfolding of `chiTwoColoring`. -/
lemma chiTwoColoring_def (a b c d : ℤ)
    (x : {m : ℕ // 1 ≤ m ∧ m ≤ (phiStep a b c d (phiStep a b c d 1)).toNat - 1}) :
    chiTwoColoring a b c d x = if (x.1 : ℤ) < phiStep a b c d 1 then 0 else 1 := by rfl

/-- Color-`0` exclusion bound in Case 3: if `x ≤ φ(1) - 1` and `1 ≤ y, z`, then
`0 ≤ a x + b y + c z + d`. -/
theorem case_three_color_zero_nonneg {a b c d x y z : ℤ}
    (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c)
    (hx : x ≤ phiStep a b c d 1 - 1) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    0 ≤ a * x + b * y + c * z + d := by
  have hge := remark_zero_le_floor_neg_mul (A := a) (B := b + c + d) ha
  have hk₃ : phiStep a b c d 1 - 1 = ⌊((b + c + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ := by
    rw [phiStep_def, mul_one]; omega
  have hax : a * (phiStep a b c d 1 - 1) ≤ a * x := mul_le_mul_of_nonpos_left hx ha.le
  have hby : b ≤ b * y := by simpa using mul_le_mul_of_nonneg_left hy hb.le
  have hcz : c ≤ c * z := by simpa using mul_le_mul_of_nonneg_left hz (hb.le.trans hbc)
  rw [hk₃] at hax; linarith

/-- Color-`1` exclusion bound in Case 3: if `x ≤ φ(φ(1)) - 1` and `φ(1) ≤ y, z`, then
`0 ≤ a x + b y + c z + d`. -/
theorem case_three_color_one_nonneg {a b c d x y z : ℤ}
    (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c)
    (hx : x ≤ phiStep a b c d (phiStep a b c d 1) - 1)
    (hy : phiStep a b c d 1 ≤ y) (hz : phiStep a b c d 1 ≤ z) :
    0 ≤ a * x + b * y + c * z + d := by
  set k₃ := phiStep a b c d 1
  have hge := remark_zero_le_floor_neg_mul (A := a) (B := (b + c) * k₃ + d) ha
  have hk₄ : phiStep a b c d k₃ - 1 = ⌊(((b + c) * k₃ + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ := by
    rw [phiStep_def]; omega
  have hax : a * (phiStep a b c d k₃ - 1) ≤ a * x := mul_le_mul_of_nonpos_left hx ha.le
  have hby : b * k₃ ≤ b * y := mul_le_mul_of_nonneg_left hy hb.le
  have hcz : c * k₃ ≤ c * z := mul_le_mul_of_nonneg_left hz (hb.le.trans hbc)
  rw [hk₄] at hax; linarith

/-- Lower bound `φ(φ(1)) ≤ R(L₃, 2)` in Case 3 witnessed by `chiTwoColoring`. -/
theorem case_three_le_radoNumber_two {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c) :
    ((phiStep a b c d (phiStep a b c d 1)).toNat : ℕ∞) ≤
      radoNumber (ineqThreeSolSet a b c d) 2 := by
  obtain ⟨hk₃, hk₃₄⟩ := one_lt_phiStep_one_and_le_iter hσ ha hb hbc
  set k₃ := phiStep a b c d 1
  set k₄ := phiStep a b c d k₃
  refine coe_le_radoNumber_of_not_hasMonoSolAt_pred (by omega) fun hm ↦ ?_
  obtain ⟨u, huS, humono⟩ := (hasMonoSolAt_iff.mp hm).2 (chiTwoColoring a b c d)
  rw [toPNatVec_mem_ineqThreeSolSet_iff] at huS
  obtain ⟨col, hcol⟩ := isMonoTuple_iff.mp humono
  fin_cases col
  · have hlt0 : ((u 0).1 : ℤ) ≤ k₃ - 1 := by
      have h0 := hcol 0; rw [chiTwoColoring_def] at h0
      have hlt := (ite_zero_one_eq_zero_iff _).mp h0; omega
    have hy1 : (1 : ℤ) ≤ ((u 1).1 : ℤ) := by exact_mod_cast (u 1).2.1
    have hz1 : (1 : ℤ) ≤ ((u 2).1 : ℤ) := by exact_mod_cast (u 2).2.1
    linarith [case_three_color_zero_nonneg (d := d) ha hb hbc hlt0 hy1 hz1]
  · have hge_i : ∀ i : Fin 3, k₃ ≤ ((u i).1 : ℤ) ∧ ((u i).1 : ℤ) ≤ k₄ - 1 := fun i ↦ by
      have hi := hcol i; rw [chiTwoColoring_def] at hi
      have hge := (ite_zero_one_eq_one_iff _).mp hi
      exact ⟨by omega, by have := (u i).2.2; omega⟩
    linarith [case_three_color_one_nonneg (d := d) ha hb hbc (hge_i 0).2 (hge_i 1).1 (hge_i 2).1]

/-- First forcing inequality in Case 3: `a k₃ + b + c + d < 0` for `k₃ = φ(1)`. -/
theorem case_three_first_step_lt_zero {a b c d : ℤ} (ha : a < 0) :
    a * phiStep a b c d 1 + b + c + d < 0 := by
  have hlt := remark_floor_neg_mul_lt_zero (A := a) (B := b + c + d) ha
  rw [phiStep_def, mul_one]; linarith

/-- Second forcing inequality in Case 3: `a k₄ + b k₃ + c k₃ + d < 0` for `k₃ = φ(1)` and
`k₄ = φ(k₃)`. -/
theorem case_three_second_step_lt_zero {a b c d : ℤ} (ha : a < 0) :
    let k₃ := phiStep a b c d 1
    let k₄ := phiStep a b c d k₃
    a * k₄ + b * k₃ + c * k₃ + d < 0 := by
  intro k₃ k₄
  have hlt := remark_floor_neg_mul_lt_zero (A := a) (B := (b + c) * k₃ + d) ha
  have hk₄ : k₄ = ⌊(((b + c) * k₃ + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1 := phiStep_def a b c d k₃
  rw [hk₄]; linarith

/-- Upper bound `R(L₃, ℤ/3ℤ) ≤ φ(φ(1))` in Case 3 via `(k₃, 1, 1)`, `(k₄, 1, 1)`,
`(k₄, k₃, k₃)`, and `(k₄, k₃, 1)`. -/
theorem case_three_zeroSumRadoNumber_three_le {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c) :
    zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 ≤
      ((phiStep a b c d (phiStep a b c d 1)).toNat : ℕ∞) := by
  obtain ⟨hk₃, hk₃₄⟩ := one_lt_phiStep_one_and_le_iter hσ ha hb hbc
  set k₃ := phiStep a b c d 1
  set k₄ := phiStep a b c d k₃
  have hn1 : 1 ≤ k₄.toNat := by omega
  let p : {m : ℕ // 1 ≤ m ∧ m ≤ k₄.toNat} := ⟨1, le_rfl, by omega⟩
  let q : {m : ℕ // 1 ≤ m ∧ m ≤ k₄.toNat} := ⟨k₃.toNat, by omega, by omega⟩
  let r : {m : ℕ // 1 ≤ m ∧ m ≤ k₄.toNat} := ⟨k₄.toNat, hn1, le_rfl⟩
  have hqp : (q.1 : ℤ) = k₃ := Int.toNat_of_nonneg (by omega)
  have hrp : (r.1 : ℤ) = k₄ := Int.toNat_of_nonneg (by omega)
  have heq1 := case_three_first_step_lt_zero (b := b) (c := c) (d := d) ha
  have heq2 := case_three_second_step_lt_zero (b := b) (c := c) (d := d) ha
  have hbk : b * 1 ≤ b * k₃ := mul_le_mul_of_nonneg_left hk₃.le hb.le
  have hck : c * 1 ≤ c * k₃ := mul_le_mul_of_nonneg_left hk₃.le (hb.le.trans hbc)
  refine zeroSumRadoNumber_le_iff.mpr
    (hasZeroSumSolAt_three_of_four_triples hn1 (p := p) (q := q) (r := r)
      (xInit := ![q, p, p]) (xZero := ![r, p, p]) (xOne := ![r, q, q]) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (q.1 : ℤ) + b * 1 + c * 1 + d < 0; rw [hqp]; linarith
  · intro i; fin_cases i <;> simp
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (r.1 : ℤ) + b * 1 + c * 1 + d < 0; rw [hrp]; linarith
  · intro i; fin_cases i <;> simp
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (r.1 : ℤ) + b * (q.1 : ℤ) + c * (q.1 : ℤ) + d < 0; rw [hrp, hqp]; exact heq2
  · intro i; fin_cases i <;> simp
  · rw [toPNatVec_mem_ineqThreeSolSet_iff]
    change a * (r.1 : ℤ) + b * (q.1 : ℤ) + c * 1 + d < 0; rw [hrp, hqp]; linarith

/-- Exact determination of `R(L₃, 2)` and `R(L₃, ℤ/3ℤ)` in Case 3 (`0 ≤ a + b + c + d` and
`a < 0 < b ≤ c`). -/
theorem radoNumber_and_zeroSumRadoNumber_ineqThree_of_one_neg_two_pos {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c) :
    let k₄ := phiStep a b c d (phiStep a b c d 1)
    2 ≤ k₄ ∧
      radoNumber (ineqThreeSolSet a b c d) 2 = (k₄.toNat : ℕ∞) ∧
      zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 = (k₄.toNat : ℕ∞) := by
  obtain ⟨hk₃, hk₃₄⟩ := one_lt_phiStep_one_and_le_iter hσ ha hb hbc
  exact ⟨by omega, eq_coe_of_le_radoNumber_two_and_zeroSumRadoNumber_three_le
    (case_three_le_radoNumber_two hσ ha hb hbc)
    (case_three_zeroSumRadoNumber_three_le hσ ha hb hbc)⟩

/-! ### 6. Closed-Form Rado Numbers and Coordinate-Free EGZ Generalization -/

/-- Exact classical `2`-color and zero-sum `(ℤ/3ℤ)`-Rado numbers of `L₃ : a x + b y + c z + d < 0`
for sorted nonzero coefficients `a ≤ b ≤ c` whenever `L₃` has a positive-integer solution. -/
theorem radoNumber_and_zeroSumRadoNumber_ineqThree {a b c d : ℤ}
    (habc : a * b * c ≠ 0) (hab : a ≤ b) (hbc : b ≤ c)
    (hsol : (ineqThreeSolSet a b c d).Nonempty) :
    1 ≤ ineqThreeRadoFormula a b c d ∧
      radoNumber (ineqThreeSolSet a b c d) 2 =
        ((ineqThreeRadoFormula a b c d).toNat : ℕ∞) ∧
      zeroSumRadoNumber (ineqThreeSolSet a b c d) 3 =
        ((ineqThreeRadoFormula a b c d).toNat : ℕ∞) := by
  rcases lt_or_ge (a + b + c + d) 0 with hσ | hσ
  · rw [ineqThreeRadoFormula_of_sum_lt_zero hσ]
    obtain ⟨h2, hz⟩ := radoNumber_and_zeroSumRadoNumber_ineqThree_of_sum_lt_zero hσ
    exact ⟨le_rfl, h2, hz⟩
  · have ha : a < 0 := neg_left_of_nonempty_ineqThreeSolSet hab hbc hσ hsol
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul habc
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul habc)
    rcases hc_ne.lt_or_gt with hc | hc
    · rw [ineqThreeRadoFormula_of_all_neg hσ hc]
      obtain ⟨hk₀, h2, hz⟩ := radoNumber_and_zeroSumRadoNumber_ineqThree_of_all_neg hσ hab hbc hc
      exact ⟨by omega, h2, hz⟩
    · rcases hb_ne.lt_or_gt with hb | hb
      · rw [(ineqThreeRadoFormula_of_two_neg_one_pos hσ hb hc).2]
        obtain ⟨hk₂, h2, hz⟩ :=
          radoNumber_and_zeroSumRadoNumber_ineqThree_of_two_neg_one_pos hσ hab hb hc
        exact ⟨by omega, h2, hz⟩
      · rw [(ineqThreeRadoFormula_of_one_neg_two_pos hσ hb hbc).2]
        obtain ⟨hk₄, h2, hz⟩ :=
          radoNumber_and_zeroSumRadoNumber_ineqThree_of_one_neg_two_pos hσ ha hb hbc
        exact ⟨by omega, h2, hz⟩

private lemma ineqThreeSolSet_comp_equiv (σ : Equiv.Perm (Fin 3)) (a b c d : ℤ) :
    ineqThreeSolSet (![a, b, c] (σ 0)) (![a, b, c] (σ 1)) (![a, b, c] (σ 2)) d =
      {y : Fin 3 → ℕ+ | (y ∘ σ.symm) ∈ ineqThreeSolSet a b c d} := by
  ext y
  rw [ineqThreeSolSet_def, mem_linearStrictIneqSolSet_iff, Set.mem_ofPred_eq,
    ineqThreeSolSet_def, mem_linearStrictIneqSolSet_iff]
  have hsum : (∑ j : Fin 3, ![![a, b, c] (σ 0), ![a, b, c] (σ 1), ![a, b, c] (σ 2)] j *
        ((y j : ℕ) : ℤ)) =
      ∑ i : Fin 3, ![a, b, c] i * ((((y ∘ σ.symm) i) : ℕ) : ℤ) := by
    rw [← Equiv.sum_comp (σ : Fin 3 ≃ Fin 3)
      (fun i : Fin 3 ↦ ![a, b, c] i * ((((y ∘ σ.symm) i) : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ![![a, b, c] (σ 0), ![a, b, c] (σ 1), ![a, b, c] (σ 2)] j = ![a, b, c] (σ j) := by
      fin_cases j <;> rfl
    rw [hj, Function.comp_apply, σ.symm_apply_apply]
  rw [hsum]

private lemma exists_equiv_fin_three_sorted (a b c : ℤ) :
    ∃ σ : Equiv.Perm (Fin 3),
      ![a, b, c] (σ 0) ≤ ![a, b, c] (σ 1) ∧ ![a, b, c] (σ 1) ≤ ![a, b, c] (σ 2) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨Equiv.refl _, hab, hbc⟩
    · rcases le_total a c with hac | hca
      · exact ⟨Equiv.swap 1 2, hac, hcb⟩
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), hca, hab⟩
  · rcases le_total a c with hac | hca
    · exact ⟨Equiv.swap 0 1, hba, hac⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), hbc, hca⟩
      · exact ⟨Equiv.swap 0 2, hcb, hba⟩

/-- Every solvable strict three-variable linear inequality `a x + b y + c z + d < 0` over `ℕ+`
with `a b c ≠ 0` admits an Erdős–Ginzburg–Ziv generalization (`R(L₃, 2) = R(L₃, ℤ/3ℤ) < ⊤`). -/
theorem admitsEGZ_ineqThree {a b c d : ℤ}
    (habc : a * b * c ≠ 0) (hsol : (ineqThreeSolSet a b c d).Nonempty) :
    AdmitsEGZ (ineqThreeSolSet a b c d) := by
  obtain ⟨σ, h01, h12⟩ := exists_equiv_fin_three_sorted a b c
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul habc)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul habc)
  have hc_ne : c ≠ 0 := right_ne_zero_of_mul habc
  have hv_ne : ∀ i : Fin 3, ![a, b, c] i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have habc' : ![a, b, c] (σ 0) * ![a, b, c] (σ 1) * ![a, b, c] (σ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hv_ne (σ 0)) (hv_ne (σ 1))) (hv_ne (σ 2))
  have hsol' : (ineqThreeSolSet (![a, b, c] (σ 0)) (![a, b, c] (σ 1))
      (![a, b, c] (σ 2)) d).Nonempty := by
    obtain ⟨x, hx⟩ := hsol
    refine ⟨x ∘ σ, ?_⟩
    rw [ineqThreeSolSet_comp_equiv]
    change ((x ∘ σ) ∘ σ.symm) ∈ ineqThreeSolSet a b c d
    have hcomp : (x ∘ σ) ∘ σ.symm = x := by ext i; simp
    rwa [hcomp]
  obtain ⟨_, h2, hz⟩ := radoNumber_and_zeroSumRadoNumber_ineqThree habc' h01 h12 hsol'
  have hegz' : AdmitsEGZ (ineqThreeSolSet (![a, b, c] (σ 0)) (![a, b, c] (σ 1))
      (![a, b, c] (σ 2)) d) := admitsEGZ_of_eq_coe h2 hz
  rwa [ineqThreeSolSet_comp_equiv, admitsEGZ_reindex_iff] at hegz'

/-! ### 7. Concrete Branch Evaluations and Solvability Sharpness Witnesses -/

/-- Branch-`0` witness (`σ = -2 < 0`): `-3 x - 2 y + z + 2 < 0` has `R(L₃, 2) = R(L₃, ℤ/3ℤ) = 1`. -/
theorem radoNumber_ineqThree_branch_zero_example :
    radoNumber (ineqThreeSolSet (-3) (-2) 1 2) 2 = 1 ∧
      zeroSumRadoNumber (ineqThreeSolSet (-3) (-2) 1 2) 3 = 1 :=
  radoNumber_and_zeroSumRadoNumber_ineqThree_of_sum_lt_zero (by omega)

/-- Case-`1` witness (`a ≤ b ≤ c < 0`, `σ = 7 ≥ 0`): `-3 x - 2 y - z + 13 < 0` has
`R(L₃, 2) = R(L₃, ℤ/3ℤ) = 3`. -/
theorem radoNumber_ineqThree_branch_one_example :
    radoNumber (ineqThreeSolSet (-3) (-2) (-1) 13) 2 = 3 ∧
      zeroSumRadoNumber (ineqThreeSolSet (-3) (-2) (-1) 13) 3 = 3 := by
  have hsol : (ineqThreeSolSet (-3) (-2) (-1) 13).Nonempty :=
    ⟨![(3 : ℕ+), 3, 3], by rw [mem_ineqThreeSolSet_iff]; decide⟩
  obtain ⟨_, h2, hz⟩ := radoNumber_and_zeroSumRadoNumber_ineqThree
    (by decide) (by omega) (by omega) hsol
  have hval : ineqThreeRadoFormula (-3) (-2) (-1) 13 = 3 := by
    rw [ineqThreeRadoFormula_of_all_neg (by omega) (by omega)]
    have hfl := floor_rat_div_neg_eq_ediv (A := -6) (B := 13) (by omega)
    norm_num at hfl ⊢
  rw [hval] at h2 hz; exact ⟨h2, hz⟩

/-- Case-`2` witness (`a ≤ b < 0 < c`, `σ = 2 ≥ 0`): `-3 x - 2 y + 4 z + 3 < 0` has `ψ(1) = 2`,
`ψ(2) = 3`, and `R(L₃, 2) = R(L₃, ℤ/3ℤ) = 3`. -/
theorem radoNumber_ineqThree_branch_two_example :
    radoNumber (ineqThreeSolSet (-3) (-2) 4 3) 2 = 3 ∧
      zeroSumRadoNumber (ineqThreeSolSet (-3) (-2) 4 3) 3 = 3 := by
  have hsol : (ineqThreeSolSet (-3) (-2) 4 3).Nonempty :=
    ⟨![(2 : ℕ+), 2, 1], by rw [mem_ineqThreeSolSet_iff]; decide⟩
  obtain ⟨_, h2, hz⟩ := radoNumber_and_zeroSumRadoNumber_ineqThree
    (by decide) (by omega) (by omega) hsol
  have hk₁ : psiStep (-3) (-2) 4 3 1 = 2 := by
    rw [psiStep_def]; have hfl := floor_rat_div_neg_eq_ediv (A := -5) (B := 7) (by omega)
    norm_num at hfl ⊢
  have hk₂ : psiStep (-3) (-2) 4 3 2 = 3 := by
    rw [psiStep_def]; have hfl := floor_rat_div_neg_eq_ediv (A := -5) (B := 11) (by omega)
    norm_num at hfl ⊢
  have hval : ineqThreeRadoFormula (-3) (-2) 4 3 = 3 := by
    rw [(ineqThreeRadoFormula_of_two_neg_one_pos (by omega) (by omega) (by omega)).2, hk₁, hk₂]
  rw [hval] at h2 hz; exact ⟨h2, hz⟩

/-- Case-`3` witness (`a < 0 < b ≤ c`, `σ = 2 ≥ 0`): `-3 x + y + 2 z + 2 < 0` has `φ(1) = 2`,
`φ(2) = 3`, and `R(L₃, 2) = R(L₃, ℤ/3ℤ) = 3`. -/
theorem radoNumber_ineqThree_branch_three_example :
    radoNumber (ineqThreeSolSet (-3) 1 2 2) 2 = 3 ∧
      zeroSumRadoNumber (ineqThreeSolSet (-3) 1 2 2) 3 = 3 := by
  have hsol : (ineqThreeSolSet (-3) 1 2 2).Nonempty :=
    ⟨![(2 : ℕ+), 1, 1], by rw [mem_ineqThreeSolSet_iff]; decide⟩
  obtain ⟨_, h2, hz⟩ := radoNumber_and_zeroSumRadoNumber_ineqThree
    (by decide) (by omega) (by omega) hsol
  have hk₃ : phiStep (-3) 1 2 2 1 = 2 := by
    rw [phiStep_def]; have hfl := floor_rat_div_neg_eq_ediv (A := -3) (B := 5) (by omega)
    norm_num at hfl ⊢
  have hk₄ : phiStep (-3) 1 2 2 2 = 3 := by
    rw [phiStep_def]; have hfl := floor_rat_div_neg_eq_ediv (A := -3) (B := 8) (by omega)
    norm_num at hfl ⊢
  have hval : ineqThreeRadoFormula (-3) 1 2 2 = 3 := by
    rw [(ineqThreeRadoFormula_of_one_neg_two_pos (by omega) (by omega) (by omega)).2, hk₃, hk₄]
  rw [hval] at h2 hz; exact ⟨h2, hz⟩

/-- Unsorted-coefficient witness for `admitsEGZ_ineqThree`: `2 x - 3 y + z + 5 < 0` (`a = 2`,
`b = -3`, `c = 1`, neither increasing nor decreasing) is solvable over `ℕ+` and satisfies
`AdmitsEGZ`. -/
theorem admitsEGZ_ineqThree_unsorted_example :
    AdmitsEGZ (ineqThreeSolSet 2 (-3) 1 5) :=
  admitsEGZ_ineqThree (by decide)
    ⟨![(1 : ℕ+), 3, 1], by rw [mem_ineqThreeSolSet_iff]; decide⟩

/-- Sharpness of the nonemptiness hypothesis: `x + 2 y + 3 z < 0` has nonzero coefficients
`1 * 2 * 3 ≠ 0`, an empty positive-integer solution set, and does not satisfy `AdmitsEGZ`. -/
theorem ineqThreeSolSet_pos_coeffs_empty_and_not_admitsEGZ :
    ineqThreeSolSet 1 2 3 0 = ∅ ∧ ¬ AdmitsEGZ (ineqThreeSolSet 1 2 3 0) := by
  have hemp : ineqThreeSolSet 1 2 3 0 = ∅ :=
    ineqThreeSolSet_eq_empty_of_nonneg (by omega) (by omega) (by omega) (by omega)
  refine ⟨hemp, fun hegz ↦ ?_⟩
  rw [hemp, admitsEGZ_iff] at hegz
  obtain ⟨n, hn⟩ := radoNumber_ne_top_iff.mp hegz.1
  obtain ⟨_, hall⟩ := hasMonoSolAt_iff.mp hn
  obtain ⟨x, hx, -⟩ := hall fun _ ↦ 0
  exact hx

end Papers.arxiv_2109_07539
