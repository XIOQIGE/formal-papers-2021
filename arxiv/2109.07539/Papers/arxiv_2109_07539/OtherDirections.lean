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

public import PaperLib.Combinatorics.Ramsey.HomogeneousRegularity
public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2109_07539.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Regularity Families, `x + 2y - 4z = 0`, and Open Problems (`arXiv:2109.07539v1`, Section 4)

This module formalizes Section 4 (``) of Mario Huicochea and Amanda Montejano,
*Erdős-Ginzburg-Ziv type generalizations for linear equations and linear inequalities in three
variables*, `arXiv:2109.07539v1`: the `2`-adic valuation coloring `n ↦ \mathrm{ord}_2(n) \bmod 3`
refuting `3`-regularity of `x + 2y - 4z = 0`, the exact zero-sum Rado number
`R(x + 2y - 4z = 0, ℤ/3ℤ) = 8` (together with `R(x + 2y - 4z = 0, 2) = 4` and EGZ failure), the
strict containment `ℱ_3 ⊂ ℱ_{ℤ/3ℤ}` (``), and the open problems ``,
``, and ``.

## Main declarations

- `Papers.arxiv_2109_07539.ordTwoModThreeColoring`,
  `Papers.arxiv_2109_07539.not_isMonoTuple_ordTwoModThreeColoring`,
  `Papers.arxiv_2109_07539.not_isColorRegular_one_two_neg_four_three`,
  `Papers.arxiv_2109_07539.radoNumber_one_two_neg_four_three_eq_top`,
  `Papers.arxiv_2109_07539.one_two_neg_four_notMem_homogRegularFamily_three`.
- `Papers.arxiv_2109_07539.sevenAvoidColoring`,
  `Papers.arxiv_2109_07539.not_hasZeroSumSolAt_one_two_neg_four_seven`,
  `Papers.arxiv_2109_07539.hasZeroSumSolAt_one_two_neg_four_eight`,
  `Papers.arxiv_2109_07539.zeroSumRadoNumber_one_two_neg_four`,
  `Papers.arxiv_2109_07539.one_two_neg_four_mem_homogZeroSumRegularFamily`,
  `Papers.arxiv_2109_07539.radoNumber_one_two_neg_four_two`,
  `Papers.arxiv_2109_07539.not_admitsEGZ_one_two_neg_four`.
- `Papers.arxiv_2109_07539.homogRegularFamily_three_ssubset_homogZeroSumRegularFamily`,
  `Papers.arxiv_2109_07539.homogRegularFamily_three_chain`,
  `Papers.arxiv_2109_07539.zeroSumThreeStrictSubfamilyConjecture_iff_exists_witness`,
  `Papers.arxiv_2109_07539.zeroSumStrictSuperfamilyConjecture_iff_forall_exists_witness`,
  `Papers.arxiv_2109_07539.homogZeroSumRegularFamily_three_subset_pred`,
  `Papers.arxiv_2109_07539.homogRegularFamily_ssubset_pred_of_conjectures`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.07539v1`), Section 4
(``):
- `main.tex:381-387`: `ordTwoModThreeColoring`, `not_isMonoTuple_ordTwoModThreeColoring`,
  `not_isColorRegular_one_two_neg_four_three`, `radoNumber_one_two_neg_four_three_eq_top`,
  `one_two_neg_four_notMem_homogRegularFamily_three`.
- `main.tex:388-404`: `sevenAvoidColoring`, `not_isZeroSumTuple_sevenAvoidColoring`,
  `not_hasZeroSumSolAt_one_two_neg_four_seven`, `hasZeroSumSolAt_one_two_neg_four_eight`,
  `zeroSumRadoNumber_one_two_neg_four`, `one_two_neg_four_mem_homogZeroSumRegularFamily`,
  `threeMonoAvoidColoring`, `not_hasMonoSolAt_one_two_neg_four_two_three`,
  `hasMonoSolAt_one_two_neg_four_two_four`, `radoNumber_one_two_neg_four_two`,
  `one_two_neg_four_mem_homogRegularFamily_two`, `not_admitsEGZ_one_two_neg_four`.
- `` (`main.tex:378-380`, `main.tex:405`):
  `homogRegularFamily_three_ssubset_homogZeroSumRegularFamily`, `homogRegularFamily_three_chain`,
  `exists_homogZeroSumRegularFamily_notMem_homogRegularFamily_three`.
- ``, ``, `` (`main.tex:406-419`):
  `zeroSumThreeStrictSubfamilyConjecture_iff_exists_witness`,
  `zeroSumThreeStrictSubfamilyConjecture_iff_exists_rado_separation`,
  `zeroSumStrictSuperfamilyConjecture_iff_forall_exists_witness`,
  `zeroSumStrictSuperfamilyConjecture_iff_forall_four_le`,
  `homogZeroSumRegularFamily_three_subset_pred`,
  `zeroSumSubfamilyPredColorConjecture_iff_forall_four_le`,
  `homogRegularFamily_ssubset_pred_of_conjectures`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07539

open Combinatorics

/-! ### 1. `2`-Adic Valuation Coloring Refuting `3`-Regularity of `x + 2y - 4z = 0` -/

/-- The `3`-coloring `n ↦ \mathrm{ord}_2(n) \bmod 3` of `ℕ+` reducing the `2`-adic valuation modulo
`3`. -/
def ordTwoModThreeColoring (n : ℕ+) : Fin 3 :=
  ⟨((n : ℕ).factorization 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- Definitional equality for `ordTwoModThreeColoring`. -/
lemma ordTwoModThreeColoring_def (n : ℕ+) :
    ordTwoModThreeColoring n = ⟨((n : ℕ).factorization 2) % 3, Nat.mod_lt _ (by omega)⟩ := by rfl

@[simp, grind =]
lemma val_ordTwoModThreeColoring (n : ℕ+) :
    (ordTwoModThreeColoring n).1 = ((n : ℕ).factorization 2) % 3 := by rfl

private lemma le_of_two_pow_mul_odd_eq {m n s w : ℕ} (hs : ¬ 2 ∣ s)
    (heq : 2 ^ m * s = 2 ^ n * w) : n ≤ m := by
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hs_eq : s = 2 ^ (n - m) * w :=
    Nat.eq_of_mul_eq_mul_left hpos (heq.trans (by rw [hpow, mul_assoc]))
  exact hs (hs_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) w)

private lemma eq_of_two_pow_mul_odd_eq {m n s w : ℕ} (hs : ¬ 2 ∣ s) (hw : ¬ 2 ∣ w)
    (heq : 2 ^ m * s = 2 ^ n * w) : m = n :=
  le_antisymm (le_of_two_pow_mul_odd_eq hw heq.symm) (le_of_two_pow_mul_odd_eq hs heq)

/-- Every positive-integer solution of `x + 2y - 4z = 0` fails to be monochromatic under
`ordTwoModThreeColoring`. -/
theorem not_isMonoTuple_ordTwoModThreeColoring {x : Fin 3 → ℕ+}
    (hx : x ∈ eqThreeSolSet 1 2 (-4) 0) :
    ¬ IsMonoTuple ordTwoModThreeColoring x := by
  rw [mem_eqThreeSolSet_iff] at hx
  have hnat : (x 0 : ℕ) + 2 * (x 1 : ℕ) = 4 * (x 2 : ℕ) := by omega
  rw [isMonoTuple_iff]
  rintro ⟨col, hcol⟩
  let a : ℕ := (x 0 : ℕ).factorization 2
  let b : ℕ := (x 1 : ℕ).factorization 2
  let c : ℕ := (x 2 : ℕ).factorization 2
  have ha_mod : a % 3 = col.1 := by simpa [a] using congrArg Fin.val (hcol 0)
  have hb_mod : b % 3 = col.1 := by simpa [b] using congrArg Fin.val (hcol 1)
  have hc_mod : c % 3 = col.1 := by simpa [c] using congrArg Fin.val (hcol 2)
  let u : ℕ := (x 0 : ℕ) / 2 ^ a
  let v : ℕ := (x 1 : ℕ) / 2 ^ b
  let w : ℕ := (x 2 : ℕ) / 2 ^ c
  have hu_odd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (x 0).ne_zero
  have hv_odd : ¬ 2 ∣ v := Nat.not_dvd_ordCompl Nat.prime_two (x 1).ne_zero
  have hw_odd : ¬ 2 ∣ w := Nat.not_dvd_ordCompl Nat.prime_two (x 2).ne_zero
  have hx0 : 2 ^ a * u = (x 0 : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (x 0 : ℕ) 2
  have hx1 : 2 ^ b * v = (x 1 : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (x 1 : ℕ) 2
  have hx2 : 2 ^ c * w = (x 2 : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (x 2 : ℕ) 2
  have hdecomp : 2 ^ a * u + 2 ^ (b + 1) * v = 2 ^ (c + 2) * w := by
    calc
      2 ^ a * u + 2 ^ (b + 1) * v = (x 0 : ℕ) + 2 * (2 ^ b * v) := by rw [hx0]; ring
      _ = (x 0 : ℕ) + 2 * (x 1 : ℕ) := by rw [hx1]
      _ = 4 * (x 2 : ℕ) := hnat
      _ = 4 * (2 ^ c * w) := by rw [hx2]
      _ = 2 ^ (c + 2) * w := by ring
  have hab : a ≠ b + 1 := by omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hpow : 2 ^ (b + 1) = 2 ^ a * 2 ^ (b + 1 - a) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hsum : 2 ^ a * (u + 2 ^ (b + 1 - a) * v) = 2 ^ (c + 2) * w :=
      (by rw [hpow]; ring : 2 ^ a * (u + 2 ^ (b + 1 - a) * v) = 2 ^ a * u + 2 ^ (b + 1) * v).trans
        hdecomp
    have hs_odd : ¬ 2 ∣ u + 2 ^ (b + 1 - a) * v := fun hdvd ↦
      hu_odd ((Nat.dvd_add_iff_left
        (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v)).mpr hdvd)
    have hac : a = c + 2 := eq_of_two_pow_mul_odd_eq hs_odd hw_odd hsum
    omega
  · have hpow : 2 ^ a = 2 ^ (b + 1) * 2 ^ (a - (b + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le]
    have hsum : 2 ^ (b + 1) * (2 ^ (a - (b + 1)) * u + v) = 2 ^ (c + 2) * w :=
      (by rw [hpow]; ring :
        2 ^ (b + 1) * (2 ^ (a - (b + 1)) * u + v) = 2 ^ a * u + 2 ^ (b + 1) * v).trans hdecomp
    have hs_odd : ¬ 2 ∣ 2 ^ (a - (b + 1)) * u + v := fun hdvd ↦
      hv_odd ((Nat.dvd_add_iff_right
        (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u)).mpr hdvd)
    have hbc : b + 1 = c + 2 := eq_of_two_pow_mul_odd_eq hs_odd hw_odd hsum
    omega

/-- The homogeneous linear equation `x + 2y - 4z = 0` is not `3`-regular over `ℕ+`. -/
theorem not_isColorRegular_one_two_neg_four_three :
    ¬ IsColorRegular (eqThreeSolSet 1 2 (-4) 0) 3 := by
  rw [isColorRegular_iff]
  push Not
  exact ⟨ordTwoModThreeColoring, fun _ hx ↦ not_isMonoTuple_ordTwoModThreeColoring hx⟩

/-- The classical `3`-color Rado number of `x + 2y - 4z = 0` is infinite (`⊤`). -/
theorem radoNumber_one_two_neg_four_three_eq_top :
    radoNumber (eqThreeSolSet 1 2 (-4) 0) 3 = ⊤ := by
  by_contra hne
  exact not_isColorRegular_one_two_neg_four_three
    ((isColorRegular_iff_radoNumber_ne_top (by omega : 1 ≤ 3)).mpr hne)

/-- The coefficient vector `![1, 2, -4]` does not belong to the `3`-regular homogeneous family
`homogRegularFamily 3 3`. -/
theorem one_two_neg_four_notMem_homogRegularFamily_three :
    (![1, 2, -4] : Fin 3 → ℤ) ∉ homogRegularFamily 3 3 := by
  rw [mem_homogRegularFamily_iff, ← eqThreeSolSet_def]
  rintro ⟨_, hne⟩
  exact hne radoNumber_one_two_neg_four_three_eq_top

/-! ### 2. Exact Zero-Sum and `2`-Color Rado Numbers of `x + 2y - 4z = 0` -/

/-- Explicit `3`-coloring of `{1, ..., 7}` mapping `{1, 4, 7} ↦ 0`, `{2, 5, 6} ↦ 1`, and `3 ↦ 2`
with no zero-sum solution to `x + 2y - 4z = 0`. -/
def sevenAvoidColoring (m : {m : ℕ // 1 ≤ m ∧ m ≤ 7}) : Fin 3 :=
  if m.1 = 1 ∨ m.1 = 4 ∨ m.1 = 7 then 0
  else if m.1 = 2 ∨ m.1 = 5 ∨ m.1 = 6 then 1
  else 2

/-- Definitional equality for `sevenAvoidColoring`. -/
lemma sevenAvoidColoring_def (m : {m : ℕ // 1 ≤ m ∧ m ≤ 7}) :
    sevenAvoidColoring m =
      if m.1 = 1 ∨ m.1 = 4 ∨ m.1 = 7 then 0
      else if m.1 = 2 ∨ m.1 = 5 ∨ m.1 = 6 then 1
      else 2 := by rfl

@[simp, grind =]
lemma val_sevenAvoidColoring (m : {m : ℕ // 1 ≤ m ∧ m ≤ 7}) :
    (sevenAvoidColoring m).1 =
      if m.1 = 1 ∨ m.1 = 4 ∨ m.1 = 7 then 0
      else if m.1 = 2 ∨ m.1 = 5 ∨ m.1 = 6 then 1
      else 2 := by
  rw [sevenAvoidColoring_def]
  split_ifs <;> rfl

/-- No solution of `x + 2y - 4z = 0` in `{1, ..., 7}^3` is zero-sum modulo `3` under
`sevenAvoidColoring`. -/
theorem not_isZeroSumTuple_sevenAvoidColoring {x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 7}}
    (hx : toPNatVec x ∈ eqThreeSolSet 1 2 (-4) 0) :
    ¬ IsZeroSumTuple 3 sevenAvoidColoring x := by
  rw [toPNatVec_mem_eqThreeSolSet_iff] at hx
  rw [isZeroSumTuple_iff, Fin.sum_univ_three]
  simp only [val_sevenAvoidColoring]
  have h0 := (x 0).2
  have h1 := (x 1).2
  have h2 := (x 2).2
  have hnat : (x 0).1 + 2 * (x 1).1 = 4 * (x 2).1 := by omega
  have hx0 : (x 0).1 = 2 ∨ (x 0).1 = 4 ∨ (x 0).1 = 6 := by omega
  have hx2 :
      (x 2).1 = 1 ∨ (x 2).1 = 2 ∨ (x 2).1 = 3 ∨ (x 2).1 = 4 ∨ (x 2).1 = 5 := by omega
  rcases hx0 with hx0 | hx0 | hx0 <;>
    rcases hx2 with hx2 | hx2 | hx2 | hx2 | hx2 <;>
    first
    | omega
    | (have hx1 : (x 1).1 = (4 * (x 2).1 - (x 0).1) / 2 := by omega
       simp [hx0, hx1, hx2])

/-- Threshold `7` does not force a zero-sum modulo `3` solution to `x + 2y - 4z = 0`. -/
theorem not_hasZeroSumSolAt_one_two_neg_four_seven :
    ¬ HasZeroSumSolAt (eqThreeSolSet 1 2 (-4) 0) 3 7 := by
  rw [hasZeroSumSolAt_iff]
  rintro ⟨_, hχ⟩
  obtain ⟨x, hxS, hxZ⟩ := hχ sevenAvoidColoring
  exact not_isZeroSumTuple_sevenAvoidColoring hxS hxZ

private lemma mod_three_sum_ne_zero_of_avoid {n : ℕ} {χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin 3}
    (hno : ∀ x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ n},
      toPNatVec x ∈ eqThreeSolSet 1 2 (-4) 0 → ¬ IsZeroSumTuple 3 χ x)
    (a b c : {m : ℕ // 1 ≤ m ∧ m ≤ n}) (heq : a.1 + 2 * b.1 = 4 * c.1) :
    ((χ a).1 + (χ b).1 + (χ c).1) % 3 ≠ 0 := by
  intro hmod
  refine hno ![a, b, c] ?_ ?_
  · rw [toPNatVec_mem_eqThreeSolSet_iff]
    change 1 * (a.1 : ℤ) + 2 * (b.1 : ℤ) + (-4) * (c.1 : ℤ) = 0
    omega
  · rw [isZeroSumTuple_iff, Fin.sum_univ_three]
    exact hmod

/-- Every `3`-coloring of `{1, ..., 8}` admits a zero-sum modulo `3` solution to
`x + 2y - 4z = 0`. -/
theorem hasZeroSumSolAt_one_two_neg_four_eight :
    HasZeroSumSolAt (eqThreeSolSet 1 2 (-4) 0) 3 8 := by
  rw [hasZeroSumSolAt_iff]
  refine ⟨by omega, fun χ ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  let p1 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨1, by omega⟩
  let p2 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨2, by omega⟩
  let p3 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨3, by omega⟩
  let p4 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨4, by omega⟩
  let p5 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨5, by omega⟩
  let p6 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨6, by omega⟩
  let p8 : {m : ℕ // 1 ≤ m ∧ m ≤ 8} := ⟨8, by omega⟩
  have h211 := mod_three_sum_ne_zero_of_avoid hnone p2 p1 p1 rfl
  have hp12 : χ p1 ≠ χ p2 := by
    intro heq
    have hv : (χ p1).1 = (χ p2).1 := congrArg Fin.val heq
    omega
  obtain ⟨σ, hσ1, hσ2, hσZ⟩ := exists_equiv_fin_three_preserving_isZeroSumTuple χ hp12
  let χ' : {m : ℕ // 1 ≤ m ∧ m ≤ 8} → Fin 3 := σ ∘ χ
  have hnone' : ∀ x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 8},
      toPNatVec x ∈ eqThreeSolSet 1 2 (-4) 0 → ¬ IsZeroSumTuple 3 χ' x :=
    fun x hx hz ↦ hnone x hx ((hσZ x).mp hz)
  have hc1 : (χ' p1).1 = 0 := congrArg Fin.val hσ1
  have hc2 : (χ' p2).1 = 1 := congrArg Fin.val hσ2
  have h232 := mod_three_sum_ne_zero_of_avoid hnone' p2 p3 p2 rfl
  have h422 := mod_three_sum_ne_zero_of_avoid hnone' p4 p2 p2 rfl
  have h443 := mod_three_sum_ne_zero_of_avoid hnone' p4 p4 p3 rfl
  have h3_lt : (χ' p3).1 < 3 := (χ' p3).2
  have h4_lt : (χ' p4).1 < 3 := (χ' p4).2
  have hc3 : (χ' p3).1 = 0 ∨ (χ' p3).1 = 2 := by omega
  have hc4 : (χ' p4).1 = 0 ∨ (χ' p4).1 = 2 := by omega
  have h34 : ((χ' p3).1 = 0 ∧ (χ' p4).1 = 2) ∨ ((χ' p3).1 = 2 ∧ (χ' p4).1 = 0) := by
    rcases hc3 with h3 | h3 <;> rcases hc4 with h4 | h4 <;> omega
  have h633 := mod_three_sum_ne_zero_of_avoid hnone' p6 p3 p3 rfl
  have h464 := mod_three_sum_ne_zero_of_avoid hnone' p4 p6 p4 rfl
  have h6_lt : (χ' p6).1 < 3 := (χ' p6).2
  have hc6 : (χ' p6).1 = 1 := by omega
  have h654 := mod_three_sum_ne_zero_of_avoid hnone' p6 p5 p4 rfl
  have h253 := mod_three_sum_ne_zero_of_avoid hnone' p2 p5 p3 rfl
  have h5_lt : (χ' p5).1 < 3 := (χ' p5).2
  have hc5 : (χ' p5).1 = 1 := by omega
  have h865 := mod_three_sum_ne_zero_of_avoid hnone' p8 p6 p5 rfl
  have h823 := mod_three_sum_ne_zero_of_avoid hnone' p8 p2 p3 rfl
  have h485 := mod_three_sum_ne_zero_of_avoid hnone' p4 p8 p5 rfl
  have h8_lt : (χ' p8).1 < 3 := (χ' p8).2
  omega

/-- The zero-sum `(ℤ/3ℤ)`-Rado number of `x + 2y - 4z = 0` equals `8`. -/
theorem zeroSumRadoNumber_one_two_neg_four :
    zeroSumRadoNumber (eqThreeSolSet 1 2 (-4) 0) 3 = 8 := by
  rw [show (8 : ℕ∞) = ((8 : ℕ) : ℕ∞) from rfl,
    zeroSumRadoNumber_eq_coe_iff_of_two_le (by omega)]
  exact ⟨hasZeroSumSolAt_one_two_neg_four_eight, not_hasZeroSumSolAt_one_two_neg_four_seven⟩

/-- The coefficient vector `![1, 2, -4]` belongs to the zero-sum regular homogeneous family
`homogZeroSumRegularFamily 3`. -/
theorem one_two_neg_four_mem_homogZeroSumRegularFamily :
    (![1, 2, -4] : Fin 3 → ℤ) ∈ homogZeroSumRegularFamily 3 := by
  rw [mem_homogZeroSumRegularFamily_iff, ← eqThreeSolSet_def, zeroSumRadoNumber_one_two_neg_four]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i <;> simp

/-- Witness `2`-coloring of `{1, 2, 3}` mapping `{1, 3} ↦ 0` and `2 ↦ 1`, avoiding monochromatic
solutions to `x + 2y - 4z = 0`. -/
def threeMonoAvoidColoring (m : {m : ℕ // 1 ≤ m ∧ m ≤ 3}) : Fin 2 :=
  if m.1 = 2 then 1 else 0

/-- Definitional equality for `threeMonoAvoidColoring`. -/
lemma threeMonoAvoidColoring_def (m : {m : ℕ // 1 ≤ m ∧ m ≤ 3}) :
    threeMonoAvoidColoring m = if m.1 = 2 then 1 else 0 := by rfl

@[simp, grind =]
lemma val_threeMonoAvoidColoring (m : {m : ℕ // 1 ≤ m ∧ m ≤ 3}) :
    (threeMonoAvoidColoring m).1 = if m.1 = 2 then 1 else 0 := by
  rw [threeMonoAvoidColoring_def]
  split_ifs <;> rfl

/-- Threshold `3` does not force a monochromatic solution to `x + 2y - 4z = 0` under `2` colors. -/
theorem not_hasMonoSolAt_one_two_neg_four_two_three :
    ¬ HasMonoSolAt (eqThreeSolSet 1 2 (-4) 0) 2 3 := by
  rw [hasMonoSolAt_iff]
  rintro ⟨_, hχ⟩
  obtain ⟨x, hxS, hxM⟩ := hχ threeMonoAvoidColoring
  rw [toPNatVec_mem_eqThreeSolSet_iff] at hxS
  rw [isMonoTuple_iff] at hxM
  obtain ⟨c, hc⟩ := hxM
  have hc0 : (threeMonoAvoidColoring (x 0)).1 = c.1 := congrArg Fin.val (hc 0)
  have hc1 : (threeMonoAvoidColoring (x 1)).1 = c.1 := congrArg Fin.val (hc 1)
  have hc2 : (threeMonoAvoidColoring (x 2)).1 = c.1 := congrArg Fin.val (hc 2)
  simp only [val_threeMonoAvoidColoring] at hc0 hc1 hc2
  have h0 := (x 0).2
  have h1 := (x 1).2
  have h2 := (x 2).2
  have hnat : (x 0).1 + 2 * (x 1).1 = 4 * (x 2).1 := by omega
  split_ifs at hc0 hc1 hc2 <;> omega

/-- Every `2`-coloring of `{1, 2, 3, 4}` admits a monochromatic solution to `x + 2y - 4z = 0`. -/
theorem hasMonoSolAt_one_two_neg_four_two_four :
    HasMonoSolAt (eqThreeSolSet 1 2 (-4) 0) 2 4 := by
  rw [hasMonoSolAt_iff]
  refine ⟨by omega, fun χ ↦ ?_⟩
  let q2 : {m : ℕ // 1 ≤ m ∧ m ≤ 4} := ⟨2, by omega⟩
  let q3 : {m : ℕ // 1 ≤ m ∧ m ≤ 4} := ⟨3, by omega⟩
  let q4 : {m : ℕ // 1 ≤ m ∧ m ≤ 4} := ⟨4, by omega⟩
  by_cases h23 : χ q2 = χ q3
  · refine ⟨![q2, q3, q2], (toPNatVec_mem_eqThreeSolSet_iff).mpr rfl,
      isMonoTuple_iff.mpr ⟨χ q2, fun i ↦ by fin_cases i <;> simp [h23]⟩⟩
  · by_cases h42 : χ q4 = χ q2
    · refine ⟨![q4, q2, q2], (toPNatVec_mem_eqThreeSolSet_iff).mpr rfl,
        isMonoTuple_iff.mpr ⟨χ q2, fun i ↦ by fin_cases i <;> simp [h42]⟩⟩
    · have h43 : χ q4 = χ q3 := by
        apply Fin.ext
        have h23' : (χ q2).1 ≠ (χ q3).1 := fun e ↦ h23 (Fin.ext e)
        have h42' : (χ q4).1 ≠ (χ q2).1 := fun e ↦ h42 (Fin.ext e)
        have := (χ q2).2; have := (χ q3).2; have := (χ q4).2
        omega
      refine ⟨![q4, q4, q3], (toPNatVec_mem_eqThreeSolSet_iff).mpr rfl,
        isMonoTuple_iff.mpr ⟨χ q4, fun i ↦ by fin_cases i <;> simp [h43]⟩⟩

/-- The classical `2`-color Rado number of `x + 2y - 4z = 0` equals `4`. -/
theorem radoNumber_one_two_neg_four_two :
    radoNumber (eqThreeSolSet 1 2 (-4) 0) 2 = 4 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl,
    radoNumber_eq_coe_iff_of_two_le (by omega)]
  exact ⟨hasMonoSolAt_one_two_neg_four_two_four, not_hasMonoSolAt_one_two_neg_four_two_three⟩

/-- The coefficient vector `![1, 2, -4]` belongs to the `2`-regular homogeneous family
`homogRegularFamily 3 2`. -/
theorem one_two_neg_four_mem_homogRegularFamily_two :
    (![1, 2, -4] : Fin 3 → ℤ) ∈ homogRegularFamily 3 2 := by
  exact homogZeroSumRegularFamily_subset_homogRegularFamily_two (by omega)
    one_two_neg_four_mem_homogZeroSumRegularFamily

/-- The homogeneous equation `x + 2y - 4z = 0` does not admit an Erdős–Ginzburg–Ziv generalization
(`R(x + 2y - 4z = 0, 2) = 4 < 8 = R(x + 2y - 4z = 0, ℤ/3ℤ)`). -/
theorem not_admitsEGZ_one_two_neg_four :
    ¬ AdmitsEGZ (eqThreeSolSet 1 2 (-4) 0) := by
  apply not_admitsEGZ_of_lt
  rw [Fintype.card_fin, radoNumber_one_two_neg_four_two, zeroSumRadoNumber_one_two_neg_four]
  change ((4 : ℕ) : ℕ∞) < ((8 : ℕ) : ℕ∞)
  exact Nat.cast_lt.mpr (by omega)

/-! ### 3. Strict Containment `ℱ_3 ⊂ ℱ_{ℤ/3ℤ}` and Open Problems on `ℱ_k` and `ℱ_{ℤ/kℤ}` -/

/-- Strict containment `ℱ_3 ⊂ ℱ_{ℤ/3ℤ}` among three-variable homogeneous linear equations, witnessed
by `x + 2y - 4z = 0`. -/
theorem homogRegularFamily_three_ssubset_homogZeroSumRegularFamily :
    homogRegularFamily 3 3 ⊂ homogZeroSumRegularFamily 3 := by
  exact ⟨homogRegularFamily_subset_homogZeroSumRegularFamily, fun hsub ↦
    one_two_neg_four_notMem_homogRegularFamily_three
      (hsub one_two_neg_four_mem_homogZeroSumRegularFamily)⟩

/-- Explicit existential witness separating `homogZeroSumRegularFamily 3` from
`homogRegularFamily 3 3`. -/
theorem exists_homogZeroSumRegularFamily_notMem_homogRegularFamily_three :
    ∃ c ∈ homogZeroSumRegularFamily 3, c ∉ homogRegularFamily 3 3 := by
  exact ⟨![1, 2, -4], one_two_neg_four_mem_homogZeroSumRegularFamily,
    one_two_neg_four_notMem_homogRegularFamily_three⟩

/-- Full three-variable containment chain `ℱ_3 ⊂ ℱ_{ℤ/3ℤ} ⊆ ℱ_2`. -/
theorem homogRegularFamily_three_chain :
    homogRegularFamily 3 3 ⊂ homogZeroSumRegularFamily 3 ∧
      homogZeroSumRegularFamily 3 ⊆ homogRegularFamily 3 2 := by
  exact ⟨homogRegularFamily_three_ssubset_homogZeroSumRegularFamily,
    homogZeroSumRegularFamily_subset_homogRegularFamily_two (by omega)⟩

/-- Witness characterization of `ZeroSumThreeStrictSubfamilyConjecture`: `ℱ_{ℤ/3ℤ} ⊂ ℱ_2` holds if
and only if some `2`-regular three-variable homogeneous equation fails to have a finite
`(ℤ/3ℤ)`-zero-sum Rado number. -/
theorem zeroSumThreeStrictSubfamilyConjecture_iff_exists_witness :
    ZeroSumThreeStrictSubfamilyConjecture ↔
      ∃ c ∈ homogRegularFamily 3 2, c ∉ homogZeroSumRegularFamily 3 := by
  rw [zeroSumThreeStrictSubfamilyConjecture_iff, Set.ssubset_def, Set.not_subset]
  exact and_iff_right (homogZeroSumRegularFamily_subset_homogRegularFamily_two (by omega))

/-- Explicit Rado-number formulation of `ZeroSumThreeStrictSubfamilyConjecture`. -/
theorem zeroSumThreeStrictSubfamilyConjecture_iff_exists_rado_separation :
    ZeroSumThreeStrictSubfamilyConjecture ↔
      ∃ c : Fin 3 → ℤ, (∀ i : Fin 3, c i ≠ 0) ∧
        radoNumber (linearEqSolSet c 0) 2 ≠ ⊤ ∧
        zeroSumRadoNumber (linearEqSolSet c 0) 3 = ⊤ := by
  rw [zeroSumThreeStrictSubfamilyConjecture_iff_exists_witness]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc2, hnotz⟩
    rw [mem_homogRegularFamily_iff] at hc2
    rw [mem_homogZeroSumRegularFamily_iff] at hnotz
    exact ⟨c, hc2.1, hc2.2, by by_contra hne; exact hnotz ⟨hc2.1, hne⟩⟩
  · rintro ⟨c, hc0, hr2, hrz⟩
    exact ⟨c, mem_homogRegularFamily_iff.mpr ⟨hc0, hr2⟩,
      fun hz ↦ (mem_homogZeroSumRegularFamily_iff.mp hz).2 hrz⟩

/-- Witness characterization of `ZeroSumStrictSuperfamilyConjecture`: `ℱ_k ⊂ ℱ_{ℤ/kℤ}` holds for all
`k ≥ 3` if and only if every `k ≥ 3` admits a `(ℤ/kℤ)`-zero-sum regular homogeneous equation that is
not `k`-regular. -/
theorem zeroSumStrictSuperfamilyConjecture_iff_forall_exists_witness :
    ZeroSumStrictSuperfamilyConjecture ↔
      ∀ k : ℕ, 3 ≤ k →
        ∃ c ∈ homogZeroSumRegularFamily k, c ∉ homogRegularFamily k k := by
  rw [zeroSumStrictSuperfamilyConjecture_iff]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [Set.ssubset_def, Set.not_subset]
  exact and_iff_right homogRegularFamily_subset_homogZeroSumRegularFamily

/-- Since `ℱ_3 ⊂ ℱ_{ℤ/3ℤ}` holds unconditionally, `ZeroSumStrictSuperfamilyConjecture` reduces to
`k ≥ 4`. -/
theorem zeroSumStrictSuperfamilyConjecture_iff_forall_four_le :
    ZeroSumStrictSuperfamilyConjecture ↔
      ∀ k : ℕ, 4 ≤ k → homogRegularFamily k k ⊂ homogZeroSumRegularFamily k := by
  rw [zeroSumStrictSuperfamilyConjecture_iff]
  refine ⟨fun h k hk ↦ h k (by omega), fun h k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact homogRegularFamily_three_ssubset_homogZeroSumRegularFamily
  · exact h k (by omega)

/-- Unconditional `k = 3` base case of `ZeroSumSubfamilyPredColorConjecture`:
`ℱ_{ℤ/3ℤ} ⊆ ℱ_{3 - 1}`. -/
theorem homogZeroSumRegularFamily_three_subset_pred :
    homogZeroSumRegularFamily 3 ⊆ homogRegularFamily 3 (3 - 1) := by
  exact homogZeroSumRegularFamily_subset_homogRegularFamily_two (by omega)

/-- Since `ℱ_{ℤ/3ℤ} ⊆ ℱ_2` holds unconditionally, `ZeroSumSubfamilyPredColorConjecture` reduces to
`k ≥ 4`. -/
theorem zeroSumSubfamilyPredColorConjecture_iff_forall_four_le :
    ZeroSumSubfamilyPredColorConjecture ↔
      ∀ k : ℕ, 4 ≤ k → homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1) := by
  rw [zeroSumSubfamilyPredColorConjecture_iff]
  refine ⟨fun h k hk ↦ h k (by omega), fun h k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact homogZeroSumRegularFamily_three_subset_pred
  · exact h k (by omega)

/-- Together, `ZeroSumStrictSuperfamilyConjecture` and `ZeroSumSubfamilyPredColorConjecture` imply
strict containment `ℱ_k ⊂ ℱ_{k - 1}` among `k`-variable homogeneous linear equations for every
`k ≥ 3`. -/
theorem homogRegularFamily_ssubset_pred_of_conjectures
    (h₂ : ZeroSumStrictSuperfamilyConjecture)
    (h₃ : ZeroSumSubfamilyPredColorConjecture) :
    ∀ k : ℕ, 3 ≤ k → homogRegularFamily k k ⊂ homogRegularFamily k (k - 1) := by
  intro k hk
  exact (zeroSumStrictSuperfamilyConjecture_iff.mp h₂ k hk).trans_subset
    (zeroSumSubfamilyPredColorConjecture_iff.mp h₃ k hk)

end Papers.arxiv_2109_07539
