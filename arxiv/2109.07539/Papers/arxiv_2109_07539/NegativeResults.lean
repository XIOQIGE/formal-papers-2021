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

public import PaperLib.Combinatorics.Ramsey.NonhomogeneousSchur
public import Papers.arxiv_2109_07539.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Negative Results for Three-Variable Linear Equations (`arXiv:2109.07539v1`, Sections 1 & 3)

This module formalizes the introductory three-variable EGZ benchmarks from Section 1 (`AP(3)` vs
Schur's equation `x + y = z`) and all negative results of Section 3 (``) of
Mario Huicochea and Amanda Montejano, *Erdős-Ginzburg-Ziv type generalizations for linear equations
and linear inequalities in three variables*, `arXiv:2109.07539v1`:

1. **Section 1 benchmarks (`main.tex:105`, `main.tex:117`)**: monochromatic-or-rainbow
   characterization of zero-sum triples modulo `3`, `R(AP(3), 2) = R(AP(3), ℤ/3ℤ) = 9`, and
   `5 = R(x + y = z, 2) < R(x + y = z, ℤ/3ℤ) = 10`.
2. **Parity-lifting lower bound (``, `main.tex:293-310`)**: for odd `a, b, c` and even
   `d` with finite `R(ax + by + cz = d/2, 2)` and `R(ax + by + cz = d, ℤ/3ℤ)`,
   `2 * R(ax + by + cz = d/2, 2) ≤ R(ax + by + cz = d, ℤ/3ℤ)`.
3. **Homogeneous and non-homogeneous non-EGZ families (``, ``,
   ``, `main.tex:314-371`)**: failure of EGZ generalizations for odd-coefficient
   homogeneous equations `ax + by + cz = 0`, for `x + y - z = d` with `d < 0` even, and for
   `x + y - z = d` with `d > 0` and `d ≡ 6, 8, 0 (mod 10)`, together with joint non-vacuity and the
   positive sharpness benchmark `d = 2` (`AdmitsEGZ (eqThreeSolSet 1 1 (-1) 2)`).

## Main declarations

- `Papers.arxiv_2109_07539.isZeroSumTuple_three_iff_mono_or_rainbow`,
  `Papers.arxiv_2109_07539.radoNumber_and_zeroSumRadoNumber_apThree`,
  `Papers.arxiv_2109_07539.radoNumber_lt_zeroSumRadoNumber_schur`.
- `Papers.arxiv_2109_07539.parityLiftColoring`,
  `Papers.arxiv_2109_07539.two_mul_radoNumber_half_le_zeroSumRadoNumber`.
- `Papers.arxiv_2109_07539.not_admitsEGZ_eqThree_zero_of_odd`,
  `Papers.arxiv_2109_07539.not_admitsEGZ_shiftSchur_of_neg_even`,
  `Papers.arxiv_2109_07539.not_admitsEGZ_shiftSchur_of_pos_mod_ten`.
- `Papers.arxiv_2109_07539.admitsEGZ_shiftSchur_two`,
  `Papers.arxiv_2109_07539.exists_odd_even_doubling_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.07539v1`), Sections 1 and 3:
- `main.tex:105`, `main.tex:117`: `isZeroSumTuple_three_iff_mono_or_rainbow`,
  `radoNumber_and_zeroSumRadoNumber_apThree`, `radoNumber_lt_zeroSumRadoNumber_schur`.
- `` (`main.tex:293-310`): `even_all_or_one_even_two_odd_of_mem_eqThreeSolSet`,
  `parityLiftColoring`, `not_isZeroSumTuple_parityLiftColoring`,
  `two_mul_radoNumber_half_le_zeroSumRadoNumber`.
- `` (`main.tex:314-320`): `not_admitsEGZ_eqThree_zero_of_odd`.
- `` (`main.tex:323-346`): `not_admitsEGZ_shiftSchur_of_neg_even`.
- `` (`main.tex:348-371`): `not_admitsEGZ_shiftSchur_of_pos_mod_ten`,
  `admitsEGZ_shiftSchur_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07539

open Combinatorics

/-! ### 1. Section 1 Introductory Benchmarks (`main.tex:105`, `main.tex:117`) -/

/-- Under any `(ℤ/3ℤ)`-coloring `χ : α → Fin 3`, a three-variable tuple `x : Fin 3 → α` is
zero-sum modulo `3` if and only if it is either monochromatic or rainbow (`main.tex:117`). -/
theorem isZeroSumTuple_three_iff_mono_or_rainbow {α : Type*}
    {χ : α → Fin 3} {x : Fin 3 → α} :
    IsZeroSumTuple 3 χ x ↔ IsMonoTuple χ x ∨ IsRainbowTuple χ x :=
  isZeroSumTuple_three_iff_isMonoTuple_or_isRainbowTuple

/-- Introductory positive benchmark (`main.tex:105`): the strict three-term arithmetic progression
system `AP(3) : x + y = 2z, x < y` satisfies `R(AP(3), 2) = R(AP(3), ℤ/3ℤ) = 9` and admits an EGZ
generalization. -/
theorem radoNumber_and_zeroSumRadoNumber_apThree :
    radoNumber strictArithProgThreeSolSet 2 = 9 ∧
      zeroSumRadoNumber strictArithProgThreeSolSet 3 = 9 ∧
      AdmitsEGZ strictArithProgThreeSolSet :=
  ⟨radoNumber_strictArithProgThreeSolSet_two,
    zeroSumRadoNumber_strictArithProgThreeSolSet_three,
    admitsEGZ_strictArithProgThreeSolSet⟩

/-- Introductory negative benchmark (`main.tex:105`): Schur's equation `x + y - z = 0` satisfies
`5 = R(x + y - z = 0, 2) < R(x + y - z = 0, ℤ/3ℤ) = 10` and admits no EGZ generalization. -/
theorem radoNumber_lt_zeroSumRadoNumber_schur :
    radoNumber (eqThreeSolSet 1 1 (-1) 0) 2 = 5 ∧
      zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 0) 3 = 10 ∧
      radoNumber (eqThreeSolSet 1 1 (-1) 0) 2 <
        zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 0) 3 ∧
      ¬ AdmitsEGZ (eqThreeSolSet 1 1 (-1) 0) := by
  rw [eqThreeSolSet_def]
  refine ⟨radoNumber_schur_two, zeroSumRadoNumber_schur_three, ?_, not_admitsEGZ_schur⟩
  rw [radoNumber_schur_two, zeroSumRadoNumber_schur_three]
  decide

/-! ### 2. Parity-Doubling Lower Bound (``) -/

/-- Parity decomposition for solutions of `a x + b y + c z = d` when `a, b, c` are odd and `d` is
even (`main.tex:305`): either all three entries are even, or exactly one entry is even and the
other two are odd. -/
theorem even_all_or_one_even_two_odd_of_mem_eqThreeSolSet {a b c d : ℤ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    {x : Fin 3 → ℕ+} (hx : x ∈ eqThreeSolSet a b c d) :
    ((x 0 : ℕ) % 2 = 0 ∧ (x 1 : ℕ) % 2 = 0 ∧ (x 2 : ℕ) % 2 = 0) ∨
      ((x 0 : ℕ) % 2 = 0 ∧ (x 1 : ℕ) % 2 = 1 ∧ (x 2 : ℕ) % 2 = 1) ∨
      ((x 0 : ℕ) % 2 = 1 ∧ (x 1 : ℕ) % 2 = 0 ∧ (x 2 : ℕ) % 2 = 1) ∨
      ((x 0 : ℕ) % 2 = 1 ∧ (x 1 : ℕ) % 2 = 1 ∧ (x 2 : ℕ) % 2 = 0) := by
  rw [mem_eqThreeSolSet_iff] at hx
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  rcases hc with ⟨kc, rfl⟩
  rcases hd with ⟨kd, rfl⟩
  have hsum_even : (((x 0 : ℕ) : ℤ) + ((x 1 : ℕ) : ℤ) + ((x 2 : ℕ) : ℤ)) =
      2 * (kd - ka * ((x 0 : ℕ) : ℤ) - kb * ((x 1 : ℕ) : ℤ) - kc * ((x 2 : ℕ) : ℤ)) := by
    linarith
  have hnat_even : ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ)) % 2 = 0 := by omega
  omega

/-- Parity-lifting `3`-coloring of `{1, ..., 2 R - 1}` built from a `2`-coloring `χ₀` of
`{1, ..., R - 1}` (`main.tex:299-304`): even `n` receives color `χ₀(n / 2) ∈ {0, 1}` and odd `n`
receives color `2`. -/
def parityLiftColoring {R : ℕ} (hR : 1 ≤ R)
    (χ₀ : {m : ℕ // 1 ≤ m ∧ m ≤ R - 1} → Fin 2)
    (n : {m : ℕ // 1 ≤ m ∧ m ≤ 2 * R - 1}) : Fin 3 :=
  if hpar : n.1 % 2 = 0 then
    let c := χ₀ ⟨n.1 / 2, by have := n.2.1; have := n.2.2; omega⟩
    ⟨c.1, by omega⟩
  else 2

/-- Definitional unfolding of `parityLiftColoring`. -/
lemma parityLiftColoring_def {R : ℕ} (hR : 1 ≤ R)
    (χ₀ : {m : ℕ // 1 ≤ m ∧ m ≤ R - 1} → Fin 2)
    (n : {m : ℕ // 1 ≤ m ∧ m ≤ 2 * R - 1}) :
    parityLiftColoring hR χ₀ n =
      if hpar : n.1 % 2 = 0 then
        ⟨(χ₀ ⟨n.1 / 2, by have := n.2.1; have := n.2.2; omega⟩).1, by omega⟩
      else 2 := by rfl

private lemma val_parityLiftColoring_of_even {R : ℕ} (hR : 1 ≤ R)
    (χ₀ : {m : ℕ // 1 ≤ m ∧ m ≤ R - 1} → Fin 2)
    {n : {m : ℕ // 1 ≤ m ∧ m ≤ 2 * R - 1}} (he : n.1 % 2 = 0) :
    (parityLiftColoring hR χ₀ n).1 =
      (χ₀ ⟨n.1 / 2, by have := n.2.1; have := n.2.2; omega⟩).1 := by
  rw [parityLiftColoring_def]
  simp [he]

private lemma val_parityLiftColoring_of_odd {R : ℕ} (hR : 1 ≤ R)
    (χ₀ : {m : ℕ // 1 ≤ m ∧ m ≤ R - 1} → Fin 2)
    {n : {m : ℕ // 1 ≤ m ∧ m ≤ 2 * R - 1}} (ho : n.1 % 2 = 1) :
    (parityLiftColoring hR χ₀ n).1 = 2 := by
  have hne : ¬ n.1 % 2 = 0 := by omega
  rw [parityLiftColoring_def]
  simp [hne]

/-- Avoidance lemma (`main.tex:305-310`): if `χ₀` avoids monochromatic solutions of
`a x + b y + c z = d / 2` on `{1, ..., R - 1}`, then `parityLiftColoring hR χ₀` avoids zero-sum
solutions of `a x + b y + c z = d` on `{1, ..., 2 R - 1}`. -/
theorem not_isZeroSumTuple_parityLiftColoring {a b c d : ℤ} {R : ℕ} (hR : 1 ≤ R)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    {χ₀ : {m : ℕ // 1 ≤ m ∧ m ≤ R - 1} → Fin 2}
    (hχ₀ : ∀ y : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ R - 1},
      toPNatVec y ∈ eqThreeSolSet a b c (d / 2) → ¬ IsMonoTuple χ₀ y)
    {x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 2 * R - 1}}
    (hx : toPNatVec x ∈ eqThreeSolSet a b c d) :
    ¬ IsZeroSumTuple 3 (parityLiftColoring hR χ₀) x := by
  have hpar := even_all_or_one_even_two_odd_of_mem_eqThreeSolSet ha hb hc hd hx
  simp only [coe_toPNatVec_apply] at hpar
  rw [isZeroSumTuple_iff, Fin.sum_univ_three]
  rcases hpar with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · -- All three entries are even: pull back to `{1, ..., R - 1}`!
    let y : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ R - 1} := fun i ↦
      ⟨(x i).1 / 2, by
        have := (x i).2.1; have := (x i).2.2
        fin_cases i <;> dsimp at * <;> omega⟩
    have hy_sol : toPNatVec y ∈ eqThreeSolSet a b c (d / 2) := by
      rw [toPNatVec_mem_eqThreeSolSet_iff] at hx ⊢
      rcases hd with ⟨kd, rfl⟩
      have hx0 : ((x 0).1 : ℤ) = 2 * ((y 0).1 : ℤ) := by dsimp [y]; omega
      have hx1 : ((x 1).1 : ℤ) = 2 * ((y 1).1 : ℤ) := by dsimp [y]; omega
      have hx2 : ((x 2).1 : ℤ) = 2 * ((y 2).1 : ℤ) := by dsimp [y]; omega
      have hd2 : (kd + kd) / 2 = kd := by omega
      rw [hx0, hx1, hx2] at hx
      rw [hd2]
      linarith
    have hnot_mono := hχ₀ y hy_sol
    rw [isMonoTuple_iff] at hnot_mono
    have hc0 := val_parityLiftColoring_of_even hR χ₀ h0
    have hc1 := val_parityLiftColoring_of_even hR χ₀ h1
    have hc2 := val_parityLiftColoring_of_even hR χ₀ h2
    change ¬ ((parityLiftColoring hR χ₀ (x 0)).1 + (parityLiftColoring hR χ₀ (x 1)).1 +
      (parityLiftColoring hR χ₀ (x 2)).1) % 3 = 0
    rw [hc0, hc1, hc2]
    intro hsum
    have hb0 := (χ₀ (y 0)).2
    have hb1 := (χ₀ (y 1)).2
    have hb2 := (χ₀ (y 2)).2
    change ((χ₀ (y 0)).1 + (χ₀ (y 1)).1 + (χ₀ (y 2)).1) % 3 = 0 at hsum
    apply hnot_mono
    by_cases hall0 : (χ₀ (y 0)).1 = 0 ∧ (χ₀ (y 1)).1 = 0 ∧ (χ₀ (y 2)).1 = 0
    · refine ⟨0, fun i ↦ Fin.ext ?_⟩
      fin_cases i <;> simp [hall0]
    · have hall1 : (χ₀ (y 0)).1 = 1 ∧ (χ₀ (y 1)).1 = 1 ∧ (χ₀ (y 2)).1 = 1 := by omega
      refine ⟨1, fun i ↦ Fin.ext ?_⟩
      fin_cases i <;> simp [hall1]
  · -- `x 0` even, `x 1, x 2` odd: sum is `c + 2 + 2 ∈ {4, 5}`, not divisible by `3`.
    have hc0 := val_parityLiftColoring_of_even hR χ₀ h0
    have hc1 := val_parityLiftColoring_of_odd hR χ₀ h1
    have hc2 := val_parityLiftColoring_of_odd hR χ₀ h2
    have hb0 := (χ₀ ⟨(x 0).1 / 2, by have := (x 0).2.1; have := (x 0).2.2; omega⟩).2
    change ¬ ((parityLiftColoring hR χ₀ (x 0)).1 + (parityLiftColoring hR χ₀ (x 1)).1 +
      (parityLiftColoring hR χ₀ (x 2)).1) % 3 = 0
    rw [hc0, hc1, hc2]
    omega
  · -- `x 1` even, `x 0, x 2` odd.
    have hc0 := val_parityLiftColoring_of_odd hR χ₀ h0
    have hc1 := val_parityLiftColoring_of_even hR χ₀ h1
    have hc2 := val_parityLiftColoring_of_odd hR χ₀ h2
    have hb1 := (χ₀ ⟨(x 1).1 / 2, by have := (x 1).2.1; have := (x 1).2.2; omega⟩).2
    change ¬ ((parityLiftColoring hR χ₀ (x 0)).1 + (parityLiftColoring hR χ₀ (x 1)).1 +
      (parityLiftColoring hR χ₀ (x 2)).1) % 3 = 0
    rw [hc0, hc1, hc2]
    omega
  · -- `x 2` even, `x 0, x 1` odd.
    have hc0 := val_parityLiftColoring_of_odd hR χ₀ h0
    have hc1 := val_parityLiftColoring_of_odd hR χ₀ h1
    have hc2 := val_parityLiftColoring_of_even hR χ₀ h2
    have hb2 := (χ₀ ⟨(x 2).1 / 2, by have := (x 2).2.1; have := (x 2).2.2; omega⟩).2
    change ¬ ((parityLiftColoring hR χ₀ (x 0)).1 + (parityLiftColoring hR χ₀ (x 1)).1 +
      (parityLiftColoring hR χ₀ (x 2)).1) % 3 = 0
    rw [hc0, hc1, hc2]
    omega

/-- Parity-doubling lower bound (``, `main.tex:293-295`): for integers `a, b, c, d`
with `a, b, c` odd and `d` even such that both `R(ax + by + cz = d/2, 2)` and
`R(ax + by + cz = d, ℤ/3ℤ)` exist,
`2 R(ax + by + cz = d/2, 2) ≤ R(ax + by + cz = d, ℤ/3ℤ)`. -/
theorem two_mul_radoNumber_half_le_zeroSumRadoNumber {a b c d : ℤ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Even d)
    (hR2 : radoNumber (eqThreeSolSet a b c (d / 2)) 2 ≠ ⊤)
    (hRZ3 : zeroSumRadoNumber (eqThreeSolSet a b c d) 3 ≠ ⊤) :
    2 * radoNumber (eqThreeSolSet a b c (d / 2)) 2 ≤
      zeroSumRadoNumber (eqThreeSolSet a b c d) 3 := by
  rcases ENat.ne_top_iff_exists.mp hR2 with ⟨R, hR_eq⟩
  rw [← hR_eq]
  have hR_pos : 1 ≤ R := by
    have h1 := one_le_radoNumber (eqThreeSolSet a b c (d / 2)) 2
    rw [← hR_eq] at h1
    exact Nat.one_le_cast.mp h1
  have hnot_pred : ¬ HasMonoSolAt (eqThreeSolSet a b c (d / 2)) 2 (R - 1) := by
    rw [← lt_radoNumber_iff, ← hR_eq]
    exact Nat.cast_lt.mpr (by omega)
  have hnot_zeroSum : ¬ HasZeroSumSolAt (eqThreeSolSet a b c d) 3 (2 * R - 1) := by
    by_cases hR1 : R = 1
    · subst hR1
      rw [hasZeroSumSolAt_iff]
      rintro ⟨_, hcol⟩
      obtain ⟨x, hxS, _⟩ := hcol fun _ ↦ 2
      have hpar := even_all_or_one_even_two_odd_of_mem_eqThreeSolSet ha hb hc hd hxS
      simp only [coe_toPNatVec_apply] at hpar
      have hx0 := (x 0).2; have hx1 := (x 1).2; have hx2 := (x 2).2
      omega
    · have hR2_le : 2 ≤ R := by omega
      rw [hasMonoSolAt_iff] at hnot_pred
      push Not at hnot_pred
      obtain ⟨χ₀, hχ₀⟩ := hnot_pred (by omega)
      rw [hasZeroSumSolAt_iff]
      rintro ⟨_, hcol⟩
      obtain ⟨x, hxS, hxZ⟩ := hcol (parityLiftColoring hR_pos χ₀)
      exact not_isZeroSumTuple_parityLiftColoring hR_pos ha hb hc hd hχ₀ hxS hxZ
  have hlt := lt_zeroSumRadoNumber_iff.mpr hnot_zeroSum
  rcases ENat.ne_top_iff_exists.mp hRZ3 with ⟨M, hM_eq⟩
  rw [← hM_eq] at hlt ⊢
  have hlt_nat : 2 * R - 1 < M := Nat.cast_lt.mp hlt
  change ((2 * R : ℕ) : ℕ∞) ≤ (M : ℕ∞)
  exact Nat.cast_le.mpr (by omega)

/-! ### 3. Corollaries for Homogeneous and Shifted-Schur Equations (``,
``, ``) -/

/-- Homogeneous odd-coefficient non-EGZ corollary (``, `main.tex:314-320`): if
`L : a x + b y + c z = 0` has a finite `(ℤ/3ℤ)`-Rado number and `a, b, c` are odd integers, then
`L` admits no EGZ generalization. -/
theorem not_admitsEGZ_eqThree_zero_of_odd {a b c : ℤ}
    (hRZ3 : zeroSumRadoNumber (eqThreeSolSet a b c 0) 3 ≠ ⊤)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    ¬ AdmitsEGZ (eqThreeSolSet a b c 0) := by
  have hle2 := (radoNumber_two_le_zeroSumRadoNumber_three_and_le_three (eqThreeSolSet a b c 0)).1
  have hR2 : radoNumber (eqThreeSolSet a b c 0) 2 ≠ ⊤ := ne_top_of_le_ne_top hRZ3 hle2
  have hz0 : (0 : ℤ) / 2 = 0 := by omega
  have hdoub := two_mul_radoNumber_half_le_zeroSumRadoNumber ha hb hc Even.zero
    (by rwa [hz0]) hRZ3
  rw [hz0] at hdoub
  rcases ENat.ne_top_iff_exists.mp hR2 with ⟨R, hR_eq⟩
  rcases ENat.ne_top_iff_exists.mp hRZ3 with ⟨M, hM_eq⟩
  have hR_pos : 1 ≤ R := by
    have h1 := one_le_radoNumber (eqThreeSolSet a b c 0) 2
    rw [← hR_eq] at h1
    exact Nat.one_le_cast.mp h1
  rw [← hR_eq, ← hM_eq] at hdoub
  change ((2 * R : ℕ) : ℕ∞) ≤ (M : ℕ∞) at hdoub
  have hRM : 2 * R ≤ M := Nat.cast_le.mp hdoub
  apply not_admitsEGZ_of_lt
  change radoNumber (eqThreeSolSet a b c 0) 2 < zeroSumRadoNumber (eqThreeSolSet a b c 0) 3
  rw [← hR_eq, ← hM_eq]
  exact Nat.cast_lt.mpr (by omega)

/-- Negative even non-homogeneous non-EGZ corollary (``, `main.tex:323-346`): for
every negative even integer `d`, the equation `x + y - z = d` admits no EGZ generalization. -/
theorem not_admitsEGZ_shiftSchur_of_neg_even {d : ℤ}
    (hd_neg : d < 0) (hd_even : Even d) :
    ¬ AdmitsEGZ (eqThreeSolSet 1 1 (-1) d) := by
  have hd_le : d ≤ 0 := hd_neg.le
  have hd2_le : d / 2 ≤ 0 := by omega
  have hR_d : radoNumber (eqThreeSolSet 1 1 (-1) d) 2 = ((5 - 4 * d).toNat : ℕ∞) := by
    rw [eqThreeSolSet_def]
    exact radoNumber_nonhomogSchur_of_nonpos hd_le
  have hR_half : radoNumber (eqThreeSolSet 1 1 (-1) (d / 2)) 2 =
      ((5 - 4 * (d / 2)).toNat : ℕ∞) := by
    rw [eqThreeSolSet_def]
    exact radoNumber_nonhomogSchur_of_nonpos hd2_le
  have hRZ3 : zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) d) 3 ≠ ⊤ := by
    rw [eqThreeSolSet_def]
    exact zeroSumRadoNumber_nonhomogSchur_ne_top d
  have hR_half_fin : radoNumber (eqThreeSolSet 1 1 (-1) (d / 2)) 2 ≠ ⊤ :=
    hR_half ▸ ENat.natCast_ne_top _
  have hdoub := two_mul_radoNumber_half_le_zeroSumRadoNumber
    odd_one odd_one ⟨-1, by omega⟩ hd_even hR_half_fin hRZ3
  rcases ENat.ne_top_iff_exists.mp hRZ3 with ⟨M, hM_eq⟩
  rw [hR_half, ← hM_eq] at hdoub
  change ((2 * (5 - 4 * (d / 2)).toNat : ℕ) : ℕ∞) ≤ (M : ℕ∞) at hdoub
  have hM_ge : 2 * (5 - 4 * (d / 2)).toNat ≤ M := Nat.cast_le.mp hdoub
  have hgt : (5 - 4 * d).toNat < M := by
    rcases hd_even with ⟨k, rfl⟩
    omega
  apply not_admitsEGZ_of_lt
  change radoNumber (eqThreeSolSet 1 1 (-1) d) 2 < zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) d) 3
  rw [hR_d, ← hM_eq]
  exact Nat.cast_lt.mpr hgt

private lemma ceil_div_five_and_ten_eq {d : ℤ} (hd_pos : 0 < d)
    (hd_mod : d % 10 = 6 ∨ d % 10 = 8 ∨ d % 10 = 0) :
    (d - ⌈(d : ℚ) / 5⌉ + 1).toNat < 2 * (d / 2 - ⌈((d / 2 : ℤ) : ℚ) / 5⌉ + 1).toNat := by
  have hceil5 : ⌈(d : ℚ) / 5⌉ = (d + 4) / 5 := by
    apply (Int.ceil_eq_iff).mpr
    constructor
    · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have : ((d + 4) / 5 - 1) * 5 < d := by omega
      exact_mod_cast this
    · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have : d ≤ ((d + 4) / 5) * 5 := by omega
      exact_mod_cast this
  have hceil10 : ⌈((d / 2 : ℤ) : ℚ) / 5⌉ = (d / 2 + 4) / 5 := by
    apply (Int.ceil_eq_iff).mpr
    constructor
    · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have : ((d / 2 + 4) / 5 - 1) * 5 < d / 2 := by omega
      exact_mod_cast this
    · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have : d / 2 ≤ ((d / 2 + 4) / 5) * 5 := by omega
      exact_mod_cast this
  rw [hceil5, hceil10]
  omega

/-- Positive congruence non-EGZ corollary (``, `main.tex:348-371`): for every
positive integer `d` congruent to `6`, `8`, or `0` modulo `10`, the equation `x + y - z = d` admits
no EGZ generalization. -/
theorem not_admitsEGZ_shiftSchur_of_pos_mod_ten {d : ℤ}
    (hd_pos : 0 < d) (hd_mod : d % 10 = 6 ∨ d % 10 = 8 ∨ d % 10 = 0) :
    ¬ AdmitsEGZ (eqThreeSolSet 1 1 (-1) d) := by
  have hd_even : Even d := ⟨d / 2, by omega⟩
  have hd2_pos : 0 < d / 2 := by omega
  have hR_d : radoNumber (eqThreeSolSet 1 1 (-1) d) 2 =
      ((d - ⌈(d : ℚ) / 5⌉ + 1).toNat : ℕ∞) := by
    rw [eqThreeSolSet_def]
    exact radoNumber_nonhomogSchur_of_pos hd_pos
  have hR_half : radoNumber (eqThreeSolSet 1 1 (-1) (d / 2)) 2 =
      ((d / 2 - ⌈((d / 2 : ℤ) : ℚ) / 5⌉ + 1).toNat : ℕ∞) := by
    rw [eqThreeSolSet_def]
    exact radoNumber_nonhomogSchur_of_pos hd2_pos
  have hRZ3 : zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) d) 3 ≠ ⊤ := by
    rw [eqThreeSolSet_def]
    exact zeroSumRadoNumber_nonhomogSchur_ne_top d
  have hR_half_fin : radoNumber (eqThreeSolSet 1 1 (-1) (d / 2)) 2 ≠ ⊤ :=
    hR_half ▸ ENat.natCast_ne_top _
  have hdoub := two_mul_radoNumber_half_le_zeroSumRadoNumber
    odd_one odd_one ⟨-1, by omega⟩ hd_even hR_half_fin hRZ3
  rcases ENat.ne_top_iff_exists.mp hRZ3 with ⟨M, hM_eq⟩
  rw [hR_half, ← hM_eq] at hdoub
  change ((2 * (d / 2 - ⌈((d / 2 : ℤ) : ℚ) / 5⌉ + 1).toNat : ℕ) : ℕ∞) ≤ (M : ℕ∞) at hdoub
  have hM_ge : 2 * (d / 2 - ⌈((d / 2 : ℤ) : ℚ) / 5⌉ + 1).toNat ≤ M := Nat.cast_le.mp hdoub
  have hstrict := ceil_div_five_and_ten_eq hd_pos hd_mod
  apply not_admitsEGZ_of_lt
  change radoNumber (eqThreeSolSet 1 1 (-1) d) 2 < zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) d) 3
  rw [hR_d, ← hM_eq]
  exact Nat.cast_lt.mpr (lt_of_lt_of_le hstrict hM_ge)

/-! ### 4. Joint Non-Vacuity and Congruence Sharpness Witnesses -/

/-- Joint intended-domain inhabitation of all hypotheses of Theorem 3.1 (``) on a
non-homogeneous equation (`x + y - z = 6`). -/
theorem exists_odd_even_doubling_witness :
    ∃ a b c d : ℤ, d ≠ 0 ∧ Odd a ∧ Odd b ∧ Odd c ∧ Even d ∧
      radoNumber (eqThreeSolSet a b c (d / 2)) 2 ≠ ⊤ ∧
      zeroSumRadoNumber (eqThreeSolSet a b c d) 3 ≠ ⊤ ∧
      2 * radoNumber (eqThreeSolSet a b c (d / 2)) 2 ≤
        zeroSumRadoNumber (eqThreeSolSet a b c d) 3 := by
  refine ⟨1, 1, -1, 6, by omega, odd_one, odd_one, ⟨-1, by omega⟩, ⟨3, by omega⟩, ?_, ?_, ?_⟩
  · rw [eqThreeSolSet_def, radoNumber_nonhomogSchur_of_pos (by omega : (0 : ℤ) < 6 / 2)]
    exact ENat.natCast_ne_top _
  · rw [eqThreeSolSet_def]
    exact zeroSumRadoNumber_nonhomogSchur_ne_top 6
  · exact two_mul_radoNumber_half_le_zeroSumRadoNumber
      odd_one odd_one ⟨-1, by omega⟩ ⟨3, by omega⟩
      (by rw [eqThreeSolSet_def, radoNumber_nonhomogSchur_of_pos (by omega)];
          exact ENat.natCast_ne_top _)
      (by rw [eqThreeSolSet_def]; exact zeroSumRadoNumber_nonhomogSchur_ne_top 6)

/-- Positive congruence-sharpness witness for Corollary 3.4 (``): at `d = 2`
(`d ≡ 2 (mod 10)`, positive and even), `R(x + y - z = 2, 2) = R(x + y - z = 2, ℤ/3ℤ) = 2`, so
`x + y - z = 2` DOES admit an EGZ generalization. -/
theorem admitsEGZ_shiftSchur_two :
    radoNumber (eqThreeSolSet 1 1 (-1) 2) 2 = 2 ∧
      zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 2) 3 = 2 ∧
      AdmitsEGZ (eqThreeSolSet 1 1 (-1) 2) := by
  have hR2 : radoNumber (eqThreeSolSet 1 1 (-1) 2) 2 = 2 := by
    rw [eqThreeSolSet_def, radoNumber_nonhomogSchur_of_pos (by omega : (0 : ℤ) < 2)]
    have hceil : ⌈((2 : ℤ) : ℚ) / 5⌉ = 1 :=
      (Int.ceil_eq_iff).mpr ⟨by norm_num, by norm_num⟩
    rw [hceil]
    rfl
  have hle : (2 : ℕ∞) ≤ zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 2) 3 := by
    rw [← hR2]
    exact (radoNumber_two_le_zeroSumRadoNumber_three_and_le_three _).1
  have hge : zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 2) 3 ≤ 2 := by
    change zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 2) 3 ≤ ((2 : ℕ) : ℕ∞)
    rw [zeroSumRadoNumber_le_iff, hasZeroSumSolAt_iff]
    refine ⟨by omega, fun χ ↦ ?_⟩
    let p : {m : ℕ // 1 ≤ m ∧ m ≤ 2} := ⟨2, by omega⟩
    refine ⟨fun _ ↦ p, ?_, ?_⟩
    · rw [toPNatVec_mem_eqThreeSolSet_iff]
      dsimp [p]
    · exact IsZeroSumTuple.of_isMonoTuple rfl (IsMonoTuple.const χ p)
  have hRZ3 : zeroSumRadoNumber (eqThreeSolSet 1 1 (-1) 2) 3 = 2 := le_antisymm hge hle
  exact ⟨hR2, hRZ3, admitsEGZ_of_eq_coe hR2 hRZ3⟩

end Papers.arxiv_2109_07539
