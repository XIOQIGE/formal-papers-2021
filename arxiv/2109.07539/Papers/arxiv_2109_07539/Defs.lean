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

public import PaperLib.Combinatorics.Ramsey.RadoNumber
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Definitions, Floor Bounds, and Three-Variable Rado Setup (`arXiv:2109.07539v1`)

This module sets up the three-variable linear inequality and linear equation solution sets over
`ℕ+`, the three-variable specialization of the classical/zero-sum Rado inequality chain, the
integer floor bounds of Section 2 (``), and the auxiliary step functions `ψ`, `φ` and
four-branch Rado formula for `ax + by + cz + d < 0` (``) from Mario Huicochea and
Amanda Montejano, *Erdős-Ginzburg-Ziv type generalizations for linear equations and linear
inequalities in three variables*, `arXiv:2109.07539v1`.

## Main declarations

- `Papers.arxiv_2109_07539.ineqThreeSolSet`, `Papers.arxiv_2109_07539.eqThreeSolSet`:
  positive-integer solution sets of `ax + by + cz + d < 0` and `ax + by + cz = d`.
- `Papers.arxiv_2109_07539.radoNumber_two_le_zeroSumRadoNumber_three_and_le_three`,
  `Papers.arxiv_2109_07539.admitsEGZ_three_iff`: three-variable Rado chain (``)
  and EGZ equivalence.
- `Papers.arxiv_2109_07539.remark_floor_neg_mul_bounds`,
  `Papers.arxiv_2109_07539.floor_rat_div_neg_eq_ediv`: strict/non-strict integer floor bounds for
  `A < 0` (``).
- `Papers.arxiv_2109_07539.psiStep`, `Papers.arxiv_2109_07539.phiStep`,
  `Papers.arxiv_2109_07539.ineqThreeRadoFormula`: step functions and four-branch closed-form Rado
  number formula for ``.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.07539v1`), Sections 1–2:
- `` (`main.tex:101-103`, `main.tex:117`):
  `radoNumber_two_le_zeroSumRadoNumber_three_and_le_three`, `admitsEGZ_three_iff`.
- `main.tex:112`, `main.tex:138-139`, `main.tex:293-295`: `ineqThreeSolSet`, `eqThreeSolSet`.
- `` (`main.tex:130-136`): `remark_floor_neg_mul_lt_zero`,
  `remark_zero_le_floor_neg_mul`, `remark_floor_neg_mul_bounds`, `floor_rat_div_neg_eq_ediv`.
- `` (`main.tex:141-150`, `main.tex:170-173`, `main.tex:224-227`): `psiStep`,
  `phiStep`, `psiStep_mono`, `phiStep_mono`, `ineqThreeRadoFormula`, and its four branch
  evaluations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07539

open Combinatorics

/-! ### 1. Three-Variable Linear Inequality and Linear Equation Carriers -/

/-- Positive-integer solution set of the strict three-variable linear inequality
`L₃ : a x + b y + c z + d < 0`, specialized from `Combinatorics.linearStrictIneqSolSet`. -/
def ineqThreeSolSet (a b c d : ℤ) : Set (Fin 3 → ℕ+) :=
  linearStrictIneqSolSet ![a, b, c] d

/-- Definitional equality for `ineqThreeSolSet`. -/
lemma ineqThreeSolSet_def (a b c d : ℤ) :
    ineqThreeSolSet a b c d = linearStrictIneqSolSet ![a, b, c] d := by rfl

@[simp, grind =]
lemma mem_ineqThreeSolSet_iff {a b c d : ℤ} {x : Fin 3 → ℕ+} :
    x ∈ ineqThreeSolSet a b c d ↔
      a * ((x 0 : ℕ) : ℤ) + b * ((x 1 : ℕ) : ℤ) + c * ((x 2 : ℕ) : ℤ) + d < 0 := by
  rw [ineqThreeSolSet_def, mem_linearStrictIneqSolSet_iff, Fin.sum_univ_three]
  simp [add_assoc]

/-- Interval-tuple membership in `ineqThreeSolSet a b c d`. -/
lemma toPNatVec_mem_ineqThreeSolSet_iff {a b c d : ℤ} {n : ℕ}
    {x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ n}} :
    toPNatVec x ∈ ineqThreeSolSet a b c d ↔
      a * ((x 0).1 : ℤ) + b * ((x 1).1 : ℤ) + c * ((x 2).1 : ℤ) + d < 0 := by
  simp [mem_ineqThreeSolSet_iff]

/-- Positive-integer solution set of the three-variable linear equation `a x + b y + c z = d`,
specialized from `Combinatorics.linearEqSolSet`. -/
def eqThreeSolSet (a b c d : ℤ) : Set (Fin 3 → ℕ+) :=
  linearEqSolSet ![a, b, c] d

/-- Definitional equality for `eqThreeSolSet`. -/
lemma eqThreeSolSet_def (a b c d : ℤ) :
    eqThreeSolSet a b c d = linearEqSolSet ![a, b, c] d := by rfl

@[simp, grind =]
lemma mem_eqThreeSolSet_iff {a b c d : ℤ} {x : Fin 3 → ℕ+} :
    x ∈ eqThreeSolSet a b c d ↔
      a * ((x 0 : ℕ) : ℤ) + b * ((x 1 : ℕ) : ℤ) + c * ((x 2 : ℕ) : ℤ) = d := by
  rw [eqThreeSolSet_def, mem_linearEqSolSet_iff, Fin.sum_univ_three]
  simp [add_assoc]

/-- Interval-tuple membership in `eqThreeSolSet a b c d`. -/
lemma toPNatVec_mem_eqThreeSolSet_iff {a b c d : ℤ} {n : ℕ}
    {x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ n}} :
    toPNatVec x ∈ eqThreeSolSet a b c d ↔
      a * ((x 0).1 : ℤ) + b * ((x 1).1 : ℤ) + c * ((x 2).1 : ℤ) = d := by
  simp [mem_eqThreeSolSet_iff]

/-- Three-variable specialization of the fundamental inequality chain
`R(S, 2) ≤ R(S, ℤ/3ℤ) ≤ R(S, 3)` (``). -/
theorem radoNumber_two_le_zeroSumRadoNumber_three_and_le_three (S : Set (Fin 3 → ℕ+)) :
    radoNumber S 2 ≤ zeroSumRadoNumber S 3 ∧ zeroSumRadoNumber S 3 ≤ radoNumber S 3 :=
  ⟨by simpa using radoNumber_two_le_zeroSumRadoNumber S,
    by simpa using zeroSumRadoNumber_le_radoNumber S⟩

/-- Three-variable unfolding of `AdmitsEGZ S` as finiteness and equality of `R(S, 2)` and
`R(S, ℤ/3ℤ)`. -/
theorem admitsEGZ_three_iff {S : Set (Fin 3 → ℕ+)} :
    AdmitsEGZ S ↔
      radoNumber S 2 ≠ ⊤ ∧ zeroSumRadoNumber S 3 ≠ ⊤ ∧ radoNumber S 2 = zeroSumRadoNumber S 3 := by
  simp

/-! ### 2. Integer Floor Bounds (``) -/

/-- Agreement of the rational floor `⌊(B : ℚ) / (-A : ℚ)⌋` with Euclidean integer division
`B / (-A)` whenever `A < 0`. -/
theorem floor_rat_div_neg_eq_ediv {A B : ℤ} (hA : A < 0) :
    ⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ = B / (-A) := by
  have hpos : (0 : ℚ) < ((-A : ℤ) : ℚ) := by exact_mod_cast neg_pos.mpr hA
  apply (Int.floor_eq_iff).mpr
  constructor
  · rw [le_div_iff₀ hpos]
    have : (B / (-A)) * (-A) ≤ B := by
      have := Int.mul_ediv_add_emod B (-A)
      have := Int.emod_nonneg B (by omega : -A ≠ 0)
      linarith
    exact_mod_cast this
  · rw [div_lt_iff₀ hpos]
    have : B < (B / (-A) + 1) * (-A) := by
      have := Int.mul_ediv_add_emod B (-A)
      have := Int.emod_lt_of_pos B (by omega : 0 < -A)
      linarith
    exact_mod_cast this

/-- First inequality of Remark 2.1 (``): for integers `A < 0` and `B`,
`A * (⌊B / (-A)⌋ + 1) + B < 0`. -/
theorem remark_floor_neg_mul_lt_zero {A B : ℤ} (hA : A < 0) :
    A * (⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ + 1) + B < 0 := by
  have hAq : (A : ℚ) < 0 := by exact_mod_cast hA
  have hAq_ne : (A : ℚ) ≠ 0 := ne_of_lt hAq
  have hlt : (B : ℚ) / ((-A : ℤ) : ℚ) < (⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ : ℚ) + 1 :=
    Int.lt_floor_add_one _
  have hmul : (A : ℚ) * ((⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ : ℚ) + 1) <
      (A : ℚ) * ((B : ℚ) / ((-A : ℤ) : ℚ)) :=
    mul_lt_mul_of_neg_left hlt hAq
  have hcancel : (A : ℚ) * ((B : ℚ) / ((-A : ℤ) : ℚ)) = -(B : ℚ) := by
    push_cast
    field_simp [hAq_ne]
  have hq : (A : ℚ) * ((⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ : ℚ) + 1) + (B : ℚ) < 0 := by
    linarith
  exact_mod_cast hq

/-- Second inequality of Remark 2.1 (``): for integers `A < 0` and `B`,
`0 ≤ A * ⌊B / (-A)⌋ + B`. -/
theorem remark_zero_le_floor_neg_mul {A B : ℤ} (hA : A < 0) :
    0 ≤ A * ⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ + B := by
  have hAq : (A : ℚ) < 0 := by exact_mod_cast hA
  have hAq_ne : (A : ℚ) ≠ 0 := ne_of_lt hAq
  have hle : (⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ : ℚ) ≤ (B : ℚ) / ((-A : ℤ) : ℚ) :=
    Int.floor_le _
  have hmul : (A : ℚ) * ((B : ℚ) / ((-A : ℤ) : ℚ)) ≤
      (A : ℚ) * (⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ : ℚ) :=
    mul_le_mul_of_nonpos_left hle hAq.le
  have hcancel : (A : ℚ) * ((B : ℚ) / ((-A : ℤ) : ℚ)) = -(B : ℚ) := by
    push_cast
    field_simp [hAq_ne]
  have hq : (0 : ℚ) ≤ (A : ℚ) * (⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ : ℚ) + (B : ℚ) := by
    linarith
  exact_mod_cast hq

/-- Combined two-sided bound of Remark 2.1 (``): for integers `A < 0` and `B`,
`A * (⌊B / (-A)⌋ + 1) + B < 0 ≤ A * ⌊B / (-A)⌋ + B`. -/
theorem remark_floor_neg_mul_bounds {A B : ℤ} (hA : A < 0) :
    A * (⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ + 1) + B < 0 ∧
      0 ≤ A * ⌊(B : ℚ) / ((-A : ℤ) : ℚ)⌋ + B :=
  ⟨remark_floor_neg_mul_lt_zero hA, remark_zero_le_floor_neg_mul hA⟩

/-! ### 3. Step Functions `ψ`, `φ` and Four-Branch Closed-Form Rado Formula (``) -/

/-- Auxiliary step function `ψ(x) = ⌊(c x + d) / (-a - b)⌋ + 1` from Case 2 (`a ≤ b < 0 < c`) of
Theorem 2.2 (``). -/
noncomputable def psiStep (a b c d x : ℤ) : ℤ :=
  ⌊((c * x + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1

/-- Definitional equality for `psiStep`. -/
lemma psiStep_def (a b c d x : ℤ) :
    psiStep a b c d x = ⌊((c * x + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1 := by rfl

/-- Monotonicity of `psiStep a b c d` when `a + b < 0` and `0 ≤ c`. -/
theorem psiStep_mono {a b c d x y : ℤ} (hab : a + b < 0) (hc : 0 ≤ c) (hxy : x ≤ y) :
    psiStep a b c d x ≤ psiStep a b c d y := by
  rw [psiStep_def, psiStep_def]
  have hden : (0 : ℚ) ≤ ((-a - b : ℤ) : ℚ) := by
    have : (0 : ℤ) ≤ -a - b := by omega
    exact_mod_cast this
  have hnum : ((c * x + d : ℤ) : ℚ) ≤ ((c * y + d : ℤ) : ℚ) := by
    have : c * x + d ≤ c * y + d := by linarith [mul_le_mul_of_nonneg_left hxy hc]
    exact_mod_cast this
  have hfl := Int.floor_mono (div_le_div_of_nonneg_right hnum hden)
  linarith

/-- Auxiliary step function `φ(x) = ⌊((b + c) x + d) / (-a)⌋ + 1` from Case 3 (`a < 0 < b ≤ c`) of
Theorem 2.2 (``). -/
noncomputable def phiStep (a b c d x : ℤ) : ℤ :=
  ⌊(((b + c) * x + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1

/-- Definitional equality for `phiStep`. -/
lemma phiStep_def (a b c d x : ℤ) :
    phiStep a b c d x = ⌊(((b + c) * x + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1 := by rfl

/-- Monotonicity of `phiStep a b c d` when `a < 0` and `0 ≤ b + c`. -/
theorem phiStep_mono {a b c d x y : ℤ} (ha : a < 0) (hbc : 0 ≤ b + c) (hxy : x ≤ y) :
    phiStep a b c d x ≤ phiStep a b c d y := by
  rw [phiStep_def, phiStep_def]
  have hden : (0 : ℚ) ≤ ((-a : ℤ) : ℚ) := by
    have : (0 : ℤ) ≤ -a := by omega
    exact_mod_cast this
  have hnum : (((b + c) * x + d : ℤ) : ℚ) ≤ (((b + c) * y + d : ℤ) : ℚ) := by
    have : (b + c) * x + d ≤ (b + c) * y + d := by linarith [mul_le_mul_of_nonneg_left hxy hbc]
    exact_mod_cast this
  have hfl := Int.floor_mono (div_le_div_of_nonneg_right hnum hden)
  linarith

/-- Closed-form integer expression for `R(L₃, 2) = R(L₃, ℤ/3ℤ)` across the four cases of Theorem
2.2 (``, `main.tex:144-149`) for `a ≤ b ≤ c` with `a b c ≠ 0`. -/
noncomputable def ineqThreeRadoFormula (a b c d : ℤ) : ℤ :=
  if a + b + c + d < 0 then 1
  else if c < 0 then ⌊(d : ℚ) / ((-a - b - c : ℤ) : ℚ)⌋ + 1
  else if b < 0 then
    ⌊((c * (⌊((c + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
      ((-a - b : ℤ) : ℚ)⌋ + 1
  else
    ⌊(((b + c) * (⌊((b + c + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
      ((-a : ℤ) : ℚ)⌋ + 1

/-- Definitional unfolding of `ineqThreeRadoFormula`. -/
lemma ineqThreeRadoFormula_def (a b c d : ℤ) :
    ineqThreeRadoFormula a b c d =
      if a + b + c + d < 0 then 1
      else if c < 0 then ⌊(d : ℚ) / ((-a - b - c : ℤ) : ℚ)⌋ + 1
      else if b < 0 then
        ⌊((c * (⌊((c + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
          ((-a - b : ℤ) : ℚ)⌋ + 1
      else
        ⌊(((b + c) * (⌊((b + c + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
          ((-a : ℤ) : ℚ)⌋ + 1 := by rfl

/-- Branch 1 of `ineqThreeRadoFormula`: `σ = a + b + c + d < 0`. -/
theorem ineqThreeRadoFormula_of_sum_lt_zero {a b c d : ℤ} (hσ : a + b + c + d < 0) :
    ineqThreeRadoFormula a b c d = 1 := by
  rw [ineqThreeRadoFormula_def]
  simp [hσ]

/-- Branch 2 of `ineqThreeRadoFormula`: `σ ≥ 0` and `a ≤ b ≤ c < 0`. -/
theorem ineqThreeRadoFormula_of_all_neg {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hc : c < 0) :
    ineqThreeRadoFormula a b c d = ⌊(d : ℚ) / ((-a - b - c : ℤ) : ℚ)⌋ + 1 := by
  have hnσ : ¬ a + b + c + d < 0 := not_lt.mpr hσ
  rw [ineqThreeRadoFormula_def]
  simp [hnσ, hc]

/-- Branch 3 of `ineqThreeRadoFormula`: `σ ≥ 0` and `a ≤ b < 0 < c`, expressed both directly and as
`ψ(ψ(1))`. -/
theorem ineqThreeRadoFormula_of_two_neg_one_pos {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hb : b < 0) (hc : 0 < c) :
    ineqThreeRadoFormula a b c d =
        ⌊((c * (⌊((c + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
          ((-a - b : ℤ) : ℚ)⌋ + 1 ∧
      ineqThreeRadoFormula a b c d = psiStep a b c d (psiStep a b c d 1) := by
  have hnσ : ¬ a + b + c + d < 0 := not_lt.mpr hσ
  have hnc : ¬ c < 0 := not_lt.mpr hc.le
  have hval : ineqThreeRadoFormula a b c d =
      ⌊((c * (⌊((c + d : ℤ) : ℚ) / ((-a - b : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
        ((-a - b : ℤ) : ℚ)⌋ + 1 := by
    rw [ineqThreeRadoFormula_def]
    simp [hnσ, hnc, hb]
  refine ⟨hval, ?_⟩
  rw [hval, psiStep_def, psiStep_def, mul_one]

/-- Branch 4 of `ineqThreeRadoFormula`: `σ ≥ 0` and `a < 0 < b ≤ c`, expressed both directly and as
`φ(φ(1))`. -/
theorem ineqThreeRadoFormula_of_one_neg_two_pos {a b c d : ℤ}
    (hσ : 0 ≤ a + b + c + d) (hb : 0 < b) (hbc : b ≤ c) :
    ineqThreeRadoFormula a b c d =
        ⌊(((b + c) * (⌊((b + c + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
          ((-a : ℤ) : ℚ)⌋ + 1 ∧
      ineqThreeRadoFormula a b c d = phiStep a b c d (phiStep a b c d 1) := by
  have hnσ : ¬ a + b + c + d < 0 := not_lt.mpr hσ
  have hnc : ¬ c < 0 := not_lt.mpr (hb.le.trans hbc)
  have hnb : ¬ b < 0 := not_lt.mpr hb.le
  have hval : ineqThreeRadoFormula a b c d =
      ⌊(((b + c) * (⌊((b + c + d : ℤ) : ℚ) / ((-a : ℤ) : ℚ)⌋ + 1) + d : ℤ) : ℚ) /
        ((-a : ℤ) : ℚ)⌋ + 1 := by
    rw [ineqThreeRadoFormula_def]
    simp [hnσ, hnc, hnb]
  refine ⟨hval, ?_⟩
  rw [hval, phiStep_def, phiStep_def, mul_one]

end Papers.arxiv_2109_07539
