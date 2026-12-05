module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ling Zou, "Understand Slope Limiter - Graphically", arXiv:2102.04435,
https://arxiv.org/abs/2102.04435 (source dated 2021-02-08). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2102_04435.HighResLimiters
public import Papers.arxiv_2102_04435.NonuniformMesh

/-!
# Formalization Notes for Eq. (32): Berger--Aftosmis--Murman Non-Uniform Limiter

Formalization and verified counterexamples on genuine `ℝ`, `ℤ → ℝ`, and `StrictMono` grid
carriers for the two typographical discrepancies in Eq. (32) of Ling Zou,
*Understand Slope Limiter - Graphically* (`arXiv:2102.04435`,
`slope-limiter-arxiv.tex`, lines 715--722), together with a
summary showing that `repairedBergerVanLeer` resolves both discrepancies.

## Main declarations

- **Verbatim and intermediate formulas & asymmetric grid**:
  `rawPaperBergerFormula`, `rawPaperBergerFormula_def`, `rawPaperBergerFormula_eq_of_mem_left`,
  `rawPaperBergerFormula_eq_of_mem_right`, `rawPaperBergerFormula_eq_zero_of_notMem_Icc`,
  `prefactorFixedPaperBergerFormula`, `prefactorFixedPaperBergerFormula_def`,
  `prefactorFixedPaperBergerFormula_eq_of_mem_left`,
  `prefactorFixedPaperBergerFormula_eq_of_mem_right`,
  `prefactorFixedPaperBergerFormula_eq_zero_of_notMem_Icc`,
  `rawPaperBergerFormula_eq_half_prefactorFixed`, `errataAsymmetricGrid`,
  `errataAsymmetricGrid_def`, `strictMono_errataAsymmetricGrid`,
  `stretchLeft_errataAsymmetricGrid_zero`, `stretchRight_errataAsymmetricGrid_zero`.
- **Discrepancy 1 (factor-of-2 outer scaling mismatch)**:
  `rawPaperBergerFormula_one_one_eq_of_mem_Icc`, `rawPaperBergerFormula_one_one_eq`,
  `rawPaperBergerFormula_one_one_half`,
  `rawPaperBergerFormula_one_one_half_lt_uniformHighResLower`, `rawPaperBergerFormula_f2`,
  `not_isUniformHighResTVD_rawPaperBergerFormula_one_one`,
  `not_isNonuniformHighResTVD_rawPaperBergerFormula`.
- **Discrepancy 2 (right-branch denominator `f_2` instead of `1 - f_2`)**:
  `nonuniformF2_one_two`, `prefactorFixedPaperBergerFormula_one_two_lt_of_mem_Ioo`,
  `rawPaperBergerFormula_one_two_lt_of_mem_Ioo`,
  `not_continuousOn_rawPaperBergerFormula_one_two`,
  `not_continuousOn_prefactorFixedPaperBergerFormula_one_two`,
  `nonuniformF2_one_eighth_two`, `prefactorFixedPaperBergerFormula_neg_counterexample`,
  `rawPaperBergerFormula_neg_counterexample`,
  `not_isNonuniformTVD_rawPaperBergerFormula_counterexample`,
  `not_isNonuniformTVD_prefactorFixedPaperBergerFormula_counterexample`,
  `not_isNonuniformHighResTVD_prefactorFixedPaperBergerFormula_counterexample`,
  `limitedSlopeNonuniform_rawPaperBergerFormula_neg`,
  `limitedSlopeNonuniform_prefactorFixedPaperBergerFormula_neg`.
- **Verified repair summary**:
  `repairedBergerVanLeer_fixes_eq32`.

## Source correspondence

- `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, Section 4,
  Eq. (32), lines 715--722, scaling Eq. (38) of Berger, Aftosmis, and Murman (2005)):
  - Verbatim printed Eq. (32): `rawPaperBergerFormula`.
  - Intermediate formula with outer factor `(2 + a + b)` restored:
    `prefactorFixedPaperBergerFormula`.
  - Factor-of-2 outer scaling mismatch: `rawPaperBergerFormula_one_one_eq_of_mem_Icc`,
    `rawPaperBergerFormula_one_one_eq`, `rawPaperBergerFormula_one_one_half`,
    `rawPaperBergerFormula_f2`, `not_isUniformHighResTVD_rawPaperBergerFormula_one_one`,
    `not_isNonuniformHighResTVD_rawPaperBergerFormula`.
  - Right-branch denominator mismatch (`f_2` vs `1 - f_2`):
    `not_continuousOn_rawPaperBergerFormula_one_two`,
    `not_continuousOn_prefactorFixedPaperBergerFormula_one_two`,
    `rawPaperBergerFormula_neg_counterexample`,
    `prefactorFixedPaperBergerFormula_neg_counterexample`,
    `not_isNonuniformTVD_rawPaperBergerFormula_counterexample`,
    `not_isNonuniformTVD_prefactorFixedPaperBergerFormula_counterexample`,
    `not_isNonuniformHighResTVD_prefactorFixedPaperBergerFormula_counterexample`,
    `limitedSlopeNonuniform_rawPaperBergerFormula_neg`,
    `limitedSlopeNonuniform_prefactorFixedPaperBergerFormula_neg`.
  - Repaired formula summary: `repairedBergerVanLeer_fixes_eq32`.

## Formalization Notes

- In Eq. (32) of `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, lines 715--722), scaling
  Eq. (38) of Berger, Aftosmis, and Murman (2005), the printed piecewise formula exhibits two
  statement discrepancies:
  1. **Outer scaling factor**: the printed prefactor is `(2 + a + b) / 2` instead of
     `2 + a + b`. On uniform meshes (`a = b = 1`), Eq. (32) evaluates to `2 * f * (1 - f)`,
     half of `vanLeerLimiter f`, so at `f = 1 / 2` it takes the value `1 / 2` rather than `1`;
     for every `a, b > 0`, it evaluates to `1 / 2` at `f_2 = (1 + a) / (2 + a + b)`, violating
     linear exactness `phi(f_2) = 1` and `IsNonuniformHighResTVD a b`.
  2. **Right-branch denominator**: for `f > f_2`, the printed denominator inside the power
     `((1 - f) / f_2) ^ (1 / b)` is `f_2` rather than `1 - f_2`. At `(a, b) = (1, 2)` this
     causes a jump discontinuity at `f = f_2 = 2 / 5` even after restoring the outer factor
     `2 + a + b`; at `(a, b) = (1 / 8, 2)` (realized on `errataAsymmetricGrid` at cell `0`),
     the formula becomes strictly negative at `f = 1 / 3`, violating `IsNonuniformTVD` and
     producing a strictly negative limited slope on strictly increasing cell averages.
- Both discrepancies are resolved by `repairedBergerVanLeer` in
  `Papers/arxiv_2102_04435/NonuniformMesh.lean` (`repairedBergerVanLeer_fixes_eq32`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04435

open NumericalAnalysis.FiniteVolume

open scoped Topology

/-! ### Verbatim Eq. (32) Formula, Prefactor-Fixed Formula, and Asymmetric Grid -/

section VerbatimAndGrid

/-- Verbatim printed Eq. (32) non-uniform limiter formula from `slope-limiter-arxiv.tex`
(lines 715--722) on $[0, 1]$, extended by $0$ outside $[0, 1]$: uses the printed outer prefactor
$(2 + a + b) / 2$ and the printed denominator $f_2$ in the right branch $f > f_2$. -/
noncomputable def rawPaperBergerFormula (a b f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then
    if f ≤ nonuniformF2 a b then
      ((2 + a + b) / 2) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
    else
      ((2 + a + b) / 2) * (1 - f) *
        (1 - (b / (1 + b)) * ((1 - f) / nonuniformF2 a b) ^ (1 / b))
  else 0

/-- Defining equation of `rawPaperBergerFormula`. -/
theorem rawPaperBergerFormula_def (a b f : ℝ) :
    rawPaperBergerFormula a b f =
      if f ∈ Set.Icc (0 : ℝ) 1 then
        if f ≤ nonuniformF2 a b then
          ((2 + a + b) / 2) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
        else
          ((2 + a + b) / 2) * (1 - f) *
            (1 - (b / (1 + b)) * ((1 - f) / nonuniformF2 a b) ^ (1 / b))
      else 0 := rfl

/-- Left branch evaluation of `rawPaperBergerFormula` on $[0, f_2] \cap [0, 1]$. -/
theorem rawPaperBergerFormula_eq_of_mem_left {a b f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hf2 : f ≤ nonuniformF2 a b) :
    rawPaperBergerFormula a b f =
      ((2 + a + b) / 2) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) := by
  rw [rawPaperBergerFormula_def]; simp only [hf, hf2, ↓reduceIte]

/-- Right branch evaluation of `rawPaperBergerFormula` on $(f_2, 1] \cap [0, 1]$. -/
theorem rawPaperBergerFormula_eq_of_mem_right {a b f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hf2 : nonuniformF2 a b < f) :
    rawPaperBergerFormula a b f =
      ((2 + a + b) / 2) * (1 - f) *
        (1 - (b / (1 + b)) * ((1 - f) / nonuniformF2 a b) ^ (1 / b)) := by
  rw [rawPaperBergerFormula_def]; simp only [hf, not_le.mpr hf2, ↓reduceIte]

/-- `rawPaperBergerFormula` vanishes outside $[0, 1]$. -/
theorem rawPaperBergerFormula_eq_zero_of_notMem_Icc {a b f : ℝ} (hf : f ∉ Set.Icc (0 : ℝ) 1) :
    rawPaperBergerFormula a b f = 0 := by
  rw [rawPaperBergerFormula_def]; simp only [hf, ↓reduceIte]

/-- Intermediate variant of Eq. (32) with the outer scaling factor $(2 + a + b) / 2$ replaced
by $2 + a + b$, while keeping the printed denominator $f_2$ in the right branch $f > f_2$. -/
noncomputable def prefactorFixedPaperBergerFormula (a b f : ℝ) : ℝ :=
  if f ∈ Set.Icc (0 : ℝ) 1 then
    if f ≤ nonuniformF2 a b then
      (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
    else
      (2 + a + b) * (1 - f) *
        (1 - (b / (1 + b)) * ((1 - f) / nonuniformF2 a b) ^ (1 / b))
  else 0

/-- Defining equation of `prefactorFixedPaperBergerFormula`. -/
theorem prefactorFixedPaperBergerFormula_def (a b f : ℝ) :
    prefactorFixedPaperBergerFormula a b f =
      if f ∈ Set.Icc (0 : ℝ) 1 then
        if f ≤ nonuniformF2 a b then
          (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a))
        else
          (2 + a + b) * (1 - f) *
            (1 - (b / (1 + b)) * ((1 - f) / nonuniformF2 a b) ^ (1 / b))
      else 0 := rfl

/-- Left branch evaluation of `prefactorFixedPaperBergerFormula` on $[0, f_2] \cap [0, 1]$. -/
theorem prefactorFixedPaperBergerFormula_eq_of_mem_left {a b f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hf2 : f ≤ nonuniformF2 a b) :
    prefactorFixedPaperBergerFormula a b f =
      (2 + a + b) * f * (1 - (a / (1 + a)) * (f / nonuniformF2 a b) ^ (1 / a)) := by
  rw [prefactorFixedPaperBergerFormula_def]; simp only [hf, hf2, ↓reduceIte]

/-- Right branch evaluation of `prefactorFixedPaperBergerFormula` on $(f_2, 1] \cap [0, 1]$. -/
theorem prefactorFixedPaperBergerFormula_eq_of_mem_right {a b f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hf2 : nonuniformF2 a b < f) :
    prefactorFixedPaperBergerFormula a b f =
      (2 + a + b) * (1 - f) *
        (1 - (b / (1 + b)) * ((1 - f) / nonuniformF2 a b) ^ (1 / b)) := by
  rw [prefactorFixedPaperBergerFormula_def]; simp only [hf, not_le.mpr hf2, ↓reduceIte]

/-- `prefactorFixedPaperBergerFormula` vanishes outside $[0, 1]$. -/
theorem prefactorFixedPaperBergerFormula_eq_zero_of_notMem_Icc {a b f : ℝ}
    (hf : f ∉ Set.Icc (0 : ℝ) 1) : prefactorFixedPaperBergerFormula a b f = 0 := by
  rw [prefactorFixedPaperBergerFormula_def]; simp only [hf, ↓reduceIte]

/-- Exact factor-of-2 relation between the verbatim printed Eq. (32) formula and its
prefactor-corrected variant. -/
theorem rawPaperBergerFormula_eq_half_prefactorFixed (a b f : ℝ) :
    rawPaperBergerFormula a b f = prefactorFixedPaperBergerFormula a b f / 2 := by
  rw [rawPaperBergerFormula_def, prefactorFixedPaperBergerFormula_def]
  split_ifs <;> ring

/-- Non-uniform grid with cell widths $\Delta x_{-1} = 1/8$, $\Delta x_0 = 1$, and
$\Delta x_1 = 2$, yielding asymmetric stretching ratios $a = 1/8$ and $b = 2$ at cell $i = 0$. -/
noncomputable def errataAsymmetricGrid (j : ℤ) : ℝ :=
  if j < 0 then (j : ℝ) / 8 else if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) + 1

/-- Defining equation of `errataAsymmetricGrid`. -/
theorem errataAsymmetricGrid_def (j : ℤ) :
    errataAsymmetricGrid j =
      if j < 0 then (j : ℝ) / 8 else if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) + 1 := rfl

/-- `errataAsymmetricGrid` is strictly increasing on $\mathbb{Z}$. -/
theorem strictMono_errataAsymmetricGrid : StrictMono errataAsymmetricGrid := by
  have hstep : ∀ k : ℤ, errataAsymmetricGrid k < errataAsymmetricGrid (k + 1) := by
    intro k
    rw [errataAsymmetricGrid_def, errataAsymmetricGrid_def]
    rcases lt_trichotomy k (-1) with hk | rfl | hk
    · have hk1 : k + 1 < 0 := by omega
      have hk0 : k < 0 := by omega
      simp only [hk0, hk1, ↓reduceIte, Int.cast_add, Int.cast_one]
      linarith
    · norm_num
    · rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · have h1 : ¬ k < 0 := by omega
          have h2 : ¬ k + 1 < 0 := by omega
          have h3 : k + 1 ≠ 0 := by omega
          have h4 : k + 1 ≠ 1 := by omega
          simp only [h1, h2, hk0, hk1, h3, h4, ↓reduceIte, Int.cast_add, Int.cast_one]
          linarith
  exact strictMono_int_of_lt_succ hstep

/-- Left stretching ratio at cell $0$ of `errataAsymmetricGrid` equals $1/8$. -/
theorem stretchLeft_errataAsymmetricGrid_zero :
    stretchLeft errataAsymmetricGrid 0 = 1 / 8 := by
  simp only [stretchLeft_def, nonuniformCellWidth_def, errataAsymmetricGrid_def]; norm_num

/-- Right stretching ratio at cell $0$ of `errataAsymmetricGrid` equals $2$. -/
theorem stretchRight_errataAsymmetricGrid_zero :
    stretchRight errataAsymmetricGrid 0 = 2 := by
  simp only [stretchRight_def, nonuniformCellWidth_def, errataAsymmetricGrid_def]; norm_num

end VerbatimAndGrid

/-! ### Discrepancy 1: Factor-of-2 Outer Scaling Mismatch -/

section FactorOfTwoDiscrepancy

/-- On $[0, 1]$ for uniform stretching $a = b = 1$, `rawPaperBergerFormula 1 1 f` evaluates to
$2 f (1 - f)$ (half of `vanLeerLimiter`). -/
theorem rawPaperBergerFormula_one_one_eq_of_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    rawPaperBergerFormula 1 1 f = 2 * f * (1 - f) := by
  rcases le_or_gt f (nonuniformF2 1 1) with hle | hgt
  · rw [rawPaperBergerFormula_eq_of_mem_left hf hle, nonuniformF2_one_one, div_one, Real.rpow_one]
    ring
  · rw [rawPaperBergerFormula_eq_of_mem_right hf hgt, nonuniformF2_one_one, div_one, Real.rpow_one]
    ring

/-- Globally on $\mathbb{R}$, `rawPaperBergerFormula 1 1 f` is half of `vanLeerLimiter f`. -/
theorem rawPaperBergerFormula_one_one_eq (f : ℝ) :
    rawPaperBergerFormula 1 1 f = vanLeerLimiter f / 2 := by
  by_cases hf : f ∈ Set.Icc (0 : ℝ) 1
  · rw [rawPaperBergerFormula_one_one_eq_of_mem_Icc hf, vanLeerLimiter_eq_of_mem_Icc hf]
    ring
  · rw [rawPaperBergerFormula_eq_zero_of_notMem_Icc hf, vanLeerLimiter_eq_zero_of_notMem_Icc hf]
    ring

/-- At $f = 1 / 2$ on a uniform mesh ($a = b = 1$), `rawPaperBergerFormula 1 1 (1 / 2) = 1 / 2`,
whereas `vanLeerLimiter (1 / 2) = 1`. -/
theorem rawPaperBergerFormula_one_one_half :
    rawPaperBergerFormula 1 1 (1 / 2) = 1 / 2 := by
  rw [rawPaperBergerFormula_one_one_eq_of_mem_Icc (by norm_num)]; norm_num

/-- At $f = 1 / 2$, `rawPaperBergerFormula 1 1 (1 / 2)` falls strictly below the uniform
high-resolution TVD lower bound `uniformHighResLower (1 / 2) = 1`. -/
theorem rawPaperBergerFormula_one_one_half_lt_uniformHighResLower :
    rawPaperBergerFormula 1 1 (1 / 2) < uniformHighResLower (1 / 2) := by
  rw [rawPaperBergerFormula_one_one_half, uniformHighResLower_eq_piecewise]
  norm_num

/-- For all $a, b > 0$, `rawPaperBergerFormula a b (nonuniformF2 a b) = 1 / 2` instead of $1$. -/
theorem rawPaperBergerFormula_f2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rawPaperBergerFormula a b (nonuniformF2 a b) = 1 / 2 := by
  have hmem : nonuniformF2 a b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (nonuniformF1_pos hb).le (nonuniformF1_lt_nonuniformF2 ha hb).le,
      le_trans (nonuniformF2_lt_nonuniformF3 ha hb).le (nonuniformF3_lt_one ha).le⟩
  rw [rawPaperBergerFormula_eq_half_prefactorFixed,
    prefactorFixedPaperBergerFormula_eq_of_mem_left hmem le_rfl,
    ← repairedBergerVanLeer_eq_of_mem_left hmem le_rfl, repairedBergerVanLeer_f2 ha hb]

/-- On a uniform mesh ($a = b = 1$), `rawPaperBergerFormula 1 1` fails `IsUniformHighResTVD`. -/
theorem not_isUniformHighResTVD_rawPaperBergerFormula_one_one :
    ¬ IsUniformHighResTVD (rawPaperBergerFormula 1 1) := by
  intro h
  have hhalf := h.apply_half
  rw [rawPaperBergerFormula_one_one_half] at hhalf
  norm_num at hhalf

/-- For all $a, b > 0$, `rawPaperBergerFormula a b` fails `IsNonuniformHighResTVD a b` because it
evaluates to $1 / 2$ rather than $1$ at $f_2$. -/
theorem not_isNonuniformHighResTVD_rawPaperBergerFormula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ IsNonuniformHighResTVD a b (rawPaperBergerFormula a b) := by
  intro h
  have hf2 := h.apply_f2 ha hb
  rw [rawPaperBergerFormula_f2 ha hb] at hf2
  norm_num at hf2

end FactorOfTwoDiscrepancy

/-! ### Discrepancy 2: Right-Branch Denominator `f_2` Instead of `1 - f_2` -/

section DenominatorDiscrepancy

/-- Exact crossover value $f_2(1, 2) = 2 / 5$. -/
theorem nonuniformF2_one_two : nonuniformF2 1 2 = 2 / 5 := by
  rw [nonuniformF2_def]; norm_num

private lemma rpow_half_gt_eleven_tenths {f : ℝ} (hf : f ∈ Set.Ioo (2 / 5 : ℝ) (11 / 25)) :
    (11 / 10 : ℝ) < ((1 - f) / (2 / 5)) ^ (1 / 2 : ℝ) := by
  have hgt75 : (7 / 5 : ℝ) < (1 - f) / (2 / 5) := by linarith [hf.2]
  have hsq : (11 / 10 : ℝ) ^ (2 : ℝ) < (1 - f) / (2 / 5) := by
    have h121 : (11 / 10 : ℝ) ^ (2 : ℝ) < 7 / 5 := by norm_num
    exact lt_trans h121 hgt75
  have hrpow := Real.rpow_lt_rpow (by norm_num) hsq (by norm_num : (0 : ℝ) < 1 / 2)
  rwa [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one] at hrpow

/-- On $(2/5, 11/25)$ at $(a, b) = (1, 2)$, `prefactorFixedPaperBergerFormula 1 2 f < 4 / 5`,
strictly below its left-limit value $1$ at $f_2 = 2 / 5$. -/
theorem prefactorFixedPaperBergerFormula_one_two_lt_of_mem_Ioo {f : ℝ}
    (hf : f ∈ Set.Ioo (2 / 5 : ℝ) (11 / 25)) :
    prefactorFixedPaperBergerFormula 1 2 f < 4 / 5 := by
  have hf_cc : f ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hf.1], by linarith [hf.2]⟩
  have hf2 : nonuniformF2 1 2 < f := by rw [nonuniformF2_one_two]; exact hf.1
  rw [prefactorFixedPaperBergerFormula_eq_of_mem_right hf_cc hf2, nonuniformF2_one_two]
  have hu : (11 / 10 : ℝ) < ((1 - f) / (2 / 5)) ^ (1 / 2 : ℝ) :=
    rpow_half_gt_eleven_tenths hf
  have h1f_pos : 0 < 1 - f := by linarith [hf.2]
  have h1f_lt : 1 - f < 3 / 5 := by linarith [hf.1]
  nlinarith

/-- On $(2/5, 11/25)$ at $(a, b) = (1, 2)$, `rawPaperBergerFormula 1 2 f < 2 / 5`, strictly below
its value $1 / 2$ at $f_2 = 2 / 5$. -/
theorem rawPaperBergerFormula_one_two_lt_of_mem_Ioo {f : ℝ}
    (hf : f ∈ Set.Ioo (2 / 5 : ℝ) (11 / 25)) :
    rawPaperBergerFormula 1 2 f < 2 / 5 := by
  rw [rawPaperBergerFormula_eq_half_prefactorFixed]
  linarith [prefactorFixedPaperBergerFormula_one_two_lt_of_mem_Ioo hf]

private lemma not_continuousOn_of_Ioo_upper_bound {g : ℝ → ℝ} {c : ℝ} (hgc : c < g (2 / 5))
    (hbound : ∀ f ∈ Set.Ioo (2 / 5 : ℝ) (11 / 25), g f < c) :
    ¬ ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
  intro hc
  have htend : Filter.Tendsto g (𝓝[>] (2 / 5)) (𝓝 (g (2 / 5))) := by
    have hwithin : ContinuousWithinAt g (Set.Icc (0 : ℝ) 1) (2 / 5) :=
      hc (2 / 5) (by norm_num)
    refine hwithin.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    exact Icc_mem_nhdsGT_of_mem (by norm_num : (2 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
  have hev : ∀ᶠ f in 𝓝[>] (2 / 5), g f ≤ c := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 / 5 : ℝ) < 11 / 25)] with f hf
    exact (hbound f hf).le
  have hle : g (2 / 5) ≤ c := le_of_tendsto htend hev
  linarith

/-- At $(a, b) = (1, 2)$, `rawPaperBergerFormula 1 2` is not continuous on $[0, 1]$ due to a
jump discontinuity at $f_2 = 2 / 5$. -/
theorem not_continuousOn_rawPaperBergerFormula_one_two :
    ¬ ContinuousOn (rawPaperBergerFormula 1 2) (Set.Icc (0 : ℝ) 1) := by
  have hval : rawPaperBergerFormula 1 2 (2 / 5) = 1 / 2 := by
    rw [← nonuniformF2_one_two]
    exact rawPaperBergerFormula_f2 one_pos two_pos
  exact not_continuousOn_of_Ioo_upper_bound (by rw [hval]; norm_num)
    (fun f hf ↦ rawPaperBergerFormula_one_two_lt_of_mem_Ioo hf)

/-- At $(a, b) = (1, 2)$, `prefactorFixedPaperBergerFormula 1 2` still fails continuity on
$[0, 1]$ due to the jump discontinuity at $f_2 = 2 / 5$ caused by the $f_2$ denominator. -/
theorem not_continuousOn_prefactorFixedPaperBergerFormula_one_two :
    ¬ ContinuousOn (prefactorFixedPaperBergerFormula 1 2) (Set.Icc (0 : ℝ) 1) := by
  have hval : prefactorFixedPaperBergerFormula 1 2 (2 / 5) = 1 := by
    have hf2 : (2 / 5 : ℝ) = nonuniformF2 1 2 := nonuniformF2_one_two.symm
    have hmem : (2 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [prefactorFixedPaperBergerFormula_eq_of_mem_left hmem (le_of_eq hf2),
      ← repairedBergerVanLeer_eq_of_mem_left hmem (le_of_eq hf2), hf2,
      repairedBergerVanLeer_f2 one_pos two_pos]
  exact not_continuousOn_of_Ioo_upper_bound (by rw [hval]; norm_num)
    (fun f hf ↦ prefactorFixedPaperBergerFormula_one_two_lt_of_mem_Ioo hf)

/-- Exact crossover value $f_2(1/8, 2) = 3 / 11$. -/
theorem nonuniformF2_one_eighth_two : nonuniformF2 (1 / 8) 2 = 3 / 11 := by
  rw [nonuniformF2_def]; norm_num

private lemma three_halves_lt_rpow_twenty_two_ninths :
    (3 / 2 : ℝ) < (22 / 9 : ℝ) ^ (1 / 2 : ℝ) := by
  have hsq : (3 / 2 : ℝ) ^ (2 : ℝ) < 22 / 9 := by norm_num
  have hrpow := Real.rpow_lt_rpow (by norm_num) hsq (by norm_num : (0 : ℝ) < 1 / 2)
  rwa [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one] at hrpow

/-- At $(a, b) = (1 / 8, 2)$ and $f = 1 / 3 > 3 / 11 = f_2$, `prefactorFixedPaperBergerFormula`
becomes strictly negative. -/
theorem prefactorFixedPaperBergerFormula_neg_counterexample :
    prefactorFixedPaperBergerFormula (1 / 8) 2 (1 / 3) < 0 := by
  have hf_cc : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hf2 : nonuniformF2 (1 / 8) 2 < 1 / 3 := by rw [nonuniformF2_one_eighth_two]; norm_num
  rw [prefactorFixedPaperBergerFormula_eq_of_mem_right hf_cc hf2, nonuniformF2_one_eighth_two]
  have hrpow := three_halves_lt_rpow_twenty_two_ninths
  have heq : (1 - (1 / 3 : ℝ)) / (3 / 11) = 22 / 9 := by norm_num
  rw [heq]
  nlinarith

/-- At $(a, b) = (1 / 8, 2)$ and $f = 1 / 3$, the verbatim printed formula
`rawPaperBergerFormula` becomes strictly negative. -/
theorem rawPaperBergerFormula_neg_counterexample :
    rawPaperBergerFormula (1 / 8) 2 (1 / 3) < 0 := by
  rw [rawPaperBergerFormula_eq_half_prefactorFixed]
  linarith [prefactorFixedPaperBergerFormula_neg_counterexample]

/-- At $(a, b) = (1 / 8, 2)$, `rawPaperBergerFormula (1 / 8) 2` violates `IsNonuniformTVD`. -/
theorem not_isNonuniformTVD_rawPaperBergerFormula_counterexample :
    ¬ IsNonuniformTVD (1 / 8) 2 (rawPaperBergerFormula (1 / 8) 2) := by
  intro h
  linarith [h.apply_nonneg (1 / 3), rawPaperBergerFormula_neg_counterexample]

/-- At $(a, b) = (1 / 8, 2)$, `prefactorFixedPaperBergerFormula (1 / 8) 2` still violates
`IsNonuniformTVD`. -/
theorem not_isNonuniformTVD_prefactorFixedPaperBergerFormula_counterexample :
    ¬ IsNonuniformTVD (1 / 8) 2 (prefactorFixedPaperBergerFormula (1 / 8) 2) := by
  intro h
  linarith [h.apply_nonneg (1 / 3), prefactorFixedPaperBergerFormula_neg_counterexample]

/-- At $(a, b) = (1 / 8, 2)$, `prefactorFixedPaperBergerFormula (1 / 8) 2` violates
`IsNonuniformHighResTVD`. -/
theorem not_isNonuniformHighResTVD_prefactorFixedPaperBergerFormula_counterexample :
    ¬ IsNonuniformHighResTVD (1 / 8) 2 (prefactorFixedPaperBergerFormula (1 / 8) 2) :=
  fun h ↦ not_isNonuniformTVD_prefactorFixedPaperBergerFormula_counterexample
    (h.isNonuniformTVD (by norm_num) (by norm_num))

private lemma limitedSlopeNonuniform_errata_eq (φ : ℝ → ℝ) :
    let U : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 else 3
    Monotone U ∧ (U (-1) < U 0 ∧ U 0 < U 1) ∧
      limitedSlopeNonuniform errataAsymmetricGrid φ U 0 = φ (1 / 3) * (16 / 11) := by
  intro U
  have hmono : Monotone U := by
    intro i j hij
    dsimp only [U]
    split_ifs <;> first | exact absurd hij (by omega) | norm_num
  have hstrict : U (-1) < U 0 ∧ U 0 < U 1 := by dsimp only [U]; norm_num
  have hdm : diffMinus U 0 = 1 := by rw [diffMinus_def]; dsimp only [U]; norm_num
  have hdp : diffPlus U 0 = 2 := by rw [diffPlus_def]; dsimp only [U]; norm_num
  have hdt : diffTotal U 0 = 3 := by rw [diffTotal_def, hdm, hdp]; norm_num
  have hloc : locIndicator U 0 = 1 / 3 := by rw [locIndicator_def, hdm, hdt]
  have href : nonuniformRefSlope errataAsymmetricGrid U 0 = 16 / 11 := by
    rw [nonuniformRefSlope_def, nonuniformCellCenter_def, nonuniformCellCenter_def,
      errataAsymmetricGrid_def, errataAsymmetricGrid_def, errataAsymmetricGrid_def,
      errataAsymmetricGrid_def]
    dsimp only [U]
    norm_num
  refine ⟨hmono, hstrict, ?_⟩
  rw [limitedSlopeNonuniform_def]
  have hmul : ¬ diffMinus U 0 * diffPlus U 0 ≤ 0 := by rw [hdm, hdp]; norm_num
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmul, hloc, href]

/-- Physical-slope counterexample on `errataAsymmetricGrid`: on strictly increasing cell averages
$U_j = 0$ ($j \le -1$), $U_0 = 1$, $U_j = 3$ ($j \ge 1$), `limitedSlopeNonuniform` with
`rawPaperBergerFormula (1 / 8) 2` produces a strictly negative slope at cell $0$. -/
theorem limitedSlopeNonuniform_rawPaperBergerFormula_neg :
    let U : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 else 3
    Monotone U ∧ (U (-1) < U 0 ∧ U 0 < U 1) ∧
      limitedSlopeNonuniform errataAsymmetricGrid (rawPaperBergerFormula (1 / 8) 2) U 0 < 0 := by
  obtain ⟨hmono, hstrict, heq⟩ := limitedSlopeNonuniform_errata_eq (rawPaperBergerFormula (1 / 8) 2)
  refine ⟨hmono, hstrict, ?_⟩
  rw [heq]
  linarith [rawPaperBergerFormula_neg_counterexample]

/-- Physical-slope counterexample on `errataAsymmetricGrid`: even with the outer factor restored,
`limitedSlopeNonuniform` with `prefactorFixedPaperBergerFormula (1 / 8) 2` produces a strictly
negative slope on strictly increasing cell averages at cell $0$. -/
theorem limitedSlopeNonuniform_prefactorFixedPaperBergerFormula_neg :
    let U : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 else 3
    Monotone U ∧ (U (-1) < U 0 ∧ U 0 < U 1) ∧
      limitedSlopeNonuniform errataAsymmetricGrid
        (prefactorFixedPaperBergerFormula (1 / 8) 2) U 0 < 0 := by
  obtain ⟨hmono, hstrict, heq⟩ :=
    limitedSlopeNonuniform_errata_eq (prefactorFixedPaperBergerFormula (1 / 8) 2)
  refine ⟨hmono, hstrict, ?_⟩
  rw [heq]
  linarith [prefactorFixedPaperBergerFormula_neg_counterexample]

end DenominatorDiscrepancy

/-! ### Verified Repair Summary -/

section RepairSummary

/-- `repairedBergerVanLeer` resolves both printed discrepancies of Eq. (32) for all $a, b > 0$:
it is continuous on $[0, 1]$, belongs to `IsNonuniformHighResTVD a b` and `IsNonuniformTVD a b`,
satisfies the linear-exactness normalization $\phi(f_2) = 1$, and reduces to `vanLeerLimiter`
on uniform meshes ($a = b = 1$). -/
theorem repairedBergerVanLeer_fixes_eq32 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (repairedBergerVanLeer a b) (Set.Icc (0 : ℝ) 1) ∧
      IsNonuniformHighResTVD a b (repairedBergerVanLeer a b) ∧
      IsNonuniformTVD a b (repairedBergerVanLeer a b) ∧
      repairedBergerVanLeer a b (nonuniformF2 a b) = 1 ∧
      (∀ f, repairedBergerVanLeer 1 1 f = vanLeerLimiter f) :=
  ⟨continuousOn_repairedBergerVanLeer ha hb,
    isNonuniformHighResTVD_repairedBergerVanLeer ha hb,
    isNonuniformTVD_repairedBergerVanLeer ha hb,
    repairedBergerVanLeer_f2 ha hb,
    repairedBergerVanLeer_one_one_eq_vanLeerLimiter⟩

end RepairSummary

end Papers.arxiv_2102_04435
