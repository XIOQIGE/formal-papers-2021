module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.BranchBounds
public import Papers.arxiv_2107_12056.NonSonicODE

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compiling Errata Counterexamples for Self-Similar Euler-Poisson Collapse

Machine-checked counterexamples for the four mathematical errata in
`Arxiv_v1.tex`, verifying in each case that all remaining original
hypotheses hold at explicit parameters in $\gamma \in (1, \frac{4}{3})$ while the printed formula
or conclusion fails. Sharp repaired theorems live in `BranchBounds` and `NonSonicODE`.

## Main declarations

- `printedSonicBranchDisc`, `printedSonicBranchR1`,
  `printedSonicBranchW1`, `counterexample_printedSonicBranchDisc`:
  printed discriminant $s(\omega_0)$ (line 1032) and counterexample at $\gamma = 7/6$, $\omega_0 =
  1/6$.
- `printedDetA2`, `printedDetA1`, `printedDetA0`,
  `counterexample_printedDetAN`: printed determinant coefficients (lines 931–939) and
  counterexample at $\gamma = 7/6$, $y_* = y_f(7/6)$, $(R_1, W_1) = (-12/5, 0)$ for $N \in \{0,
  2\}$.
- `counterexample_picard_delta_ge_y0`,
  `counterexample_picard_subsonic_blowup_at_zero`,
  `counterexample_picard_initial_vs_trajectory_bound`: step-size and trajectory-bound
  counterexamples for lines 2658–2660.
- `counterexample_line1764_epH_sign`: counterexample to the reversed sign of
  $h(\rho, \omega)$ on line 1764.

## Source correspondence

Corresponds to `Arxiv_v1.tex`: `\label{lemma:detAN}` and
`\label{E:ATWODEF}`–`\label{E:AZERODEF}` (lines 920–940), `\label{L:BRANCHES}` and `\label{E:R1}`
(lines 1020–1041 vs line 3203), `\label{P:AN}`(i) (lines 1097–1109),
`\label{lemma:rightmonotonicity}` (line 1764), and `\label{prop:Picard}` (lines 2657–2660).

## Formalization notes

1. **`\label{L:BRANCHES}` (line 1032 vs line 3203)**: misprinted linear $\omega_0$ coefficient of
   $s(\omega_0)$; refuted by `counterexample_printedSonicBranchDisc`.
2. **`\label{lemma:detAN}` & `\label{P:AN}`(i) (lines 926–939, 1105–1108)**: missing $y_*^2$ and
   dropped terms in $A_2, A_1, A_0$; refuted by `counterexample_printedDetAN`.
3. **`\label{prop:Picard}` (lines 2658–2660)**: missing $\delta < y_0$ and initial-point bounds in
   place of trajectory bounds; refuted by Section 3.
4. **`\label{lemma:rightmonotonicity}` proof (line 1764)**: reversed sign of $-h(\rho, \omega)$;
   refuted by `counterexample_line1764_epH_sign`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology Matrix

namespace Papers.arxiv_2107_12056

/-! ### 1. Printed Branch Discriminant Counterexample -/

/-- Verbatim branch discriminant $s(\omega_0)$ printed on line 1032 of `Arxiv_v1.tex`, with linear
$\omega_0$ coefficient $(\gamma - 1)(\gamma^2 - 5\gamma + 5) + \gamma^2 + 6\gamma - 3$. -/
def printedSonicBranchDisc (γ ω₀ : ℝ) : ℝ :=
  -4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ) +
    ((γ - 1) * (γ ^ 2 - 5 * γ + 5) + γ ^ 2 + 6 * γ - 3) * ω₀ -
    8 * (3 * γ ^ 2 - 15 * γ + 14) * ω₀ ^ 2 + 8 * (5 - 3 * γ) * ω₀ ^ 3

theorem printedSonicBranchDisc_def (γ ω₀ : ℝ) :
    printedSonicBranchDisc γ ω₀ = -4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ) +
      ((γ - 1) * (γ ^ 2 - 5 * γ + 5) + γ ^ 2 + 6 * γ - 3) * ω₀ -
      8 * (3 * γ ^ 2 - 15 * γ + 14) * ω₀ ^ 2 + 8 * (5 - 3 * γ) * ω₀ ^ 3 := rfl

@[simp, grind =] theorem printedSonicBranchDisc_zero_omega (γ : ℝ) :
    printedSonicBranchDisc γ 0 = -4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ) := by
  rw [printedSonicBranchDisc_def]; ring

/-- First branch formula $R_1(\gamma, \omega_0)$ formed from `printedSonicBranchDisc`. -/
def printedSonicBranchR1 (γ ω₀ : ℝ) : ℝ :=
  ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 - Real.sqrt (ω₀ ^ 3 * printedSonicBranchDisc γ ω₀)) /
    (2 * ω₀ ^ 3 * (γ + 1))

theorem printedSonicBranchR1_def (γ ω₀ : ℝ) :
    printedSonicBranchR1 γ ω₀ =
      ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 - Real.sqrt (ω₀ ^ 3 * printedSonicBranchDisc γ ω₀)) /
        (2 * ω₀ ^ 3 * (γ + 1)) := rfl

@[simp, grind =] theorem printedSonicBranchR1_zero_omega (γ : ℝ) :
    printedSonicBranchR1 γ 0 = 0 := by simp [printedSonicBranchR1_def]

/-- First branch formula $W_1 = 4 - 3\gamma - 3\omega_0 - \omega_0 R_1$ from `printedSonicBranchR1`.
-/
def printedSonicBranchW1 (γ ω₀ : ℝ) : ℝ := 4 - 3 * γ - 3 * ω₀ - ω₀ * printedSonicBranchR1 γ ω₀

theorem printedSonicBranchW1_def (γ ω₀ : ℝ) :
    printedSonicBranchW1 γ ω₀ = 4 - 3 * γ - 3 * ω₀ - ω₀ * printedSonicBranchR1 γ ω₀ := rfl

@[simp, grind =] theorem printedSonicBranchW1_zero_omega (γ : ℝ) :
    printedSonicBranchW1 γ 0 = 4 - 3 * γ := by simp [printedSonicBranchW1_def]

/-- At $\gamma = 7/6 \in (1, 4/3)$ and $y_* = y_F(7/6) \in [y_f(7/6), y_F(7/6)]$, where
$\omega_0 = \mathrm{sonicOmega0}(7/6, y_*) = 1/6 \in [(4 - 3\gamma)/3, 2 - \gamma]$,
`printedSonicBranchDisc` is strictly positive yet unequal to `sonicBranchDisc`, and the induced
pair `(printedSonicBranchR1, printedSonicBranchW1)` fails to annul `sonicRQuad` and
`sonicRho1Quad`. -/
theorem counterexample_printedSonicBranchDisc :
    let y_star := friedmanSonicPoint (7 / 6)
    (1 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < 4 / 3 ∧
    y_star ∈ Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) ∧
    sonicOmega0 (7 / 6) y_star = 1 / 6 ∧ (1 / 6 : ℝ) ∈ Set.Icc ((4 - 3 * (7 / 6)) / 3) (2 - 7 / 6) ∧
    0 < printedSonicBranchDisc (7 / 6) (1 / 6) ∧
    printedSonicBranchDisc (7 / 6) (1 / 6) ≠ sonicBranchDisc (7 / 6) (1 / 6) ∧
    sonicRQuad (7 / 6) (1 / 6) (printedSonicBranchR1 (7 / 6) (1 / 6)) ≠ 0 ∧
    sonicRho1Quad (7 / 6) (1 / 6) (printedSonicBranchR1 (7 / 6) (1 / 6))
      (printedSonicBranchW1 (7 / 6) (1 / 6)) ≠ 0 := by
  intro y_star
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hω_mem : (1 / 6 : ℝ) ∈ Set.Icc ((4 - 3 * (7 / 6)) / 3) (2 - 7 / 6) :=
    ⟨by norm_num, by norm_num⟩
  have hdisc_p : printedSonicBranchDisc (7 / 6) (1 / 6) = 301 / 1296 := by
    rw [printedSonicBranchDisc_def]; norm_num
  have hdisc_true : sonicBranchDisc (7 / 6) (1 / 6) = 1 / 24 := by
    rw [sonicBranchDisc_def]; norm_num
  have hsqrt_lt : Real.sqrt ((1 / 6 : ℝ) ^ 3 * sonicBranchDisc (7 / 6) (1 / 6)) <
      Real.sqrt ((1 / 6 : ℝ) ^ 3 * printedSonicBranchDisc (7 / 6) (1 / 6)) := by
    rw [hdisc_p, hdisc_true]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR_lt : printedSonicBranchR1 (7 / 6) (1 / 6) < sonicBranchR1 (7 / 6) (1 / 6) := by
    rw [printedSonicBranchR1_def, sonicBranchR1_def,
      div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2 * (1 / 6) ^ 3 * (7 / 6 + 1))]
    linarith
  have hRQuad_ne : sonicRQuad (7 / 6) (1 / 6) (printedSonicBranchR1 (7 / 6) (1 / 6)) ≠ 0 :=
    ((sonicRQuad_neg_iff hγ1 hγ2 hω_mem).mpr (Or.inl hR_lt)).ne
  refine ⟨hγ1, hγ2, ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩, ?_, hω_mem,
    by linarith [hdisc_p], by rw [hdisc_p, hdisc_true]; norm_num, hRQuad_ne, ?_⟩
  · dsimp [y_star]; rw [sonicOmega0_friedman hγ1 hγ2, friedmanOmega_def]; norm_num
  · rw [printedSonicBranchW1_def, sonicRho1Quad_of_linear, neg_ne_zero]; exact hRQuad_ne

/-! ### 2. Printed Determinant Polynomial Counterexample -/

/-- Verbatim quadratic coefficient $A_2(\gamma, \omega_0, R, W)$ from lines 931–932. -/
def printedDetA2 (γ ω₀ R W : ℝ) : ℝ :=
  (-2 * (3 - γ) * ω₀ ^ 2 + ω₀ * (γ - 1) * (5 * γ - 9) - (γ - 1) * (2 - γ) * (γ + 1)) *
    ω₀ ^ 2 * R + 8 * ω₀ ^ 3 * W + 4 * ω₀ ^ 4

theorem printedDetA2_def (γ ω₀ R W : ℝ) :
    printedDetA2 γ ω₀ R W =
      (-2 * (3 - γ) * ω₀ ^ 2 + ω₀ * (γ - 1) * (5 * γ - 9) - (γ - 1) * (2 - γ) * (γ + 1)) *
        ω₀ ^ 2 * R + 8 * ω₀ ^ 3 * W + 4 * ω₀ ^ 4 := rfl

@[simp, grind =] theorem printedDetA2_zero_omega (γ R W : ℝ) :
    printedDetA2 γ 0 R W = 0 := by simp [printedDetA2_def]

/-- Verbatim linear coefficient $A_1(\gamma, \omega_0, R, W)$ from lines 933–934. -/
def printedDetA1 (γ ω₀ R W : ℝ) : ℝ :=
  -(2 * (3 - γ) * ω₀ ^ 2 + 2 * ω₀ * (γ - 1) + (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ ^ 2 * R +
    (8 * ω₀ ^ 2 - 4 * (4 - 3 * γ) * ω₀ - 2 * (γ - 1) * ω₀) * ω₀ * W +
    (4 * ω₀ ^ 4 - 14 * ω₀ ^ 3 + 10 * γ * ω₀ ^ 3)

theorem printedDetA1_def (γ ω₀ R W : ℝ) :
    printedDetA1 γ ω₀ R W =
      -(2 * (3 - γ) * ω₀ ^ 2 + 2 * ω₀ * (γ - 1) + (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ ^ 2 * R +
        (8 * ω₀ ^ 2 - 4 * (4 - 3 * γ) * ω₀ - 2 * (γ - 1) * ω₀) * ω₀ * W +
        (4 * ω₀ ^ 4 - 14 * ω₀ ^ 3 + 10 * γ * ω₀ ^ 3) := rfl

@[simp, grind =] theorem printedDetA1_zero_omega (γ R W : ℝ) :
    printedDetA1 γ 0 R W = 0 := by simp [printedDetA1_def]

/-- Verbatim constant coefficient $A_0(\gamma, \omega_0, R, W)$ from lines 935–939. -/
def printedDetA0 (γ ω₀ R W : ℝ) : ℝ :=
  2 * (ω₀ ^ 2 * (γ - 1) - ω₀ * (γ - 1) - γ * (γ - 1) * (2 - γ)) * ω₀ ^ 2 * R +
    (-16 * ω₀ ^ 2 + 4 * (γ - 1) * ω₀ ^ 2 + 4 * (4 - 3 * γ) * ω₀ - 2 * (γ - 1) * ω₀ -
      2 * (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ * W +
    (6 * γ - 30) * ω₀ ^ 4 + (6 * γ ^ 2 - 44 * γ + 46) * ω₀ ^ 3 +
    (3 * γ ^ 3 - 12 * γ ^ 2 + 11 * γ - 2) * ω₀ ^ 2 +
    (3 * γ ^ 4 - 10 * γ ^ 3 + 5 * γ ^ 2 + 10 * γ - 8) * ω₀

theorem printedDetA0_def (γ ω₀ R W : ℝ) :
    printedDetA0 γ ω₀ R W =
      2 * (ω₀ ^ 2 * (γ - 1) - ω₀ * (γ - 1) - γ * (γ - 1) * (2 - γ)) * ω₀ ^ 2 * R +
        (-16 * ω₀ ^ 2 + 4 * (γ - 1) * ω₀ ^ 2 + 4 * (4 - 3 * γ) * ω₀ - 2 * (γ - 1) * ω₀ -
          2 * (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ * W +
        (6 * γ - 30) * ω₀ ^ 4 + (6 * γ ^ 2 - 44 * γ + 46) * ω₀ ^ 3 +
        (3 * γ ^ 3 - 12 * γ ^ 2 + 11 * γ - 2) * ω₀ ^ 2 +
        (3 * γ ^ 4 - 10 * γ ^ 3 + 5 * γ ^ 2 + 10 * γ - 8) * ω₀ := rfl

@[simp, grind =] theorem printedDetA0_zero_omega (γ R W : ℝ) :
    printedDetA0 γ 0 R W = 0 := by simp [printedDetA0_def]

/-- At $\gamma = 7/6$, $y_* = y_f(7/6) \in [y_f(7/6), y_F(7/6)]$, $\rho_0 =
\mathrm{sonicRho0}(7/6, y_*) > 0$, $\omega_0 = \mathrm{sonicOmega0}(7/6, y_*) = 5/6$, and exact
Branch 1 coefficients $(R_1, W_1) = (-12/5, 0)$ solving `sonicRho1Quad = 0`, `sonicOm1Quad = 0`,
and `sonicRWLinear = 0`, both $\sum_{j=0}^2 A_j N^j$ and $y_*^2 \sum_{j=0}^2 A_j N^j$ formed from
`printedDetA2`, `printedDetA1`, and `printedDetA0` disagree with $\det \mathcal{A}_N$ at $N = 0$
and at $N = 2$. -/
theorem counterexample_printedDetAN :
    let y_star := farFieldSonicPoint (7 / 6); let ρ₀ := sonicRho0 (7 / 6) y_star
    (1 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < 4 / 3 ∧
    y_star ∈ Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) ∧
    0 < ρ₀ ∧ sonicOmega0 (7 / 6) y_star = 5 / 6 ∧
    lphR1 (7 / 6) y_star = -12 / 5 ∧ lphW1 (7 / 6) y_star = 0 ∧
    sonicRho1Quad (7 / 6) (5 / 6) (-12 / 5) 0 = 0 ∧ sonicOm1Quad (7 / 6) (5 / 6) (-12 / 5) 0 = 0 ∧
    sonicRWLinear (7 / 6) (5 / 6) (-12 / 5) 0 = 0 ∧
    (sonicMatrixA (7 / 6) y_star ρ₀ (5 / 6) (ρ₀ * (-12 / 5) / y_star) 0 0).det = 0 ∧
    printedDetA0 (7 / 6) (5 / 6) (-12 / 5) 0 ≠ 0 ∧
    y_star ^ 2 * printedDetA0 (7 / 6) (5 / 6) (-12 / 5) 0 ≠ 0 ∧
    4 * printedDetA2 (7 / 6) (5 / 6) (-12 / 5) 0 + 2 * printedDetA1 (7 / 6) (5 / 6) (-12 / 5) 0 +
      printedDetA0 (7 / 6) (5 / 6) (-12 / 5) 0 ≠
      (sonicMatrixA (7 / 6) y_star ρ₀ (5 / 6) (ρ₀ * (-12 / 5) / y_star) 0 2).det ∧
    y_star ^ 2 * (4 * printedDetA2 (7 / 6) (5 / 6) (-12 / 5) 0 +
      2 * printedDetA1 (7 / 6) (5 / 6) (-12 / 5) 0 + printedDetA0 (7 / 6) (5 / 6) (-12 / 5) 0) ≠
      (sonicMatrixA (7 / 6) y_star ρ₀ (5 / 6) (ρ₀ * (-12 / 5) / y_star) 0 2).det := by
  intro y_star ρ₀
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hy_pos : 0 < y_star := farFieldSonicPoint_pos hγ1 hγ2
  have hy_mem : y_star ∈ Set.Icc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) :=
    ⟨le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩
  have hρ₀_pos : 0 < ρ₀ := sonicRho0_pos hγ1 hγ2 hy_mem
  have hRho : sonicRho1Quad (7 / 6) (5 / 6) (-12 / 5) 0 = 0 := by rw [sonicRho1Quad_def]; norm_num
  have hOm : sonicOm1Quad (7 / 6) (5 / 6) (-12 / 5) 0 = 0 := by rw [sonicOm1Quad_def]; norm_num
  have hLin : sonicRWLinear (7 / 6) (5 / 6) (-12 / 5) 0 = 0 := by rw [sonicRWLinear_def]; norm_num
  have hdet0 : (sonicMatrixA (7 / 6) y_star ρ₀ (5 / 6) (ρ₀ * (-12 / 5) / y_star) 0 0).det = 0 := by
    simpa only [zero_div, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] using
      det_sonicMatrixA 0 hy_pos.ne' hρ₀_pos.ne' (by norm_num) hRho hOm hLin
  have hdet2 : (sonicMatrixA (7 / 6) y_star ρ₀ (5 / 6) (ρ₀ * (-12 / 5) / y_star) 0 2).det =
      y_star ^ 2 * (725 / 54) := by
    have hd := det_sonicMatrixA 2 hy_pos.ne' hρ₀_pos.ne' (by norm_num) hRho hOm hLin
    rw [zero_div] at hd; rw [hd, sonicDetT2_def, sonicDetT1_def]; ring
  have hA0_val : printedDetA0 (7 / 6) (5 / 6) (-12 / 5) 0 = -5975 / 648 := by
    rw [printedDetA0_def]; norm_num
  have hP2_val : 4 * printedDetA2 (7 / 6) (5 / 6) (-12 / 5) 0 +
      2 * printedDetA1 (7 / 6) (5 / 6) (-12 / 5) 0 +
      printedDetA0 (7 / 6) (5 / 6) (-12 / 5) 0 = 20725 / 648 := by
    rw [printedDetA2_def, printedDetA1_def, printedDetA0_def]; norm_num
  have hy_sq_lt : y_star ^ 2 < 42 / 25 := by
    have hb0 : 0 < (4 - 3 * (7 / 6 : ℝ)) / (2 * π) := div_pos (by norm_num) (by positivity)
    have hb1 : (4 - 3 * (7 / 6 : ℝ)) / (2 * π) < 1 := by
      rw [div_lt_one (mul_pos two_pos Real.pi_pos)]; linarith [Real.pi_gt_three]
    dsimp [y_star]
    rw [farFieldSonicPoint_def, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast (((4 - 3 * (7 / 6 : ℝ)) / (2 * π)) ^ (((7 / 6 : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hb0.le]
    exact (show (7 / 6 : ℝ) / (2 - 7 / 6) ^ 2 = 42 / 25 by norm_num).symm ▸
      mul_lt_of_lt_one_right (by norm_num) (Real.rpow_lt_one hb0.le hb1 (by positivity))
  have hy_sq_pos : 0 < y_star ^ 2 := sq_pos_of_pos hy_pos
  refine ⟨hγ1, hγ2, hy_mem, hρ₀_pos, ?_, ?_, lphW1_farField hγ1 hγ2, hRho, hOm, hLin, hdet0,
    by rw [hA0_val]; norm_num, mul_ne_zero hy_sq_pos.ne' (by rw [hA0_val]; norm_num),
    by rw [hP2_val, hdet2]; linarith,
    by rw [hP2_val, hdet2]; intro heq; linarith [mul_left_cancel₀ hy_sq_pos.ne' heq]⟩
  · dsimp [y_star]; rw [sonicOmega0_farField hγ1 hγ2, farFieldOmega_def]; norm_num
  · dsimp [y_star]; rw [lphR1_farField hγ1 hγ2]; norm_num

/-! ### 3. Picard Step-Size and Trajectory-Bound Counterexamples -/

private lemma farField_epG_sign {y : ℝ} (hy_pos : 0 < y) :
    (farFieldSonicPoint (7 / 6) < y →
      epG (7 / 6) y (farFieldRho (7 / 6) y) (farFieldOmega (7 / 6)) < 0) ∧
    (y < farFieldSonicPoint (7 / 6) →
      0 < epG (7 / 6) y (farFieldRho (7 / 6) y) (farFieldOmega (7 / 6))) := by
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hyf : 0 < farFieldSonicPoint (7 / 6) := farFieldSonicPoint_pos hγ1 hγ2
  have hk_pos : 0 < farFieldKappa (7 / 6) := farFieldKappa_pos hγ1 hγ2
  have hH0 := epH_farField_at_sonic hγ1 hγ2
  rw [farFieldRho_at_sonic hγ1 hγ2, epH_def, farFieldOmega_def] at hH0
  have hcoef : 0 < 4 * π / (4 - 3 * (7 / 6 : ℝ)) :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
  have hrel := farField_G_mul_neg_two_div hγ1 hγ2 hy_pos
  have hsq : 0 < y ^ 2 := sq_pos_of_pos hy_pos
  refine ⟨fun hy_gt ↦ ?_, fun hy_lt ↦ ?_⟩
  · have hρ_lt : farFieldRho (7 / 6) y < (4 - 3 * (7 / 6)) / (2 * π) := by
      rw [← farFieldRho_at_sonic hγ1 hγ2, farFieldRho_def, farFieldRho_def]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hyf hy_gt (by norm_num)) hk_pos
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hρ_lt hcoef)
      (by norm_num : (0 : ℝ) < 2 - 7 / 6)
    have hH : 0 < epH (7 / 6) (farFieldRho (7 / 6) y) (farFieldOmega (7 / 6)) := by
      rw [epH_def, farFieldOmega_def]; linarith
    nlinarith [mul_pos hsq hH]
  · have hρ_gt : (4 - 3 * (7 / 6)) / (2 * π) < farFieldRho (7 / 6) y := by
      rw [← farFieldRho_at_sonic hγ1 hγ2, farFieldRho_def, farFieldRho_def]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hy_pos hy_lt (by norm_num)) hk_pos
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hρ_gt hcoef)
      (by norm_num : (0 : ℝ) < 2 - 7 / 6)
    have hH : epH (7 / 6) (farFieldRho (7 / 6) y) (farFieldOmega (7 / 6)) < 0 := by
      rw [epH_def, farFieldOmega_def]; linarith
    nlinarith [mul_neg_of_pos_of_neg hsq hH]

private lemma exists_picard_params {γ y₀ bar_ρ bar_ω : ℝ}
    (hρ_pos : 0 < bar_ρ) (hG_ne : epG γ y₀ bar_ρ bar_ω ≠ 0) :
    ∃ M > 0, ∃ η > 0,
      1 / M < bar_ρ ∧ |bar_ρ| + |bar_ω| ≤ M ∧ η ≤ |epG γ y₀ bar_ρ bar_ω| := by
  let M : ℝ := max (2 / bar_ρ) (|bar_ρ| + |bar_ω|)
  have hM_ge1 : 2 / bar_ρ ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos two_pos hρ_pos) hM_ge1
  have h2 : (2 : ℝ) ≤ bar_ρ * M := (mul_div_cancel₀ 2 hρ_pos.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hM_ge1 hρ_pos.le)
  exact ⟨M, hM_pos, |epG γ y₀ bar_ρ bar_ω|, abs_pos.mpr hG_ne,
    (div_lt_iff₀ hM_pos).mpr (by linarith), le_max_right _ _, le_rfl⟩

private lemma isEulerPoissonSolOn_mono {γ : ℝ} {S T : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hTS : T ⊆ S) :
    IsEulerPoissonSolOn γ T ρ ω := by
  rw [isEulerPoissonSolOn_def] at hsol ⊢
  exact ⟨hsol.1.mono hTS, hsol.2.1.mono hTS, fun z hz ↦
    let ⟨hz0, hzp, hzG, hd1, hd2⟩ := hsol.2.2 z (hTS hz)
    ⟨hz0, hzp, hzG, hd1.mono hTS, hd2.mono hTS⟩⟩

/-- At $\gamma = 7/6$, $y_0 = 2 y_f(7/6) > 0$, $\bar\rho = \rho_f(y_0)$, and $\bar\omega =
\omega_f(7/6)$, there exist $M, \eta > 0$ satisfying $\bar\rho > 1 / M$, $|\bar\rho| +
|\bar\omega| \le M$, and $|G(y_0, \bar\rho, \bar\omega)| \ge \eta$, yet no `IsEulerPoissonSolOn`
exists on $[y_0 - \delta, y_0 + \delta]$ for any $\delta \ge y_0$, and no non-sonic solution (nor
continuous extension to $[0, y_0]$) exists on $(0, y_0]$ taking $(\bar\rho, \bar\omega)$ at
$y_0$. -/
theorem counterexample_picard_delta_ge_y0 :
    let y₀ := 2 * farFieldSonicPoint (7 / 6)
    let bar_ρ := farFieldRho (7 / 6) y₀; let bar_ω := farFieldOmega (7 / 6)
    0 < y₀ ∧
    ∃ M > 0, ∃ η > 0,
      1 / M < bar_ρ ∧ |bar_ρ| + |bar_ω| ≤ M ∧ η ≤ |epG (7 / 6) y₀ bar_ρ bar_ω| ∧
      (∀ δ ≥ y₀, ¬ ∃ ρ ω : ℝ → ℝ,
        IsEulerPoissonSolOn (7 / 6) (Set.Icc (y₀ - δ) (y₀ + δ)) ρ ω) ∧
      (¬ ∃ ρ ω : ℝ → ℝ,
        IsEulerPoissonSolOn (7 / 6) (Set.Ioc 0 y₀) ρ ω ∧ ρ y₀ = bar_ρ ∧ ω y₀ = bar_ω) ∧
      (¬ ∃ ρ ω : ℝ → ℝ,
        ContinuousOn ρ (Set.Icc 0 y₀) ∧ ContinuousOn ω (Set.Icc 0 y₀) ∧
          IsEulerPoissonSolOn (7 / 6) (Set.Ioc 0 y₀) ρ ω ∧ ρ y₀ = bar_ρ ∧ ω y₀ = bar_ω) := by
  intro y₀ bar_ρ bar_ω
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hyf : 0 < farFieldSonicPoint (7 / 6) := farFieldSonicPoint_pos hγ1 hγ2
  have hy₀ : 0 < y₀ := by dsimp [y₀]; linarith
  obtain ⟨M, hM, η, hη, hinv, hsum, hG_ge⟩ := exists_picard_params
    (farFieldRho_pos hγ1 hγ2 hy₀) ((farField_epG_sign hy₀).1 (by dsimp [y₀]; linarith)).ne
  have hno_Icc : ∀ δ ≥ y₀, ¬ ∃ ρ ω : ℝ → ℝ,
      IsEulerPoissonSolOn (7 / 6) (Set.Icc (y₀ - δ) (y₀ + δ)) ρ ω := fun δ hδ ⟨ρ, ω, hsol⟩ ↦
    ((isEulerPoissonSolOn_def.mp hsol).2.2 0 ⟨by linarith, by linarith⟩).1 rfl
  have hno_Ioc : ¬ ∃ ρ ω : ℝ → ℝ,
      IsEulerPoissonSolOn (7 / 6) (Set.Ioc 0 y₀) ρ ω ∧ ρ y₀ = bar_ρ ∧ ω y₀ = bar_ω := by
    rintro ⟨ρ, ω, hsol, hρ0, hω0⟩
    set yf := farFieldSonicPoint (7 / 6)
    have hyf_lt_y₀ : yf < y₀ := by dsimp [yf, y₀]; linarith
    have hsol_ff : IsEulerPoissonSolOn (7 / 6) (Set.Ioi yf)
        (farFieldRho (7 / 6)) (Function.const ℝ (farFieldOmega (7 / 6))) :=
      ((isClearedEulerPoissonSolOn_farField hγ1 hγ2).mono (T := Set.Ioi yf)
        (fun y hy ↦ hyf.trans hy)).to_nonSonic (fun y hy ↦ (hyf.trans hy).ne')
        (fun y hy ↦ ((farField_epG_sign (hyf.trans hy)).1 hy).ne)
    have heq_on : ∀ y ∈ Set.Ioo yf y₀,
        ρ y = farFieldRho (7 / 6) y ∧ ω y = farFieldOmega (7 / 6) := fun y hy ↦ by
      have hsub1 : Set.Icc y y₀ ⊆ Set.Ioc 0 y₀ :=
        fun z hz ↦ ⟨(hyf.trans hy.1).trans_le hz.1, hz.2⟩
      have heq := eqOn_of_isEulerPoissonSolOn_Icc ⟨hy.2.le, le_rfl⟩
        (isEulerPoissonSolOn_mono hsol hsub1)
        (isEulerPoissonSolOn_mono hsol_ff (fun z hz ↦ hy.1.trans_le hz.1)) hρ0 hω0
      exact ⟨heq.1 ⟨le_rfl, hy.2.le⟩, heq.2 ⟨le_rfl, hy.2.le⟩⟩
    rw [isEulerPoissonSolOn_def] at hsol
    have hnhds : Set.Ioc 0 y₀ ∈ 𝓝 yf :=
      Filter.mem_of_superset (Ioo_mem_nhds hyf hyf_lt_y₀) Ioo_subset_Ioc_self
    have hgt : Set.Ioo yf y₀ ∈ 𝓝[>] yf := Ioo_mem_nhdsGT hyf_lt_y₀
    have hρ_yf : ρ yf = farFieldRho (7 / 6) yf := tendsto_nhds_unique
      ((hsol.1.continuousOn.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds)
      ((((isClearedEulerPoissonSolOn_farField hγ1 hγ2).1.continuousOn.continuousAt
        (Ioi_mem_nhds hyf)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventuallyEq_of_mem hgt fun y hy ↦ (heq_on y hy).1.symm))
    have hω_yf : ω yf = farFieldOmega (7 / 6) := tendsto_nhds_unique
      ((hsol.2.1.continuousOn.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem hgt fun y hy ↦ (heq_on y hy).2.symm))
    exact (hsol.2.2 yf ⟨hyf, hyf_lt_y₀.le⟩).2.2.1
      (by rw [hρ_yf, hω_yf]; exact isSonicPoint_iff.mp (isSonicPoint_farField hγ1 hγ2))
  exact ⟨hy₀, M, hM, η, hη, hinv, hsum, hG_ge, hno_Icc, hno_Ioc,
    fun h ↦ let ⟨ρ, ω, hrest⟩ := h; hno_Ioc ⟨ρ, ω, hrest.2.2⟩⟩

/-- Subsonic density-blowup companion to `counterexample_picard_delta_ge_y0`: at $\gamma = 7/6$ and
$y_0 = y_f(7/6) / 2 > 0$, the explicit far-field profile solves `IsEulerPoissonSolOn` across all of
$(0, y_0]$ with no sonic point, yet no solution agreeing with $(\bar\rho, \bar\omega)$ at $y_0$
admits a continuous density extension to $[0, y_0]$ because $\rho_f(y) \to +\infty$ as $y \to 0^+$.
-/
theorem counterexample_picard_subsonic_blowup_at_zero :
    let y₀ := farFieldSonicPoint (7 / 6) / 2
    let bar_ρ := farFieldRho (7 / 6) y₀; let bar_ω := farFieldOmega (7 / 6)
    0 < y₀ ∧ IsEulerPoissonSolOn (7 / 6) (Set.Ioc 0 y₀)
      (farFieldRho (7 / 6)) (Function.const ℝ (farFieldOmega (7 / 6))) ∧
    ∃ M > 0, ∃ η > 0, 1 / M < bar_ρ ∧ |bar_ρ| + |bar_ω| ≤ M ∧ η ≤ |epG (7 / 6) y₀ bar_ρ bar_ω| ∧
      ¬ ∃ ρ ω : ℝ → ℝ, ContinuousOn ρ (Set.Icc 0 y₀) ∧
        IsEulerPoissonSolOn (7 / 6) (Set.Ioc 0 y₀) ρ ω ∧ ρ y₀ = bar_ρ ∧ ω y₀ = bar_ω := by
  intro y₀ bar_ρ bar_ω
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hyf : 0 < farFieldSonicPoint (7 / 6) := farFieldSonicPoint_pos hγ1 hγ2
  have hy₀ : 0 < y₀ := by dsimp [y₀]; linarith
  have hy₀_lt : y₀ < farFieldSonicPoint (7 / 6) := by dsimp [y₀]; linarith
  have hsol_ff : IsEulerPoissonSolOn (7 / 6) (Set.Ioc 0 y₀)
      (farFieldRho (7 / 6)) (Function.const ℝ (farFieldOmega (7 / 6))) :=
    ((isClearedEulerPoissonSolOn_farField hγ1 hγ2).mono (T := Set.Ioc 0 y₀)
      (fun y hy ↦ hy.1)).to_nonSonic (fun y hy ↦ hy.1.ne')
      (fun y hy ↦ ((farField_epG_sign hy.1).2 (hy.2.trans_lt hy₀_lt)).ne')
  obtain ⟨M, hM, η, hη, hinv, hsum, hG_ge⟩ :=
    exists_picard_params (farFieldRho_pos hγ1 hγ2 hy₀) ((farField_epG_sign hy₀).2 hy₀_lt).ne'
  refine ⟨hy₀, hsol_ff, M, hM, η, hη, hinv, hsum, hG_ge, ?_⟩
  rintro ⟨ρ, ω, hcont, hsol, hρ0, hω0⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set k := farFieldKappa (7 / 6); have hk_pos : 0 < k := farFieldKappa_pos hγ1 hγ2
  let B : ℝ := max C 0 + 1; have hB_pos : 0 < B := by positivity
  let y_test : ℝ := min y₀ (min 1 (k / B))
  have hy_pos : 0 < y_test := lt_min hy₀ (lt_min one_pos (div_pos hk_pos hB_pos))
  have hy_le_y₀ : y_test ≤ y₀ := min_le_left _ _
  have hsub : Set.Icc y_test y₀ ⊆ Set.Ioc 0 y₀ := fun z hz ↦ ⟨hy_pos.trans_le hz.1, hz.2⟩
  have hρ_eq : ρ y_test = farFieldRho (7 / 6) y_test :=
    (eqOn_of_isEulerPoissonSolOn_Icc ⟨hy_le_y₀, le_rfl⟩
      (isEulerPoissonSolOn_mono hsol hsub) (isEulerPoissonSolOn_mono hsol_ff hsub)
      hρ0 hω0).1 ⟨le_rfl, hy_le_y₀⟩
  have hrpow_ge : y_test⁻¹ ≤ y_test ^ (-2 / (2 - (7 / 6 : ℝ))) :=
    (Real.rpow_neg_one y_test).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hy_pos ((min_le_right _ _).trans (min_le_left _ _))
        (by norm_num))
  have hval_ge : B ≤ ρ y_test := by
    rw [hρ_eq, farFieldRho_def]
    have hk_inv : B ≤ k * y_test⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hy_pos]
      exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hB_pos.le).trans_eq (mul_div_cancel₀ k hB_pos.ne')
    exact hk_inv.trans (mul_le_mul_of_nonneg_left hrpow_ge hk_pos.le)
  have hnorm_le : ρ y_test ≤ C := (le_abs_self _).trans (hC y_test ⟨hy_pos.le, hy_le_y₀⟩)
  dsimp [B] at hval_ge; linarith [le_max_left C 0]

/-- At $\gamma = 7/6$, $y_0 = y_F(7/6) / 2 > 0$, $\bar\rho = \rho_F$, and $\bar\omega =
\omega_F(7/6)$, there exist $M, \eta > 0$ satisfying $\bar\rho > 1 / M$, $|\bar\rho| +
|\bar\omega| \le M$, and $|G(y_0, \bar\rho, \bar\omega)| \ge \eta$ for which the initial-point
inequalities printed on line 2660 of `Arxiv_v1.tex` hold trivially for every $\delta > 0$, whereas
at $\delta = y_0$ and $y = y_0 + \delta = y_F(7/6)$, the unique Friedman trajectory hits
$|G(y, \rho_F, \omega_F)| = 0 < \eta / 4$. -/
theorem counterexample_picard_initial_vs_trajectory_bound :
    let y₀ := friedmanSonicPoint (7 / 6) / 2
    let bar_ρ := friedmanRho; let bar_ω := friedmanOmega (7 / 6)
    0 < y₀ ∧ ∃ M > 0, ∃ η > 0,
      1 / M < bar_ρ ∧ |bar_ρ| + |bar_ω| ≤ M ∧ η ≤ |epG (7 / 6) y₀ bar_ρ bar_ω| ∧
      (∀ δ > 0, y₀ ∈ Set.Ioo (y₀ - δ) (y₀ + δ) ∧ 1 / (2 * M) ≤ bar_ρ ∧
        |bar_ρ| + |bar_ω| ≤ 2 * M ∧ η / 4 ≤ |epG (7 / 6) y₀ bar_ρ bar_ω|) ∧
      (∀ ρ ω : ℝ → ℝ, IsEulerPoissonSolOn (7 / 6) (Set.Ioo 0 (friedmanSonicPoint (7 / 6))) ρ ω →
        ρ y₀ = bar_ρ → ω y₀ = bar_ω →
        Set.EqOn ρ (Function.const ℝ friedmanRho) (Set.Ioo 0 (friedmanSonicPoint (7 / 6))) ∧
          Set.EqOn ω (Function.const ℝ (friedmanOmega (7 / 6)))
            (Set.Ioo 0 (friedmanSonicPoint (7 / 6)))) ∧
      (let δ := y₀; let y := y₀ + δ
       0 < δ ∧ y = friedmanSonicPoint (7 / 6) ∧
       |epG (7 / 6) y friedmanRho (friedmanOmega (7 / 6))| = 0 ∧
       |epG (7 / 6) y friedmanRho (friedmanOmega (7 / 6))| < η / 4) := by
  intro y₀ bar_ρ bar_ω
  have hyF : 0 < friedmanSonicPoint (7 / 6) := friedmanSonicPoint_pos (by norm_num) (by norm_num)
  have hy₀ : 0 < y₀ := by dsimp [y₀]; linarith
  have hG_pos : 0 < epG (7 / 6) y₀ bar_ρ bar_ω :=
    isSubsonicOn_iff.mp witness_friedman_subsonic_not_sonic.1 y₀ ⟨hy₀, by dsimp [y₀]; linarith⟩
  obtain ⟨M, hM, η, hη, hinv, hsum, hG_ge⟩ := exists_picard_params friedmanRho_pos hG_pos.ne'
  have hsonic_abs : |epG (7 / 6) (y₀ + y₀) friedmanRho (friedmanOmega (7 / 6))| = 0 := by
    have hy_sum : y₀ + y₀ = friedmanSonicPoint (7 / 6) := by dsimp [y₀]; ring
    rw [hy_sum, isSonicPoint_iff.mp (isSonicPoint_friedman (by norm_num) (by norm_num)), abs_zero]
  refine ⟨hy₀, M, hM, η, hη, hinv, hsum, hG_ge, fun δ hδ ↦ ⟨⟨by linarith, by linarith⟩,
    ((one_div_lt_one_div_of_lt hM (by linarith)).trans hinv).le, by linarith, by linarith⟩,
    witness_unique_friedman_subsonic.2, hy₀, by dsimp [y₀]; ring, hsonic_abs,
    by rw [hsonic_abs]; positivity⟩

/-! ### 4. Sign Typo Counterexample on Line 1764 -/

/-- Algebraic and concrete refutation of the reversed sign of $h(\rho, \omega)$ on line 1764 of
`Arxiv_v1.tex`: $\frac{4\pi}{4 - 3\gamma}\rho\omega = 2\omega^2 + (\gamma - 1)\omega + (\gamma -
1)(2 - \gamma) - h(\rho, \omega)$ holds identically, whereas the $+ h(\rho, \omega)$ formula fails
whenever $h(\rho, \omega) \ne 0$ (witnessed at $\gamma = 7/6, \rho = 1, \omega = 1$), and
$h(\rho, \omega) > 0$ implies the strict reverse inequality $<$ rather than $>$ (witnessed at
$\gamma = 7/6, \rho = 1/100, \omega = 1/2 \in ((4 - 3\gamma)/3, 2 - \gamma)$). -/
theorem counterexample_line1764_epH_sign :
    (∀ γ ρ ω : ℝ, 4 * Real.pi / (4 - 3 * γ) * ρ * ω =
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) - epH γ ρ ω) ∧
    (∀ γ ρ ω : ℝ, epH γ ρ ω ≠ 0 → 4 * Real.pi / (4 - 3 * γ) * ρ * ω ≠
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) + epH γ ρ ω) ∧
    (∀ γ ρ ω : ℝ, 0 < epH γ ρ ω → 4 * Real.pi / (4 - 3 * γ) * ρ * ω <
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ)) ∧
    epH (7 / 6) 1 1 ≠ 0 ∧
    4 * Real.pi / (4 - 3 * (7 / 6)) * 1 * 1 ≠
      2 * (1 : ℝ) ^ 2 + (7 / 6 - 1) * 1 + (7 / 6 - 1) * (2 - 7 / 6) + epH (7 / 6) 1 1 ∧
    0 < epH (7 / 6) (1 / 100) (1 / 2) ∧
    ¬ (2 * (1 / 2 : ℝ) ^ 2 + (7 / 6 - 1) * (1 / 2) + (7 / 6 - 1) * (2 - 7 / 6) <
      4 * Real.pi / (4 - 3 * (7 / 6)) * (1 / 100) * (1 / 2)) := by
  have hid : ∀ γ ρ ω : ℝ, 4 * Real.pi / (4 - 3 * γ) * ρ * ω =
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) - epH γ ρ ω := fun γ ρ ω ↦ by rw [epH_def]; ring
  have hplus_ne : ∀ γ ρ ω : ℝ, epH γ ρ ω ≠ 0 → 4 * Real.pi / (4 - 3 * γ) * ρ * ω ≠
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) + epH γ ρ ω :=
    fun γ ρ ω hne heq ↦ hne (by linarith [hid γ ρ ω])
  have hlt : ∀ γ ρ ω : ℝ, 0 < epH γ ρ ω → 4 * Real.pi / (4 - 3 * γ) * ρ * ω <
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) := fun γ ρ ω hpos ↦ by linarith [hid γ ρ ω]
  have h11_ne : epH (7 / 6) 1 1 ≠ 0 := by
    rw [epH_def]; ring_nf; linarith [Real.pi_gt_three]
  have h_pos_wit : 0 < epH (7 / 6) (1 / 100) (1 / 2) := by
    rw [epH_def]; ring_nf; linarith [Real.pi_lt_four]
  exact ⟨hid, hplus_ne, hlt, h11_ne, hplus_ne (7 / 6) 1 1 h11_ne, h_pos_wit,
    not_lt_of_ge (hlt (7 / 6) (1 / 100) (1 / 2) h_pos_wit).le⟩

end Papers.arxiv_2107_12056
end
