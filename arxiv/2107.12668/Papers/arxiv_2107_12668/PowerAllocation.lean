module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12668.OptimalConstellation

/-!
# Power Allocation Matrices and Constellation Distance Comparisons for PS-NOMA

This module formalizes the two-level rotated power allocation matrix evaluations, interval
comparisons, conventional-NOMA comparison, and strict minimum-distance orderings of Section IV-A
(*"BER Performance"*, Equations (56)–(61) and lines 679–750) of X. Pei, Y. Chen, M. Wen, H. Yu,
E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access Based on NOMA with Power Level
Modulation"*, `arXiv:2107.12668v1`, under standard Lean axioms.

Section IV-A first compares PS-NOMA `(2-PAM, 2-PAM, N = 2)` under equal near-user power
allocation $(0.2, 0.2)$ (Equation (56)) against conventional NOMA `(2-PAM, 4-PAM)` ($N = 1$,
power $(0.2, 0.8)$) at equal spectral efficiency $3\text{ bps/Hz}$ and equal superimposed
constellation order $8$, proving that both schemes achieve the exact same near-user minimum
Euclidean distance while PS-NOMA achieves a strictly larger far-user minimum Euclidean distance
($\sqrt{8 / 5} > 4 / 5$, Fig. 6). It then evaluates five concrete $2 \times 2$ rotated power
allocation matrices $\mathbf{G}$ (Cases 1–4 in Equations (57)–(60) and the benchmark in Equation
(61)), establishing that Cases 1–4 all have strictly smaller power-level and amplitude-level
intervals than the benchmark, evaluating closed-form near-user and far-user minimum Euclidean
distances across all five matrices, confirming that `case4PowerAlloc`, `case1PowerAlloc`, and
`benchmarkPowerAlloc` share the exact same near-user minimum distance $2\sqrt{1/10}$ while
strictly increasing the far-user minimum distance ($\sqrt{3/2} < \sqrt{17/10} < \sqrt{9/5}$), and
proving the complete strict ordering
$\sqrt{13/10} < \sqrt{3/2} < \sqrt{8/5} < \sqrt{17/10} < \sqrt{9/5}$ of far-user minimum
distances across Case 2, the benchmark, Case 3, Case 1, and Case 4.

## Main declarations

* `Papers.arxiv_2107_12668.case1PowerAlloc`–`Papers.arxiv_2107_12668.case4PowerAlloc`,
  `Papers.arxiv_2107_12668.benchmarkPowerAlloc`,
  `Papers.arxiv_2107_12668.powerLevelInterval`,
  `Papers.arxiv_2107_12668.amplitudeLevelInterval`,
  `Papers.arxiv_2107_12668.powerLevelInterval_cases_lt_benchmark`,
  `Papers.arxiv_2107_12668.amplitudeLevelInterval_cases_lt_benchmark`:
  two-level near-user power allocations for Cases 1–4 and the benchmark (Equations (57)–(61)),
  admissibility bounds in $(0, 1/2)$, and strict power-level and amplitude-level interval
  dominance over the benchmark.
* `Papers.arxiv_2107_12668.minDistBTwo_two_benchmarkPowerAlloc`,
  `Papers.arxiv_2107_12668.minDistBTwo_two_case1PowerAlloc`–`case4PowerAlloc`,
  `Papers.arxiv_2107_12668.minDistATwo_two_benchmarkPowerAlloc`,
  `Papers.arxiv_2107_12668.minDistATwo_two_case1PowerAlloc`–`case4PowerAlloc`,
  `Papers.arxiv_2107_12668.case4_pareto_dominates_benchmark_and_case1`:
  closed-form far-user and near-user minimum Euclidean distances for all five allocations and
  confirmation that Case 4 and Case 1 preserve the benchmark near-user minimum distance
  $2\sqrt{1/10}$ while strictly increasing the far-user minimum distance.
* `Papers.arxiv_2107_12668.card_superimposedConstellation_psNoma_two_two_two`,
  `Papers.arxiv_2107_12668.superimposedSymbol_noma_two_four_one_injective`,
  `Papers.arxiv_2107_12668.card_superimposedConstellation_noma_two_four_one`,
  `Papers.arxiv_2107_12668.card_superimposedConstellation_psNoma_eq_noma`,
  `Papers.arxiv_2107_12668.jointConstellationDistB_one_four_noma`,
  `Papers.arxiv_2107_12668.minDistATwo_case3PowerAlloc_eq_noma`,
  `Papers.arxiv_2107_12668.noma_four_pam_lt_minDistBTwo_case3PowerAlloc`,
  `Papers.arxiv_2107_12668.noma_four_pam_lt_minDistB_case3PowerAlloc`:
  comparison of PS-NOMA `(2-PAM, 2-PAM, N = 2)` vs. conventional NOMA `(2-PAM, 4-PAM)` on the
  canonical `InformationTheory.pamPoint`/`InformationTheory.pamSpacing` carrier at equal
  superimposed constellation order $8$ and equal power $(0.2, 0.8)$ (Equation (56), Fig. 6).
* `Papers.arxiv_2107_12668.minDistBTwo_strict_ordering`,
  `Papers.arxiv_2107_12668.minDistB_strict_ordering`,
  `Papers.arxiv_2107_12668.minDistATwo_strict_ordering`:
  complete strict orderings of far-user and near-user minimum Euclidean distances across the
  Section IV-A power allocation matrices.

## Source correspondence

* Section IV-A, Equation (56) and lines 679–698 (`xypei_noma_sm_jsac.tex`, Fig. 6):
  `card_superimposedConstellation_psNoma_two_two_two`,
  `superimposedSymbol_noma_two_four_one_injective`,
  `card_superimposedConstellation_noma_two_four_one`,
  `card_superimposedConstellation_psNoma_eq_noma`, `jointConstellationDistB_one_four_noma`,
  `noma_four_pam_minDistB_le`, `minDistATwo_case3PowerAlloc_eq_noma`,
  `noma_four_pam_lt_minDistBTwo_case3PowerAlloc`, `noma_four_pam_lt_minDistB_case3PowerAlloc`.
* Section IV-A, Equations (57)–(61) and lines 699–750 (`xypei_noma_sm_jsac.tex`, Figs. 7–10):
  `case1PowerAlloc`–`case4PowerAlloc`, `benchmarkPowerAlloc`, `powerLevelInterval`,
  `amplitudeLevelInterval`, `powerLevelInterval_cases_lt_benchmark`,
  `amplitudeLevelInterval_cases_lt_benchmark`, `minDistBTwo_two_benchmarkPowerAlloc`,
  `minDistBTwo_two_case1PowerAlloc`–`case4PowerAlloc`, `minDistATwo_two_benchmarkPowerAlloc`,
  `minDistATwo_two_case1PowerAlloc`–`case4PowerAlloc`, `minDistATwo_case1_case4_eq_benchmark`,
  `case4_pareto_dominates_benchmark_and_case1`, `minDistATwo_strict_ordering`,
  `minDistBTwo_benchmark_lt_case1`, `minDistBTwo_case2_lt_benchmark`,
  `minDistBTwo_benchmark_lt_case3`, `minDistBTwo_benchmark_lt_case4`,
  `minDistBTwo_strict_ordering`, `minDistB_strict_ordering`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open Complex Matrix InformationTheory

/-! ### Two-Level Power Allocation Profiles and Admissibility Bounds -/

/-- Two-level near-user power allocation $p_A = [1/10, 2/10]$. -/
def case1PowerAlloc : Fin 2 → ℝ := ![1 / 10, 2 / 10]

/-- Unfolding formula for `case1PowerAlloc`. -/
theorem case1PowerAlloc_def : case1PowerAlloc = ![1 / 10, 2 / 10] := (rfl)

/-- First level of `case1PowerAlloc`. -/
@[simp, grind =] theorem case1PowerAlloc_zero : case1PowerAlloc 0 = 1 / 10 := (rfl)

/-- Second level of `case1PowerAlloc`. -/
@[simp, grind =] theorem case1PowerAlloc_one : case1PowerAlloc 1 = 2 / 10 := (rfl)

/-- Two-level near-user power allocation $p_A = [3/10, 4/10]$. -/
def case2PowerAlloc : Fin 2 → ℝ := ![3 / 10, 4 / 10]

/-- Unfolding formula for `case2PowerAlloc`. -/
theorem case2PowerAlloc_def : case2PowerAlloc = ![3 / 10, 4 / 10] := (rfl)

/-- First level of `case2PowerAlloc`. -/
@[simp, grind =] theorem case2PowerAlloc_zero : case2PowerAlloc 0 = 3 / 10 := (rfl)

/-- Second level of `case2PowerAlloc`. -/
@[simp, grind =] theorem case2PowerAlloc_one : case2PowerAlloc 1 = 4 / 10 := (rfl)

/-- Equal two-level near-user power allocation $p_A = [2/10, 2/10]$. -/
def case3PowerAlloc : Fin 2 → ℝ := ![2 / 10, 2 / 10]

/-- Unfolding formula for `case3PowerAlloc`. -/
theorem case3PowerAlloc_def : case3PowerAlloc = ![2 / 10, 2 / 10] := (rfl)

/-- First level of `case3PowerAlloc`. -/
@[simp, grind =] theorem case3PowerAlloc_zero : case3PowerAlloc 0 = 2 / 10 := (rfl)

/-- Second level of `case3PowerAlloc`. -/
@[simp, grind =] theorem case3PowerAlloc_one : case3PowerAlloc 1 = 2 / 10 := (rfl)

/-- Equal two-level near-user power allocation $p_A = [1/10, 1/10]$. -/
def case4PowerAlloc : Fin 2 → ℝ := ![1 / 10, 1 / 10]

/-- Unfolding formula for `case4PowerAlloc`. -/
theorem case4PowerAlloc_def : case4PowerAlloc = ![1 / 10, 1 / 10] := (rfl)

/-- First level of `case4PowerAlloc`. -/
@[simp, grind =] theorem case4PowerAlloc_zero : case4PowerAlloc 0 = 1 / 10 := (rfl)

/-- Second level of `case4PowerAlloc`. -/
@[simp, grind =] theorem case4PowerAlloc_one : case4PowerAlloc 1 = 1 / 10 := (rfl)

/-- Benchmark two-level near-user power allocation $p_A = [1/10, 4/10]$. -/
def benchmarkPowerAlloc : Fin 2 → ℝ := ![1 / 10, 4 / 10]

/-- Unfolding formula for `benchmarkPowerAlloc`. -/
theorem benchmarkPowerAlloc_def : benchmarkPowerAlloc = ![1 / 10, 4 / 10] := (rfl)

/-- First level of `benchmarkPowerAlloc`. -/
@[simp, grind =] theorem benchmarkPowerAlloc_zero : benchmarkPowerAlloc 0 = 1 / 10 := (rfl)

/-- Second level of `benchmarkPowerAlloc`. -/
@[simp, grind =] theorem benchmarkPowerAlloc_one : benchmarkPowerAlloc 1 = 4 / 10 := (rfl)

/-- Every entry of `case1PowerAlloc` lies strictly in $(0, 1/2)$. -/
theorem case1PowerAlloc_bounds (l : Fin 2) :
    0 < case1PowerAlloc l ∧ case1PowerAlloc l < 1 / 2 := by fin_cases l <;> simp <;> norm_num

/-- Every entry of `case2PowerAlloc` lies strictly in $(0, 1/2)$. -/
theorem case2PowerAlloc_bounds (l : Fin 2) :
    0 < case2PowerAlloc l ∧ case2PowerAlloc l < 1 / 2 := by fin_cases l <;> simp <;> norm_num

/-- Every entry of `case3PowerAlloc` lies strictly in $(0, 1/2)$. -/
theorem case3PowerAlloc_bounds (l : Fin 2) :
    0 < case3PowerAlloc l ∧ case3PowerAlloc l < 1 / 2 := by fin_cases l <;> simp <;> norm_num

/-- Every entry of `case4PowerAlloc` lies strictly in $(0, 1/2)$. -/
theorem case4PowerAlloc_bounds (l : Fin 2) :
    0 < case4PowerAlloc l ∧ case4PowerAlloc l < 1 / 2 := by fin_cases l <;> simp <;> norm_num

/-- Every entry of `benchmarkPowerAlloc` lies strictly in $(0, 1/2)$. -/
theorem benchmarkPowerAlloc_bounds (l : Fin 2) :
    0 < benchmarkPowerAlloc l ∧ benchmarkPowerAlloc l < 1 / 2 := by
  fin_cases l <;> simp <;> norm_num

/-! ### Power-Level and Amplitude-Level Intervals -/

/-- Power-level interval $|p_A(0) - p_A(1)|$ measuring the separation between the two power
levels of an $N = 2$ near-user power allocation. -/
def powerLevelInterval (pA : Fin 2 → ℝ) : ℝ := |pA 0 - pA 1|

/-- Unfolding formula for `powerLevelInterval`. -/
@[grind =]
theorem powerLevelInterval_def (pA : Fin 2 → ℝ) : powerLevelInterval pA = |pA 0 - pA 1| := (rfl)

/-- Amplitude-level interval $||\alpha_A(0)| - |\alpha_A(1)||$ between the moduli of the two rows
of $\mathbf{G}$. -/
def amplitudeLevelInterval (pA : Fin 2 → ℝ) : ℝ := |‖alphaA pA 0‖ - ‖alphaA pA 1‖|

/-- Unfolding formula for `amplitudeLevelInterval`. -/
@[grind =]
theorem amplitudeLevelInterval_def (pA : Fin 2 → ℝ) :
    amplitudeLevelInterval pA = |‖alphaA pA 0‖ - ‖alphaA pA 1‖| := (rfl)

/-- The power-level interval of `case1PowerAlloc` is $1/10$. -/
@[simp] theorem powerLevelInterval_case1PowerAlloc :
    powerLevelInterval case1PowerAlloc = 1 / 10 := by
  rw [powerLevelInterval_def, case1PowerAlloc_zero, case1PowerAlloc_one]; norm_num

/-- The power-level interval of `case2PowerAlloc` is $1/10$. -/
@[simp] theorem powerLevelInterval_case2PowerAlloc :
    powerLevelInterval case2PowerAlloc = 1 / 10 := by
  rw [powerLevelInterval_def, case2PowerAlloc_zero, case2PowerAlloc_one]; norm_num

/-- The power-level interval of `case3PowerAlloc` is $0$. -/
@[simp] theorem powerLevelInterval_case3PowerAlloc : powerLevelInterval case3PowerAlloc = 0 := by
  rw [powerLevelInterval_def, case3PowerAlloc_zero, case3PowerAlloc_one]; norm_num

/-- The power-level interval of `case4PowerAlloc` is $0$. -/
@[simp] theorem powerLevelInterval_case4PowerAlloc : powerLevelInterval case4PowerAlloc = 0 := by
  rw [powerLevelInterval_def, case4PowerAlloc_zero, case4PowerAlloc_one]; norm_num

/-- The power-level interval of `benchmarkPowerAlloc` is $3/10$. -/
@[simp] theorem powerLevelInterval_benchmarkPowerAlloc :
    powerLevelInterval benchmarkPowerAlloc = 3 / 10 := by
  rw [powerLevelInterval_def, benchmarkPowerAlloc_zero, benchmarkPowerAlloc_one]; norm_num

/-- The amplitude-level interval of `case3PowerAlloc` is $0$. -/
@[simp] theorem amplitudeLevelInterval_case3PowerAlloc :
    amplitudeLevelInterval case3PowerAlloc = 0 := by
  rw [amplitudeLevelInterval_def, norm_alphaA, norm_alphaA, case3PowerAlloc_zero,
    case3PowerAlloc_one, sub_self, abs_zero]

/-- The amplitude-level interval of `case4PowerAlloc` is $0$. -/
@[simp] theorem amplitudeLevelInterval_case4PowerAlloc :
    amplitudeLevelInterval case4PowerAlloc = 0 := by
  rw [amplitudeLevelInterval_def, norm_alphaA, norm_alphaA, case4PowerAlloc_zero,
    case4PowerAlloc_one, sub_self, abs_zero]

/-- All four allocations `case1PowerAlloc` through `case4PowerAlloc` have strictly smaller
power-level intervals than `benchmarkPowerAlloc`. -/
theorem powerLevelInterval_cases_lt_benchmark :
    powerLevelInterval case1PowerAlloc < powerLevelInterval benchmarkPowerAlloc ∧
      powerLevelInterval case2PowerAlloc < powerLevelInterval benchmarkPowerAlloc ∧
      powerLevelInterval case3PowerAlloc < powerLevelInterval benchmarkPowerAlloc ∧
      powerLevelInterval case4PowerAlloc < powerLevelInterval benchmarkPowerAlloc := by
  simp only [powerLevelInterval_case1PowerAlloc, powerLevelInterval_case2PowerAlloc,
    powerLevelInterval_case3PowerAlloc, powerLevelInterval_case4PowerAlloc,
    powerLevelInterval_benchmarkPowerAlloc]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- All four allocations `case1PowerAlloc` through `case4PowerAlloc` have strictly smaller
amplitude-level intervals $||\alpha_A(0)| - |\alpha_A(1)||$ than `benchmarkPowerAlloc`. -/
theorem amplitudeLevelInterval_cases_lt_benchmark :
    amplitudeLevelInterval case1PowerAlloc < amplitudeLevelInterval benchmarkPowerAlloc ∧
      amplitudeLevelInterval case2PowerAlloc < amplitudeLevelInterval benchmarkPowerAlloc ∧
      amplitudeLevelInterval case3PowerAlloc < amplitudeLevelInterval benchmarkPowerAlloc ∧
      amplitudeLevelInterval case4PowerAlloc < amplitudeLevelInterval benchmarkPowerAlloc := by
  have h1_lt_2 : Real.sqrt (1 / 10) < Real.sqrt (2 / 10) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_lt_3 : Real.sqrt (2 / 10) < Real.sqrt (3 / 10) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3_lt_4 : Real.sqrt (3 / 10) < Real.sqrt (4 / 10) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1_lt_4 : Real.sqrt (1 / 10) < Real.sqrt (4 / 10) :=
    lt_trans (lt_trans h1_lt_2 h2_lt_3) h3_lt_4
  have hc1 :
      amplitudeLevelInterval case1PowerAlloc = Real.sqrt (2 / 10) - Real.sqrt (1 / 10) := by
    rw [amplitudeLevelInterval_def, norm_alphaA, norm_alphaA, case1PowerAlloc_zero,
      case1PowerAlloc_one, abs_of_neg (sub_neg.mpr h1_lt_2)]; ring
  have hc2 :
      amplitudeLevelInterval case2PowerAlloc = Real.sqrt (4 / 10) - Real.sqrt (3 / 10) := by
    rw [amplitudeLevelInterval_def, norm_alphaA, norm_alphaA, case2PowerAlloc_zero,
      case2PowerAlloc_one, abs_of_neg (sub_neg.mpr h3_lt_4)]; ring
  have hbm :
      amplitudeLevelInterval benchmarkPowerAlloc =
        Real.sqrt (4 / 10) - Real.sqrt (1 / 10) := by
    rw [amplitudeLevelInterval_def, norm_alphaA, norm_alphaA, benchmarkPowerAlloc_zero,
      benchmarkPowerAlloc_one, abs_of_neg (sub_neg.mpr h1_lt_4)]; ring
  rw [hc1, hc2, amplitudeLevelInterval_case3PowerAlloc, amplitudeLevelInterval_case4PowerAlloc,
    hbm]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Closed-Form Far-User and Near-User Minimum Euclidean Distances -/

/-- Closed-form far-user minimum Euclidean distance $\sqrt{3 / 2}$ for `benchmarkPowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistBTwo_two_benchmarkPowerAlloc :
    minDistBTwo 2 benchmarkPowerAlloc = Real.sqrt (3 / 2) := by
  rw [minDistBTwo_eq_of_le_half (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), pamSpacing_two, one_mul, benchmarkPowerAlloc_zero, benchmarkPowerAlloc_one]
  norm_num

/-- Closed-form far-user minimum Euclidean distance $\sqrt{17 / 10}$ for `case1PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistBTwo_two_case1PowerAlloc :
    minDistBTwo 2 case1PowerAlloc = Real.sqrt (17 / 10) := by
  rw [minDistBTwo_eq_of_le_half (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), pamSpacing_two, one_mul, case1PowerAlloc_zero, case1PowerAlloc_one]
  norm_num

/-- Closed-form far-user minimum Euclidean distance $\sqrt{13 / 10}$ for `case2PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistBTwo_two_case2PowerAlloc :
    minDistBTwo 2 case2PowerAlloc = Real.sqrt (13 / 10) := by
  rw [minDistBTwo_eq_of_le_half (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), pamSpacing_two, one_mul, case2PowerAlloc_zero, case2PowerAlloc_one]
  norm_num

/-- Closed-form far-user minimum Euclidean distance $\sqrt{8 / 5}$ for `case3PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistBTwo_two_case3PowerAlloc :
    minDistBTwo 2 case3PowerAlloc = Real.sqrt (8 / 5) := by
  rw [minDistBTwo_eq_of_le_half (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), pamSpacing_two, one_mul, case3PowerAlloc_zero, case3PowerAlloc_one]
  norm_num

/-- Closed-form far-user minimum Euclidean distance $\sqrt{9 / 5}$ for `case4PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistBTwo_two_case4PowerAlloc :
    minDistBTwo 2 case4PowerAlloc = Real.sqrt (9 / 5) := by
  rw [minDistBTwo_eq_of_le_half (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), pamSpacing_two, one_mul, case4PowerAlloc_zero, case4PowerAlloc_one]
  norm_num

/-- Closed-form near-user minimum Euclidean distance $2\sqrt{1 / 10}$ for `benchmarkPowerAlloc`
with $2$-PAM. -/
@[simp] theorem minDistATwo_two_benchmarkPowerAlloc :
    minDistATwo 2 benchmarkPowerAlloc = 2 * Real.sqrt (1 / 10) := by
  rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two, mul_one, benchmarkPowerAlloc_zero,
    benchmarkPowerAlloc_one, min_eq_left (Real.sqrt_le_sqrt (by norm_num))]

/-- Closed-form near-user minimum Euclidean distance $2\sqrt{1 / 10}$ for `case1PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistATwo_two_case1PowerAlloc :
    minDistATwo 2 case1PowerAlloc = 2 * Real.sqrt (1 / 10) := by
  rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two, mul_one, case1PowerAlloc_zero,
    case1PowerAlloc_one, min_eq_left (Real.sqrt_le_sqrt (by norm_num))]

/-- Closed-form near-user minimum Euclidean distance $2\sqrt{3 / 10}$ for `case2PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistATwo_two_case2PowerAlloc :
    minDistATwo 2 case2PowerAlloc = 2 * Real.sqrt (3 / 10) := by
  rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two, mul_one, case2PowerAlloc_zero,
    case2PowerAlloc_one, min_eq_left (Real.sqrt_le_sqrt (by norm_num))]

/-- Closed-form near-user minimum Euclidean distance $2\sqrt{1 / 5}$ for `case3PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistATwo_two_case3PowerAlloc :
    minDistATwo 2 case3PowerAlloc = 2 * Real.sqrt (1 / 5) := by
  rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two, mul_one, case3PowerAlloc_zero,
    case3PowerAlloc_one, min_self, show (2 / 10 : ℝ) = 1 / 5 by norm_num]

/-- Closed-form near-user minimum Euclidean distance $2\sqrt{1 / 10}$ for `case4PowerAlloc` with
$2$-PAM. -/
@[simp] theorem minDistATwo_two_case4PowerAlloc :
    minDistATwo 2 case4PowerAlloc = 2 * Real.sqrt (1 / 10) := by
  rw [minDistATwo_eq_min_sqrt _ (by decide), pamSpacing_two, mul_one, case4PowerAlloc_zero,
    case4PowerAlloc_one, min_self]

/-- `case1PowerAlloc`, `case4PowerAlloc`, and `benchmarkPowerAlloc` all share the exact same
$2$-PAM near-user minimum Euclidean distance $2\sqrt{1 / 10}$, governed by their common minimum
row power $1 / 10$. -/
theorem minDistATwo_case1_case4_eq_benchmark :
    minDistATwo 2 case1PowerAlloc = minDistATwo 2 benchmarkPowerAlloc ∧
      minDistATwo 2 case4PowerAlloc = minDistATwo 2 benchmarkPowerAlloc := by
  simp

/-! ### Conventional NOMA vs. PS-NOMA at Constellation Order $8$ -/

private lemma superimposedConstellation_eq_image {N M_A M_B : ℕ} (pA : Fin N → ℝ) :
    superimposedConstellation (M_A := M_A) (M_B := M_B) pA =
      Finset.univ.image
        (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2) := by
  ext z
  simp [mem_superimposedConstellation, Prod.exists]

/-- The PS-NOMA $(2\text{-PAM}, 2\text{-PAM}, N = 2)$ superimposed constellation under
`case3PowerAlloc` ($p_A = [1/5, 1/5]$) consists of $8$ distinct complex signal points. -/
@[simp] theorem card_superimposedConstellation_psNoma_two_two_two :
    (superimposedConstellation (M_A := 2) (M_B := 2) case3PowerAlloc).card = 8 := by
  have hinj := superimposedSymbol_two_two_injective
    (fun l ↦ (case3PowerAlloc_bounds l).1) (fun l ↦ (case3PowerAlloc_bounds l).2)
  rw [superimposedConstellation_eq_image, Finset.card_image_of_injective _ hinj]
  decide

/-- The conventional NOMA $(2\text{-PAM}, 4\text{-PAM})$ superimposed constellation map at $N = 1$
with near-user power $p_A = [1/5]$ is injective on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,4 \times
\mathrm{Fin}\,1$. -/
theorem superimposedSymbol_noma_two_four_one_injective :
    Function.Injective
      (fun x : Fin 2 × Fin 4 × Fin 1 ↦ superimposedSymbol (![(1 / 5 : ℝ)]) x.1 x.2.1 x.2.2) := by
  have hd4 : pamSpacing 4 = Real.sqrt (1 / 5) := by rw [pamSpacing_def]; norm_num
  have hs45 : Real.sqrt (1 - 1 / 5) = 2 * Real.sqrt (1 / 5) := by
    rw [show (1 - 1 / 5 : ℝ) = 2 ^ 2 * (1 / 5) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq5 : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hval (kA : Fin 2) (kB : Fin 4) :
      superimposedSymbol (![(1 / 5 : ℝ)] : Fin 1 → ℝ) kA kB 0 =
        ((pamPoint 2 kA * Real.sqrt (1 / 5) + 2 * (2 * (kB.val : ℝ) - 3) / 5 : ℝ) : ℂ) := by
    rw [superimposedSymbol_def, alphaA_eq, alphaB_eq, phaseRotationFactor_zero, one_mul, one_mul,
      Matrix.cons_val_zero, hs45, pamPoint_def 4 kB, hd4]
    have hreal :
        Real.sqrt (1 / 5) * pamPoint 2 kA +
            2 * Real.sqrt (1 / 5) * ((2 * (kB.val : ℝ) + 1 - (4 : ℕ)) * Real.sqrt (1 / 5)) =
          pamPoint 2 kA * Real.sqrt (1 / 5) + 2 * (2 * (kB.val : ℝ) - 3) / 5 := by
      rw [Nat.cast_ofNat]
      linear_combination (4 * (kB.val : ℝ) - 6) * hsq5
    exact_mod_cast hreal
  rintro ⟨kA₁, kB₁, l₁⟩ ⟨kA₂, kB₂, l₂⟩ heq
  have hl : l₁ = l₂ := Subsingleton.elim l₁ l₂
  subst hl
  have hl0 : l₁ = 0 := Subsingleton.elim l₁ 0
  subst hl0
  change superimposedSymbol (![(1 / 5 : ℝ)] : Fin 1 → ℝ) kA₁ kB₁ 0 =
    superimposedSymbol (![(1 / 5 : ℝ)] : Fin 1 → ℝ) kA₂ kB₂ 0 at heq
  rw [hval, hval] at heq
  have hre := Complex.ofReal_injective heq
  have hsq :
      (pamPoint 2 kA₁ - pamPoint 2 kA₂) ^ 2 * (1 / 5) =
        (2 * (2 * (kB₂.val : ℝ) - 3) / 5 - 2 * (2 * (kB₁.val : ℝ) - 3) / 5) ^ 2 := by
    have hlin : (pamPoint 2 kA₁ - pamPoint 2 kA₂) * Real.sqrt (1 / 5) =
        2 * (2 * (kB₂.val : ℝ) - 3) / 5 - 2 * (2 * (kB₁.val : ℝ) - 3) / 5 := by linarith
    calc
      (pamPoint 2 kA₁ - pamPoint 2 kA₂) ^ 2 * (1 / 5)
        = ((pamPoint 2 kA₁ - pamPoint 2 kA₂) * Real.sqrt (1 / 5)) ^ 2 := by rw [mul_pow, hsq5]
      _ = (2 * (2 * (kB₂.val : ℝ) - 3) / 5 - 2 * (2 * (kB₁.val : ℝ) - 3) / 5) ^ 2 := by
        rw [hlin]
  fin_cases kA₁ <;> fin_cases kA₂ <;> fin_cases kB₁ <;> fin_cases kB₂
  all_goals
    first
    | rfl
    | (exfalso
       simp only [Fin.zero_eta, Fin.mk_one, pamPoint_two_zero, pamPoint_two_one,
         Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsq
       norm_num at hsq)

/-- The conventional NOMA $(2\text{-PAM}, 4\text{-PAM})$ superimposed constellation at $N = 1$
with near-user power $p_A = [1/5]$ consists of $8$ distinct complex signal points. -/
theorem card_superimposedConstellation_noma_two_four_one :
    (superimposedConstellation (N := 1) (M_A := 2) (M_B := 4) ![1 / 5]).card = 8 := by
  rw [superimposedConstellation_eq_image,
    Finset.card_image_of_injective _ superimposedSymbol_noma_two_four_one_injective]
  decide

/-- PS-NOMA $(2\text{-PAM}, 2\text{-PAM}, N = 2)$ under `case3PowerAlloc` and conventional NOMA
$(2\text{-PAM}, 4\text{-PAM})$ at $N = 1$ with $p_A = [1/5]$ have the exact same superimposed
constellation order $8$. -/
theorem card_superimposedConstellation_psNoma_eq_noma :
    (superimposedConstellation (M_A := 2) (M_B := 2) case3PowerAlloc).card =
      (superimposedConstellation (N := 1) (M_A := 2) (M_B := 4) ![1 / 5]).card := by
  rw [card_superimposedConstellation_psNoma_two_two_two,
    card_superimposedConstellation_noma_two_four_one]

/-- In conventional NOMA $(2\text{-PAM}, 4\text{-PAM})$ with $N = 1$ and $p_A = [1/5]$, adjacent
far-user $4$-PAM constellation points have Euclidean distance $4 / 5$. -/
theorem jointConstellationDistB_one_four_noma :
    jointConstellationDistB (N := 1) (M_B := 4) ![1 / 5] 0 0 0 1 = 4 / 5 := by
  rw [jointConstellationDistB_same_level (![1 / 5] : Fin 1 → ℝ) 0 0 1 (by decide),
    pamSpacing_def, norm_alphaB, Matrix.cons_val_zero]
  have hadj : |((0 : Fin 4).val : ℝ) - ((1 : Fin 4).val : ℝ)| = 1 := by norm_num
  have hmul : Real.sqrt (3 / ((4 : ℝ) ^ 2 - 1)) * Real.sqrt (1 - 1 / 5) = 2 / 5 := by
    rw [← Real.sqrt_mul (by norm_num),
      show (3 / ((4 : ℝ) ^ 2 - 1)) * (1 - 1 / 5) = (2 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hadj, mul_one, Nat.cast_ofNat, mul_assoc, hmul]
  norm_num

/-- Every pair of distinct far-user $4$-PAM symbols in conventional NOMA with $p_A = [1/5]$ lies
at Euclidean distance at least $4 / 5$. -/
theorem noma_four_pam_minDistB_le {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) :
    4 / 5 ≤ jointConstellationDistB (N := 1) (M_B := 4) ![1 / 5] 0 k₁ 0 k₂ := by
  have h1 : (1 : ℝ) ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| := by
    fin_cases k₁ <;> fin_cases k₂ <;> first | contradiction | norm_num
  have hratio : jointConstellationDistB (N := 1) (M_B := 4) ![1 / 5] 0 k₁ 0 k₂ =
      |(k₁.val : ℝ) - (k₂.val : ℝ)| *
        jointConstellationDistB (N := 1) (M_B := 4) ![1 / 5] 0 0 0 1 := by
    rw [jointConstellationDistB_same_level (![1 / 5] : Fin 1 → ℝ) 0 k₁ k₂ (by decide),
      jointConstellationDistB_same_level (![1 / 5] : Fin 1 → ℝ) 0 0 1 (by decide)]
    norm_num; ring
  rw [hratio, jointConstellationDistB_one_four_noma]
  nlinarith

/-- At equal near-user power $1/5$, PS-NOMA $(2\text{-PAM}, 2\text{-PAM}, N = 2)$ and
conventional NOMA $(2\text{-PAM}, 4\text{-PAM})$ achieve the exact same near-user minimum
Euclidean distance. -/
theorem minDistATwo_case3PowerAlloc_eq_noma :
    minDistATwo 2 case3PowerAlloc = minDistALevel (N := 1) 2 ![1 / 5] 0 := by
  rw [minDistATwo_two_case3PowerAlloc, minDistALevel_eq_sqrt, pamSpacing_two, mul_one,
    Matrix.cons_val_zero]

/-- At equal constellation order $8$ and equal power allocation $(0.2, 0.8)$, PS-NOMA
$(2\text{-PAM}, 2\text{-PAM}, N = 2)$ achieves a strictly larger far-user minimum Euclidean
distance ($\sqrt{8 / 5}$) than conventional NOMA $(2\text{-PAM}, 4\text{-PAM})$ ($4 / 5$). -/
theorem noma_four_pam_lt_minDistBTwo_case3PowerAlloc :
    jointConstellationDistB (N := 1) (M_B := 4) ![1 / 5] 0 0 0 1 <
      minDistBTwo 2 case3PowerAlloc := by
  rw [jointConstellationDistB_one_four_noma, minDistBTwo_two_case3PowerAlloc,
    show (4 / 5 : ℝ) = Real.sqrt ((4 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Global-minimum form of the far-user distance advantage of PS-NOMA
$(2\text{-PAM}, 2\text{-PAM}, N = 2)$ over conventional NOMA $(2\text{-PAM}, 4\text{-PAM})$ at
equal constellation order $8$ and power $(0.2, 0.8)$. -/
theorem noma_four_pam_lt_minDistB_case3PowerAlloc :
    jointConstellationDistB (N := 1) (M_B := 4) ![1 / 5] 0 0 0 1 <
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) case3PowerAlloc := by
  rw [minDistB_two_two_eq_minDistBTwo]
  exact noma_four_pam_lt_minDistBTwo_case3PowerAlloc

/-! ### Strict Minimum-Distance Orderings Across Power Allocations -/

/-- `case1PowerAlloc` achieves a strictly larger far-user minimum Euclidean distance than
`benchmarkPowerAlloc` ($\sqrt{3 / 2} < \sqrt{17 / 10}$). -/
theorem minDistBTwo_benchmark_lt_case1 :
    minDistBTwo 2 benchmarkPowerAlloc < minDistBTwo 2 case1PowerAlloc := by
  rw [minDistBTwo_two_benchmarkPowerAlloc, minDistBTwo_two_case1PowerAlloc]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `case2PowerAlloc` achieves a strictly smaller far-user minimum Euclidean distance than
`benchmarkPowerAlloc` ($\sqrt{13 / 10} < \sqrt{3 / 2}$). -/
theorem minDistBTwo_case2_lt_benchmark :
    minDistBTwo 2 case2PowerAlloc < minDistBTwo 2 benchmarkPowerAlloc := by
  rw [minDistBTwo_two_case2PowerAlloc, minDistBTwo_two_benchmarkPowerAlloc]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `case3PowerAlloc` achieves a strictly larger far-user minimum Euclidean distance than
`benchmarkPowerAlloc` ($\sqrt{3 / 2} < \sqrt{8 / 5}$). -/
theorem minDistBTwo_benchmark_lt_case3 :
    minDistBTwo 2 benchmarkPowerAlloc < minDistBTwo 2 case3PowerAlloc := by
  rw [minDistBTwo_two_benchmarkPowerAlloc, minDistBTwo_two_case3PowerAlloc]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `case4PowerAlloc` achieves a strictly larger far-user minimum Euclidean distance than
`benchmarkPowerAlloc` ($\sqrt{3 / 2} < \sqrt{9 / 5}$). -/
theorem minDistBTwo_benchmark_lt_case4 :
    minDistBTwo 2 benchmarkPowerAlloc < minDistBTwo 2 case4PowerAlloc := by
  rw [minDistBTwo_two_benchmarkPowerAlloc, minDistBTwo_two_case4PowerAlloc]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Equal-amplitude `case4PowerAlloc` ($[1/10, 1/10]$) and reduced-interval `case1PowerAlloc`
($[1/10, 2/10]$) preserve the exact near-user minimum distance $2\sqrt{1/10}$ of
`benchmarkPowerAlloc` ($[1/10, 4/10]$) while strictly increasing the far-user minimum Euclidean
distance from $\sqrt{3/2}$ to $\sqrt{17/10}$ to $\sqrt{9/5}$. -/
theorem case4_pareto_dominates_benchmark_and_case1 :
    minDistATwo 2 case4PowerAlloc = minDistATwo 2 benchmarkPowerAlloc ∧
      minDistATwo 2 case4PowerAlloc = minDistATwo 2 case1PowerAlloc ∧
      minDistBTwo 2 benchmarkPowerAlloc < minDistBTwo 2 case1PowerAlloc ∧
      minDistBTwo 2 case1PowerAlloc < minDistBTwo 2 case4PowerAlloc := by
  refine ⟨by simp, by simp, minDistBTwo_benchmark_lt_case1, ?_⟩
  rw [minDistBTwo_two_case1PowerAlloc, minDistBTwo_two_case4PowerAlloc]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict ordering of the distinct near-user minimum Euclidean distances across the two-level
power allocations: $2\sqrt{1/10} < 2\sqrt{1/5} < 2\sqrt{3/10}$. -/
theorem minDistATwo_strict_ordering :
    minDistATwo 2 benchmarkPowerAlloc < minDistATwo 2 case3PowerAlloc ∧
      minDistATwo 2 case3PowerAlloc < minDistATwo 2 case2PowerAlloc := by
  rw [minDistATwo_two_benchmarkPowerAlloc, minDistATwo_two_case3PowerAlloc,
    minDistATwo_two_case2PowerAlloc]
  exact ⟨mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num),
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)⟩

/-- Complete strict ordering of the far-user minimum Euclidean distances across all five two-level
power allocations:
$\sqrt{13 / 10} < \sqrt{3 / 2} < \sqrt{8 / 5} < \sqrt{17 / 10} < \sqrt{9 / 5}$. -/
theorem minDistBTwo_strict_ordering :
    minDistBTwo 2 case2PowerAlloc < minDistBTwo 2 benchmarkPowerAlloc ∧
      minDistBTwo 2 benchmarkPowerAlloc < minDistBTwo 2 case3PowerAlloc ∧
      minDistBTwo 2 case3PowerAlloc < minDistBTwo 2 case1PowerAlloc ∧
      minDistBTwo 2 case1PowerAlloc < minDistBTwo 2 case4PowerAlloc := by
  refine ⟨minDistBTwo_case2_lt_benchmark, minDistBTwo_benchmark_lt_case3, ?_, ?_⟩
  · rw [minDistBTwo_two_case3PowerAlloc, minDistBTwo_two_case1PowerAlloc]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [minDistBTwo_two_case1PowerAlloc, minDistBTwo_two_case4PowerAlloc]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Complete strict ordering of the global far-user minimum Euclidean distance `minDistB` across
all five two-level power allocations. -/
theorem minDistB_strict_ordering :
    minDistB (N := 2) (M_B := 2) (by decide) (by decide) case2PowerAlloc <
        minDistB (N := 2) (M_B := 2) (by decide) (by decide) benchmarkPowerAlloc ∧
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) benchmarkPowerAlloc <
        minDistB (N := 2) (M_B := 2) (by decide) (by decide) case3PowerAlloc ∧
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) case3PowerAlloc <
        minDistB (N := 2) (M_B := 2) (by decide) (by decide) case1PowerAlloc ∧
      minDistB (N := 2) (M_B := 2) (by decide) (by decide) case1PowerAlloc <
        minDistB (N := 2) (M_B := 2) (by decide) (by decide) case4PowerAlloc := by
  simp only [minDistB_two_two_eq_minDistBTwo]
  exact minDistBTwo_strict_ordering

end Papers.arxiv_2107_12668
