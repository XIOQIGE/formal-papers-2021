module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.Defs
public import PaperLib.Probability.Decision.FiniteHorizonMDP.MonotoneProjection
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Tactic.Positivity

/-!
# Stepsize Schedules, Value Initializations, and Performance Metrics (Sections 5.2.2 & 6.2)

Formalization of Section 5.2.2 (`\label{Sec:Stepsize}`, Equations `(17)`–`(18)`) and Section 6.2
(`\label{RBI}`, Equations `(19)`–`(23)`, `TS_Manuscript.tex:548–615, 664–887`) of Asadi and Nurre
Pinkley (`arXiv:2105.07026v1`):
- Harmonic and George–Powell Search-Then-Converge (STC) stepsize schedules with Robbins–Monro
  conditions and benchmark calibrations (`sairpHarmonicStep_*`, `sairpStcStep_*`);
- Five-feature OLS regression initialization (`regFeatureVec`, `regDesignMatrix`, `regOlsCoeffs`,
  `BatterySwapStation.regInitValue`) and monotone value initializations (`madpZeroInit`,
  `madpMInit`);
- Optimality-gap and policy-difference evaluation metrics (`optGapPct`, `iterAvgOptGap`,
  `scenarioAvgOptGap`, `policyRelDiffPct`).

The end-to-end Algorithm 1 lines 1–6 MADP-RB pipeline (`madpRbTrainIndex`, `madpRbDesignMatrix`,
`madpRbTargetVec`, `madpRbCoeffs`, `BatterySwapStation.madpRbInit`) and concrete witnesses live in
`Papers/arxiv_2105_07026/RegressionInit.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2105_07026

/-! ### 1. Stepsize Schedules (Section 5.2.2, Equations 17–18) -/

/-- Harmonic stepsize $\alpha_n = \frac{w}{w + n - 1}$. -/
def sairpHarmonicStep (w : ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.harmonicStepSize w n

lemma sairpHarmonicStep_def (w : ℝ) (n : ℕ) :
    sairpHarmonicStep w n = ProbabilityTheory.harmonicStepSize w n := rfl

@[simp, grind =]
lemma sairpHarmonicStep_one {w : ℝ} (hw : w ≠ 0) :
    sairpHarmonicStep w 1 = 1 :=
  ProbabilityTheory.harmonicStepSize_one hw

lemma sairpHarmonicStep_pos_and_le_one {w : ℝ} (hw : 0 < w) (n : ℕ) :
    0 < sairpHarmonicStep w n ∧ sairpHarmonicStep w n ≤ 1 :=
  ProbabilityTheory.harmonicStepSize_pos_and_le_one hw n

/-- The harmonic stepsize satisfies `IsRobbinsMonroStepSize` for every $w > 0$. -/
theorem sairpHarmonicStep_isRobbinsMonro {w : ℝ} (hw : 0 < w) :
    ProbabilityTheory.IsRobbinsMonroStepSize (fun k ↦ sairpHarmonicStep w (k + 1)) :=
  ProbabilityTheory.isRobbinsMonroStepSize_harmonicStepSize hw

/-- Paper benchmark calibration (`TS_Manuscript.tex:725`): at $w = 25000$ and final iteration
$\tau = 500000$, `sairpHarmonicStep 25000 500000 < 0.05`. -/
theorem sairpHarmonicStep_benchmark_lt :
    sairpHarmonicStep 25000 500000 < 0.05 := by
  rw [sairpHarmonicStep_def, ProbabilityTheory.harmonicStepSize_def]
  norm_num

/-- George–Powell Search-Then-Converge (STC) stepsize schedule:
$\alpha_n = \alpha_0 \frac{\mu_2 / n + \mu_1}{\mu_2 / n + \mu_1 + n^\zeta - 1}$. -/
def sairpStcStep (α₀ μ₁ μ₂ ζ : ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.stcStepSize α₀ μ₁ μ₂ ζ n

lemma sairpStcStep_def (α₀ μ₁ μ₂ ζ : ℝ) (n : ℕ) :
    sairpStcStep α₀ μ₁ μ₂ ζ n = ProbabilityTheory.stcStepSize α₀ μ₁ μ₂ ζ n := rfl

@[simp, grind =]
lemma sairpStcStep_one {α₀ μ₁ μ₂ : ℝ} (hμ : μ₂ + μ₁ ≠ 0) (ζ : ℝ) :
    sairpStcStep α₀ μ₁ μ₂ ζ 1 = α₀ :=
  ProbabilityTheory.stcStepSize_one hμ ζ

lemma sairpStcStep_pos_and_le {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 ≤ μ₂) (hζ : 0 ≤ ζ) {n : ℕ} (hn : 1 ≤ n) :
    0 < sairpStcStep α₀ μ₁ μ₂ ζ n ∧ sairpStcStep α₀ μ₁ μ₂ ζ n ≤ α₀ :=
  ProbabilityTheory.stcStepSize_pos_and_le hα hμ₁ hμ₂ hζ hn

/-- Exact Robbins–Monro characterization of `sairpStcStep` ($1/2 < \zeta \le 1$). -/
theorem sairpStcStep_isRobbinsMonro_iff {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 ≤ μ₂) (hζ : 0 < ζ) :
    ProbabilityTheory.IsRobbinsMonroStepSize (fun k ↦ sairpStcStep α₀ μ₁ μ₂ ζ (k + 1)) ↔
      1 / 2 < ζ ∧ ζ ≤ 1 :=
  ProbabilityTheory.isRobbinsMonroStepSize_stcStepSize_iff hα hμ₁ hμ₂ hζ

/-- Paper benchmark STC calibration (`TS_Manuscript.tex:725`): $(\alpha_0, \mu_1, \mu_2, \zeta) =
(1, 600, 1000, 0.7)$ yields $\alpha_1 = 1$ and satisfies `IsRobbinsMonroStepSize`. -/
theorem sairpStcStep_benchmark_isRobbinsMonro :
    sairpStcStep 1 600 1000 (7 / 10) 1 = 1 ∧
      ProbabilityTheory.IsRobbinsMonroStepSize
        (fun k ↦ sairpStcStep 1 600 1000 (7 / 10) (k + 1)) := by
  refine ⟨sairpStcStep_one (by norm_num) (7 / 10), ?_⟩
  exact (sairpStcStep_isRobbinsMonro_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

/-! ### 2. Regression-Based and Arbitrary Monotone Initialization (Section 6.2) -/

/-- Five-dimensional regression feature vector $[1, M, s^1_t, s^2_t, t]$. -/
def regFeatureVec {L : ℕ} (M t : ℕ) (s : Fin (M + 1) × Fin (L + 2))
    (capFn : Fin (L + 2) → ℝ) : Fin 5 → ℝ :=
  ![1, (M : ℝ), (s.1.1 : ℝ), capFn s.2, (t : ℝ)]

lemma regFeatureVec_def {L : ℕ} (M t : ℕ) (s : Fin (M + 1) × Fin (L + 2))
    (capFn : Fin (L + 2) → ℝ) :
    regFeatureVec M t s capFn = ![1, (M : ℝ), (s.1.1 : ℝ), capFn s.2, (t : ℝ)] := rfl

/-- OLS design matrix assembling rows $[1, M_i, s^1_i, s^2_i, t_i]$ from training samples of
small BI-solved SAIRP instances (`\label{alg:Amin}` lines 1–6). -/
def regDesignMatrix {ι : Type*} (samples : ι → ℝ × ℝ × ℝ × ℝ) : Matrix ι (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    ![1, (samples i).1, (samples i).2.1, (samples i).2.2.1, (samples i).2.2.2] j

lemma regDesignMatrix_row_eq_regFeatureVec {ι : Type*} (st : BatterySwapStation)
    (t : ℕ) (s : ι → Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (i : ι) :
    regDesignMatrix (fun k ↦ ((st.batteries : ℝ), ((s k).1.1 : ℝ), st.capVal (s k).2, (t : ℝ)))
      i = regFeatureVec st.batteries t (s i) st.capVal := by
  ext j
  simp [regDesignMatrix, regFeatureVec]

/-- Ordinary least squares regression coefficients $\hat{h} = (X^{\mathsf{T}} X)^{-1}
X^{\mathsf{T}} y$ (`\label{eq:reg}`, `\label{alg:Amin}` line 6). -/
def regOlsCoeffs {ι : Type*} [Fintype ι] (X : Matrix ι (Fin 5) ℝ) (y : ι → ℝ) : Fin 5 → ℝ :=
  ProbabilityTheory.multipleOlsEstimate X y

lemma regOlsCoeffs_def {ι : Type*} [Fintype ι] (X : Matrix ι (Fin 5) ℝ) (y : ι → ℝ) :
    regOlsCoeffs X y = ProbabilityTheory.multipleOlsEstimate X y := rfl

/-- Under full column rank, `regOlsCoeffs X y` minimizes the sum-of-squared-errors objective
`olsObjective X y`. -/
theorem regOlsCoeffs_isMinOn_olsObjective {ι : Type*} [Fintype ι] {X : Matrix ι (Fin 5) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) (y : ι → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective X y) Set.univ (regOlsCoeffs X y) :=
  fun β _ ↦ ProbabilityTheory.olsObjective_multipleOlsEstimate_le hX y β

/-- Under full column rank, `regOlsCoeffs X y` is the unique global minimizer of
`olsObjective X y`. -/
theorem regOlsCoeffs_unique {ι : Type*} [Fintype ι] {X : Matrix ι (Fin 5) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) (y : ι → ℝ) (h : Fin 5 → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective X y) Set.univ h ↔ h = regOlsCoeffs X y :=
  ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX y h

/-- Exact noiseless parameter recovery for `regOlsCoeffs` under full column rank. -/
theorem regOlsCoeffs_exact_recovery {ι : Type*} [Fintype ι] {X : Matrix ι (Fin 5) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) (h : Fin 5 → ℝ) :
    regOlsCoeffs X (X *ᵥ h) = h :=
  ProbabilityTheory.multipleOlsEstimate_mulVec hX h

namespace BatterySwapStation

variable (st : BatterySwapStation)

/-- Linear regression value-function initialization:
$\overline{V}^0_t(s_t) = h_0 + h_1 M + h_2 s^1_t + h_3 s^2_t + h_4 t$. -/
def regInitValue (h : Fin 5 → ℝ) (t : ℕ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) : ℝ :=
  h 0 + h 1 * (st.batteries : ℝ) + h 2 * (s.1.1 : ℝ) + h 3 * st.capVal s.2 + h 4 * (t : ℝ)

lemma regInitValue_def (h : Fin 5 → ℝ) (t : ℕ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.regInitValue h t s =
      h 0 + h 1 * (st.batteries : ℝ) + h 2 * (s.1.1 : ℝ) + h 3 * st.capVal s.2 +
        h 4 * (t : ℝ) := rfl

lemma regInitValue_eq_dotProduct (h : Fin 5 → ℝ) (t : ℕ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.regInitValue h t s = h ⬝ᵥ regFeatureVec st.batteries t s st.capVal := by
  rw [regInitValue_def, regFeatureVec_def, dotProduct, Fin.sum_univ_five]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `st.regInitValue h t` is monotone non-decreasing on $S^1 \times S^2$ whenever the state
regression slopes $h_2, h_3$ are nonnegative. -/
theorem regInitValue_monotone {h : Fin 5 → ℝ} (hh2 : 0 ≤ h 2) (hh3 : 0 ≤ h 3) (t : ℕ) :
    Monotone (st.regInitValue h t) := by
  intro s s' hs
  rw [Prod.le_def] at hs
  rw [regInitValue_def, regInitValue_def]
  have hs1 : (s.1.1 : ℝ) ≤ (s'.1.1 : ℝ) := Nat.cast_le.mpr hs.1
  have hs2 : st.capVal s.2 ≤ st.capVal s'.2 := st.capVal_mono hs.2
  nlinarith

/-- Standard MADP zero initial value approximation $\overline{V}^0_t(s_t) = 0$
(`TS_Manuscript.tex:746`). -/
def madpZeroInit (_ : ℕ) (_ : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) : ℝ := 0

lemma madpZeroInit_def (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.madpZeroInit t s = 0 := rfl

/-- `madpZeroInit` is monotone non-decreasing on $S^1 \times S^2$. -/
theorem madpZeroInit_monotone (t : ℕ) : Monotone (st.madpZeroInit t) :=
  fun _ _ _ ↦ le_rfl

/-- Arbitrary monotone initial value approximation used in MADP-M (`TS_Manuscript.tex:746`):
$\overline{V}^0_t(s_t) = \rho_{s^2_t} s^1_t + k(N - t)$, matching $\frac{\beta(1 + s^2_t -
2\theta)}{1 - \theta} s^1_t + k(N - t)$ on operational states and $0 + k(N - t)$ at $s^2_t = 0$. -/
def madpMInit (k : ℝ) (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) : ℝ :=
  st.swapRate s.2 * (s.1.1 : ℝ) + k * ((st.horizon : ℝ) - (t : ℝ))

lemma madpMInit_def (k : ℝ) (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.madpMInit k t s = st.swapRate s.2 * (s.1.1 : ℝ) + k * ((st.horizon : ℝ) - (t : ℝ)) := rfl

lemma madpMInit_eq_of_ne_zero (k : ℝ) (t : ℕ)
    {s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)} (hs2 : s.2 ≠ 0) :
    st.madpMInit k t s =
      st.beta * (1 + st.capVal s.2 - 2 * st.threshold) / (1 - st.threshold) * (s.1.1 : ℝ) +
        k * ((st.horizon : ℝ) - (t : ℝ)) := by
  rw [madpMInit_def, st.swapRate_eq_simplified hs2]

/-- `st.madpMInit k t` is monotone non-decreasing on $S^1 \times S^2$ for every $k$ and $t$. -/
theorem madpMInit_monotone (k : ℝ) (t : ℕ) : Monotone (st.madpMInit k t) := by
  intro s s' hs
  rw [Prod.le_def] at hs
  rw [madpMInit_def, madpMInit_def]
  have hmul : st.swapRate s.2 * (s.1.1 : ℝ) ≤ st.swapRate s'.2 * (s'.1.1 : ℝ) :=
    mul_le_mul (st.swapRate_mono hs.2) (Nat.cast_le.mpr hs.1) (Nat.cast_nonneg _)
      (st.swapRate_nonneg s'.2)
  linarith

/-- Nonnegativity of `st.madpMInit k t` for $0 \le k$ and $t \le N$. -/
theorem madpMInit_nonneg {k : ℝ} (hk : 0 ≤ k) {t : ℕ} (ht : t ≤ st.horizon)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    0 ≤ st.madpMInit k t s := by
  rw [madpMInit_def]
  have h1 : 0 ≤ st.swapRate s.2 * (s.1.1 : ℝ) :=
    mul_nonneg (st.swapRate_nonneg s.2) (Nat.cast_nonneg _)
  have h2 : 0 ≤ k * ((st.horizon : ℝ) - (t : ℝ)) :=
    mul_nonneg hk (sub_nonneg.mpr (Nat.cast_le.mpr ht))
  exact add_nonneg h1 h2

end BatterySwapStation

/-! ### 4. Optimality Gap and Policy Difference Metrics (Equations 20–23) -/

/-- Percentage optimality gap comparing an approximate expected reward `vApprox` against the
exact backward-induction optimal value `vBI` (`\label{OptGap}`, Equation `(20)`):
$\left|\frac{v_{\mathrm{BI}} - v_{\mathrm{approx}}}{v_{\mathrm{BI}}}\right| \times 100$. -/
def optGapPct (vBI vApprox : ℝ) : ℝ :=
  |(vBI - vApprox) / vBI| * 100

lemma optGapPct_def (vBI vApprox : ℝ) :
    optGapPct vBI vApprox = |(vBI - vApprox) / vBI| * 100 := rfl

lemma optGapPct_nonneg (vBI vApprox : ℝ) : 0 ≤ optGapPct vBI vApprox := by
  rw [optGapPct_def]
  positivity

@[simp, grind =]
lemma optGapPct_self (v : ℝ) : optGapPct v v = 0 := by
  simp [optGapPct]

/-- Exact zero-gap characterization (`vBI ≠ 0` guards against Lean's totalized division by
zero). -/
theorem optGapPct_eq_zero_iff {vBI vApprox : ℝ} (hv : vBI ≠ 0) :
    optGapPct vBI vApprox = 0 ↔ vApprox = vBI := by
  rw [optGapPct_def, mul_eq_zero]
  simp [hv, sub_eq_zero, eq_comm]

/-- Iteration-averaged percentage optimality gap $g^s_m = \frac{1}{\tau} \sum_{i=1}^{\tau}
\mathrm{optGapPct}(v_{\mathrm{opt}}, v_i)$ (`\label{AvgDev}`, Equation `(21)`). -/
def iterAvgOptGap (τ : ℕ) (vOpt : ℝ) (vIter : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 τ, optGapPct vOpt (vIter i)) / (τ : ℝ)

lemma iterAvgOptGap_def (τ : ℕ) (vOpt : ℝ) (vIter : ℕ → ℝ) :
    iterAvgOptGap τ vOpt vIter =
      (∑ i ∈ Finset.Icc 1 τ, optGapPct vOpt (vIter i)) / (τ : ℝ) := rfl

lemma iterAvgOptGap_nonneg (τ : ℕ) (vOpt : ℝ) (vIter : ℕ → ℝ) :
    0 ≤ iterAvgOptGap τ vOpt vIter := by
  rw [iterAvgOptGap_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ optGapPct_nonneg vOpt (vIter i))
    (Nat.cast_nonneg τ)

/-- Exact zero characterization for `iterAvgOptGap` on `0 < τ` iterations and `vOpt ≠ 0`. -/
theorem iterAvgOptGap_eq_zero_iff {τ : ℕ} (hτ : 0 < τ) {vOpt : ℝ} (hv : vOpt ≠ 0)
    (vIter : ℕ → ℝ) :
    iterAvgOptGap τ vOpt vIter = 0 ↔ ∀ i ∈ Finset.Icc 1 τ, vIter i = vOpt := by
  have hτpos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  rw [iterAvgOptGap_def, div_eq_zero_iff, or_iff_left hτpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ optGapPct_nonneg vOpt (vIter i))]
  refine ⟨fun h i hi ↦ (optGapPct_eq_zero_iff hv).mp (h i hi), fun h i hi ↦ ?_⟩
  rw [h i hi, optGapPct_self]

/-- `iterAvgOptGap` is bounded above by any uniform upper bound on the iteration gaps. -/
theorem iterAvgOptGap_le_of_le {τ : ℕ} (hτ : 0 < τ) (vOpt : ℝ) (vIter : ℕ → ℝ) {B : ℝ}
    (hB : ∀ i ∈ Finset.Icc 1 τ, optGapPct vOpt (vIter i) ≤ B) :
    iterAvgOptGap τ vOpt vIter ≤ B := by
  have hτpos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  rw [iterAvgOptGap_def, div_le_iff₀ hτpos]
  calc
    ∑ i ∈ Finset.Icc 1 τ, optGapPct vOpt (vIter i)
      ≤ ∑ _i ∈ Finset.Icc 1 τ, B := Finset.sum_le_sum hB
    _ = B * (τ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show τ + 1 - 1 = τ by omega, nsmul_eq_mul, mul_comm]

/-- Numerator-norm form of `iterAvgOptGap` (`\label{AvgDev}`, Equation `(21)`) when `0 < vOpt`. -/
theorem iterAvgOptGap_eq_of_pos (τ : ℕ) {vOpt : ℝ} (hv : 0 < vOpt) (vIter : ℕ → ℝ) :
    iterAvgOptGap τ vOpt vIter =
      (∑ i ∈ Finset.Icc 1 τ, |vIter i - vOpt| / vOpt * 100) / (τ : ℝ) := by
  rw [iterAvgOptGap_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [optGapPct_def, abs_div, abs_sub_comm, abs_of_pos hv]

/-- Scenario-averaged optimality gap $\overline{g_m} = \frac{1}{|\iota|} \sum_{s \in \iota}
g^s_m$ (`\label{eq:Gbar}`, specialized in the paper to $\iota = \mathrm{Fin}\,40$). -/
def scenarioAvgOptGap {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  (∑ s : ι, g s) / (Fintype.card ι : ℝ)

lemma scenarioAvgOptGap_def {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    scenarioAvgOptGap g = (∑ s : ι, g s) / (Fintype.card ι : ℝ) := rfl

lemma scenarioAvgOptGap_nonneg {ι : Type*} [Fintype ι] {g : ι → ℝ} (hg : ∀ s, 0 ≤ g s) :
    0 ≤ scenarioAvgOptGap g := by
  rw [scenarioAvgOptGap_def]
  exact div_nonneg (Finset.sum_nonneg fun s _ ↦ hg s) (Nat.cast_nonneg _)

/-- Exact zero characterization for `scenarioAvgOptGap` on a nonempty finite scenario set. -/
theorem scenarioAvgOptGap_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ}
    (hg : ∀ s, 0 ≤ g s) :
    scenarioAvgOptGap g = 0 ↔ ∀ s, g s = 0 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [scenarioAvgOptGap_def, div_eq_zero_iff, or_iff_left hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hg s)]
  simp

/-- Averaging bound: `scenarioAvgOptGap g` is bounded above by the maximum gap across scenarios. -/
theorem scenarioAvgOptGap_le_max {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    scenarioAvgOptGap g ≤ Finset.univ.sup' Finset.univ_nonempty g := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [scenarioAvgOptGap_def, div_le_iff₀ hcard]
  calc
    ∑ s : ι, g s ≤ ∑ _s : ι, Finset.univ.sup' Finset.univ_nonempty g :=
      Finset.sum_le_sum fun s _ ↦ Finset.le_sup' g (Finset.mem_univ s)
    _ = Finset.univ.sup' Finset.univ_nonempty g * (Fintype.card ι : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Paper 40-scenario specialization $\overline{g_m} = \frac{1}{40} \sum_{s=1}^{40} g^s_m$
(`\label{eq:Gbar}`, Equation `(22)`). -/
theorem scenarioAvgOptGap_fin40 (g : Fin 40 → ℝ) :
    scenarioAvgOptGap g = (∑ s : Fin 40, g s) / 40 := by
  rw [scenarioAvgOptGap_def]
  simp

/-- Average relative percentage difference in total policy actions across scenarios
(`\label{ReleativeDiff}`, Equation `(23)`): $\frac{1}{|\iota|} \sum_{s \in \iota}
\left|\frac{\overline{TC_s^a} - TC_s^a}{TC_s^a}\right| \times 100$. -/
def policyRelDiffPct {ι : Type*} [Fintype ι] (tcRef tcAlt : ι → ℝ) : ℝ :=
  (∑ s : ι, |(tcAlt s - tcRef s) / tcRef s| * 100) / (Fintype.card ι : ℝ)

lemma policyRelDiffPct_def {ι : Type*} [Fintype ι] (tcRef tcAlt : ι → ℝ) :
    policyRelDiffPct tcRef tcAlt =
      (∑ s : ι, |(tcAlt s - tcRef s) / tcRef s| * 100) / (Fintype.card ι : ℝ) := rfl

lemma policyRelDiffPct_eq_scenarioAvgOptGap {ι : Type*} [Fintype ι] (tcRef tcAlt : ι → ℝ) :
    policyRelDiffPct tcRef tcAlt = scenarioAvgOptGap (fun s ↦ optGapPct (tcRef s) (tcAlt s)) := by
  rw [policyRelDiffPct_def, scenarioAvgOptGap_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [optGapPct_def, ← abs_neg ((tcRef s - tcAlt s) / tcRef s), ← neg_div, neg_sub]

lemma policyRelDiffPct_nonneg {ι : Type*} [Fintype ι] (tcRef tcAlt : ι → ℝ) :
    0 ≤ policyRelDiffPct tcRef tcAlt := by
  rw [policyRelDiffPct_eq_scenarioAvgOptGap]
  exact scenarioAvgOptGap_nonneg fun s ↦ optGapPct_nonneg (tcRef s) (tcAlt s)

@[simp, grind =]
lemma policyRelDiffPct_self {ι : Type*} [Fintype ι] (tcRef : ι → ℝ) :
    policyRelDiffPct tcRef tcRef = 0 := by
  simp [policyRelDiffPct]

/-- Exact equality characterization for `policyRelDiffPct` when all reference counts are nonzero. -/
theorem policyRelDiffPct_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {tcRef : ι → ℝ} (href : ∀ s, tcRef s ≠ 0) (tcAlt : ι → ℝ) :
    policyRelDiffPct tcRef tcAlt = 0 ↔ tcAlt = tcRef := by
  rw [policyRelDiffPct_eq_scenarioAvgOptGap,
    scenarioAvgOptGap_eq_zero_iff (fun s ↦ optGapPct_nonneg (tcRef s) (tcAlt s))]
  simp only [optGapPct_eq_zero_iff (href _), funext_iff]

/-- Averaging bound for `policyRelDiffPct`. -/
theorem policyRelDiffPct_le_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (tcRef tcAlt : ι → ℝ) :
    policyRelDiffPct tcRef tcAlt ≤
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |(tcAlt s - tcRef s) / tcRef s| * 100) := by
  have heq : (fun s ↦ |(tcAlt s - tcRef s) / tcRef s| * 100) =
      (fun s ↦ optGapPct (tcRef s) (tcAlt s)) := by
    ext s
    rw [optGapPct_def, ← abs_neg ((tcRef s - tcAlt s) / tcRef s), ← neg_div, neg_sub]
  rw [policyRelDiffPct_eq_scenarioAvgOptGap, heq]
  exact scenarioAvgOptGap_le_max _

/-- Paper 40-scenario specialization of `policyRelDiffPct` (`\label{ReleativeDiff}`,
Equation `(23)`). -/
theorem policyRelDiffPct_fin40 (tcRef tcAlt : Fin 40 → ℝ) :
    policyRelDiffPct tcRef tcAlt =
      (∑ s : Fin 40, |(tcAlt s - tcRef s) / tcRef s| * 100) / 40 := by
  rw [policyRelDiffPct_def]
  simp

/-- Numerator-norm form of `policyRelDiffPct` (`\label{ReleativeDiff}`, Equation `(23)`) when all
reference action totals are strictly positive (`∀ s, 0 < tcRef s`). -/
theorem policyRelDiffPct_eq_of_pos {ι : Type*} [Fintype ι]
    {tcRef : ι → ℝ} (href : ∀ s, 0 < tcRef s) (tcAlt : ι → ℝ) :
    policyRelDiffPct tcRef tcAlt =
      (∑ s : ι, |tcAlt s - tcRef s| / tcRef s * 100) / (Fintype.card ι : ℝ) := by
  rw [policyRelDiffPct_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [abs_div, abs_of_pos (href s)]

end Papers.arxiv_2105_07026

end
end
